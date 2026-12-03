#!/usr/bin/env python3
"""leanmin: minimize the proofs of a Lean 4 project without touching what
they prove.

Every edit is made inside a theorem's proof (after its `:=`), never in its
statement, and is kept only if Lean still accepts the theorem exactly as
`lake build` would (same elaborator and options, `warningAsError`, the
linters, the kernel), the proof uses no axiom the original didn't, and it
elaborates within a time budget of the original. See README.md here for the
techniques; run from the project's `lean/` directory:

    python3 tools/leanmin/leanmin.py minimize [--jobs 4] [FILES...]
    python3 tools/leanmin/leanmin.py dead          # dead-lemma analysis
    python3 tools/leanmin/leanmin.py verify        # statements unchanged?
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SERVER = os.path.join(HERE, ".lake/build/bin/leanmin-server")
DEPS = os.path.join(HERE, ".lake/build/bin/leanmin-deps")

# Closing tactics tried in place of a whole proof, a block, or the tail of a
# tactic sequence, cheapest first.
CLOSERS = ["rfl", "simp", "omega", "simp_all", "decide", "grind"]


# ---------------------------------------------------------------- server ---

class Server:
    """A leanmin-server process holding one file's command states."""

    def __init__(self, path, module):
        self.p = subprocess.Popen(
            ["lake", "env", SERVER, path, module],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            text=True, bufsize=1)
        line = self.p.stdout.readline()
        ready = json.loads(line)
        if ready.get("op") != "ready":
            raise RuntimeError(f"{path}: {ready}")
        self.errors = ready["errors"]
        self.cmds = ready["cmds"]
        self.tries = 0

    def try_(self, i, text, timeout_ms):
        self.tries += 1
        self.p.stdin.write(json.dumps({"op": "try", "cmd": i, "text": text,
                                       "timeout": int(timeout_ms)}) + "\n")
        self.p.stdin.flush()
        return json.loads(self.p.stdout.readline())

    def close(self):
        try:
            self.p.stdin.write('{"op":"quit"}\n')
            self.p.stdin.flush()
            self.p.wait(timeout=10)
        except Exception:
            self.p.kill()


# ----------------------------------------------------------- lexing help ---

def strip_comments(s):
    """`s` without its comments (`--` to end of line, nested `/- -/`)."""
    out, i, n, depth = [], 0, len(s), 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if not in_str and s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0:
            if s.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        c = s[i]
        if c == '"' and (i == 0 or s[i - 1] != "\\"):
            in_str = not in_str
        out.append(c)
        i += 1
    return "".join(out)


def size(s):
    """What we minimize: the proof's characters, not counting whitespace
    or comments (so deleting a comment never counts as progress)."""
    return len(re.sub(r"\s", "", strip_comments(s)))


OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"


def code_mask(s):
    """For each character of `s`, whether it is code (not in a comment or
    a string)."""
    mask = [True] * len(s)
    i, n, depth, in_str = 0, len(s), 0, False
    while i < n:
        if depth == 0 and not in_str and s.startswith("--", i):
            j = s.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                mask[k] = False
            i = j
            continue
        if not in_str and s.startswith("/-", i):
            depth += 1
            mask[i] = mask[i + 1] = False
            i += 2
            continue
        if depth > 0:
            mask[i] = False
            if s.startswith("-/", i):
                mask[i + 1] = False
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if s[i] == '"' and (i == 0 or s[i - 1] != "\\"):
            in_str = not in_str
            mask[i] = False
        elif in_str:
            mask[i] = False
        i += 1
    return mask


DECL_RE = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                     r"(theorem|def|abbrev|instance|inductive|structure|lemma|opaque|example)\b",
                     re.M)
STOP_RE = re.compile(r"^[ \t]*(termination_by|decreasing_by)\b", re.M)


def proof_regions(text):
    """The proofs of the theorems in a command's text: (start, end) of the
    text after each theorem's `:=` up to the next declaration, the end of a
    `mutual` block, or a `termination_by`/`decreasing_by`."""
    mask = code_mask(text)
    decls = [m for m in DECL_RE.finditer(text) if mask[m.start(1)]]
    regions = []
    for k, m in enumerate(decls):
        if m.group(1) != "theorem":
            continue
        end = decls[k + 1].start() if k + 1 < len(decls) else len(text)
        seg_end = end
        mend = re.search(r"^end\b", text[m.end():end], re.M)
        if mend:
            seg_end = m.end() + mend.start()
        st = STOP_RE.search(text, m.end(), seg_end)
        while st and not mask[st.start(1)]:
            st = STOP_RE.search(text, st.end(), seg_end)
        if st:
            seg_end = st.start()
        # first `:=` at bracket depth 0
        depth, i, pos = 0, m.end(), None
        while i < seg_end - 1:
            if mask[i]:
                c = text[i]
                if c in OPEN:
                    depth += 1
                elif c in CLOSE:
                    depth -= 1
                elif depth == 0 and text.startswith(":=", i):
                    pos = i + 2
                    break
            i += 1
        if pos is None:
            continue
        # don't swallow the trailing whitespace/comments before what follows
        body = text[pos:seg_end]
        regions.append((pos, pos + len(body.rstrip())))
    return regions


# --------------------------------------------------------- tactic items ---

def indent_of(line):
    return len(line) - len(line.lstrip(" "))


def is_comment(line):
    t = line.strip()
    return t.startswith("--") or t.startswith("/-")


def items(lines, first):
    """Proof items: each non-blank, non-comment line from `first` on, with
    the lines after it indented deeper (its continuation and children).
    Returns (start, end, indent) line spans."""
    out = []
    for j in range(first, len(lines)):
        ln = lines[j]
        if not ln.strip() or is_comment(ln):
            continue
        d = indent_of(ln)
        k = j + 1
        while k < len(lines) and (not lines[k].strip() or indent_of(lines[k]) > d):
            k += 1
        # don't own trailing blank lines
        while k > j + 1 and not lines[k - 1].strip():
            k -= 1
        out.append((j, k, d))
    return out


SIMP_RE = re.compile(r"\b(simp only|simp_all only|simp_all|simpa only|simpa|simp|dsimp only|dsimp)"
                     r"(\s*\[)")


def split_args(s):
    """Top-level comma-separated pieces of `s` (inside a simp's `[...]`)."""
    parts, depth, cur = [], 0, []
    for c in s:
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        if c == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return parts


def drop_arg(args, j):
    """The argument list `args` (raw pieces, as `split_args` gives them)
    without its `j`th piece, keeping the layout: the piece after it moves
    into its place, unless it starts a line, where it stays; dropping the
    last piece leaves the ones before it as they were."""
    if j == len(args) - 1:
        rest = args[:j]
        rest[-1] = rest[-1].rstrip()
        return ",".join(rest)
    lead = args[j][:len(args[j]) - len(args[j].lstrip())]
    lead2 = args[j + 1][:len(args[j + 1]) - len(args[j + 1].lstrip())]
    if "\n" in lead2:
        lead = lead2
    nxt = lead + args[j + 1].lstrip()
    return ",".join(args[:j] + [nxt] + args[j + 2:])


def simp_lists(body):
    """(start of `[`, end after `]`, args) for every simp argument list."""
    mask = code_mask(body)
    out = []
    for m in SIMP_RE.finditer(body):
        if not mask[m.start()]:
            continue
        lb = m.end() - 1
        depth, i = 0, lb
        while i < len(body):
            c = body[i]
            if mask[i]:
                if c in OPEN:
                    depth += 1
                elif c in CLOSE:
                    depth -= 1
                    if depth == 0:
                        break
            i += 1
        if i >= len(body):
            continue
        out.append((m.group(1), m.start(1), lb, i + 1, split_args(body[lb + 1:i])))
    return out


# ------------------------------------------------------------ candidates ---

def candidates(body, automation=True, big=False):
    """Candidate replacements for a proof `body` (the text after `:=`), as
    (key, pass, new body). Keys stay the same for the same edit across
    rounds, so an edit that failed isn't tried again."""
    lines = body.split("\n")
    # 1. the whole proof by one closing tactic
    if automation:
        for c in CLOSERS:
            yield ("whole", c), "closer-whole", " by " + c
    # 2. blocks and tails of tactic sequences by one closing tactic, and
    # 3. dropping a step
    first = 1 if lines and lines[0].strip() in ("by", "") or (lines and lines[0].rstrip().endswith("by")) else 1
    its = items(lines, first)
    seen = {}

    def key_of(kind, a, b):
        txt = "\n".join(l.strip() for l in lines[a:b])
        n = seen.get((kind, txt), 0)
        seen[(kind, txt)] = n + 1
        return (kind, txt, n)

    if automation:
        # tails: for a run of sibling items at the same indent, replace
        # items[i:] by a closer
        for idx, (a, b, d) in enumerate(its):
            # siblings after it at the same indent, with nothing shallower
            sibs = [(a, b)]
            for (a2, b2, d2) in its[idx + 1:]:
                if d2 < d:
                    break
                if d2 == d:
                    sibs.append((a2, b2))
            end = sibs[-1][1]
            if end - a < 2:
                continue
            prev = lines[a - 1].rstrip() if a > 0 else ""
            # only at the start of a tactic sequence or after a sibling
            for c in CLOSERS:
                new = lines[:a] + [" " * d + c] + lines[end:]
                yield key_of("tail-" + c, a, end), "closer-tail", "\n".join(new)
            # and a bullet's own content
        for (a, b, d) in its:
            s = lines[a].lstrip()
            if s.startswith("· ") and b - a >= 2:
                for c in CLOSERS:
                    new = lines[:a] + [" " * d + "· " + c] + lines[b:]
                    yield key_of("bullet-" + c, a, b), "closer-bullet", "\n".join(new)
    for (a, b, d) in reversed(its):
        # never candidates: a `show` states the goal for the reader; a
        # match arm or `case`/`next` alternative, even an impossible one,
        # shows the reader the case analysis is complete; a named argument
        # `(x := ...)` documents an instantiation
        if re.match(r"(· )?show\b|\||case\b|next\b|\(\S+ := ", lines[a].lstrip()):
            continue
        yield key_of("del", a, b), "delete", "\n".join(lines[:a] + lines[b:])
        s = lines[a].lstrip()
        # `· tac` with children: drop `tac`, pull the first child up
        if s.startswith("· ") and b - a >= 2 and not re.match(r"· show\b", s):
            child = lines[a + 1]
            if indent_of(child) == d + 2 and not is_comment(child):
                new = lines[:a] + [" " * d + "· " + child.strip()] + lines[a + 2:]
                yield key_of("pullup", a, a + 1), "delete", "\n".join(new)
    # 4. simp arguments
    for (tac, ts, lb, rb, args) in simp_lists(body):
        ctx = body[ts:rb]
        if not tac.endswith("only"):
            yield ("simp-noargs", ctx), "simp-args", body[:lb].rstrip(" ") + body[rb:]
        if len(args) > 1:
            for j in range(len(args)):
                new = body[:lb] + "[" + drop_arg(args, j) + "]" + body[rb:]
                yield ("simp-arg", ctx, j), "simp-args", new


# ------------------------------------------------------------- minimize ---

def minimize_command(srv, i, text, orig, opts, log):
    """Greedy one-edit-at-a-time minimization of command `i` (its `text`),
    to a fixpoint. Returns the new text and the accepted edits."""
    orig_ms = orig["ms"]
    orig_axioms = set(orig["axioms"])
    budget = opts.time_factor * orig_ms + opts.time_slack
    # anything slower than the budget is rejected anyway
    timeout = budget + 50
    big = orig_ms > opts.big_ms
    failed = set()
    accepted = []
    t_start = time.time()
    tries = 0
    progress = True
    while progress:
        progress = False
        regions = proof_regions(text)
        for (rs, re_) in regions:
            body = text[rs:re_]
            base = size(body)
            for key, pas, nb in candidates(body, automation=opts.automation and not big):
                if big and pas not in ("delete", "simp-args"):
                    continue
                if (rs, key) in failed or (None, key) in failed:
                    continue
                if size(nb) >= base:
                    continue
                if tries >= opts.max_tries or time.time() - t_start > opts.max_secs:
                    return text, accepted, tries
                tries += 1
                cand = text[:rs] + nb + text[re_:]
                r = srv.try_(i, cand, timeout)
                ok = r["ok"] and r["ms"] <= budget and set(r.get("axioms", [])) <= orig_axioms
                if ok:
                    accepted.append({"pass": pas, "key": [str(k) for k in key],
                                     "saved": base - size(nb), "ms": r["ms"]})
                    log(f"  + {orig['name'] or i}: {pas} {key[0]} (-{base - size(nb)})")
                    text = cand
                    progress = True
                    break
                failed.add((None, key))
            if progress:
                break
    return text, accepted, tries


def module_of(path):
    return os.path.splitext(path)[0].replace("/", ".")


def run_job(job):
    path, idxs, opts, shard = job
    logs = []

    def log(msg):
        logs.append(msg)
        print(f"{path}: {msg}", flush=True)
    t0 = time.time()
    srv = Server(path, module_of(path))
    src = open(path, "rb").read()
    results = {}
    total_tries = 0
    try:
        for i in idxs:
            c = srv.cmds[i]
            text = src[c["start"]:c["stop"]].decode()
            new, acc, tries = minimize_command(srv, i, text, c, opts, log)
            total_tries += tries
            if acc:
                results[i] = {"start": c["start"], "stop": c["stop"], "name": c["name"],
                              "old": text, "new": new, "edits": acc,
                              "ms": c["ms"]}
    finally:
        srv.close()
    return path, shard, results, total_tries, time.time() - t0, logs


def theorem_cmds(cmds, src):
    out = []
    for i, c in enumerate(cmds):
        if not c["ok"]:
            continue
        k = c["kind"].split(".")[-1]
        if k == "theorem":
            out.append(i)
        elif k == "mutual":
            text = src[c["start"]:c["stop"]].decode()
            kinds = {m.group(1) for m in DECL_RE.finditer(text)}
            if kinds == {"theorem"}:
                out.append(i)
    return out


def cmd_minimize(opts):
    files = opts.files or sorted(
        os.path.join("Inty", f) for f in os.listdir("Inty") if f.endswith(".lean"))
    files = [f for f in files if os.path.basename(f) not in opts.skip]
    # plan: one server per shard; the first pass over each file only lists commands
    jobs = []
    for f in files:
        stats = os.path.join(opts.stats, os.path.basename(f)[:-5] + ".json")
        if os.path.exists(stats):
            cmds = json.load(open(stats))["cmds"]
        else:
            s = Server(f, module_of(f))
            cmds = s.cmds
            s.close()
        src = open(f, "rb").read()
        idxs = theorem_cmds(cmds, src)
        if opts.only:
            idxs = [i for i in idxs if cmds[i]["name"] in opts.only]
        if not idxs:
            continue
        # balance by elaboration time
        n = max(1, min(opts.shards, len(idxs) // 20 + 1))
        buckets = [[] for _ in range(n)]
        loads = [0] * n
        for i in sorted(idxs, key=lambda i: -cmds[i]["ms"]):
            k = loads.index(min(loads))
            buckets[k].append(i)
            loads[k] += cmds[i]["ms"] + 50
        for k, b in enumerate(buckets):
            jobs.append((f, sorted(b), opts, k))
    jobs.sort(key=lambda j: -os.path.getsize(j[0]))
    os.makedirs(opts.results, exist_ok=True)

    def result_file(path, shard):
        return os.path.join(opts.results, f"{os.path.basename(path)}#{shard}.json")

    if opts.resume:
        todo = [j for j in jobs if not os.path.exists(result_file(j[0], j[3]))]
        print(f"resuming: {len(jobs) - len(todo)} jobs already done", flush=True)
        jobs = todo
    else:
        for f in os.listdir(opts.results):
            if f.endswith(".json"):
                os.remove(os.path.join(opts.results, f))
    print(f"{len(jobs)} jobs over {len(files)} files", flush=True)
    with cf.ProcessPoolExecutor(max_workers=opts.jobs) as ex:
        futs = [ex.submit(run_job, j) for j in jobs]
        for fu in cf.as_completed(futs):
            path, shard, results, tries, secs, logs = fu.result()
            # saved as each job finishes: an interrupted run loses only the
            # jobs still running (`--resume` skips the rest)
            json.dump({"path": path, "shard": shard, "tries": tries, "secs": secs,
                       "results": results},
                      open(result_file(path, shard), "w"), indent=1, ensure_ascii=False)
            print(f"done {path}#{shard}: {len(results)} theorems changed, {tries} tries, "
                  f"{secs:.0f}s", flush=True)
    if not opts.dry_run:
        apply_results(opts.results, opts.report)


def apply_results(results_dir, report_path):
    """Write the edits saved in `results_dir` into the files. A theorem whose
    text no longer matches what was minimized is skipped."""
    allres = {}
    for f in sorted(os.listdir(results_dir)):
        if f.endswith(".json"):
            d = json.load(open(os.path.join(results_dir, f)))
            allres.setdefault(d["path"], {}).update(d["results"])
    report = {}
    for path, res in allres.items():
        src = open(path, "rb").read()
        applied = []
        for i in sorted(res, key=lambda i: -res[i]["start"]):
            r = res[i]
            if src[r["start"]:r["stop"]].decode(errors="replace") != r["old"]:
                print(f"{path}: {r['name']} changed since it was minimized; skipped")
                continue
            src = src[:r["start"]] + r["new"].encode() + src[r["stop"]:]
            applied.append(r)
        open(path, "wb").write(src)
        report[path] = applied
    json.dump(report, open(report_path, "w"), indent=1, ensure_ascii=False)
    summarize(report)


def summarize(report):
    from collections import Counter
    passes, saved = Counter(), Counter()
    nthm, before, after = 0, 0, 0
    for path, res in report.items():
        for r in res:
            nthm += 1
            for e in r["edits"]:
                passes[e["pass"]] += 1
                saved[e["pass"]] += e["saved"]
            before += sum(size(r["old"][a:b]) for a, b in proof_regions(r["old"]))
            after += sum(size(r["new"][a:b]) for a, b in proof_regions(r["new"]))
    print(f"theorems changed: {nthm}")
    print(f"proof size of those (non-whitespace chars): {before} -> {after}")
    for p in passes:
        print(f"  {p:14s} {passes[p]:5d} edits, {saved[p]:7d} chars")


# ------------------------------------------------------- dead lemmas ---

ROOT_FILES = ["Inty/Statements.lean", "Inty/Examples.lean", "Inty/Axioms.lean"]


def roots_file(path):
    """A file importing the whole project, with the bodies of the root files,
    every `example` named so its dependencies are recorded."""
    roots = {module_of(f) for f in ROOT_FILES}
    mods = sorted(module_of(os.path.join("Inty", f)) for f in os.listdir("Inty") if f.endswith(".lean"))
    out = [f"import {m}" for m in mods if m not in roots]
    n = 0
    for f in ROOT_FILES:
        s = open(f).read()
        body = re.sub(r"^import .*$", "", s, flags=re.M)
        def name(m):
            nonlocal n
            n += 1
            return f"noncomputable def leanminRoot{n}"
        body = re.sub(r"^example\b", name, body, flags=re.M)
        out.append(body)
    open(path, "w").write("\n".join(out))


def load_deps(tmpdir):
    os.makedirs(tmpdir, exist_ok=True)
    rf = os.path.join(tmpdir, "LeanMinRoots.lean")
    roots_file(rf)
    out = subprocess.run(["lake", "env", DEPS, rf, "Inty"], capture_output=True, text=True)
    consts = {}
    for line in out.stdout.splitlines():
        if line.startswith('{"'):
            try:
                d = json.loads(line)
            except json.JSONDecodeError:
                continue
            if "name" in d:
                consts[d["name"]] = d
    if not consts:
        sys.exit("leanmin-deps produced nothing:\n" + out.stdout[-3000:] + out.stderr[-3000:])
    return consts


def doc_names():
    """Identifiers mentioned in the project's markdown (README, docs) and in
    the root files (`#print axioms` names a theorem without using it)."""
    words = set()
    for f in ROOT_FILES + ["Main.lean"]:
        words |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*", open(f).read()))
    for root in [".", "../docs"]:
        for dp, _, fs in os.walk(root):
            # not leanmin's own docs: RESULTS.md lists the dead theorems
            if ".lake" in dp or os.path.join("tools", "leanmin") in dp:
                continue
            for f in fs:
                if f.endswith(".md"):
                    words |= set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉]*",
                                            open(os.path.join(dp, f), errors="ignore").read()))
    return words


def imports_of(path):
    return re.findall(r"^import (\S+)", open(path).read(), re.M)


def leaf_modules():
    roots = {module_of(f) for f in ROOT_FILES} | {"Inty"}
    files = [os.path.join("Inty", f) for f in os.listdir("Inty") if f.endswith(".lean")]
    imported = set()
    for f in files:
        if module_of(f) not in roots:
            imported |= set(imports_of(f))
    return {module_of(f) for f in files} - imported - roots


def mutual_groups():
    """(module, line) of each theorem inside a `mutual` block -> block id."""
    out = {}
    for f in os.listdir("Inty"):
        if not f.endswith(".lean"):
            continue
        path = os.path.join("Inty", f)
        lines = open(path).read().split("\n")
        start = None
        for k, ln in enumerate(lines):
            if ln.startswith("mutual"):
                start = k
            elif start is not None and ln.startswith("end") and ln.strip() in ("end",):
                for j in range(start, k + 1):
                    out[(module_of(path), j + 1)] = (path, start)
                start = None
    return out


def cmd_dead(opts):
    consts = load_deps(opts.tmp)
    user_thms = {n for n, d in consts.items()
                 if d["kind"] == "theorem" and not d["internal"] and d["module"].startswith("Inty")
                 and d["line"] > 0}
    roots = {n for n, d in consts.items() if n not in user_thms}
    # mentioned in the docs: keep
    words = doc_names()
    for n in user_thms:
        parts = n.split(".")
        if any(".".join(parts[k:]) in words for k in range(len(parts) - 1, 0, -1) if len(parts) - k >= 2) \
           or n in words or (len(parts) == 2 and parts[1] in words):
            roots.add(n)
    # named anywhere in the sources but their own declaration: a `simp only
    # [foo]` that rewrites by an `rfl` lemma leaves no trace in the term
    src = "\n".join(strip_comments(open(os.path.join("Inty", f)).read())
                    for f in os.listdir("Inty") if f.endswith(".lean"))
    counts = {}
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_'.₀-₉!?]*", src):
        counts[tok] = counts.get(tok, 0) + 1
    for n in user_thms:
        parts = n.split(".")[1:] if n.startswith("Inty.") else n.split(".")
        # every way it may be written: `A.b`, `Inty.A.b`, or `b` inside `A`
        forms = {".".join(parts[k:]) for k in range(len(parts))} | {n}
        if sum(counts.get(f, 0) for f in forms) > 1:
            roots.add(n)
    # theorems of a leaf module (one only the root files import) are what
    # the module is for: results in their own right, not helpers
    leaves = leaf_modules()
    for n in user_thms:
        if consts[n]["module"] in leaves:
            roots.add(n)
    # the members of a `mutual` block go together: they use each other
    # through the auxiliary recursor, not by name
    groups = mutual_groups()
    group_of = {}
    for n in user_thms:
        g = groups.get((consts[n]["module"], consts[n]["line"]))
        if g is not None:
            group_of[n] = g
    members = {}
    for n, g in group_of.items():
        members.setdefault(g, []).append(n)
    reach, stack = set(), list(roots)
    while stack:
        n = stack.pop()
        if n in reach:
            continue
        reach.add(n)
        d = consts.get(n)
        if d:
            stack.extend(u for u in d["used"] if u not in reach)
        if n in group_of:
            stack.extend(m for m in members[group_of[n]] if m not in reach)
    dead = sorted((consts[n]["module"], consts[n]["line"], n) for n in user_thms - reach)
    json.dump([{"module": m, "line": l, "name": n} for m, l, n in dead],
              open(opts.report, "w"), indent=1)
    print(f"{len(user_thms)} theorems, {len(dead)} unreachable from the roots")
    for m, l, n in dead:
        print(f"  {m}:{l} {n}")
    if opts.remove:
        remove_dead(dead)


def remove_dead(dead):
    """Delete the commands declaring the dead theorems (the doc comment goes
    with the command)."""
    by_file = {}
    for m, l, n in dead:
        by_file.setdefault(m.replace(".", "/") + ".lean", []).append((l, n))
    for path, ds in by_file.items():
        s = Server(path, module_of(path))
        cmds = s.cmds
        s.close()
        src = open(path, "rb").read()
        lines_at = [src.count(b"\n", 0, c["start"]) + 1 for c in cmds]
        cut, kept = [], []
        for l, n in ds:
            # the command whose range covers line l
            for i, c in enumerate(cmds):
                end_line = src.count(b"\n", 0, c["stop"]) + 1
                if lines_at[i] <= l <= end_line and c["kind"].endswith("theorem"):
                    # a theorem with an attribute (`@[simp]`, ...) can be
                    # used by a tactic without appearing in any proof term
                    # (`simp` by an `rfl` lemma, say): keep it
                    text = src[c["start"]:c["stop"]].decode()
                    if re.search(r"@\[", strip_comments(text).split("theorem", 1)[0]):
                        kept.append(n)
                    else:
                        cut.append(i)
                    break
        for i in sorted(set(cut), reverse=True):
            c = cmds[i]
            # cut the command's own text (its doc comment included) and the
            # blank lines after it; a comment before the next command,
            # which the parser counts as this one's trailing text, stays
            j = c["stop"]
            while j < len(src) and src[j:j + 1] in (b" ", b"\n", b"\t"):
                j += 1
            k = c["start"]
            while k > 0 and src[k - 1:k] in (b" ", b"\n", b"\t"):
                k -= 1
            # keep the wider of the separators around it
            before, after = src[k:c["start"]], src[c["stop"]:j]
            sep = before if before.count(b"\n") >= after.count(b"\n") else after
            src = src[:k] + sep + src[j:]
        open(path, "wb").write(src)
        print(f"removed {len(set(cut))} theorems from {path}"
              + (f"; kept {len(kept)} with an attribute" if kept else ""))


# ------------------------------------------------------------- verify ---

def cmd_snapshot(opts):
    consts = load_deps(opts.tmp)
    snap = {n: [d["kind"], d["type_hash"], d["value_hash"]] for n, d in consts.items()
            if not d["internal"]}
    json.dump(snap, open(opts.out, "w"))
    print(f"{len(snap)} constants recorded in {opts.out}")


def cmd_compare(opts):
    a = json.load(open(opts.before))
    b = json.load(open(opts.after))
    bad = 0
    for n, (k, th, vh) in a.items():
        if n not in b:
            continue
        k2, th2, vh2 = b[n]
        if th != th2:
            print(f"STATEMENT CHANGED: {n}")
            bad += 1
        if k != "theorem" and vh != vh2:
            print(f"DEFINITION CHANGED: {n}")
            bad += 1
    gone = [n for n in a if n not in b]
    new = [n for n in b if n not in a]
    # lemmas Lean generates on demand (a matcher's congruence equations,
    # `hcongr`, equation lemmas) when a tactic such as `grind` or `simp`
    # first needs them: not new statements anyone wrote
    auto = re.compile(r"\.(match_\d+\.congr_eq_\d+|hcongr_\d+|eq_\d+|eq_def|congr_simp)$")
    gen = [n for n in new if auto.search(n)]
    new = [n for n in new if not auto.search(n)]
    print(f"{len(a)} constants before, {len(b)} after; {len(gone)} removed, {len(new)} added, "
          f"{bad} changed")
    for n in gone:
        print(f"  removed: {n} ({a[n][0]})")
    for n in new:
        print(f"  added: {n} ({b[n][0]})")
    if gen:
        print(f"{len(gen)} auxiliary lemmas Lean generated on demand (not new statements):")
        for n in gen:
            print(f"  generated: {n}")
    sys.exit(1 if bad or new else 0)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("minimize")
    m.add_argument("files", nargs="*")
    m.add_argument("--jobs", type=int, default=os.cpu_count())
    m.add_argument("--shards", type=int, default=4, help="servers per file at most")
    m.add_argument("--no-automation", dest="automation", action="store_false",
                   help="only delete steps and simp arguments; never insert a closing tactic")
    m.add_argument("--time-factor", type=float, default=2.0)
    m.add_argument("--time-slack", type=float, default=100.0, help="ms")
    m.add_argument("--big-ms", type=float, default=3000.0,
                   help="theorems slower than this get only the deletion passes")
    m.add_argument("--max-tries", type=int, default=400, help="per command")
    m.add_argument("--max-secs", type=float, default=600.0, help="per command")
    m.add_argument("--only", nargs="*", help="theorem names (as declared)")
    m.add_argument("--skip", nargs="*", default=["Statements.lean", "Axioms.lean", "PinCount.lean"])
    m.add_argument("--stats", default="/nonexistent")
    m.add_argument("--dry-run", action="store_true")
    m.add_argument("--report", default="leanmin-report.json")
    m.add_argument("--results", default=".lake/leanmin/results",
                   help="where each job saves its edits as it finishes")
    m.add_argument("--resume", action="store_true", help="skip jobs whose results are saved")
    ap_ = sub.add_parser("apply", help="write saved results into the files")
    ap_.add_argument("--results", default=".lake/leanmin/results")
    ap_.add_argument("--report", default="leanmin-report.json")
    d = sub.add_parser("dead")
    d.add_argument("--remove", action="store_true")
    d.add_argument("--tmp", default=".lake/leanmin")
    d.add_argument("--report", default="leanmin-dead.json")
    s = sub.add_parser("snapshot", help="record every constant's statement and definition")
    s.add_argument("out")
    s.add_argument("--tmp", default=".lake/leanmin")
    c = sub.add_parser("compare", help="check two snapshots agree on every statement")
    c.add_argument("before")
    c.add_argument("after")
    sm = sub.add_parser("summary")
    sm.add_argument("report")
    opts = ap.parse_args()
    if opts.cmd == "minimize":
        cmd_minimize(opts)
    elif opts.cmd == "dead":
        cmd_dead(opts)
    elif opts.cmd == "snapshot":
        cmd_snapshot(opts)
    elif opts.cmd == "compare":
        cmd_compare(opts)
    elif opts.cmd == "apply":
        apply_results(opts.results, opts.report)
    elif opts.cmd == "summary":
        summarize(json.load(open(opts.report)))


if __name__ == "__main__":
    main()

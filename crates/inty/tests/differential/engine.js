// The JavaScript engine oracle for crates/inty/tests/differential.rs.
//
// Reads one program per line on stdin (a program of several lines as a JSON
// string after `JSON:`), runs each as a strict-mode script in
// a fresh realm, and prints one verdict per line, in the model's value wire format
// (lean/Inty/Wire.lean):
//
//   value V    the script's completion value; a promise as it is once
//              the script's jobs (microtasks) have run: `promise
//              fulfilled V`, `promise rejected V` or `promise pending`
//   thrown V   an uncaught `throw` of a value the program made
//   error N    a native error the engine raised (TypeError, ...)
//   limit      a resource limit: the stack, a string's length, the time
//
// where V is `num BITS` (the float64's bits, so NaN and -0 survive),
// `str s:TEXT`, `bool B`, `undef`, `null`, `fun`, `arr` or `obj`.

"use strict";

const readline = require("node:readline");
const vm = require("node:vm");

const view = new DataView(new ArrayBuffer(8));

// A string's text as the model writes it (`Inty.Wire.escape`): whitespace,
// parentheses and `%` as `%XX`.
function escape(s) {
  return s.replace(/[ \t\r\n()%]/g, (c) => "%" + c.charCodeAt(0).toString(16).toUpperCase().padStart(2, "0"));
}

function wire(v) {
  switch (typeof v) {
    case "number":
      view.setFloat64(0, v);
      return `num ${view.getBigUint64(0)}`;
    case "string":
      return `str s:${escape(v)}`;
    case "boolean":
      return `bool ${v}`;
    case "undefined":
      return "undef";
    case "function":
      return "fun";
    case "object":
      return v === null ? "null" : Array.isArray(v) ? "arr" : "obj";
    default:
      return `other ${typeof v}`;
  }
}

// inty assumes strict mode throughout (docs/scc-inference.md). It matters
// here for `this`: in a call outside a receiver it is `undefined`, where
// sloppy mode makes it the global object.
function run(source) {
  try {
    // `void 0` so that a program whose statements have no value (a
    // declaration) completes with `undefined`, not the directive's string.
    const strict = `"use strict"; void 0; ${source}`;
    // The script's jobs (an `async` function's continuations) run as it
    // ends, within its time.
    const context = vm.createContext({}, { microtaskMode: "afterEvaluate" });
    const v = vm.runInContext(strict, context, { timeout: 200 });
    if (Object.prototype.toString.call(v) !== "[object Promise]") return `value ${wire(v)}`;
    // A settled promise's `then` callback runs as this script ends.
    context.$p = v;
    vm.runInContext(
      "$p.then((v) => { $s = [true, v]; }, (e) => { $s = [false, e]; })",
      context,
      { timeout: 200 },
    );
    const s = context.$s;
    if (s === undefined) return "value promise pending";
    if (s[0]) return `value promise fulfilled ${wire(s[1])}`;
    // A native error the engine raised in a job, as in a script.
    if (s[1] !== null && typeof s[1] === "object" && "stack" in s[1]) return native(s[1]);
    return `value promise rejected ${wire(s[1])}`;
  } catch (e) {
    // The engine's own errors have a stack; the plain objects a program
    // makes don't (they come from the script's realm, where `instanceof
    // Error` doesn't hold).
    if (e === null || typeof e !== "object" || !("stack" in e)) return `thrown ${wire(e)}`;
    return native(e);
  }
}

// An error the engine raised.
function native(e) {
  if (e.code === "ERR_SCRIPT_EXECUTION_TIMEOUT") return "limit";
  if (e.name === "RangeError") return "limit";
  return `error ${e.name}`;
}

// A rejection nothing handles is the program's to show, not this script's
// to die of.
process.on("unhandledRejection", () => {});

const out = [];
readline
  .createInterface({ input: process.stdin, crlfDelay: Infinity })
  .on("line", (line) => out.push(run(line.startsWith("JSON:") ? JSON.parse(line.slice(5)) : line)))
  .on("close", () => process.stdout.write(out.map((l) => l + "\n").join("")));

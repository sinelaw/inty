//! Union-Find variable table for destructive unification.
//!
//! This is Step 1 of the destructive-unification migration documented
//! in `docs/destructive-unification-plan.md`. It is intentionally
//! self-contained: nothing in production calls into here yet. The
//! goal of Step 1 is to land the data structure with strong property
//! tests proving it is observably equivalent to today's
//! `Subst::apply_subst` model, so subsequent steps can flip call
//! sites over without losing test coverage.
//!
//! ## Algorithm
//!
//! Each type variable is a cell in [`VarTable::cells`] holding a
//! [`Resolution`]:
//!
//! - `Unbound { level, rank }` — free root, may still be unified later.
//!   `level` is Rémy's binder-nesting depth (used by Step 4's
//!   generalization); `rank` is the Tarjan union-by-rank height
//!   (Tarjan 1975, "Efficiency of a Good but Not Linear Set Union
//!   Algorithm", JACM 22(2)).
//! - `Link(other)` — non-root in the equivalence class; chase
//!   `other` to find the root.
//! - `Bound(ty)` — class root resolved to a structured type. Reads
//!   zonk through it (see `infer::zonk`).
//!
//! Path compression on [`VarTable::find`] writes through the trail so
//! that a compression performed inside a to-be-rolled-back branch is
//! itself rolled back. This is OCaml's discipline (`btype.ml`'s
//! `Tlink` chases under `snapshot`/`backtrack`); without it, a
//! `restore` could leave a stale `Link` pointing at a resurrected
//! `Unbound`.
//!
//! ## Rollback (Warren 1983, the WAM trail)
//!
//! Each mutation pushes the prior cell value onto [`VarTable::trail`].
//! [`VarTable::snapshot`] returns the trail length; [`VarTable::restore`]
//! pops back to that mark, undoing each write in reverse order.
//! This is what makes destructive unification composable with the
//! existing speculative callers (`subsume`, the type-class solver) —
//! they snapshot before a tentative match and restore on failure.

use crate::types::{PVarId, TVarId, Type, TypeId};
use std::sync::Arc;

/// Rémy's binder-nesting level. A type variable allocated at level
/// `n` may be generalized only by a `let` whose binder lives at a
/// strictly shallower level (`infer/levels.rs`). Stored on every cell,
/// bound or not, so generalization walks the type alone, not the
/// environment.
pub type Level = u32;

/// The level of what a scheme quantifies (OCaml's `generic_level`): its
/// quantified variables, and every binding that reaches one. Deeper than
/// any generalisation, never lowered; instantiating a scheme copies
/// exactly the part of its type at this level and shares the rest.
pub const GENERIC_LEVEL: Level = Level::MAX;

/// State of a single variable cell in [`VarTable`].
#[derive(Clone, Debug)]
pub enum Resolution {
    /// Free root of an equivalence class. Carries the level and
    /// union-by-rank height.
    Unbound { level: Level, rank: u8 },
    /// Non-root: chase this link to find the equivalence-class root.
    /// `Link`s are introduced by `union`; `find` rewrites them
    /// (under the trail) so amortised path length is α(n).
    Link(TVarId),
    /// Root resolved to a structured type. Reads zonk through it.
    /// Shared: a reader that resolves a variable's head (each level of a
    /// unification does) takes a reference to it, not a copy — a bound
    /// type can be large (a DOM element's row).
    ///
    /// `level` bounds the levels of the free variables `ty` reaches
    /// (through further bindings, and named types' bodies): each is at
    /// `level` or shallower. It is the variable's level when it was
    /// bound, lowered with the variable's class since. A walk that lowers
    /// levels (`InferState::lower_levels`) stops at a binding already at
    /// or below its target, as OCaml's stops at a node of a low enough
    /// level.
    Bound { ty: Arc<Type>, level: Level },
}

/// One entry of [`VarTable`]'s undo log: what a write replaced.
#[derive(Clone, Debug)]
enum Undo {
    /// A variable's cell.
    Cell(TVarId, Resolution),
    /// A presence variable's level.
    Presence(PVarId, Level),
    /// A named type's level (`None`: it had none yet).
    Named(TypeId, Option<Level>),
}

/// Opaque trail mark returned by [`VarTable::snapshot`]. Passing it
/// to [`VarTable::restore`] reverts every binding made since the
/// snapshot. Marks are just trail lengths but exposing the field
/// would let callers fabricate marks that don't correspond to real
/// snapshot points; the newtype keeps the discipline tight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrailMark(usize);

/// Union-Find table over flex type-variable ids.
///
/// Skolem variables are deliberately *not* in this table — they're
/// rigid by construction and never unified. Only `TVarName::Flex(id)`
/// indexes into [`VarTable::cells`].
#[derive(Clone, Debug, Default)]
pub struct VarTable {
    /// Cell indexed by `TVarId`. `cells.len()` is the high-water
    /// mark of fresh variable allocation.
    cells: Vec<Resolution>,
    /// Per-mutation undo log: each entry is `(id, prev_state)`. The
    /// trail grows monotonically inside a unification phase and is
    /// drained either by `restore` (on a backtrack) or by the
    /// inference driver between top-level bindings (see plan § 9
    /// "memory" risk).
    trail: Vec<Undo>,
    /// The shortest the trail has been since [`Self::watch_mark`] (a
    /// restore below a mark undid what was found at it).
    floor: usize,
    /// Each presence variable's level, by id: the level of the
    /// generalisation that may quantify it, as for a type variable's
    /// cell. (What a presence variable is bound to is in the
    /// substitution: a bound one's level isn't read.)
    presence_levels: Vec<Level>,
    /// Each named type's level: those of the free variables its body
    /// reaches (other than its parameters) are at it or shallower, as for
    /// a bound variable's (`Resolution::Bound`). A body is reached from
    /// every type mentioning its name, so its variables are only as
    /// generalisable as the shallowest of those.
    named_levels: crate::fxhash::HashMap<TypeId, Level>,
    /// Current binder-nesting level. Bumped on entry to a let-RHS
    /// being inferred for generalization; restored on exit. Read by
    /// [`VarTable::fresh`] so each new variable carries the depth at
    /// which it was introduced.
    current_level: Level,
}

impl VarTable {
    /// Empty table at level 0.
    pub fn new() -> Self {
        VarTable::default()
    }

    /// Current binder-nesting level. Public for the test/inspection
    /// path; production code mutates via [`VarTable::push_level`] /
    /// [`VarTable::pop_level`] so the bumps stay balanced.
    pub fn current_level(&self) -> Level {
        self.current_level
    }

    /// Enter a deeper binder scope (e.g. a let-RHS). Returns the
    /// previous level so the caller can hand it back to
    /// [`VarTable::pop_level`]. Pairs with `pop_level` LIFO.
    pub fn push_level(&mut self) -> Level {
        let prev = self.current_level;
        self.current_level = prev + 1;
        prev
    }

    /// Restore the level saved by a prior [`VarTable::push_level`].
    pub fn pop_level(&mut self, saved: Level) {
        self.current_level = saved;
    }

    /// Number of cells ever allocated. Indices `0..len()` are valid;
    /// indices outside this range will panic in `find` / `bind` /
    /// `union`. Mirrors `Vec::len`.
    pub fn len(&self) -> usize {
        self.cells.len()
    }

    /// Pad the table with `Unbound` cells up to (and including) `id`.
    /// Used by callers that synthesize a `TVarId` outside the
    /// `fresh()` allocator (e.g. tests, or `bump_var_id_to` skipping
    /// over ids the type parser claimed). After this call,
    /// `cells.len() > id`, so any cell-indexed op is safe.
    ///
    /// Padding writes go straight to `cells`; they are *not* trailed
    /// because there's nothing to undo — every cell starts `Unbound`
    /// at the table's invariant zero level. Tests that fabricate
    /// ids past the high-water mark may end up with cells whose
    /// level is 0 regardless of `current_level`; that's fine, only
    /// real-inference `fresh` calls need the level for
    /// generalisation.
    pub fn ensure_id(&mut self, id: TVarId) {
        let needed = id as usize + 1;
        while self.cells.len() < needed {
            self.cells.push(Resolution::Unbound { level: 0, rank: 0 });
        }
    }

    pub fn is_empty(&self) -> bool {
        self.cells.is_empty()
    }

    /// Allocate a fresh `Unbound` variable at the current level.
    /// Returns its `TVarId`. The id is `cells.len()` at the moment
    /// of the call, so ids are dense and never recycled — a freed
    /// equivalence class becomes `Link(root)` rather than vanishing.
    pub fn fresh(&mut self) -> TVarId {
        let id = self.cells.len() as TVarId;
        self.cells.push(Resolution::Unbound {
            level: self.current_level,
            rank: 0,
        });
        id
    }

    /// Allocate a fresh `Unbound` at an explicit level. Used by the
    /// generalization machinery, which needs to skolemize at a
    /// specific depth.
    pub fn fresh_at(&mut self, level: Level) -> TVarId {
        let id = self.cells.len() as TVarId;
        self.cells.push(Resolution::Unbound { level, rank: 0 });
        id
    }

    /// **Path-compressing find.** Chases `Link`s from `id` to the
    /// root of its equivalence class, rewriting every visited link
    /// to point directly at the root (Tarjan 1975). Each rewrite
    /// pushes onto the trail so a subsequent `restore` reverts it.
    ///
    /// Returns the root id. The root may be `Unbound` or `Bound`;
    /// the caller usually wants [`VarTable::root_resolution`] right
    /// after.
    ///
    /// Defensively bounded by `cells.len()` iterations: a malformed
    /// table containing a cycle (which would otherwise loop forever)
    /// is detected and `id` is returned unchanged. Cycles only arise
    /// from a bug in `union` / `bind` and are not a soundness issue
    /// here.
    pub fn find(&mut self, id: TVarId) -> TVarId {
        // First pass: walk to the root without writing, recording
        // the path. Bounded by `cells.len()` as a cycle defence.
        let mut path: Vec<TVarId> = Vec::new();
        let mut cur = id;
        let mut steps = 0usize;
        let cap = self.cells.len() + 1;
        loop {
            steps += 1;
            if steps > cap {
                // Cycle (shouldn't happen). Don't rewrite anything;
                // return the input id so callers don't crash.
                return id;
            }
            match self.cell(cur) {
                Resolution::Link(next) => {
                    path.push(cur);
                    cur = *next;
                }
                _ => break,
            }
        }
        // Second pass: point every node on the path at the root,
        // logging each rewrite. Skip a node already pointing at
        // `cur` (the no-op case the trail would otherwise grow for).
        for &node in &path {
            let prev = self.cells[node as usize].clone();
            if let Resolution::Link(target) = &prev {
                if *target == cur {
                    continue;
                }
            }
            self.trail.push(Undo::Cell(node, prev));
            self.cells[node as usize] = Resolution::Link(cur);
        }
        cur
    }

    /// Borrow the current resolution at `id` without chasing links.
    /// Most callers want [`VarTable::root_resolution`] instead.
    fn cell(&self, id: TVarId) -> &Resolution {
        &self.cells[id as usize]
    }

    /// Run [`VarTable::find`] then return the root's resolution.
    /// Result is `Unbound { .. }` or `Bound(_)`; never `Link`.
    pub fn root_resolution(&mut self, id: TVarId) -> Resolution {
        let root = self.find(id);
        self.cells[root as usize].clone()
    }

    /// Whether `id`'s class is free (its root unbound), without copying a
    /// bound root's type as [`Self::root_resolution`] does.
    pub fn is_free(&mut self, id: TVarId) -> bool {
        let root = self.find(id);
        matches!(self.cells[root as usize], Resolution::Unbound { .. })
    }

    /// What a root is bound to, borrowed; `None` if it is free (or
    /// `root` isn't a root).
    pub fn bound(&self, root: TVarId) -> Option<&Type> {
        match self.cells.get(root as usize)? {
            Resolution::Bound { ty, .. } => Some(&**ty),
            _ => None,
        }
    }

    /// What a root is bound to, shared, with its level; `None` if it is
    /// free (or `root` isn't a root).
    pub fn bound_at(&self, root: TVarId) -> Option<(Arc<Type>, Level)> {
        match self.cells.get(root as usize)? {
            Resolution::Bound { ty, level } => Some((ty.clone(), *level)),
            _ => None,
        }
    }

    /// Take a bound root's type out of its cell, leaving the root
    /// unbound until [`Self::restore_bound`] puts it back. A reader that
    /// walks the bound type while it needs the table (`zonk`) then
    /// doesn't copy it first; while it is out, the root reads as free,
    /// which is how such a reader treats a root it is already inside.
    /// `None` if `root` isn't a bound root.
    pub fn take_bound(&mut self, root: TVarId) -> Option<Arc<Type>> {
        let cell = self.cells.get_mut(root as usize)?;
        let Resolution::Bound { level, .. } = *cell else {
            return None;
        };
        // (The level stays in the cell, for `restore_bound`.)
        match std::mem::replace(cell, Resolution::Unbound { level, rank: 0 }) {
            Resolution::Bound { ty, .. } => Some(ty),
            _ => unreachable!(),
        }
    }

    /// Put back what [`Self::take_bound`] took.
    pub fn restore_bound(&mut self, root: TVarId, ty: Arc<Type>) {
        let Resolution::Unbound { level, .. } = self.cells[root as usize] else {
            panic!("restore_bound: {root} wasn't taken");
        };
        self.cells[root as usize] = Resolution::Bound { ty, level };
    }

    /// Like [`Self::find`] but returns `None` when `id` is past
    /// the table's high-water mark — i.e. when the caller is asking
    /// about a variable that was never `fresh`-allocated. Used by
    /// `zonk` so that walking a type containing a synthetic ID
    /// (tests, builtin stubs that bake ids into `Type` literals)
    /// degrades to "leave the variable alone" rather than indexing
    /// out of bounds. The id space is dense for ids `<= len`, so
    /// "out of range" reliably identifies a never-allocated id.
    pub fn find_if_present(&mut self, id: TVarId) -> Option<TVarId> {
        if (id as usize) < self.cells.len() {
            Some(self.find(id))
        } else {
            None
        }
    }

    /// Tolerant variant of [`Self::root_resolution`] for read-only
    /// callers like `zonk`. Returns `None` when `id` is out of
    /// range; the caller should treat that as "leave the variable
    /// as-is" rather than padding the table (zonk takes `&mut`
    /// only because `find` needs it for path compression, not
    /// because it should mutate the table's domain).
    pub fn root_resolution_if_present(&mut self, id: TVarId) -> Option<Resolution> {
        let root = self.find_if_present(id)?;
        Some(self.cells[root as usize].clone())
    }

    /// Read the cell at `id` without chasing or compressing. Returns
    /// the literal `Resolution` stored there: `Link(parent)`,
    /// `Bound(_)`, or `Unbound`. `None` if `id` is past the high-
    /// water mark.
    ///
    /// The "one hop" primitive `RowType::apply_subst` needs: it
    /// resolves a row tail variable by looking up the immediate
    /// binding without recursing further. `zonk_row` mirrors that
    /// behaviour via this method so its row-tail output is
    /// bit-for-bit equivalent to `apply_subst`'s.
    pub fn peek(&self, id: TVarId) -> Option<&Resolution> {
        self.cells.get(id as usize)
    }

    /// Bind `id`'s root to the structured type `ty`. The root must
    /// currently be `Unbound`; binding an already-`Bound` root or a
    /// non-flex (skolem) is a caller bug. Trail-logs the prior
    /// `Unbound` state so a subsequent `restore` reverts the bind.
    ///
    /// Note: this does *not* do an occurs-check. The caller (`unify`
    /// in Step 2) is responsible for ensuring `ty` doesn't refer back
    /// to `id`'s root.
    ///
    /// Returns the variable's level, which the binding keeps: the caller
    /// lowers what `ty` reaches to it (`InferState::lower_levels`).
    pub fn bind(&mut self, id: TVarId, ty: Type) -> Level {
        self.bind_shared(id, Arc::new(ty))
    }

    /// [`Self::bind`] with a type already shared (the substitution
    /// holds the same `Arc`).
    pub fn bind_shared(&mut self, id: TVarId, ty: Arc<Type>) -> Level {
        let root = self.find(id);
        let prev = self.cells[root as usize].clone();
        let Resolution::Unbound { level, .. } = prev else {
            panic!("bind() called on non-Unbound root {prev:?}");
        };
        self.trail.push(Undo::Cell(root, prev));
        self.cells[root as usize] = Resolution::Bound { ty, level };
        level
    }

    /// Overwrite a root cell to `Bound(ty)`, regardless of its
    /// current state. Trail-logs the prior state so a subsequent
    /// `restore` reverts the change.
    ///
    /// This is the escape hatch for `InferState::rebind_var` —
    /// callers that need to *replace* an already-bound type rather
    /// than fail. Production code should prefer `bind`, which
    /// debug_asserts that the root is `Unbound` and so catches
    /// mistakes. Tests are the only other user.
    ///
    /// Panics in debug builds if `id` is not the root of its
    /// equivalence class — call `find(id)` first.
    ///
    /// The root keeps its level (free or bound), which is returned: the
    /// caller lowers what `ty` reaches to it.
    pub fn force_bind_root(&mut self, root: TVarId, ty: Type) -> Level {
        let prev = self.cells[root as usize].clone();
        let level = match prev {
            Resolution::Unbound { level, .. } | Resolution::Bound { level, .. } => level,
            Resolution::Link(_) => panic!("force_bind_root called on non-root"),
        };
        self.trail.push(Undo::Cell(root, prev));
        self.cells[root as usize] = Resolution::Bound {
            ty: Arc::new(ty),
            level,
        };
        level
    }

    /// Point `child`'s root cell at `parent`'s root, making the two
    /// equivalence classes one. Unlike [`Self::union`], this does
    /// not require either root to be `Unbound`: it's the right
    /// primitive for "two variables are aliases, and one already
    /// resolved" — the resolved side keeps its `Bound(_)` and the
    /// other side becomes a `Link` to it, so zonk follows exactly
    /// one source of truth per equivalence class.
    ///
    /// Both `child` and `parent` must be the result of a prior
    /// `find` (i.e. roots); calling with arbitrary ids is a caller
    /// bug. If they are already the same root the call is a no-op.
    /// Trail-logs the prior state of `child`.
    ///
    /// The class keeps the shallower of the two levels (as [`Self::union`]
    /// does): if that lowers a bound `parent`, its type is returned, for
    /// the caller to lower what it reaches to the class's new level.
    pub fn link_to_root(&mut self, child: TVarId, parent: TVarId) -> Option<(Arc<Type>, Level)> {
        if child == parent {
            return None;
        }
        let child_level = match &self.cells[child as usize] {
            Resolution::Unbound { level, .. } | Resolution::Bound { level, .. } => *level,
            Resolution::Link(_) => panic!("link_to_root: child {child} is not a root"),
        };
        debug_assert!(
            !matches!(self.cells[parent as usize], Resolution::Link(_)),
            "link_to_root: parent {} is not a root",
            parent
        );
        let prev = self.cells[child as usize].clone();
        self.trail.push(Undo::Cell(child, prev));
        self.cells[child as usize] = Resolution::Link(parent);
        self.lower_root(parent, child_level)
    }

    /// `id`'s class's root, found without path compression (so through
    /// `&self`). `None` for an id never allocated.
    pub fn root_of(&self, id: TVarId) -> Option<TVarId> {
        let mut cur = id;
        for _ in 0..=self.cells.len() {
            match self.cells.get(cur as usize)? {
                Resolution::Link(next) => cur = *next,
                _ => return Some(cur),
            }
        }
        None
    }

    /// The level of `id`'s class (see [`Self::root_level`]), found
    /// without path compression (so through `&self`). `None` for an id
    /// never allocated.
    pub fn level_of(&self, id: TVarId) -> Option<Level> {
        let mut cur = id;
        for _ in 0..=self.cells.len() {
            match self.cells.get(cur as usize)? {
                Resolution::Link(next) => cur = *next,
                Resolution::Unbound { level, .. } | Resolution::Bound { level, .. } => {
                    return Some(*level)
                }
            }
        }
        None
    }

    /// The level of a root: a free one's, or a bound one's (see
    /// [`Resolution::Bound`]).
    pub fn root_level(&self, root: TVarId) -> Level {
        match &self.cells[root as usize] {
            Resolution::Unbound { level, .. } | Resolution::Bound { level, .. } => *level,
            Resolution::Link(_) => panic!("root_level: {root} is not a root"),
        }
    }

    /// Lower `root`'s level to `level` if it is deeper. A bound root
    /// lowered gives back its type: what it reaches must be lowered too
    /// (the caller walks it). `None` when nothing more is to be done: the
    /// root was free, or already at `level` or shallower (and so,
    /// bound, is everything it reaches).
    pub fn lower_root(&mut self, root: TVarId, level: Level) -> Option<(Arc<Type>, Level)> {
        let prev = self.cells[root as usize].clone();
        match prev {
            Resolution::Unbound { level: own, rank } if own > level => {
                self.trail.push(Undo::Cell(root, prev));
                self.cells[root as usize] = Resolution::Unbound { level, rank };
                None
            }
            Resolution::Bound { level: own, ref ty } if own > level => {
                let ty = ty.clone();
                self.trail.push(Undo::Cell(root, prev));
                self.cells[root as usize] = Resolution::Bound {
                    ty: ty.clone(),
                    level,
                };
                Some((ty, level))
            }
            Resolution::Link(_) => panic!("lower_root: {root} is not a root"),
            _ => None,
        }
    }

    /// Record presence variable `id` as allocated at the current level
    /// (and any skipped before it, as the type parser's are).
    pub fn note_presence(&mut self, id: PVarId) {
        let needed = id as usize + 1;
        while self.presence_levels.len() < needed {
            self.presence_levels.push(self.current_level);
        }
    }

    /// A presence variable's level. One never allocated (a builtin's,
    /// baked into its type) is at the outermost level: never
    /// generalised.
    pub fn presence_level(&self, id: PVarId) -> Level {
        self.presence_levels.get(id as usize).copied().unwrap_or(0)
    }

    /// Mark a root (free or bound) generic: quantified by a scheme, or a
    /// binding reaching what one quantifies (see [`GENERIC_LEVEL`]). The
    /// only write that raises a level; trail-logged as any.
    pub fn mark_generic(&mut self, root: TVarId) {
        let prev = self.cells[root as usize].clone();
        let marked = match &prev {
            Resolution::Unbound { rank, .. } => Resolution::Unbound {
                level: GENERIC_LEVEL,
                rank: *rank,
            },
            Resolution::Bound { ty, .. } => Resolution::Bound {
                ty: ty.clone(),
                level: GENERIC_LEVEL,
            },
            Resolution::Link(_) => panic!("mark_generic: {root} is not a root"),
        };
        self.trail.push(Undo::Cell(root, prev));
        self.cells[root as usize] = marked;
    }

    /// Mark presence variable `id` generic (quantified by a scheme).
    pub fn mark_presence_generic(&mut self, id: PVarId) {
        self.note_presence(id);
        let own = self.presence_levels[id as usize];
        if own != GENERIC_LEVEL {
            self.trail.push(Undo::Presence(id, own));
            self.presence_levels[id as usize] = GENERIC_LEVEL;
        }
    }

    /// Lower presence variable `id`'s level to `level` if it is deeper.
    pub fn lower_presence(&mut self, id: PVarId, level: Level) {
        if let Some(own) = self.presence_levels.get_mut(id as usize) {
            if *own > level {
                self.trail.push(Undo::Presence(id, *own));
                *own = level;
            }
        }
    }

    /// A named type's level (see `named_levels`), if it was given one.
    pub fn named_level(&self, id: TypeId) -> Option<Level> {
        self.named_levels.get(&id).copied()
    }

    /// Give a named type a level, or lower the one it has to `level`.
    /// Whether its body must be lowered to `level` (it had no level, or
    /// a deeper one).
    pub fn lower_named(&mut self, id: TypeId, level: Level) -> bool {
        let prev = self.named_levels.get(&id).copied();
        if prev.is_some_and(|own| own <= level) {
            return false;
        }
        self.trail.push(Undo::Named(id, prev));
        self.named_levels.insert(id, level);
        true
    }

    /// Union the equivalence classes of `a` and `b`. Both must be
    /// `Unbound` roots after `find`; if either is `Bound`, the
    /// caller should be calling [`VarTable::bind`] on the other
    /// against the bound type instead.
    ///
    /// Implements union-by-rank: the lower-rank tree becomes a
    /// `Link` to the higher-rank one; equal-rank breaks bumps the
    /// survivor's rank. The surviving root keeps the *minimum* of
    /// the two levels — Rémy's "level adjustment" rule, since the
    /// shared equivalence class outlives the deeper binder.
    pub fn union(&mut self, a: TVarId, b: TVarId) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return;
        }
        let (la, ranka) = match self.cells[ra as usize] {
            Resolution::Unbound { level, rank } => (level, rank),
            ref other => panic!("union() on non-Unbound root: {:?}", other),
        };
        let (lb, rankb) = match self.cells[rb as usize] {
            Resolution::Unbound { level, rank } => (level, rank),
            ref other => panic!("union() on non-Unbound root: {:?}", other),
        };
        let merged_level = la.min(lb);
        let (winner, loser, new_rank) = match ranka.cmp(&rankb) {
            std::cmp::Ordering::Less => (rb, ra, rankb),
            std::cmp::Ordering::Greater => (ra, rb, ranka),
            std::cmp::Ordering::Equal => (ra, rb, ranka.saturating_add(1)),
        };
        // Log both prior states then write.
        let prev_loser = self.cells[loser as usize].clone();
        self.trail.push(Undo::Cell(loser, prev_loser));
        self.cells[loser as usize] = Resolution::Link(winner);
        let prev_winner = self.cells[winner as usize].clone();
        self.trail.push(Undo::Cell(winner, prev_winner));
        self.cells[winner as usize] = Resolution::Unbound {
            level: merged_level,
            rank: new_rank,
        };
    }

    /// Save a point on the trail. Pass the returned mark to
    /// [`VarTable::restore`] to revert all subsequent mutations.
    pub fn snapshot(&self) -> TrailMark {
        TrailMark(self.trail.len())
    }

    /// Roll back to `mark`. Undoes every mutation made after the
    /// snapshot, in reverse order. Cheap: O(rolled-back-mutations).
    ///
    /// Cells allocated after the snapshot remain (their id is the
    /// caller's; we can't safely free them without breaking
    /// references the caller might still hold). They'll be `Unbound`
    /// again because their initial state was `Unbound` and there
    /// were no mutations to undo.
    pub fn restore(&mut self, mark: TrailMark) {
        let TrailMark(target) = mark;
        debug_assert!(
            target <= self.trail.len(),
            "restore mark {} is past current trail length {}",
            target,
            self.trail.len()
        );
        self.floor = self.floor.min(target);
        while self.trail.len() > target {
            match self.trail.pop().expect("trail not empty") {
                Undo::Cell(id, prev) => self.cells[id as usize] = prev,
                Undo::Presence(id, prev) => self.presence_levels[id as usize] = prev,
                Undo::Named(id, Some(prev)) => {
                    self.named_levels.insert(id, prev);
                }
                Undo::Named(id, None) => {
                    self.named_levels.remove(&id);
                }
            }
        }
    }

    /// Drop the trail, committing all mutations so far. After this,
    /// `snapshot()` returns a mark to the empty trail. Called by the
    /// inference driver at top-level boundaries where rollback is
    /// no longer needed (see plan § 9 "memory" risk and OCaml's
    /// reset between top-level definitions).
    pub fn commit_trail(&mut self) {
        self.trail.clear();
        self.floor = 0;
    }

    /// A mark of what the table is now, for [`Self::restored_below`].
    /// (One reader keeps one: taking a mark forgets the restores since
    /// the last.)
    pub fn watch_mark(&mut self) -> usize {
        self.floor = self.trail.len();
        self.floor
    }

    /// Whether a restore since the last [`Self::watch_mark`] went below
    /// `mark`, undoing what was written before it. Otherwise every cell
    /// changed since `mark` was written since, and is one a reader
    /// finds changed (`is_free_root`): nothing undone brings back what
    /// was before the mark.
    pub fn restored_below(&self, mark: usize) -> bool {
        self.floor < mark
    }

    /// Whether `id` is a root of a class, free.
    pub fn is_free_root(&self, id: TVarId) -> bool {
        matches!(
            self.cells.get(id as usize),
            Some(Resolution::Unbound { .. })
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Type;

    fn ty_number() -> Type {
        Type::Number
    }
    fn ty_string() -> Type {
        Type::String
    }

    /// `fresh` returns dense, monotonic ids and creates `Unbound`
    /// cells at the current level.
    #[test]
    fn fresh_allocates_dense_unbound_at_current_level() {
        let mut t = VarTable::new();
        assert_eq!(t.fresh(), 0);
        assert_eq!(t.fresh(), 1);
        assert_eq!(t.fresh(), 2);
        assert_eq!(t.len(), 3);
        for id in 0..3 {
            match t.root_resolution(id) {
                Resolution::Unbound { level, rank } => {
                    assert_eq!(level, 0);
                    assert_eq!(rank, 0);
                }
                other => panic!("expected Unbound, got {:?}", other),
            }
        }
    }

    /// `bind` writes through `find`: a chain α → β → γ all resolve
    /// to the same bound type after binding the root.
    #[test]
    fn bind_propagates_through_chain() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let b = t.fresh();
        let c = t.fresh();
        // Manually wire a chain. In production this happens via `union`,
        // but the test wants to exercise `find`'s compression.
        t.union(a, b);
        t.union(b, c);
        t.bind(a, ty_number());
        for id in [a, b, c] {
            match t.root_resolution(id) {
                Resolution::Bound { ty, .. } => assert_eq!(*ty, ty_number()),
                other => panic!("expected Bound(Number), got {:?}", other),
            }
        }
    }

    /// `find` compresses paths: a deep chain becomes a flat fan
    /// after the first lookup.
    #[test]
    fn find_compresses_path() {
        let mut t = VarTable::new();
        let ids: Vec<_> = (0..10).map(|_| t.fresh()).collect();
        // Build α0 → α1 → α2 → ... → α9 (chain of unions).
        for i in 0..ids.len() - 1 {
            t.union(ids[i], ids[i + 1]);
        }
        let root = t.find(ids[0]);
        // After find, every node on the path should be a Link directly to root,
        // or be the root itself.
        for &id in &ids {
            if id == root {
                continue;
            }
            match t.cell(id) {
                Resolution::Link(target) => assert_eq!(
                    *target, root,
                    "node {} should point directly at root {} after compression",
                    id, root
                ),
                other => panic!("expected Link, got {:?}", other),
            }
        }
    }

    /// `union` survives equal-rank merge: the rank goes up by one.
    #[test]
    fn union_equal_rank_bumps_rank() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let b = t.fresh();
        // Both rank 0. After union, the survivor has rank 1.
        t.union(a, b);
        let root = t.find(a);
        match t.cell(root) {
            Resolution::Unbound { rank, .. } => assert_eq!(*rank, 1),
            other => panic!("expected Unbound rank=1, got {:?}", other),
        }
    }

    /// `union` keeps the smaller of the two levels (Rémy).
    #[test]
    fn union_keeps_min_level() {
        let mut t = VarTable::new();
        t.current_level = 5;
        let deep = t.fresh();
        t.current_level = 2;
        let shallow = t.fresh();
        t.union(deep, shallow);
        let root = t.find(deep);
        match t.cell(root) {
            Resolution::Unbound { level, .. } => assert_eq!(*level, 2),
            other => panic!("expected Unbound level=2, got {:?}", other),
        }
    }

    /// `snapshot` + `restore` undoes a bind.
    #[test]
    fn restore_undoes_bind() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let mark = t.snapshot();
        t.bind(a, ty_number());
        assert!(matches!(t.root_resolution(a), Resolution::Bound { .. }));
        t.restore(mark);
        assert!(matches!(t.root_resolution(a), Resolution::Unbound { .. }));
    }

    /// `snapshot` + `restore` undoes a chain of unions and binds.
    #[test]
    fn restore_undoes_union_and_bind() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let b = t.fresh();
        let c = t.fresh();
        let mark = t.snapshot();
        t.union(a, b);
        t.union(b, c);
        t.bind(a, ty_string());
        // All three resolve to String now.
        for &id in &[a, b, c] {
            assert!(matches!(t.root_resolution(id), Resolution::Bound { .. }));
        }
        t.restore(mark);
        // All three are independent Unbound again.
        for &id in &[a, b, c] {
            assert!(matches!(t.root_resolution(id), Resolution::Unbound { .. }));
        }
        // And distinct: find returns the id itself.
        assert_eq!(t.find(a), a);
        assert_eq!(t.find(b), b);
        assert_eq!(t.find(c), c);
    }

    /// Path compression *inside* a snapshotted region is also rolled
    /// back. Without this, a compression performed speculatively
    /// would leave a stale `Link` pointing at a resurrected `Unbound`
    /// after rollback. (OCaml's `btype.ml` does exactly this; the
    /// test pins that we match.)
    #[test]
    fn restore_undoes_path_compression() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let b = t.fresh();
        let c = t.fresh();
        // Build a chain a→b→c without going through find.
        t.union(a, b);
        let mark = t.snapshot();
        t.union(b, c); // now there's an even longer chain to compress
                       // Force a find that triggers compression inside the snapshot.
        let _ = t.find(a);
        // Restore should revert both the union and the compression.
        t.restore(mark);
        // After restore, a and b are still merged (pre-snapshot), but
        // c is independent again.
        assert_eq!(t.find(a), t.find(b));
        assert_ne!(t.find(a), t.find(c));
    }

    /// `commit_trail` makes a prior `snapshot` un-restorable. After
    /// commit, `snapshot()` returns a mark to the empty trail.
    #[test]
    fn commit_trail_drops_history() {
        let mut t = VarTable::new();
        let a = t.fresh();
        let mark = t.snapshot();
        t.bind(a, ty_number());
        t.commit_trail();
        // Mark is now stale; restoring to it should do nothing
        // because the trail is empty (the mark length 0 matches).
        t.restore(mark);
        assert!(matches!(t.root_resolution(a), Resolution::Bound { .. }));
    }

    /// A binding keeps the variable's level (what its type reaches is
    /// lowered to it by the caller), and a rebinding keeps it too.
    #[test]
    fn bind_keeps_the_variables_level() {
        let mut t = VarTable::new();
        t.push_level();
        t.push_level();
        let a = t.fresh();
        assert_eq!(t.bind(a, ty_number()), 2);
        assert_eq!(t.root_level(a), 2);
        assert_eq!(t.force_bind_root(a, ty_string()), 2);
        assert_eq!(t.level_of(a), Some(2));
    }

    /// Lowering a free root lowers it; a bound one hands back its type
    /// (to be walked); one already shallow enough is left, and so is
    /// what it reaches (the walk's cut).
    #[test]
    fn lower_root_lowers_and_cuts() {
        let mut t = VarTable::new();
        t.current_level = 3;
        let a = t.fresh();
        let b = t.fresh();
        t.bind(b, ty_number());
        assert!(t.lower_root(a, 1).is_none());
        assert_eq!(t.root_level(a), 1);
        let (ty, level) = t
            .lower_root(b, 2)
            .expect("a bound root lowered gives its type");
        assert_eq!((&*ty, level), (&ty_number(), 2));
        assert_eq!(t.root_level(b), 2);
        assert!(t.lower_root(b, 2).is_none(), "already at the level: cut");
        assert!(t.lower_root(a, 2).is_none());
        assert_eq!(t.root_level(a), 1, "lowering never raises");
    }

    /// Linking keeps the shallower level, and a bound parent lowered by
    /// it hands back its type.
    #[test]
    fn link_keeps_the_shallower_level() {
        let mut t = VarTable::new();
        t.current_level = 1;
        let shallow = t.fresh();
        t.current_level = 4;
        let deep = t.fresh();
        t.bind(deep, ty_number());
        let lowered = t.link_to_root(shallow, deep);
        assert_eq!(lowered.map(|(_, l)| l), Some(1));
        assert_eq!(t.level_of(shallow), Some(1));
        assert_eq!(t.level_of(deep), Some(1));
    }

    /// A rollback restores levels with bindings: of cells, presence
    /// variables and named types.
    #[test]
    fn restore_undoes_lowering() {
        let mut t = VarTable::new();
        t.current_level = 3;
        let a = t.fresh();
        t.note_presence(0);
        assert!(t.lower_named(7, 3));
        let mark = t.snapshot();
        t.lower_root(a, 1);
        t.lower_presence(0, 0);
        assert!(t.lower_named(7, 2));
        assert!(t.lower_named(8, 1));
        assert_eq!(
            (t.root_level(a), t.presence_level(0), t.named_level(7)),
            (1, 0, Some(2))
        );
        t.restore(mark);
        assert_eq!(t.root_level(a), 3);
        assert_eq!(t.presence_level(0), 3);
        assert_eq!(t.named_level(7), Some(3));
        assert_eq!(t.named_level(8), None);
    }

    /// Taking a bound type out (`zonk`) and putting it back keeps the
    /// root's level.
    #[test]
    fn take_and_restore_bound_keep_the_level() {
        let mut t = VarTable::new();
        t.current_level = 2;
        let a = t.fresh();
        t.bind(a, ty_number());
        let ty = t.take_bound(a).expect("bound");
        t.restore_bound(a, ty);
        assert_eq!(t.bound_at(a).map(|(_, l)| l), Some(2));
    }

    /// Skolems are never in the table — only flex variables. This
    /// is a documentation test: we don't enforce it at the type
    /// level (the table indexes by `TVarId`, not `TVarName`), but the
    /// invariant is that callers only `fresh()` for flex variables
    /// and look up flex variables via their id. The cells store no
    /// skolem state.
    #[test]
    fn table_only_stores_flex_variables() {
        let mut t = VarTable::new();
        let _a = t.fresh();
        let _b = t.fresh();
        // No constructor for "skolem cell"; the invariant is satisfied
        // by construction.
        assert_eq!(t.len(), 2);
    }
}

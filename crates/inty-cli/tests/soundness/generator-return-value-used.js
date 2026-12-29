// inty: accept
// What a generator returns is the last `next()`'s `value`, and what a
// `yield*` of it gives.
function* g() { yield 1; return "end"; }
function* h() { const s = yield* g(); yield s.length; }
let sum = 0;
for (const x of h()) sum += x;
const v = g().next().value;
(typeof v === "number" ? v + sum : 0).toFixed(1);

// inty: reject
// `yield*` of a generator that already ended gives `undefined`.
function* a() { yield 1; return "s"; }
function* b() { const it = a(); yield* it; const r = yield* it; r.length; }
for (const x of b()) {}

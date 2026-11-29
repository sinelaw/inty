// inty: reject
// A line break after `yield` ends the statement (ASI): this is `yield;`
// followed by `1;`, so the generator yields `undefined`.
function* g() { yield
1; }
for (const x of g()) x.toFixed(1);

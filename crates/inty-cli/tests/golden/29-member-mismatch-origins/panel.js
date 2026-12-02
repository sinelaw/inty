// `source.count * 2` reads `count` as a number.
// It holds `undefined` until a `Counter` is made, so a read tests it first.
let source;
function got() {
  const w = source;
  if (w === undefined) { throw "unset"; }
  return w;
}
export class Counter {
  constructor(s) { source = s; }
  total() { const source = got(); return source.count * 2; }
}

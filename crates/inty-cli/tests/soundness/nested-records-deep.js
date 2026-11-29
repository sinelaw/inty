// inty: accept
// A record nesting the one before it twice, 24 deep: as a tree, 2^24
// copies of `{v}`; each binding's type is held through a variable, so
// every use shares it and `mk` stays polymorphic (main gave it up as too
// large to write out, monomorphic, and rejected the second call).
function mk(v) {
  const a0 = { v: v };
  const a1 = { x: a0, y: a0 };
  const a2 = { x: a1, y: a1 };
  const a3 = { x: a2, y: a2 };
  const a4 = { x: a3, y: a3 };
  const a5 = { x: a4, y: a4 };
  const a6 = { x: a5, y: a5 };
  const a7 = { x: a6, y: a6 };
  const a8 = { x: a7, y: a7 };
  const a9 = { x: a8, y: a8 };
  const a10 = { x: a9, y: a9 };
  const a11 = { x: a10, y: a10 };
  const a12 = { x: a11, y: a11 };
  const a13 = { x: a12, y: a12 };
  const a14 = { x: a13, y: a13 };
  const a15 = { x: a14, y: a14 };
  const a16 = { x: a15, y: a15 };
  const a17 = { x: a16, y: a16 };
  const a18 = { x: a17, y: a17 };
  const a19 = { x: a18, y: a18 };
  const a20 = { x: a19, y: a19 };
  const a21 = { x: a20, y: a20 };
  const a22 = { x: a21, y: a21 };
  const a23 = { x: a22, y: a22 };
  const a24 = { x: a23, y: a23 };
  return a24;
}
console.log(mk(1).x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.v.toFixed(0));
console.log(mk("s").x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.x.v.length);

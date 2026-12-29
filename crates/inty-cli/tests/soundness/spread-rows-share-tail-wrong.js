// inty: reject
// As in spread-rows-share-tail.js: `C`'s `side` can't be both a String and a
// Number.
/** function mk<U>(o: { u: U, s: String }) => {u: U} */
function mk(o) { return { u: o.u }; }
const kit = (U, C) => {
  const F = { near: 1, ...U };
  C.side.toFixed(1);
  return [mk({ u: F, ...C, s: "a" }), mk({ u: { ...F, near: 2 }, ...C, s: "b" })];
};
console.log(kit({ far: 5 }, { s: "", side: "x" })[1].u.near);

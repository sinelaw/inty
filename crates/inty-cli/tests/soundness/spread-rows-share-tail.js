// inty: accept
// `F` holds all of `U`, and both literals end in what is left of `C`: the
// check of the second call must come to an end.
/** function mk<U>(o: { u: U, s: String }) => {u: U} */
function mk(o) { return { u: o.u }; }
const kit = (U, C) => {
  const F = { near: 1, ...U };
  return [mk({ u: F, ...C, s: "a" }), mk({ u: { ...F, near: 2 }, ...C, s: "b" })];
};
console.log(typeof kit, mk({ u: 1, s: "" }).u);

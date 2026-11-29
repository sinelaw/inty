// inty: reject
// A `const` inside a function isn't generalised over the variables of the
// function's parameter: they are the environment's. Quantified, the
// annotation would fix an instance and leave `f`'s parameter open, so `f`
// would take a string and return it as a number.
function f(x) {
  const g = () => x;
  /** const n: Number */
  const n = g();
  return n;
}
f("str").toFixed(0);

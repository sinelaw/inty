// inty: reject
// A group nested in a function isn't generalised over what the function's
// parameter holds.
function wrap(x) {
  function a() { return b(); }
  function b() { return x; }
  /** const n: Number */
  const n = a();
  return n;
}
wrap("s").toFixed(0);

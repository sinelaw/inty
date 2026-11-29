// inty: reject
// An element read off a parameter is as fixed as the parameter (the
// container decides it): `get` isn't generalised over it.
function f(o) {
  const get = (k) => o[k];
  /** const n: Number */
  const n = get(0);
  return n;
}
f(["s"]).toFixed(0);

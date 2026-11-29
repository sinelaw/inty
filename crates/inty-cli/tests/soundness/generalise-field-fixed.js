// inty: reject
// A field read off a parameter's object is as fixed as the object.
function f(o) {
  const get = () => o.v;
  /** const n: Number */
  const n = get();
  return n;
}
f({ v: "s" }).toFixed(0);

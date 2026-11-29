// inty: accept
// A method returning its own object: the object reaches itself through
// the method's receiver. Each call of `wrap` has its own.
function wrap(x) { const o = { v: x, me() { return this; } }; return o; }
wrap(1).me().v.toFixed(0);
wrap("s").me().v.toUpperCase();

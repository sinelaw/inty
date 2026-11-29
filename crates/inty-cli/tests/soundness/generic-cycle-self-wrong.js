// inty: reject
// Through the cycle, each instance keeps its own type: `wrap("s")`'s
// object holds a string.
function wrap(x) { const o = { v: x, me() { return this; } }; return o; }
wrap(1).me().v.toFixed(0);
wrap("s").me().v.toFixed(0);

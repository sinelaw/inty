// inty: reject
// What an expression statement puts into a binding is the binding's, not
// the statement's: the identity pushed is one function of one type, so
// `get` isn't generalised over its type.
const fns = [];
fns.push((x) => x);
const get = () => fns[0];
get()(1).toFixed(0);
get()("s").toFixed(0);

// inty: reject
// Each instance of the factory is still one type: the object made with a
// string gives a string.
const mk = (x) => ({ v: x, get() { return this.v; } });
mk(1).get().toFixed(0);
mk("s").get().toFixed(0);

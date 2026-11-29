// inty: accept
// An object a factory makes, with a method reading `this`: the method's
// receiver closes a cycle back to the object, through the factory's type
// variable. Each call of the factory is an instance with its own: the
// cycle is copied with the variable, not shared by every instance.
const mk = (x) => ({ v: x, get() { return this.v; } });
mk(1).get().toFixed(0);
mk("s").get().toUpperCase();

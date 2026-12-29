// inty: reject
// A spread copies an instance's own properties, not its class's methods.
class Vec {
  constructor(x) { this.x = x; }
  scale(k) { this.x *= k; }
  static of(x) { return new Vec(x); }
}
const v = { ...Vec.of(2) };
v.scale(3);

// inty: reject
// `m` reads a field the constructor hasn't set yet.
class C {
  constructor() { this.a = 1; this.m(); this.s = "s"; }
  m() { return this.s.length; }
}
new C();

// inty: reject
// `f` is null when `g` is made, and a number when it runs.
class C {
  constructor() { this.f = "s"; const g = () => this.f.length.toFixed(); this.f = null; this.g = [g]; }
}
new C().g[0]();

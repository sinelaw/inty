// inty: accept
// After its last field is set, a constructor may use the whole instance.
class Car {
  constructor(xs) {
    this.xs = xs;
    const n = this.n = xs.length;
    this.a = this.b = n * 2;
    for (const x of xs) this.a += x;
    [this.a, this.b] = [this.b, this.a];
    this.reset();
  }
  reset() { this.b = 0; }
}
const c = new Car([1, 2]);
(c.a + c.b + c.n).toFixed(1);

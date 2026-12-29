// inty: accept
// A constructor's arrow function reads a field set before it, now or later.
class Pipes {
  scale = 2;
  constructor(n) {
    this.n = n; this.xs = [];
    const add = v => { this.xs.push(v * this.n); return this.xs.length - 1; };
    this.first = add(3);
    this.all = [1, 2, 3].map(i => i * this.n * this.scale);
    [1, 2].forEach((c, i) => { this.xs[i] = c; });
    this.later = [() => this.xs.length + this.n];
    this.end = 0;
  }
  grow() { this.n += 1; this.xs = [4]; }
}
const p = new Pipes(2);
p.grow();
(p.later[0]() + p.all[0] + p.first).toFixed(1);

// inty: accept
// A class made in a constructor has its own `this`. A `const` of what is
// made of a class isn't the class.
class Outer {
  constructor(n) {
    class Tick { constructor(k) { this.k = k; } next() { return this.k + 1; } }
    this.first = new Tick(n).next();
    const Tock = class { constructor(k) { this.k = k; } next() { return this.k + 2; } };
    this.make = [k => { class In { constructor() { this.z = k; } } return new In().z; }];
    this.last = new Tock(this.first).next();
  }
}
const made = class { static make() { return 5; } }
  .make();
const later = () => new Late().m();
const Late = class { m() { return 1; } };
outer: while (new (class { m() { return true; } })().m()) { while (true) break outer; }
const api = { default: class { m() { return 1; } }, new: class { m() { return 2; } } };
(new Outer(1).last + made + later() + new api.default().m() + new api.new().m()).toFixed(1);

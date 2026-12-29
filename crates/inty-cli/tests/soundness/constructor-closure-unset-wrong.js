// inty: reject
// `later` isn't set when the function runs.
class C {
  constructor() { this.a = [1].map(() => this.later.length); this.later = "s"; }
}
new C();

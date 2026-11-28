// Typed arrays: fixed-length arrays of int32, uint8 or float64.
function histogram(xs, buckets) {
  const h = new Int32Array(buckets);
  for (let i = 0; i < xs.length; i++) h[xs[i] % buckets] += 1;
  return h;
}
const h = histogram([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 4);
let line = "";
for (let i = 0; i < h.length; i++) line = line + String(h[i]) + " ";
console.log(line);

// A store wraps as ToInt32 / ToUint8 do.
const w = new Int32Array(3);
w[0] = 2147483647;
w[0] += 1;
w[1] = 2147483647 + 1;
w[2] = -7;
console.log(w[0] + w[1] + w[2]);
const bytes = Uint8Array.from([1, 2, 300, -1]);
bytes[0] |= 6;
bytes[1] ^= 3;
bytes[1] -= 5;
console.log(bytes[0] + bytes[1] + bytes[2] + bytes[3]);

// Float64Array, in a record, filled.
const holder = { data: new Float64Array(2).fill(0.5), name: "x" };
holder.data[0] += 1.25;
holder.data[1] = holder.data[0] * 2;
holder.data[1] /= 4;
console.log(holder.data[0] + holder.data[1]);
console.log(Float64Array.from([0.25, 2]).length);

// Identity and null, like any object.
/** const maybe: Int32Array | Null */
const maybe = h.length > 10 ? h : null;
console.log(maybe === null);
console.log(h === h);
console.log(typeof h);

// Any number can be stored: an integer array wraps it as ToInt32 does.
const wrapI32 = new Int32Array(3);
wrapI32[0] = 1.5;
wrapI32[1] = -2.7;
wrapI32[2] = 4294967296 + 5;
const wrapU8 = new Uint8Array(2);
wrapU8[0] = 300.9;
wrapU8[1] = -1;
console.log(wrapI32[0] + wrapI32[1] + wrapI32[2] + wrapU8[0] + wrapU8[1]);

// The other integer kinds wrap to their own bits; a Uint8ClampedArray
// clamps, rounding half to even.
const i8 = new Int8Array(3);
i8[0] = 200;
i8[1] = -129.5;
i8[2] = 7;
i8[2] += 125;
const u16 = Uint16Array.from([65537, -1]);
const i16 = new Int16Array(2);
i16[0] = 40000;
i16[1] = 3;
i16[1] -= 5;
const u32 = new Uint32Array(2);
u32[0] = -1;
u32[1] = 4294967295;
u32[1] += 2;
console.log(String(i8[0] + i8[1] + i8[2]) + " " + String(u16[0] + u16[1]) + " " + String(i16[0] + i16[1]) + " " + String(u32[0] + u32[1]));
const c8 = new Uint8ClampedArray(5);
c8[0] = -5;
c8[1] = 300;
c8[2] = 1.5;
c8[3] = 2.5;
c8[4] = 0.4;
console.log(String(c8[0]) + " " + String(c8[1]) + " " + String(c8[2]) + " " + String(c8[3]) + " " + String(c8[4]));
console.log(new Float32Array(3).length + Uint32Array.from([1, 2]).length);
// `T.from` stores each number as a store does: clamped, or its low bits
// (ToInt32 first: a float out of an integer's range included).
const clampedFrom = Uint8ClampedArray.from([300, -5, 2, 2.5, 3.5]);
console.log(String(clampedFrom[0]) + " " + String(clampedFrom[1]) + " " + String(clampedFrom[2]) + " " + String(clampedFrom[3]) + " " + String(clampedFrom[4]));
const wrappedFrom = Int8Array.from([200, -129, 3]);
console.log(String(wrappedFrom[0]) + " " + String(wrappedFrom[1]) + " " + String(wrappedFrom[2]));
const lowBits = Uint8Array.from([256.7, -1.5, 1e10]);
console.log(String(lowBits[0]) + " " + String(lowBits[1]) + " " + String(lowBits[2]));
const u32From = Uint32Array.from([-1, 4294967297.5]);
console.log(String(u32From[0]) + " " + String(u32From[1]));

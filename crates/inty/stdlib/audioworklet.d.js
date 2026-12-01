// inty stdlib: the AudioWorkletGlobalScope — the globals of the module an
// `AudioContext.audioWorklet.addModule(url)` loads. Not loaded by
// default; check such a module with `inty --lib builtin:audioworklet`.
//
// A processor extends `AudioWorkletProcessor` (its `port` talks to the
// `AudioWorkletNode` on the main thread; every message on it is an `M`)
// and is registered by name, a class with a body:
//
//     class Gain extends AudioWorkletProcessor {
//         constructor() { super(); this.gain = 1; }
//         process(inputs, outputs) { return true; }
//     }
//     registerProcessor("gain", Gain);
//
// (or an external class, `/** class Gain extends AudioWorkletProcessor {
// gain: Number } */ class Gain;`).

// `port` is an accessor of the prototype (a store to it throws).
/** class AudioWorkletProcessor<M> { proto readonly port: MessagePort<M> } */
class AudioWorkletProcessor;

/** const registerProcessor: <P>(name: String, processorCtor: P) => Undefined */
const registerProcessor;

/** const sampleRate: Number */
const sampleRate;

/** const currentTime: Number */
const currentTime;

/** const currentFrame: Number */
const currentFrame;

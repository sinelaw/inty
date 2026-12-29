// inty: accept
// inty: no-run: a browser page
// What a game on a page asks of the browser.
const coarse = matchMedia("(pointer: coarse)").matches || (navigator.hardwareConcurrency || 8) <= 4;
const wide = matchMedia("(min-width: 700px)");
wide.addEventListener("change", e => { if (e.matches && e.target.matches) scrollTo(0, 0); });
wide.onchange = null;
const load = url => new Promise((ok, no) => { const i = new Image(); i.onload = () => ok(i); i.onerror = () => { i.onerror = null; no(new Error(url)); }; i.src = url; });
const picture = document.createElement("canvas");
const pen = picture.getContext("2d", { willReadFrequently: true });
if (pen) {
  const dots = pen.createImageData(8, 8);
  dots.data[0] = coarse ? 1 : 255;
  pen.putImageData(dots, 0, 0);
}
load("a.webp").then(i => { if (pen) pen.drawImage(i, 0, 0, i.naturalWidth, 8); });
const size = () => { picture.width = innerWidth * devicePixelRatio; picture.height = innerHeight * devicePixelRatio; };
addEventListener("resize", size);
addEventListener("keydown", e => { if (e.code === "KeyR" && !e.repeat) removeEventListener("resize", size); }, { passive: true });
document.body.insertAdjacentHTML("beforeend", "<p>hello</p>");
document.fonts.load("500 20px Jost").then(faces => size());
addEventListener("gamepadconnected", e => { console.log(e.gamepad.id); });
const pad = navigator.getGamepads().find(p => p !== null && p.connected);
const steer = pad ? pad.axes[0] : 0;
navigator.wakeLock?.request("screen").then(lock => { lock.onrelease = null; });
function voice(A) {
  const filter = A.createBiquadFilter(), late = A.createDelay(1), side = A.createStereoPanner(), shape = A.createWaveShaper();
  filter.type = "lowpass"; filter.frequency.value = 900; filter.Q.value = .7;
  late.delayTime.value = .02; side.pan.value = -.5; shape.curve = new Float32Array(9);
  const room = A.createConvolver(); room.normalize = false; room.buffer = A.createBuffer(1, 128, A.sampleRate);
  const lid = A.createDynamicsCompressor(); lid.threshold.value = -9; lid.ratio.value = 4;
  const old = A.createScriptProcessor(2048, 1, 2);
  old.onaudioprocess = e => { e.outputBuffer.getChannelData(0)[0] = 0; };
  old.onaudioprocess = null;
  filter.connect(late).connect(side).connect(shape).connect(room).connect(lid).connect(A.destination);
}
voice(new AudioContext());

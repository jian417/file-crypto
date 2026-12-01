// 打包：把 core.js + 7z-wasm(UMD) + wasm(Base64) 内联进单个 HTML
const fs = require("fs");
const path = require("path");

const SRC = __dirname;
const OUT = path.join(SRC, "..", "多格式在线解压.html");

const template = fs.readFileSync(path.join(SRC, "template.html"), "utf8");
const core = fs.readFileSync(path.join(SRC, "core.js"), "utf8");
const umd = fs.readFileSync(path.join(SRC, "vendor", "7zz.umd.js"), "utf8");
const wasm = fs.readFileSync(path.join(SRC, "vendor", "7zz.wasm"));
const wasmB64 = wasm.toString("base64");

const escScript = (s) => s.replace(/<\/script/gi, "<\\/script");

let html = template;
html = html.replace("/*__CORE_JS__*/", () => escScript(core));
html = html.replace("/*__SEVENZIP_UMD__*/", () => escScript(umd));
html = html.replace("__WASM_BASE64__", () => wasmB64);

fs.writeFileSync(OUT, html);
console.log("built:", OUT);
console.log("bytes:", Buffer.byteLength(html, "utf8"));

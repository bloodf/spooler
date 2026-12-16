// Page-test helpers for the scripted OrcaSlicer host. Chrome comes from the shared launcher in ui-foundation
// (one browser per run, at most 4 on the machine, --use-mock-keychain --password-store=basic, cleanup on any exit).
export { launch, workers } from '@orca-plugins/ui-foundation/testing/chrome.mjs';

export const CSP = "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; img-src data:; connect-src 'none'; font-src data:";

/** Installed before the page's own scripts: a scripted OrcaSlicer bridge plus probes for CSP, errors and rejections. */
export const MOCK_HOST = `
window.__t = { sent: [], handler: null, submits: [], violations: [], rejections: [], errors: [], acks: new Set(), seq: 0 };
window.orca = {
  postMessage(m) { __t.sent.push(JSON.parse(JSON.stringify(m))); },
  onMessage(h) { __t.handler = h; },
  submit(r) { __t.submits.push(JSON.parse(JSON.stringify(r))); },
};
document.addEventListener('securitypolicyviolation', e => __t.violations.push(e.violatedDirective + ' ' + e.blockedURI));
window.addEventListener('unhandledrejection', e => __t.rejections.push(String(e.reason && e.reason.message || e.reason)));
window.addEventListener('error', e => __t.errors.push(String(e.message)));
`;

/** Scenario helpers, evaluated in the page before each scenario body. */
export const HELPERS = `
const doc = document;
const sleep = ms => new Promise(r => setTimeout(r, ms));
const frame = () => new Promise(r => requestAnimationFrame(() => r()));
async function settle() { await sleep(0); await frame(); await frame(); await sleep(30); }
async function until(test, what, ms = 4000) { const end = performance.now() + ms; while (!test()) { if (performance.now() > end) throw new Error('timed out: ' + (what || test)); await sleep(20); } }
function assert(c, what) { if (!c) throw new Error('assertion failed: ' + what); }
function eq(a, b, what) { const x = JSON.stringify(a), y = JSON.stringify(b); if (x !== y) throw new Error(what + ': ' + x + ' !== ' + y); }
const sent = () => __t.sent;
const last = (type, cmd) => [...__t.sent].reverse().find(m => m.type === type && (cmd === undefined || m.cmd === cmd));
const cmds = name => __t.sent.filter(m => m.type === 'cmd' && m.cmd === name);
async function post(m) { if (!__t.handler) await until(() => __t.handler, 'bridge handler'); __t.handler(JSON.parse(JSON.stringify(m))); await settle(); }
const reply = (msg, result) => post({ type: 'reply', id: msg.id, result });
const fail = (msg, error, extra) => post({ type: 'reply', id: msg.id, error, ...(extra || {}) });
const q = (sel, root = document) => root.querySelector(sel);
const qa = (sel, root = document) => [...root.querySelectorAll(sel)];
const byTest = name => document.querySelector('[data-test="' + name + '"]');
const text = el => (el ? el.textContent.replace(/\\s+/g, ' ').trim() : '');
const btn = (label, root = document) => qa('button', root).find(b => text(b) === label || b.getAttribute('aria-label') === label);
const dialogEl = () => document.querySelector('.oui-dialog');
const dialogOpen = () => !!dialogEl();
// Settings show one section at a time (OuiSettings tabs): acting on a field in another section opens its tab first, as a user would.
async function reveal(el) { const sec = el && el.closest && el.closest('.oui-settings-body [hidden]'); if (!sec) return;
  const tab = document.querySelector('.oui-settings-link[data-section="' + CSS.escape(sec.id) + '"]'); if (tab) { tab.click(); await settle(); } }
async function click(el) { assert(el, 'element to click'); await reveal(el); el.click(); await settle(); }
let __n = 0;
async function cdp(req) { const id = 'r' + (++__n); __cdp(JSON.stringify({ ...req, id })); await until(() => __t.acks.has(id), 'cdp ' + req.op); await settle(); }
async function type(el, value) { assert(el, 'element to type into'); await reveal(el); el.focus(); if (el.select) el.select(); await cdp({ op: 'key', key: 'Backspace' }); if (value !== '') await cdp({ op: 'type', text: value }); }
const press = (key, shift) => cdp({ op: 'key', key, shift: !!shift });
// A real click at the element's centre. It is scrolled into view only when its centre can't be clicked where it is:
// scrolling the page under an open overlay moves the overlay between the press and the release.
async function mouse(el) { assert(el, 'element for a real click'); await reveal(el);
  const centre = () => { const r = el.getBoundingClientRect(); return [r.left + r.width / 2, r.top + r.height / 2]; };
  const hit = () => { const e = document.elementFromPoint(...centre()); return !!e && el.contains(e); };
  if (!hit()) { el.scrollIntoView({ block: 'center' }); await settle(); }
  const [x, y] = centre(); await cdp({ op: 'clickAt', x, y }); }
async function answer(which) { await until(dialogOpen, 'dialog'); const el = dialogEl(); await click(q('[data-dlg="' + which + '"]', el)); await until(() => dialogEl() !== el, 'dialog closed'); }
const yes = () => answer('confirm');
const no = () => answer('cancel');
const dialogText = () => text(dialogEl());
`;

/** Fill the boot JSON the way the plugin does (json_for_html) and add the CSP meta. */
export function preparePage(html, boot) {
  const json = JSON.stringify(boot).replace(/</g, '\\u003c').replace(/>/g, '\\u003e').replace(/&/g, '\\u0026');
  if (!html.includes('__BOOT__')) throw new Error('page has no __BOOT__ slot');
  return html.replace('__BOOT__', () => json).replace('<head>', `<head><meta http-equiv="Content-Security-Policy" content="${CSP}">`);
}

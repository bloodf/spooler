// Behaviour tests of the built Spooler page (ui/dist/spooler-ui.html, served as plugin/spooler/app.html), in an
// owned headless Chrome under a host-like CSP with a scripted OrcaSlicer bridge. Ported from the former page-script
// tests (tests/test_display.py, test_drying, test_notices, test_review_fixes F10-F12, test_printer_control,
// test_detail_export, test_stats, test_send, test_u1control) and extended for S01-S05, B-20..B-24, X01/X04/X05.
//   node tests/page/run.mjs [name-filter]        PAGE=<page> optional (default plugin/spooler/app.html, the page as served)
import { readFile, writeFile, mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join, resolve, dirname } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { launch, workers as workerCount, MOCK_HOST, HELPERS, preparePage } from './cdp.mjs';

const here = dirname(fileURLToPath(import.meta.url));
const PAGE = process.env.PAGE || resolve(here, '../../../plugin/spooler/app.html');
const logo = 'data:image/svg+xml;base64,' + (await readFile(resolve(here, '../../../assets/spooler-icon.svg'))).toString('base64');
const DISPLAY_DEFAULTS = { group_same: true, in_use: true, vendor: true, material: true, colour_code: false, diameter: false, rfid: true, bar: true,
  location: true, spool_id: false, comment: true, lot_nr: false, extra_fields: false, exact_weight: true, archived: false, dried: true, use_first: true,
  low_notice: true, head_vendor: true, head_material: true, head_colour_code: false, head_weight: true, head_bar: true, head_spool: true, head_preset: true, head_rfid: true };
const SETTINGS = { url: 'http://spoolman:7912', verified_url: '', default_url: 'http://localhost:7912', source: 'spoolman', low_stock: 100, plate_check: true,
  plate_margin: 10, weight_display: 'both', show_cart: false, spool_columns: 1, progress: { on: true, finish: true, slot: true, idle: 'line' },
  stats: { on: true, cur: 'spoolman' }, display: DISPLAY_DEFAULTS, drying: { PETG: 30, PLA: 0 }, cur_code: 'GBP', log_path: '/tmp/spooler.log' };

const PRELUDE = `
const SPOOLS = [
  {id: 1, remaining_weight: 400, initial_weight: 1000, location: 'Shelf A', filament: {id: 5, name: 'Black', material: 'PLA', color_hex: '111111', vendor: {name: 'Acme'}}},
  {id: 2, remaining_weight: 980, initial_weight: 1000, location: 'Shelf B', filament: {id: 5, name: 'Black', material: 'PLA', color_hex: '111111', vendor: {name: 'Acme'}}}];
const TRAY = {slot: 0, empty: false, type: 'PLA', name: 'Black', colour: '111111', remain: 98, rfid: false, spool: 2, profile: '_local/spooler/Acme PLA Black @U1', linked: 'u1control'};
const LIVE = {links: {}, printers: [{id: 'auto-u1', link: 'auto-u1', name: 'U1', heads: true, ext: null, units: [{id: 0, kind: 'ams', trays: [TRAY]}]}]};
const NOTED = [{id: 7, remaining_weight: 500, initial_weight: 1000, location: 'Dry box', lot_nr: 'L-42',
  comment: 'Opened in March, dried twice, prints best at 215 degrees with the textured plate '.repeat(3),
  extra: {tag: '"04a1b2c3"', orca_flow_ratio: '0.95', orca_settings: '"{}"', dryer: '"Box 2"', bought: '2026', empty: '""', dried: '"2026-11-10"'},
  filament: {id: 9, name: 'Red', material: 'PETG', vendor: {name: 'Acme'}}}];
const DEFAULTS = ${JSON.stringify(DISPLAY_DEFAULTS)};
const spools = (list, extra) => post({type: 'spools', ok: true, origin: 3, source: 'spoolman', spools: list, low_stock_grams: 100, weight_display: 'both',
  display: DEFAULTS, show_cart: false, spool_columns: 1, printers: [], show_printer_tab: true, live_ok: false, profiles: {count: 2}, peers: {u1control: false}, ...(extra || {})});
const vis = el => (el ? el.innerText.replace(/\\s+/g, ' ').trim() : '');
async function tab(name) { await click(q('[data-tab="' + name + '"]')); await sleep(50); }
async function pick(root, label) {
  assert(root, 'select to open'); await reveal(root); root.click(); await until(() => q('.oui-select-overlay') && !q('.oui-select-overlay[class*="enter-active"]'), 'select overlay open');
  const opt = qa('.oui-select-overlay [role=option]').find(o => text(o) === label);
  assert(opt, 'option ' + label + ' in ' + qa('.oui-select-overlay [role=option]').map(text).join('|'));
  await mouse(opt); await until(() => !q('.oui-select-overlay'), 'overlay closed'); await settle();
}
const sentOf = type => __t.sent.filter(m => m.type === type);
const lastOf = type => [...__t.sent].reverse().find(m => m.type === type);
const card = id => q('[data-spool="' + id + '"]');
// Toasts (the shared host, bottom-right); one leaving stays in the DOM for its transition.
const liveToasts = () => qa('.oui-toast:not(.oui-toast-leave-active)');
const toasts = () => liveToasts().map(text).join(' | ');
const alerts = () => liveToasts().filter(x => x.getAttribute('role') === 'alert').map(text).join(' | ');
// The list is a table of rows; the picked spool's detail, with its actions, sits beside it.
const row = id => q('tr[data-spool="' + id + '"]');
const panel = id => q('[data-detail="' + id + '"]');
async function open(id) { await click(row(id)); await until(() => panel(id), 'detail of spool ' + id); }
const FIELDS = {spool: [{key: 'dryer', name: 'Dryer', field_type: 'text', order: 1}, {key: 'sealed', name: 'Sealed', field_type: 'boolean', order: 2}, {key: 'dried', name: 'Dried', field_type: 'datetime'}],
  filament: [{key: 'grade', name: 'Grade', field_type: 'choice', choices: ['A', 'B'], order: 1}, {key: 'shrink', name: 'Shrink', field_type: 'float', unit: '%', order: 2}, {key: 'orca_settings', name: 'Orca settings', field_type: 'text'}]};
const FILS = [{id: 5, name: 'Black', material: 'PLA', color_hex: '111111', density: 1.24, diameter: 1.75, weight: 1000, vendor: {id: 1, name: 'Acme'}, extra: {grade: '"A"'}},
  {id: 8, name: 'Blue', material: 'PETG', color_hex: '2850a8', density: 1.27, diameter: 1.75, vendor: {id: 1, name: 'Acme'}}];
const editorRef = () => lastOf('spool_action').ref;
const editorData = (spool, ref) => ({type: 'action_result', action: 'editor', ok: true, text: '', ref: ref ?? editorRef(), editor: {fields: FIELDS, filaments: FILS, vendors: ['Acme', 'Polymaker'], spool: spool || null}});
// The editor's answer, then its open transition: the dialog moves the focus inside once it has entered, which would take
// keys typed before that away from their field.
async function loaded(spool) {
  await post(editorData(spool));
  await until(() => dialogEl() && !/enter|leave/.test(dialogEl().className) && dialogEl().contains(document.activeElement), 'editor open and focused');
}
const RAW1 = {...SPOOLS[0], remaining_weight: 734.5678, extra: {dryer: '"Box 1"', dried: '"2026-11-10"'}, filament: FILS[0]};
const stackText = () => [q('[data-stack]'), ...qa('tr.sp-child')].map(vis).join(' ');
// The colour-first slot picker: searched by #id, the spool's colour holds it alone, so its swatch picks it at once.
async function pickId(id, root = document) {
  await until(() => q('[data-test="picker"] [data-spick="search"]', root), 'the picker opens');
  const box = q('[data-test="picker"]', root), i = q('[data-spick="search"]', box);
  i.value = '#' + id; i.dispatchEvent(new Event('input', {bubbles: true})); await settle();
  eq(qa('[data-colour]', box).length, 1, 'one colour holds #' + id);
  await click(q('[data-colour]', box));
}
// The detail's actions. Update weight opens one form for the three ways to say how much is left (On the scale, Grams left,
// Grams used); the ones used now and then are under More.
async function weightForm(id, kind) {
  await click(q('[data-act="weight"]', panel(id)));
  const k = qa('[data-test="weight-kind"] button', panel(id)).find(b => text(b) === kind);
  assert(k, 'kind ' + kind + ' in ' + qa('[data-test="weight-kind"] button', panel(id)).map(text).join('|'));
  await click(k); await settle();
}
async function moreItems(id) { await click(q('[data-act="more"]', panel(id))); await until(() => q('.oui-menu'), 'More opens'); return qa('.oui-menu-item').map(text); }
async function closeMore() { await press('Escape'); await until(() => !q('.oui-menu'), 'More closes'); }
async function more(id, label) {
  const items = await moreItems(id), b = qa('.oui-menu-item').find(x => text(x) === label);
  assert(b, label + ' under More: ' + items.join('|'));
  await click(b); await settle();
}
// A printer's Edit layout menu: what it is made of (add or remove a unit), Remove printer last.
async function layoutItems(root = document) { await click(q('[data-act="layout"]', root)); await until(() => q('.oui-menu'), 'Edit layout opens'); return qa('.oui-menu-item').map(text); }
async function layout(label, root = document) {
  const items = await layoutItems(root), b = qa('.oui-menu-item').find(x => text(x) === label);
  assert(b, label + ' under Edit layout: ' + items.join('|'));
  await click(b); await settle();
}
// The editor. The first step of Add Spool is a list of the filaments in Spoolman (a row is named as its text: manufacturer,
// name, material); Edit Spool is three tabs (spool, filament, presets), and a field takes input only while its tab shows.
async function pickFilament(label) {
  const o = qa('[data-test="editor-pick"] [data-label]').find(x => x.dataset.label === label);
  assert(o, 'filament ' + label + ' in ' + qa('[data-test="editor-pick"] [data-label]').map(x => x.dataset.label).join('|'));
  await click(o);
}
async function edTab(name) { await click(q('[data-test="editor-tabs"] [data-tab="' + name + '"]')); await settle(); }
// Spoolman's answer to a card action: the next one waits for it (one at a time).
const writeRequest = action => {
  const m = sentOf('spool_action').filter(m => m.action === action).at(-1);
  assert(Number.isInteger(m?.request) && m.request > 0, 'write request for ' + action);
  return m.request;
};
const answered = action => post({type: 'action_result', action, ok: true, text: '', ...(action === 'show_archived' ? {} : {request: writeRequest(action)})});
const swatchNames = (root = document) => qa('[data-test="picker"] [data-colour]', root).map(b => b.title.split(' · ')[0]);
`;

const scenarios = [];
// shared: the scenario reads or writes localStorage that parallel pages share (file:// is one origin), so all such
// scenarios run one after another on the first worker.
const test = (name, body, opts = {}) => scenarios.push({ name, body, ...opts });

test('the app bar displays the embedded Spooler icon under the host CSP', `
  const image = q('.oui-appbar-mark img');
  assert(image && image.src === ${JSON.stringify(logo)}, 'the app bar uses the supplied SVG');
  await image.decode();
  assert(image.naturalWidth && image.width === image.parentElement.clientWidth, 'the icon fills the mark');
`);

// ------------------------------------------------------------------ Refresh project from Spoolman: display repairs (#243)
test('refresh project: display repairs are listed, optional, and sent only when chosen', `
  await spools(SPOOLS);
  await click(byTest('refresh-project'));
  eq(lastOf('refresh_preview'), {type: 'refresh_preview'}, 'asks the plugin for the preview');
  const same = v => ({old: v, new: v, why: '', override: false, changed: false});
  await post({type: 'project_refresh', ok: true, token: 'tk', project: 'Tri.3mf', fields: ['filament_cost'],
    slots: [{slot: 2, name: 'Silk Tri', colour: '3065CA', mix: null, gradient: false, skip: '', skip_slots: [],
      fields: {filament_cost: same('20'), filament_density: same('1.24'), temperature_vitrification: same('60')}}],
    colours: [{slot: 2, name: 'Silk Tri', palette: ['3065CA', '27A869', '8546BA']}],
    names: [{old: '_local/spooler/Acme PLA Black', new: 'Acme PLA Black', slots: [4], skip: ''},
            {old: '_local/spooler/Taken PLA', new: 'Taken PLA', slots: [5], skip: 'taken'}]});
  const box = byTest('refresh-repairs');
  assert(box, 'the display repairs show');
  assert(text(box).includes('Restore multi-colour swatches (1)') && text(box).includes('Readable preset names (1)'), 'what each repair changes: ' + text(box));
  assert(text(box).includes('nothing is written to Spoolman'), 'says Spoolman is not written');
  eq(qa('[data-colour-slot]', box).map(e => e.dataset.colourSlot), ['2'], 'the slot whose colours come back');
  assert(text(q('[data-rename="Acme PLA Black"]', box)).includes('_local/spooler/Acme PLA Black → Acme PLA Black'), 'old and new name');
  assert(text(q('[data-rename="Taken PLA"]', box)).includes('Kept: another preset already has this name'), 'a taken name is kept, with the reason');
  assert(byTest('refresh-apply').disabled && byTest('refresh-none'), 'nothing chosen yet: nothing to save');
  await click(q('label[for="pr-names"]'));
  assert(!byTest('refresh-apply').disabled && text(byTest('refresh-apply')).includes('(1)'), 'one preset renamed: ' + text(byTest('refresh-apply')));
  await click(q('label[for="pr-colours"]'));
  assert(text(byTest('refresh-apply')).includes('(2)'), 'and one slot of colours');
  await click(byTest('refresh-apply'));
  eq(lastOf('refresh_apply'), {type: 'refresh_apply', token: 'tk', fields: ['filament_cost'], repairs: ['colours', 'names']}, 'the chosen repairs go with the settings');
  await post({type: 'project_refresh_done', ok: true, path: '/data/refreshed/Tri-spoolman-20261230-120000.3mf', name: 'Tri-spoolman-20261230-120000.3mf', count: 2, can_open: false});
  assert(text(byTest('refresh-saved')).includes('Tri-spoolman-20261230-120000.3mf') && byTest('refresh-no-open'), 'saved as a copy, the project unchanged');
`);

// ------------------------------------------------------------------ list (test_display.py PageScriptTest)
test('grouped spools show full totals and the loaded one first', `
  await spools(SPOOLS);
  await post({type: 'live', live: LIVE});
  const head = q('[data-stack]');
  assert(text(head).includes('1,380 g of 2,000 g'), 'totals: ' + text(head));
  assert(text(head).includes('1 in use'), 'in use count');
  await click(q('[data-stack] .st-head'));
  const items = qa('tr.sp-child');
  eq(items.map(c => c.dataset.spool), ['2', '1'], 'spool 2 is loaded: first');
  assert(text(items[0]).includes('In use · U1') && q('[data-chip="in-use"]', items[0]).title.includes('U1 · T1'), 'where it is loaded: the printer in the row, the toolhead in its tooltip');
`);
test('groups and single spools share one card; stack shows its count', `
  await spools(SPOOLS);
  assert(text(q('.st-count')) === '×2', 'count on the stack row');
  await click(q('[data-stack] .st-head'));
  eq(qa('.st-sub, .sc-subtext').filter(e => e.textContent.includes('Acme')).length, 3, 'group and both spools name the manufacturer');
`);
test('an open stack stays in its column', `
  await spools([...SPOOLS, {...SPOOLS[0], id: 5, filament: {...SPOOLS[0].filament, id: 8, name: 'Blue'}}], {spool_columns: 2});
  eq(qa('.sp-col').length, 2, 'two columns');
  await click(q('[data-stack] .st-head'));
  const col = q('[data-stack]').closest('.sp-col');
  eq(qa('tr.sp-child').map(r => r.closest('.sp-col') === col), [true, true], 'its spools open under it, in its column');
`);
// ------------------------------------------------------------------ cards (Spools toolbar > Table | Cards)
const CARD_SPOOLS = `const MIX = [
  {id: 11, remaining_weight: 640, initial_weight: 1000, location: 'Shelf A', filament: {id: 21, name: 'Galaxy', material: 'PLA', color_hex: '1c2f8a', vendor: {name: 'Acme'}}},
  {id: 12, remaining_weight: 80, initial_weight: 1000, location: 'Dry box', rfid_tags: ['04a1b2c3'], filament: {id: 22, name: 'Signal', material: 'PETG', color_hex: 'd22020', vendor: {name: 'Polymaker'}}},
  {id: 13, remaining_weight: 900, initial_weight: 1000, location: 'Shelf B', filament: {id: 23, name: 'Snow', material: 'PLA', color_hex: 'f4f4f4', vendor: {name: 'Acme'}}},
  {id: 14, remaining_weight: null, initial_weight: 1000, location: 'Shelf A', filament: {id: 24, name: 'Ruby', material: 'ASA', color_hex: 'b01030', vendor: {name: 'Polymaker'}}}];
  const ids = () => qa('[data-spool]').map(e => e.dataset.spool);
  async function both(what) { await click(byTest('view-table')); const a = ids(); await click(byTest('view-cards')); const b = ids();
    assert((q('.sc-card') || byTest('empty-filter')) && !q('tr[data-spool]'), 'cards drawn: ' + what); eq(b, a, what + ': cards show what the table shows'); return b; }`;
test('cards: the toolbar toggle switches views, says which is on and is remembered per viewer', `
  await spools(SPOOLS);
  eq([byTest('view-table').getAttribute('aria-pressed'), byTest('view-cards').getAttribute('aria-pressed')], ['true', 'false'], 'table by default');
  assert(q('tr[data-stack]') && !byTest('cards'), 'table');
  await click(byTest('view-cards'));
  eq([byTest('view-table').getAttribute('aria-pressed'), byTest('view-cards').getAttribute('aria-pressed')], ['false', 'true'], 'cards on');
  eq(localStorage.getItem('spooler.view'), 'cards', 'remembered for this viewer');
  assert(!q('tr') && byTest('cards'), 'no table rows');
  const stack = q('.sc-card[data-stack]');
  assert(text(stack).includes('×2') && text(stack).includes('1,380 g of 2,000 g'), 'stack card with its count and totals: ' + text(stack));
  await click(byTest('view-table'));
  await click(q('[data-stack] .st-head'));
  await click(byTest('view-cards'));
  eq(qa('.sc-card.sp-child').map(c => c.dataset.spool), ['1', '2'], 'a stack opened in the table shows its spools as cards');
  assert(text(card(1)).includes('400 g of 1,000 g') && card(1).querySelector('.oui-level') && text(card(1)).includes('Shelf A'), 'weight, bar, location: ' + text(card(1)));
  await click(byTest('view-table'));
  assert(q('tr[data-spool="1"]'), 'back to the table, the stack still open');
  eq(localStorage.getItem('spooler.view'), 'table', 'table remembered');
`, { shared: true });
test('cards: a remembered pick wins until Settings changes the default', `
  await spools(SPOOLS, {spool_view: 'table'});
  assert(byTest('cards'), 'the viewer picked cards earlier');
  await spools(SPOOLS, {spool_view: 'table'});
  assert(byTest('cards'), 'same default: the pick stays');
  await spools(SPOOLS, {spool_view: 'cards'});
  await spools(SPOOLS, {spool_view: 'table'});
  assert(q('tr[data-stack]') && !byTest('cards'), 'a new default replaces the pick');
  eq(localStorage.getItem('spooler.view'), null, 'pick forgotten');
`, { shared: true, storage: { 'spooler.view': 'cards' } });
test('cards: the Settings default applies with no pick', `
  await spools(SPOOLS, {spool_view: 'cards'});
  assert(byTest('cards') && byTest('view-cards').getAttribute('aria-pressed') === 'true', 'cards from Settings');
`, { shared: true });
test('cards: search, filters, sort and groups match the table', `
  ${CARD_SPOOLS}
  await spools(MIX);
  eq(await both('all'), ['12', '11', '13', '14'], 'sorted by what is left, the unknown amount last');
  await type(byTest('search'), 'shelf a');
  eq(await both('location search'), ['11', '14'], 'location');
  await type(byTest('search'), '');
  await pick(byTest('material'), 'PLA');
  eq(await both('material'), ['11', '13'], 'material');
  await pick(byTest('colour'), 'Red2');  // the option shows its count
  eq(await both('material and colour'), [], 'nothing red in PLA');
  assert(byTest('empty-filter'), 'the same no-match state');
  await click(btn('Clear filters'));
  await pick(byTest('colour'), 'Red2');  // the option shows its count
  eq(await both('colour'), ['12', '14'], 'colour');
  await pick(byTest('colour'), 'All colours4');
  await click(byTest('filters-toggle'));
  await pick(byTest('sort'), 'Sort: name');
  eq(await both('sort by name'), ['11', '14', '12', '13'], 'name order');
  await pick(byTest('group'), 'Group: location');
  await both('grouped');
  const heads = qa('.sc-ghead');
  eq(heads.map(h => text(q('.sv-gname', h))).sort(), ['Dry box', 'Shelf A', 'Shelf B'], 'one header per location');
  const dry = heads.find(h => text(h).includes('Dry box'));
  await click(q('summary', dry));
  eq(dry.open, false, 'group closed');
  assert(!ids().includes('12') && ids().length === 3, 'its card hidden: ' + ids());
`, { shared: true });
test('cards: each shows its spool, colour, weight and state; the unknown amount has the ? mark', `
  ${CARD_SPOOLS}
  await spools(MIX, {spool_view: 'cards'});
  const c = vis(card(12));
  for (const s of ['Signal', 'Polymaker', 'PETG', 'Red', '80 g of 1,000 g', 'Dry box', 'Low', 'RFID']) assert(c.includes(s), s + ' in ' + c);
  assert(!c.includes('#D22020'), 'no colour code while its Display switch is off: ' + c);
  assert(card(12).querySelector('.oui-spool .oui-spool-unknown') === null && card(14).querySelector('.oui-spool[data-unknown] .oui-spool-unknown'), '? only for the unknown amount');
  assert(!card(12).querySelector('button'), 'nothing interactive inside a card');
  const cards = qa('.sc-card'), top = cards[0].getBoundingClientRect().top, first = cards.filter(c => c.getBoundingClientRect().top === top);
  eq(first.length, 3, 'three cards a row beside the open detail at 1280 px');
  eq(new Set(first.map(c => c.getBoundingClientRect().height)).size, 1, 'a row shares one height');
  const cut = qa('.sc-card .oui-chip, .sc-card .oui-status, .sc-card .oui-chip .oui-truncate').filter(e => e.scrollWidth > e.clientWidth + 1).map(text);
  eq(cut, [], 'no chip cut off');
  const chips = card(12).querySelector('.sp-chips').getBoundingClientRect(), box = card(12).getBoundingClientRect();
  assert(box.bottom - chips.bottom < 20, 'state chips at the bottom of the card');
`, { shared: true });
test('cards: a card is a button; click, Enter and Space open its detail', `
  ${CARD_SPOOLS}
  await spools(MIX, {spool_view: 'cards'});
  eq(card(11).tagName, 'BUTTON', 'a button');
  await click(card(11));
  await until(() => panel(11), 'detail by click');
  assert(card(11).getAttribute('aria-current') === 'true', 'marked as the open one');
  card(13).focus(); await press('Enter');
  await until(() => panel(13), 'detail by Enter');
  card(12).focus(); await press('Space');
  await until(() => panel(12), 'detail by Space');
`, { shared: true });
test('cards: empty and error states are the table\'s', `
  await spools([], {spool_view: 'cards'});
  assert(byTest('empty-none') && !byTest('cards'), 'empty');
  await post({type: 'spools', ok: false, error: 'HTTP 500', spools: []});
  assert(byTest('empty-error'), 'error');
`, { shared: true, storage: { 'spooler.view': 'cards' } });
// ------------------------------------------------------------------ stacks in the detail (×n)
const HALF = `const PAIR = [
  {id: 31, remaining_weight: 0, initial_weight: 1000, location: 'SV06', filament: {id: 41, name: 'PETG Black', material: 'PETG', color_hex: '000000', vendor: {name: 'Acme'}}},
  {id: 32, remaining_weight: 958, initial_weight: 1000, location: 'Shelf C', filament: {id: 41, name: 'PETG Black', material: 'PETG', color_hex: '000000', vendor: {name: 'Acme'}}}];`;
test('stack: the list preselects the spool with the most left, never the empty one', `
  ${HALF}
  await spools(PAIR);
  await until(() => panel(32), 'detail of the half-full spool');
  assert(!panel(31), 'not the empty spool');
  await spools([...PAIR].reverse());
  assert(panel(32) && !panel(31), 'whatever the order');
`);
test('stack: opening a stack shows its total and its spools; a spool opens with a way back', `
  ${HALF}
  await spools(PAIR);
  const head = q('tr[data-stack]');
  assert(vis(head).includes('958 g of 2,000 g') && vis(head).includes('48%'), 'stack total: ' + vis(head));
  assert(vis(head).includes('2 spools · 1 empty'), 'empty counted apart: ' + vis(head));
  eq(q('.oui-spool', head).dataset.level, '4', 'the reel drawn at 958 of 2,000 g');
  await click(head);
  const box = byTest('stack-detail');
  assert(box && vis(byTest('stack-total')).includes('958 g of 2,000 g · 48%'), 'total in the detail');
  eq(qa('[data-pick]', box).map(b => b.dataset.pick), ['31', '32'], 'both spools listed');
  assert(!vis(q('[data-pick="31"]')).includes('#31') && vis(q('[data-pick="31"]')).includes('0 g of 1,000 g') && vis(q('[data-pick="31"]')).includes('Empty'), 'the empty spool: ' + vis(q('[data-pick="31"]')));
  assert(vis(q('[data-pick="32"]')).includes('SV06') === false && vis(q('[data-pick="32"]')).includes('Shelf C'), 'its location');
  assert(!q('tr.sp-child'), 'the row stays closed');
  await click(q('[data-pick="31"]'));
  await until(() => panel(31), 'spool 31 detail');
  assert(byTest('stack-back') && text(byTest('stack-back')).includes('Back to the 2 spools'), 'a way back');
  await click(byTest('stack-back'));
  assert(byTest('stack-detail') && !panel(31), 'back on the list');
  await click(q('tr[data-stack] .st-head'));
  eq(qa('tr.sp-child').map(r => r.dataset.spool), ['31', '32'], 'the ×n chevron still opens it in place');
`);
test('stack: cards open the same list; the reel uses the stack total', `
  ${HALF}
  await spools(PAIR, {spool_view: 'cards'});
  const c = q('.sc-card[data-stack]');
  eq(q('.oui-spool', c).dataset.level, '4', 'the reel drawn at 958 of 2,000 g');
  assert(vis(c).includes('1 empty'), 'empty counted: ' + vis(c));
  await click(c);
  assert(byTest('stack-detail') && qa('[data-pick]').length === 2, 'the stack list');
`, { shared: true });
test('stack: a spool at 0 g says Empty and offers Archive', `
  ${HALF}
  await spools([PAIR[0]]);
  await until(() => panel(31), 'detail');
  const chip = q('tr[data-spool="31"] .oui-status');
  eq(text(chip), 'Empty', 'Empty, not Almost empty');
  assert(byTest('empty-hint') && text(byTest('empty-hint')).includes('This spool is empty.'), 'a hint in the detail');
  await click(byTest('archive-empty'));
  await yes();
  eq(lastOf('spool_action').action, 'archive', 'archive sent');
  await spools([{...PAIR[0], remaining_weight: 10}]);
  eq(text(q('tr[data-spool="31"] .oui-status')), 'Almost empty', '10 g is still almost empty');
  await spools([{...PAIR[0], use_first: true}]);
  assert(!q('tr[data-spool="31"] [data-chip="use-first"]'), 'no Use first on an empty spool');
  await spools([{...PAIR[0], remaining_weight: 10, use_first: true}]);
  assert(q('tr[data-spool="31"] [data-chip="use-first"]'), 'Use first while there is filament left');
  assert(!byTest('empty-hint'), 'no hint above 0 g');
`);
test('every Display switch hides its part', `
  const off = Object.fromEntries(Object.keys(DEFAULTS).map(k => [k, false]));
  await spools(SPOOLS, {display: off});
  await post({type: 'live', live: LIVE});
  assert(!q('[data-stack]'), 'no grouping');
  const list = vis(byTest('list'));
  assert(!list.includes('In use') && !list.includes('Shelf') && !q('.sc-track'), 'no in-use, location or bar: ' + list);
  assert(list.includes('980 g'), 'weight stays');
`);
test('group card follows the switches and keeps the list order', `
  await spools(SPOOLS, {display: {...DEFAULTS, vendor: false, material: false, in_use: false}});
  await post({type: 'live', live: LIVE});
  assert(q('[data-stack]'), 'still grouped');
  await click(q('[data-stack] .st-head'));
  const v = stackText();
  for (const s of ['Acme', 'PLA', 'in use', 'In use']) assert(!v.includes(s), 'hidden: ' + s + ' in ' + v);
  assert(v.indexOf('400 g') < v.indexOf('980 g'), 'list order kept');
`);
test('kilograms when exact weights are off', `
  await spools(SPOOLS, {display: {...DEFAULTS, exact_weight: false}});
  assert(text(q('[data-stack]')).includes('1.38 kg of 2.00 kg'), text(q('[data-stack]')));
`);
test('comment on by default; lot and extra fields off; Spooler fields never shown', `
  await spools(NOTED);
  const note = q('.sc-note');
  assert(note && note.textContent.includes('Opened in March'), 'comment line');
  assert(!note.textContent.includes('L-42') && !note.textContent.includes('dryer'), 'lot and extra off');
  await spools(NOTED, {display: {...DEFAULTS, comment: false}});
  assert(!q('.sc-note'), 'no note line');
  await spools(NOTED, {display: {...DEFAULTS, lot_nr: true, extra_fields: true}});
  const title = q('.sc-note').getAttribute('title');
  for (const s of ['Lot L-42', 'dryer: Box 2', 'bought: 2026', 'Opened in March']) assert(title.includes(s), s);
  eq(title.split('textured plate').length - 1, 3, 'the full comment in the tooltip');
  for (const own of ['tag', '04a1b2c3', 'orca_flow_ratio', 'orca_settings', 'empty:', 'dried:']) assert(!title.includes(own), 'own field ' + own);
`);
test('search covers location, lot, comment and spool number', `
  await spools([...SPOOLS, ...NOTED], {display: {...DEFAULTS, group_same: false}});
  const ids = () => qa('[data-spool]').map(c => +c.dataset.spool).sort();
  const find = async v => { await type(byTest('search'), v); return ids(); };
  const box = byTest('search');
  eq([box.getAttribute('autocorrect'), box.getAttribute('autocapitalize'), box.getAttribute('spellcheck')], ['off', 'off', 'false'], 'no autocorrect or spellcheck');
  assert(!box.placeholder.includes('#'), 'no spool number in the placeholder: ' + box.placeholder);
  eq(await find('shelf b'), [2], 'location');
  eq(await find('l-42'), [7], 'lot');
  eq(await find('textured'), [7], 'comment');
  eq(await find('#7'), [7], 'number');
  eq(await find('#1'), [1], 'exact number');
  eq(await find('black'), [1, 2], 'name');
  eq(await find('#70'), [], 'none');
  assert(byTest('empty-filter') && btn('Clear filters'), 'filtered-empty state with an action (S01)');
  await click(btn('Clear filters'));
  eq(ids().length, 3, 'filters cleared');
`);
test('a Spoolman change asks for a refresh', `
  await spools(SPOOLS);
  const before = sentOf('refresh').length;
  await post({type: 'spool_changed'});
  eq(sentOf('refresh').length, before + 1, 'refresh asked');
`);
test('card actions only for Spoolman; archived spool; move that unlinks a U1 toolhead confirms', `
  const list = [...SPOOLS, {...SPOOLS[0], id: 3, archived: true, location: 'Snapmaker U1 T0', u1_bound: true}];
  await spools(list, {display: {...DEFAULTS, group_same: false}});
  eq(qa('tr[data-spool]').length, 3, 'one row per spool');
  await open(3);
  const actions = vis(panel(3));
  for (const s of ['Update weight', 'Move', 'Note', 'More', 'Archived'])
    assert(actions.includes(s), 'detail has ' + s);
  eq(qa('[data-test="spool-actions"] button', panel(3)).map(text), ['Update weight', 'Move', 'Note', 'More'], 'one row of four actions');
  assert(btn('Open in Spoolman', panel(3)) && text(byTest('detail-edit')) === 'Edit', 'Edit and Open in Spoolman in the detail header');
  eq(await moreItems(3), ['Mark dried today', 'Add a spool of this filament', 'Unarchive'], 'the rest under More; no Archive on an archived spool');
  await closeMore();
  eq(row(3).getAttribute('aria-selected'), 'true', 'its row is the selected one');
  await click(btn('Move', panel(3)));
  await until(() => sentOf('spool_action').some(m => m.action === 'locations'), 'locations asked');
  assert(vis(panel(3)).includes('unlinks that toolhead'), 'warns before');
  await type(q('#sc-in-3'), 'Shelf');
  await click(q('[data-detail="3"] [data-act="sp-go"]'));
  assert(dialogOpen() && dialogText().includes('unlinks that toolhead'), 'second step is a confirmation');
  await yes();
  const mv = sentOf('spool_action').find(m => m.action === 'move');
  eq([mv.id, mv.location, mv.origin], [3, 'Shelf', 3], 'moves with the list origin');
  assert(toasts().includes('Sending to Spoolman'), 'pending shown');
  await answered('move');
  await open(1);
  await more(1, 'Archive');
  assert(dialogText().includes('Archive Black'), 'archive asks');
  await no();
  assert(!sentOf('spool_action').some(m => m.action === 'archive'), 'declined: nothing sent');
  await spools(list, {source: 'bambu', display: {...DEFAULTS, group_same: false}});
  assert(panel(1) && !btn('Update weight', panel(1)) && !btn('More', panel(1)) && !btn('Open in Spoolman', panel(1)) && !byTest('detail-edit'), 'no actions for Bambu Cloud');
`);
test('list: a header click sorts and the header stays on top; Filters counts only what narrows; Match a colour has no swatch until a colour is picked', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  const head = byTest('list-head'), th = name => qa('th', head).find(h => text(h) === name), order = () => qa('tr[data-spool]').map(r => r.dataset.spool);
  eq(qa('th', head).map(text), ['Spool', 'Material', 'Location', 'State', 'Left'], 'one header row');
  eq(getComputedStyle(head).position, 'sticky', 'which stays at the top of the list while it scrolls');
  eq(qa('.sp-part thead').filter(h => h.getBoundingClientRect().height > 1).length, 0, 'the parts of the list repeat no header');
  const x = el => Math.round(el.getBoundingClientRect().left);
  eq(qa('th', head).map(x), qa('td', row(1)).map(x), 'header and rows share their columns');
  eq([th('Left').getAttribute('aria-sort'), order()], ['ascending', ['1', '2']], 'sorted by what is left, least first');
  await click(th('Left'));
  eq([th('Left').getAttribute('aria-sort'), order()], ['descending', ['2', '1']], 'a second click turns the order round');
  await click(th('Location'));
  eq([th('Location').getAttribute('aria-sort'), th('Left').getAttribute('aria-sort'), order()], ['ascending', 'none', ['1', '2']], 'another column: Shelf A before Shelf B');
  await click(byTest('filters-toggle'));
  eq([text(q('.oui-select-label', byTest('sort'))), text(byTest('sort-dir'))], ['Sort: location', '↑ Ascending'], 'the Sort list follows the header, and the direction is said in words');
  await pick(byTest('group'), 'Group: material');
  eq(text(byTest('filters-toggle')), 'Filters', 'grouping arranges the list: it is no filter');
  await pick(byTest('vendor'), 'Acme');
  eq(text(byTest('filters-toggle')), 'Filters (1)', 'a manufacturer narrows it');
  assert(text(byTest('match-colour')) === 'Match a colour…' && q('#sv-match').classList.contains('oui-sr') && !btn('Clear colour'), 'no swatch and no Clear until a colour is picked');
  q('#sv-match').focus(); await press('Tab', true); await press('Tab');
  const ring = getComputedStyle(byTest('match-colour'));
  assert(document.activeElement === q('#sv-match') && ring.outlineStyle !== 'none' && parseFloat(ring.outlineWidth) >= 2, 'its keyboard focus shows on the label (SPL-078): ' + ring.outlineStyle);
  const c = q('#sv-match'); c.value = '#111111'; c.dispatchEvent(new Event('input', {bubbles: true})); await settle();
  assert(text(byTest('match-colour')) === 'Closest colour' && !q('#sv-match').classList.contains('oui-sr') && btn('Clear colour'), 'picked: its swatch and Clear');
  eq(text(byTest('filters-toggle')), 'Filters (2)', 'and it counts');
`, { shared: true });
test('list: no toolbar over a list that is not there; the reason is a sentence; the bar says how fresh the list is, not where it is from', `
  await post({type: 'spools', ok: false, origin: 1, source: 'spoolman', error: 'Spoolman isn’t answering at http://spoolman:7912. Is it running?', error_code: 'read_failed', peers: {u1control: false}});
  await until(() => byTest('empty-error'), 'the read error');
  assert(!byTest('search') && !byTest('filters-toggle') && !byTest('view-cards'), 'no search, filters or views over the message');
  eq(text(q('.oui-empty-text .oui-meta', byTest('empty-error'))), 'Spoolman isn’t answering at http://spoolman:7912. Is it running?', 'the reason, as the plugin words it');
  assert(!q('details', byTest('empty-error')), 'with nothing more to open: the plugin had words for it');
  // An error the plugin has no words for: its sentence, and the text of the error closed behind Details.
  await post({type: 'spools', ok: false, origin: 1, source: 'spoolman', error: 'Spooler couldn’t read the answer.', detail: 'JSONDecodeError: Expecting value: line 1 column 1 (char 0)', error_code: 'read_failed', peers: {u1control: false}});
  const raw = q('details', byTest('empty-error'));
  assert(raw && !raw.open && text(q('summary', raw)) === 'Details' && text(raw).includes('JSONDecodeError'), 'the raw error is behind a closed Details: ' + text(byTest('empty-error')));
  eq(text(q('.oui-empty-text .oui-meta', byTest('empty-error'))), 'Spooler couldn’t read the answer.', 'and not in the sentence');
  await spools(SPOOLS);
  assert(byTest('search') && byTest('filters-toggle') && byTest('view-cards'), 'with a list, its toolbar');
  eq(text(byTest('source-state')), 'Updated just now', 'how fresh the list is');
  await spools(SPOOLS, {profiles: {count: 0, error: 'RuntimeError: bundle refused'}});
  const stale = byTest('presets-stale');
  assert(text(q('strong', stale)) === 'OrcaSlicer presets not updated' && !q('details', stale).open && text(q('details', stale)).includes('bundle refused'), 'presets that could not be rebuilt: said once, the error behind Details');
  assert(!text(q('.oui-toolbar')).includes('bundle refused'), 'and not in the toolbar');
  await spools(SPOOLS);
  assert(!byTest('presets-stale'), 'gone with the next good sync');
  assert(!text(q('.oui-appbar')).includes('7912') && byTest('source-chip').title === 'spoolman:7912', 'the address is configuration: the tooltip of the chip has it, the bar does not');
`);
test('list: the State column is one line (the level, one fact, then +n); the detail has every fact and Reorder', `
  const busy = {...SPOOLS[0], remaining_weight: 90, use_first: true, rfid_tags: ['04AB'], extra: {dried: '"2020-01-01"'}, dry_days: 30};
  await spools([busy, {...SPOOLS[1], filament: {...SPOOLS[1].filament, id: 6}}], {display: {...DEFAULTS, group_same: false}, show_cart: true});
  await post({type: 'live', live: {...LIVE, links: {'auto-u1': 'live'}, printers: [{...LIVE.printers[0], units: [{id: 0, kind: 'ams', trays: [{...TRAY, spool: 1}]}]}]}});
  const cell = q('[data-col="state"]', row(1)), chips = qa(':scope > *', cell);
  eq(chips.map(c => text(c).replace(/:.*/, '')), ['Low stock', 'In use · U1', '+3'], 'level, where it is loaded (the printer only), and how many more');
  for (const fact of ['Use first', 'Dried', 'RFID']) assert(q('[data-chip="more"]', cell).title.includes(fact), fact + ' in the tooltip of +3: ' + q('[data-chip="more"]', cell).title);
  eq(new Set(chips.map(c => Math.round(c.getBoundingClientRect().top + c.getBoundingClientRect().height / 2))).size, 1, 'on one line');
  const tall = qa('tr[data-spool]').map(r => r.getBoundingClientRect().height);
  assert(Math.max(...tall) - Math.min(...tall) < 2, 'so every row is as tall as the next: ' + tall.join(', '));
  assert(!q('[data-test="cart"]', row(1)), 'no unlabelled reorder icon in the row');
  await open(1);
  for (const fact of ['Low stock', 'In use · U1 · T1', 'Use first', 'Dried', 'RFID']) assert(text(q('.sp-chips', panel(1))).includes(fact), 'the detail has ' + fact + ': ' + text(q('.sp-chips', panel(1))));
  eq(text(q('[data-test="cart"]', panel(1))), 'Reorder', 'and a labelled Reorder beside the level');
  await click(q('[data-test="cart"]', panel(1)));
  eq(lastOf('order'), {type: 'order', query: 'Acme Black'}, 'which searches for the filament');
`);
test('use first chip follows the payload and its switch', `
  await spools([{...SPOOLS[0], use_first: true}, {...SPOOLS[1], id: 9, filament: {...SPOOLS[1].filament, id: 6}}], {display: {...DEFAULTS, group_same: false}});
  eq(qa('tr[data-spool]').filter(r => r.querySelector('[data-chip="use-first"]')).length, 1, 'one chip');
  await spools([{...SPOOLS[0], use_first: true}], {display: {...DEFAULTS, use_first: false, group_same: false}});
  assert(!document.body.textContent.includes('Use first'), 'switch hides it');
`);
test('dried chip and menu: mark, then clear only when marked', `
  const marked = {...SPOOLS[0], extra: {dried: '"' + new Date().toISOString().slice(0, 10) + '"', dryer: '"Box 2"'}, dry_days: 30};
  await spools([marked, {...SPOOLS[1], filament: {...SPOOLS[1].filament, id: 6}}], {display: {...DEFAULTS, group_same: false, extra_fields: true}});
  assert(!text(card(1)).includes('dried:') && text(card(1)).includes('dryer: Box 2'), 'own field hidden, user field shown');
  await open(1);
  assert(text(panel(1)).includes('Dried today') && q('[data-test="dried"]', panel(1)), 'chip, in the detail');
  assert(!q('[data-test="dried"]', row(1)), 'a drying date that is not overdue stays out of the row');
  const both = await moreItems(1);
  assert(both.includes('Mark dried today') && both.includes('Clear dried date'), 'both: ' + both.join('|'));
  await closeMore();
  await more(1, 'Mark dried today');
  await answered('dried');
  await open(2);
  const one = await moreItems(2);
  assert(one.includes('Mark dried today') && !one.includes('Clear dried date'), 'clear only when marked');
  await closeMore();
  await open(1);
  await more(1, 'Clear dried date');
  eq(sentOf('spool_action').map(m => m.action).filter(a => a !== 'locations'), ['dried', 'clear_dried'], 'actions');
  await spools([marked], {display: {...DEFAULTS, dried: false}});
  assert(!byTest('dried'), 'switch hides it');
`);
test('details panel renders the history as text', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  eq(lastOf('spool_detail').id, 1, 'asked');
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 80, cost: 2.5, rate: 20, weeks: 5, prints: [{time: 1700000000, name: '<b>Benchy</b>', grams: 40, cost: 1}]}});
  const d = text(panel(1));
  for (const s of ['1 print', '20 g a week on average', '£2.50', '<b>Benchy</b>']) assert(d.includes(s), 'detail has ' + s + ': ' + d);
  assert(!d.includes('per week at') && !d.includes('at 20 g'), 'the rate is said once, under Used per week');
  assert(/Lasts about\\s*5\\s*weeks/.test(d), 'lasts about 5 weeks: ' + d);
  assert(!panel(1).querySelector('b b, td b'), 'markup is text, not HTML');
`);
test('a booking is undone from the spool it was booked to, this spool only', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 80, cost: 2.5, rate: 20, weeks: 5, prints: [
    {time: 1700000000, name: 'Benchy', grams: 40, cost: 1, run: 'p-1700000000', undo: true},
    {time: 1690000000, name: 'Old', grams: 40, cost: 1, run: 'p-1690000000', undo: false}]}});
  const buttons = panel(1).querySelectorAll('[data-act="undo-print"]');
  eq(buttons.length, 1, 'only a print still in Recent bookings can be undone');
  await click(buttons[0]);
  await until(dialogOpen, 'asks first');
  assert(dialogText().includes('Benchy used 40.0 g from this spool'), 'naming the print and the grams: ' + dialogText());
  await yes();
  eq(lastOf('usage_undo'), {type: 'usage_undo', run: 'p-1700000000', spool: 1, grams: 40}, 'undone for this spool and the amount confirmed only');
  post({type: 'usage', usage: {enabled: true, mode: 'ask', prints: [], notice: ''}});
  await settle();
  assert(!toasts().includes('Error:'), 'a done undo shows no error: ' + toasts());
`);
test('a booking notice is an error only when Spooler had to stop', `
  await spools(SPOOLS);
  post({type: 'usage', usage: {enabled: true, mode: 'ask', prints: [], notice: 'Spoolman has the change, but Spooler could not update its history file.', tone: 'warn'}});
  await until(() => toasts().includes('history file'), 'the notice shows');
  assert(!toasts().includes('Error:'), 'a warning, not an error: ' + toasts());
  post({type: 'usage', usage: {enabled: true, mode: 'ask', prints: [], notice: 'Spooler could not save its booking state.', tone: 'error'}});
  await until(() => toasts().includes('booking state'), 'the stop shows');
  assert(toasts().includes('Error:'), 'a stop is an error: ' + toasts());
`);
const shortWait = {host: 'const timer = window.setTimeout; window.setTimeout = (f, ms, ...args) => timer(f, ms === 30000 ? 800 : ms, ...args);'};
const pendingUse = `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await weightForm(1, 'Grams used');
  await type(q('#sc-in-1'), '50');
  const go = () => q('[data-detail="1"] [data-act="sp-go"]');
  await click(go());
  const first = lastOf('spool_action');
  eq(first.action, 'use', 'deduction sent');
  assert(go().disabled, 'the form waits');
`;
test('pending weight stays locked when Show archived answers first', pendingUse + `
  await click(byTest('filters-toggle'));
  await click(q('label[for="sv-arch"]'));
  eq(lastOf('spool_action').action, 'show_archived', 'filter requested');
  const n = sentOf('refresh').length;
  await answered('show_archived');
  eq(sentOf('refresh').length, n + 1, 'refreshes the filtered list separately');
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false, archived: true}});
  assert(go() && go().disabled && q('#sc-in-1').value === '50', 'the filter cannot clear the pending form');
  await post({type: 'action_result', action: 'comment', request: first.request, ok: true});
  await post({type: 'action_result', action: 'use', ok: true});
  assert(go() && go().disabled, 'a different action or missing request cannot release the wait');
  await post({type: 'action_result', action: 'use', request: first.request, ok: false, text: 'refused'});
  assert(!go().disabled && q('#sc-in-1').value === '50', 'the actual refusal permits correction');
  eq(sentOf('spool_action').filter(m => m.action === 'use').length, 1, 'one debit only');
`);
test('pending weight answers first and a refused filter cannot settle the next write', pendingUse + `
  await click(byTest('filters-toggle'));
  await click(q('label[for="sv-arch"]'));
  await post({type: 'action_result', action: 'use', request: first.request, ok: true});
  assert(!go(), 'the original write closes its own form');
  await weightForm(1, 'Grams used');
  await type(q('#sc-in-1'), '22');
  await click(go());
  const second = lastOf('spool_action');
  await post({type: 'action_result', action: 'show_archived', ok: false, text: 'Filter was not saved'});
  assert(toasts().includes('Filter was not saved') && go().disabled, 'filter error is shown independently');
  await post({type: 'action_result', action: 'use', request: second.request, ok: true});
  assert(!go(), 'the later write closes its own form');
`);
test('pending weight ignores an old reply after a timeout and a second attempt', pendingUse + `
  await until(() => !go().disabled && toasts().toLowerCase().includes('unknown'), 'an unknown result leaves the typed amount to check');
  await type(q('#sc-in-1'), '35');
  await click(go());
  const second = lastOf('spool_action');
  await post({type: 'action_result', action: 'use', request: first.request, ok: true});
  assert(go() && go().disabled && q('#sc-in-1').value === '35', 'a late response cannot settle another deduction');
  assert(Number.isInteger(first.request) && second.request > first.request, 'different request numbers');
  await post({type: 'action_result', action: 'use', request: second.request, ok: true});
  assert(!go(), 'own reply closes the form');
`, shortWait);
test('weights and grams fields validate before sending (no blank grams)', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await weightForm(1, 'Grams used');
  assert(q('[data-detail="1"] [data-act="sp-go"]').disabled, 'Save waits for grams');
  await type(q('#sc-in-1'), 'abc');
  assert(q('[data-detail="1"] [data-act="sp-go"]').disabled && text(panel(1)).includes('Enter a number of grams'), 'invalid explained');
  await type(q('#sc-in-1'), '12,5');
  await press('Enter');
  const use = sentOf('spool_action').find(m => m.action === 'use');
  eq(use.grams, 12.5, 'decimal comma accepted, sent as a number');
  await answered('use');
  await open(1);
  await weightForm(1, 'Grams used');
  for (const bad of ['0', '-3', '100001']) {
    await type(q('#sc-in-1'), bad);
    assert(q('[data-detail="1"] [data-act="sp-go"]').disabled && text(panel(1)).includes('above 0'), bad + ' refused before sending');
  }
  eq(sentOf('spool_action').filter(m => m.action === 'use').length, 1, 'nothing more sent');
`);

test('grams left: set from the card, 0 allowed for an empty spool', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await weightForm(1, 'Grams left');
  assert(text(panel(1)).includes('0 for an empty spool'), 'explains');
  await type(q('#sc-in-1'), '-2');
  assert(q('[data-detail="1"] [data-act="sp-go"]').disabled && text(panel(1)).includes('from 0 to 100,000'), 'negative refused');
  await type(q('#sc-in-1'), '0');
  await press('Enter');
  const left = sentOf('spool_action').find(m => m.action === 'remaining');
  eq([left.id, left.grams, left.origin], [1, 0, 3], 'sent with the list origin');
  await answered('remaining');
  await open(1);
  await weightForm(1, 'Grams left');
  await type(q('#sc-in-1'), '412,5');
  await press('Enter');
  eq(lastOf('spool_action').grams, 412.5, 'decimal comma');
  await answered('remaining');
  await open(1);
  await weightForm(1, 'Grams left');
  await type(q('#sc-in-1'), '1,250');
  await press('Enter');
  eq(lastOf('spool_action').grams, 1250, 'typed as the page shows it: English groups with ",", so 1250, never 1.25 (SPL-005)');
`);
test('a note is added, edited and removed from the card', `
  await spools([{...SPOOLS[0], comment: ''}, {...SPOOLS[1], comment: 'tangled <b>once</b>'}], {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(btn('Note', panel(1)));
  eq(q('#sc-in-1').value, '', 'no note yet: an empty field');
  await type(q('#sc-in-1'), 'Dry before use');
  await click(q('[data-detail="1"] [data-act="sp-go"]'));
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'comment', id: 1, origin: 3, comment: 'Dry before use', request: 1}, 'saved');
  await answered('comment');
  await open(2);
  await click(btn('Note', panel(2)));
  eq(q('#sc-in-2').value, 'tangled <b>once</b>', 'starts from the current note');
  assert(!q('[data-detail="2"] [data-act="sp-go"]').disabled, 'clearing is allowed');
  await type(q('#sc-in-2'), '');
  await click(q('[data-detail="2"] [data-act="sp-go"]'));
  eq(lastOf('spool_action').comment, '', 'empty removes it');
`);
test('add several spools of a filament at once', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await more(1, 'Add a spool of this filament');
  await until(() => dialogOpen());
  assert(dialogText().includes('Each one starts full'), 'says what is added');
  eq(q('#dlg-input').value, '1', 'one by default');
  await yes();
  const one = lastOf('spool_action');
  eq([one.action, one.filament, 'count' in one], ['add', SPOOLS[0].filament.id, false], 'one spool: no count sent');
  await answered('add');
  await open(1);
  await more(1, 'Add a spool of this filament');
  await until(() => dialogOpen());
  await type(q('#dlg-input'), '4');
  await yes();
  eq(lastOf('spool_action').count, 4, 'four');
  await answered('add');
  const before = sentOf('spool_action').length;
  await open(1);
  await more(1, 'Add a spool of this filament');
  await until(() => dialogOpen());
  await type(q('#dlg-input'), '25');
  await yes();
  eq(sentOf('spool_action').length, before, 'too many: nothing sent');
  assert(alerts().includes('1 to 20'), 'and why: ' + alerts());
`);

test('the detail asks for history once the list settles; a pick asks at once; rows control the detail', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await until(() => sentOf('spool_detail').length === 1, 'first row asked after the list settled');
  const before = sentOf('spool_detail').length;
  for (const v of ['shelf b', 'shelf a', 'shelf b']) { const el = byTest('search'); el.value = v; el.dispatchEvent(new Event('input')); await sleep(60); }
  await until(() => sentOf('spool_detail').length > before, 'asked after typing stopped');
  await sleep(400);
  eq(sentOf('spool_detail').slice(before).map(m => m.id), [2], 'one request, for the row shown once typing stopped');
  const el = byTest('search'); el.value = ''; el.dispatchEvent(new Event('input')); await settle();
  // Spool 1 is the top row again and its request is due after the settle time; pick spool 2, which is not the top
  // row, so the request the pick sends can't be confused with that one, whenever it fires.
  const of2 = () => sentOf('spool_detail').filter(m => m.id === 2).length;
  const n = of2();
  await open(2);
  eq([of2(), lastOf('spool_detail').id], [n + 1, 2], 'a pick asks at once');
  eq(row(2).getAttribute('aria-controls'), 'sp-detail', 'the row controls the detail');
  assert(q('#sp-detail') === panel(2), 'and the detail is that element');
`);
test('N1: the shown spool is asked again when an action settles and when a newer list arrives', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 40, cost: 1, rate: 20, weeks: 20, prints: [{time: 1700000000, name: 'Benchy', grams: 40, cost: 1}]}});
  const asked = () => sentOf('spool_detail').filter(m => m.id === 1).length;
  let n = asked();
  await more(1, 'Mark dried today');
  // The result and the list it refreshes, delivered together: they make one request. (Arriving more than the settle
  // time apart, they would make two; the page only coalesces a burst.)
  const result = post({type: 'action_result', request: writeRequest('dried'), ok: true, action: 'dried', text: 'Spool #1 updated'});
  await Promise.all([result, spools(SPOOLS, {display: {...DEFAULTS, group_same: false}})]);
  await until(() => asked() > n, 'asked again after the action');
  await sleep(400);
  eq(asked(), n + 1, 'a result and its list arriving together make one request');
  assert(text(panel(1)).includes('Benchy'), 'the old history stays until the new one arrives');
  n = asked();
  await spools([{...SPOOLS[0], remaining_weight: 300}, SPOOLS[1]], {display: {...DEFAULTS, group_same: false}});
  await until(() => asked() > n, 'asked again for a newer list');
  await more(1, 'Mark dried today');
  await post({type: 'action_result', request: writeRequest('dried'), ok: false, action: 'dried', text: 'refused'});
  await sleep(400);
  eq(asked(), n + 1, 'a refused action asks nothing');
`);
test('N2: the same id from another source is another spool; only Spoolman is asked', `
  await spools([SPOOLS[0]], {display: {...DEFAULTS, group_same: false}});
  await open(1);
  const n = sentOf('spool_detail').length;
  await spools([SPOOLS[0]], {source: 'bambu', display: {...DEFAULTS, group_same: false}});
  await sleep(400);
  eq(sentOf('spool_detail').length, n, 'Bambu Cloud has no history: nothing asked');
  assert(!/Loading/.test(text(panel(1))), 'no Loading stuck on the Bambu spool: ' + text(panel(1)));
  await spools([SPOOLS[0]], {source: 'spoolman', display: {...DEFAULTS, group_same: false}});
  await until(() => sentOf('spool_detail').length > n, 'back on Spoolman: asked afresh for the same id');
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: 0, rate: null, weeks: null, prints: []}});
  assert(!/Loading/.test(text(panel(1))), 'the answer shows: ' + text(panel(1)));
`);
test('history refuses superseded replies across servers and refreshes of the same spool', `
  const load = origin => spools([SPOOLS[0]], {origin, display: {...DEFAULTS, group_same: false}});
  const history = name => ({id: 1, sign: '£', grams: 40, cost: 1, rate: 20, weeks: 20, prints: [{time: 1700000000, name, grams: 40, cost: 1}]});
  await load(3);
  await open(1);
  const old = lastOf('spool_detail');
  await load(4);
  await open(1);
  const first = lastOf('spool_detail');
  await post({...first, detail: history('New server')});
  await post({...old, detail: history('Previous server')});
  assert(text(panel(1)).includes('New server') && !text(panel(1)).includes('Previous server'), 'the former server cannot replace this history');
  eq([old.origin, first.origin], [3, 4], 'the reads identify their list');
  const refresh = async () => {
    const n = sentOf('spool_detail').length;
    await load(4);
    await until(() => sentOf('spool_detail').length > n, 'fresh detail asked');
    return lastOf('spool_detail');
  };
  const earlier = await refresh(), latest = await refresh();
  assert(Number.isInteger(latest.ref) && earlier.ref !== latest.ref, 'each refresh has its own ref');
  await post({...earlier, detail: history('Superseded')});
  await post({...latest, origin: 3, detail: history('Wrong server')});
  await post({type: 'spool_detail', detail: history('Unidentified')});
  assert(text(panel(1)).includes('New server'), 'only the latest request for this server can replace the old answer');
  await post({...latest, detail: history('Newest')});
  await post({...earlier, detail: history('Older')});
  assert(text(panel(1)).includes('Newest'), 'a slower refresh cannot put old history back');
`);
test('detail facts follow the Display switches', `
  await spools([{...SPOOLS[0], price: 20, extra: {dried: '"2026-11-01"'}, rfid_tags: ['04AB']}], {display: {...DEFAULTS, group_same: false, location: false, dried: false, rfid: false}});
  await open(1);
  const facts = vis(q('.oui-kv', panel(1)) || panel(1));
  for (const k of ['LOCATION', 'DRIED', 'RFID TAG']) assert(!facts.toUpperCase().includes(k), 'hidden: ' + k + ' in ' + facts);
  assert(facts.toUpperCase().includes('PRICE'), 'price has no switch and stays');
  assert(!facts.toUpperCase().includes('USED SO FAR') && !facts.includes('—'), 'a fact with nothing to say is left out: ' + facts);
  await spools([{...SPOOLS[0], location: ''}], {display: {...DEFAULTS, group_same: false}});
  assert(/Location ?—/.test(vis(q('.oui-kv', panel(1)))), 'the location stays, also unset: ' + vis(q('.oui-kv', panel(1))));
`);
test('narrow: no spool opens by itself; a pick opens its detail in place of the list, with a way back', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await sleep(400);
  assert(!q('[data-detail]') && !sentOf('spool_detail').length, 'the list has the page until a spool is picked');
  await open(2);
  await until(() => document.activeElement && document.activeElement.matches('#sp-detail .oui-panel-title'), 'focus on the detail heading');
  assert(q('.sp-list').offsetParent === null, 'the detail takes the place of the list');
  eq(text(byTest('detail-back')), '← Spools', 'with a link back');
  await click(byTest('detail-back'));
  assert(!q('[data-detail]') && q('.sp-list').offsetParent !== null, 'back on the list');
  eq(document.activeElement, row(2), 'on the row it was opened from');
`, { width: 720 });
test('380 px dock: every tab is reachable, icons only, named', `
  await spools(SPOOLS, {stats: {on: true, cur: 'spoolman'}});
  const tabs = qa('[role=tab]');
  assert(tabs.length >= 2, 'tabs: ' + tabs.length);
  for (const b of tabs) {
    const r = b.getBoundingClientRect();
    assert(r.left >= 0 && r.right <= innerWidth, 'inside the bar: ' + b.dataset.tab + ' ' + r.left + '..' + r.right);
    assert(b.title && text(b).startsWith(b.title), 'named and with a tooltip: ' + b.dataset.tab);
  }
`, { width: 380, mode: 'main' });
test('380 px dock: no tab runs wider than the window, and an open (i) stays inside it', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}, peers: {u1control: true},
    printers: [{id: 'p1', name: 'X1C', ip: '192.168.1.50', has_code: true, units: []}]});
  // A printer header with a long state (the link failed) and two actions must not set the page's width either.
  await post({type: 'live', live: {links: {p1: 'unreachable'}, printers: []}});
  // A module header with two buttons (the plate check) must wrap, not set the page's width.
  await post({type: 'plate', time: '10:42', rows: [{status: 'ok', colour: '111111', slots: 'Slot 1', name: 'Black', meta: 'Acme · Shelf A', fill: .4, spool_colour: '111111', need_pct: .1, headline: 'Enough', detail: 'Needs 96 g, 400 g left', ids: [1], first: 0}]});
  let bubbles = 0;
  for (const name of ['spools', 'printer', 'stats']) {
    await tab(name); await settle();
    assert(document.documentElement.scrollWidth <= innerWidth, name + ': no sideways scroll (' + document.documentElement.scrollWidth + ' px)');
    const b = qa('.oui-hint-btn').find(e => e.offsetParent !== null);
    if (!b) continue;
    b.focus(); await settle();
    const r = q('.oui-hint-bubble', b.parentElement).getBoundingClientRect();
    assert(r.left >= 0 && r.right <= innerWidth && r.width >= 200, name + ': the bubble is inside the window: ' + r.left + '..' + r.right);
    b.blur(); bubbles++;
  }
  assert(byTest('plate'), 'the plate check is on the Printer tab');
  const state = q('.oui-panel-meta .oui-status', byTest('plate'));
  assert(state.scrollWidth <= state.clientWidth + 1 && text(state) === 'Quantity OK', 'its state chip is whole: ' + text(state));
  assert(text(q('.pp .oui-status')).includes('Can’t reach 192.168.1.50'), 'the failed link says so in the printer header');
  // Under a state too long for the line, the printer's chip goes to its own line: never clipped out of sight.
  await tab('printer'); await settle();
  const chip = byTest('printer-chip'), cr = chip.getBoundingClientRect(), mr = chip.closest('.oui-panel-meta').getBoundingClientRect(), sr = q('.pp .oui-status').getBoundingClientRect();
  eq(text(chip), 'Set by hand', 'the chip of a printer set by hand');
  assert(cr.width > 0 && cr.left >= mr.left - 1 && cr.right <= mr.right + 1 && cr.bottom <= mr.bottom + 1 && chip.scrollWidth <= chip.clientWidth + 1, 'the chip is whole and inside the header: ' + [cr.left, cr.right, mr.left, mr.right]);
  assert(cr.top >= sr.bottom - 1 && sr.right <= innerWidth, 'on its own line under the state, which stays inside the window');
  assert(bubbles >= 2, 'the Spools and Printer headers have their (i)');
`, { width: 380, mode: 'main' });
test('page grammar: each tab opens with a page header and one primary action; the detail is neutral with one large figure', `
  await spools([...SPOOLS, {...SPOOLS[0], id: 9, remaining_weight: 40}], {display: {...DEFAULTS, group_same: false}, usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}});
  const head = q('.sv > .oui-pagehead');
  eq(text(q('.oui-pagehead-title', head)), 'Spools', 'what the page shows');
  eq(vis(q('.oui-pagehead-meta', head)), '3 spools · 1,420 g left Low stock: 1', 'count and what is left, then how many are low as a chip');
  eq(text(byTest('head-low')), 'Low stock: 1', 'the low count is a warning chip');
  assert(q('[data-test="sync"]', head) && q('[data-test="add-spool"]', head), 'Sync and Add are the page actions');
  assert(byTest('sync').title.includes('2 OrcaSlicer filament presets'), 'the presets made are said on Sync Presets: ' + byTest('sync').title);
  eq(text(byTest('count')), '', 'the toolbar counts only while a search or filter narrows the list');
  await open(1);
  const primary = () => qa('.oui-page .oui-btn').filter(b => b.offsetParent !== null && !/oui-btn-(secondary|danger|text)/.test(b.className)).map(text);
  eq(primary(), ['Add Spool'], 'one primary action on the page');
  const d = panel(1);
  assert(d.closest('.oui-split[data-detail]'), 'the detail sits beside the list in the shared split');
  assert(!q('.oui-hero, .oui-on-band', d) && q('.oui-well .oui-spool', d), 'the spool on a neutral well, no filled block');
  eq(text(q('.sd-figure', d)), '400', 'the amount is the one large figure');
  assert(vis(d).includes('400 g of 1,000 g · 40%'), 'with what it is out of: ' + vis(q('.sd-amount', d)));
  await spools([...SPOOLS, {...SPOOLS[0], id: 9, remaining_weight: 40}], {display: {...DEFAULTS, group_same: false}, usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}, weight_display: 'percent'});
  assert(vis(panel(1)).includes('40% · 400 g of 1,000 g'), 'the percentage first when Settings asks for it: ' + vis(q('.sd-amount', panel(1))));
  await tab('printer');
  eq(text(q('.pv > .oui-pagehead .oui-pagehead-title')), 'Printer', 'printer tab header');
  eq(primary(), ['Add printer'], 'no printers yet: Add printer is the way out');
  await tab('stats');
  assert(text(q('.stv > .oui-pagehead .oui-pagehead-title')) === 'Stats' && q('.stv > .oui-pagehead [data-test="period"]'), 'stats tab header holds the period');
`);

// ------------------------------------------------------------------ status, errors, empty states (F10, S01, S02, B-20)
test('F10: a read error keeps the old list of the same source, marked; another source drops it', `
  await spools([{id: 1, remaining_weight: 100, filament: {id: 1, name: 'OldSpool', material: 'PLA'}}]);
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE', error_code: 'read_failed'});
  assert(text(byTest('stale')).includes('SYNTHETIC OFFLINE') && text(byTest('stale')).includes('may be out of date'), 'marked old');
  assert(card(1), 'old list kept');
  await type(byTest('search'), 'old');
  assert(card(1) && byTest('stale'), 'survives filtering');
  await post({type: 'spools', ok: false, error: 'No Spoolman URL configured yet', error_code: 'no_url'});
  assert(!card(1) && byTest('empty-no-url'), 'another source: list dropped, first-use state');
  assert(btn('Open Settings', byTest('empty-no-url')), 'next step offered (S02)');
  assert(byTest('sync').disabled, 'actions that need Spoolman are off (S02)');
  assert(document.body.textContent.includes('no Spoolman address set'), 'with the reason');
  await post({type: 'spools', ok: true, origin: 4, source: 'spoolman', spools: [], peers: {u1control: false}});
  assert(byTest('empty-none') && !byTest('stale') && !byTest('empty-no-url'), 'empty stock is not an error (S01)');
  assert(!byTest('sync').disabled, 'actions back');
`);
test('S02: a failed first read offers retry and Settings', `
  await post({type: 'spools', ok: false, error: 'Connection refused', error_code: 'read_failed'});
  assert(byTest('empty-error') && btn('Try again', byTest('empty-error')) && btn('Open Settings', byTest('empty-error')), 'actions');
  const before = sentOf('refresh').length;
  await click(btn('Try again', byTest('empty-error')));
  eq(sentOf('refresh').length, before + 1, 'retry asks for a read');
  await click(btn('Open Settings', byTest('empty-error')));
  eq(lastOf('settings').type, 'settings', 'settings asked');
`);
test('a retry that fails with the same error as before still settles its toast', `
  await post({type: 'spools', ok: false, error: 'Connection refused', error_code: 'read_failed'});
  await click(btn('Try again', byTest('empty-error')));
  assert(toasts().includes('Reading the spool list'), 'pending shown: ' + toasts());
  await post({type: 'spools', ok: false, error: 'Connection refused', error_code: 'read_failed'});
  assert(!toasts().includes('Reading the spool list'), 'the same error answers the retry: ' + toasts());
  assert(alerts().includes('Connection refused'), 'and is shown: ' + alerts());
`);
test('B-20: action errors stay until closed and are announced; successes clear', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(byTest('sync'));
  assert(toasts().includes('Syncing presets'), 'pending announced: ' + toasts());
  await sleep(6000);
  assert(toasts().includes('Syncing presets'), 'a waiting toast outlives the 5 s info timeout until its answer: ' + toasts());
  await post({type: 'sent', ok: false, text: 'Spoolman refused the filament'});
  assert(alerts().includes('Error:') && alerts().includes('Spoolman refused the filament'), 'error in role=alert: ' + alerts());
  assert(!toasts().includes('Syncing presets'), 'the answer replaces the waiting toast: ' + toasts());
  await sleep(9000);
  assert(alerts().includes('Spoolman refused'), 'still there after 9 s');
  await click(btn('Close', liveToasts().find(x => x.getAttribute('role') === 'alert')));
  await until(() => !alerts(), 'closed');
  await open(1);
  await more(1, 'Mark dried today');
  await post({type: 'action_result', request: writeRequest('dried'), action: 'dried', ok: true, text: 'Spool #1 updated'});
  assert(toasts().includes('Spool #1 updated'), 'success shown');
  await sleep(5600);
  await until(() => !toasts().includes('Spool #1 updated'), 'success clears after 5 s');
`, { slow: true });
test('toasts: one stack bottom-right, each with a Close button', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await post({type: 'sent', ok: false, text: 'First failure'});
  await open(2);
  await more(2, 'Mark dried today');
  await post({type: 'action_result', request: writeRequest('dried'), action: 'dried', ok: true, text: 'Spool #2 updated'});
  const host = q('.oui-toasts');
  eq(qa('.oui-toasts').length, 1, 'one host');
  assert(host.getAttribute('aria-label') === 'Messages', 'named region');
  const items = liveToasts();
  eq(items.length, 2, 'stacked: ' + toasts());
  // The older toast slides up to make room (the host's move transition): measured once it has.
  await until(() => items[0].getBoundingClientRect().bottom <= items[1].getBoundingClientRect().top + 1, 'newest at the bottom');
  // Measured against the area the page shows: innerWidth and innerHeight also count the scrollbars, which headless Chrome
  // draws on the Windows and macOS runners (15 px) and not on Linux or with overlay scrollbars.
  const placed = () => {
    const r = items[1].getBoundingClientRect(), w = document.documentElement.clientWidth, h = document.documentElement.clientHeight;
    assert(r.left >= 0 && r.top >= 0 && r.right <= w && r.bottom <= h, 'the whole toast in view: ' + [r.left, r.top, r.right, r.bottom, w, h].map(Math.round));
    assert(w - r.right <= 24 && h - r.bottom <= 24, 'bottom-right, where the page has no primary actions: ' + (w - r.right) + ',' + (h - r.bottom));
  };
  placed();
  // The same with a classic scrollbar on every runner.
  const bar = document.head.appendChild(Object.assign(document.createElement('style'), {textContent: '::-webkit-scrollbar{width:15px;height:15px}'}));
  await settle();
  assert(innerWidth - document.documentElement.clientWidth >= 15, 'the scrollbar takes room: ' + (innerWidth - document.documentElement.clientWidth));
  placed();
  bar.remove();
  await settle();
  assert(items.every(x => btn('Close', x)), 'every toast has Close');
  await click(btn('Close', items[0]));
  await until(() => liveToasts().length === 1 && !toasts().includes('First failure'), 'closed one leaves');
`, { width: 380 });
test('banners: a dismissed notice stays dismissed while the same condition lasts, and comes back when it changes', `
  await spools([{id: 1, remaining_weight: 100, filament: {id: 1, name: 'OldSpool', material: 'PLA'}}]);
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE A', error_code: 'read_failed'});
  assert(byTest('stale'), 'shown');
  await click(btn('Close', byTest('stale')));
  await until(() => !byTest('stale'), 'dismissed');
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE A', error_code: 'read_failed'});
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE A', error_code: 'read_failed'});
  await settle();
  assert(!byTest('stale'), 'same condition on the next polls: stays dismissed');
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE B', error_code: 'read_failed'});
  await until(() => byTest('stale'), 'a new condition: back');
  assert(text(byTest('stale')).includes('SYNTHETIC OFFLINE B'), 'with the new reason');
`);
test('banners: a closed notice shows again when its condition clears and later returns', `
  await spools([{id: 1, remaining_weight: 100, filament: {id: 1, name: 'OldSpool', material: 'PLA'}}]);
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE R', error_code: 'read_failed'});
  assert(byTest('stale'), 'shown');
  await click(btn('Close', byTest('stale')));
  await until(() => !byTest('stale'), 'closed');
  await spools([{id: 1, remaining_weight: 100, filament: {id: 1, name: 'OldSpool', material: 'PLA'}}]);
  await settle();
  assert(!byTest('stale'), 'condition cleared');
  await post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE R', error_code: 'read_failed'});
  await until(() => byTest('stale'), 'the same problem returning shows again');
  assert(text(byTest('stale')).includes('SYNTHETIC OFFLINE R'), 'same reason');
`);
test('S03: Send acts on the preset picked in the spool detail, and explains itself (#38)', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  assert(!byTest('send'), 'no Send before the detail says which presets the spool has');
  const nextDetail = async () => {
    const n = sentOf('spool_detail').length;
    await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
    await until(() => sentOf('spool_detail').length > n, 'a new detail request');
  };
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [],
    presets: [{name: '_local/spooler/PLA #1 @Snapmaker U1', label: 'Snapmaker U1', linked: false}, {name: '_local/spooler/PLA #1 @Sovol SV06', label: 'Sovol SV06', linked: false}]}});
  await until(() => byTest('send'), 'Send shown');
  eq(text(byTest('send')), 'Send to Spoolman', 'label');
  assert(text(q('#' + byTest('send').getAttribute('aria-describedby'))).includes('unsaved edits of the preset picked here'), 'description');
  eq(text(q('.oui-select-label', byTest('preset-pick'))), 'Snapmaker U1', 'first preset picked, named by its printer');
  assert(!/@|_local|PLA #1/.test(text(byTest('preset-pick'))), 'never by the raw name of the preset: ' + text(byTest('preset-pick')));
  eq(text(q('label', byTest('detail-preset'))), 'Send settings from', 'the field says what it is for');
  await click(byTest('send'));
  eq(lastOf('send'), {type: 'send', spool: 1, preset: '_local/spooler/PLA #1 @Snapmaker U1', origin: 3}, 'sent with the spool, the picked preset and the list origin');
  await nextDetail();
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [],
    presets: [{name: 'My PLA', label: 'Snapmaker U1', linked: true}]}});
  await until(() => text(byTest('preset-pick')).includes('My PLA · your preset'), 'a linked preset is named as yours');
  await post({type: 'sent', ok: true, text: 'Sent.'});
  await until(() => !byTest('send').disabled, 'a filament link sends');
  await nextDetail();
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [],
    presets: [{name: 'My PLA', label: 'Snapmaker U1', linked: true, own: true}, {name: '_local/spooler/PLA #1 @Sovol SV06', label: 'Sovol SV06', linked: false}]}});
  await until(() => byTest('send').disabled, 'a link of this spool alone is not sent');
  assert(text(byTest('send-help')).includes('Linked to this spool only'), 'and says why');
  assert(text(q('#' + byTest('send').getAttribute('aria-describedby'))).includes('Linked to this spool only'), 'Send is described by the reason itself, not by the (i) button');
  await nextDetail();
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [], presets: []}});
  await until(() => byTest('no-presets'), 'no preset yet: says how to get one');
  assert(!byTest('send'), 'nothing to send');
  // The plugin says which presets have something to send: only those are offered, and with none the block is gone.
  await nextDetail();
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [],
    presets: [{name: '_local/spooler/PLA #1 @Snapmaker U1', label: 'Snapmaker U1', linked: false, send: false},
              {name: '_local/spooler/PLA #1 @Sovol SV06', label: 'Sovol SV06', linked: false, send: true}]}});
  await until(() => byTest('send'), 'Send shown for the preset with edits');
  eq(text(q('.oui-select-label', byTest('preset-pick'))), 'Sovol SV06', 'only the preset with something to send is offered');
  await nextDetail();
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [],
    presets: [{name: '_local/spooler/PLA #1 @Snapmaker U1', label: 'Snapmaker U1', linked: false, send: false}]}});
  await until(() => !byTest('detail-preset'), 'nothing to send: no Send block');
  assert(!byTest('no-presets'), 'and no "no presets" note: the spool has one');
  const asked = sentOf('spool_detail').length;
  await post({type: 'sent', ok: true, text: 'Sent.'});
  await until(() => sentOf('spool_detail').length > asked, 'after a send the detail asks again what is left to send');
`);
test('X01/X05: with U1 Control running, each tab says where the U1 lives and why two tabs', `
  await spools(SPOOLS, {peers: {u1control: true}});
  assert(text(byTest('peer-u1')).includes('U1 Control tab'), 'spools tab line');
  assert(!document.body.textContent.includes('u1control'), 'named U1 Control, never u1control');
  assert(text(byTest('peer-u1')).includes('no way to hide a tab'), 'honest about the host limit');
  const hint = byTest('peer-u1').closest('.oui-hint'), bubble = q('.oui-hint-bubble', hint);
  assert(hint.closest('.oui-pagehead'), 'behind the page header (i)');
  eq([q('button', hint).getAttribute('aria-label'), q('button', hint).getAttribute('aria-describedby')], ['Why two tabs?', bubble.id], 'the (i) is named and described by the note');
  q('button', hint).focus(); await settle();
  assert(getComputedStyle(bubble).display !== 'none', 'opens on keyboard focus');
  await press('Escape');
  assert(getComputedStyle(bubble).display === 'none', 'Escape closes it');
  await tab('printer');
  const there = qa('[data-test="peer-u1"]').find(e => e.closest('.pv'));
  assert(text(there).includes('This tab shows what Spooler reads') && there.closest('.oui-pagehead'), 'the printer tab has its own line, in its header (i)');
  await spools(SPOOLS, {peers: {u1control: false}});
  assert(!byTest('peer-u1'), 'solo: nothing');
`);

// ------------------------------------------------------------------ printer tab (F11, F12, test_printer_control, X05)
test('slot card shows the spool details and says it was linked by U1 Control', `
  await spools(SPOOLS, {printers: [{id: 'auto-u1', name: 'U1', auto: true, ip: '10.0.0.5', units: []}], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {...LIVE, links: {'auto-u1': 'live'}}});
  const c = q('.tc');
  for (const s of ['Acme', 'PLA', '980 g of 1,000 g left', 'Shelf B', 'linked by U1 Control'])
    assert(text(c).includes(s), 'slot card has ' + s + ': ' + text(c));
  assert(c.getAttribute('title').includes('OrcaSlicer preset: Acme PLA Black') && !/@U1|_local/.test(c.getAttribute('title') + text(c)), 'the preset by its name, without the printer part or the folder Spooler keeps it in');
  assert(!q('[data-test="slot-preset"]', c), 'the preset Spooler made of this very filament repeats it: no line of its own');
  await post({type: 'live', live: {...LIVE, links: {'auto-u1': 'live'}, printers: [{...LIVE.printers[0], units: [{id: 0, kind: 'ams', trays: [{...TRAY, profile: 'My tuned PLA @U1'}]}]}]}});
  eq(text(q('[data-test="slot-preset"]', q('.tc'))), 'My tuned PLA', 'another preset is named on the card');
  await post({type: 'live', live: {...LIVE, links: {'auto-u1': 'live'}}});
  assert(!text(c).includes('#111111'), 'no colour code unless its Display switch is on');
  assert(c.getAttribute('title').includes('Spool linked by U1 Control'), 'tooltip names U1 Control (X05)');
  eq(qa('[data-source]', c).map(e => [e.dataset.source, text(e)]), [['spoolman', '980 g of 1,000 g left'], ['printer', 'printer reports 98%']], 'one amount, from Spoolman, with what the printer reports as a caption');
  eq(qa('.oui-level', c).length, 1, 'and one bar, from the same amount');
  await spools(SPOOLS, {printers: [{id: 'auto-u1', name: 'U1', auto: true, ip: '10.0.0.5', units: []}], live_ok: true, display: {...DEFAULTS, head_colour_code: true}});
  assert(text(q('.tc')).includes('#111111'), 'the colour code with its switch on, in capitals: ' + text(q('.tc')));
`);
test('slot spools: the real amount; loaded with no amount the full reel and the unknown badge; empty the bare reel', `
  await spools(SPOOLS, {printers: [{id: 'auto-u1', name: 'U1', auto: true, ip: '10.0.0.5', units: []}], live_ok: true});
  await tab('printer');
  const trays = [{...TRAY, spool: 1, remain: null}, {...TRAY, slot: 1, colour: '2850a8', name: 'Blue', type: 'PETG', spool: null, remain: null, linked: null},
    {slot: 2, empty: true}];
  await post({type: 'live', live: {...LIVE, links: {'auto-u1': 'live'}, printers: [{...LIVE.printers[0], units: [{id: 0, kind: 'ams', trays}]}]}});
  await until(() => qa('.tc').length === 3, 'three slot cards');
  const drawn = qa('.tc .oui-spool').map(s => [s.dataset.level, s.hasAttribute('data-unknown'), s.querySelector('.oui-spool-unknown')?.textContent ?? null]);
  eq(drawn, [['5', false, null], ['1', true, '?']], 'Spoolman 400 of 1000 g; loaded, amount unknown');
  const none = qa('.tc')[2];
  assert(!q('.oui-spool', none) && text(none).includes('Empty') && none.getBoundingClientRect().height < qa('.tc')[0].getBoundingClientRect().height / 2, 'an empty slot is one light row, with no drawn spool');
`);
test('F11: assign and picker are keyboard controls; focus returns to the slot', `
  await spools([{id: 7, remaining_weight: 100, filament: {id: 1, name: 'PLA Black', color_hex: '111111'}}], {printers: [{id: 'p1', name: 'P', units: [{kind: 'ams', slots: [null, null, null, null]}]}]});
  await tab('printer');
  const a = q('[data-focus-key="assign:p1:0:2"]');
  eq(a.getAttribute('aria-label'), 'Assign a spool to slot 3 of P', 'named control');
  a.focus(); await press('Enter');
  await until(() => document.activeElement && document.activeElement.matches('[data-spick="search"]'), 'search focused');
  eq(text(q('[data-focus-key="assign:p1:0:2"]')), 'Cancel', 'the button that opened the picker now closes it, and says so');
  const hint = q('.oui-spick-hint', byTest('picker'));
  eq(text(hint), 'Spools already in a slot are not listed.', 'the note is a line under the swatches');
  assert(!q('.oui-hint', byTest('picker')) && hint.getBoundingClientRect().top >= q('[data-spick="search"]').getBoundingClientRect().bottom, 'nothing sits over the search box');
  eq(text(q('[data-colour] .oui-spick-name', byTest('picker'))), 'PLA Black', 'a swatch is named after its spool');
  assert(!/#[0-9a-f]{6}/i.test(q('[data-colour]', byTest('picker')).title), 'never by a colour code: ' + q('[data-colour]', byTest('picker')).title);
  await press('ArrowDown');
  assert(document.activeElement.matches('[data-colour]'), 'Down moves to the colours');
  await press('Escape');
  await until(() => document.activeElement === q('[data-focus-key="assign:p1:0:2"]'), 'Escape returns to the slot');
  eq(text(q('[data-focus-key="assign:p1:0:2"]')), 'Assign spool', 'which offers to assign again');
  await press('Enter');
  await until(() => document.activeElement && document.activeElement.matches('[data-spick="search"]'));
  await press('Enter');
  eq(lastOf('printers').printers[0].units[0].slots[2], '7', 'Enter takes the first colour, its one spool');
  await until(() => document.activeElement === q('[data-focus-key="clear:p1:0:2"]'), 'focus on the slot\\'s remove button');
`);
test('picker search: words in any order, accents ignored, an id is exact', `
  await spools([{id: 7, remaining_weight: 100, filament: {id: 1, name: 'Preto Fosco', color_hex: '111111', vendor: {name: 'Polymaker'}}},
    {id: 70, remaining_weight: 100, filament: {id: 2, name: 'Café Brown', color_hex: '8d5a3b', vendor: {name: 'Acme'}}}],
    {printers: [{id: 'p1', name: 'P', units: [{kind: 'ams', slots: [null, null, null, null]}]}]});
  await tab('printer');
  q('[data-focus-key="assign:p1:0:2"]').focus(); await press('Enter');
  await until(() => document.activeElement && document.activeElement.matches('[data-spick="search"]'), 'search focused');
  // One swatch per colour, named after its spool: brand and name.
  const preto = 'Polymaker Preto Fosco', cafe = 'Acme Café Brown';
  eq(swatchNames(), [preto, cafe], 'both, before a search');
  const typeIn = async v => { const i = q('[data-spick="search"]'); i.value = v; i.dispatchEvent(new Event('input', {bubbles: true})); await new Promise(r => setTimeout(r, 50)); return swatchNames(); };
  eq(await typeIn('polymaker preto'), [preto], 'vendor and name, any order');
  eq(await typeIn('cafe'), [cafe], 'accents');
  eq(await typeIn('7'), [preto], 'an id is exact: not 70');
  eq(await typeIn('#70'), [cafe], '#id');
`);
test('F12: age alone does not redraw a slot; going stale is shown', `
  await spools(SPOOLS, {printers: [{id: 'p', name: 'X1', auto: true, ip: '10.0.0.9', units: []}], live_ok: true});
  await tab('printer');
  const live = (age, spool) => post({type: 'live', live: {links: {p: 'live'}, printers: [{id: 'p', link: 'p', name: 'X1', age, units: [{id: 0, kind: 'ams', trays: [{...TRAY, spool}]}]}]}});
  await live(1, 1);
  const node = q('.tc');
  await live(6, 1); await live(11, 1);
  assert(q('.tc') === node, 'same element after age-only updates');
  await live(200, 1);
  assert(text(q('.pp')).includes('Not updated for 3 min'), 'stale shown');
  await live(206, 2);
  assert(text(q('.tc')).includes('Shelf B') && !text(q('.tc')).includes('#2'), 'a real change redraws');
`);
test('single-extruder Klipper card: change spool, clear only with a spool, result on the card', `
  const sv = ext => ({id: 'auto-sv', link: 'auto-sv', name: 'SV06', heads: false, units: [], ext, spool_set: true, age: 0});
  await spools([{id: 7, remaining_weight: 100, filament: {id: 1, name: 'PLA Black'}}], {printers: [{id: 'auto-sv', name: 'SV06', auto: true, ip: '10.0.0.7', units: []}], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [sv({...TRAY, spool: 7})]}});
  assert(btn('Change spool') && btn('Clear'), 'change and clear');
  await click(btn('Clear'));
  assert(dialogText().includes('SV06'), 'clear asks');
  await yes();
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: null, origin: 3, expected: 7}, 'clear sent');
  await post({type: 'moon_spool', id: 'auto-sv', ok: false, text: 'SV06 refused <x>'});
  assert(alerts().includes('SV06 refused <x>'), 'result as an error toast, as text: ' + alerts());
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [sv(null)]}});
  assert(btn('Change spool') && !btn('Clear'), 'no active spool: change only');
  await click(btn('Change spool'));
  await pickId(7);
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: 7, origin: 3}, 'set with the list origin');
`);
test('changing the active spool while printing asks again, naming the consequence', `
  const sv = {id: 'auto-sv', link: 'auto-sv', name: 'SV06', heads: false, units: [], ext: {...TRAY, spool: 7}, spool_set: true, age: 0};
  await spools([{id: 7, remaining_weight: 100, filament: {id: 1, name: 'PLA Black'}}, {id: 8, remaining_weight: 900, filament: {id: 2, name: 'PETG Red'}}],
    {printers: [{id: 'auto-sv', name: 'SV06', auto: true, ip: '10.0.0.7', units: []}], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [sv]}});
  await click(btn('Change spool'));
  await pickId(8);
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: 8, origin: 3}, 'first try has no confirmation');
  await post({type: 'moon_spool', id: 'auto-sv', spool: 8, ok: false, confirm: true, state: 'RUNNING', text: 'SV06 is running a print'});
  await until(() => dialogOpen(), 'asks');
  assert(dialogText().includes('SV06 is printing') && dialogText().includes('rest of this print'), 'names the consequence: ' + dialogText());
  assert(!alerts().includes('SV06 is running'), 'not shown as a failure');
  await no();
  eq(sentOf('moon_spool').length, 1, 'go back: nothing more sent');
  await post({type: 'moon_spool', id: 'auto-sv', spool: 8, ok: false, confirm: true, state: 'PAUSE', text: 'paused'});
  await until(() => dialogOpen(), 'asks again');
  assert(dialogText().includes('paused'), 'paused wording');
  assert(qa('button').map(text).some(x => /^Change to spool [^#0-9]+ anyway$/.test(x)), 'answer names the spool: ' + qa('button').map(text).join('|'));
  await yes();
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: 8, origin: 3, confirm: true}, 'confirmed resend');
  await post({type: 'moon_spool', id: 'auto-sv', spool: null, ok: false, confirm: true, state: 'RUNNING', text: 'x'});
  await until(() => dialogOpen());
  assert(btn('Clear it anyway'), 'clear wording');
  await yes();
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: null, origin: 3, expected: 7, confirm: true}, 'confirmed clear');
`);
test('a confirmed spool change keeps the list the spool was picked from (r6)', `
  const sv = {id: 'auto-sv', link: 'auto-sv', name: 'SV06', heads: false, units: [], ext: {...TRAY, spool: 7}, spool_set: true, age: 0};
  const list = [{id: 7, remaining_weight: 100, filament: {id: 1, name: 'PLA Black'}}, {id: 8, remaining_weight: 900, filament: {id: 2, name: 'PETG Red'}}];
  const extra = {printers: [{id: 'auto-sv', name: 'SV06', auto: true, ip: '10.0.0.7', units: []}], live_ok: true};
  await spools(list, extra);
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [sv]}});
  await click(btn('Change spool'));
  await pickId(8);
  await post({type: 'moon_spool', id: 'auto-sv', spool: 8, origin: 3, ok: false, confirm: true, state: 'RUNNING', text: 'x'});
  await until(() => dialogOpen(), 'asks');
  await spools(list, {...extra, origin: 4});
  assert(dialogOpen(), 'still asking');
  await yes();
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'auto-sv', spool: 8, origin: 3, confirm: true}, 'the list it was picked from');
`);
test('change spool is hidden for the U1, filament changers and Bambu Cloud', `
  const u1 = {id: 'auto-u1', link: 'auto-u1', name: 'U1', heads: true, ext: null, spool_set: false, age: 0, units: [{id: 0, kind: 'ams', trays: [TRAY]}]};
  await spools(SPOOLS, {printers: [{id: 'auto-u1', name: 'U1', auto: true, ip: '1.1.1.1', units: []}, {id: 'auto-afc', name: 'AFC', auto: true, ip: '1.1.1.2', units: []}], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-u1': 'live', 'auto-afc': 'live'}, printers: [u1, {...u1, id: 'auto-afc', link: 'auto-afc', name: 'AFC', heads: false}]}});
  assert(!btn('Change spool'), 'not for U1 or lanes');
  await spools(SPOOLS, {source: 'bambu', printers: [{id: 'auto-sv', name: 'SV06', auto: true, ip: '1', units: []}], live_ok: true});
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [{id: 'auto-sv', link: 'auto-sv', name: 'SV06', heads: false, units: [], ext: TRAY, spool_set: true, age: 0}]}});
  assert(!btn('Change spool'), 'not for Bambu Cloud');
`);
test('manual printer editing: add, rename, units, remove with confirmation', `
  await spools(SPOOLS);
  await tab('printer');
  assert(text(q('.pv')).includes('No printers yet'), 'empty state');
  await click(byTest('add-printer'));
  const p = lastOf('printers').printers[0];
  eq(p.name, 'Printer', 'default name');
  await until(() => document.activeElement && document.activeElement.matches('input'), 'name field focused');
  await type(document.activeElement, 'Bench');
  await press('Enter');
  eq(lastOf('printers').printers[0].name, 'Bench', 'renamed');
  await layout('+ AMS'); await layout('+ External spool');
  eq(lastOf('printers').printers[0].units.map(u => [u.kind, u.slots.length]), [['ams', 4], ['ext', 1]], 'units sorted');
  eq(await layoutItems(), ['+ Toolhead', '+ AMS', '+ AMS HT', 'Remove AMS 1', 'Remove External spool', 'Remove printer'], 'one external spool only; every unit can go; the printer last');
  await closeMore();
  await layout('Remove printer');
  await no();
  eq(lastOf('printers').printers.length, 1, 'declined');
  await layout('Remove printer'); await yes();
  eq(lastOf('printers').printers.length, 0, 'removed');
`);
test('a printer found from the presets can be removed, stays removed, and comes back from Add printer', `
  const voron = {id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: []};
  const trident = {id: 'auto-t', name: 'Trident', auto: true, kind: 'moonraker', ip: 'http://10.0.0.10', units: []};
  await spools(SPOOLS, {printers: [voron, trident]});
  await tab('printer');
  const pcard = name => qa('.pp').find(x => text(x.querySelector('.pp-name')) === name);
  assert(pcard('Voron') && q('[data-act="remove-printer"]', pcard('Voron')), 'a found printer has a Remove button');
  eq(q('[data-act="remove-printer"]', pcard('Voron')).getAttribute('aria-label'), 'Remove Voron', 'named by its printer (SPL-080)');
  assert(!q('[data-act="layout"]', pcard('Voron')), 'and no Edit layout: its units come from the printer');
  await click(q('[data-act="remove-printer"]', pcard('Voron')));
  assert(text(q('.oui-dialog, [role="dialog"]')).includes('OrcaSlicer printer presets'), 'the confirm says where it stays');
  await no();
  assert(pcard('Voron') && !lastOf('printer_remove'), 'declined: nothing sent');
  await click(q('[data-act="remove-printer"]', pcard('Voron'))); await yes();
  eq(lastOf('printer_remove'), {type: 'printer_remove', ip: 'http://10.0.0.9'}, 'the plugin is told which host');
  assert(!pcard('Voron') && pcard('Trident'), 'gone from the tab at once');
  // The plugin's answer: the list without it, and it among the removed ones.
  post({type: 'live', live: {links: {}, printers: []}, printers_rev: 5, printers: [trident], removed_printers: [{ip: 'http://10.0.0.9', name: 'Voron'}]});
  await settle();
  assert(!pcard('Voron'), 'a poll does not bring it back');
  await click(byTest('add-printer'));
  await until(() => q('.oui-menu'), 'Add printer offers a menu');
  eq(qa('.oui-menu-item').map(text), ['New printer', 'Add back Voron'], 'a new printer, or the removed one');
  await click(qa('.oui-menu-item').find(x => text(x) === 'Add back Voron')); await settle();
  eq(lastOf('printer_remove'), {type: 'printer_remove', ip: 'http://10.0.0.9', restore: true}, 'added back');
  post({type: 'live', live: {links: {}, printers: []}, printers_rev: 6, printers: [voron, trident], removed_printers: []});
  await settle();
  assert(pcard('Voron'), 'listed again');
  await click(byTest('add-printer')); await settle();
  assert(!q('.oui-menu'), 'nothing removed: Add printer adds at once');
  eq(lastOf('printers').printers.filter(p => !p.auto).length, 1, 'a new hand-added printer');
`);
for (const [lang, width] of [['de_DE', 320], ['pt_BR', 380], ['ru_RU', 380], ['fr_FR', 380]]) {
  test('empty printer panel keeps Add printer in view in ' + lang, `
    await spools(SPOOLS);
    await tab('printer');
    const add = byTest('add-printer'), empty = add.closest('.oui-empty');
    const box = empty.getBoundingClientRect(), button = add.getBoundingClientRect();
    assert(button.width && button.left >= box.left && button.right <= box.right, 'the full action fits its panel');
    const title = q('.oui-empty-text', empty);
    assert(title.clientWidth > 0 && title.scrollWidth <= title.clientWidth + 1, 'the printer message is readable');
    assert(document.documentElement.scrollWidth <= innerWidth, 'no horizontal page scrolling');
    add.focus(); await press('Enter');
    await until(() => lastOf('printers')?.printers?.length === 1 && document.activeElement?.matches('input'), 'keyboard adds a printer and focuses its name');
  `, { width, lang });
}
test('Add printer stops at the 16 hand-added printers the plugin keeps, and says so (SPL-008)', `
  const mine = Array.from({length: 16}, (_, i) => ({id: 'm' + i, name: 'Bench ' + i, units: []}));
  const voron = {id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: []};
  await spools(SPOOLS, {printers: [...mine, voron]});
  await tab('printer');
  assert(byTest('add-printer').disabled && text(byTest('printer-cap')).includes('up to 16 printers added by hand'), 'disabled, with the reason');
  await spools(SPOOLS, {printers: [...mine.slice(1), voron]});
  assert(!byTest('add-printer').disabled && !byTest('printer-cap'), 'found printers do not count: 15 by hand, one more can be added');
`);
test('printer names and addresses: another printer\'s name or address, and an address Spooler cannot use, are refused where typed', `
  await spools(SPOOLS, {printers: [{id: 'p1', name: 'X1', ip: '10.0.0.5', units: []}, {id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: []}]});
  await tab('printer');
  await click(btn('Add printer'));
  const id = lastOf('printers').printers[2].id;
  await until(() => document.activeElement && document.activeElement.matches('input'), 'name field focused');
  eq(['autocorrect', 'autocapitalize', 'spellcheck'].map(k => document.activeElement.getAttribute(k)), ['off', 'off', 'false'], 'no autocorrect on the name');
  await type(document.activeElement, 'voron');
  await press('Enter');
  assert(text(byTest('name-error')).includes('already called voron'), 'a taken name is said where it is typed');
  eq(lastOf('printers').printers[2].name, 'Printer 3', 'and not saved');
  await type(document.activeElement, 'Bench');
  await press('Enter');
  assert(!byTest('name-error'), 'a free name clears it');
  eq(lastOf('printers').printers[2].name, 'Bench', 'renamed');
  const panelOf = () => qa('.pp').find(x => text(x.querySelector('.pp-name')) === 'Bench');
  await click(q('[data-act="link"]', panelOf()));
  for (const el of [byTest('link-ip'), byTest('link-serial')])
    eq([el.getAttribute('autocorrect'), el.getAttribute('autocapitalize'), el.getAttribute('spellcheck')], ['off', 'off', 'false'], 'no autocorrect on address fields');
  eq(q('.pp-link input[type="password"]').getAttribute('autocomplete'), 'off', 'the access code field itself has the hint (SPL-127)');
  await type(byTest('link-ip'), '10.0.0.5:80');
  await click(btn('Save'));
  assert(text(byTest('address-error')).includes('isn’t an address Spooler can use'), 'a port on a Bambu address is refused');
  await type(byTest('link-ip'), '10.0.0.5');
  assert(!byTest('address-error'), 'typing clears it');
  await click(btn('Save'));
  assert(text(byTest('address-error')).includes('Another printer already has this address'), 'the X1 has it');
  await pick(q('[data-test="link-type"]'), 'PrusaLink');
  await type(byTest('link-ip'), 'http://10.0.0.9');
  await click(btn('Save'));
  assert(text(byTest('address-error')).includes('Another printer already has this address'), 'a printer found from the presets has it');
  const saves = sentOf('printers').length;
  await type(byTest('link-ip'), '10.0.0.7');
  await click(btn('Save'));
  assert(!q('.pp-link'), 'saved and closed');
  eq(sentOf('printers').length, saves + 1, 'only the good address was saved');
  eq(lastOf('printers').printers.find(p => p.id === id).ip, '10.0.0.7', 'with its new address');
`);
test('a new printer never takes a name another printer has', `
  await spools(SPOOLS, {printers: [{id: 'p1', name: 'Printer 2', units: []}]});
  await tab('printer');
  await click(byTest('add-printer'));
  eq(lastOf('printers').printers.map(p => p.name), ['Printer 2', 'Printer 3'], 'next free number');
`);
test('network printer: PrusaLink link form, toolheads, and a slice-filled toolhead taken from the live poll', `
  await spools(SPOOLS);
  await tab('printer');
  await click(byTest('add-printer'));
  await press('Enter');
  const id = lastOf('printers').printers[0].id;
  await layout('+ Toolhead'); await layout('+ Toolhead');
  eq(lastOf('printers').printers[0].units.map(u => u.kind), ['tool', 'tool'], 'two toolheads');
  await click(q('[data-act="link"]'));
  assert(vis(q('.pp-link')).includes('Serial number'), 'Bambu asks for the serial');
  await pick(q('[data-test="link-type"]'), 'PrusaLink');
  assert(!vis(q('.pp-link')).includes('Serial number'), 'no serial for PrusaLink');
  assert(vis(q('.pp-link')).includes('Password') && text(q('.pp-link .oui-hint-bubble')).includes('always asked'), 'password label, and the asking note behind the form (i)');
  await type(q('.pp-link input[placeholder="192.168.1.50"]'), '10.0.0.5');
  await type(byTest('link-user'), 'maker');
  await type(q('.pp-link input[type="password"]'), 'secret');
  await click(btn('Save'));
  const saved = lastOf('printers').printers[0];
  eq([saved.type, saved.ip, saved.user, saved.slice_fill, saved.serial], ['prusalink', '10.0.0.5', 'maker', true, ''], 'saved as PrusaLink');
  eq(lastOf('printer_code'), {type: 'printer_code', id, code: 'secret'}, 'password sent once');
  const filled = {...saved, has_code: true, units: [{kind: 'tool', slots: ['1']}, {kind: 'tool', slots: [null]}]};
  post({type: 'live', live: {links: {}, printers: []}, usage: {enabled: true, mode: 'ask', prints: []}, printers_rev: 1, printers: [filled]});
  await settle();
  assert(q('.pp [data-spool="1"]'), 'the toolhead shows the spool the slice put on it');
  assert(vis(q('.pp')).includes('T1'), 'toolheads are named T1, T2');
`);
test('a printer found from a preset stays listed when its host is not one Spooler reads, and says why', `
  const fake = {id: 'auto-10-0-0-7-7125', name: 'Snapmaker U1', auto: true, kind: 'moonraker', ip: 'http://10.0.0.7:7125', units: [], has_code: true};
  await spools(SPOOLS, {printers: [fake], live_ok: true});
  await tab('printer');
  assert(text(q('.pp .oui-status')).includes('Connecting to http://10.0.0.7:7125'), 'connecting first');
  await post({type: 'live', live: {links: {[fake.id]: 'none'}, printers: []}});
  await spools(SPOOLS, {printers: [fake], live_ok: true});
  await settle();
  assert(!text(q('.pv')).includes('No printers yet'), 'not the empty state');
  assert(text(q('.pp .oui-status')).includes('not as a Moonraker or Anycubic'), 'the card says why it is not read: ' + text(q('.pp .oui-status')));
  // A host on this computer (Kobra Control's upload bridge) is no printer: the card asks for the printer's address.
  const bridge = {...fake, id: 'auto-127-0-0-1-8765', ip: 'http://127.0.0.1:8765'};
  await post({type: 'live', live: {links: {[bridge.id]: 'none'}, printers: []}});
  await spools(SPOOLS, {printers: [bridge], live_ok: true});
  await settle();
  assert(text(q('.pp .oui-status')).includes('is this computer'), 'a loopback host is said to be this computer: ' + text(q('.pp .oui-status')));
`);
test('a Centauri Carbon 2 asks for its access code on its card, then shows its slots', `
  const cc = {id: 'auto-cc', name: 'Centauri Carbon 2', auto: true, kind: 'moonraker', managed: true, ip: 'http://192.0.2.10', units: [], has_code: true};
  await spools(SPOOLS, {printers: [cc], live_ok: true});
  await tab('printer');
  assert(!byTest('access-code'), 'no field before the printer asks');
  const says = (state, units) => post({type: 'live', live: {links: {[cc.id]: state}, printers: units ? [{id: cc.id, link: cc.id, name: cc.name, age: 0, unit_label: 'CANVAS', units}] : []}});
  await says('elegoo_code');
  assert(text(q('.pp .oui-status')).includes('access code'), 'the card says what it needs: ' + text(q('.pp .oui-status')));
  const save = () => q('[data-test="access-code"] button[type="submit"]');
  assert(save().disabled, 'nothing to save yet');
  await type(q('[data-test="access-code"] input'), ' a1B2c3 ');
  await click(save());
  eq(lastOf('printer_code'), {type: 'printer_code', id: cc.id, code: 'a1B2c3'}, 'only the code is sent');
  assert(!lastOf('printers'), 'the printer list is not saved');
  eq(q('[data-test="access-code"] input').value, '', 'the typed code is not kept on the page');
  await says('elegoo_auth');
  assert(text(q('.pp .oui-status')).includes('Wrong access code') && byTest('access-code'), 'a refused code asks again');
  await says('elegoo_busy');
  assert(text(q('.pp .oui-status')).includes('no free connection') && !byTest('access-code'), 'busy is not a code problem');
  await says('live', [{id: 0, kind: 'ams', trays: [{...TRAY, rfid: false, linked: ''}]}]);
  assert(!byTest('access-code') && q('.tc') && text(q('.pp')).includes('CANVAS'), 'live: the CANVAS slots show');
`);
test('a Moonraker with logins on asks for an API key on its card (#175)', `
  const u1 = {id: 'auto-10-0-0-8-7125', name: 'Snapmaker U1', auto: true, kind: 'moonraker', ip: 'http://10.0.0.8:7125', units: [], has_code: true};
  await spools(SPOOLS, {printers: [u1], live_ok: true});
  await tab('printer');
  const says = state => post({type: 'live', live: {links: {[u1.id]: state}, printers: []}});
  await says('moon_auth');
  const status = () => text(q('.pp .oui-status'));
  assert(status().includes('needs a login') && !status().includes('not as a Moonraker'), 'a login is asked for, not "not Moonraker": ' + status());
  assert(text(byTest('access-code')).includes('API key'), 'the field is the API key');
  await type(q('[data-test="access-code"] input'), ' 0123abcd ');
  await click(q('[data-test="access-code"] button[type="submit"]'));
  eq(lastOf('printer_code'), {type: 'printer_code', id: u1.id, code: '0123abcd'}, 'only the key is sent');
  eq(q('[data-test="access-code"] input').value, '', 'the typed key is not kept on the page');
  await says('moon_key');
  assert(status().includes('refused the API key') && byTest('access-code'), 'a refused key asks again');
  await says('live');
  assert(!byTest('access-code'), 'live: no key field');
`);
test('a CANVAS slot takes a spool picked by hand, even while printing', `
  const cc = {id: 'auto-cc', name: 'Centauri Carbon 2', auto: true, kind: 'moonraker', managed: true, ip: 'http://192.0.2.10', units: [], has_code: true};
  await spools(SPOOLS, {printers: [cc], live_ok: true});
  await tab('printer');
  const show = trays => post({type: 'live', live: {links: {[cc.id]: 'live'}, printers: [{id: cc.id, link: cc.id, name: cc.name, age: 0, unit_label: 'CANVAS', bind: 'C',
    job: {state: 'RUNNING', name: 'Benchy', pct: 10}, units: [{id: 1, kind: 'ams', trays}]}]}});
  const loose = {...TRAY, spool: null, linked: '', rfid: false};
  await show([loose]);
  await click(q('[data-act="bind"]'));
  await pickId(2);
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'bind', id: 2, printer: cc.id, slot: 4, origin: lastOf('spool_action').origin, request: 1}, 'the second CANVAS counts on from the first');
  await answered('bind');   // one slot write at a time (r5)
  assert(text(q('.tc')).includes('assigned by you'), 'the slot says it was picked by hand: ' + text(q('.tc')));
  await show([{...loose, spool: 2, linked: 'spooler'}]);
  await click(q('[data-act="unbind"]'));
  await yes();
  eq([lastOf('spool_action').action, lastOf('spool_action').slot], ['unbind', 4], 'and it can be taken off');
`);
test('a Centauri Carbon without a CANVAS shows its spool holder as one slot that takes a spool (#240)', `
  const cc = {id: 'auto-cc', name: 'Centauri Carbon', auto: true, kind: 'moonraker', managed: true, ip: 'http://192.0.2.10', units: []};
  await spools(SPOOLS, {printers: [cc], live_ok: true});
  await tab('printer');
  const show = (units, single) => post({type: 'live', live: {links: {[cc.id]: 'live'}, printers: [{id: cc.id, link: cc.id, name: cc.name, age: 0, unit_label: 'CANVAS', bind: 'C', single,
    job: {state: 'IDLE'}, units}]}});
  const holder = tray => [{id: 0, kind: 'ams', source: 'holder', box: -1, size: 1, trays: [tray]}];
  await show(holder({slot: 0, empty: true, spool: null, linked: ''}), true);
  eq(qa('.tc').length, 1, 'one slot');
  assert(text(q('.lu')).includes('Spool holder') && !text(q('.lu')).includes('CANVAS 1'), 'headed as the spool holder: ' + text(q('.lu')));
  assert(text(q('.tc')).includes('No spool assigned'), 'the empty slot says no spool is assigned: ' + text(q('.tc')));
  assert(!byTest('waiting'), 'no waiting for slots');
  eq(qa('[data-act="bind"]').map(text), ['Assign spool'], 'an empty single slot still takes a spool');
  eq(q('[data-act="bind"]').getAttribute('aria-label'), 'Assign a spool to Spool holder 1 of Centauri Carbon', 'its button names the slot');
  await click(q('[data-act="bind"]'));
  await pickId(2);
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'bind', id: 2, printer: cc.id, slot: 0, origin: lastOf('spool_action').origin, request: 1}, 'slot 0, written as C1');
  await answered('bind');
  await show(holder({...TRAY, slot: 0, spool: 2, linked: 'spooler', rfid: false}), true);
  assert(text(q('.tc')).includes('assigned by you'), 'the assigned spool shows: ' + text(q('.tc')));
  eq(qa('[data-act="bind"]').map(text), ['Change spool'], 'then it can be changed');
  await click(q('[data-act="unbind"]'));
  await yes();
  eq([lastOf('spool_action').action, lastOf('spool_action').slot], ['unbind', 0], 'and unassigned');
  await answered('unbind');
  // With a CANVAS connected the slots are its trays again: an empty one takes no spool.
  await show([{id: 0, kind: 'ams', trays: [{...TRAY, spool: 2, linked: 'spooler', rfid: false}, {slot: 1, empty: true}, {slot: 2, empty: true}, {slot: 3, empty: true}]}], false);
  assert(text(q('.lu')).includes('CANVAS') && !text(q('.lu')).includes('Spool holder'), 'the CANVAS heading: ' + text(q('.lu')));
  eq(qa('.tc').length, 4, 'four trays');
  eq(qa('[data-act="bind"]').map(text), ['Change spool'], 'empty CANVAS trays are not offered');
  assert(!text(q('.lu')).includes('No spool assigned'), 'empty CANVAS trays say nothing is loaded');
`);
test('a single-nozzle Flashforge takes a spool also while it reports no filament type (#240)', `
  const ff = {id: 'f5', name: 'My 5M', type: 'flashforge', ip: '192.0.2.31', has_code: true, units: []};
  await spools(SPOOLS, {printers: [ff], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {[ff.id]: 'live'}, printers: [{id: ff.id, link: ff.id, name: ff.name, age: 0, bind: 'A', heads: true, single: true, ext: null,
    units: [{id: 0, kind: 'ams', trays: [{slot: 0, empty: true}]}]}]}});
  eq(qa('[data-act="bind"]').map(text), ['Assign spool'], 'the one nozzle is offered');
  await click(q('[data-act="bind"]'));
  await pickId(1);
  await settle();
  eq([lastOf('spool_action').action, lastOf('spool_action').printer, lastOf('spool_action').slot], ['bind', ff.id, 0], 'T1 is A1');
`);
test('a Bambu slot on Live Link takes a spool by hand; an RFID spool keeps its slot', `
  const a1 = {id: 'b1', name: 'My A1', type: 'bambu', ip: '192.0.2.20', has_code: true, units: []};
  await spools(SPOOLS, {printers: [a1], live_ok: true});
  await tab('printer');
  const show = (trays, ext) => post({type: 'live', live: {links: {[a1.id]: 'live'}, printers: [{id: a1.id, link: a1.id, name: a1.name, age: 0, bind: 'A',
    job: {state: 'RUNNING', name: 'Benchy', pct: 10}, units: [{id: 1, kind: 'ams', trays}], ext}]}});
  const loose = {...TRAY, spool: null, linked: '', rfid: false};
  await show([{...TRAY, spool: 1, linked: 'rfid', rfid: true}, loose, {...loose, rfid: true}], {...loose, slot: 0});
  const cards = () => qa('.tc');
  assert(text(cards()[0]).includes('matched by RFID'), 'the RFID slot says how it was matched: ' + text(cards()[0]));
  eq(qa('[data-act="bind"]').length, 2, 'the RFID slots (in Spoolman or not yet) are not offered; the other AMS slot and the external spool are');
  await click(qa('[data-act="bind"]')[0]);
  await pickId(2);
  await yes();
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'bind', id: 2, printer: a1.id, slot: 5, origin: lastOf('spool_action').origin, request: 1}, 'AMS 2 slot 2 is tray 5');
  await answered('bind');   // one slot write at a time (r5)
  assert(text(cards()[1]).includes('assigned by you'), 'a hand link says so: ' + text(cards()[1]));
  await click(qa('[data-act="bind"]')[1]);
  await pickId(1);
  await yes();
  eq([lastOf('spool_action').action, lastOf('spool_action').slot], ['bind', 254], 'the external spool is tray 254');
  await answered('bind');   // one slot write at a time (r5)
  await show([loose, {...loose, spool: 2, linked: 'spooler'}], loose);
  await click(q('[data-act="unbind"]'));
  await yes();
  await yes();   // and, while printing, that the rest of the print books to the spool linked when it ends
  eq([lastOf('spool_action').action, lastOf('spool_action').slot], ['unbind', 5], 'and it can be taken off');
`);
test('a Flashforge card on Live Link explains its own Assign spool, not the Bambu one', `
  const ff = {id: 'f1', name: 'My AD5X', type: 'flashforge', ip: '192.0.2.30', has_code: true, units: []};
  const a1 = {id: 'b1', name: 'My A1', type: 'bambu', ip: '192.0.2.20', has_code: true, units: []};
  const loose = {...TRAY, spool: null, linked: '', rfid: false};
  // An AD5X IFS with slots 2 and 4 empty: only the loaded ones are offered.
  const ffLive = {id: ff.id, link: ff.id, name: ff.name, age: 0, bind: 'A', unit_label: 'IFS', ext: null,
    units: [{id: 0, kind: 'ams', trays: [loose, {slot: 1, empty: true}, {...loose, slot: 2}, {slot: 3, empty: true}]}]};
  const how = () => text(byTest('how-booking'));
  await spools(SPOOLS, {printers: [ff], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {[ff.id]: 'live'}, printers: [ffLive]}});
  assert(how().includes('On a Flashforge printer with Live Link, Assign spool') && how().includes('(A1 to A16)'), 'the Flashforge note: ' + how());
  assert(!how().includes('Bambu'), 'no Bambu note for a Flashforge card: ' + how());
  eq(qa('[data-act="bind"]').length, 2, 'only the loaded slots are offered');
  await click(qa('[data-act="bind"]')[1]);
  await pickId(1);
  await settle();
  eq([lastOf('spool_action').action, lastOf('spool_action').printer, lastOf('spool_action').slot], ['bind', ff.id, 2], 'IFS slot 3 is slot 2 (A3)');
  await answered('bind');
  await spools(SPOOLS, {printers: [ff, a1], live_ok: true});
  await post({type: 'live', live: {links: {[ff.id]: 'live', [a1.id]: 'live'}, printers: [ffLive,
    {id: a1.id, link: a1.id, name: a1.name, age: 0, bind: 'A', ext: null, units: [{id: 0, kind: 'ams', trays: [loose]}]}]}});
  const both = how();
  assert(both.includes('On a Flashforge printer with Live Link') && both.includes('On a Bambu printer with Live Link'), 'each printer type its own note: ' + both);
  eq(both.split('On a Flashforge printer').length, 2, 'the Flashforge note once');
`);
test('Klipper printer: hand-set gates, toolheads, slice fill switch and presets per printer', `
  const voron = {id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: [], has_code: true};
  const mk4 = {id: 'mk4', name: 'MK4', type: 'prusalink', ip: '10.0.0.5', has_code: true, units: [{kind: 'tool', slots: [null]}]};
  await spools(SPOOLS, {printers: [voron, mk4], printer_presets: ['Voron 0.4', 'MK4 0.4'], slice_map: {}});
  await tab('printer');
  const kc = () => q('.pp:has([data-test="klipper-slots"])');
  assert(kc(), 'Klipper printer offers hand-set slots');
  await pick(q('[data-test="gate-count"]'), '6');
  const saved = lastOf('printers').printers.find(p => p.id === 'auto-v');
  eq(saved.units, [{kind: 'gate', slots: [null, null, null, null, null, null]}], 'six gates saved');
  assert(vis(kc()).includes('MMU gates') && qa('[data-act="assign"]', kc()).length === 6, 'gates shown to assign');
  await click(qa('[data-act="assign"]', kc())[1]);
  await pickId(2);
  eq(lastOf('printers').printers.find(p => p.id === 'auto-v').units[0].slots[1], '2', 'spool on gate 2');
  await click(q('[data-test="klipper-fill"] input') || q('[data-test="klipper-fill"]'));
  eq(lastOf('printers').printers.find(p => p.id === 'auto-v').slice_fill, false, 'slice fill off');
  assert(qa('[data-test="presets"]').length === 2, 'two fillable printers: each asks for its presets');
  // Opened where it is seen: the overlay closes when the page scrolls, as a click on an option would make it.
  q('.oui-multiselect', kc()).scrollIntoView({ block: 'start' }); await settle();
  q('.oui-multiselect', kc()).click();
  await until(() => qa('.oui-multiselect-overlay [role=option]').length === 2, 'presets listed');
  await mouse(qa('.oui-multiselect-overlay [role=option]').find(o => text(o).includes('Voron 0.4')));
  eq(lastOf('slice_map'), {type: 'slice_map', map: {'Voron 0.4': 'auto-v'}}, 'preset given to the Voron');
  await press('Escape'); await settle();
  await post({type: 'live', live: {links: {}, printers: []}, printers_rev: 5, printers: [{...voron, units: [{kind: 'tool', slots: ['1']}, {kind: 'tool', slots: [null]}]}, mk4]});
  assert(vis(kc()).includes('T2') && !q('[data-test="gate-count"]'), 'two extruders: toolheads, no gate count');
  await spools(SPOOLS, {printers: [{...voron, managed: true}], printer_presets: []});
  assert(!q('[data-test="klipper-slots"]') && !q('[data-test="presets"]'), 'printer reporting its own gates: read-only, nothing to set');
`);
test('Klipper printer found from a preset: renamed in the Printer tab; an empty name is the preset name again', `
  const voron = {id: 'auto-v', name: 'My CoreXY', preset_name: 'My CoreXY', custom_name: '', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: [], has_code: true};
  await spools(SPOOLS, {printers: [voron]});
  await tab('printer');
  assert(!q('.pp [data-act="layout"]') && !q('.pp [data-act="link"]'), 'only the name can change on a printer found from a preset');
  await click(q('.pp [data-act="rename"]'));
  await until(() => document.activeElement && document.activeElement.matches('input'), 'name field focused');
  eq([document.activeElement.value, document.activeElement.placeholder], ['', 'My CoreXY'], 'empty, the preset name as its placeholder');
  await type(document.activeElement, 'Trad Rack box');
  await press('Enter');
  const saved = lastOf('printers').printers[0];
  eq([saved.name, saved.custom_name, saved.preset_name], ['Trad Rack box', 'Trad Rack box', 'My CoreXY'], 'the typed name is saved and shown');
  await spools(SPOOLS, {printers: [{...voron, name: 'Trad Rack box', custom_name: 'Trad Rack box'}]});
  await click(q('.pp [data-act="rename"]'));
  await until(() => document.activeElement && document.activeElement.matches('input'), 'name field focused again');
  eq(document.activeElement.value, 'Trad Rack box', 'the given name to edit');
  await type(document.activeElement, '');
  await press('Enter');
  eq([lastOf('printers').printers[0].name, lastOf('printers').printers[0].custom_name], ['My CoreXY', ''], 'cleared: the preset name');
`);
// ------------------------------------------------------------------ Printer tab: linking spools to live slots, notes, overflow
const LIVE_SLOTS = `
const auto = (id, name) => ({id, name, auto: true, kind: 'moonraker', managed: true, ip: 'http://' + id + '.example', units: []});
const LONG = 'Very Long Manufacturer Name PLA Matte Extra Long Colour Name';
const lt = (slot, spool, linked, extra) => ({slot, empty: false, type: 'PLA', name: 'Black', colour: '111111', remain: null, rfid: false, spool,
  profile: spool ? LONG + ' @Anycubic Kobra X with a long preset name' : '', linked, ...(extra || {})});
const LIVE3 = (job) => ({links: {'auto-k': 'live', 'auto-u': 'live', 'auto-s': 'live'}, printers: [
  {id: 'auto-k', link: 'auto-k', name: 'Anycubic Kobra X', age: 0, heads: false, unit_label: 'ACE', bind: 'S', ext: null,
    units: [{id: 0, kind: 'ams', trays: [lt(0, 1, 'kobracontrol'), lt(1, null, ''), {slot: 2, empty: true}, lt(3, 2, '')]}], job: job || null},
  {id: 'auto-u', link: 'auto-u', name: 'Snapmaker U1', age: 0, heads: true, bind: 'T', ext: null,
    units: [{id: 0, kind: 'ams', trays: [lt(0, 2, 'u1control'), lt(1, 1, 'printer')]}]},
  {id: 'auto-s', link: 'auto-s', name: 'Sovol SV06', age: 0, heads: false, hh: true, ext: null, units: []}]});
async function three(job) {
  await spools(SPOOLS, {printers: [auto('auto-k', 'Anycubic Kobra X'), auto('auto-u', 'Snapmaker U1'), auto('auto-s', 'Sovol SV06')], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: LIVE3(job)});
}
const panelOf = name => qa('.pp').find(p => text(p.querySelector('.pp-name')) === name);
`;
test('assign spool: a Kobra ACE slot and a U1 toolhead take a spool from a searchable picker; unassign asks first', LIVE_SLOTS + `
  await three();
  const k = panelOf('Anycubic Kobra X'), u = panelOf('Snapmaker U1'), s = panelOf('Sovol SV06');
  eq(qa('[data-act="bind"]', k).map(text), ['Change spool', 'Assign spool', 'Assign spool'], 'ACE: change the linked slot, assign the others, nothing on an empty slot');
  eq(qa('[data-act="bind"]', u).map(text), ['Change spool'], 'U1: a spool the printer itself reports (extended firmware) is not offered');
  assert(!q('[data-act="bind"]', s), 'nothing to link on a printer that is neither');
  await click(qa('[data-act="bind"]', k)[1]);
  const picker = q('[data-test="picker"]', k);
  eq(qa('[data-colour]', picker).length, 1, 'colour first: both spools are Black, one swatch');
  assert(!q('.oui-spool', picker) && text(q('[data-colour]', picker)) === '2Acme Black', 'no spool drawn; the count and the one product, on the swatch: ' + text(picker));
  eq(q('[data-colour]', picker).title, 'Acme Black · Spools: 2', 'its tooltip says the same, with no colour code');
  await type(q('[data-spick="search"]', k), 'Shelf B');
  eq(q('[data-colour]', picker).title, 'Acme Black', 'search narrows the colour to its spools');
  await type(q('[data-spick="search"]', k), '');
  await click(q('[data-colour]', picker));
  await until(() => qa('.oui-spick-list [data-spool]').length === 2, 'several spools of that colour: the dialog lists them');
  eq(qa('.oui-spick-list [data-spool]').map(b => b.dataset.spool), ['2', '1'], 'fullest first');
  const one = vis(q('.oui-spick-list [data-spool="1"]'));
  assert(one.includes('Acme · PLA · Shelf A') && one.includes('400 g') && !one.includes('#1'), 'a row: manufacturer, material, location and weight, no id: ' + one);
  eq(sentOf('spool_action').length, 0, 'nothing picked yet');
  await click(q('.oui-spick-list [data-spool="2"]'));
  await until(() => sentOf('spool_action').length, 'picked once the dialog closed');
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'bind', id: 2, printer: 'auto-k', slot: 1, origin: 3, request: 1}, 'ACE slot 2 linked, with the list origin');
  await answered('bind');   // one slot write at a time (r5)
  await click(qa('[data-act="bind"]', u)[0]);
  await until(() => q('[data-test="picker"]', u), 'the U1 picker');
  assert(q('[data-colour][aria-current="true"]', u), 'the colour of the spool in the slot now is marked');
  await pickId(1, u);
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'bind', id: 1, printer: 'auto-u', slot: 0, origin: 3, request: 2}, 'U1 T1 linked');
  await answered('bind');   // one slot write at a time (r5)
  await click(q('[data-act="unbind"]', u));
  await until(dialogOpen, 'unassign asks'); await no();
  eq(sentOf('spool_action').filter(m => m.action === 'unbind').length, 0, 'going back sends nothing');
  await click(q('[data-act="unbind"]', u)); await yes();
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'unbind', id: 1, printer: 'auto-u', slot: 0, origin: 3, request: 3}, 'unassign sent for the spool the slot shows (the one just picked)');
`);
test('lost reply: a slot waits for fresh data and a late refusal cannot undo the next assignment', LIVE_SLOTS + `
  await three();
  const k = panelOf('Anycubic Kobra X');
  const slot = () => text(qa('.tc', k)[1]);
  const bind = async () => { await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k); return lastOf('spool_action'); };
  const n = sentOf('live').length, reads = sentOf('refresh').length;
  const first = await bind();
  assert(slot().includes('Shelf B'), 'the new spool initially shows');
  await until(() => toasts().toLowerCase().includes('unknown'), 'timeout announced');
  assert(byTest('bind-unconfirmed') && !slot().includes('Shelf B'), 'the assignment is explicitly unconfirmed');
  assert(sentOf('live').length > n && sentOf('refresh').length > reads, 'requests fresh printer and spool data');
  for (let i = 0; i < 3; i++) await post({type: 'live', live: LIVE3()});
  assert(!byTest('bind-unconfirmed') && !slot().includes('Shelf B'), 'identical reports restore the true assignment');
  const second = await bind();
  await post({type: 'action_result', request: first.request, action: 'bind', ok: false, text: 'late refusal'});
  assert(slot().includes('Shelf B') && !toasts().includes('late refusal'), 'the old reply did not roll back the new pick');
  await post({type: 'action_result', request: second.request, action: 'bind', ok: true, patched: true});
  assert(slot().includes('Shelf B') && !byTest('bind-unconfirmed'), 'the new pick was confirmed');
`, shortWait);
test('lost reply: a partially applied slot change requires verification and newer reports survive refusals', LIVE_SLOTS + `
  await three();
  const k = panelOf('Anycubic Kobra X');
  const slot = () => text(qa('.tc', k)[1]);
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  await post({type: 'action_result', action: 'bind', request: writeRequest('bind'), ok: false, patched: true, text: 'Partial assignment'});
  assert(byTest('bind-unconfirmed') && toasts().includes('Partial assignment'), 'a partial change is not presented as a clean refusal');
  eq(lastOf('refresh'), {type: 'refresh'}, 'partial change must be verified from Spoolman');
  await post({type: 'live', live: LIVE3()});
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  const newer = LIVE3();
  newer.printers[0].units[0].trays[1] = lt(1, 1, 'kobracontrol');
  await post({type: 'live', live: newer});
  assert(slot().includes('Shelf A'), 'meanwhile an authoritative assignment came in');
  await post({type: 'action_result', action: 'bind', request: writeRequest('bind'), ok: false, text: 'refused'});
  assert(slot().includes('Shelf A'), 'a refusal does not erase a newer snapshot');
`);
test('a picked spool shows in its slot at once; a refused write puts the slot back; a plugin-applied one asks for the cached list', LIVE_SLOTS + `
  await three();
  const k = panelOf('Anycubic Kobra X');
  const slot2 = () => text(qa('.tc', k)[1]);
  assert(!slot2().includes('Shelf B'), 'the slot holds no spool: ' + slot2());
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  assert(slot2().includes('Shelf B') && !slot2().includes('#2') && slot2().includes('Kobra Control'), 'shown before any answer: ' + slot2());
  await post({type: 'action_result', request: writeRequest('bind'), ok: false, action: 'bind', text: 'refused'});
  assert(!slot2().includes('Shelf B'), 'put back when refused: ' + slot2());
  eq(lastOf('refresh'), {type: 'refresh'}, 'a refusal reads Spoolman as before');
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  const binds = sentOf('spool_action').length;
  await click(qa('[data-act="bind"]', k)[2]); await pickId(1, k);
  eq(sentOf('spool_action').length, binds, 'a second slot write waits for the answer to the first: its undo stays right (r5)');
  await post({type: 'action_result', request: writeRequest('bind'), ok: true, patched: true, action: 'bind', text: 'linked'});
  assert(slot2().includes('Shelf B'), 'kept when it worked: ' + slot2());
  eq(lastOf('refresh'), {type: 'refresh', cached: true}, 'the list the plugin already changed comes first');
`);
const AMS = `
const p1s = {id: 'b1', name: 'P1S', type: 'bambu', ip: '192.0.2.20', has_code: true, units: []};
const AMS_SPOOLS = [1, 2, 3, 4].map(id => ({...SPOOLS[0], id, location: 'Place ' + id, filament: {...SPOOLS[0].filament, id, name: 'Reel ' + id}}));
const held = (...ids) => ({links: {b1: 'live'}, printers: [{id: 'b1', link: 'b1', name: 'P1S', age: 0, bind: 'A', ext: null, units: [{id: 0, kind: 'ams',
  trays: ids.map((spool, slot) => ({...TRAY, slot, name: 'PLA', spool, linked: spool ? 'spooler' : '', rfid: false}))}]}]});
const shows = () => qa('.tc').map(c => Number((/Place (\\d)/.exec(text(c)) || [])[1] || 0));
const change = async (slot, id) => { await click(qa('[data-act="bind"]')[slot - 1]); await pickId(id); };
const report = (...ids) => post({type: 'live', live: held(...ids)});
async function ams() {
  await spools(AMS_SPOOLS, {printers: [p1s], live_ok: true});
  await tab('printer');
  await report(null, null, 1, 2);
  eq(shows(), [0, 0, 1, 2], 'slot 3 holds spool 1, slot 4 spool 2');
}
`;
test('AMS: an assignment asks for the slots again and never holds back a report that differs from it (#226)', AMS + `
  await ams();
  await change(3, 3);
  eq(shows(), [0, 0, 3, 2], 'the pick shows at once');
  const asked = sentOf('live').length;
  await answered('bind');
  assert(sentOf('live').length > asked, 'the slots are asked for as soon as the change is answered');
  await report(null, null, 1, 2);
  eq(shows(), [0, 0, 1, 2], 'a report equal to the one before the change is shown now, not with the next slot changed');
`);
test('AMS: a report made before a change was written does not bring the old spool back (#226)', AMS + `
  await ams();
  await change(3, 3); await answered('bind'); await report(null, null, 3, 2);
  await change(4, 4);
  await report(null, 1, 3, 2);
  eq(shows(), [0, 1, 3, 4], 'the rest of the report is taken, the slot being changed keeps the pick, slot 3 stays');
  await post({type: 'action_result', request: writeRequest('bind'), ok: false, action: 'bind', text: 'refused'});
  eq(shows(), [0, 1, 3, 2], 'a refusal goes back to the newest report');
`);
test('AMS: a spool moved to another slot leaves the one it was in (#226)', AMS + `
  await ams();
  await change(4, 1);
  eq(shows(), [0, 0, 0, 1], 'one spool, one slot');
  await post({type: 'action_result', request: writeRequest('bind'), ok: false, action: 'bind', text: 'refused'});
  eq(shows(), [0, 0, 1, 2], 'both slots are put back when refused');
  await change(4, 1); await answered('bind'); await report(null, null, null, 1);
  await change(3, 3);
  eq(shows(), [0, 0, 3, 1], 'changing slot 3 leaves slot 4 alone');
`);
test('AMS: a spool changed by hand keeps its own colour after the printer answers (#226)', AMS + `
  const fil = (id, name, more) => ({...SPOOLS[0].filament, id, name, ...more});
  const reels = [{...AMS_SPOOLS[0], filament: fil(1, 'Yellow', {color_hex: 'FFFF00'})}, {...AMS_SPOOLS[1], filament: fil(2, 'Green', {color_hex: '00FF00'})},
    {...AMS_SPOOLS[2], filament: fil(3, 'Duo', {color_hex: '', multi_color_hexes: 'FF0000,0000FF'})}];
  await spools(reels, {printers: [p1s], live_ok: true});
  await tab('printer');
  // The printer's tray still reads the yellow spool loaded before, whichever spool is linked to the slot.
  const yellow = spool => post({type: 'live', live: {links: {b1: 'live'}, printers: [{id: 'b1', link: 'b1', name: 'P1S', age: 0, bind: 'A', ext: null,
    units: [{id: 0, kind: 'ams', trays: [{...TRAY, slot: 0, name: 'PLA', colour: 'FFFF00', spool, linked: 'spooler', rfid: false}]}]}]}});
  const strip = () => q('.tc .oui-slot-strip').style.background, wind = () => q('.tc .oui-spool').style.getPropertyValue('--oui-spool-paint');
  await yellow(1);
  eq(strip(), 'rgb(255, 255, 0)', 'yellow first');
  await click(q('[data-act="bind"]')); await pickId(2);
  eq(strip(), 'rgb(0, 255, 0)', 'the green pick shows at once');
  await answered('bind'); await yellow(2);
  eq([strip(), wind().toLowerCase()], ['rgb(0, 255, 0)', '#00ff00'], 'and stays green when the printer answers');
  await click(q('[data-act="bind"]')); await pickId(3);
  await answered('bind'); await yellow(3);
  assert(/gradient/.test(strip()) && /255, 0, 0/.test(strip()) && /0, 0, 255/.test(strip()), 'a multi-colour spool draws its colours: ' + strip());
  assert(!/255, 255, 0/.test(strip()), 'never the yellow the tray reads: ' + strip());
`);
test('the last list shows at once and the read that follows settles the status', `
  await post({type: 'spools', ok: true, cached: true, read_at: Date.now() / 1000 - 600, origin: 3, source: 'spoolman', spools: SPOOLS});
  eq(qa('[data-stack]').length, 1, 'the cached list is drawn');
  assert(!vis(q('.sp-shell')).includes('Loading the spool list'), 'not waiting for the read: ' + vis(q('.sp-shell')).slice(0, 200));
  assert(/10 min/.test(vis(q('.sp-shell'))), 'honest about its age');
  await spools([SPOOLS[0]]);
  eq(qa('[data-spool], [data-stack]').length, 1, 'the read replaces it');
`);
test('assign spool while the printer prints asks first', LIVE_SLOTS + `
  await three({state: 'RUNNING', name: 'plate', pct: 10});
  const k = panelOf('Anycubic Kobra X');
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  await until(dialogOpen, 'printing asks'); assert(dialogText().includes('is printing'), dialogText()); await no();
  eq(sentOf('spool_action').length, 0, 'nothing sent when going back');
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k); await yes();
  eq(sentOf('spool_action').map(a => [a.action, a.origin]), [['bind', 3]], 'one confirmation for the original list');
`);
test('a slot write needs fresh confirmation if the inventory source changes (r6)', LIVE_SLOTS + `
  await three({state: 'RUNNING', name: 'plate', pct: 10});
  const k = panelOf('Anycubic Kobra X');
  await click(qa('[data-act="bind"]', k)[1]); await pickId(2, k);
  await until(dialogOpen, 'printing asks');
  await spools(SPOOLS, {origin: 4, printers: [auto('auto-k', 'Anycubic Kobra X'), auto('auto-u', 'Snapmaker U1'), auto('auto-s', 'Sovol SV06')], live_ok: true});
  await until(() => !dialogOpen(), 'the question about the old list closes');
  eq(sentOf('spool_action').length, 0, 'no write to either source');
  const next = panelOf('Anycubic Kobra X');
  await click(qa('[data-act="bind"]', next)[1]); await pickId(2, next);
  await until(dialogOpen, 'the new list needs its own confirmation');
  eq(sentOf('spool_action').length, 0, 'picking the same id does not reuse consent');
  await yes();
  eq(sentOf('spool_action').map(a => [a.action, a.origin, a.printer, a.slot, a.id]),
    [['bind', 4, 'auto-k', 1, 2]], 'only the fresh choice reaches the new list');
`);
test('Kobra Control distinguishes loading, a missing report, no feeder, a saved holder and live slots', LIVE_SLOTS + `
  await spools(SPOOLS, {printers: [auto('auto-k', 'Anycubic Kobra X')], live_ok: true});
  await tab('printer');
  const printer = LIVE3().printers[0];
  const report = extra => post({type: 'live', live: {links: {'auto-k': 'live'},
    printers: [{...printer, via: 'kobracontrol', units: [], ...extra}]}});
  await report({});
  const kobraPanel = panelOf('Anycubic Kobra X');
  assert(text(kobraPanel).includes('Live via Kobra Control'), 'connected');
  assert(text(kobraPanel).includes('Waiting for the printer'), 'starts waiting');
  await until(() => byTest('slot-refresh'), 'recovery after 45 seconds');
  assert(text(kobraPanel).includes('Check the slots in Kobra Control'), 'recovery instructions');
  await click(byTest('slot-refresh'));
  assert(lastOf('refresh').manual, 'requests a new read');
  await report({boxes_reported: true});
  assert(text(kobraPanel).includes('Kobra Control reports no ACE or holder slots'), 'confirmed empty');
  assert(!text(kobraPanel).includes('Waiting for the printer'), 'no unbounded wait');
  await report({boxes_reported: true, manual_holder: true, ext: lt(0, null, '')});
  assert(text(kobraPanel).includes('Holder material set in Kobra Control'), 'manual source stated');
  assert(!q('[data-act="bind"]', kobraPanel), 'no invented slot');
  await report({boxes_reported: true, units: printer.units});
  assert(q('[data-act="bind"]', kobraPanel) && !byTest('waiting'), 'slots replace the empty state');
  await report({via: ''});
  await until(() => byTest('slot-refresh'), 'a direct Kobra link also offers recovery');
  assert(!text(kobraPanel).includes('Check the slots in Kobra Control'), 'no companion required for a direct link');
  assert(document.documentElement.scrollWidth <= innerWidth, 'no horizontal scroll');
`, {width: 380, host: 'const timer=window.setTimeout;window.setTimeout=(f, ms, ...a)=>timer(f, ms===45000?400:ms,...a);'});
test('printer notes once at the top, one true chip per printer, no made-up printer percentage, one plus on Add printer', LIVE_SLOTS + `
  await three();
  const all = text(q('.pv'));  // the collapsed How booking works counts too
  eq(all.split('Found in your OrcaSlicer printer presets').length - 1, 1, 'the presets note shows once');
  assert(!qa('.pp').some(p => vis(p).includes('Found in your OrcaSlicer')), 'never inside a printer');
  eq(qa('[data-test="printer-chip"]').map(text), ['Booked by Kobra Control', 'Booked by U1 Control'], 'chips true for each printer; none for the Sovol');
  assert(!text(byTest('how-booking')).includes('Happy Hare'), 'no Happy Hare text without gates');
  assert(!all.includes('on the printer'), 'no printer percentage when the printer reports none');
  eq(text(byTest('add-printer')), 'Add printer', 'one plus: the icon');
  const w = byTest('waiting');
  assert(w && q('.oui-status[data-state="connecting"]', w) && text(w).includes('Waiting for the printer'), 'the Sovol waits with a turning mark');
  assert(!q('[data-test="hh-note"]'), 'no Happy Hare note');
`);
for (const width of [380, 1280, 1900]) {
  test('no slot card content overflows its card at ' + width + ' px', LIVE_SLOTS + `
    await three();
    const over = qa('.oui-slot').flatMap(c => { const cr = c.getBoundingClientRect();
      return qa('*', c).filter(e => { const r = e.getBoundingClientRect(); return r.width && (r.right > cr.right + 1 || r.left < cr.left - 1); }).map(e => e.tagName + ' ' + text(e).slice(0, 40)); });
    eq(over, [], 'elements wider than their card');
    assert(document.documentElement.scrollWidth <= innerWidth, 'no page scroll sideways');
    const line = qa('.tc-lines .oui-truncate').find(e => text(e).startsWith('Very Long'));
    assert(line && line.title === text(line), 'a cut line keeps its full text in the title');
    ${width >= 1280 ? "assert(new Set(qa('.pv-grid > .pp').map(p => Math.round(p.getBoundingClientRect().top))).size < 3, 'printers side by side, not one under another');" : ''}
  `, { width });
}
// ------------------------------------------------------------------ Printer tab as the owner's 0.30.0: ACE, U1, a single-extruder Sovol
const OWNER = `
const ace = (slot, spool) => ({slot, empty: false, type: 'PLA', name: 'Black', colour: '111111', remain: null, rfid: false, spool, linked: 'kobracontrol', profile: ''});
const sovol = {id: 'auto-s', name: 'Sovol SV06', auto: true, kind: 'moonraker', managed: false, ip: 'http://s.example', units: [{kind: 'tool', slots: [null]}]};
async function owner(extra) {
  await spools(SPOOLS, {printers: [{id: 'auto-k', name: 'Anycubic Kobra X', auto: true, kind: 'moonraker', managed: true, ip: 'http://k.example', units: []},
    {id: 'auto-u', name: 'Snapmaker U1', auto: true, kind: 'moonraker', managed: true, ip: 'http://u.example', units: []}, sovol],
    live_ok: true, usage: {enabled: true, mode: 'auto', prints: []}});
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-k': 'live', 'auto-u': 'live', 'auto-s': 'live'}, printers: [
    {id: 'auto-k', link: 'auto-k', name: 'Anycubic Kobra X', age: 0, heads: false, unit_label: 'ACE', bind: 'S', ext: null, units: [{id: 0, kind: 'ams', trays: [ace(0, 1), ace(1, 2), ace(2, 1), ace(3, 2)]}]},
    {id: 'auto-u', link: 'auto-u', name: 'Snapmaker U1', age: 0, heads: true, bind: 'T', ext: null, units: [{id: 0, kind: 'ams', trays: [ace(0, 1), ace(1, 2), ace(2, 1), ace(3, 2)]}], job: {state: 'IDLE'}},
    {id: 'auto-s', link: 'auto-s', name: 'Sovol SV06', age: 0, heads: true, ext: null, units: [{id: 0, kind: 'ams', trays: [{slot: 0, empty: true}]}],
      job: {state: 'FINISH', name: 'plate1', pct: 100, end: Date.now() / 1000 - 600, took: 95}, ...(extra || {})}]}});
}
`;
test('a single-extruder Klipper printer with no MMU: one Extruder slot to assign by hand, no waiting warning; no printer percentage', OWNER + `
  await owner();
  const s = qa('.pp').find(p => text(p.querySelector('.pp-name')) === 'Sovol SV06');
  assert(text(s).includes('Extruder') && qa('[data-act="assign"]', s).length === 1, 'one Extruder slot to assign: ' + vis(s));
  assert(!q('[data-test="waiting"]') && !vis(q('.pv')).includes('hasn’t reported'), 'no waiting and no warning');
  assert(!vis(q('.pv')).includes('on the printer'), 'the ACE and the U1 show no printer percentage, only Spoolman');
  assert(vis(q('.pv')).includes('400 g of 1,000 g left') && !vis(q('.pv')).includes('printer reports'), 'the Spoolman amount is the amount');
`);
test('a finished print is one line with its printer and time, and can be dismissed', OWNER + `
  await owner();
  const d = byTest('job-done');
  assert(d && !q('.pg .oui-job'), 'no big block for a finished print');
  assert(text(d).includes('plate1') && text(d).includes('Sovol SV06') && text(d).includes('Finished'), 'name, printer and finished time: ' + text(d));
  assert(d.getBoundingClientRect().height < 60, 'one line: ' + d.getBoundingClientRect().height);
  await click(q('[data-act="dismiss-job"]', d));
  assert(!byTest('job-done'), 'dismissed');
`);
test('a U1 printing on toolhead T3: the job block runs and only T3 is marked in use', OWNER + `
  await owner();
  const trays = [0, 1, 2, 3].map(i => ace(i, 1 + (i % 2)));
  const u1 = {id: 'auto-u', link: 'auto-u', name: 'Snapmaker U1', age: 0, heads: true, bind: 'T', ext: null, units: [{id: 0, kind: 'ams', trays}],
    job: {state: 'RUNNING', name: 'cube', pct: 50, left: 10, layer: 40, layers: 80, tray: {unit: 0, slot: 2}}};
  await post({type: 'live', live: {links: {'auto-u': 'live'}, printers: [u1]}});
  await until(() => q('.pg .oui-job'), 'the running print gets its block');
  const job = q('.pg .oui-job');
  assert(text(job).includes('cube') && text(job).includes('Snapmaker U1') && text(job).includes('40 / 80') && job.innerHTML.includes('50'), 'name, printer, layer, 50%: ' + text(job));
  const unit = qa('.pp').find(p => text(p.querySelector('.pp-name')) === 'Snapmaker U1');
  const cards = qa('.tc', unit);
  assert(cards.every(c => c.classList.contains('oui-slot')), '.tc is the OuiSlot article itself');
  eq(cards.map(c => c.hasAttribute('data-active')), [false, false, true, false], 'only T3 carries the active mark');
  assert(text(cards[2]).includes('printing from here'), 'and says so: ' + text(cards[2]));
`);
test('a running print stays, marked Not reachable, while its printer is unreachable; it recovers, and a removed link leaves no job', OWNER + `
  await owner();
  const trays = [0, 1, 2, 3].map(i => ace(i, 1 + (i % 2)));
  const u1 = pct => ({id: 'auto-u', link: 'auto-u', name: 'Snapmaker U1', age: 0, heads: true, bind: 'T', ext: null, units: [{id: 0, kind: 'ams', trays}],
    job: {state: 'RUNNING', name: 'cube', pct, left: 10, layer: 40, layers: 80, tray: {unit: 0, slot: 2}}});
  const send = (link, printer) => post({type: 'live', live: {links: link ? {'auto-u': link} : {}, printers: printer ? [printer] : []}});
  await send('live', u1(50));
  await until(() => q('.pg .oui-job'), 'running print shown');
  assert(!/Not reachable|Not updated/.test(text(q('.pg .oui-job'))), 'live: not stale');
  const agedJob = u1(50); agedJob.age = 400;
  await send('live', agedJob);
  await until(() => /Not updated for 3 min/.test(text(q('.pg .oui-job'))), 'aged: Not updated for 3 min');
  await send('live', u1(50));
  await send('unreachable', u1(50));
  await until(() => /Not reachable/.test(text(q('.pg .oui-job'))), 'unreachable: the job stays, marked Not reachable: ' + text(q('.pg')));
  assert(text(q('.pg .oui-job')).includes('cube'), 'same job');
  await send('live', u1(60));
  await until(() => q('.pg .oui-job') && !/Not reachable|Not updated/.test(text(q('.pg .oui-job'))) && q('.pg .oui-job').innerHTML.includes('60'), 'recovered: new percent, no stale label');
  await send(null, u1(60));  // the printer is still in the list, its link is gone
  await until(() => !q('.pg .oui-job'), 'removed link: no ghost job');
  await send('auth', u1(60));
  assert(!q('.pg .oui-job'), 'a link that never worked shows no job');
`);
for (const width of [1280, 1900]) {
  test('printer panels pack with no gap over 40 px at ' + width + ' px', OWNER + `
    await owner();
    const items = qa('.pv-grid > *').map(e => e.getBoundingClientRect()).filter(r => r.height);
    assert(new Set(items.map(r => Math.round(r.left))).size >= 2, 'two or more columns');
    assert(qa('.pv-grid > *').every(e => e.matches('.pp') || !e.getBoundingClientRect().height || !e.matches('[data-test="plate"], [data-test="usage"], [data-test="progress"]')), 'the grid of printers holds no job panel');
    const gaps = [];
    for (const r of items) {
      const above = items.filter(o => o !== r && Math.abs(o.left - r.left) < 2 && o.bottom <= r.top + 1);
      if (above.length) gaps.push(Math.round(r.top - Math.max(...above.map(o => o.bottom))));
    }
    assert(gaps.every(g => g <= 40), 'gaps: ' + gaps.join(', '));
    // What is happening now sits above them, each panel at its own height (none stretched into an empty block), tops aligned.
    const now = qa('.pv-now > *').map(e => ({ r: e.getBoundingClientRect(), own: e.scrollHeight })).filter(x => x.r.height);
    assert(now.length, 'the running print, the plate check or the prints to book');
    for (const x of now) assert(Math.abs(x.r.height - x.own) < 2, 'a panel keeps its own height: ' + Math.round(x.r.height) + ' vs ' + x.own);
    assert(Math.min(...items.map(r => r.top)) - Math.max(...now.map(x => x.r.bottom)) <= 40, 'no gap between the two regions');
  `, { width });
}
test('Happy Hare gates are shown read-only with their note', `
  const hh = {id: 'auto-hh', name: 'Trident HH', auto: true, kind: 'moonraker', ip: 'http://10.0.0.11', units: [], managed: true};
  await spools(SPOOLS, {printers: [hh], live_ok: true});
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-hh': 'live'}, printers: [{id: 'auto-hh', link: 'auto-hh', name: 'Trident HH', heads: false, hh: true, unit_label: 'MMU', age: 0,
    spool_set: false, ext: null, units: [{id: 0, kind: 'ams', trays: [TRAY, {slot: 1, empty: true}]}]}]}});
  const hv = vis(q('.pp'));
  assert(hv.includes('MMU') && text(byTest('printer-chip')) === 'Booked by Happy Hare', 'gates and a one-line chip: ' + hv);
  assert(!hv.includes('Happy Hare reports these gates') && text(byTest('how-booking')).includes('Happy Hare reports these gates'), 'the note once, under How booking works');
  assert(!q('[data-test="klipper-slots"]') && !q('[data-act="assign"]') && !btn('Change spool'), 'nothing to set by hand');
`);
test('slice pick: several matching spools ask which one, answer or leave it', `
  const voron = {id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://10.0.0.9', units: [{kind: 'gate', slots: [null, null, null]}]};
  const pk = n => ({printer: 'auto-v', name: 'Voron', n, slice: 7, unit: 0, slot: n - 1, material: 'PLA', colour: '111111', spools: [1, 2]});
  await spools(SPOOLS, {printers: [voron], slice_picks: [pk(1), pk(3)]});
  await until(() => q('[data-test="slice-pick"]'), 'asks');
  const d = () => vis(q('[data-test="slice-pick"]'));
  assert(d().includes('Gate 1') && d().includes('Filament 1') && d().includes('Voron'), 'names the slot: ' + d());
  assert(q('[data-test="slice-pick"] [data-pick="1"]') && q('[data-test="slice-pick"] [data-pick="2"]'), 'both spools offered');
  await click(q('[data-test="slice-pick"] [data-pick="2"]'));
  eq(lastOf('slice_pick'), {type: 'slice_pick', printer: 'auto-v', n: 1, slice: 7, spool: 2}, 'answer sent');
  await until(() => d().includes('Filament 3'), 'next pick');
  await click(byTest('pick-leave'));
  eq(lastOf('slice_pick'), {type: 'slice_pick', printer: 'auto-v', n: 3, slice: 7, spool: null}, 'left as it is');
  await until(() => !q('[data-test="slice-pick"]'), 'closed');
  await post({type: 'live', live: {links: {}, printers: []}, slice_picks: [{...pk(2), spools: [99]}]});
  await until(() => lastOf('slice_pick').n === 2, 'no spool left to choose: left as it is without asking');
  eq(lastOf('slice_pick').spool, null, 'answered null');
`);
test('unknown booking asks the user instead of offering Book; resolve sends the answer', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: [{id: 'job', name: 'Benchy', printer: 'X1', result: 'finished', pct: 100, time: Date.now() / 1000, state: 'unknown',
    rows: [{slot: 1, grams: 10, label: 'PLA', state: 'unknown', op: 'book', error: 'check'}]}]}});
  await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  const c = q('[data-run="job"]');
  assert(text(c).includes('Check Spoolman') && btn('It was booked', c) && btn('It wasn’t booked', c), 'asks');
  assert(!q('[data-usage="book"]', c), 'no Book');
  await click(btn('It wasn’t booked', c));
  eq(lastOf('usage_resolve'), {type: 'usage_resolve', run: 'job', slot: 1, outcome: 'not_applied'}, 'answer sent');
`);
test('booking: grams editable and required, chosen spool sent with origin; undo adds back after confirming', `
  const now = Date.now() / 1000;
  const usage = {enabled: true, mode: 'ask', prints: [
    {id: 'a', name: 'Benchy', printer: 'X1', result: 'finished', time: now, state: 'pending', rows: [{slot: 1, grams: 12.3, label: '', spool: null, material: 'PLA'}]},
    {id: 'b', name: 'Cube', printer: 'X1', result: 'finished', time: now, state: 'booked', rows: [{slot: 2, grams: 5, label: 'Acme Black', spool: 1, state: 'booked'}]}]};
  await spools(SPOOLS, {usage});
  await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  const a = q('[data-run="a"]');
  assert(text(a).includes('Not identified'), 'unidentified spool flagged');
  await type(q('[data-run="a"] .us-g input'), '');
  assert(q('[data-run="a"] [data-usage="book"]').disabled && text(a).includes('needs grams'), 'blank grams never book');
  await type(q('[data-run="a"] .us-g input'), '15');
  await pick(q('[data-run="a"] .us-sel'), 'Acme · Black · Shelf A · 400 g');
  await click(q('[data-run="a"] [data-usage="book"]'));
  eq(lastOf('usage_book'), {type: 'usage_book', run: 'a', rows: [{slot: 1, grams: 15, spool: '1'}], origin: 3}, 'booked as edited');
  assert(q('[data-run="b"] [data-usage="undo"]').disabled, 'no undo while a booking is in flight');
  await post({type: 'usage', usage});
  await click(q('[data-run="b"] [data-usage="undo"]'));
  await until(dialogOpen, 'undo dialog'); assert(dialogText().includes('400 g + 5') && dialogText().includes('405'), 'shows what goes back: ' + dialogText());
  await click(q('[data-usage="unbook"]'));
  eq(lastOf('usage_undo'), {type: 'usage_undo', run: 'b', grams: 5}, 'undo sent with the weight confirmed');
`);
test('booking: positive grams require a destination and explain it on the correct picker', `
  const pendingSlot = {slot: 1, grams: null, state: 'open', label: '', spool: null, material: 'PLA'};
  const run = (id, rows) => ({id, name: 'Cube', printer: 'X1', result: 'finished', time: Date.now() / 1000, state: 'pending', src: 'none', rows});
  const usage = {enabled: true, mode: 'ask', prints: [run('a', [pendingSlot]), run('b', [{...pendingSlot, grams: 9}])]};
  await spools(SPOOLS, {usage}); await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  const a = q('[data-run="a"]'), input = q('.us-g input', a), book = q('[data-usage="book"]', a);
  await type(input, '15');
  assert(book.disabled && !lastOf('usage_book'), 'positive weight without a destination cannot be sent');
  const picker = q('.us-sel [role="combobox"]', a);
  const why = document.getElementById(picker.getAttribute('aria-describedby'));
  assert(picker.getAttribute('aria-invalid') === 'true' && why && a.contains(why) && text(why).includes('Choose a spool'), 'the affected combobox describes its own error');
  assert(!text(a).includes('needs grams'), 'valid grams are not flagged');
  await type(input, '0');
  assert(!book.disabled && !picker.hasAttribute('aria-invalid') && !picker.hasAttribute('aria-describedby'), 'zero needs no spool');
  await click(book);
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 0}], 'zero explicitly settles the slot');
  await post({type: 'usage', usage});
  await type(input, '15');
  await pick(q('.us-sel', a), 'Acme · Black · Shelf A · 400 g');
  assert(!book.disabled && !picker.hasAttribute('aria-invalid') && !text(a).includes('Not identified'), 'the selected spool clears the warning');
`, {width: 380});
test('booking: a saved tray can match later and a mixed print can book its ready slots', `
  const pendingSlot = {slot: 1, grams: 15, state: 'open', label: '', spool: null, material: 'PLA'};
  const run = (id, rows) => ({id, name: 'Cube', printer: 'X1', result: 'finished', time: Date.now() / 1000, state: 'pending', rows});
  const usage = {enabled: true, mode: 'ask', prints: [run('late', [{...pendingSlot, can_match: true}]), run('mixed', [pendingSlot, {...pendingSlot, slot: 2, spool: 2, label: 'Black'}])]};
  await spools(SPOOLS, {usage}); await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  const late = q('[data-run="late"]'), mixed = q('[data-run="mixed"]');
  assert(!q('.us-sel [aria-invalid="true"]', late), 'a deferred identity is usable without a manual pick');
  await click(q('[data-usage="book"]', late));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15}], 'the host checks the saved identity');
  await post({type: 'usage', usage: {...usage, notice: 'Choose a spool for slot 1.'}});
  assert(toasts().includes('Choose a spool for slot 1'), 'a failed deferred lookup explains how to continue');
  assert(q('.us-sel [aria-invalid="true"]', mixed) && !q('[data-usage="book"]', mixed).disabled, 'the ready slot can be booked while the other one waits');
  await click(q('[data-usage="book"]', mixed));
  eq(lastOf('usage_book').run, 'mixed', 'the pending print was submitted');
`);
test('booking: Undo shows the actual combined credit to a spool used by two slots', `
  const usage = {enabled: true, mode: 'ask', prints: [{id: 'shared', name: 'Cube', printer: 'X1', result: 'finished',
    time: Date.now() / 1000, state: 'booked', rows: [10, 4].map((grams, i) => ({slot: i + 1, grams, label: 'Black', spool: 1, state: 'booked'}))}]};
  await spools(SPOOLS, {usage}); await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  await click(q('[data-usage="undo"]')); await until(dialogOpen, 'undo dialog');
  eq(qa('.us-undo li').length, 1, 'one credit per spool');
  assert(dialogText().includes('400 g + 14 g = 414 g'), 'correct final weight: ' + dialogText());
  await click(q('[data-usage="unbook"]'));
  eq(lastOf('usage_undo'), {type: 'usage_undo', run: 'shared', grams: 14}, 'combined total sent');
`);
for (const [host, shown, pasted] of [['en', '2.5 g', '7.5 g'], ['de', '2,5 g', '7,5 g'], ['es', '2,5 g', '7,5 g'], ['pt_BR', '2,5 g', '7,5 g']]) {
  test(`usage grams: "2.5" typed and "7.5" pasted keep their decimal in ${host}`, `
  const usage = {enabled: true, mode: 'ask', prints: [{id: 'a', name: 'Benchy', printer: 'X1', result: 'finished', time: Date.now() / 1000, state: 'pending',
    rows: [{slot: 1, grams: 12.3, label: 'Acme Black', spool: 1, material: 'PLA'}]}]};
  await spools(SPOOLS, {usage});
  await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  const input = () => q('[data-run="a"] .us-g input');
  await type(input(), '2.5');
  input().blur(); await settle();
  eq(input().value, ${JSON.stringify(shown)}, 'typed');
  await click(q('[data-run="a"] [data-usage="book"]'));
  eq(lastOf('usage_book').rows[0].grams, 2.5, 'typed value booked');
  await post({type: 'usage', usage});
  const data = new DataTransfer(); data.setData('text', '7.5');
  input().focus(); input().select();
  input().dispatchEvent(new ClipboardEvent('paste', {clipboardData: data, bubbles: true, cancelable: true}));
  input().blur(); await settle();
  eq(input().value, ${JSON.stringify(pasted)}, 'pasted');
  `, { lang: host });
}
test('plate check: every slot must be verified for the quantity OK badge', `
  await spools(SPOOLS);
  await tab('printer');
  const plateRow = { status: 'ok', slots: 'Slot 1', name: 'Black', colour: '111111', meta: '', headline: 'Quantity OK',
    detail: 'needs 60 g', fill: .6, need_pct: .2, ids: [1], first: 0 };
  const plateMissing = { ...plateRow, slots: 'Slot 2', status: 'unknown', headline: 'Not checked', detail: 'Unknown weight', ids: [] };
  const plateSummary = () => q('[data-test="plate"] .oui-panel-meta .oui-status');
  for (const rows of [[plateRow, plateMissing], [plateMissing], []]) {
    await post({type: 'plate', time: '10:01', rows});
    await settle();
    assert(!plateSummary() || !text(plateSummary()).includes('Quantity OK'), 'unknown or absent weights do not pass a plate');
    if (rows.length) assert(text(byTest('plate')).includes('Not checked'), 'the unchecked row stays visible');
    else assert(!byTest('plate'), 'an empty result clears the plate panel');
  }
  await post({type: 'plate', time: '10:02', rows: [plateRow, {...plateRow, slots: 'Slot 2'}]});
  await settle();
  eq(text(plateSummary()), 'Quantity OK', 'only checked rows pass');
`, { mode: 'main' });
test('plate check: rows, attention pill, recheck and dismiss', `
  await spools(SPOOLS);
  await post({type: 'plate', time: '10:00', rows: [{status: 'short', colour: '111111', slots: 'T1', name: 'Black', meta: 'Acme', fill: .4, spool_colour: '111111', need_pct: .6,
    headline: 'Not enough', detail: 'needs 600 g', ids: [1], first: 0}]});
  await tab('printer');
  assert(text(byTest('plate')).includes('1 needs attention') && text(byTest('plate')).includes('Not enough'), 'plate shown');
  assert(q('[data-tab="printer"] .oui-appbar-attention'), 'attention dot on the tab');
  await click(btn('Check again'));
  eq(lastOf('plate_recheck').type, 'plate_recheck', 'recheck');
  await tab('spools');
  assert(text(card(1) || q('[data-stack]')).length, 'list');
  await tab('printer');
  await click(btn('Dismiss', byTest('plate')));
  assert(!byTest('plate') && lastOf('plate_dismiss'), 'dismissed');
`);

// ------------------------------------------------------------------ stats (test_detail_export / test_stats)
test('weekly use is split by filament, each part named', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}});
  await tab('stats');
  await until(() => lastOf('stats'), 'stats asked');
  const now = Date.now() / 1000;
  await post({type: 'stats', stats: {period: lastOf('stats').period, since: now - 86400 * 30, code: 'GBP', sign: '£', grams: 40, prints: 1, cost: 1, low: 0, mats: [], top: [], soon: [],
    weeks: [{start: now - 86400, now: true, parts: [{g: 30, colour: 'ff0000', label: 'PLA Red'}, {g: 10, colour: '0000ff', label: 'PETG Blue'}]}],
    failed: {prints: 0, g: 0, cost: 0}, history: []}});
  const parts = qa('.stv-bar > i');
  eq(parts.map(i => i.getAttribute('title')), ['PLA Red: 30 g', 'PETG Blue: 10 g'], 'one part per filament');
  eq(parts.map(i => getComputedStyle(i).backgroundColor), ['rgb(255, 0, 0)', 'rgb(0, 0, 255)'], 'in the filament colours');
  assert(q('.stv-weeks').getAttribute('aria-label').includes('PETG Blue: 10 g'), 'read out too');
  await post({type: 'stats', stats: {period: lastOf('stats').period, since: now - 86400, sign: '', grams: 40, prints: 1, cost: null, low: 0, mats: [], top: [], soon: [],
    weeks: [{start: now - 86400, now: true, parts: [{g: 30, colour: '1a1a1a', label: 'PLA Black'}]}], failed: {prints: 0, g: 0, cost: 0}, history: []}});
  await settle();
  assert(getComputedStyle(q('.stv-bar > i')).backgroundColor !== 'rgb(26, 26, 26)', 'a near-black filament is lifted so the part shows');
  const asked = sentOf('stats').length;
  await tab('spools');
  await tab('stats');
  eq(sentOf('stats').length, asked + 1, 'opening the tab again asks for fresh figures (SPL-072)');
`);
test('stats: narrow docks keep the history heading legible and the last column reachable', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}});
  await tab('stats');
  await until(() => lastOf('stats'), 'stats asked');
  const s = {period: lastOf('stats').period, since: 1700000000, sign: '€', grams: 11380, prints: 14, cost: 241.2, low: 0, mats: [], top: [], soon: [],
    weeks: Array.from({length: 8}, (_, i) => ({start: 1700000000 + i * 604800, now: i === 7, parts: [{g: 1422.5, label: 'PLA', colour: '112233'}]})),
    waste: {model: 11000, support: 230, purge: 150, mcost: 234, scost: 4, pcost: 3, cost: 7, prints: 12}, worst: [],
    failed: {prints: 0, g: 0, cost: 0}, shelf: {g: 800, value: 10, unpriced: 0, mats: []}, history: [{time: 1700000000, name: 'test', printer: 'P', result: 'finished',
      rows: [{spool: 1, grams: 1422.5, label: 'PLA', material: 'PLA', colour: '112233', cost: 12}]}]};
  await post({type: 'stats', stats: s});
  const heading = q('.stv-hh .oui-disclosure-title'), summary = q('.stv-hh summary');
  assert(heading.clientWidth > 60 && heading.clientHeight < 60, 'the history title has room to wrap between words');
  const values = qa('.stv-wv').map(el => el.getBoundingClientRect());
  assert(values.length === 8 && values.every((v, i) => !i || v.top >= values[i - 1].bottom || v.left >= values[i - 1].right), 'weekly weights stay separate');
  if (!q('.stv-hh').open) await click(summary);
  summary.focus(); await press('Tab');
  const scroll = document.activeElement;
  assert(scroll.contains(q('#stv-hist table')) && scroll.scrollWidth > scroll.clientWidth, 'Tab reaches the wide table');
  eq(scroll.getAttribute('role'), 'region', 'named scrolling region');
  eq(scroll.getAttribute('aria-label'), text(heading), 'uses the localized history name');
  scroll.scrollLeft = scroll.scrollWidth;
  assert(q('#stv-hist tbody td:last-child').getBoundingClientRect().right <= scroll.getBoundingClientRect().right + 1, 'last column fits');
`, {width: 320, lang: 'de'});
test('stats tiles, shelf, waste, failed marker, history and export', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'}});
  await tab('stats');
  await until(() => lastOf('stats'), 'stats asked');
  const d = {period: lastOf('stats').period, since: 1700000000, code: 'GBP', sign: '£', grams: 10, prints: 1, cost: 0.5, low: 0, mats: [{name: 'PLA', g: 10}], top: [], weeks: [], soon: [],
    waste: {model: 8, support: 1, purge: 1, mcost: .4, scost: .05, pcost: .05, cost: .1, prints: 1}, worst: [{kind: 'purge', name: 'x', g: 1, cost: .05}],
    failed: {prints: 1, g: 10, cost: 0.5}, shelf: {g: 850, value: 20, unpriced: 1, mats: [{name: 'PLA', g: 600, value: 10}]},
    history: [{time: 1700000000, name: 'x', printer: 'P', result: 'cancelled', pct: 40, rows: [{spool: 1, grams: 10, label: 'a', material: 'PLA', colour: 'ff0000', cost: 0.5}]}]};
  await post({type: 'stats', stats: d});
  const s = text(q('.stv'));
  for (const k of ['On the shelf', 'Lost to failed prints', 'Wasted filament', 'Usage ratios', 'Most wasteful prints', '1 without a price', 'On the shelf by material'])
    assert(s.includes(k), 'stats has ' + k);
  if (!q('.stv-hh').open) await click(q('.stv-hh summary'));
  assert(text(byTest('history')).includes('lost 10.0 g') && qa('th').some(th => text(th) === 'Waste'), 'failed marker and waste column');
  await click(byTest('export'));
  eq(lastOf('stats_export').period, d.period, 'export asked');
  await post({type: 'stats_export', ok: true, text: 'Saved to ~/x.csv'});
  assert(toasts().includes('Saved to ~/x.csv'), 'result shown as a toast: ' + toasts());
`);

// ------------------------------------------------------------------ settings (test_display, test_drying)
test('calibrated values from a saved copy wait for Save or Skip', `
  const ASK = {name: 'Acme PLA Black @U1', changes: [{key: 'filament_flow_ratio', old: '0.98', new: '0.95'}, {key: 'filament_ironing_flow', old: '', new: '15%'},
    {key: 'filament_max_volumetric_speed', old: '18', new: '21.5', unit: 'mm³/s'}]};
  await spools(SPOOLS, {calibration: [ASK]});
  const box = () => byTest('calibration');
  await until(box, 'prompt shown');
  assert(toasts().includes('calibrated values to review'), 'announced politely');
  assert(text(box()).includes('Acme PLA Black has new') && !text(box()).includes('@U1') && text(box()).includes('Nothing is written to Spoolman until you save'), 'names the filament, without the printer part of the preset: ' + text(box()));
  eq(qa('[data-test=calibration] tbody tr').map(r => vis(r)), ['Flow ratio 0.98 0.95', 'Ironing flow — 15%', 'Max volumetric speed 18 mm³/s 21.5 mm³/s'], 'each setting: old and new');
  eq(sentOf('calibration_save').length + sentOf('calibration_skip').length, 0, 'nothing sent before an answer');
  eq([byTest('cal-save').getAttribute('aria-label'), byTest('cal-skip').getAttribute('aria-label')],
     ['Save the values of Acme PLA Black to Spoolman', 'Skip Acme PLA Black'], 'each ask names its preset (SPL-122)');
  await click(byTest('cal-skip'));
  eq(lastOf('calibration_skip'), {type: 'calibration_skip', name: 'Acme PLA Black @U1'}, 'skip names the change set');
  assert(!box(), 'skipped: gone');
  await post({type: 'calibration', asks: [ASK]});
  await click(byTest('cal-save'));
  eq(lastOf('calibration_save'), {type: 'calibration_save', name: 'Acme PLA Black @U1'}, 'save names the change set');
  assert(toasts().includes('Saving calibrated values'), 'saving announced');
  assert(byTest('cal-save').disabled, 'no second save while one runs');
  await post({type: 'sent', ok: true, text: 'Sent filament_flow_ratio to Spoolman.'});
  await post({type: 'calibration', asks: []});
  assert(!box() && toasts().includes('Sent filament_flow_ratio'), 'saved: gone, result shown');
  await spools(SPOOLS);
  assert(!box(), 'a list without asks shows none');
`);
test('held preset changes: titled as changes, other colours only when ticked', `
  const ASK = {name: 'Polymaker PLA Red @U1', edits: true, colours: 2, group: 'Polymaker PLA', changes: [{key: 'fan_max_speed', old: '80', new: '100', unit: '%'}]};
  await spools(SPOOLS, {calibration: [ASK]});
  await until(() => byTest('calibration'), 'prompt shown');
  assert(text(byTest('calibration')).includes('Save preset changes to Spoolman?'), 'titled as preset changes: ' + text(byTest('calibration')));
  assert(text(byTest('calibration')).includes('Polymaker PLA Red has changed settings'), 'says what changed');
  const box = byTest('cal-colours');
  assert(box && text(box).includes('Also apply to the other colours of Polymaker PLA (2)'), 'offers the other colours with their count');
  assert(!q('input', box).checked, 'off until ticked');
  await click(byTest('cal-save'));
  eq(lastOf('calibration_save'), {type: 'calibration_save', name: 'Polymaker PLA Red @U1'}, 'unticked: this filament only');
  await post({type: 'sent', ok: true, text: 'Sent.'});
  await post({type: 'calibration', asks: [ASK]});
  await click(q('input', byTest('cal-colours')));
  await click(byTest('cal-save'));
  eq(lastOf('calibration_save'), {type: 'calibration_save', name: 'Polymaker PLA Red @U1', colours: true}, 'ticked: the other colours too');
  await post({type: 'sent', ok: true, text: 'Sent.'});
  await post({type: 'calibration', asks: [{name: 'Acme PLA', changes: [{key: 'filament_flow_ratio', old: '0.98', new: '0.95'}]}]});
  await until(() => byTest('calibration') && !byTest('cal-colours'), 'no other colours: no box');
  assert(text(byTest('calibration')).includes('Save calibrated values to Spoolman?'), 'calibrated values keep their title');
`);
test('Send to Spoolman: also to the other colours only when ticked', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 0, cost: null, rate: null, weeks: null, prints: [], colours: 3, group: 'Acme PLA',
    presets: [{name: '_local/spooler/PLA #1 @Snapmaker U1', label: 'Snapmaker U1', linked: false}]}});
  await until(() => byTest('send'), 'Send shown');
  assert(text(byTest('send-colours')).includes('Also apply to the other colours of Acme PLA (3)'), 'offered with the count');
  assert(!q('input', byTest('send-colours')).checked, 'off until ticked');
  await click(byTest('send'));
  eq(lastOf('send'), {type: 'send', spool: 1, preset: '_local/spooler/PLA #1 @Snapmaker U1', origin: 3}, 'unticked: this filament only');
  await post({type: 'sent', ok: true, text: 'Sent.'});
  await until(() => !byTest('send').disabled, 'send again');
  await click(q('input', byTest('send-colours')));
  await click(byTest('send'));
  eq(lastOf('send'), {type: 'send', spool: 1, preset: '_local/spooler/PLA #1 @Snapmaker U1', origin: 3, colours: true}, 'ticked: the other colours too');
`);
test('calibrated values: plate and ironing labels, units, notes kept whole', `
  await spools(SPOOLS, {calibration: [{name: 'Acme PLA', changes: [
    {key: 'filament_ironing_speed', old: '30', new: '25', unit: 'mm/s'}, {key: 'filament_notes', old: '', new: 'dry 4 h, 65C'},
    {key: 'hot_plate_temp_initial_layer', old: '60', new: '65', unit: '°C'}, {key: 'fan_max_speed', old: '80', new: '100', unit: '%'}]}]});
  await until(() => byTest('calibration'), 'prompt shown');
  eq(qa('[data-test=calibration] tbody tr').map(r => vis(r)), ['Ironing speed 30 mm/s 25 mm/s', 'Filament notes — dry 4 h, 65C',
    'Bed temperature, High Temp Plate, first layer 60 °C 65 °C', 'Maximum fan speed 80 % 100 %'], 'labels, units, notes whole');
`);
test('calibrated values follow the page language', `
  await spools(SPOOLS, {calibration: [{name: 'Acme PLA', changes: [{key: 'filament_flow_ratio', old: '0.98', new: '0.95,0.97'}, {key: 'nozzle_temperature', old: '215', new: '220'}]}]});
  await until(() => byTest('calibration'), 'prompt shown');
  eq(qa('[data-test=calibration] tbody tr').map(r => vis(r)), ['Flussrate 0,98 0,95 / 0,97', 'Düsentemperatur 215 220'], 'German labels and decimals');
`, { lang: 'de' });
test('settings: one switch per Display option, drying table, save waits for a passing test', `
  await until(() => byTest('settings-btn'));
  await click(byTest('settings-btn'));
  eq(lastOf('settings').type, 'settings', 'asked the plugin');
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, plate_check: true, plate_margin: 10,
    weight_display: 'both', show_cart: false, spool_columns: 1, display: DEFAULTS, drying: {HIPS: 9}, progress: {on: true}, stats: {on: true, cur: 'spoolman'}, cur_code: 'GBP'});
  eq(qa('[data-disp]').map(e => e.dataset.disp).sort(), Object.keys(DEFAULTS).filter(k => k !== 'archived').sort(), 'one checkbox per Display option; archived spools are shown from the Filters of the list');
  eq(qa('#s-display .set-pad > .oui-label').map(text), ['Shown on each spool', 'Badges', 'Behaviour', 'Printer tab: each slot'], 'in groups');
  eq(qa('.set-checks', q('#s-display'))[2].querySelectorAll('[data-disp]').length, 2, 'what is not about display has its own group');
  const dry = m => q('[aria-label="Reminder days for ' + m + '"]');
  assert(dry('HIPS') && dry('HIPS').value === '9 days', 'drying reseeded from show_view: ' + (dry('HIPS') || {}).value);
  assert(qa('[aria-label^="Reminder days for"]').every(e => /^dry-\\d+$/.test(e.id)), 'ids from the row, never from a material name with spaces (SPL-122)');
  assert(byTest('save').disabled && (!q('#save-why') || !text(q('#save-why')).includes('passing Test')), 'the saved, unchanged source needs no new Test (SPL-047): nothing changed, nothing to save');
  await type(q('#url'), 'http://other:7912');
  assert(byTest('save').disabled && text(q('#save-why')).includes('passing Test'), 'another address waits for a Test, with the reason');
  await type(q('#url'), 'http://spoolman:7912');
  await click(byTest('test'));
  eq(lastOf('test'), {type: 'test', source: 'spoolman', url: 'http://spoolman:7912', view: 'settings'}, 'test tagged for the Settings view');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22', view: 'settings'});
  assert(text(byTest('conn-status')).includes('Spoolman v0.22') && byTest('save').disabled, 'tested, and nothing changed yet: nothing to save');
  await type(q('[aria-label="Material to add"]'), ' nylon  cf');
  await press('Enter');
  assert(dry('NYLON CF'), 'material normalised');
  assert(!byTest('save').disabled, 'a change, and a tested source: save on');
  await type(q('#low-stock'), '');
  assert(byTest('save').disabled && text(q('#save-why')).includes('0 turns the mark off'), 'an emptied Low stock field is not saved as the default: Save says why (SPL-077)');
  await type(q('#low-stock'), '100');
  assert(!byTest('save').disabled, 'a weight again: save on');
  await click(q('#d-diameter'));
  assert(!q('#auto-keep').checked, 'automatic Keep Slots Synced is off by default');
  await click(q('#auto-keep'));
  assert(q('#cal-ask').checked, 'calibrated values: ask first by default');
  await click(q('#cal-auto'));
  assert(q('#auto-send').checked, 'preset edits are sent by themselves by default (SPL-118)');
  await click(q('#auto-send'));
  assert(!q('#confirm-send').checked, 'confirming preset changes is off by default');
  eq(text(q('label[for=confirm-send]')), 'Confirm before saving preset changes to Spoolman', 'confirm label');
  await click(q('#confirm-send'));
  assert(q('#view-table').checked, 'spool list: table by default');
  await click(q('#view-cards'));
  await click(byTest('save'));
  const s = lastOf('save');
  eq([s.view, s.display.diameter, s.drying['NYLON CF'], s.drying.HIPS, s.url, s.auto_keep_slots, s.save_calibration, s.spool_view, s.auto_send],
    ['settings', true, 0, 9, 'http://spoolman:7912', true, 'auto', 'cards', false], 'saved');
  eq(s.confirm_send, true, 'confirm before saving preset changes saved');
`);
test('settings: reopened, the refresh interval saved this session is what a save sends back', `
  await until(() => byTest('settings-btn'));
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}, refresh_s: 120});
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22', view: 'settings'});
  await click(q('#show-cart'));
  await click(byTest('save'));
  eq(lastOf('save').refresh_s, 120, 'the interval from show_view, not the one the page booted with');
`, { settings: { refresh_s: 30, verified_url: 'http://spoolman:7912' } });
test('the source chip never shows a user name or password kept in the Spoolman address', `
  await spools(SPOOLS);
  eq(byTest('source-chip').title, 'spoolman:7912', 'credentials dropped from the tooltip');
`, { settings: { url: 'http://alice:s3cret@spoolman:7912/' } });
test('settings: a saved address not checked yet this session says it is being checked, never an empty confirmation', `
  await until(() => byTest('settings-btn'));
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  eq([text(byTest('conn-status')), byTest('conn-status').dataset.tone === 'success'], ['Checking the connection…', false], 'being checked');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22', view: 'settings'});
  assert(text(byTest('conn-status')).includes('Spoolman v0.22'), 'confirmed once a test said so: ' + text(byTest('conn-status')));
`, { settings: { verified_url: 'http://spoolman:7912' } });
test('settings: leaving with unsaved edits asks; going back keeps them', `
  await post({type: 'show_view', view: 'settings', url: 'http://s:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await click(q('#show-cart'));
  assert(document.body.textContent.includes('Unsaved changes'), 'marked');
  await click(byTest('cancel'));
  assert(dialogText().includes('aren’t saved'), 'asks');
  await no();
  assert(q('#show-cart').checked && !lastOf('cancel'), 'kept');
  await click(byTest('cancel')); await yes();
  eq(lastOf('cancel').view, 'settings', 'cancel sent');
`);
test('settings: Open the setup guide asks the plugin for its guide window; the page has no guide of its own', `
  await until(() => byTest('open-guide'));
  assert(!byTest('wizard') && !dialogOpen(), 'no in-page guide, not even on a first run');
  assert(q('#url'), 'the source controls stay in Settings');
  await click(byTest('open-guide'));
  eq(sentOf('open_guide').length, 1, 'asked once');
  assert(!dialogOpen(), 'the guide opens in a window of its own');
`, { mode: 'settings' });
test('low-stock preview lists the spools under the typed weight', `
  await spools([{...SPOOLS[0], remaining_weight: 50}, SPOOLS[1]]);
  await post({type: 'show_view', view: 'settings', url: 'x', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  assert(text(q('#s-reorder').closest('section')).includes('1 spool is under 100 g'), 'preview');
`);
test('requirements: one block, the source row says why and how to install it; Check again asks the plugin', `
  await until(() => byTest('requirements'));
  await post({type: 'test_result', source: 'spoolman', ok: false, url: '', error: 'No Spoolman URL configured yet',
    requirements: [{id: 'spoolman', status: 'missing', details: 'No Spoolman URL configured yet'}]});
  const sec = byTest('requirements'), reqRow = () => byTest('req-row');
  eq(qa('[data-test="requirements"]').length, 1, 'one Requirements block');
  eq(qa('.oui-req').length, 1, 'one requirement row on the page');
  assert(reqRow().dataset.status === 'missing' && text(reqRow()).includes('Missing') && text(reqRow()).includes('No Spoolman URL configured yet'), 'missing, with the reason');
  assert(['docker run', 'Sync Presets', 'macOS', 'Windows', 'Linux'].every(s => text(sec).includes(s)), 'why, and how per OS');
  // foundation 5.25.0: a button the plugin opens in the system browser, never a link OrcaSlicer would load in the tab
  const link = q('button.oui-req-link', reqRow());
  assert(link && !q('a[href]', reqRow()) && text(link).trim().length > 0, 'install button, no link');
  await click(link);
  eq(sentOf('spoolman_help').length, 1, 'install guide opened by the plugin');
  assert(!btn('Check again', reqRow()), 'the row has no button of its own');
  await click(btn('Check again', sec));
  eq(sentOf('requirements').length, 1, 'check again, once for the list, asked');
  eq(reqRow().dataset.status, 'checking', 'checking');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22',
    requirements: [{id: 'spoolman', status: 'ok', details: '0.22'}]});
  assert(reqRow().dataset.status === 'found' && text(reqRow()).includes('Connected') && !q('a.oui-req-link', reqRow()) && !text(sec).includes('docker run'), 'found: no install help');
  await post({type: 'test_result', source: 'spoolman', ok: false, url: 'http://spoolman:7912', error: 'Could not reach Spoolman (timed out)',
    requirements: [{id: 'spoolman', status: 'unreachable', details: 'Could not reach Spoolman (timed out)'}]});
  assert(text(reqRow()).includes('Not reachable') && text(reqRow()).includes('timed out'), 'reached before: not reachable, with the error');
  assert(!q('a.oui-req-link', reqRow()) && !text(sec).includes('docker run'), 'no install guide for a server that ran before');
`, { mode: 'settings' });
test('requirements: Bambu Cloud row: not signed in, connected, not reachable', `
  await until(() => byTest('requirements'));
  const reqRow = () => byTest('req-row');
  await post({type: 'test_result', source: 'bambu', ok: false, signin: true, error: 'Signed out',
    requirements: [{id: 'bambu', status: 'missing', details: 'Signed out', signin: true}]});
  assert(text(reqRow()).includes('Bambu Cloud') && text(reqRow()).includes('Not signed in') && text(reqRow()).includes('Choose your source'), 'signed out: how to sign in');
  assert(!q('a.oui-req-link', reqRow()) && !byTest('req-how'), 'no Spoolman install help');
  await post({type: 'test_result', source: 'bambu', ok: true, account: 'me@example.com',
    requirements: [{id: 'bambu', status: 'ok', details: 'me@example.com'}]});
  assert(reqRow().dataset.status === 'found' && text(reqRow()).includes('Connected') && text(reqRow()).includes('me@example.com'), 'connected');
  await post({type: 'test_result', source: 'bambu', ok: false, error: 'timed out',
    requirements: [{id: 'bambu', status: 'unreachable', details: 'timed out'}]});
  assert(text(reqRow()).includes('Not reachable') && !text(reqRow()).includes('Not signed in'), 'signed in but not reachable');
`, { mode: 'settings' });
test('spool actions: one failed read keeps them; two in a row turn them off with the reason; a good read brings them back', `
  const grouped = {display: {...DEFAULTS, group_same: false}};
  await spools(SPOOLS, grouped);
  await open(1);
  assert(!byTest('spool-actions').disabled && !byTest('actions-off'), 'on');
  const readFails = () => post({type: 'spools', ok: false, origin: 3, error: 'SYNTHETIC OFFLINE', error_code: 'read_failed'});
  await readFails();
  assert(byTest('stale') && !byTest('spool-actions').disabled && !byTest('actions-off') && !byTest('sync').disabled, 'one failure: a blip, actions stay');
  await readFails();
  assert(byTest('spool-actions').disabled && text(byTest('actions-off')).includes('couldn’t be read'), 'off, with the reason');
  assert(byTest('sync').disabled, 'Sync off too');
  await spools(SPOOLS, grouped);
  assert(!byTest('spool-actions').disabled && !byTest('actions-off') && !byTest('sync').disabled, 'back');
`);

// ------------------------------------------------------------------ language, theme, layout
test('X04: pt-BR from the host: tabs, empty states, weights and dialogs in Portuguese', `
  await spools(SPOOLS);
  eq(document.documentElement.lang, 'pt-BR', 'lang');
  assert(text(q('[data-tab="spools"]')).startsWith('Bobinas'), 'nav');
  assert(text(q('[data-stack]')).includes('1.380 g de 2.000 g'), 'weights in pt-BR: ' + text(q('[data-stack]')));
  await post({type: 'spools', ok: false, error: 'x', error_code: 'no_url'});
  assert(text(byTest('empty-no-url')).includes('O Spoolman ainda não foi configurado'), 'empty state');
`, { lang: 'pt_BR' });
for (const [host, lang, nav, weights, empty] of [
  ['es', 'es', 'Carretes', '1380 g de 2000 g', 'Spoolman aún no está configurado'],
  ['de', 'de', 'Spulen', '1.380 g von 2.000 g', 'Spoolman ist noch nicht eingerichtet'],
  ['zh_CN', 'zh-CN', '料盘', '1,380 g / 2,000 g', 'Spoolman 尚未设置'],
  ['zh_TW', 'zh-CN', '料盘', '1,380 g / 2,000 g', 'Spoolman 尚未设置'],
  ['pl_PL', 'pl', 'Szpule', '1380 g z 2000 g', 'Spoolman nie jest jeszcze skonfigurowany'],
  ['ru_RU', 'ru', 'Катушки', '1 380 g из 2 000 g', 'Spoolman ещё не настроен'],
  ['fr_FR', 'fr', 'Bobines', '1 380 g sur 2 000 g', 'Spoolman n’est pas encore configuré'],
  ['fr-CA', 'fr', 'Bobines', '1 380 g sur 2 000 g', 'Spoolman n’est pas encore configuré'],
  ['ja_JP', 'en', 'Spools', '1,380 g of 2,000 g', 'Spoolman isn’t set up yet']]) {
  test(`X04: ${host} from the host: page in ${lang}`, `
  await spools(SPOOLS);
  eq(document.documentElement.lang, ${JSON.stringify(lang)}, 'lang');
  assert(text(q('[data-tab="spools"]')).startsWith(${JSON.stringify(nav)}), 'nav: ' + text(q('[data-tab="spools"]')));
  assert(text(q('[data-stack]')).includes(${JSON.stringify(weights)}), 'weights: ' + text(q('[data-stack]')));
  await post({type: 'spools', ok: false, error: 'x', error_code: 'no_url'});
  assert(text(byTest('empty-no-url')).includes(${JSON.stringify(empty)}), 'empty state: ' + text(byTest('empty-no-url')));
`, { lang: host });
}
test('X04: Español, Deutsch, 简体中文, Polski, Русский and Français can be chosen over the host', `
  await until(() => q('[data-tab="spools"]'));
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: '', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await pick(byTest('lang'), 'Deutsch');
  eq(lastOf('ui_language'), {type: 'ui_language', value: 'de', view: 'settings'}, 'saved through the plugin');
  assert(text(q('#s-lang .oui-panel-title')) === 'Sprache', 'switched to German');
  await pick(byTest('lang'), '简体中文');
  assert(text(q('#s-lang .oui-panel-title')) === '语言', 'switched to Chinese');
  eq(document.documentElement.lang, 'zh-CN', 'lang');
  await pick(byTest('lang'), 'Polski');
  assert(text(q('#s-lang .oui-panel-title')) === 'Język', 'switched to Polish');
  eq(document.documentElement.lang, 'pl', 'lang');
  await pick(byTest('lang'), 'Русский');
  assert(text(q('#s-lang .oui-panel-title')) === 'Язык', 'switched to Russian');
  eq(document.documentElement.lang, 'ru', 'lang');
  await pick(byTest('lang'), 'Français');
  assert(text(q('#s-lang .oui-panel-title')) === 'Langue', 'switched to French');
  eq(document.documentElement.lang, 'fr', 'lang');
  eq(lastOf('ui_language'), {type: 'ui_language', value: 'fr', view: 'settings'}, 'French saved through the plugin');
  assert(text(byTest('lang')).includes('Français'), 'Français shown as the choice: ' + text(byTest('lang')));
  assert(!/[\u202f\u0178]/.test(document.body.innerText), 'French settings: no U+202F or Ÿ on the page');
  await pick(byTest('lang'), 'Español');
  assert(text(q('#s-lang .oui-panel-title')) === 'Idioma', 'switched to Spanish');
  eq(lastOf('ui_language'), {type: 'ui_language', value: 'es', view: 'settings'}, 'last choice saved');
`, { lang: 'en' });
// Russian and French run 20–30% longer than English: the narrow dock and the cards must still hold them.
for (const [host, lang, name] of [['ru_RU', 'ru', 'Russian'], ['fr_FR', 'fr', 'French']]) {
test(`X04: ${name} in a 380 px dock: every tab and view stays inside the window`, `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'},
    printers: [{id: 'p1', name: 'X1C', ip: '192.168.1.50', has_code: true, units: []}]});
  eq(document.documentElement.lang, ${JSON.stringify(lang)}, 'lang');
  for (const b of qa('[role=tab]')) {
    const r = b.getBoundingClientRect();
    assert(r.left >= 0 && r.right <= innerWidth, 'inside the bar: ' + b.dataset.tab + ' ' + r.left + '..' + r.right);
  }
  for (const name of ['spools', 'printer', 'stats']) {
    await tab(name); await settle();
    assert(document.documentElement.scrollWidth <= innerWidth, name + ': no sideways scroll (' + document.documentElement.scrollWidth + ' px)');
  }
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: '', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await settle();
  assert(document.documentElement.scrollWidth <= innerWidth, 'settings: no sideways scroll (' + document.documentElement.scrollWidth + ' px)');
`, { lang: host, width: 380, mode: 'main' });
test(`X04: ${name} cards: no state chip is cut off`, `
  ${CARD_SPOOLS}
  await spools(MIX, {spool_view: 'cards'});
  const cut = qa('.sc-card .oui-chip, .sc-card .oui-status, .sc-card .oui-chip .oui-truncate').filter(e => e.scrollWidth > e.clientWidth + 1).map(text);
  eq(cut, [], 'no chip cut off');
`, { lang: host });
}
// Manrope has no U+202F (French's narrow no-break space in Intl.NumberFormat): the page writes U+00A0 instead.
test('X04: French page: no-break spaces from the font, French words and numbers', `
  await spools(SPOOLS, {usage: {enabled: true, mode: 'ask', prints: []}, stats: {on: true, cur: 'spoolman'},
    printers: [{id: 'p1', name: 'X1C', ip: '192.168.1.50', has_code: true, units: []}]});
  eq(document.documentElement.lang, 'fr', 'lang');
  assert(qa('[role=tab]').map(b => b.dataset.tab).join() === 'spools,printer,stats', 'tabs: ' + qa('[role=tab]').map(b => b.dataset.tab).join());
  assert(text(q('[data-tab="printer"]')).startsWith('Imprimante'), 'printer tab: ' + text(q('[data-tab="printer"]')));
  // text() folds every space; the raw text keeps the no-break space the page wrote.
  assert(q('[data-stack]').textContent.includes('1\u00a0380 g sur 2\u00a0000 g'), 'grouped with U+00A0: ' + JSON.stringify(q('[data-stack]').textContent));
  for (const name of ['spools', 'printer', 'stats']) {
    await tab(name); await settle();
    assert(!/[\u202f\u0178]/.test(document.body.innerText), name + ': no U+202F or Ÿ on the page');
  }
`, { lang: 'fr_FR', mode: 'main' });
test('X04: the saved explicit language wins over the host', `
  await until(() => q('[data-tab="spools"]'));
  assert(text(q('[data-tab="spools"]')).startsWith('Spools'), 'English kept');
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: '', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await pick(byTest('lang'), 'Português (Brasil)');
  eq(lastOf('ui_language'), {type: 'ui_language', value: 'pt-BR', view: 'settings'}, 'saved through the plugin');
  assert(text(q('#s-lang .oui-panel-title')) === 'Idioma', 'switched');
`, { lang: 'pt_BR', pref: 'en' });
test('B-21/B-24: focus ring on group heads is visible; reduced motion honoured', `
  await spools(SPOOLS);
  const head = q('[data-stack] .st-head');
  head.focus(); await press('Tab', true); await press('Tab');
  const cs = getComputedStyle(document.activeElement);
  assert(document.activeElement === head && cs.outlineStyle !== 'none' && parseFloat(cs.outlineWidth) >= 2, 'visible 2px ring: ' + cs.outlineStyle + ' ' + cs.outlineWidth);
`);

// ------------------------------------------------------------------ spool editor (Add Spool, Edit Spool)
test('editor: add a spool of an existing filament, with typed extra fields and a live preview', `
  await spools(SPOOLS);
  await click(byTest('add-spool'));
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'editor', origin: 3, ref: 1}, 'the editor asks the plugin for Spoolman\\'s fields');
  assert(dialogOpen() && text(dialogEl()).includes('Loading'), 'loading until the answer');
  await loaded();
  assert(text(dialogEl()).includes('Step 1 of 2'), 'guided: step 1');
  await click(byTest('editor-next'));
  assert(text(dialogEl()).includes('Choose a filament') && byTest('editor-pick'), 'a filament is needed first');
  eq(qa('[data-test="editor-pick"] [role=option]').map(x => vis(x)), ['Black Acme · PLA', 'Blue Acme · PETG'], 'the list is the step: every filament, by name, with its manufacturer and material');
  assert(!byTest('editor-preview'), 'and no preview of a spool that is not chosen yet');
  assert(document.activeElement.matches('[data-test="editor-pick"] input'), 'the keyboard starts in the search, not on Close');
  // The keyboard alone: type to search, Down to the row, Enter picks it and goes on.
  await type(q('[data-test="editor-pick"] input'), 'blu');
  eq(qa('[data-test="editor-pick"] [data-label]').map(x => x.dataset.label), ['Acme · Blue · PETG'], 'typing searches');
  await press('ArrowDown'); await press('Enter');
  assert(text(dialogEl()).includes('Step 2 of 2'), 'Enter picks the row and goes on');
  eq(text(byTest('preview-name')), 'Blue', 'with that filament');
  await click(byTest('editor-back'));
  await pickFilament('Acme · Black · PLA');
  await click(byTest('editor-next'));
  assert(text(dialogEl()).includes('Step 2 of 2') && !byTest('editor-filament'), 'step 2: the spool');
  eq(text(byTest('preview-name')), 'Black', 'the preview shows the filament');
  assert(!q('#se-arch'), 'nobody adds an archived spool: no Archived switch');
  eq([q('#se-initial').placeholder, q('#se-left').placeholder], ['1,000 g', 'same as starting weight'], 'an empty weight says what it means');
  eq(text(byTest('editor-own-spool')), 'Your Spoolman fields', 'the fields the user added to Spoolman, under their own heading');
  await type(q('#se-left'), '750');
  assert(text(byTest('preview-weight')).includes('750 g of 1,000 g'), 'preview weight: ' + text(byTest('preview-weight')));
  await type(q('#se-loc'), 'Shelf C');
  assert(q('#se-sx-dryer') && q('#se-sx-sealed') && !q('#se-sx-dried'), 'the user\\'s fields with their inputs; Spooler\\'s own stay out');
  await click(q('#se-sx-sealed'));
  await type(q('#se-sx-dryer'), 'Box 3');
  await click(byTest('editor-save'));
  eq(lastOf('spool_action'), {type: 'spool_action', origin: 3, action: 'create', filament_id: 5,
    spool: {remaining_weight: 750, location: 'Shelf C', archived: false, extra: {dryer: 'Box 3', sealed: true}}, ref: 1, request: 1}, 'create: only filled fields');
  await post({type: 'action_result', request: writeRequest('create'), action: 'create', ok: true, text: 'Added spool #44.', ref: editorRef()});
  await until(() => !dialogOpen(), 'the editor closes');
  assert(text(document.body).includes('Added spool #44.'), 'the result is shown');
`);
test('lost reply: the editor offers an accessible retry and rejects an older answer', `
  await spools(SPOOLS);
  await click(byTest('add-spool'));
  await until(dialogOpen, 'dialog opens');
  const first = editorRef();
  await until(() => byTest('editor-retry'), 'loading has a time limit');
  assert(byTest('editor-error').getAttribute('role') === 'alert' && text(byTest('editor-error')).includes('No answer'), 'timeout announced');
  eq(text(byTest('editor-retry')), 'Try again', 'the button says what to do');
  byTest('editor-retry').focus(); await press('Enter');
  await until(() => editorRef() > first, 'the retry asks again');
  assert(!byTest('editor-error'), 'the old error is gone while loading');
  await post(editorData(null, first));
  assert(!byTest('editor-pick'), 'a late answer cannot populate the retried dialog');
  await loaded();
  assert(byTest('editor-pick') && !byTest('editor-error'), 'the current answer loaded the editor');
`, shortWait);
test('lost reply: an editor that is still loading closes on a server change', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(byTest('detail-edit'));
  await until(dialogOpen, 'editing');
  const first = editorRef();
  await spools(SPOOLS, {origin: 4});
  await post(editorData(RAW1, first));
  await until(() => !dialogOpen(), 'the older form cannot load from the new server');
  assert(toasts().includes('spool source changed'), 'the dialog explained why it closed');
`);
test('editor: a new filament in German, decimals typed with a point, two colours and a choice field', `
  await spools(SPOOLS);
  await click(byTest('add-spool'));
  await loaded();
  await click(btn('Neues Filament'));
  assert(byTest('editor-filament'), 'new filament fields');
  await type(q('#se-vendor'), 'Polymaker');
  await type(q('#se-name'), 'Galaxy');
  await type(q('#se-mat'), 'PETG');
  eq(q('#se-den').value, '1,27 g/cm³', 'the material\\'s usual density');
  assert(!byTest('editor-more').open, 'diameter, density, temperatures and weights are folded');
  await click(q('summary', byTest('editor-more')));
  await type(q('#se-dia'), '2.85');
  eq(q('#se-dia').value, '2,85 mm', 'a typed point is the decimal');
  const first = q('.se-col input[type=color]');
  first.value = '#ff0000'; first.dispatchEvent(new Event('input', {bubbles: true})); await settle();
  await click(byTest('editor-add-colour'));
  eq(qa('.se-col input[type=color]').length, 2, 'two colours');
  assert(q('#se-dir'), 'their direction');
  await pick(q('#se-fx-grade').closest('.oui-select'), 'B');
  await type(q('#se-fx-shrink'), '0.4');
  eq(q('#se-fx-shrink').value, '0,4 %', 'unit and decimal');
  assert(!q('#se-fx-orca_settings'), 'Spooler\\'s own filament field stays out');
  eq(text(byTest('preview-name')), 'Galaxy', 'live preview');
  await click(byTest('editor-next'));
  await type(q('#se-initial'), '1000');
  await type(q('#se-left'), '1200');
  assert(text(dialogEl()).includes('Mehr als das Anfangsgewicht'), 'more left than at the start is refused');
  await click(byTest('editor-save'));
  assert(!sentOf('spool_action').some(m => m.action === 'create'), 'nothing sent while invalid');
  await type(q('#se-left'), '1000');
  await click(byTest('editor-save'));
  eq(lastOf('spool_action'), {type: 'spool_action', origin: 3, action: 'create', spool: {initial_weight: 1000, remaining_weight: 1000, archived: false},
    filament: {vendor: 'Polymaker', name: 'Galaxy', material: 'PETG', multi_color_hexes: 'FF0000,FF0000', multi_color_direction: 'coaxial', diameter: 2.85, density: 1.27,
      extra: {grade: 'B', shrink: 0.4}}, ref: 1, request: 1}, 'create with a new filament');
  await post({type: 'action_result', request: writeRequest('create'), action: 'create', ok: false, text: 'Filament #21 angelegt, aber Spoolman hat die Spule abgelehnt', filament: 21, ref: 1});
  assert(dialogOpen() && text(byTest('editor-error')).includes('#21'), 'the refusal stays visible');
  await click(byTest('editor-save'));
  const retry = lastOf('spool_action');
  eq([retry.action, retry.filament_id, 'filament' in retry], ['create', 21, false], 'the retry uses the filament made, not a second one');
`, { lang: 'de' });
test('editor: Escape asks only when something changed, and the colour takes a typed hex code or none (SPL-076, SPL-081)', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(q('[data-edit="1"]'));
  await loaded(RAW1);
  await press('Escape');
  await until(() => !dialogOpen(), 'nothing changed: closed at once, no question');
  await click(q('[data-edit="1"]'));
  await loaded(RAW1);
  await edTab('filament');
  await type(byTest('editor-hex-0'), '#12ab9');
  q('[data-test="editor-hex-0"]').dispatchEvent(new Event('change', {bubbles: true})); await settle();
  eq(byTest('editor-hex-0').value, q('#se-col-0').value.toUpperCase(), 'a partial code is put back');
  await type(byTest('editor-hex-0'), '12ab9f');
  q('[data-test="editor-hex-0"]').dispatchEvent(new Event('change', {bubbles: true})); await settle();
  eq([q('#se-col-0').value, byTest('editor-hex-0').value], ['#12ab9f', '#12AB9F'], 'a whole code is taken, # optional');
  await click(byTest('editor-no-colour'));
  assert(q('.se-col[data-none]') && !byTest('editor-no-colour'), 'no colour: the hatched box, and the button gone');
  await press('Escape');
  await until(() => q('[data-dlg="cancel"]'), 'changed: asked first');
  await click(q('[data-dlg="cancel"]'));
  assert(dialogOpen() && byTest('editor'), 'Keep editing keeps the form');
  await click(byTest('editor-save'));
  eq(lastOf('spool_action').filament, {color_hex: null}, 'saved without a colour');
`);
test('editor: edit sends only changes, says the filament is shared, and keeps a refusal visible', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  assert(text(byTest('detail-edit')) === 'Edit', 'Edit in the header of the detail');
  await click(q('[data-edit="1"]'));
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'editor', id: 1, origin: 3, ref: 1}, 'the editor reads the spool again');
  await post(editorData({...RAW1, id: 2}, editorRef() - 1));
  assert(!q('#se-loc'), 'an answer for an editor opened before is ignored');
  await loaded(RAW1);
  assert(text(byTest('editor-shared')).includes('1 other spool'), 'shared filament note: ' + text(byTest('editor-shared')));
  eq(q('#se-loc').value, 'Shelf A', 'the form opens with Spoolman\\'s values');
  eq(q('#se-sx-dryer').value, 'Box 1', 'extra text decoded');
  eq(qa('[data-test="editor-tabs"] button').map(text), ['Spool', 'Filament'], 'tabs; none for presets when the plugin sent nothing about them');
  assert(document.activeElement === q('#se-initial'), 'the keyboard starts in the first field');
  await type(q('#se-loc'), 'Dry box');
  await edTab('filament');
  assert(q('#se-loc').offsetParent === null && q('#se-noz').offsetParent !== null, 'one tab at a time');
  await type(q('#se-noz'), '215');
  await click(byTest('editor-save'));
  eq(lastOf('spool_action'), {type: 'spool_action', origin: 3, id: 1, action: 'save', spool: {location: 'Dry box'}, filament: {settings_extruder_temp: 215},
    was: {spool: {location: 'Shelf A'}, filament: {settings_extruder_temp: null, id: 5}}, ref: 1, request: 1}, 'only what changed, with what Spoolman held');
  await post({type: 'action_result', request: writeRequest('save'), action: 'save', ok: false, text: 'Spoolman refused it (HTTP 422): density', ref: editorRef()});
  assert(dialogOpen() && text(byTest('editor-error')).includes('HTTP 422'), 'the refusal stays visible in the editor');
  await click(byTest('editor-cancel'));
  await until(() => q('[data-dlg="confirm"]'), 'unsaved edits: asked before they are thrown away (SPL-076)');
  assert(text(q('[data-dlg="confirm"]').closest('.oui-dialog')).includes('changes that aren’t saved'), 'the editor\\'s own wording');
  await click(q('[data-dlg="confirm"]'));
  await until(() => !dialogOpen(), 'closed');
  await click(q('[data-edit="1"]'));
  await loaded(RAW1);
  const before = sentOf('spool_action').length;
  q('#se-left').focus(); await settle(); q('#se-left').blur(); await settle();
  await click(byTest('editor-save'));
  eq(sentOf('spool_action').length, before, 'no change (734.5678 g shown as 734.6 and left) : nothing sent');
  await until(() => !dialogOpen(), 'closed');
  assert(text(document.body).includes('Nothing changed'), 'and it says so');
`);
test('another Spoolman meanwhile: the open editor, the detail and a send keep the list they were opened on (r5)', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(q('[data-edit="1"]'));
  await loaded(RAW1);
  await spools(SPOOLS, {origin: 4, display: {...DEFAULTS, group_same: false}});
  await type(q('#se-loc'), 'Dry box');
  await click(byTest('editor-save'));
  eq([lastOf('spool_action').action, lastOf('spool_action').origin], ['save', 3], 'saved with the origin it opened on: the plugin refuses it');
  await post({type: 'action_result', request: writeRequest('save'), action: 'save', ok: false, text: 'refused', ref: editorRef()});
  await press('Escape'); await until(() => q('[data-dlg="confirm"]'), 'the refused edit is unsaved: asked first (SPL-076)');
  await click(q('[data-dlg="confirm"]')); await until(() => !dialogOpen(), 'editor closed');
  await open(1);
  await click(btn('Note', panel(1)));
  await spools(SPOOLS, {origin: 5, display: {...DEFAULTS, group_same: false}});
  assert(!q('#sc-in-1'), 'the form for the other server\\'s spool 1 closed');
  await open(1);
  await click(btn('Note', panel(1)));
  await type(q('#sc-in-1'), 'x');
  await click(q('[data-detail="1"] [data-act="sp-go"]'));
  eq(lastOf('spool_action').origin, 5, 'a form opened now carries the new list origin');
`);
test('editor: Save opens the tab that holds the problem', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="1"]'));
  await loaded(RAW1);
  await type(q('#se-left'), '');   // Spoolman has a weight for this spool: it can be changed, not emptied
  await edTab('filament');
  assert(q('#se-left').offsetParent === null, 'the problem is out of sight');
  await click(byTest('editor-save'));
  assert(q('#se-left').offsetParent !== null && q('[data-test="editor-tabs"] [data-tab="spool"] + .se-tabflag'), 'Save opens the Spool tab and marks it');
  assert(text(q('[data-test="editor-tabs"] [data-tab="spool"] + .se-tabflag .oui-sr')).includes('has a value to fix'), 'in words for a screen reader too (SPL-122)');
  assert(!q('[data-test="editor-tabs"] [data-tab="filament"] + .se-tabflag'), 'and only it');
  assert(!sentOf('spool_action').some(m => m.action === 'save'), 'nothing sent');
`);
test('editor: a new location for a spool linked to a U1 toolhead asks first', `
  const bound = {...SPOOLS[0], id: 3, location: 'Snapmaker U1 T0', u1_bound: true};
  await spools([...SPOOLS, bound], {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="3"]'));
  await loaded({...bound, filament: FILS[0]});
  await type(q('#se-loc'), 'Shelf C');
  await click(byTest('editor-save'));
  await until(() => q('[data-dlg="cancel"]'), 'unlink confirmation');
  await click(q('[data-dlg="cancel"]'));
  await until(() => !q('[data-dlg="cancel"]'), 'confirmation closed');
  assert(!sentOf('spool_action').some(m => m.action === 'save'), 'going back sends nothing');
  await click(byTest('editor-save'));
  await until(() => q('[data-dlg="confirm"]'), 'asked again');
  await click(q('[data-dlg="confirm"]'));
  await until(() => sentOf('spool_action').some(m => m.action === 'save'), 'sent after yes');
  eq(lastOf('spool_action').spool, {location: 'Shelf C'}, 'the new location');
`);
test('editor: pt-BR wording and the empty list offers Add Spool', `
  await spools([]);
  await click(btn('Adicionar bobina'));
  await loaded();
  assert(text(dialogEl()).includes('Etapa 1 de 2') && text(dialogEl()).includes('Filamento existente'), 'Portuguese: ' + text(dialogEl()).slice(0, 80));
`, { lang: 'pt_BR' });

// ------------------------------------------------------------------ new RFID spools (Printer tab)
const RFID_PRELUDE = `
  const TAG = '7A1F3B9C2D4E4F60A1B2C3D4E5F60718';
  const OFFER = {tag: TAG, printer: 'p1', unit: 0, slot: 2, type: 'PLA', name: 'PLA Matte', colours: ['3C3C3C'], remain: 80, weight: 1000, diameter: 1.75, nozzle: [190, 230]};
  const X1 = {id: 'p1', link: 'p1', name: 'X1C', age: 0, units: [{id: 0, kind: 'ams', trays: [0, 1, 2, 3].map(i => ({slot: i, empty: i !== 2, type: i === 2 ? 'PLA' : '', name: 'PLA Matte', colour: '3C3C3C', remain: 80, rfid: i === 2}))}], ext: null};
  const MATTE = {id: 12, name: 'PLA Matte Charcoal', material: 'PLA', color_hex: '3C3C3C', density: 1.31, diameter: 1.75, weight: 1000, vendor: {id: 6, name: 'Bambu Lab'}};
  async function offered(rfid) {
    await spools(SPOOLS, {printers: [{id: 'p1', name: 'X1C', ip: '10.0.0.9', has_code: true, units: []}], live_ok: true});
    await tab('printer');
    assert(byTest('rfid-live') && !byTest('rfid'), 'the live region is there before any offer');
    await post({type: 'live', live: {links: {p1: 'live'}, printers: [X1]}, rfid: rfid || [OFFER]});
    await until(() => byTest('rfid'), 'the offer');
  }
  async function editorWith(filaments) {
    await post({...editorData(), editor: {...editorData().editor, filaments}});
    await until(() => dialogEl() && !/enter|leave/.test(dialogEl().className) && dialogEl().contains(document.activeElement), 'editor open and focused');
  }
`;
test('rfid: a new RFID spool is offered; Add opens the editor on the matching filament and sends the tag', RFID_PRELUDE + `
  await offered();
  eq(text(byTest('rfid-live')), 'New RFID spool', 'announced by a live region that was there before the offer');
  const o = byTest('rfid-offer');
  for (const s of ['New RFID spool in X1C · AMS 1 slot 3', 'Bambu Lab PLA Matte', '~80% left, about 800 g'])
    assert(text(o).includes(s), 'offer says ' + s + ': ' + text(o));
  await click(byTest('rfid-add'));
  eq(lastOf('spool_action'), {type: 'spool_action', action: 'editor', origin: 3, ref: 1}, 'Add Spool, as from the list');
  await editorWith([...FILS, MATTE]);
  assert(text(byTest('editor-rfid')).includes('RFID spool in X1C · AMS 1 slot 3'), 'the editor says where the spool is');
  eq(vis(q('[data-test="editor-pick"] [role=option][aria-selected="true"]')), 'PLA Matte Charcoal Bambu Lab', 'the matching Bambu Lab filament is picked');
  await click(byTest('editor-next'));
  eq(text(byTest('preview-name')), 'PLA Matte Charcoal', 'and previewed with the spool');
  assert(text(byTest('preview-weight')).includes('800 g of 1,000 g'), 'weights from the tray: ' + text(byTest('preview-weight')));
  await click(byTest('editor-save'));
  eq(lastOf('spool_action'), {type: 'spool_action', origin: 3, action: 'create', filament_id: 12,
    spool: {initial_weight: 1000, remaining_weight: 800, archived: false}, tag: TAG, ref: 1, request: 1}, 'create with the tag');
  await post({type: 'action_result', request: writeRequest('create'), action: 'create', ok: true, text: 'Added spool #44.', ref: editorRef()});
  await until(() => !dialogOpen(), 'the editor closes');
  await post({type: 'live', live: {links: {p1: 'live'}, printers: [X1]}, rfid: []});
  assert(!byTest('rfid'), 'known from now on: no offer');
`);
test('rfid: with no matching filament, Add fills in a new Bambu Lab filament from the tray', RFID_PRELUDE + `
  await offered([{...OFFER, colours: ['FF0000', '00FF00'], nozzle: [200, 230]}]);
  assert(text(byTest('rfid-offer')).includes('Bambu Lab PLA Matte'), 'offer');
  await click(byTest('rfid-add'));
  await editorWith(FILS);
  assert(byTest('editor-filament'), 'a new filament');
  eq([q('#se-vendor').value, q('#se-name').value, q('#se-mat').value, q('#se-col-0').value, q('#se-col-1').value],
    ['Bambu Lab', 'PLA Matte', 'PLA', '#ff0000', '#00ff00'], 'vendor, name, material and both colours');
  await click(byTest('editor-next'));
  await click(byTest('editor-save'));
  const made = lastOf('spool_action');
  eq([made.action, made.tag, made.filament.vendor, made.filament.multi_color_hexes, made.filament.density, made.filament.diameter, made.filament.settings_extruder_temp, made.filament.weight],
    ['create', TAG, 'Bambu Lab', 'FF0000,00FF00', 1.24, 1.75, 215, 1000], 'the new filament as the tray reports it');
  eq(made.spool, {initial_weight: 1000, remaining_weight: 800, archived: false}, 'the spool weights');
`);
test('rfid: Skip remembers the spool for that printer; Settings asks again', RFID_PRELUDE + `
  await offered();
  await click(byTest('rfid-skip'));
  eq(lastOf('rfid_skip'), {type: 'rfid_skip', printer: 'p1', tag: TAG}, 'skip names the printer and the tag');
  assert(!byTest('rfid'), 'the offer goes');
  await click(byTest('settings-btn'));
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, plate_check: true, plate_margin: 10,
    weight_display: 'both', show_cart: false, spool_columns: 1, display: DEFAULTS, drying: {}, progress: {on: true}, stats: {on: true, cur: 'spoolman'}, cur_code: 'GBP',
    rfid_skipped: 1});
  await until(() => byTest('rfid-skipped'), 'the skipped row');
  eq(text(byTest('rfid-skipped')), '1 spool skipped', 'the count');
  await click(byTest('rfid-unskip'));
  eq(lastOf('rfid_unskip'), {type: 'rfid_unskip', view: 'settings'}, 'ask again');
  eq(text(byTest('rfid-skipped')), 'None', 'none skipped now');
`);
test('rfid: pt-BR wording', RFID_PRELUDE + `
  await offered();
  assert(text(byTest('rfid')).includes('Nova bobina RFID em X1C') && btn('Adicionar') && btn('Ignorar'), 'Portuguese: ' + text(byTest('rfid')));
`, { lang: 'pt_BR' });
// ------------------------------------------------------------------ presets per spool, Use with and Advanced tuning
const PRINTERS = "[{target: 'Snapmaker U1 (0.4 nozzle)', label: 'Snapmaker U1'}, {target: 'Sovol SV06 0.4 nozzle', label: 'Sovol SV06'}]";
test('editor: Use with picks the printers of a spool preset, and sends only a change', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="1"]'));
  await post({...editorData(RAW1), editor: {...editorData(RAW1).editor, use_with: {on: true, printers: ${PRINTERS}, value: null}}});
  await until(() => byTest('editor-usewith'), 'Use with shows while presets are per spool');
  await edTab('presets');
  assert(text(q('#se-usewith').closest('.oui-formrow') || q('#se-usewith').parentElement.parentElement).includes('Automatic'), 'empty means automatic');
  await click(byTest('editor-usewith'));
  await until(() => q('.oui-multiselect-overlay') && !q('.oui-multiselect-overlay[class*="enter-active"]'), 'printer list open');
  const opt = qa('.oui-multiselect-overlay [role=option]').find(o => text(o) === 'Sovol SV06');
  assert(opt, 'the printers are offered by name');
  await mouse(opt); await settle();
  await press('Escape'); await until(() => !q('.oui-multiselect-overlay'), 'list closed');
  await click(byTest('editor-save'));
  eq(lastOf('spool_action').spool, {use_with: ['Sovol SV06 0.4 nozzle']}, 'the printer preset picked');
  eq(lastOf('spool_action').was.spool, {use_with: null}, 'with what Spoolman held');
  await post({type: 'action_result', request: writeRequest('save'), action: 'save', ok: true, text: 'Saved spool #1.', ref: editorRef()});
  await until(() => !dialogOpen(), 'closed');
  await click(q('[data-edit="1"]'));
  await post({...editorData(RAW1), editor: {...editorData(RAW1).editor, use_with: {on: false, printers: ${PRINTERS}, value: null}}});
  await until(() => q('#se-loc'), 'editor open');
  assert(!byTest('editor-usewith'), 'hidden while presets are per filament and the spool has none');
`);
test('editor: OrcaSlicer preset links the spool or its filament to one of your presets, and sends only a change', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="1"]'));
  await post({...editorData(RAW1), editor: {...editorData(RAW1).editor, preset_link: {presets: ['My PLA', 'My PETG'], spool: '', filament: 'My PETG'}}});
  await until(() => byTest('editor-link') && byTest('editor-link-fil'), 'both rows shown');
  // As loaded(): typing before the dialog took the focus would lose keys to the list behind it.
  await until(() => dialogEl() && !/enter|leave/.test(dialogEl().className) && dialogEl().contains(document.activeElement), 'editor open and focused');
  eq(q('#se-link-fil').value, 'My PETG', 'the filament link as Spoolman has it');
  await edTab('presets');
  eq(qa('[data-test="editor-presets"] .oui-formrow-label').map(text), ['This spool’s preset', 'Preset for every spool of this filament'], 'two rows, each named for what it covers');
  await type(q('#se-link'), 'My PLA');
  await until(() => q('#se-link').value === 'My PLA', 'typed'); await settle();
  await click(byTest('editor-save'));
  eq(lastOf('spool_action').spool, {preset_link: 'My PLA'}, 'the spool link, and nothing else');
  eq(lastOf('spool_action').filament, {}, 'the filament link unchanged');
  eq(lastOf('spool_action').was.spool, {preset_link: null}, 'with what Spoolman held');
`);
test('editor: Based on shows each printer\'s preset by its name, with no score or reasons; Change remembers another at once', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="1"]'));
  const choices = [{name: 'Generic PLA @U1', score: 10, reasons: [['material', 'PLA'], ['generic', ''], ['printer', '']]},
                 {name: 'Generic PLA Silk @U1', score: 5, reasons: [['material', 'PLA'], ['extra_word', 'silk']]}];
  const match = {target: 'Snapmaker U1 (0.4 nozzle)', label: 'Snapmaker U1', name: 'Generic PLA @U1', source: 'auto', score: 10,
               reasons: choices[0].reasons, confident: true, candidates: choices};
  await post({...editorData(RAW1), editor: {...editorData(RAW1).editor, preset_match: [match]}});
  await until(() => byTest('editor-match'), 'the row');
  await edTab('presets');
  const mbox = byTest('editor-match');
  eq(vis(mbox), 'Snapmaker U1 Generic PLA Change', 'the printer, the preset by its name and Change: nothing else');
  assert(!q('.oui-match-unsure', mbox), 'a sure pick has no mark');
  const inner = () => text(byTest('editor-presets'));
  for (const leak of ['Score', 'material PLA', 'Generic preset', 'made for this printer', '@U1', 'not on the spool', 'Picked by hand', 'Your choice', 'untuned'])
    assert(!inner().includes(leak), 'none of the reasons, scores or raw names of the plugin: ' + leak + ' in ' + inner());
  await click(mbox.querySelector('.oui-match-change'));
  await until(() => mbox.querySelectorAll('.oui-match-option').length === 2, 'candidates listed, no Automatic while not picked by hand');
  eq(qa('.oui-match-option', mbox).map(text), ['Generic PLA', 'Generic PLA Silk'], 'a plain list of names');
  for (const leak of ['Score', 'material PLA', '@U1', 'not on the spool']) assert(!inner().includes(leak), 'nor in the open list: ' + leak);
  await click(mbox.querySelectorAll('.oui-match-option')[1]);
  const picked = lastOf('spool_action');
  eq([picked.action, picked.target, picked.name, picked.filament], ['match_parent', 'Snapmaker U1 (0.4 nozzle)', 'Generic PLA Silk @U1', RAW1.filament.id], 'remembers it at once');
  await post({type: 'action_result', request: writeRequest('match_parent'), action: 'match_parent', ok: true, text: '', ref: editorRef(),
              match: [{...match, name: 'Generic PLA Silk @U1', source: 'remembered', score: 5, reasons: choices[1].reasons}]});
  await until(() => vis(byTest('editor-match')) === 'Snapmaker U1 Generic PLA Silk Change', 'the new pick, by its name, with no score and no tag saying where it came from: ' + vis(byTest('editor-match')));
  assert(dialogOpen(), 'the editor stays open');
  await click(byTest('editor-match').querySelector('.oui-match-change'));
  await until(() => qa('.oui-match-option', byTest('editor-match')).some(o => text(q('.oui-match-option-name', o)) === 'Automatic'), 'choice available');
  await click(qa('.oui-match-option', byTest('editor-match')).find(o => text(q('.oui-match-option-name', o)) === 'Automatic'));
  await post({type: 'action_result', request: writeRequest('match_parent'), action: 'match_parent', ok: true, text: '', ref: editorRef(), match: [{...match, confident: false}]});
  await until(() => q('.oui-match-unsure', byTest('editor-match')), 'a pick the plugin was not sure of has a small mark');
  eq(q('.oui-match-unsure', byTest('editor-match')).title, 'Another preset is a close match. Worth a look.', 'which says why, and nothing about scores');
  await click(byTest('editor-match').querySelector('.oui-match-change'));
  await until(() => qa('.oui-match-option', byTest('editor-match')).some(o => text(o) === 'Generic PLA Silk'), 'choice available');
  await click(qa('.oui-match-option', byTest('editor-match')).find(o => text(o) === 'Generic PLA Silk'));
  await post({type: 'action_result', request: writeRequest('match_parent'), action: 'match_parent', ok: true, text: '', ref: editorRef(),
              match: [{...match, name: 'Generic PLA Silk @U1', source: 'remembered', score: 5, reasons: choices[1].reasons}]});
  await click(byTest('editor-match').querySelector('.oui-match-change'));
  await until(() => text(byTest('editor-match')).includes('Automatic'), 'Automatic offered for a pick made by hand');
`);
test('settings: presets per spool and Advanced tuning, off by default, saved with decimals typed with a point', `
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {},
    presets: {per_spool: false, tuning: false, materials: {}}, parents: [{name: 'Generic PLA', type: 'PLA'}, {name: 'Generic PLA Silk', type: 'PLA'}, {name: 'Generic PETG', type: 'PETG'}]});
  await until(() => byTest('preset-mode-filament'), 'Presets section');
  assert(q('#pm-filament').checked && !q('#pm-spool').checked, 'one per filament by default');
  assert(!byTest('preset-unsaved'), 'nothing to say while the mode stays');
  assert(!q('#tune-on').checked && !byTest('tune-mat'), 'Advanced tuning off by default, its fields hidden');
  await click(q('#pm-spool'));
  await until(() => byTest('preset-unsaved'), 'switching: the rename note');
  assert(text(byTest('preset-unsaved')).includes('ungespeicherte'), 'says unsaved preset edits hold the reload');
  assert(text(byTest('preset-mode-help')).includes('#12'), 'per-spool names explained: ' + text(byTest('preset-mode-help')));
  await click(q('#tune-on'));
  await until(() => byTest('tune-base'), 'tuning fields');
  await pick(byTest('tune-base'), 'Generic PLA Silk');
  assert(!qa('.oui-select-overlay [role=option]').length, 'closed');
  await type(q('#tune-filament_flow_ratio'), '0.95');
  await type(q('#tune-pressure_advance'), '0.035');
  await type(q('#tune-fan_max_speed'), '80');
  q('#tune-fan_max_speed').blur(); await settle();
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.26', view: 'settings'});
  await click(byTest('save'));
  eq(lastOf('save').presets, {per_spool: true, tuning: true, materials: {PLA: {parent: 'Generic PLA Silk', filament_flow_ratio: 0.95,
    pressure_advance: 0.035, fan_max_speed: 80}}}, 'saved');
  // The material field shows the tuned one's label: leaving it keeps PLA, not a new material named after the label (r5).
  const mat = q('#tune-mat');
  mat.focus(); await settle(); mat.blur(); await settle();
  eq(q('#tune-filament_flow_ratio').value, '0,95', 'PLA still shown with its values after a blur of ' + mat.value);
  await click(byTest('save'));
  eq(Object.keys(lastOf('save').presets.materials), ['PLA'], 'no material named after the label');
`, { lang: 'de' });

test('settings: G-code from Spoolman is off by default, says it runs on the printer, and is saved when turned on (GitHub #202)', `
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {},
    presets: {per_spool: false, tuning: false, materials: {}}, parents: []});
  await until(() => q('#gcode-on'), 'the G-code toggle');
  assert(!q('#gcode-on').checked, 'off by default');
  assert(text(q('#gcode-help')).includes('runs on your printer'), 'the help names the risk: ' + text(q('#gcode-help')));
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.26', view: 'settings'});
  await click(q('#gcode-on'));
  await click(byTest('save'));
  eq(lastOf('save').presets.gcode, true, 'turned on, saved on');
  eq(lastOf('save').confirm_gcode, true, 'the user turned it on for this address');
`);
test('settings: More calibration fields is off by default, says what stays on the Spoolman server and what turning it off does, and is saved', `
  const show = presets => post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {},
    presets: {per_spool: false, tuning: false, materials: {}, ...presets}, parents: []});
  await show({});
  await until(() => q('#cal-fields-on'), 'the calibration fields toggle');
  assert(!q('#cal-fields-on').checked && !q('#cal-fields-on').disabled, 'off by default, can be turned on');
  const help = text(q('#cal-fields-help'));
  for (const said of ['Off by default', 'Static pressure advance for bridges', 'Adaptive pressure advance (true or false)',
                      'stay on that server for everyone', 'no fields are added', 'Fields already there and their values stay',
                      'still go into the presets', 'always added', 'for this Spoolman address only', 'turn it on for the new server'])
    assert(help.includes(said), 'the help says ' + said + ': ' + help);
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.27.1', view: 'settings'});
  await click(q('#cal-fields-on'));
  await click(byTest('save'));
  eq(lastOf('save').presets.calibration_fields, true, 'turned on, saved on');
  eq(lastOf('save').confirm_calibration_fields, true, 'the user turned it on for this address');
  await show({calibration_fields: true, calibration_fields_origin: 'http://spoolman:7912'});   // the plugin shows Settings again with what it saved
  await until(() => q('#cal-fields-on')?.checked, 'saved on, shown on');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.27.1', view: 'settings'});
  await click(q('#cal-fields-on'));
  await click(byTest('save'));
  eq(lastOf('save').presets.calibration_fields, false, 'turned off, saved off');
  eq(lastOf('save').confirm_calibration_fields, false, 'nothing to confirm when off');
  await show({calibration_fields: false});
  await until(() => q('#cal-fields-on') && !q('#cal-fields-on').checked, 'saved off, shown off');
  await click(q('label[for="src-bambu"]'));
  assert(q('#cal-fields-on').disabled, 'no Spoolman to add fields to with Bambu Cloud');
`);
test('settings: More calibration fields is for one Spoolman server: a new address needs it turned on again, before and after saving', `
  const a = 'https://a.example', b = 'https://b.example';
  // What the plugin shows: on only for the server it was turned on for (presets_settings).
  const show = (url, on, origin) => post({type: 'show_view', view: 'settings', url, source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {},
    presets: {per_spool: false, tuning: false, materials: {}, ofd: false, gcode: false, gcode_origin: '', calibration_fields: on, calibration_fields_origin: origin}, parents: []});
  await show(a, true, a);
  await until(() => q('#cal-fields-on')?.checked, 'A already has it on');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: a, version: '0.27.1', view: 'settings'});
  await click(q('#tune-on'));   // another change on the same address
  await click(byTest('save'));
  assert(lastOf('save').presets.calibration_fields && !lastOf('save').confirm_calibration_fields, 'saved again for A: kept, no new consent');
  await show(a, true, a);
  await until(() => q('#cal-fields-on')?.checked && !q('#tune-on').checked, 'A reloaded: still on');
  q('#url').value += '/';
  q('#url').dispatchEvent(new Event('input', {bubbles: true})); await settle();
  assert(q('#cal-fields-on').checked, 'a trailing slash keeps the saved address');
  await type(q('#url'), b);
  assert(!q('#cal-fields-on').checked && !q('#cal-fields-on').disabled, 'B: off, can be turned on');
  await click(byTest('test'));
  await post({type: 'test_result', source: 'spoolman', ok: true, url: b, view: 'settings'});
  await click(byTest('save'));
  assert(!lastOf('save').presets.calibration_fields && !lastOf('save').confirm_calibration_fields, 'a connection test is no consent');
  await show(b, false, a);   // saved for B: the plugin shows it off there
  await until(() => !q('#cal-fields-on')?.checked && q('#url').value === b, 'B after saving and reloading: off');
  await post({type: 'test_result', source: 'spoolman', ok: true, url: b, view: 'settings'});
  await click(q('#cal-fields-on'));
  await click(byTest('save'));
  assert(lastOf('save').presets.calibration_fields && lastOf('save').confirm_calibration_fields, 'turned on for B');
  await show(b, true, b);
  await until(() => q('#cal-fields-on')?.checked, 'B after saving and reloading: on');
  await type(q('#url'), a);
  assert(!q('#cal-fields-on').checked, 'back to A: the consent for B is not one for A');
  await type(q('#url'), '');
  assert(q('#cal-fields-on').disabled, 'no address, nothing to turn it on for');
  await show(b, true, b);
  await until(() => q('#cal-fields-on')?.checked, 'shown on again');
  await click(q('label[for="src-bambu"]'));
  assert(!q('#cal-fields-on').checked && q('#cal-fields-on').disabled, 'Bambu Cloud: no Spoolman to add fields to');
`);
test('settings: changing the source drops G-code consent until explicitly granted for that address', `
  const a = 'https://a.example', b = 'https://b.example';
  const show = () => post({type: 'show_view', view: 'settings', url: a, source: 'spoolman', low_stock: 100,
    presets: {per_spool: false, tuning: false, materials: {}, ofd: false, gcode: true, gcode_origin: a},
    display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await show();
  await until(() => q('#gcode-on')?.checked, 'A already has consent');
  q('#url').value += '/';
  q('#url').dispatchEvent(new Event('input', {bubbles: true})); await settle();
  assert(q('#gcode-on').checked, 'trailing slash keeps the saved address');
  await type(q('#url'), b);
  assert(!q('#gcode-on').checked, 'B has no consent');
  await click(byTest('test'));
  await post({type: 'test_result', source: 'spoolman', ok: true, url: b, view: 'settings'});
  await click(byTest('save'));
  assert(!lastOf('save').presets.gcode && !lastOf('save').confirm_gcode, 'connection test did not give consent');
  await post({type: 'settings_error', view: 'settings'});
  await click(q('#gcode-on'));
  await click(byTest('save'));
  assert(lastOf('save').presets.gcode && lastOf('save').confirm_gcode, 'explicit consent after save failure and retry');
  await type(q('#url'), a);
  assert(!q('#gcode-on').checked, 'switching back does not transplant consent');
  await show();
  await click(q('label[for="src-bambu"]'));
  assert(!q('#gcode-on').checked && q('#gcode-on').disabled, 'Bambu does not use Spoolman G-code');
`);

test('settings: the Open Filament Database consent is shown, not a toggle, with Revoke; nothing about its kept list, and nothing asked of it', `
  const show = ofd => post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {},
    presets: {per_spool: false, tuning: false, materials: {}, ofd}, parents: []});
  await show(false);
  await until(() => byTest('ofd-consent'), 'the OFD row');
  assert(text(byTest('ofd-consent')).startsWith('Community presets (Open Filament Database)Not asked yet'), 'no consent: said so: ' + text(byTest('ofd-consent')));
  assert(!byTest('ofd-revoke'), 'nothing to revoke');
  assert(!q('#ofd-on') && !q('input', byTest('ofd-consent')), 'no toggle: consent is given in Add Spool');
  await show(true);
  await until(() => text(byTest('ofd-consent')).includes('Allowed'), 'consent shown (also the old toggle left on): ' + text(byTest('ofd-consent')));
  assert(text(byTest('ofd-help')).includes('MIT') && text(byTest('ofd-help')).includes('Find a community preset'), 'the source, its licence and where it is asked, behind the (i)');
  // What the plugin keeps of the list is its own business: no date, no count, no Read again.
  await post({type: 'ofd_state', on: true, fetched: 1795371399, version: '2026.11.22', count: 2133, stale: true, error: 'timed out', view: 'settings'});
  const page = text(q('#s-presets'));
  for (const leak of ['2133', 'List of', 'Read again', 'timed out', '2026.11.22']) assert(!page.includes(leak), 'no cache internals: ' + leak);
  assert(!byTest('ofd-refresh') && !byTest('ofd-state'), 'and no control over the kept list');
  await click(byTest('ofd-revoke'));
  eq(lastOf('ofd'), {type: 'ofd', revoke: true, view: 'settings'}, 'Revoke tells the plugin');
  await until(() => !byTest('ofd-revoke') && text(byTest('ofd-consent')).includes('Not asked yet'), 'revoked at once');
  eq(sent().filter(m => m.type === 'ofd').length, 1, 'Settings asks nothing else of the Open Filament Database');
`);
test('editor: Edit Spool never looks up the Open Filament Database; an OFD pick still shows', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await click(q('[data-edit="1"]'));
  const base = {target: 'Snapmaker U1 (0.4 nozzle)', label: 'Snapmaker U1', name: 'Polymaker Dual Panchroma Matte PLA (OFD)', source: 'ofd', score: null, reasons: [], confident: true,
    candidates: [{name: 'Generic PLA @U1', score: 10, reasons: [['material', 'PLA']]}]};
  await post({...editorData(RAW1), editor: {...editorData(RAW1).editor, preset_match: [base], ofd_consent: true}});
  await until(() => byTest('editor-match'), 'the row');
  await edTab('presets');
  eq(vis(byTest('editor-match')), 'Snapmaker U1 Polymaker Dual Panchroma Matte PLA (OFD) Change', 'a preset picked from OFD shows by its name, with no tag');
  assert(!byTest('editor-ofd') && !byTest('ofd-lookup'), 'no lookup when editing');
  await click(q('.oui-match-change', byTest('editor-match')));
  await until(() => qa('.oui-match-option', byTest('editor-match')).length === 2, 'Automatic and the OrcaSlicer candidate');
  assert(!qa('.oui-match-option', byTest('editor-match')).some(b => text(b).includes('OFD')), 'no OFD proposals');
  assert(!sent().some(m => m.action === 'ofd_suggest'), 'nothing asked of OFD');
`);
test('editor: Add Spool looks up the Open Filament Database only after the click; the pick goes with the create; with consent it looks up by itself', `
  await spools(SPOOLS);
  await click(byTest('add-spool'));
  await loaded();
  await click(byTest('editor-next'));
  await pickFilament('Acme · Black · PLA');
  await click(byTest('editor-next'));
  await until(() => byTest('ofd-lookup'), 'the lookup button');
  eq([text(q('.oui-formrow-label', byTest('editor-ofd'))), text(byTest('ofd-lookup'))], ['Starting preset', 'Find a community preset'], 'named for what it gives, with no acronym');
  assert(text(byTest('editor-ofd')).includes('only when you click') && text(byTest('editor-ofd')).includes('Spooler chooses automatically'), 'it says the database is asked only on a click, and what happens otherwise: ' + text(byTest('editor-ofd')));
  assert(text(byTest('ofd-credit')).includes('MIT'), 'the credit behind the (i)');
  assert(!sent().some(m => m.action === 'ofd_suggest'), 'nothing asked before the click');
  await click(byTest('ofd-lookup'));
  const ask = lastOf('spool_action');
  eq([ask.action, ask.vendor, ask.material, ask.name, ask.consent, ask.key], ['ofd_suggest', 'Acme', 'PLA', 'Black', true, 'acme|pla'], 'the lookup carries the consent');
  assert(byTest('ofd-lookup').disabled && text(byTest('editor-ofd')).includes('Looking up'), 'busy: the button turns, and says so to a screen reader');
  const ofd = [{id: 'ee9f', name: 'Acme Matte PLA (OFD)', score: 58, reasons: [['material', 'PLA'], ['vendor', 'Acme']], source: 'ofd'},
    {id: 'aa01', name: 'Acme PLA (OFD)', score: 50, reasons: [['material', 'PLA']], source: 'ofd'}];
  await post({type: 'action_result', action: 'ofd_suggest', ok: true, text: '', consent: true, key: 'acme|pla', ofd, ofd_error: '', ref: editorRef()});
  await until(() => q('.oui-match-change', byTest('editor-ofd')), 'the proposals');
  assert(text(byTest('editor-ofd')).includes('Spooler chooses automatically'), 'nothing picked by itself');
  await click(q('.oui-match-change', byTest('editor-ofd')));
  eq(qa('.oui-match-option', byTest('editor-ofd')).map(text), ['Acme Matte PLA (OFD)', 'Acme PLA (OFD)'], 'a plain list of names');
  for (const leak of ['Score', 'untuned', 'material PLA', 'manufacturer Acme', 'puts its values']) assert(!text(byTest('editor-ofd')).includes(leak), 'no score, reasons or source sentence: ' + leak);
  await click(qa('.oui-match-option', byTest('editor-ofd')).find(b => text(b).includes('Acme Matte PLA')));
  assert(text(byTest('editor-ofd')).includes('Acme Matte PLA (OFD)') && !text(byTest('editor-ofd')).includes('Spooler chooses automatically'), 'the pick shows');
  await click(byTest('editor-save'));
  eq([lastOf('spool_action').action, lastOf('spool_action').filament_id, lastOf('spool_action').ofd], ['create', 5, 'ee9f'], 'the create carries the OFD id');
  await post({type: 'action_result', request: writeRequest('create'), action: 'create', ok: true, text: 'Added spool #44.', ref: editorRef()});
  await until(() => !dialogOpen(), 'the editor closes');
  // Consent given: the next Add Spool looks up as soon as the spool step opens, without a click.
  const before = sentOf('spool_action').filter(m => m.action === 'ofd_suggest').length;
  await click(byTest('add-spool'));
  await post({...editorData(null), editor: {...editorData(null).editor, ofd_consent: true}});
  await until(() => dialogEl() && !/enter|leave/.test(dialogEl().className), 'editor open');
  await click(byTest('editor-next'));
  await pickFilament('Acme · Blue · PETG');
  await click(byTest('editor-next'));
  await until(() => sentOf('spool_action').filter(m => m.action === 'ofd_suggest').length === before + 1, 'looked up by itself');
  eq([lastOf('spool_action').material, 'consent' in lastOf('spool_action')], ['PETG', false], 'for the new material, no consent asked again');
  await post({type: 'action_result', action: 'ofd_suggest', ok: true, text: '', consent: true, key: 'acme|petg', ofd: [], ofd_error: '', ref: editorRef()});
  await until(() => byTest('ofd-none'), 'none found');
  eq(text(byTest('ofd-none')), 'No community preset for Acme PETG.', 'says for what');
  // A lookup that failed says so in words, and can be tried again at once.
  await click(byTest('editor-back')); await pickFilament('Acme · Black · PLA'); await click(byTest('editor-next'));
  await until(() => lastOf('spool_action').action === 'ofd_suggest' && lastOf('spool_action').material === 'PLA', 'looked up for the other material');
  await post({type: 'action_result', action: 'ofd_suggest', ok: true, text: '', consent: true, key: 'acme|pla', ofd: [], ofd_error: 'HTTPSConnectionPool(host=api.openfilamentdatabase.org, port=443): Max retries exceeded', ref: editorRef()});
  await until(() => byTest('ofd-none'), 'the failure');
  eq(text(byTest('ofd-none')), 'Couldn’t reach the Open Filament Database.', 'in words, without the error of the system');
  eq(text(byTest('ofd-lookup')), 'Try again', 'with a way to try again');
  await click(byTest('ofd-lookup'));
  eq([lastOf('spool_action').action, lastOf('spool_action').retry], ['ofd_suggest', true], 'which asks now');
  await post({type: 'action_result', action: 'ofd_suggest', ok: true, text: '', consent: true, key: 'acme|pla', ofd: [], ofd_error: '', ref: editorRef()});
  await until(() => text(byTest('ofd-none')).includes('No community preset'), 'answered');
  await click(byTest('editor-save'));
  assert(!('ofd' in lastOf('spool_action')), 'nothing picked: no OFD id');
`);

// ------------------------------------------------------------------ settings pages (one page per section)
const PAGES = ['s-src', 's-list', 's-printer', 's-dry', 's-presets', 's-general'];
const PAGES_JS = `
const PAGES = ${JSON.stringify(PAGES)};
const link = id => q('.oui-settings-link[data-section="' + id + '"]');
const shown = () => PAGES.filter(id => q('#' + id) && !q('#' + id).hidden);
const onHeading = id => document.activeElement === q('#' + id + ' .oui-panel-title');
const listShown = () => getComputedStyle(q('.oui-settings-nav')).display !== 'none';
const pageShown = () => getComputedStyle(q('.oui-settings-body')).display !== 'none';
`;
test('settings pages: list beside one page; a page opens with focus on its heading and is remembered', PAGES_JS + `
  await until(() => link('s-src'));
  eq(qa('.oui-settings-link').map(e => [e.dataset.section, text(e)]), [['s-src', 'Source'], ['s-list', 'Spool list'], ['s-printer', 'Printer'], ['s-dry', 'Drying reminders'], ['s-presets', 'Presets'], ['s-general', 'General']], 'six pages');
  eq(PAGES.map(id => qa('.oui-formsection', q('#' + id)).map(e => e.id).filter(Boolean)), [['s-source', 's-req'], ['s-weights', 's-layout', 's-display', 's-reorder'], ['s-printer-panel', 's-check'], [], [], ['s-stats', 's-lang', 's-about']],
    'each holds its related sections (Drying and Presets are one section each)');
  eq(shown(), ['s-src'], 'only the first page');
  assert(listShown() && pageShown() && !byTest('settings-back').getClientRects().length, 'wide: list and page side by side, no Back');
  await click(link('s-dry'));
  eq(shown(), ['s-dry'], 'only Drying');
  assert(onHeading('s-dry'), 'focus on the page heading');
  eq(link('s-dry').getAttribute('aria-selected'), 'true', 'selected in the list');
  assert(Object.entries(localStorage).some(([k, v]) => k.startsWith('oui-settings:') && v === 's-dry'), 'last page stored');
  link('s-dry').focus(); await press('ArrowDown'); await settle();
  eq([shown(), document.activeElement.dataset.section], [['s-presets'], 's-presets'], 'arrow keys move along the list');
  assert(q('#s-about') && text(q('#s-about')).includes('Plugin version'), 'version and updates on About');
  assert(!text(q('#s-lang')).includes('Plugin version'), 'Language holds the language only');
  assert(!byTest('log-path') && !text(q('#s-about')).includes('/tmp/spooler.log'), 'the path of the log is not a line of the page');
  await click(byTest('show-log'));
  eq(text(byTest('log-path')), '/tmp/spooler.log', 'it is shown when asked for');
  await click(byTest('feedback'));
  eq(lastOf('feedback').type, 'feedback', 'Send feedback is a labelled button on About');
  assert(!q('.oui-appbar [aria-label="Send feedback or report a bug"]'), 'and no unlabelled icon in the bar');
`, { mode: 'settings' });
test('settings pages: narrow shows the list, then one page with Back', PAGES_JS + `
  await until(() => link('s-src'));
  assert(listShown() && !pageShown(), 'narrow: the list first');
  await click(link('s-list'));
  assert(!listShown() && pageShown(), 'then the page alone');
  eq(shown(), ['s-list'], 'Spool list only');
  assert(onHeading('s-list'), 'focus on its heading');
  assert(byTest('settings-back').getClientRects().length, 'Back shown');
  await click(byTest('settings-back'));
  await settle();
  assert(listShown() && !pageShown(), 'Back returns to the list');
  eq(document.activeElement, link('s-list'), 'focus back on the page it came from');
  assert(byTest('save'), 'save bar stays');
`, { mode: 'settings', width: 600 });
test('settings pages: the last page opens again', PAGES_JS + `
  await until(() => link('s-src'));
  eq(shown(), ['s-general'], 'remembered page');
`, { mode: 'settings', lastPage: 's-general' });
test('settings pages: a page named by the window boot opens first', PAGES_JS + `
  await until(() => link('s-src'));
  await until(() => shown()[0] === 's-printer', 'Printer opened');
  assert(onHeading('s-printer'), 'heading focused');
`, { mode: 'settings', page: 's-printer', lastPage: 's-general' });
test('settings pages: Open Settings from the list opens the source page', PAGES_JS + `
  await post({type: 'spools', ok: false, error: 'No Spoolman URL', error_code: 'no_url'});
  await click(btn('Open Settings', byTest('empty-no-url')));
  eq(lastOf('settings'), {type: 'settings', page: 's-src'}, 'asked for the source page');
  await post({type: 'show_view', view: 'settings', url: '', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await until(() => shown()[0] === 's-src', 'source page shown');
  assert(onHeading('s-src'), 'heading focused');
  await post({type: 'show_view', view: 'main'});
  await click(byTest('settings-btn'));
  eq(lastOf('settings'), {type: 'settings'}, 'the Settings tab names no page');
`, { lastPage: 's-dry' });
test('settings pages: a failed test marks the source page in the list', PAGES_JS + `
  await until(() => link('s-src'));
  await click(link('s-general'));
  await post({type: 'test_result', source: 'spoolman', ok: false, url: 'http://spoolman:7912', error: 'connection refused', view: 'settings'});
  eq(shown(), ['s-general'], 'stays on the page shown');
  eq(link('s-src').dataset.state, 'error', 'source flagged');
  assert(link('s-src').querySelector('.oui-settings-flag'), 'with the flag icon');
  assert((link('s-src').getAttribute('aria-label') || '').includes('has a value to fix'), 'and in its name');
`, { mode: 'settings' });
test('2000 spools: the slot picker draws one swatch per colour and a colour\'s dialog its spools; the usage spool list draws only the rows in view; every spool is reached', `
  const N = 2000, HUES = ['111111', 'eeeeee', 'c12e1f', 'e8742a', 'f2c94c', '3fa34d', '2850a8', '6b3fa0', 'd94f8c', '8a5a2b', '00a0a0', '7f7f7f', 'ff99cc', '0b3d2e', 'b0c4de'];
  const BIG = Array.from({length: N}, (_, k) => ({id: k + 1, remaining_weight: (k * 37) % 1000, initial_weight: 1000,
    filament: {id: k + 1, name: 'Spool ' + String(k + 1).padStart(4, '0'), material: k % 3 ? 'PLA' : 'PETG', color_hex: HUES[k % HUES.length], vendor: {name: 'Acme'}}}));
  const usage = {enabled: true, mode: 'ask', prints: [{id: 'a', name: 'Benchy', printer: 'X1', result: 'finished', time: Date.now() / 1000, state: 'pending',
    rows: [{slot: 1, grams: 12.3, label: '', spool: null, material: 'PLA'}]}]};
  await spools(BIG, {usage, printers: [{id: 'p1', name: 'P', units: [{kind: 'ams', slots: [null, null, null, null]}]}]});
  await tab('printer');
  let t0 = performance.now();
  q('[data-focus-key="assign:p1:0:2"]').focus(); await press('Enter');
  await until(() => qa('[data-colour]').length, 'the picker opens');
  const opened = performance.now() - t0, picker = q('[data-test="picker"]');
  eq(qa('[data-colour]', picker).length, HUES.length, 'one swatch per colour, not one row per spool');
  assert(!q('.oui-spool', picker), 'no spool drawing in the picker');
  assert(picker.querySelectorAll('*').length < 150, 'a small picker: ' + picker.querySelectorAll('*').length + ' elements');
  assert(opened < 750, 'the picker opens at once: ' + Math.round(opened) + ' ms');
  t0 = performance.now();
  await click(qa('[data-colour]', picker).find(b => b.dataset.colour === '#c12e1f'));
  await until(() => qa('.oui-spick-list [data-spool]').length, 'the colour\\'s dialog');
  const rows = qa('.oui-spick-list [data-spool]');
  eq(rows.length, BIG.filter(s => s.filament.color_hex === 'c12e1f').length, 'the dialog lists that colour\\'s spools only');
  const grams = rows.map(r => BIG[Number(r.dataset.spool) - 1].remaining_weight);
  eq(grams, [...grams].sort((x, y) => y - x), 'fullest first');
  assert(performance.now() - t0 < 750, 'the dialog opens at once: ' + Math.round(performance.now() - t0) + ' ms');
  await press('Escape');
  await until(() => !q('.oui-spick-list'), 'Escape closes the dialog');
  const i = q('[data-spick="search"]'); i.value = '#1999'; i.dispatchEvent(new Event('input', {bubbles: true})); await settle();
  eq(qa('[data-colour]', picker).length, 1, 'search reaches a spool far down the list');
  await click(q('[data-colour]', picker));
  eq(lastOf('printers').printers[0].units[0].slots[2], '1999', 'its colour holds only it: picked at once');
  await settle();
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  t0 = performance.now();
  q('[data-run="a"] .us-sel').click();
  await until(() => qa('.oui-select-overlay [role=option]').length, 'the usage list opens');
  assert(qa('.oui-select-overlay [role=option]').length < 60, 'usage list: only the rows in view are drawn: ' + qa('.oui-select-overlay [role=option]').length);
  assert(performance.now() - t0 < 750, 'the usage list opens at once');
  await type(q('.oui-select-overlay .oui-list-filter input'), 'Spool 1999 '); await settle();
  const found = qa('.oui-select-overlay [role=option]').map(text);
  assert(found.length === 1 && found[0].startsWith('Acme · Spool 1999 · ') && !found[0].includes('#'), 'every spool can be found, not only the first 300: ' + found);
  await press('Escape'); await settle();
`);
test('2000 spools: the inventory draws only the rows in view, a refresh redraws little, and every spool stays reachable', `
  const N = 2000;
  const mk = w => Array.from({length: N}, (_, k) => ({id: k + 1, remaining_weight: k === 5 ? w : 400 + (k % 500), initial_weight: 1000, location: 'Shelf ' + (k % 9),
    filament: {id: k + 1, name: 'Spool ' + String(k + 1).padStart(4, '0'), material: k % 3 ? 'PLA' : 'PETG', color_hex: ['336699', 'cc0000', '22aa44'][k % 3], vendor: {name: 'Acme'}}}));
  await spools(mk(400)); await settle();
  const drawn = () => qa('[data-spool]').length;
  assert(drawn() > 0 && drawn() < 200, 'table: only the rows near the view are drawn, not all ' + N + ': ' + drawn());
  let t0 = performance.now(); await spools(mk(400)); await settle();
  const same = performance.now() - t0;
  t0 = performance.now(); await spools(mk(123)); await settle();
  const changed = performance.now() - t0;
  assert(drawn() < 200, 'a refresh does not draw every row: ' + drawn());
  assert(same < 1000 && changed < 1000, 'refreshes are quick: same ' + Math.round(same) + ' ms, changed ' + Math.round(changed) + ' ms');
  // The end of the list scrolls into view and its rows are drawn; the scroll height holds every row.
  const box = q('.sp-scroll');
  assert(!box.hasAttribute('aria-live') && q('[data-test="count"]').getAttribute('aria-live') === 'polite', 'only the count line is live, not the whole list (SPL-079)');
  assert(box.scrollHeight > 20 * box.clientHeight, 'the scroll height stands for every row: ' + box.scrollHeight);
  box.scrollTop = box.scrollHeight; await settle(); await sleep(100); await settle();
  const ends = qa('[data-spool]').map(e => Number(e.dataset.spool));
  assert(ends.length < 200 && ends.some(id => id > N - 40), 'scrolled to the end, the last spools are drawn: ' + ends.slice(-3));
  await click(q('[data-spool="' + Math.max(...ends) + '"]'));
  assert(q('#sp-detail') && text(q('#sp-detail')).includes('Spool'), 'a far row opens its detail');
  box.scrollTop = 0; await settle(); await sleep(100); await settle();
  assert(q('[data-spool="1"]') || q('[data-spool]'), 'back at the top, its rows are drawn again');
  await click(byTest('view-cards')); await settle();
  assert(drawn() > 0 && drawn() < 200, 'cards: only the cards near the view are drawn: ' + drawn());
  t0 = performance.now(); await spools(mk(321)); await settle();
  assert(performance.now() - t0 < 1000 && drawn() < 200, 'cards: a refresh is quick and draws little');
  const i = q('[data-test="search"]'); i.value = '#1999'; i.dispatchEvent(new Event('input', {bubbles: true}));
  await until(() => qa('[data-spool]').length === 1, 'with this many spools the list waits for a pause in the typing, then filters once');
  eq(qa('[data-spool]').map(e => e.dataset.spool), ['1999'], 'search reaches a spool far down');
  await click(byTest('view-table'));
`);
// ------------------------------------------------------------------ review round 1 (2026-12-09)
test('review r1: an undone row is never booked again; the mode waits while a booking runs; an older print still owed stays listed', `
  const now = Date.now() / 1000;
  const done = i => ({id: 'd' + i, name: 'Done ' + i, printer: 'X1', result: 'finished', time: now - i, state: 'booked', rows: [{slot: 1, grams: 5, label: 'Acme Black', spool: 1, state: 'booked'}]});
  const usage = {enabled: true, mode: 'ask', prints: [
    {id: 'a', name: 'Benchy', printer: 'X1', result: 'finished', time: now, state: 'pending', rows: [
      {slot: 1, grams: 10, label: 'Acme Black', spool: 1, material: 'PLA', state: 'undone'}, {slot: 2, grams: 4, label: 'Acme Black', spool: 2, material: 'PLA', state: 'open'}]},
    done(1), done(2), done(3), done(4),
    {id: 'old', name: 'Owed', printer: 'X1', result: 'finished', time: now - 99, state: 'pending', rows: [{slot: 1, grams: 3, label: 'Acme Black', spool: 1, material: 'PLA', state: 'open'}]}]};
  await spools(SPOOLS, {usage});
  await tab('printer');
  if (!q('#us-list')) await click(q('.us-toggle summary'));
  assert(q('[data-run="old"]'), 'the sixth print, still owed, is listed');
  assert(!q('[data-run="a"] [data-slot="1"] .us-g') && q('[data-run="a"] [data-slot="2"] .us-g'), 'only the open row takes grams');
  await click(q('[data-run="a"] [data-usage="book"]'));
  eq(lastOf('usage_book').rows, [{slot: 2, grams: 4}], 'only the open row is sent');
  assert(byTest('usage-mode').classList.contains('oui-disabled'), 'the mode waits while the booking runs');
  await post({type: 'usage', usage});
  assert(!byTest('usage-mode').classList.contains('oui-disabled'), 'answered: the mode can change again');
`);
test('review r1: spool actions one at a time while Spoolman answers; a confirmed archive never goes to another spool', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await weightForm(1, 'Grams used');
  await type(q('#sc-in-1'), '50');
  await click(q('[data-detail="1"] [data-act="sp-go"]'));
  eq(sentOf('spool_action').filter(m => m.action === 'use').length, 1, 'sent once');
  assert(q('[data-detail="1"] [data-act="sp-go"]').disabled && q('#sc-in-1').value === '50', 'the form waits for the answer with what was typed (SPL-074)');
  await post({type: 'action_result', request: writeRequest('use'), action: 'use', ok: true, text: 'Used 50 g.'});
  assert(byTest('spool-actions') && !byTest('spool-actions').disabled, 'answered: the form closes and the actions are back');
  await more(1, 'Archive');
  await until(dialogOpen, 'archive asks');
  await spools([SPOOLS[1]], {display: {...DEFAULTS, group_same: false}});   // archived in Spoolman meanwhile
  await yes();
  eq(sentOf('spool_action').filter(m => m.action === 'archive' && m.id !== 1), [], 'never archives the spool shown since');
`);
test('a refused card action keeps the form and its text; Open in Spoolman holds nothing (SPL-074, SPL-123)', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(btn('Note', panel(1)));
  await type(q('#sc-in-1'), 'Dry before use');
  await click(q('[data-detail="1"] [data-act="sp-go"]'));
  await post({type: 'action_result', request: writeRequest('comment'), action: 'comment', ok: false, text: 'Spoolman could not be reached.'});
  eq(q('#sc-in-1') && q('#sc-in-1').value, 'Dry before use', 'still open with the note, to send again');
  assert(!q('[data-detail="1"] [data-act="sp-go"]').disabled, 'and Save works again');
  await click(q('[data-detail="1"] [data-act="sp-go"]'));
  eq(sentOf('spool_action').filter(m => m.action === 'comment').length, 2, 'sent again as typed');
  await post({type: 'action_result', request: writeRequest('comment'), action: 'comment', ok: true, text: 'Note saved.'});
  await click(q('[aria-label="Open in Spoolman"]', panel(1)));
  eq(lastOf('spool_action').action, 'open', 'asked to open');
  const reads = sentOf('refresh').length;
  assert(byTest('spool-actions') && !byTest('spool-actions').disabled, 'no wait: the other actions stay on');
  await post({type: 'action_result', action: 'open', ok: true, text: 'Opened spool in Spoolman.'});
  eq(sentOf('refresh').length, reads, 'nothing changed in Spoolman: no refresh');
`);
test('review r1: with Bambu Cloud saved, picking Spoolman asks for a Test instead of staying on Checking', `
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'bambu', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {}});
  await post({type: 'test_result', source: 'bambu', ok: true, account: 'me', view: 'settings'});
  await click(q('#src-spoolman'));
  eq(text(byTest('conn-status')), 'Press Test to check the connection before saving.', 'waits for a Test');
`, { mode: 'settings' });
test('review r1: a number typed in Low stock counts before the field is left; the cost sample in the page language', `
  await spools([{...SPOOLS[0], remaining_weight: 50}, {...SPOOLS[1], remaining_weight: 200}]);
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {on: true, cur: 'spoolman'}, cur_code: 'EUR'});
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22', view: 'settings'});
  assert(byTest('save').disabled, 'nothing changed yet');
  await type(q('#low-stock'), '250');
  assert(document.activeElement === q('#low-stock'), 'still in the field');
  assert(!byTest('save').disabled, 'typed: Save is on');
  assert(text(q('#s-reorder').closest('section')).includes('250'), 'the preview follows: ' + text(q('#s-reorder').closest('section')));
  assert(text(byTest('cost-sample')).includes('24,10'), 'German decimals: ' + text(byTest('cost-sample')));
`, { lang: 'de_DE' });
test('GitHub #233: Edit spool shows the editor\'s currency (SEK), and no made-up EUR while none is known', `
  const unit = () => q('#se-price').value + '|' + (q('#se-price').placeholder || '');
  const withCur = (code, ref) => { const d = editorData({...RAW1, price: 249}, ref); return {...d, editor: {...d.editor, cur_code: code}}; };
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await click(q('[data-edit="1"]'));
  await post(withCur('SEK'));
  await until(() => q('#se-price'), 'editor open');
  await until(() => unit().includes('SEK'), 'SEK on the price: ' + unit());
  assert(!unit().includes('EUR'), 'never EUR: ' + unit());
  await click(byTest('editor-cancel'));
  await until(() => !dialogOpen(), 'closed');
  await click(q('[data-edit="1"]'));
  await post(withCur(''));
  await until(() => q('#se-price'), 'editor open again');
  await settle();
  assert(!/EUR|SEK|GBP|€/.test(unit()), 'no unit while the currency is unknown: ' + unit());
`, { settings: { cur_code: '' } });
test('GitHub #233: a spool detail\'s currency is the editor\'s unit when the editor brings none', `
  const unit = () => q('#se-price').value + '|' + (q('#se-price').placeholder || '');
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await post({...lastOf('spool_detail'), detail: {id: 1, code: 'SEK', sign: 'SEK ', grams: 80, cost: 2.5, rate: null, weeks: null, prints: []}});
  await click(q('[data-edit="1"]'));
  await post(editorData({...RAW1, price: 249}));
  await until(() => q('#se-price'), 'editor open');
  await until(() => unit().includes('SEK'), 'SEK from the detail: ' + unit());
  assert(!unit().includes('EUR'), 'never EUR: ' + unit());
`, { settings: { cur_code: '' } });
test('GitHub #233: Settings says From Spoolman until the currency is read, then shows it from the test without unsaved changes', `
  await post({type: 'show_view', view: 'settings', url: 'http://spoolman:7912', source: 'spoolman', low_stock: 100, display: DEFAULTS, drying: {}, progress: {}, stats: {on: true, cur: 'spoolman'}, cur_code: ''});
  const group = () => text(q('[role="radiogroup"][aria-label="Show filament costs in:"]'));
  await until(() => group().includes('From Spoolman'), 'currency choices: ' + group());
  assert(!group().includes('()') && !group().includes('From Spoolman (EUR)'), 'no empty or made-up code: ' + group());
  assert(!/€|EUR/.test(text(byTest('cost-sample'))), 'no made-up sign: ' + text(byTest('cost-sample')));
  await post({type: 'test_result', source: 'spoolman', ok: true, url: 'http://spoolman:7912', version: '0.22', cur_code: 'SEK', view: 'settings'});
  await until(() => group().includes('From Spoolman (SEK)'), 'the read code: ' + group());
  assert(text(byTest('cost-sample')).includes('SEK 24.10'), 'sample in SEK: ' + text(byTest('cost-sample')));
  assert(byTest('save').disabled, 'the read currency is not an unsaved change');
`, { settings: { cur_code: '' } });
test('review r1: less than a week left, in Russian, takes its own wording', `
  await spools(SPOOLS, {display: {...DEFAULTS, group_same: false}});
  await open(1);
  await post({...lastOf('spool_detail'), detail: {id: 1, sign: '£', grams: 80, cost: 2.5, rate: 900, weeks: 0.4, prints: []}});
  const d = text(panel(1));
  assert(d.includes('< 1 нед.') && !d.includes('< 1 неделя'), 'genitive: ' + d);
`, { lang: 'ru_RU' });
test('review r1: a live message without offers keeps the RFID offer shown', RFID_PRELUDE + `
  await offered();
  await post({type: 'live', live: {links: {p1: 'live'}, printers: [X1]}});
  await settle();
  assert(byTest('rfid'), 'still offered');
`);
test('review r2: a printer whose certificate changed says so and offers Printer replaced - trust new certificate', `
  const ac = {id: 'auto-ac', name: 'Kobra S1', auto: true, kind: 'moonraker', ip: 'http://192.0.2.11', units: [], has_code: true};
  await spools(SPOOLS, {printers: [ac], live_ok: true});
  await tab('printer');
  assert(!byTest('trust-cert'), 'no trust action before the printer is refused');
  await post({type: 'live', live: {links: {[ac.id]: 'cert'}, printers: []}});
  await settle();
  assert(text(q('.pp .oui-status')).includes('certificate changed'), 'the card says why: ' + text(q('.pp .oui-status')));
  assert(text(byTest('trust-cert')).includes('Only if you replaced'), 'the card says when to trust it');
  await click(q('[data-act="trust-cert"]'));
  eq(lastOf('printer_trust'), {type: 'printer_trust', id: ac.id}, 'only the printer goes');
  await post({type: 'live', live: {links: {[ac.id]: 'connecting'}, printers: []}});
  await settle();
  assert(!byTest('trust-cert'), 'gone once the printer is trusted again');
`);
test('review r1: a calibration save answered with nothing to say ends Saving… without an empty toast', `
  const ASK = {name: 'Acme PLA Black @U1', changes: [{key: 'adaptive_pressure_advance_overhangs', old: '0', new: '1'}, {key: 'chamber_temperature', old: '0', new: '40', unit: '°C'}]};
  await spools(SPOOLS, {calibration: [ASK]});
  await until(() => byTest('calibration'), 'prompt shown');
  eq(qa('[data-test=calibration] tbody th').map(text), ['Adaptive pressure advance for overhangs', 'Chamber temperature'], 'named settings');
  await click(byTest('cal-save'));
  await post({type: 'sent', ok: true, text: ''});
  await post({type: 'calibration', asks: []});
  assert(!toasts().includes('Saving calibrated'), 'Saving… ended: ' + toasts());
  assert(liveToasts().every(x => text(x).trim()), 'no empty toast');
`);
// ------------------------------------------------------------------ runner
async function bounded(work, stage, ms = Number(process.env.PAGE_STALL_MS) || 30000) {   // PAGE_STALL_MS: a longer wait on a slow or busy machine
  let timer;
  try {
    return await Promise.race([work, new Promise((_, reject) => {
      timer = setTimeout(() => reject(Object.assign(new Error(`Page runner stalled: ${stage} (${ms}ms)`), { code: 'PAGE_TIMEOUT' })), ms);
    })]);
  } finally { clearTimeout(timer); }
}

// ------------------------------------------------------------------ start-up failure (never a blank grey panel)
test('a page that cannot start shows the error, copies diagnostics and reports it', `
  await until(() => q('#spooler-failed'), 'failure notice', 3000);
  const box = q('#spooler-failed');
  assert(!q('#app > *'), 'nothing mounted');
  assert(text(box).includes('Spooler konnte seine Seite nicht öffnen.'), 'German title: ' + text(box));
  assert(text(box).includes('bridge broke'), 'the error: ' + text(box));
  assert(text(box).includes('/tmp/spooler.log'), 'the log path');
  const report = lastOf('page_error');
  assert(report && report.errors.some(e => e.includes('bridge broke')), 'reported to the plugin: ' + JSON.stringify(__t.sent));
  const button = [...box.querySelectorAll('button')].find(b => text(b) === 'Diagnose kopieren');
  assert(button, 'copy button');
  button.click();
  assert(getSelection().toString().includes('Spooler test (tab)'), 'diagnostics selected for copying');
`, { lang: 'de_DE', unmounted: true, host: "window.orca.onMessage = () => { throw new Error('bridge broke'); };" });
test('a page without the OrcaSlicer bridge says so instead of staying blank', `
  await until(() => q('#spooler-failed'), 'failure notice', 3000);
  assert(text(q('#spooler-failed')).includes('OrcaSlicer bridge missing'), text(q('#spooler-failed')));
`, { unmounted: true, host: 'delete window.orca;' });
test('a page that never starts and reports nothing says so after the wait', `
  await until(() => q('#spooler-failed'), 'failure notice', 3000);
  assert(text(q('#spooler-failed')).includes('Nothing started within'), text(q('#spooler-failed')));
  assert(lastOf('page_error'), 'reported to the plugin');
`, { unmounted: true, host: "window.__spoolerStartMs = 300; const append = Element.prototype.append; "
  + "Element.prototype.append = function (...nodes) { return append.apply(this, nodes.filter(n => !(n.tagName === 'SCRIPT' && n.type === 'module'))); };" });

test('live tray stock: one active spool per id, shared by the card and its confirmations', `
  {
    const blue = { id: 413, location: 'U1 T3', remaining_weight: 111, initial_weight: 1000, filament: { name: 'Blue' } };
    const coral = { ...blue, id: '413', location: 'Box', remaining_weight: 99, filament: { name: 'Coral' } };
    const archived = { ...coral, archived: true };
    const printer = { id: 'u1', name: 'U1', auto: true, managed: true, units: [] };
    const list = (spools, origin = 1) => post({ type: 'spools', ok: true, cached: true, origin, source: 'spoolman', spools });
    const report = (spool, job = null) => post({ type: 'live', live: { links: { u1: 'live' }, printers: [
      { ...printer, link: 'u1', heads: true, bind: 'T', job, units: [{ id: 0, kind: 'ams', trays: [
        { empty: true }, { empty: true }, { slot: 2, name: 'Head', type: 'PETG', remain: 37, spool, linked: 'u1control' }
      ] }] }
    ] } });
    const card = () => qa('.pp .tc')[2];
    const unlink = () => q('[data-act="unbind"]', card());
    const actions = () => sent().filter(m => m.type === 'spool_action');
    async function askBlue() {
      await click(unlink());
      await until(dialogOpen, 'unbind confirmation');
      assert(dialogText().includes('Blue') && !dialogText().includes('Coral'), dialogText());
    }
    async function verifyStale() {
      await until(() => !dialogOpen(), 'the outdated confirmation closes');
      eq(actions(), [], 'an old answer cannot unlink a different spool');
    }
    await post({ type: 'spools', ok: true, origin: 1, source: 'spoolman', printers: [printer], live_ok: true, spools: [blue] });
    await click(q('[data-tab="printer"]'));
    await report('413');
    for (const rows of [[blue, coral], [coral, blue], [archived], []]) {
      await list(rows);
      assert(text(card()).includes('Head') && text(q('[data-source="printer"]', card())).includes('37%'), 'printer still shown');
      assert(!q('[data-source="spoolman"], [data-act="bind"], [data-act="unbind"]', card()), 'no resolved stock or link actions');
      assert(!/Box|U1 T3|Blue|Coral|Low stock/.test(text(card())), 'no stock metadata');
    }
    await list([blue, { ...coral, id: 413 }]);
    assert(!unlink() && q('[data-test="bind-unconfirmed"]', card()), 'numeric duplicate needs a fresh list');
    await click(q('[data-test="bind-unconfirmed"] button', card()));
    eq(last('refresh'), { type: 'refresh', manual: true }, 'refresh remains available');
    await list([archived, blue]);
    assert(text(card()).includes('111 g') && text(card()).includes('U1 T3'), 'only active stock returns without another report');
    await askBlue(); await no();
    for (const rows of [[blue, coral], [coral], [archived], []]) {
      await list([blue]); await askBlue(); await list(rows); await verifyStale();
    }
    await list([blue]); await askBlue(); await list([blue], 2); await verifyStale();
    await list([blue]); await askBlue(); await report(414); await report(413); await verifyStale();
    await askBlue(); await list([blue], 1); await list([blue, { ...coral, id: 415 }]);
    assert(dialogOpen(), 'another spool can change without cancelling this question');
    await no();
    await report(413, { state: 'RUNNING' });
    await askBlue(); await yes(); await until(dialogOpen, 'printing confirmation');
    await list([blue, coral]); await verifyStale();
    const spare = { ...blue, id: 414, filament: { name: 'Spare', color_hex: 'ff8800' } };
    const pickSpare = async () => {
      await list([blue, spare]); await report(413, { state: 'RUNNING' });
      await click(q('[data-act="bind"]', card())); await pickId(414, card());
      await until(dialogOpen, 'while printing, changing the linked spool asks first');
    };
    await pickSpare(); await report(412, { state: 'RUNNING' }); await verifyStale();
    await pickSpare(); await list([blue, spare, { ...spare, id: '414' }]); await verifyStale();

    await list([{ ...blue, id: '413' }]); await report(413);
    await askBlue(); await list([blue]); await report('413'); await yes();
    eq(actions(), [{ type: 'spool_action', action: 'unbind', id: 413, printer: 'u1', slot: 2, origin: 1, request: 1 }], 'one confirmed link');
    eq([...__t.violations, ...__t.errors, ...__t.rejections, ...__t.submits], [], 'clean mock page');
  }
`);

test('single-extruder Klipper confirmation uses active stock and expires on a second active match', `
  const sv = {id: 'auto-sv', link: 'auto-sv', name: 'SV06', units: [], ext: {...TRAY, spool: 7}, spool_set: true, age: 0};
  const red = {id: 8, remaining_weight: 900, filament: {name: 'PETG Red', color_hex: 'ff0000'}};
  const old = {id: 8, archived: true, filament: {name: 'Old spool'}};
  const sendList = rows => spools(rows, {printers: [{id: 'auto-sv', name: 'SV06', auto: true, ip: '192.0.2.7', units: []}], live_ok: true});
  await sendList([old, red]);
  await tab('printer');
  await post({type: 'live', live: {links: {'auto-sv': 'live'}, printers: [sv]}});
  await click(btn('Change spool')); await pickId(8);
  const question = {type: 'moon_spool', id: 'auto-sv', spool: 8, origin: 3, ok: false, confirm: true, state: 'RUNNING'};
  await post(question);
  await until(dialogOpen, 'the active row asks for confirmation');
  assert(dialogText().includes('PETG Red') && !dialogText().includes('Old spool'), dialogText());
  await sendList([red, {...old, archived: false, id: '8'}]);
  await until(() => !dialogOpen(), 'a duplicate invalidates the choice');
  await sendList([red]);
  eq(sentOf('moon_spool').length, 1, 'no confirmed change after ambiguity');
  await post({...question, spool: 'bad'});
  assert(!dialogOpen(), 'a malformed spool is not a request to clear');
  eq(sentOf('moon_spool').length, 1, 'no implicit clear');
`);

for (const busy of [false, true]) test('clearing a Klipper spool tracks the active spool during ' + (busy ? 'the print warning' : 'the first question'), `
  const report = spool => post({type: 'live', live: {links: {sv: 'live'}, printers: [
    {id: 'sv', link: 'sv', name: 'SV06', units: [], ext: {...TRAY, spool}, spool_set: true, age: 0}]}});
  await spools(SPOOLS, {printers: [{id: 'sv', name: 'SV06', auto: true, ip: '192.0.2.7', units: []}], live_ok: true});
  await tab('printer');
  await report(1);
  await click(btn('Clear'));
  await until(dialogOpen, 'clear the first spool');
  if (${busy}) {
    await yes();
    eq(sentOf('moon_spool').length, 1, 'one request before the printer asks');
    await post({type: 'moon_spool', id: 'sv', spool: null, expected: 1, origin: 3, ok: false, confirm: true, state: 'RUNNING'});
    await until(dialogOpen, 'second confirmation while printing');
  }
  await report('1');
  assert(dialogOpen(), 'refreshing the same spool keeps the question');
  const before = sentOf('moon_spool').length;
  await report(2);
  if (dialogOpen()) await click(q('[data-dlg="confirm"]', dialogEl()));
  await until(() => !dialogOpen(), 'close the old question');
  eq(sentOf('moon_spool').length, before, 'an answer for the old spool cannot clear its replacement');
  await post({type: 'moon_spool', id: 'sv', spool: null, expected: 1, origin: 3, ok: false, confirm: true, state: 'RUNNING'});
  assert(!dialogOpen(), 'a late warning about the old spool cannot reopen the question');
  await click(btn('Clear'));
  await yes();
  eq(sentOf('moon_spool').length, before + 1, 'a fresh clear still works');
  eq(lastOf('moon_spool'), {type: 'moon_spool', id: 'sv', spool: null, origin: 3, expected: 2}, 'new request has no inherited print consent');
`);
// ------------------------------------------------------------------ usage picker: one id on two active spools
const UP_HELP = `
  const nowS = Date.now() / 1000;
  const mk = (id, name, w, extra) => ({id, remaining_weight: w, initial_weight: 1000, location: 'Shelf ' + name[0], filament: {id: 70 + (name.charCodeAt(0) % 20), name, material: 'PLA', color_hex: '111111', vendor: {name: 'Acme'}}, ...(extra || {})});
  const slot = (n, extra) => ({slot: n, grams: 15, state: 'open', label: '', spool: null, material: 'PLA', ...(extra || {})});
  const usageOf = (rows, id) => ({enabled: true, mode: 'ask', prints: [{id: id || 'dup', name: 'Cube', printer: 'X1', result: 'finished', time: nowS, state: 'pending', src: 'none', rows}]});
  const optionsOf = async root => {
    root.click(); await until(() => q('.oui-select-overlay') && !q('.oui-select-overlay[class*="enter-active"]'), 'overlay');
    const o = qa('.oui-select-overlay [role=option]').map(text); await press('Escape'); await until(() => !q('.oui-select-overlay'), 'overlay closed'); await settle(); return o;
  };
  const sel = (a, n) => q('[data-slot="' + (n || 1) + '"] .us-sel', a);
  const shownIn = (a, n) => text(q('.oui-select-label', sel(a, n)));
  const asks = (a, n) => text(q('[data-slot="' + (n || 1) + '"] .us-full[role="status"]', a)).includes('Choose a spool');
  const ALPHA = 'Acme · Alpha · Shelf A · 800 g', BLACKS = ['Acme · Black · Shelf A · 400 g', 'Acme · Black · Shelf B · 980 g'];
  const open1 = async () => { await tab('printer'); if (!q('#us-list')) await click(q('.us-toggle summary')); };
`;
test('usage picker: two active spools with one id are never offered or booked, whatever their spelling and order', UP_HELP + `
  const spellings = [[19, 19], [19, '19'], ['19', 19]];
  const orders = [[['Zulu', 800], ['Alpha', 300]], [['Alpha', 300], ['Zulu', 800]]];
  let n = 0, first = true;
  for (const ids of spellings) for (const order of orders) {
    const run = 'dup' + n++, usage = usageOf([slot(1)], run), where = JSON.stringify(ids) + ' ' + order.map(x => x[0]).join('>');
    await spools([...order.map(([name, w], k) => mk(ids[k], name, w)), ...SPOOLS], {usage});
    if (first) { await open1(); first = false; }
    const a = q('[data-run="' + run + '"]');
    eq(await optionsOf(sel(a)), BLACKS, 'only the unambiguous spools are offered: ' + where);
    assert(q('[data-usage="book"]', a).disabled && asks(a), 'a positive weight still needs a spool: ' + where);
    await pick(sel(a), BLACKS[1]);
    assert(shownIn(a) === BLACKS[1] && !q('[data-usage="book"]', a).disabled, 'another spool can be chosen: ' + where);
    await click(q('[data-usage="book"]', a));
    eq(lastOf('usage_book'), {type: 'usage_book', run, rows: [{slot: 1, grams: 15, spool: '2'}], origin: 3}, 'the chosen spool is the one booked: ' + where);
    await post({type: 'usage', usage});
  }
  eq(sentOf('usage_book').filter(m => m.rows.some(r => r.spool === '19')).length, 0, 'the ambiguous id is never sent');
`);
test('usage picker: a second active spool with the chosen id retires the draft choice, keeps the grams and recovers with the list', UP_HELP + `
  const usage = usageOf([slot(1)]), one = mk(19, 'Alpha', 800);
  await spools([one, ...SPOOLS], {usage}); await open1();
  const a = q('[data-run="dup"]'), book = () => q('[data-usage="book"]', a), grams = () => q('.us-g input', a).value;
  await pick(sel(a), ALPHA);
  await type(q('.us-g input', a), '21');
  assert(shownIn(a) === ALPHA && !book().disabled && !asks(a), 'a unique id can be chosen');
  const gone = async (list, what) => {
    await spools(list, {usage});
    assert(shownIn(a) !== ALPHA && book().disabled && asks(a), 'the choice is retired and asked again: ' + what);
    assert(grams() === '21 g', 'the typed grams stay: ' + what + ' ' + grams());
  };
  await gone([one, mk(19, 'Zulu', 300), ...SPOOLS], 'same number');
  eq(await optionsOf(sel(a)), BLACKS, 'neither twin is offered');
  await spools([one, ...SPOOLS], {usage});
  assert(shownIn(a) === ALPHA && !book().disabled && grams() === '21 g', 'the list is clean again: the draft choice returns');
  await gone([one, mk('19', 'Zulu', 300), ...SPOOLS], 'number and text');
  await spools([one, ...SPOOLS], {usage});
  assert(shownIn(a) === ALPHA && !book().disabled, 'recovered after the text twin leaves');
  await post({type: 'spools', ok: false, origin: 9, error: 'down', error_code: 'read_failed', source: 'spoolman'});
  assert(book().disabled && asks(a) && grams() === '21 g', 'an emptied list leaves no hidden choice');
  await spools([one, ...SPOOLS], {usage});
  assert(shownIn(a) === ALPHA && !book().disabled && grams() === '21 g', 'recovered after the list came back');
  eq(sentOf('usage_book').length, 0, 'nothing was sent while the choice was retired');
  await click(book());
  eq(lastOf('usage_book'), {type: 'usage_book', run: 'dup', rows: [{slot: 1, grams: 21, spool: '19'}], origin: 3}, 'the recovered draft books once');
`);
test('usage picker: an archived twin is no duplicate; 0 g, a saved tray and an assigned slot stay available beside duplicates', UP_HELP + `
  const old = mk(19, 'Old', 50, {archived: true}), one = mk(19, 'Alpha', 800), twin = mk('19', 'Zulu', 300), twins = [one, twin, ...SPOOLS];
  let usage = usageOf([slot(1)], 'arch');
  await spools([old, one, ...SPOOLS], {usage}); await open1();
  let a = q('[data-run="arch"]');
  eq(await optionsOf(sel(a)), [ALPHA, ...BLACKS], 'the archived twin neither hides nor doubles the active spool');
  await pick(sel(a), ALPHA); await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book'), {type: 'usage_book', run: 'arch', rows: [{slot: 1, grams: 15, spool: '19'}], origin: 3}, 'the one active spool books');
  await post({type: 'usage', usage});
  usage = usageOf([slot(1)], 'zero'); await spools(twins, {usage}); a = q('[data-run="zero"]');
  await type(q('.us-g input', a), '0');
  assert(!q('[data-usage="book"]', a).disabled && !q('[aria-invalid="true"]', sel(a)) && !asks(a), '0 g needs no spool');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 0}], '0 g settles the slot without a spool');
  await post({type: 'usage', usage});
  usage = usageOf([slot(1, {can_match: true})], 'match'); await spools(twins, {usage}); a = q('[data-run="match"]');
  assert(!q('[data-usage="book"]', a).disabled && !q('[aria-invalid="true"]', sel(a)) && !asks(a), 'a saved tray can still match later');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15}], 'the host looks the saved tray up');
  await post({type: 'usage', usage});
  usage = usageOf([slot(1), slot(2, {spool: 2, label: 'Acme Black', grams: 4})], 'other'); await spools(twins, {usage}); a = q('[data-run="other"]');
  assert(!q('[data-slot="2"] .us-sel', a) && text(q('[data-slot="2"]', a)).includes('Acme Black') && q('[aria-invalid="true"]', sel(a, 1)) && asks(a, 1), 'the assigned slot is intact, the open one asks');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15}, {slot: 2, grams: 4}], 'the ready slot books beside the waiting one, with no spool for the waiting one');
  assert(byTest('usage-mode').classList.contains('oui-disabled') && q('[data-usage="book"]', a).disabled, 'unavailable while the booking runs');
  eq(lastOf('usage_book').origin, 3, 'the origin travels');
`);
// ------------------------------------------------------------------ usage picker: a manual choice that goes away, and the undo balance
test('usage picker: a manual choice that becomes unavailable never falls back to the saved tray, beside ready slots', UP_HELP + `
  const one = mk(19, 'Alpha', 800), twin = mk(19, 'Zulu', 300), strid = mk('19', 'Zulu', 300), tray = {can_match: true};
  const rowsOf = () => [slot(1, tray), slot(2, {spool: 2, label: 'Acme Black', grams: 4}), slot(3, tray)];
  const usage = usageOf(rowsOf(), 'held'), a = () => q('[data-run="held"]'), book = () => q('[data-usage="book"]', a());
  const grams = n => q('[data-slot="' + n + '"] .us-g input', a()).value;
  await spools([one, ...SPOOLS], {usage}); await open1();
  await pick(sel(a(), 1), ALPHA); await type(q('[data-slot="1"] .us-g input', a()), '21');
  assert(shownIn(a(), 1) === ALPHA && !asks(a(), 1) && !book().disabled, 'a unique id is chosen on a slot with a saved tray');
  const held = async (list, what) => {
    await spools(list, {usage});
    assert(shownIn(a(), 1) !== ALPHA && asks(a(), 1) && q('[aria-invalid="true"]', sel(a(), 1)), 'the lost choice is asked again, saved tray or not: ' + what);
    assert(!asks(a(), 3) && !q('[aria-invalid="true"]', sel(a(), 3)), 'a slot with no manual choice still waits for the tray: ' + what);
    assert(grams(1) === '21 g' && !book().disabled, 'the grams stay and the ready slots stay bookable: ' + what);
    await click(book());
    eq(lastOf('usage_book'), {type: 'usage_book', run: 'held', rows: [{slot: 1, grams: null}, {slot: 2, grams: 4}, {slot: 3, grams: 15}], origin: 3},
      'the lost slot is held with no weight, the ready ones are booked: ' + what);
    await post({type: 'usage', usage});
  };
  await held([one, twin, ...SPOOLS], 'a second active spool with the id');
  await held([one, strid, ...SPOOLS], 'a second one spelled as text');
  await held([...SPOOLS], 'the spool left the list');
  await held([{...one, archived: true}, ...SPOOLS], 'the spool was archived');
  await spools([one, ...SPOOLS], {usage});
  assert(shownIn(a(), 1) === ALPHA && !asks(a(), 1) && grams(1) === '21 g', 'the list is clean again: the choice returns with its grams');
  await click(book());
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 21, spool: '19'}, {slot: 2, grams: 4}, {slot: 3, grams: 15}], 'the recovered choice books');
  await post({type: 'usage', usage});
  await spools([one, twin, ...SPOOLS], {usage});
  await type(q('[data-slot="1"] .us-g input', a()), '0');
  assert(!asks(a(), 1) && !q('[aria-invalid="true"]', sel(a(), 1)), '0 g needs no spool');
  await click(book());
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 0}, {slot: 2, grams: 4}, {slot: 3, grams: 15}], '0 g settles the slot with no weight taken');
  assert(sentOf('usage_book').flatMap(x => x.rows).every(r => r.slot !== 1 || r.spool || !(r.grams > 0)), 'a positive weight never travels without its spool');
  assert(sentOf('usage_book').every(x => x.origin === 3 && x.run === 'held'), 'the origin and the run travel');
`);
test('usage picker: a lost manual choice alone cannot be booked; a saved tray with no choice and a host spool still can', UP_HELP + `
  const one = mk(19, 'Alpha', 800), twin = mk(19, 'Zulu', 300), tray = {can_match: true};
  let usage = usageOf([slot(1, tray)], 'solo');
  await spools([one, ...SPOOLS], {usage}); await open1();
  let a = q('[data-run="solo"]');
  await pick(sel(a, 1), ALPHA);
  await spools([one, twin, ...SPOOLS], {usage});
  assert(q('[data-usage="book"]', a).disabled && asks(a, 1) && q('[aria-invalid="true"]', sel(a, 1)), 'the only slot waits for a new choice');
  eq(sentOf('usage_book').length, 0, 'nothing is sent for it');
  await spools([...SPOOLS], {usage});
  await pick(sel(a, 1), BLACKS[1]);
  assert(!q('[data-usage="book"]', a).disabled && !asks(a, 1), 'a new choice is accepted');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15, spool: '2'}], 'the new choice is what is booked, not the saved tray');
  await post({type: 'usage', usage});
  usage = usageOf([slot(1, tray)], 'late'); await spools([one, twin, ...SPOOLS], {usage}); a = q('[data-run="late"]');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15}], 'with no manual choice the host still tries the saved tray');
  await post({type: 'usage', usage});
  usage = usageOf([slot(1)], 'host'); await spools([one, ...SPOOLS], {usage}); a = q('[data-run="host"]');
  await pick(sel(a, 1), ALPHA);
  usage = usageOf([slot(1, {spool: 2, label: 'Acme Black'})], 'host'); await spools([one, twin, ...SPOOLS], {usage}); a = q('[data-run="host"]');
  assert(!q('[data-slot="1"] .us-sel', a) && text(q('[data-slot="1"]', a)).includes('Acme Black') && !asks(a, 1) && !q('[data-usage="book"]', a).disabled, 'a slot the host identified later does not wait for the lost choice');
  await click(q('[data-usage="book"]', a));
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 15}], 'the host books its own spool');
`);
test('usage undo: the balance comes from the one active spool, and only what comes back is shown when it is uncertain', `
  const copy = (spool, extra) => ({...SPOOLS[0], ...spool, ...(extra || {})});
  const print = id => ({id, name: 'Cube', printer: 'X1', result: 'finished', time: Date.now() / 1000, state: 'booked',
    rows: [{slot: 1, grams: 5, label: 'Acme Black', spool: 1, state: 'booked'}]});
  const usage = {enabled: true, mode: 'ask', prints: ['u1', 'u2', 'u3', 'u4', 'u5'].map(print)};
  const check = async (run, list, want, what) => {
    await spools(list, {usage});
    if (!q('#us-list')) await click(q('.us-toggle summary'));
    await click(q('[data-run="' + run + '"] [data-usage="undo"]')); await until(dialogOpen, 'undo dialog');
    eq(qa('.us-undo li').map(li => text(q('.oui-num', li))), [want], what);
    await click(q('[data-usage="unbook"]'));
    eq(lastOf('usage_undo'), {type: 'usage_undo', run, grams: 5}, 'the action is the same: ' + what);
    await post({type: 'usage', usage}); await until(() => !dialogOpen(), 'dialog closed');
  };
  await tab('printer');
  await check('u1', [SPOOLS[0], SPOOLS[1]], '400 g + 5 g = 405 g', 'one active spool');
  await check('u2', [copy({remaining_weight: 50, archived: true}), ...SPOOLS], '400 g + 5 g = 405 g', 'an archived copy first does not give the balance');
  await check('u3', [SPOOLS[0], copy({remaining_weight: 77}), SPOOLS[1]], '+ 5 g', 'two active spools with the id: only what comes back');
  await check('u4', [copy({id: '1'}), SPOOLS[1]], '400 g + 5 g = 405 g', 'the id spelled as text is the same spool');
  await check('u5', [copy({remaining_weight: 50, archived: true}), SPOOLS[1]], '+ 5 g', 'only an archived copy: only what comes back');
`);
// ------------------------------------------------------------------ usage picker: the destination the host shows is the one booked
test('usage picker: a slot the host identified is booked as shown, never to a hidden draft choice', UP_HELP + `
  const one = mk(19, 'Alpha', 800), twin = mk(19, 'Zulu', 300), tray = {can_match: true};
  const rowsOf = open => [slot(1, open ? {} : {spool: 2, label: 'Acme Black'}), slot(2, {grams: 4}), slot(3, tray)];
  const usage = open => usageOf(rowsOf(open), 'seen'), a = () => q('[data-run="seen"]');
  const book = () => q('[data-usage="book"]', a()), grams = n => q('[data-slot="' + n + '"] .us-g input', a()).value;
  await spools([one, ...SPOOLS], {usage: usage(true)}); await open1();
  await pick(sel(a(), 1), ALPHA); await type(q('[data-slot="1"] .us-g input', a()), '21');
  await pick(sel(a(), 2), BLACKS[0]);
  assert(shownIn(a(), 1) === ALPHA && grams(1) === '21 g' && shownIn(a(), 2) === BLACKS[0], 'the draft choices and the grams are in place');
  const seen = [];
  const booked = async (what, list) => {
    await spools(list, {usage: usage(false)});
    const r1 = q('[data-slot="1"]', a());
    assert(text(q('.us-spool', r1)).includes('Acme Black') && !q('.us-sel', r1) && !asks(a(), 1) && grams(1) === '21 g' && !book().disabled,
      'the host spool is shown with no picker, the typed grams stay and Book is ready: ' + what);
    await click(book());
    seen.push({what, shown: text(q('.us-spool', r1)), picker: !!q('.us-sel', r1), grams: grams(1), rows: lastOf('usage_book').rows});
    await post({type: 'usage', usage: usage(false)});
  };
  await booked('the draft choice is still valid', [one, ...SPOOLS]);
  await booked('the draft id is on two active spools', [one, twin, ...SPOOLS]);
  await booked('the list is clean again and the draft choice is back', [one, ...SPOOLS]);
  const want = what => ({what, shown: 'Acme Black', picker: false, grams: '21 g', rows: [{slot: 1, grams: 21}, {slot: 2, grams: 4, spool: '1'}, {slot: 3, grams: 15}]});
  eq(seen, ['the draft choice is still valid', 'the draft id is on two active spools', 'the list is clean again and the draft choice is back'].map(want),
    'the host spool is booked as shown, the other slots keep their choice and their tray');
  eq(sentOf('usage_book').map(x => x.origin + x.run), ['3seen', '3seen', '3seen'], 'the origin and the run travel');
  await post({type: 'usage', usage: usage(true)});
  assert(shownIn(a(), 1) === ALPHA && grams(1) === '21 g' && !book().disabled, 'the host no longer names a spool: the kept draft choice shows again');
  await click(book());
  eq(lastOf('usage_book').rows, [{slot: 1, grams: 21, spool: '19'}, {slot: 2, grams: 4, spool: '1'}, {slot: 3, grams: 15}], 'what is shown is what is booked');
`);
const workers = workerCount();   // WORKERS, default 2, at most 4: pages of the one browser
const filter = process.argv[2];
const chosen = scenarios.filter(s => !filter || s.name.includes(filter));
const page = await readFile(PAGE, 'utf8');
const dir = await mkdtemp(join(tmpdir(), 'spooler-page-'));
const browser = await launch();
let failed = 0;
const results = [];
try {
  await Promise.all(Array.from({ length: Math.min(workers, chosen.length) }, async (_, worker) => {
    for (const k of chosen.map((_, i) => i).filter(i => (chosen[i].shared ? worker === 0 : i % workers === worker))) {
      const sc = chosen[k];
      console.log(`START ${sc.name}`);
      const mode = sc.mode || 'tab';
      const boot = { logo, mode, view: mode === 'settings' ? 'settings' : 'main', version: 'test', lang: sc.lang ?? 'en', pref: sc.pref ?? 'auto',
        low_stock_default: 100, refresh_ms: 600000, display_defaults: DISPLAY_DEFAULTS, own_fields: ['tag', 'orca_settings', 'dried', 'orca_flow_ratio'],
        settings: { ...SETTINGS, ...(sc.settings || {}) }, ...(sc.page ? { page: sc.page } : {}) };
      // seed: the settings page remembered from an earlier visit (OuiSettings' own key: page path and its page ids)
      const seed = (sc.lastPage ? `localStorage.setItem('oui-settings:' + location.pathname + ':' + ${JSON.stringify(PAGES.join(','))}, ${JSON.stringify(sc.lastPage)});` : '')
        + Object.entries(sc.storage || {}).map(([k, v]) => `localStorage.setItem(${JSON.stringify(k)}, ${JSON.stringify(v)});`).join('');
      const file = join(dir, `p${k}.html`);
      await writeFile(file, preparePage(page, boot));
      // A busy machine can stall opening a page: try once more, and on a second stall report this scenario and go on.
      let p;
      try { p = await bounded(browser.newPage(), 'open page / initialize DevTools'); }
      catch (first) {
        if (first.code !== 'PAGE_TIMEOUT') throw first;
        try { p = await bounded(browser.newPage(), 'open page / initialize DevTools (retry)'); }
        catch (e) { failed++; results.push({ name: sc.name, ok: false, error: String(e.message || e) }); console.log(`FAIL ${sc.name}\n     ${e.message || e}`); continue; }
      }
      const started = Date.now();
      try {
        await bounded(p.size(sc.width ?? 1280, 900), 'set viewport');
        await bounded(p.init(MOCK_HOST + (sc.host || '') + `try { localStorage.clear(); ${seed} } catch {}`), 'install mock host');
        await bounded(p.goto(pathToFileURL(file).href), 'navigate / load event');
        const body = `(async () => { ${HELPERS} ${PRELUDE}
          ${sc.unmounted ? '' : "await until(() => document.querySelector('#app > *'), 'app mounted');"}
          ${sc.body}
          await settle();
          return { violations: __t.violations, rejections: __t.rejections, errors: __t.errors };
        })()`;
        const probe = await bounded(p.evaluate(body), `evaluate ${sc.name}`);
        if (probe.violations.length || probe.rejections.length || probe.errors.length) throw new Error('page problems: ' + JSON.stringify(probe));
        results.push({ name: sc.name, ok: true, ms: Date.now() - started });
        console.log(`ok   ${sc.name}`);
      } catch (e) {
        failed++;
        results.push({ name: sc.name, ok: false, error: String(e.message || e) });
        console.log(`FAIL ${sc.name}\n     ${String(e.message || e).split('\n')[0]}`);
        if (e.code === 'PAGE_TIMEOUT') {
          try {
            console.log('Page at timeout:', await bounded(p.evaluate(`({ ready: document.readyState, visibility: document.visibilityState,
              focus: document.hasFocus(), mounted: !!document.querySelector('#app > *'),
              messages: window.__t?.sent, errors: window.__t?.errors, rejections: window.__t?.rejections })`), 'timeout diagnostics', 2000));
          } catch (diagnostic) { console.log(String(diagnostic)); }
        }
      } finally {
        try { await bounded(p.close(), 'close page'); } catch (e) { console.log(String(e.message || e)); }   // one stuck page never ends the run
      }
    }
  }));
} finally {
  console.log('Closing page-test browser');
  await browser.close();
  console.log('Page-test browser closed');
  await rm(dir, { recursive: true, force: true, maxRetries: 10, retryDelay: 100 });
}
if (process.env.RESULTS) await writeFile(process.env.RESULTS, JSON.stringify(results, null, 2));
console.log(`${chosen.length - failed}/${chosen.length} page scenarios passed`);
if (failed || !chosen.length) process.exit(1);
console.log('PASS');

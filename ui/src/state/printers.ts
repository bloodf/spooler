import { reactive } from 'vue';
import { trayAt, traySpoolId } from '../logic/traySpool';
import * as bridge from '../core/bridge';
import { m, note, on, pending, pollLive, postSpoolWrite, sourceOff, spoolFor, spoolIn } from './main';
import { t } from '../core/i18n';
import { spoolPaint } from '../logic/spools';
import { ask } from '../core/dialog';
import { addUnit, BAMBU_EXT, linkSlot, mapPresets, newPrinterId, withGates, type LivePrinter, type ManualPrinter, type PrinterType, type SlicePick, type Tray, type UnitKind } from '../logic/printers';

// Manual printers are edited as new arrays (never in place) and saved whole, as the previous page did.
export const ui = reactive({ picking: null as null | { p: string; u?: number; s?: number; moon?: boolean; bind?: boolean }, renaming: '', linkOpen: '' });

export function savePrinters(next: ManualPrinter[]): void {
  m.cfg = next;
  // With the list origin its slots were picked from: saved from another Spoolman's list, the plugin keeps them empty.
  bridge.postMain({ type: 'printers', printers: JSON.parse(JSON.stringify(next)), origin: m.origin, cfg_origin: m.cfgOrigin });
}
const update = (id: string, fn: (p: ManualPrinter) => ManualPrinter) => savePrinters(m.cfg.map(p => (p.id === id ? fn(p) : p)));

export function addPrinter(): string {
  const id = newPrinterId();
  // A name no other printer has, so History and Recent bookings can tell them apart.
  const taken = new Set(m.cfg.map(p => p.name.toLocaleLowerCase()));
  let n = m.cfg.length + 1;
  let name = n === 1 ? t('printer.defaultName') : t('printer.defaultNameN', { n });
  while (taken.has(name.toLocaleLowerCase())) name = t('printer.defaultNameN', { n: ++n });
  savePrinters([...m.cfg, { id, name, units: [] }]);
  ui.renaming = id;
  return id;
}
/** A printer found from the presets keeps the name typed here over its preset's; an empty one goes back to the preset's. */
export const rename = (id: string, name: string) => update(id, p => {
  const typed = name.trim().slice(0, 40);
  return p.auto ? { ...p, custom_name: typed, name: typed || p.preset_name || p.name } : { ...p, name: typed || p.name };
});
export const addUnitTo = (id: string, kind: UnitKind) => update(id, p => addUnit(p, kind));
export const removeUnit = (id: string, ui_: number) => update(id, p => ({ ...p, units: p.units.filter((_, i) => i !== ui_) }));
export function removePrinter(id: string): void {
  const gone = m.cfg.find(p => p.id === id);
  if (gone?.auto) {
    // Found from the presets: the plugin remembers it is removed, so the next preset read doesn't bring it back.
    m.cfg = m.cfg.filter(p => p.id !== id);
    m.removedPrinters = [...m.removedPrinters, { ip: gone.ip || '', name: gone.name }];
    bridge.postMain({ type: 'printer_remove', ip: gone.ip });
  } else savePrinters(m.cfg.filter(p => p.id !== id));
  if (Object.values(m.sliceMap).includes(id)) setPresets(id, []);
}
/** Bring back a printer found from the presets that was removed. */
export function restorePrinter(ip: string): void {
  m.removedPrinters = m.removedPrinters.filter(p => p.ip !== ip);
  bridge.postMain({ type: 'printer_remove', ip, restore: true });
}
export const setSlot = (id: string, u: number, s: number, spool: string | null) => update(id, p => ({
  ...p, units: p.units.map((x, i) => (i === u ? { ...x, slots: x.slots.map((v, j) => (j === s ? spool : v)) } : x)) }));

export const setGates = (id: string, n: number) => update(id, p => withGates(p, n));
export const setSliceFill = (id: string, on: boolean) => update(id, p => ({ ...p, slice_fill: on }));
/** Which OrcaSlicer printer presets a slice fills this printer for. */
export function setPresets(id: string, presets: string[]): void {
  m.sliceMap = mapPresets(m.sliceMap, id, presets);
  bridge.postMain({ type: 'slice_map', map: { ...m.sliceMap } });
}
/** The answer to a slice pick: a spool for the slot, or null to leave it as it is. */
export function answerPick(pick: SlicePick, spool: number | null): void {
  m.slicePicks = m.slicePicks.filter(x => x !== pick);
  bridge.postMain({ type: 'slice_pick', printer: pick.printer, n: pick.n, slice: pick.slice, spool });
}

export interface LinkForm { type: PrinterType; ip: string; serial: string; user: string; code: string; slice_fill: boolean }

export function saveLink(id: string, f: LinkForm, remove: boolean): void {
  const before = m.cfg.find(x => x.id === id);
  // A code saved for another kind of printer is not this one's: it is cleared unless a new one is typed.
  const changedType = (before?.type || 'bambu') !== f.type;
  const clear = remove || (changedType && !f.code);
  update(id, p => ({ ...p, type: f.type, ip: remove ? '' : f.ip.trim(), serial: remove || !['bambu', 'flashforge'].includes(f.type) ? '' : f.serial.trim(),
    user: f.type === 'prusalink' && !remove ? f.user.trim() : '', slice_fill: f.slice_fill,
    has_code: clear ? false : p.has_code || !!f.code }));
  if (f.code || clear) bridge.postMain({ type: 'printer_code', id, code: clear ? '' : f.code });
  const p = m.cfg.find(x => x.id === id);
  m.liveOn = m.liveOn || !!(p?.ip && p.has_code);
  pollSoon();
}
/** The access code of a printer found from the presets: nothing else about it is the page's to save. */
export function saveCode(id: string, code: string): void {
  bridge.postMain({ type: 'printer_code', id, code });
  pollSoon();
}
// Printer replaced: the certificate kept from its first connection is forgotten and the next one is trusted.
export function trustPrinter(id: string): void {
  bridge.postMain({ type: 'printer_trust', id });
  pollSoon();
}
function pollSoon(): void {
  m.liveKey = '';
  window.setTimeout(pollLive, 300);
}

/** Link a spool to a U1 toolhead, an Anycubic Kobra ACE or spool holder slot, a CANVAS slot or a Bambu tray (on), or unlink it: the plugin writes the spool's Spoolman location.
 *  origin: the list the spool was picked from, read before any question the caller awaited (Settings may move meanwhile). */
export function bindSlot(link: string, slot: number, spool: number, on: boolean, origin: number | null = m.origin): void {
  // One at a time, as every card action: a second optimistic bind would overwrite the first one's undo.
  if (sourceOff.value) return;
  postSpoolWrite({ action: on ? 'bind' : 'unbind', id: spool, printer: link, slot, origin },
    () => showBound(link, slot, spool, on));
}

// A refusal can undo our preview, never a newer snapshot from the printer.
const LINKED = { T: 'u1control', S: 'kobracontrol', C: 'spooler', A: 'spooler' } as const;
let undoBind: { before: LivePrinter[]; preview: LivePrinter[]; key: string; again: (now: LivePrinter[]) => void } | null = null;
function showBound(link: string, slot: number, spool: number, on: boolean): void {
  const found = on ? spoolFor.value(spool) : null;
  if (on && !found) return;
  const held = (printers: LivePrinter[]) => {
    const lv = printers.find(p => p.link === link);
    return String((lv && trayAt(lv, slot)?.spool) ?? '');
  };
  const tray = (lv: LivePrinter, tr: Tray, n: number): Tray => {
    if (n === slot) return on && found
      ? { ...tr, empty: false, spool, linked: LINKED[lv.bind || 'T'], name: found.filament?.name || tr.name, type: found.filament?.material || tr.type,
          colour: spoolPaint(found.filament || {}).color?.replace(/^#/, '') || tr.colour }
      : { ...tr, spool: null, linked: '' };
    // A spool has one location: linked here, it leaves the printer's slot it was linked to before.
    return on && String(tr.spool) === String(spool) && (Object.values(LINKED) as string[]).includes(tr.linked || '') ? { ...tr, spool: null, linked: '' } : tr;
  };
  const show = (before: LivePrinter[]) => {
    const next = before.map(lv => (lv.link !== link ? lv : { ...lv, units: lv.units.map(u => ({ ...u, trays: u.trays.map((tr, i) => tray(lv, tr, linkSlot(lv, u, i))) })),
      ...(lv.bind === 'A' && lv.ext ? { ext: tray(lv, lv.ext, BAMBU_EXT) } : {}) }));
    m.live = { ...m.live, printers: next };
    undoBind = { before, preview: m.live.printers, key: link + ':' + slot, again };
  };
  const was = held(m.live.printers);
  // A report made before the write still names the slot's earlier spool: it must not flash back. Any other spool is news.
  const again = (now: LivePrinter[]) => { if (held(now) === was) show(now); };
  show(m.live.printers);
}
on('live', () => undoBind?.again(m.live.printers));
on('actionDone', d => {
  if ((d.action === 'bind' || d.action === 'unbind') && undoBind) {
    if (!d.ok) {
      if (m.live.printers === undoBind.preview) m.live = { ...m.live, printers: undoBind.before };
      // A dropped reply or partial update tells us neither which link was saved nor who occupies the slot.
      if (d.unknown || d.patched) m.unconfirmedSlots.add(undoBind.key);
    }
    undoBind = null;
    // Ask for the slots as they are now and accept the answer even if identical to the one before the preview: kept back
    // as "nothing new", it would show only with the next slot's change, as if that one had moved this slot (#226).
    m.liveKey = '';
    pollLive();
  }
});

// Both Clear questions belong to the active spool, including when a printer update replaces the tray object.
export function moonActive(link: string): number | null {
  if (m.source !== 'spoolman' || m.live.links?.[link] !== 'live') return null;
  const printer = m.live.printers.find(p => p.link === link);
  return printer?.spool_set ? traySpoolId(printer.ext?.spool) : null;
}

export function moonSet(link: string, spool: number | null, confirm = false, origin: number | null = m.origin): void {
  if (pending('moon:' + link)) { note('info', t('action.wait')); return; }   // a second quick click would write twice (SPL-124)
  const msg: Record<string, unknown> = { type: 'moon_spool', id: link, spool, origin };
  if (spool === null) {
    const active = moonActive(link);
    if (active === null) return;
    msg.expected = active;
  }
  bridge.postMain(confirm ? { ...msg, confirm: true } : msg);
  note('pending', spool === null ? t('moon.clearing') : t('moon.setting', { name: spoolIn(spool) }), 'moon:' + link);
}

// Changing the active spool while the printer prints books the rest of that print to the new spool: the plugin
// refuses it until this second, explicit answer.
on('moonConfirm', async d => {
  const printer = m.live.printers.find(p => p.id === d.id)?.name || String(d.id);
  // Only an explicit null means Clear. A malformed or ambiguous id cannot authorize a change.
  const spool = d.spool;
  if (spool !== null && (typeof spool !== 'number' || !Number.isSafeInteger(spool) || spool <= 0)) return;
  const row = () => spoolFor.value(spool);
  if (spool !== null && !row()) { note('warn', t('bind.unconfirmed')); return; }
  const selected = JSON.stringify(row());
  // The list the spool was first picked from (echoed by the plugin), never the one shown after the question.
  // null: the page had no list then, so nothing was picked from an old one (the plugin skips the check).
  const origin = typeof d.origin === 'number' || d.origin === null ? d.origin : m.origin;
  const active = d.expected === undefined ? moonActive(d.id) : d.expected;
  const current = () => spool === null
    ? active !== null && moonActive(d.id) === active && m.origin === origin
    : JSON.stringify(row()) === selected;
  const yes = await ask({ title: t('moon.busyTitle', { printer }), text: t(d.state === 'PAUSE' ? 'moon.busyPaused' : 'moon.busyText', { printer }),
    yes: spool === null ? t('moon.busyClear') : t('moon.busyChange', { name: spoolIn(spool) }), no: t('common.goBack'), danger: true }, current);
  if (yes && current()) moonSet(String(d.id), spool, true, origin);
});

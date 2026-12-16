import { reactive, watch } from 'vue';
import * as bridge from '../core/bridge';
import { m, note, on, postSpoolWrite, setTab, PENDING_TIMEOUT_MS } from './main';
import { whenLost } from '../core/lost';
import { t } from '../core/i18n';
import type { RfidOffer } from '../logic/rfid';

// The spool whose detail is open beside the list, and the action form open in it (Spoolman only). `id` is the
// spool the user picked; with none picked the list shows its first spool until the user closes the detail.
// Every action is sent with the list origin it was chosen from, so the plugin refuses it if the source changed.
// `stack`: the spools of a stack (×n) whose list is open in the detail; a spool picked from it keeps it for "Back".
export type MenuMode = '' | 'weigh' | 'use' | 'remain' | 'note' | 'move';
export const menu = reactive({ stack: null as number[] | null, id: null as number | null, picks: 0, auto: true, shown: null as number | null, from: '', org: null as number | null, mode: '' as MenuMode, val: '', detail: null as any });
let nextRead = 0;
let expectedRead: number | null = null;
on('detail', ({ detail, origin, ref }) => {
  if (expectedRead === null || ref !== expectedRead || origin !== m.origin || origin !== menu.org ||
      m.source !== 'spoolman' || menu.shown !== detail?.id) return;
  expectedRead = null;
  menu.detail = detail;
});

export function pickSpool(id: number, fromStack = false): void {
  Object.assign(menu, { id, auto: true, picks: menu.picks + 1, ...(fromStack ? {} : { stack: null }) });
  if (waiting === id) askDetail(id);   // already shown as the first row, its request still waiting: send it now
}
export function pickStack(ids: number[]): void { Object.assign(menu, { stack: ids, id: null, auto: false, picks: menu.picks + 1, mode: '', val: '' }); }
export function closeDetail(): void { Object.assign(menu, { stack: null, id: null, auto: false, mode: '', val: '' }); }
/** From another tab: open the Spools tab on this spool. */
export function showSpool(id: number): void { pickSpool(id); setTab('spools'); }
/**
 * The detail now shows this spool (or none): its print history is asked from the plugin, which only has it for
 * Spoolman. A spool the user picked is asked at once; the list's first row, which changes with every search
 * keystroke, sort or filter, only once the list settled (DETAIL_SETTLE_MS) and only if it is still the one shown.
 */
export const DETAIL_SETTLE_MS = 300;
let settle: ReturnType<typeof setTimeout> | undefined;
let waiting: number | null = null;
function askDetail(id: number): void {
  clearTimeout(settle);
  waiting = null;
  // Still the spool shown, from the source it was shown for, and that source has a history (Spoolman only).
  if (menu.shown !== id || menu.from !== m.source || m.source !== 'spoolman' || menu.org === null || menu.org !== m.origin) return;
  expectedRead = ++nextRead;
  bridge.postMain({ type: 'spool_detail', id, origin: menu.org, ref: expectedRead });
}
/**
 * The shown spool changed in Spoolman (an action of ours settled, or a newer list arrived): ask its history and
 * "Lasts about" again. The old answer stays on screen until the new one comes, and a burst (an action's result,
 * then the list it refreshes) makes one request.
 */
export function refreshDetail(): void {
  const id = menu.shown;
  if (id == null || menu.from !== m.source || m.source !== 'spoolman') return;
  expectedRead = null;
  clearTimeout(settle);
  waiting = id;
  settle = setTimeout(() => askDetail(id), DETAIL_SETTLE_MS);
}
on('actionOk', refreshDetail);
watch(() => m.loadedAt, refreshDetail);
/** Ids are only unique within one source (and server): a spool shown for another one is a different spool. */
export function shownSpool(id: number | null): void {
  if (menu.shown === id && menu.from === m.source && menu.org === m.origin) return;
  expectedRead = null;
  Object.assign(menu, { shown: id, from: m.source, org: m.origin, mode: '', val: '', detail: null });
  clearTimeout(settle);
  waiting = null;
  if (id == null || m.source !== 'spoolman') return;
  if (menu.id === id) { askDetail(id); return; }
  waiting = id;
  settle = setTimeout(() => askDetail(id), DETAIL_SETTLE_MS);
}
// Another server's list (Settings moved): the spool picked and the stack open are its ids, other spools here.
let listOrigin: number | null = null;
watch(() => m.origin, now => {
  if (now === null) return;   // a failed read: the next good one says which server it is
  if (listOrigin !== null && now !== listOrigin) Object.assign(menu, { stack: null, id: null, auto: false, mode: '', val: '' });
  listOrigin = now;
});
export function setMode(mode: MenuMode, val = ''): void {
  Object.assign(menu, { mode, val });
  if (mode === 'move') bridge.postMain({ type: 'spool_action', action: 'locations', origin: menu.org });
}
/** One card action at a time: a second one before the first is answered (a Used typed twice against a slow Spoolman)
 *  would write twice. `id` in extra: the spool the user confirmed, read before a dialog it may have changed under. */
export function sendAction(action: string, extra: Record<string, unknown> = {}): void {
  if (menu.shown == null) return;
  const id = menu.shown;
  postSpoolWrite({ action, id, origin: menu.org, ...extra }, () => {
    sentForm = menu.mode ? { mode: menu.mode, id, origin: menu.org, val: menu.val } : null;
  });
}
// The form (a note, a location, grams) stays open with what was typed until the plugin says it was saved: a refusal or no
// answer leaves it to correct or send again (SPL-074).
let sentForm: { mode: MenuMode; id: number; origin: number | null; val: string } | null = null;
on('actionDone', d => {
  if (d.ok && sentForm && menu.mode === sentForm.mode && menu.shown === sentForm.id &&
      menu.org === sentForm.origin && menu.val === sentForm.val) Object.assign(menu, { mode: '', val: '' });
  sentForm = null;
});
/** Opens the spool's page in Spoolman: nothing changes, so no wait, no other action held off, no refresh (SPL-123). */
export function openInSpoolman(): void {
  if (menu.shown != null) bridge.postMain({ type: 'spool_action', action: 'open', id: menu.shown, origin: menu.org });
}

// ------------------------------------------------------------------ spool editor (Add Spool, Edit Spool)
// The plugin answers "editor" with Spoolman's extra-field definitions, filaments, vendors and (for an edit) the spool as
// Spoolman has it now; a save or create answers like any card action. The editor stays open on a refusal, showing why.
export const editor = reactive({ open: false, id: null as number | null, origin: null as number | null, data: null as any, busy: false, error: '', made: null as number | null, ref: 0,
  rfid: null as null | { offer: RfidOffer; where: string },
  /** Add Spool > Find a community preset: the lookup for `key` (manufacturer|material), its proposals, or why there are none. */
  ofd: null as null | { key: string; busy: boolean; list: OfdProposal[]; error: string } });
export interface OfdProposal { id: string; name: string }
// A save or preset change never answered: Save works again (the waiting toast says the result is unknown) (SPL-073).
on('actionDone', d => {
  if (d.unknown && editor.busy && d.ref === editor.ref) Object.assign(editor, { busy: false, error: t('common.noAnswer') });
});
whenLost(() => editor.open && !editor.data && !editor.error && editor.ref,
  () => { editor.error = t('common.noAnswer'); }, PENDING_TIMEOUT_MS);
watch(() => m.origin, origin => {
  m.locations = [];
  // No draft exists while the initial read is pending. Loaded drafts keep their origin for the host's save guard.
  if (editor.open && !editor.data && editor.origin !== origin) {
    editor.open = false;
    note('warn', t('editor.changedSource'));
  }
}, { flush: 'sync' });
// Each editor opened gets its own ref, which the plugin sends back: an answer for an editor closed since never touches the next one.
// rfid: Add Spool for a new RFID spool in a printer slot, pre-filled from the printer; its tag goes with the create.
export function openEditor(id: number | null, rfid: { offer: RfidOffer; where: string } | null = null): void {
  // The list origin it opened on goes with every save: a Settings move meanwhile makes the plugin refuse it.
  Object.assign(editor, { open: true, id, origin: m.origin, data: null, busy: false, error: '', made: null, ref: editor.ref + 1, rfid: id == null ? rfid : null, ofd: null });
  bridge.postMain({ type: 'spool_action', action: 'editor', ...(id == null ? {} : { id }), origin: editor.origin, ref: editor.ref });
}
export function retryEditor(): void {
  if (editor.open && !editor.data && editor.error && editor.origin === m.origin) openEditor(editor.id, editor.rfid);
}
export function submitEditor(message: { action: string } & Record<string, unknown>): void {
  postSpoolWrite({ origin: editor.origin, ...(editor.id == null ? {} : { id: editor.id }), ...message, ref: editor.ref },
    () => Object.assign(editor, { busy: true, error: '' }));
}
// Edit Spool > Based on > Change: the plugin remembers the parent preset for the filament on that printer (null forgets it)
// and answers with the rows again; the presets are rebuilt on the refresh that follows every spool action.
export function pickParent(filament: number | null, target: string, name: string | null, ofd?: string): void {
  if (filament == null) return;
  postSpoolWrite({ action: 'match_parent', filament, target, name, ...(ofd ? { ofd } : {}), origin: editor.origin, ref: editor.ref },
    () => Object.assign(editor, { busy: true, error: '' }));
}
/**
 * Add Spool > Find a community preset: the plugin contacts the Open Filament Database only after this (consent: the user's click,
 * remembered by the plugin, so later Add Spool dialogs look up by themselves) and answers with the proposals.
 * retry: Try again after a failed lookup, which asks the database now instead of waiting out the plugin's pause.
 */
export function ofdSuggest(vendor: string, material: string, name: string, consent: boolean, retry = false): void {
  const key = `${vendor.trim()}|${material.trim()}`.toLowerCase();
  editor.ofd = { key, busy: true, list: [], error: '' };
  bridge.postMain({ type: 'spool_action', action: 'ofd_suggest', vendor, material, name, key, ...(consent ? { consent: true } : {}), ...(retry ? { retry: true } : {}), origin: editor.origin, ref: editor.ref });
}
on('editor', d => {
  if (!editor.open || d.ref !== editor.ref) return;
  if (d.action === 'ofd_suggest') {
    if (editor.ofd?.key !== d.key) return;   // an answer for a manufacturer or material changed since
    editor.ofd = { key: d.key, busy: false, list: d.ok && Array.isArray(d.ofd) ? d.ofd : [], error: d.ok ? d.ofd_error || '' : d.text || '' };
    if (editor.data && typeof d.consent === 'boolean') editor.data.ofd_consent = d.consent;
    return;
  }
  if (d.action === 'match_parent') { editor.busy = false; if (d.ok && editor.data) editor.data.preset_match = d.match; else if (!d.ok) editor.error = d.text || t('common.unknownError'); return; }
  if (d.action === 'editor') {
    if (editor.data || m.origin !== editor.origin) return;
    if (d.ok && d.editor) Object.assign(editor, { data: d.editor, error: '' });
    else editor.error = d.text || t('common.unknownError');
    return;
  }
  editor.busy = false;
  if (d.ok) { editor.open = false; return; }
  editor.error = d.text || t('common.unknownError');
  // A new filament was made but the spool refused: it is the existing filament now, so a retry makes no second one.
  if (typeof d.filament === 'number') editor.made = d.filament;
});

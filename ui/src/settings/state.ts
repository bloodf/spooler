import { computed, reactive, ref, watch } from 'vue';
import * as bridge from '../core/bridge';
import { boot, type SettingsBoot } from '../core/boot';
import { t } from '../core/i18n';
import { m, note } from '../state/main';
import { ask } from '../core/dialog';

// Settings form. It resets to the saved values each time Settings opens (show_view), so abandoned edits don't
// linger; Save stays off until the source passed a test, as the plugin also requires.
const clone = (x: SettingsBoot) => JSON.parse(JSON.stringify(x)) as SettingsBoot;
export const saved = ref<SettingsBoot>(clone(boot.settings));
export const form = reactive<SettingsBoot>(clone(boot.settings));
// kind: 'pending' while a check is on its way, 'idle' when none was asked for (an edited address waits for Test).
export const conn = reactive({ verifiedUrl: norm(boot.settings.verified_url), verifiedText: '', text: '', /** The error's own text, behind Details. */ detail: '', kind: 'pending' as 'ok' | 'pending' | 'idle' | 'error' });
export const bambu = reactive({ verified: false, account: '', pane: 'login' as 'in' | 'login' | 'code', step: 'password', tfa: false,
  text: '', kind: 'pending' as 'ok' | 'pending' | 'idle' | 'error', email: '', password: '', region: 'global', code: '' });
export const update = reactive({ busy: false, newer: '' });
// The saved source as a requirement, from the plugin's connection test (no extra probe): Check again re-runs it.
export interface Requirement { id: string; status: 'ok' | 'missing' | 'unreachable' | 'unknown'; details: string; signin?: boolean }
export const req = reactive({ checking: true, list: [] as Requirement[] });
export function checkRequirements(): void { req.checking = true; bridge.postSettings({ type: 'requirements' }); }
export const saving = ref(false);
// Skipped RFID spools: not part of the form; Ask again acts at once.
export const rfidSkipped = ref(boot.settings.rfid_skipped ?? 0);
export function unskipRfid(): void { rfidSkipped.value = 0; bridge.postSettings({ type: 'rfid_unskip' }); }

export function norm(u: string): string { return String(u || '').trim().replace(/\/+$/, ''); }
// A connection test is not permission to import a different server's filament G-code, nor to add fields to it.
const gcodeSource = computed(() => form.source === 'spoolman' ? norm(form.url) : '');
let confirmedFor = '', fieldsFor = '';
export function setGcode(on: boolean): void {
  confirmedFor = on ? gcodeSource.value : '';
  form.presets.gcode = !!confirmedFor;
}
export function setCalFields(on: boolean): void {
  fieldsFor = on ? gcodeSource.value : '';
  form.presets = { ...form.presets, calibration_fields: !!fieldsFor };
}
watch(gcodeSource, () => {
  if (form.presets.gcode) setGcode(false);
  if (form.presets.calibration_fields) setCalFields(false);
}, { flush: 'sync' });
export const dirty = computed(() => JSON.stringify(form) !== JSON.stringify(saved.value));
// An emptied Low stock field is never saved as the default without a word: Save waits and says why (SPL-077).
export const lowEmpty = computed(() => form.low_stock === null);   // the field emptied (InputNumber's null)
// The source and address already saved need no new test, so the other settings save while it is unreachable (SPL-047).
export const sourceUnchanged = computed(() => form.source === saved.value.source && (form.source === 'bambu' || (!!norm(form.url) && norm(form.url) === norm(saved.value.url))));
export const sourceReady = computed(() => sourceUnchanged.value || (form.source === 'bambu' ? bambu.verified : !!norm(form.url) && norm(form.url) === conn.verifiedUrl));
export const ready = computed(() => sourceReady.value && !lowEmpty.value);
export const saveWhy = computed(() => (!sourceReady.value ? (form.source === 'bambu' ? t('settings.needBambu') : t('settings.needTest')) : lowEmpty.value ? t('set.lowEmpty') : ''));

function reset(values: Partial<SettingsBoot>): void {
  const next = { ...clone(saved.value), ...values } as SettingsBoot;
  if (!next.url) next.url = '';
  saved.value = clone(next);
  // Restore the saved consent after the source watcher has cleared the previous draft.
  const { presets, ...rest } = clone(next);
  Object.assign(form, rest);
  form.presets = presets;
  confirmedFor = fieldsFor = '';
  update.newer = '';
  // Confirmed only once a test said so this session (verifiedText): until then the saved address is being checked.
  // With Bambu Cloud saved, the plugin's check is of Bambu: the Spoolman address waits for a Test, never "Checking…".
  const confirmed = !!conn.verifiedUrl && norm(form.url) === conn.verifiedUrl && !!conn.verifiedText;
  conn.text = confirmed ? conn.verifiedText : form.source === 'bambu' ? t('settings.pressTest') : t('settings.checking');
  conn.kind = confirmed ? 'ok' : form.source === 'bambu' ? 'idle' : 'pending';
}

export function onUrlInput(): void {
  if (norm(form.url) === conn.verifiedUrl && conn.verifiedText) { conn.text = conn.verifiedText; conn.kind = 'ok'; }
  else { conn.text = t('settings.pressTest'); conn.kind = 'idle'; }
}
export function test(): void {
  conn.text = t('settings.testing'); conn.kind = 'pending'; conn.detail = '';
  bridge.postSettings({ type: 'test', source: 'spoolman', url: form.url.trim() });
}
export function checkBambu(): void {
  bambu.text = t('bambu.connecting'); bambu.kind = 'pending';
  bridge.postSettings({ type: 'test', source: 'bambu' });
}
export function bambuSend(action: string, extra: Record<string, unknown> = {}): void {
  bambu.text = ({ password: t('bambu.signingIn'), sign_out: t('bambu.signingOut'), resend: t('bambu.resending') } as Record<string, string>)[action] ?? t('bambu.verifying');
  bambu.kind = 'pending';
  if (action === 'sign_out') bambu.verified = false;
  bridge.postSettings({ type: 'bambu_auth', action, ...extra });
}
export function setSource(v: 'spoolman' | 'bambu', byUser: boolean): void {
  form.source = v;
  if (v === 'bambu' && !bambu.verified && byUser) checkBambu();
}
export function checkUpdate(): void { update.busy = true; update.newer = ''; bridge.postSettings({ type: 'check_update' }); }

export function save(): void {
  if (!ready.value || saving.value) return;
  saving.value = true;
  bridge.postSettings({
    type: 'save', source: form.source, url: form.url.trim(), low_stock: form.low_stock, plate_check: form.plate_check, plate_margin: form.plate_margin,
    weight_display: form.weight_display, show_cart: form.show_cart, spool_columns: form.spool_columns, spool_view: form.spool_view, progress: { ...form.progress },
    stats: { ...form.stats }, display: { ...form.display }, drying: { ...form.drying }, auto_keep_slots: form.auto_keep_slots, refresh_s: form.refresh_s,
    presets: JSON.parse(JSON.stringify(form.presets)), confirm_gcode: !!confirmedFor && confirmedFor === gcodeSource.value,
    confirm_calibration_fields: !!fieldsFor && fieldsFor === gcodeSource.value,
    save_calibration: form.save_calibration, auto_send: form.auto_send, confirm_send: form.confirm_send, project_check: form.project_check,
  });
  // The plugin answers by closing Settings (show_view main / window close) or with a test_result refusal.
  window.setTimeout(() => { saving.value = false; }, 4000);
}
export function cancel(): void { bridge.postSettings({ type: 'cancel' }); }
/** Leave Settings (Cancel, or another tab): unsaved edits ask first. False when the user keeps editing. */
export async function leave(): Promise<boolean> {
  if (dirty.value && !await ask({ title: t('set.discardTitle'), text: t('set.discardText'), yes: t('set.discard'), no: t('set.keepEditing'), danger: true })) return false;
  cancel();
  return true;
}

function onMessage(d: any): void {
  if (d.type === 'show_view') {
    m.view = d.view === 'settings' ? 'settings' : 'main';
    if (d.view !== 'settings') { saving.value = false; return; }
    if (typeof d.rfid_skipped === 'number') rfidSkipped.value = d.rfid_skipped;
    reset({ url: d.url || '', source: d.source || 'spoolman', low_stock: d.low_stock, plate_check: d.plate_check !== false,
      ...(d.plate_margin !== undefined ? { plate_margin: d.plate_margin } : {}), weight_display: d.weight_display || 'both', show_cart: d.show_cart === true,
      spool_columns: d.spool_columns === 2 ? 2 : 1, spool_view: d.spool_view === 'cards' ? 'cards' : 'table', progress: { on: true, finish: true, slot: true, idle: 'line', ...(d.progress || {}) },
      stats: { on: true, cur: 'spoolman', ...(d.stats || {}) }, ...(d.display ? { display: d.display } : {}), ...(d.drying ? { drying: d.drying } : {}),
      cur_code: typeof d.cur_code === 'string' ? d.cur_code : '', auto_keep_slots: d.auto_keep_slots === true,
      ...(d.presets ? { presets: d.presets } : {}), ...(Array.isArray(d.parents) ? { parents: d.parents } : {}),
      save_calibration: ['auto', 'never'].includes(d.save_calibration) ? d.save_calibration : 'ask', auto_send: d.auto_send !== false, confirm_send: d.confirm_send === true,
      project_check: d.project_check === true, ...(typeof d.refresh_s === 'number' ? { refresh_s: d.refresh_s } : {}) });
    return;
  }
  if (boot.mode === 'tab' && d.view !== 'settings') return;
  if (d.type === 'settings_error') { saving.value = false; return; }
  if (d.type === 'rfid_skipped') { rfidSkipped.value = typeof d.count === 'number' ? d.count : 0; return; }
  if (d.type === 'update_result') {
    update.busy = false;
    if (!d.ok) note('error', d.error || t('common.unknownError'), 'update');
    else if (!d.newer) note('success', t('settings.upToDate'), 'update');
    update.newer = d.ok && d.newer ? d.version : '';
  } else if (d.type === 'bambu_auth_result') {
    if (!d.ok) { bambu.text = d.error || t('bambu.signInFailed'); bambu.kind = 'error'; }
    else if (d.step === 'done') { bambu.code = ''; checkBambu(); }
    else if (d.step === 'out') { bambu.pane = 'login'; bambu.account = ''; bambu.text = t('bambu.signedOut'); bambu.kind = 'idle'; }
    else { bambu.step = d.step; bambu.tfa = d.step === 'tfa'; bambu.pane = 'code'; bambu.text = t('bambu.enterCode'); bambu.kind = 'idle'; }
  } else if (d.type === 'test_result') {
    saving.value = false;
    if (Array.isArray(d.requirements)) { req.list = d.requirements; req.checking = false; }
    if (d.source === 'bambu') {
      bambu.account = d.account || '';
      bambu.verified = !!d.ok;
      bambu.pane = d.ok || !d.signin ? 'in' : 'login';
      bambu.text = d.ok ? t('bambu.connected') : t('bambu.notConnected', { why: d.error || t('bambu.failed') });
      bambu.kind = d.ok ? 'ok' : 'error';
      return;
    }
    conn.detail = '';
    if (d.ok) {
      conn.verifiedUrl = norm(d.url || '');
      conn.verifiedText = t('settings.connected', { version: d.version });
      if (norm(form.url) === conn.verifiedUrl) {
        conn.text = conn.verifiedText; conn.kind = 'ok';
        // Spoolman's currency, read with the test (#233): shown, and saved too so it never makes the form dirty.
        if (typeof d.cur_code === 'string') { form.cur_code = d.cur_code; saved.value = { ...saved.value, cur_code: d.cur_code }; }
      }
    } else if (!d.url || norm(d.url) === norm(form.url)) { conn.text = d.error || t('settings.failed'); conn.kind = 'error'; conn.detail = typeof d.detail === 'string' ? d.detail : ''; }
  }
}

/** The setup guide is the plugin's own window (the foundation's start wizard), opened by the plugin. */
export function openGuide(): void { bridge.postSettings({ type: 'open_guide' }); }

export function startSettings(): () => void {
  bridge.attach();
  const off = bridge.onMessage(onMessage);
  // Confirms the listener is registered before the plugin sends anything unprompted (its "ready" handler).
  bridge.postSettings({ type: 'ready' });
  conn.text = conn.verifiedUrl && norm(form.url) === conn.verifiedUrl ? t('settings.checking') : t('settings.pressTest');
  conn.kind = conn.verifiedUrl && norm(form.url) === conn.verifiedUrl ? 'pending' : 'idle';
  if (form.source === 'bambu') checkBambu();
  return () => { off(); };
}

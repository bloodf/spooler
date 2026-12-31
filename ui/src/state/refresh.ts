import { reactive } from 'vue';
import * as bridge from '../core/bridge';

// Refresh project from Spoolman (#235). The plugin writes a copy of the open project, compares each filament slot's
// price, density and softening temperature with what Spoolman gives its Spooler preset now, and sends the plan here.
// Apply saves a refreshed copy with only the chosen settings changed; the project open in OrcaSlicer is never written.
export const FIELDS = ['filament_cost', 'filament_density', 'temperature_vitrification'] as const;
export type Field = typeof FIELDS[number];
export type SkipWhy = 'no_match' | 'ambiguous' | 'missing' | 'gone' | 'mix_unmatched' | 'mix_bad';
export type ValueWhy = 'no_value' | 'gradient';
export type RefreshError = 'no_spoolman' | 'export' | 'spoolman' | 'read' | 'stale' | 'none' | 'write' | 'gone' | 'no_open' | 'open';
export interface RefreshValue { old: string; new: string | null; why: '' | ValueWhy; override: boolean; changed: boolean }
export interface RefreshSlot {
  slot: number; name: string; colour: string; mix: number[] | null; gradient: boolean;
  skip: '' | SkipWhy; skip_slots: number[]; fields: Partial<Record<Field, RefreshValue>>;
}
export interface RefreshSaved { path: string; name: string; count: number; can_open: boolean }
// Display repairs (#243), each chosen here: a slot's multi-colour swatch from Spoolman's colours, and the readable name
// of a Spooler preset embedded in the project ("_local/spooler/<name>" becomes "<name>"). Settings never change.
export const REPAIRS = ['colours', 'names'] as const;
export type Repair = typeof REPAIRS[number];
export interface RefreshColour { slot: number; name: string; palette: string[] }
export interface RefreshName { old: string; new: string; slots: number[]; skip: '' | 'taken' | 'unchecked' }

export const rf = reactive({
  open: false,
  busy: false,
  error: '' as '' | RefreshError,
  detail: '',
  token: '',
  project: '',
  slots: [] as RefreshSlot[],
  fields: [...FIELDS] as Field[],
  colours: [] as RefreshColour[],
  names: [] as RefreshName[],
  repairs: [] as Repair[],
  saved: null as RefreshSaved | null,
  opened: false,
  /** Raised when a project opened with settings that differ from Spoolman (Settings > Check opened projects). */
  banner: null as null | { count: number },
});

const ERRORS: RefreshError[] = ['no_spoolman', 'export', 'spoolman', 'read', 'stale', 'none', 'write', 'gone', 'no_open', 'open'];
const asError = (code: unknown): RefreshError => (ERRORS.includes(code as RefreshError) ? code as RefreshError : 'read');
const detailOf = (d: any) => (typeof d.detail === 'string' ? d.detail : '');

/** How many settings of the chosen fields the refreshed copy changes. */
export function changes(slots: RefreshSlot[], fields: Field[]): number {
  return slots.reduce((n, s) => n + (s.skip ? 0 : fields.filter(f => s.fields[f]?.changed).length), 0);
}

/** How many display repairs the chosen ones make: a slot's colours, or a preset renamed with its slots. */
export function repairCount(colours: RefreshColour[], names: RefreshName[], repairs: Repair[]): number {
  return (repairs.includes('colours') ? colours.length : 0) + (repairs.includes('names') ? names.filter(n => !n.skip).length : 0);
}

export function openPreview(): void {
  Object.assign(rf, { open: true, busy: true, error: '', detail: '', token: '', slots: [], colours: [], names: [], repairs: [], saved: null, opened: false });
  bridge.postMain({ type: 'refresh_preview' });
}
export function apply(): void {
  if (rf.busy || !rf.token) return;
  Object.assign(rf, { busy: true, error: '', detail: '' });
  bridge.postMain({ type: 'refresh_apply', token: rf.token, fields: [...rf.fields], repairs: [...rf.repairs] });
}
export function openCopy(): void {
  if (!rf.saved) return;
  rf.error = '';
  bridge.postMain({ type: 'refresh_open', path: rf.saved.path });
}
export const showFolder = () => bridge.postMain({ type: 'refresh_folder' });
/** The dialog closed: a preview not applied drops its project snapshot. */
export function closePreview(): void {
  if (!rf.open) return;
  if (!rf.saved) bridge.postMain({ type: 'refresh_cancel' });
  Object.assign(rf, { open: false, busy: false, token: '' });
}
export function dismissBanner(): void {
  rf.banner = null;
  bridge.postMain({ type: 'refresh_dismiss' });
}
/** Review changes, from the banner. */
export function review(): void {
  dismissBanner();
  openPreview();
}

/** The plugin's answers; true when the message was one of them. */
export function onRefreshMessage(d: any): boolean {
  switch (d.type) {
    case 'project_banner':
      rf.banner = d.banner && typeof d.banner.count === 'number' && d.banner.count > 0 ? { count: d.banner.count } : null;
      return true;
    case 'project_refresh':
      if (!rf.open) { if (d.ok) bridge.postMain({ type: 'refresh_cancel' }); return true; }   // closed while it was read
      rf.busy = false;
      if (!d.ok) { rf.error = asError(d.error); rf.detail = detailOf(d); return true; }
      rf.token = String(d.token || '');
      rf.project = String(d.project || '');
      rf.slots = Array.isArray(d.slots) ? d.slots : [];
      rf.fields = Array.isArray(d.fields) ? FIELDS.filter(f => d.fields.includes(f)) : [...FIELDS];
      rf.colours = Array.isArray(d.colours) ? d.colours : [];
      rf.names = Array.isArray(d.names) ? d.names : [];
      rf.repairs = [];
      return true;
    case 'project_refresh_done':
      rf.busy = false;
      if (!d.ok) { rf.error = asError(d.error); rf.detail = detailOf(d); return true; }
      rf.token = '';
      rf.saved = { path: String(d.path || ''), name: String(d.name || ''), count: Number(d.count) || 0, can_open: d.can_open === true };
      return true;
    case 'project_refresh_open':
      if (d.ok) { rf.opened = true; rf.error = ''; } else { rf.error = asError(d.error); rf.detail = detailOf(d); }
      return true;
  }
  return false;
}

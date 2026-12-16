import { BAMBU_EXT, linkSlot, type LivePrinter, type Tray } from './printers.ts';

type Row = { id: number | string; archived?: boolean };

/** Picker events use numbers. Never coerce a different identifier into the one being confirmed. */
export function traySpoolId(value: Tray['spool']): number | null {
  const id = Number(value);
  return Number.isSafeInteger(id) && id > 0 && String(id) === String(value) ? id : null;
}

/** The bridge can spell the same id as 413 or "413". A second active row makes the id
 * ambiguous, even if a later row seems a better match for the printer's report. */
export function traySpools<T extends Row>(rows: readonly T[]) {
  const active = new Map<string, T | null>();
  for (const row of rows) {
    if (row.archived || row.id == null) continue;
    const key = String(row.id);
    active.set(key, active.has(key) ? null : row);
  }
  return (id: Tray['spool']) => id == null ? null : active.get(String(id)) ?? null;
}

// Like liveSig, track the data across reads. A new list can replace every object,
// and printer progress alone does not change the assignment.
export function trayBindingKey(lv: LivePrinter, tray: Tray, spool: Row): string {
  return JSON.stringify([lv.id, lv.name, lv.bind, tray.slot, String(tray.spool ?? ''), tray.linked, tray.name, tray.type, tray.colour, { ...spool, id: String(spool.id) }]);
}

/** Look up the reported slot again after a question. A new live message replaces the trays. */
export function trayAt(lv: LivePrinter, slot: number): Tray | null {
  if (lv.bind === 'A' && slot === BAMBU_EXT) return lv.ext ?? null;
  for (const unit of lv.units) {
    const tray = unit.trays.find((_, i) => linkSlot(lv, unit, i) === slot);
    if (tray) return tray;
  }
  return null;
}

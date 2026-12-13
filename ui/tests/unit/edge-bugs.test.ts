// Edge cases that once broke: a date Spoolman can't read sorts last, and a printer's MMU gates stay its last unit.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { compareSpools, textOrder, type Spool } from '../../src/logic/spools.ts';
import { addUnit, type ManualPrinter } from '../../src/logic/printers.ts';

test('a spool whose date is unreadable sorts last, like one with none', () => {
  const bad: Spool = { id: 1, first_used: 'not a date' }, ok: Spool = { id: 2, first_used: '2026-01-02T00:00:00Z' };
  for (const dir of ['asc', 'desc'] as const) {
    assert.equal(compareSpools(bad, ok, 'first_used', dir), 1, dir);
    assert.equal(compareSpools(ok, bad, 'first_used', dir), -1, dir);
  }
  assert.deepEqual([bad, ok].sort((a, b) => compareSpools(a, b, 'last_used', 'asc')).map(s => s.id), [1, 2]);
  assert.equal(compareSpools({ id: 3, last_used: 'x' }, { id: 4 }, 'last_used', 'asc'), 0);
});

test('a unit added to a Klipper printer with MMU gates goes before the gates', () => {
  const p: ManualPrinter = { id: 'k', name: 'K', auto: true, kind: 'moonraker', units: [{ kind: 'tool', slots: [null] }, { kind: 'gate', slots: [null, null] }] };
  assert.deepEqual(addUnit(p, 'tool').units.map(u => u.kind), ['tool', 'tool', 'gate']);
  assert.deepEqual(addUnit(p, 'ext').units.map(u => u.kind), ['tool', 'ext', 'gate']);
  assert.deepEqual(addUnit(addUnit(p, 'ams'), 'tool').units.map(u => u.kind), ['tool', 'tool', 'ams', 'gate']);
});

test('names sort in the page language, not by code unit (SPL-120)', () => {
  const sp = (id: number, name: string): Spool => ({ id, filament: { name } });
  const names = (lang: string) => [sp(1, 'Zebra'), sp(2, 'Ärmel'), sp(3, 'Apfel'), sp(4, 'PLA 10'), sp(5, 'PLA 2')]
    .sort((a, b) => compareSpools(a, b, 'name', 'asc', new Map(), lang)).map(s => s.filament?.name);
  assert.deepEqual(names('de'), ['Apfel', 'Ärmel', 'PLA 2', 'PLA 10', 'Zebra']);
  assert.deepEqual(['Яблоко', 'Ёлка', 'Арбуз'].sort(textOrder('ru')), ['Арбуз', 'Ёлка', 'Яблоко']);
});

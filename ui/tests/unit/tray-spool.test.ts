import { test } from 'node:test';
import { pickSpools } from '../../src/logic/spools.ts';
import assert from 'node:assert/strict';
import { BAMBU_EXT, type LivePrinter } from '../../src/logic/printers.ts';
import { trayAt, trayBindingKey, traySpools } from '../../src/logic/traySpool.ts';

const blue = { id: 413, remaining_weight: 111, location: 'U1 T3' };
const coral = { id: 413, remaining_weight: 99, location: 'Box' };
const archived = { ...coral, archived: true };

test('pickers only offer the same unique active spool as the tray, in either order', () => {
  const spare = { id: 414, remaining_weight: 500 };
  for (const id of [413, '413']) {
    const other = { ...coral, id };
    for (const rows of [[blue, other], [other, blue]]) {
      assert.deepEqual(pickSpools([...rows, spare]).map(s => s.id), [414]);
    }
    for (const rows of [[archived, { ...blue, id }], [{ ...blue, id }, archived]]) {
      const result = pickSpools(rows);
      assert.equal(result.length, 1);
      assert.equal(result[0].remaining, 111);
    }
  }
});

test('a picker never converts a different string or an imprecise number into a valid spool id', () => {
  for (const id of ['0413', '413.0', ' 413', '4.13e2', 0, -1, 2 ** 53]) {
    assert.deepEqual(pickSpools([{ ...blue, id }, { id: 414 }]).map(s => s.id), [414]);
  }
});

test('a tray sees its one active row across id representations and archive order', () => {
  for (const id of [413, '413']) {
    const row = { ...blue, id };
    for (const rows of [[row], [archived, row], [row, archived]]) {
      const lookup = traySpools(rows);
      assert.equal(lookup(413), row);
      assert.equal(lookup('413'), row);
    }
  }
});

test('two or more active matches resolve to nothing, regardless of order or location', () => {
  const other = { ...blue, id: 414 };
  for (const id of [413, '413']) {
    const copy = { ...coral, id };
    for (const rows of [[blue, copy], [copy, blue], [blue, archived, copy, blue], [blue, blue]]) {
      const lookup = traySpools([...rows, other]);
      assert.equal(lookup(413), null);
      assert.equal(lookup('413'), null);
      assert.equal(lookup('414'), other);
    }
  }
});

test('missing and archived-only ids give no stock, and the next list can resolve again', () => {
  const lookup = traySpools([archived]);
  for (const id of [413, '413', null, undefined]) assert.equal(lookup(id), null);
  assert.equal(traySpools([blue])(null), null);
  assert.equal(traySpools([blue])('0413'), null);
  assert.equal(traySpools([blue, coral])(413), null);
  assert.equal(traySpools([blue])(413), blue);
});

test('read the current tray by its link slot, including multi-unit, HT and external slots', () => {
  const units = [{ id: 1, kind: 'ams', trays: [{}, { spool: '413' }] }, { id: 128, kind: 'ht', trays: [{ spool: 7 }] }];
  const printer: LivePrinter = { name: 'P', bind: 'A', units, ext: { spool: 8 } };
  assert.equal(trayAt(printer, 1), null);
  assert.equal(trayAt(printer, 5)?.spool, '413');
  assert.equal(trayAt(printer, 128)?.spool, 7);
  assert.equal(trayAt(printer, BAMBU_EXT)?.spool, 8);
  assert.equal(trayAt({ ...printer, bind: 'T', units: [units[0]] }, 1)?.spool, '413');
  assert.equal(trayAt({ ...printer, units: [] }, 5), null);
});

test('a question belongs to the same row and reported filament, independent of progress and id spelling', () => {
  const printer: LivePrinter = { id: 'u1', name: 'U1', bind: 'T', units: [] };
  const tray = { linked: 'u1control', spool: 413, name: 'Blue', remain: 37 };
  const key = trayBindingKey(printer, tray, blue);
  assert.equal(trayBindingKey(printer, { ...tray, spool: '413', remain: 36 }, { ...blue, id: '413' }), key);
  assert.notEqual(trayBindingKey(printer, tray, coral), key);
  assert.notEqual(trayBindingKey(printer, { ...tray, spool: 414 }, blue), key);
  assert.notEqual(trayBindingKey({ ...printer, name: 'Moved' }, tray, blue), key);
  assert.notEqual(trayBindingKey(printer, { ...tray, name: 'Green' }, blue), key);
  assert.notEqual(trayBindingKey({ ...printer, id: 'other' }, tray, blue), key);
});

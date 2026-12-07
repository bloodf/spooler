// Printer panel rules at their edges: unit and slot names, where each spool is, ids, units and addresses.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { addUnit, addressProblem, computeInUse, hostKey, liveSig, liveUnitName, MAX_UNITS, newPrinterId, slotName, takenIds, unitLabel,
  type LivePrinter, type ManualPrinter, type ManualUnit, type Words } from '../../src/logic/printers.ts';

const w: Words = { ace: 'ACE', holder: 'Holder', ams: 'AMS', ht: 'HT', ext: 'Ext', gate: 'Gates', gateN: n => `Gate ${n}`,
  slot: (u, n) => `${u} slot ${n}`, head: n => `T${n}`, externalShort: 'External' };
const unit = (kind: ManualUnit['kind'], n = 1): ManualUnit => ({ kind, slots: new Array(n).fill(null) });

test('manual unit names: heads, numbered AMS, HT numbered only when several, gates, external', () => {
  const p: ManualPrinter = { id: 'p', name: 'P', units: [unit('tool'), unit('tool'), unit('ams', 4), unit('ht'), unit('gate', 2), unit('ext')] };
  assert.deepEqual(p.units.map(u => unitLabel(p, u, w)), ['T1', 'T2', 'AMS 1', 'HT', 'Gates', 'Ext']);
  const two = { ...p, units: [unit('ht'), unit('ht')] };
  assert.deepEqual(two.units.map(u => unitLabel(two, u, w)), ['HT 1', 'HT 2']);
});

test('live slot names: external, toolheads, HT, AMS by the printer label', () => {
  const ams = { id: 0, kind: 'ams', trays: [] }, ht = { id: 1, kind: 'ht', trays: [] };
  const lv: LivePrinter = { name: 'X1', unit_label: 'AMS Lite', units: [ams] };
  assert.equal(slotName(lv, null, 0, false, w), 'External');
  assert.equal(slotName(lv, ams, 0, true, w), 'External');
  assert.equal(slotName({ ...lv, heads: true }, ams, 1, false, w), 'T2');
  assert.equal(slotName(lv, ht, 0, false, w), 'HT');
  assert.equal(slotName(lv, ams, 2, false, w), 'AMS Lite slot 3', 'one unit: the label alone');
  assert.equal(liveUnitName({ ...lv, unit_label: '', units: [ams, { ...ams, id: 1 }] }, ams, w), 'AMS 1');
  assert.equal(liveUnitName(lv, { id: '2', kind: 'ams', trays: [], source: 'ace' }, w), 'ACE 3', 'no box: the unit id');
});

test('in use: live printers first, then hand-set slots; empty slots and trays skipped', () => {
  const live: LivePrinter[] = [{ name: 'X1', unit_label: 'AMS', units: [{ id: 0, kind: 'ams', trays: [{ spool: 5 }, { spool: null }, {}] }], ext: { spool: '9' } },
    { name: 'Bare', units: undefined as any }];
  const cfg: ManualPrinter[] = [{ id: 'm', name: 'MK4', units: [unit('tool'), { kind: 'ams', slots: [null, '5', 7] }, { kind: 'ext', slots: ['8'] },
    { kind: 'gate', slots: [null, '11'] }, { kind: 'ht', slots: ['12'] }] }, { id: 'n', name: 'N', units: undefined as any }];
  cfg[0].units[0].slots[0] = 10;
  assert.deepEqual(Object.fromEntries(computeInUse(live, cfg, w)), {
    5: 'X1 · AMS slot 1', 9: 'X1 · External', 10: 'MK4 · T1', 7: 'MK4 · AMS 1 slot 3', 8: 'MK4 · External', 11: 'MK4 · Gate 2', 12: 'MK4 · HT' });
  assert.equal(computeInUse(null as any, null as any, w).size, 0);
  assert.deepEqual([...takenIds([cfg[0]])].sort(), ['10', '11', '12', '5', '7', '8']);
});

test('live signature changes with the state, and with age only when it turns stale', () => {
  assert.equal(liveSig([{ age: 3 }]), liveSig([{ age: 100 }]));
  assert.notEqual(liveSig([{ age: 3 }]), liveSig([{ age: 181 }]));
  assert.notEqual(liveSig([{ name: 'a' }]), liveSig([{ name: 'b' }]));
});

test('new printer ids: "p", the time and a random part, in base 36', () => {
  assert.equal(newPrinterId(0, 0), 'p00');
  assert.equal(newPrinterId(36, 0.9999), 'p10zz');
  assert.match(newPrinterId(), /^p[0-9a-z]+$/);
});

test('adding units: sorted by kind, one external at most, at most 8, unknown kinds refused', () => {
  const p: ManualPrinter = { id: 'p', name: 'P', units: [unit('ext')] };
  assert.deepEqual(addUnit(p, 'ams').units, [unit('ams', 4), unit('ext')]);
  assert.equal(addUnit(p, 'ext'), p);
  assert.equal(addUnit(p, 'gate'), p, 'gates come from withGates');
  const full = { ...p, units: new Array(MAX_UNITS).fill(unit('tool')) };
  assert.equal(addUnit(full, 'tool'), full);
});

test('addresses: host key, bad and taken, empty unlinks', () => {
  assert.equal(hostKey(' HTTPS://Printer.Local:8080// '), 'printer.local:8080');
  assert.equal(hostKey(undefined), '');
  const cfg: ManualPrinter[] = [{ id: 'a', name: 'A', type: 'prusalink', ip: 'http://10.0.0.5/', units: [] }, { id: 'b', name: 'B', units: [] }];
  assert.equal(addressProblem(cfg, 'b', 'prusalink', '   '), '');
  assert.equal(addressProblem(cfg, 'b', 'octoprint', '10.0.0.5'), 'taken');
  assert.equal(addressProblem(cfg, 'a', 'prusalink', '10.0.0.5'), '', 'its own address');
  assert.equal(addressProblem(cfg, 'b', 'prusalink', 'host:99/x'), 'bad');
  assert.equal(addressProblem(cfg, 'b', 'prusalink', 'h'.repeat(97)), 'bad');
  assert.equal(addressProblem(cfg, 'b', 'bambu', '10.0.0.9:80'), 'bad', 'Bambu takes a bare host');
  assert.equal(addressProblem(cfg, 'b', 'bambu', 'h'.repeat(65)), 'bad');
  assert.equal(addressProblem(cfg, 'b', 'bambu', '10.0.0.9'), '');
});

test('addresses: a port from 1 to 65535 only (Neon #32)', () => {
  const cfg: ManualPrinter[] = [];
  assert.equal(addressProblem(cfg, 'b', 'octoprint', 'printer.invalid:99999'), 'bad');
  assert.equal(addressProblem(cfg, 'b', 'octoprint', 'printer.invalid:0'), 'bad');
  assert.equal(addressProblem(cfg, 'b', 'octoprint', 'printer.invalid:65535'), '');
  assert.equal(addressProblem(cfg, 'b', 'prusalink', 'printer.invalid'), '');
});

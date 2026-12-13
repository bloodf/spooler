// Klipper printers' hand-set gates, the printers a slice can fill, and the preset-to-printer choice.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { addressProblem, amsPlace, BAMBU_EXT, fillable, linkSlot, nameTaken, liveUnitName, mapPresets, slotName, withGates, type LivePrinter, type ManualPrinter, type Words } from '../../src/logic/printers.ts';

const voron: ManualPrinter = { id: 'auto-v', name: 'Voron', auto: true, kind: 'moonraker', ip: 'http://v', units: [] };

test('gates: resized keeping the spools that stay, capped at 16, 0 removes them', () => {
  const four = withGates(voron, 4);
  assert.deepEqual(four.units, [{ kind: 'gate', slots: [null, null, null, null] }]);
  const set = { ...four, units: [{ kind: 'gate' as const, slots: ['1', null, '3', '4'] }] };
  assert.deepEqual(withGates(set, 2).units[0].slots, ['1', null]);
  assert.deepEqual(withGates(set, 6).units[0].slots, ['1', null, '3', '4', null, null]);
  assert.equal(withGates(set, 40).units[0].slots.length, 16);
  assert.deepEqual(withGates(set, 0).units, []);
  assert.deepEqual(voron.units, [], 'the printer itself is not changed');
});

test('fillable: network printers with an address and hand-set Klipper printers; never Bambu or printer-reported', () => {
  const cfg: ManualPrinter[] = [voron, { ...voron, id: 'auto-u1', managed: true }, { id: 'mk4', name: 'MK4', type: 'prusalink', ip: '10.0.0.5', units: [] },
    { id: 'o', name: 'Octo', type: 'octoprint', units: [] }, { id: 'x1', name: 'X1', type: 'bambu', ip: '10.0.0.7', units: [] }];
  assert.deepEqual(fillable(cfg).map(p => p.id), ['auto-v', 'mk4']);
});

test('live units: an Anycubic unit is named by its own source, other printers by their label', () => {
  const w: Words = { ace: 'ACE', holder: 'Spool holder', ams: 'AMS', ht: 'HT', ext: 'Ext', gate: 'Gate', gateN: n => `Gate ${n}`,
    slot: (u, n) => `${u} slot ${n}`, head: n => `T${n}`, externalShort: 'External' };
  const trays = [{}, {}, {}, {}];
  const kobra: LivePrinter = { name: 'Kobra', unit_label: '', bind: 'S', units: [
    { id: 0, kind: 'ams', source: 'ace', box: 0, trays }, { id: 2, kind: 'ams', source: 'ace', box: 2, trays }, { id: 3, kind: 'ams', source: 'holder', box: -1, trays: trays.slice(0, 3) }] };
  assert.deepEqual(kobra.units.map(u => liveUnitName(kobra, u, w)), ['ACE 1', 'ACE 3', 'Spool holder']);
  assert.equal(slotName(kobra, kobra.units[2], 1, false, w), 'Spool holder slot 2');
  const bambu: LivePrinter = { name: 'X1', unit_label: 'AMS 2 Pro', units: [{ id: 0, kind: 'ams', trays }] };
  assert.equal(slotName(bambu, bambu.units[0], 0, false, w), 'AMS 2 Pro slot 1');
  const two: LivePrinter = { name: 'P1', units: [{ id: 0, kind: 'ams', trays }, { id: 1, kind: 'ams', trays }] };
  assert.equal(liveUnitName(two, two.units[1], w), 'AMS 2');
});

test('link slots: holder after the ACE is S5, after ACE 2 it is S15, alone S1', () => {
  const trays = [{}, {}, {}, {}];
  const hub: LivePrinter = { name: 'K', bind: 'S', units: [{ id: 0, kind: 'ams', source: 'ace', box: 0, trays }, { id: 1, kind: 'ams', source: 'holder', box: -1, trays }] };
  assert.deepEqual([linkSlot(hub, hub.units[0], 0), linkSlot(hub, hub.units[1], 0), linkSlot(hub, hub.units[1], 2)], [0, 4, 6]);
  const multi: LivePrinter = { name: 'K', bind: 'S', units: [{ id: 3, kind: 'ams', source: 'holder', box: -1, trays }] };
  assert.equal(linkSlot(multi, multi.units[0], 2) + 1, 15);
  const alone: LivePrinter = { name: 'K', bind: 'S', units: [{ id: 0, kind: 'ams', source: 'holder', box: -1, trays }] };
  assert.equal(linkSlot(alone, alone.units[0], 0) + 1, 1);
  assert.equal(linkSlot({ name: 'U1', bind: 'T', units: [] }, { id: 0, kind: 'ams', trays }, 2), 2);
});

test('link slots: a Bambu tray is the printer\'s own number (AMS unit * 4 + slot, an HT its unit id)', () => {
  const trays = [{}, {}, {}, {}];
  const bambu: LivePrinter = { name: 'A1', bind: 'A', units: [{ id: 1, kind: 'ams', trays }, { id: 128, kind: 'ht', trays: [{}] }] };
  assert.deepEqual([linkSlot(bambu, bambu.units[0], 2), linkSlot(bambu, bambu.units[1], 0)], [6, 128]);
  assert.equal(BAMBU_EXT, 254);
});

test('presets: given to one printer, taken off another', () => {
  const map = { 'MK4 preset': 'mk4', 'Voron 0.4': 'auto-v' };
  assert.deepEqual(mapPresets(map, 'mk4', ['Voron 0.4']), { 'Voron 0.4': 'mk4' });
  assert.deepEqual(mapPresets(map, 'auto-v', []), { 'MK4 preset': 'mk4' });
});

test('addressProblem: a Bambu IP or host, a network host[:port] with http(s); typos and another printer\'s address refused', () => {
  const cfg: ManualPrinter[] = [voron, { id: 'p1', name: 'X1', ip: '10.0.0.5', units: [] }, { id: 'p2', name: 'MK4', type: 'prusalink', ip: '10.0.0.6:8080', units: [] }];
  assert.equal(addressProblem(cfg, 'p1', 'bambu', ''), '', 'empty unlinks');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', '10.0.0.5'), '', 'its own address');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', '10.0.0.9'), '');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', '10.0.0.9:80'), 'bad', 'no port for Bambu');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', 'http://10.0.0.9'), 'bad');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', '10.0 0.9'), 'bad');
  assert.equal(addressProblem(cfg, 'p2', 'prusalink', 'https://mk4.lan:8080/'), '');
  assert.equal(addressProblem(cfg, 'p2', 'octoprint', 'ftp://pi'), 'bad');
  assert.equal(addressProblem(cfg, 'p2', 'octoprint', 'pi:999999'), 'bad');
  assert.equal(addressProblem(cfg, 'p2', 'prusalink', 'http://10.0.0.5'), 'taken', 'the X1 has it');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', 'V'), 'taken', 'a printer found from the presets too, case ignored');
  assert.equal(addressProblem(cfg, 'p1', 'prusalink', '10.0.0.6:8080'), 'taken');
  assert.equal(addressProblem(cfg, 'p1', 'prusalink', '10.0.0.6:8081'), '', 'another port is another printer');
  // SPL-014: a preset's card that no link reached yields its address to a PrusaLink or OctoPrint printer, not to Bambu
  assert.equal(addressProblem(cfg, 'p2', 'octoprint', 'http://v', { 'auto-v': 'none' }), '');
  assert.equal(addressProblem(cfg, 'p2', 'octoprint', 'http://v', { 'auto-v': 'live' }), 'taken');
  assert.equal(addressProblem(cfg, 'p1', 'bambu', 'v', { 'auto-v': 'none' }), 'taken');
});

test('nameTaken: another printer\'s name, case ignored; its own and an empty name are free', () => {
  const cfg: ManualPrinter[] = [voron, { id: 'p1', name: 'X1', units: [] }];
  assert.equal(nameTaken(cfg, 'p1', ' voron '), true);
  assert.equal(nameTaken(cfg, 'p1', 'X1'), false);
  assert.equal(nameTaken(cfg, 'p1', ''), false);
  assert.equal(nameTaken(cfg, 'p1', 'Bench'), false);
});

test('Bambu Cloud links: AMS HT units are their own unit, only 254/255 is the external spool (SPL-071)', () => {
  assert.deepEqual(amsPlace(128, 0), { key: 128, slot: 0 });
  assert.deepEqual(amsPlace(129, 0), { key: 129, slot: 0 });
  assert.deepEqual(amsPlace(254, 0), { key: 'ext', slot: 0 });
  assert.deepEqual(amsPlace(255, 3), { key: 'ext', slot: 0 });
  assert.deepEqual(amsPlace('1', '2'), { key: 1, slot: 2 });
  assert.equal(amsPlace(0, 'x'), null);
});

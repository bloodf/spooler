// RFID offers, the editor preview and preset tuning at their edges.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { leftGrams, matchFilament, rfidPrefill, type RfidOffer } from '../../src/logic/rfid.ts';
import { filamentForm, previewFilament } from '../../src/logic/editor.ts';
import { basesFor, setTune } from '../../src/logic/presets.ts';

const OFFER: RfidOffer = { tag: 'T', printer: 'X1', unit: 0, slot: 0, type: 'PLA', name: 'PLA Basic', colours: ['FF0000'],
  remain: null, weight: null, diameter: null, nozzle: null };

test('an offer with nothing measured opens with no weights, 1.75 mm and no nozzle temperature', () => {
  assert.equal(leftGrams(OFFER), null);
  assert.equal(leftGrams({ ...OFFER, weight: 1000 }), null);
  assert.equal(leftGrams({ ...OFFER, remain: 40 }), null);
  assert.equal(leftGrams({ ...OFFER, weight: 1000, remain: 33.33 }), 333);
  const p = rfidPrefill({ ...OFFER, colours: [] });
  assert.deepEqual([p.filament.diameter, p.filament.settings_extruder_temp, p.filament.color_hex, p.spool], [1.75, null, null, { initial_weight: null, remaining_weight: null }]);
});

test('match: filaments with no id or no maker never match; one colour stored as a one-item list matches', () => {
  const base = { name: 'PLA Basic Red', material: 'PLA', vendor: { name: 'Bambu Lab' } };
  assert.equal(matchFilament([{ ...base, color_hex: 'ff0000' }], OFFER), null, 'no id');
  assert.equal(matchFilament([{ ...base, id: 1, vendor: undefined, color_hex: 'ff0000' }], OFFER), null);
  assert.equal(matchFilament([{ ...base, id: 2, multi_color_hexes: 'FF0000' }], OFFER), 2);
  assert.equal(matchFilament([{ ...base, id: 3, color_hex: 'FF0000', material: undefined }], OFFER), null);
});

test('preview: the form as the card draws it, trimmed, with undefined for what is not set', () => {
  const f = { ...filamentForm(undefined, []), vendor: ' Acme ', name: ' Red ', material: 'PLA ', colors: ['#ff0000'] };
  assert.deepEqual(previewFilament(f), { name: 'Red', material: 'PLA', vendor: { name: 'Acme' }, diameter: 1.75, color_hex: 'FF0000', multi_color_hexes: undefined, weight: undefined });
  const multi = previewFilament({ ...f, colors: ['#ff0000', '#00ff00'], diameter: null, weight: 1000 });
  assert.deepEqual([multi.color_hex, multi.multi_color_hexes, multi.diameter, multi.weight], [undefined, 'FF0000,00FF00', undefined, 1000]);
});

test('tuning: a non-finite number clears; bases skip presets without a type unless nothing fits', () => {
  assert.deepEqual(setTune({ PLA: { pressure_advance: 0.02 } }, 'PLA', 'pressure_advance', NaN), {});
  assert.deepEqual(setTune({}, 'PLA', 'parent', 'Generic PLA'), { PLA: { parent: 'Generic PLA' } });
  const parents = [{ name: 'Generic', type: '' }, { name: 'Generic PLA', type: 'PLA' }];
  assert.deepEqual(basesFor(parents, 'PLA Silk').map(p => p.name), ['Generic PLA']);
  assert.deepEqual(basesFor(parents, 'TPU').map(p => p.name), ['Generic', 'Generic PLA']);
});

test('match: an 8-digit RRGGBBAA or #-prefixed colour on either side matches the same 6-digit colour', () => {
  const base = { name: 'PLA Basic Red', material: 'PLA', vendor: { name: 'Bambu Lab' } };
  assert.equal(matchFilament([{ ...base, id: 4, color_hex: 'FF0000FF' }], OFFER), 4);
  assert.equal(matchFilament([{ ...base, id: 5, color_hex: '#ff0000' }], OFFER), 5);
  assert.equal(matchFilament([{ ...base, id: 6, color_hex: 'ff0000' }], { ...OFFER, colours: ['#FF0000FF'] }), 6);
  assert.equal(matchFilament([{ ...base, id: 7, multi_color_hexes: '#FF0000FF,00FF00' }], { ...OFFER, colours: ['FF0000', '00ff00ff'] }), 7);
  assert.equal(matchFilament([{ ...base, id: 8, color_hex: 'FF000080' }], OFFER), 8, 'alpha is not part of the colour');
  assert.equal(matchFilament([{ ...base, id: 9, color_hex: 'FF0001' }], OFFER), null);
});

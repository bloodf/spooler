// Spool list rules at their edges: odd Spoolman values, colours, sorting, stacks and groups.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { closestSpools, colorFamily, colourDiff, compareSpools, computeDupes, driedDays, driedOld, formatWeight, groupSpools, leftLabel,
  noteText, percentLeft, sortValue, spoolDirection, spoolDistance, spoolPaint, stackEntries, stackKey, swatchHex, tagUids, totals,
  type Spool } from '../../src/logic/spools.ts';

test('weights: unknown is "?", grams below 1 kg, kg with two decimals, exact grams in the locale', () => {
  assert.equal(formatWeight(null, false, 'en'), '?');
  assert.equal(formatWeight(999.6, false, 'en'), '1000 g');
  assert.equal(formatWeight(1500, false, 'de'), '1,50 kg');
  assert.equal(formatWeight(-2500, false, 'en'), '-2.50 kg');
  assert.equal(formatWeight(12345.4, true, 'en'), '12,345 g');
  assert.equal(formatWeight(12345.4, true, 'de'), '12.345 g');
});

test('percent left: of initial weight, else filament weight; clamped; unknown without both', () => {
  assert.equal(percentLeft({ id: 1, remaining_weight: 250, initial_weight: 1000 }), 25);
  assert.equal(percentLeft({ id: 1, remaining_weight: 250, initial_weight: null, filament: { weight: 500 } }), 50);
  assert.equal(percentLeft({ id: 1, remaining_weight: 2000, initial_weight: 1000 }), 100);
  assert.equal(percentLeft({ id: 1, remaining_weight: -10, initial_weight: 1000 }), 0);
  assert.equal(percentLeft({ id: 1, remaining_weight: 10, initial_weight: 0 }), null);
  assert.equal(percentLeft({ id: 1, initial_weight: 1000 }), null);
});

test('note: lot, comment on one line, own extra fields; Spooler fields, objects and empties left out; settings hide each', () => {
  const s: Spool = { id: 1, lot_nr: 'L7', comment: ' a\n  b ', extra: { mine: '"x"', n: '3', obj: '{"a":1}', nul: 'null', blank: '""', plain: 'raw text', dried: '"2026-01-01"' } };
  assert.equal(noteText(s, {}, ['dried']), 'Lot L7 · a b · mine: x · n: 3 · plain: raw text');
  assert.equal(noteText(s, { lot_nr: false, comment: false, extra_fields: false }, []), '');
  assert.equal(noteText({ id: 2, lot_nr: '9' }, {}, [], v => `#${v}`), '#9');
  assert.equal(noteText({ id: 3 }, {}, []), '');
});

test('dried: whole days since the stored date, never negative; unreadable is none', () => {
  const now = new Date(2026, 11, 4, 15).getTime();
  assert.equal(driedDays({ id: 1, extra: { dried: '"2026-12-01T10:00:00"' } }, now), 3);
  assert.equal(driedDays({ id: 1, extra: { dried: '2026-12-04' } }, now), 0, 'plain text, not JSON');
  assert.equal(driedDays({ id: 1, extra: { dried: '"2027-01-01"' } }, now), 0);
  assert.equal(driedDays({ id: 1, extra: { dried: '"soon"' } }, now), null);
  assert.equal(driedDays({ id: 1, extra: {} }, now), null);
  assert.equal(driedDays({ id: 1 }, now), null);
  assert.equal(typeof driedDays({ id: 1, extra: { dried: '"2020-01-01"' } }), 'number');
  // SPL-035: an instant (Spoolman's form: local midnight stored in UTC) is the local day; Spooler's own day stays.
  const local = new Date(2026, 11, 2, 0, 0, 0);
  assert.equal(driedDays({ id: 1, extra: { dried: JSON.stringify(new Date(local.getTime() + 60000).toISOString()) } }, now), 2);
  assert.equal(driedDays({ id: 1, extra: { dried: '"2026-12-02T00:00:00+00:00"' } }, now), 2);
  assert.ok(driedOld({ id: 1, dry_days: 5 }, 6));
  assert.ok(!driedOld({ id: 1, dry_days: 5 }, 5));
  assert.ok(!driedOld({ id: 1 }, 99), 'no limit set');
});

test('tag uids: rfid_tags else tags; strings, uid or id; junk dropped', () => {
  assert.deepEqual(tagUids({ id: 1, rfid_tags: ['a', { uid: 'b' }, { id: 'c' }, null, {}, ''] }), ['a', 'b', 'c']);
  assert.deepEqual(tagUids({ id: 1, tags: ['t'] }), ['t']);
  assert.deepEqual(tagUids({ id: 1, tags: 'x' as any }), []);
  assert.deepEqual(tagUids({ id: 1 }), []);
});

test('colour family of every hue, and the greys', () => {
  const fam = (h: string) => colorFamily({ color_hex: h });
  const cases: [string, string][] = [['000000', 'black'], ['2a2a30', 'black'], ['ffffff', 'white'], ['808080', 'gray'], ['e5484d', 'red'],
    ['ffb0c0', 'pink'], ['f5852a', 'orange'], ['8d5a3b', 'brown'], ['f5d90a', 'yellow'], ['46a758', 'green'], ['3e63dd', 'blue'],
    ['8e4ec6', 'purple'], ['e93d82', 'pink'], ['ff0010', 'red']];
  for (const [h, f] of cases) assert.equal(fam(h), f, h);
  assert.equal(colorFamily({ multi_color_hexes: 'ff0000,00ff00' }), 'multi');
  assert.equal(colorFamily({ color_hex: 'nope' }), '');
  assert.equal(colorFamily({}), '');
  assert.equal(swatchHex('#ABCDEF99'), '#ABCDEF');
});

test('closest spools by colour distance, multi-colour by its nearest colour, unknown colours left out, at most 12', () => {
  assert.equal(colourDiff('#000000', 'ffffff')?.toFixed(1), '441.7');
  assert.equal(colourDiff('', 'fff000'), null);
  const red: Spool = { id: 1, filament: { color_hex: 'ff0000' } }, multi: Spool = { id: 2, filament: { multi_color_hexes: '0000ff,fe0000' } };
  const none: Spool = { id: 3 }, green: Spool = { id: 4, filament: { color_hex: '00ff00' } };
  assert.equal(spoolDistance(multi, 'ff0000'), 1);
  assert.equal(spoolDistance(none, 'ff0000'), null);
  assert.deepEqual(closestSpools([green, none, multi, red], 'ff0000').map(s => s.id), [1, 2, 4]);
  const many = Array.from({ length: 20 }, (_, i) => ({ id: i, filament: { color_hex: 'ff0000' } }));
  assert.equal(closestSpools(many, 'ff0000').length, 12);
});

test('sort values for every column; missing last both ways; plate order', () => {
  const a: Spool = { id: 1, filament: { name: 'B', material: 'PLA', vendor: { name: 'X' } }, location: 'Shelf', remaining_weight: 5, used_weight: 1, first_used: '2026-01-01', last_used: '2026-02-01' };
  const b: Spool = { id: 2 };
  const plate = new Map([[1, 0]]);
  const want: Record<string, unknown> = { name: 'b', material: 'pla', vendor: 'x', location: 'shelf', remaining: 5, used: 1, plate: 0 };
  for (const [k, v] of Object.entries(want)) { assert.equal(sortValue(a, k as any, plate), v, k); assert.equal(sortValue(b, k as any, plate), null, k); }
  assert.equal(sortValue(a, 'first_used', plate), Date.parse('2026-01-01'));
  assert.equal(sortValue(a, 'nope' as any, plate), null);
  assert.equal(compareSpools(a, b, 'name', 'desc'), -1);
  assert.equal(compareSpools(b, a, 'name', 'asc'), 1);
  assert.equal(compareSpools(b, b, 'name', 'asc'), 0);
  const c: Spool = { id: 3, remaining_weight: 9 };
  assert.equal(compareSpools(a, c, 'remaining', 'asc'), -1);
  assert.equal(compareSpools(a, c, 'remaining', 'desc'), 1);
  assert.equal(compareSpools(c, a, 'remaining', 'asc'), 1);
  assert.equal(compareSpools(c, a, 'remaining', 'desc'), -1);
  assert.equal(compareSpools(a, a, 'remaining', 'asc'), 0);
  assert.equal(compareSpools(a, c, 'plate', 'asc'), 0, 'no plate order given: none on the plate');
  assert.equal(compareSpools(a, c, 'plate', 'asc', plate), -1);
});

test('duplicates: same filament, not archived, known weight', () => {
  const f = { id: 7 };
  const d = computeDupes([{ id: 1, filament: f, remaining_weight: 100 }, { id: 2, filament: f, remaining_weight: 50 },
    { id: 3, filament: f, remaining_weight: 10, archived: true }, { id: 4, filament: f }, { id: 5, remaining_weight: 1 }]);
  assert.deepEqual([...d], [[7, { count: 2, total: 150 }]]);
});

test('stacks: same maker, name, material and colours fold together; loaded first; single spools stay spools', () => {
  const pla = { vendor: { name: 'Acme' }, name: 'Basic', material: 'PLA', color_hex: '#FF0000' };
  const s1: Spool = { id: 1, filament: pla }, s2: Spool = { id: 2, filament: { ...pla, color_hex: 'ff0000' } }, s3: Spool = { id: 3, filament: { multi_color_hexes: 'ff0000,00ff00' } };
  assert.equal(stackKey(s1), stackKey(s2));
  assert.equal(stackKey(s3), 'stack||||#ff0000,#00ff00');
  assert.equal(stackKey({ id: 4 }), 'stack||||');
  assert.deepEqual(stackEntries([s1, s2], false, () => false).map(e => e.key), ['s:1', 's:2']);
  const [st, one] = stackEntries([s1, s3, s2], true, s => s.id === 2);
  assert.equal(st.kind, 'stack');
  assert.deepEqual(st.kind === 'stack' && [st.items.map(s => s.id), st.used], [[2, 1], 1]);
  assert.deepEqual(one, { kind: 'spool', key: 's:3', spool: s3 });
});

test('totals: sums of what is known; percent only with both', () => {
  assert.deepEqual(totals([{ id: 1, remaining_weight: 250, initial_weight: 1000 }, { id: 2, remaining_weight: 250, filament: { weight: 1000 } }]),
    { percent: 25, remaining: 500, original: 2000 });
  assert.deepEqual(totals([{ id: 1, remaining_weight: 5 }]), { percent: null, remaining: 5, original: null });
  assert.deepEqual(totals([{ id: 1, initial_weight: 0, remaining_weight: 0 }]), { percent: null, remaining: 0, original: 0 });
  assert.deepEqual(totals([]), { percent: null, remaining: null, original: null });
});

test('groups: by location (largest first), material or maker (by name); unknown labelled', () => {
  const unknown = { location: '?loc', material: '?mat', vendor: '?ven' };
  const sp: Spool[] = [{ id: 1, location: 'b', filament: { material: 'PLA', vendor: { name: 'Z' } } }, { id: 2, location: 'A' },
    { id: 3, location: 'A', filament: { material: 'abs' } }];
  assert.deepEqual(groupSpools(sp, 'location', unknown).map(g => [g.label, g.items.length]), [['A', 2], ['b', 1]]);
  assert.deepEqual(groupSpools(sp.slice(0, 2), 'location', unknown).map(g => g.label), ['A', 'b']);
  assert.deepEqual(groupSpools(sp, 'material', unknown).map(g => g.label), ['?mat', 'abs', 'PLA']);
  assert.deepEqual(groupSpools(sp, 'vendor', unknown).map(g => g.label), ['?ven', 'Z']);
});

test('paint, direction and the left label', () => {
  assert.deepEqual(spoolPaint({ multi_color_hexes: 'ff0000,00ff00' }), { color: '#ff0000', colors: ['#ff0000', '#00ff00'] });
  assert.deepEqual(spoolPaint({ multi_color_hexes: '00ff00' }), { color: '#00ff00', colors: null });
  assert.deepEqual(spoolPaint({ color_hex: 'abcdef', multi_color_hexes: '00ff00' }), { color: '#abcdef', colors: null });
  assert.deepEqual(spoolPaint({}), { color: null, colors: null });
  assert.equal(spoolDirection({ multi_color_direction: 'longitudinal' }), 'longitudinal');
  assert.equal(spoolDirection({}), 'coaxial');
  assert.equal(leftLabel(null, null, 'grams', false, 'en'), '—');
  assert.equal(leftLabel(undefined, 40, 'grams', false, 'en'), '40%');
  assert.equal(leftLabel(400, 40, 'percent', false, 'en'), '40%');
  assert.equal(leftLabel(400, null, 'percent', false, 'en'), '400 g');
  assert.equal(leftLabel(400, 40, 'both', false, 'en'), '400 g');
});

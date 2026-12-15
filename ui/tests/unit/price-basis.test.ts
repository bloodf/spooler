import { test } from 'node:test';
import assert from 'node:assert/strict';
import { originalWeight, spoolPricePerKg } from '../../src/logic/spools.ts';

const spool = { id: 7, initial_weight: 750, remaining_weight: 125, filament: { price: 90, weight: 1000 } };

test('price basis: filament rate is independent of spool fill and balance', () => {
  assert.equal(spoolPricePerKg(spool), 90);
  assert.equal(spoolPricePerKg({ ...spool, price: null, initial_weight: 1500, remaining_weight: 50 }), 90);
  assert.equal(spoolPricePerKg({ ...spool, initial_weight: 1000, filament: { weight: 750, price: 67.5 } }), 90);
  assert.equal(originalWeight(spool), 750);
});

test('price basis: purchase, free and missing are distinct', () => {
  assert.equal(spoolPricePerKg({ ...spool, price: 60 }), 80);
  assert.equal(spoolPricePerKg({ ...spool, price: 0 }), 0);
  assert.equal(spoolPricePerKg({ ...spool, price: 60, initial_weight: null }), 60);
  assert.equal(spoolPricePerKg({ ...spool, price: 60, initial_weight: 0 }), 60);
  assert.equal(spoolPricePerKg({ id: 1, filament: { price: 0, weight: 750 } }), 0);
  assert.equal(spoolPricePerKg({ id: 1, initial_weight: 750 }), null);
  assert.equal(spoolPricePerKg({ id: 1, price: 0 }), null);
});

test('price basis: malformed numbers cannot produce a displayed rate', () => {
  for (const bad of [-1, NaN, Infinity, true as unknown as number, '20' as unknown as number]) {
    assert.equal(spoolPricePerKg({ ...spool, price: bad }), null);
    assert.equal(spoolPricePerKg({ ...spool, price: 60, initial_weight: bad }), null);
    assert.equal(spoolPricePerKg({ ...spool, filament: { price: 90, weight: bad } }), null);
    assert.equal(spoolPricePerKg({ ...spool, filament: { price: bad, weight: 1000 } }), null);
  }
  assert.equal(spoolPricePerKg({ id: 1, price: 10, initial_weight: 1e-310 }), null);
});

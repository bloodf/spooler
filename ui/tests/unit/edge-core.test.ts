// The decimal key and paste handlers, and what counts as the user being busy, with stand-ins for the DOM.
import { test, mock } from 'node:test';
import assert from 'node:assert/strict';
import { decimalKeys } from '../../src/core/decimal.ts';
import { autoRefresh, cleanEvery, nextDelayS, userBusy } from '../../src/core/autorefresh.ts';

class FakeKey extends Event { key: string; constructor(type: string, init: { key: string; bubbles?: boolean; cancelable?: boolean }) { super(type, init); this.key = init.key; } }

function field(value: string) {
  const input = new EventTarget() as EventTarget & { value: string };
  input.value = value;
  const typed: string[] = [];
  input.addEventListener('keypress', e => typed.push((e as FakeKey).key));
  return { input, typed };
}
const event = (target: EventTarget | null, more: Record<string, unknown>) => {
  const e = { target, prevented: false, stopped: false, preventDefault() { this.prevented = true; }, stopPropagation() { this.stopped = true; }, ...more };
  return e as any;
};

test('decimal keys: "." types the language sign once; pastes type the language sign; anything else is left alone', (t) => {
  (globalThis as any).KeyboardEvent = FakeKey;
  t.after(() => { delete (globalThis as any).KeyboardEvent; });
  let locale = 'de';
  const keys = decimalKeys(() => locale);
  const f = field('2');
  const dot = event(f.input, { key: '.' });
  keys.onKeypress(dot);
  assert.deepEqual([f.typed, dot.prevented, dot.stopped], [[','], true, true]);
  const digit = event(f.input, { key: '5' });
  keys.onKeypress(digit);
  assert.deepEqual([f.typed, digit.prevented], [[','], false]);
  const paste = event(f.input, { clipboardData: { getData: () => ' 12.5 ' } });
  keys.onPaste(paste);
  assert.deepEqual([f.typed.join(''), paste.prevented], [',12,5', true]);
  locale = 'en';
  const grouped = event(f.input, { clipboardData: { getData: () => '1,500' } });
  keys.onPaste(grouped);
  assert.equal(grouped.prevented, false);
  const noData = event(f.input, {});
  keys.onPaste(noData);
  assert.equal(noData.prevented, false);
  const noTarget = event(null, { clipboardData: { getData: () => '2.5' } });
  keys.onPaste(noTarget);
  assert.equal(noTarget.prevented, false);
});

test('busy: a focused field inside a form, or an open dialog or overlay', () => {
  const doc = (active: unknown, overlay: boolean) => ({ activeElement: active, querySelector: () => (overlay ? {} : null) }) as unknown as Document;
  const el = (tagName: string, inForm: boolean) => ({ tagName, closest: () => (inForm ? {} : null) });
  assert.equal(userBusy(doc(el('INPUT', true), false)), true);
  assert.equal(userBusy(doc(el('TEXTAREA', true), false)), true);
  assert.equal(userBusy(doc(el('INPUT', false), false)), false, 'a search box is not a form');
  assert.equal(userBusy(doc(el('BUTTON', true), false)), false);
  assert.equal(userBusy(doc(null, true)), true);
  assert.equal(userBusy(doc(null, false)), false);
});

test('timer setting and backoff edges', () => {
  for (const bad of [5, 301, 12.5, '30', null, undefined, -10]) assert.equal(cleanEvery(bad), 30, String(bad));
  assert.equal(cleanEvery(0), 0);
  assert.equal(cleanEvery(300), 300);
  assert.equal(nextDelayS(30, 0), 30);
  assert.equal(nextDelayS(30, 1000), 300);
});

test('a read that throws counts as a failure; off (0) never arms; restart and stop', async (t) => {
  mock.timers.enable({ apis: ['setTimeout'] });
  t.after(() => mock.timers.reset());
  const fns = new Set<() => void>();
  const doc = { hidden: false, addEventListener: (_: string, f: () => void) => fns.add(f), removeEventListener: (_: string, f: () => void) => fns.delete(f) };
  let every = 10, reads = 0;
  const auto = autoRefresh({ doc, every: () => every, load: async () => { reads++; throw new Error('down'); } });
  mock.timers.tick(10_000); for (let i = 0; i < 5; i++) await Promise.resolve();
  assert.deepEqual([reads, auto.failures], [1, 1]);
  every = 0; auto.restart(); mock.timers.tick(600_000);
  assert.equal(reads, 1, 'off');
  fns.forEach(f => f()); for (let i = 0; i < 5; i++) await Promise.resolve();
  assert.equal(reads, 1, 'showing again does not read while off');
  auto.stop();
  assert.equal(fns.size, 0);
});

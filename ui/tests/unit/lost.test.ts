// Waiting flags give up when the plugin never answers (SPL-073).
import { test, mock } from 'node:test';
import assert from 'node:assert/strict';
import { reactive } from 'vue';
import { whenLost } from '../../src/core/lost.ts';

test('a flag still set after the wait is cleared; an answer in time or a new wait is not', () => {
  mock.timers.enable({ apis: ['setTimeout'] });
  const s = reactive({ busy: '' as string });
  let lost = 0;
  whenLost(() => s.busy, () => { lost++; s.busy = ''; }, 30_000);
  s.busy = 'a';
  mock.timers.tick(20_000);
  s.busy = '';                       // answered in time
  mock.timers.tick(20_000);
  assert.equal(lost, 0);
  s.busy = 'b';
  mock.timers.tick(20_000);
  s.busy = 'c';                      // another wait starts its own 30 s
  mock.timers.tick(20_000);
  assert.equal(lost, 0);
  mock.timers.tick(10_000);
  assert.equal(lost, 1);
  assert.equal(s.busy, '', 'the control works again');
  mock.timers.reset();
});

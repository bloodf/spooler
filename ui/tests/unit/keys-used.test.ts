// Every key the page sources name exists in the catalogue (SPL-126). Static t('…') keys are also type-checked (MessageKey);
// tn('…') bases, tMaybe keys and the fixed prefixes of `…${x}` keys are plain strings, so only this test catches a typo there.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readdirSync, readFileSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { en } from '../../src/core/messages.ts';

const SRC = fileURLToPath(new URL('../../src/', import.meta.url));
const files = (dir: string): string[] => readdirSync(dir).flatMap(f => {
  const p = join(dir, f);
  return statSync(p).isDirectory() ? files(p) : /\.(vue|ts)$/.test(f) && !/messages/.test(f) ? [p] : [];
});
const keys = new Set(Object.keys(en));
const text = files(SRC).map(f => readFileSync(f, 'utf8')).join('\n');

test('every static t() key exists', () => {
  const used = [...text.matchAll(/\bt\('([\w.-]+)'/g)].map(m => m[1]);
  assert.ok(used.length > 300, 'the scan found the calls: ' + used.length);
  assert.deepEqual([...new Set(used.filter(k => !keys.has(k)))], []);
});

test('every tn() base has its _one and _other texts', () => {
  const bases = [...text.matchAll(/\btn\('([\w.-]+)'/g)].map(m => m[1]);
  assert.ok(bases.length > 10, 'the scan found the calls: ' + bases.length);
  assert.deepEqual([...new Set(bases.filter(b => !keys.has(`${b}_one`) || !keys.has(`${b}_other`)))], []);
});

test('every dynamic key prefix (`set.weight.${v}`) names some key', () => {
  const prefixes = [...text.matchAll(/\bt\(`([\w.-]+\.)\$\{/g)].map(m => m[1]);
  assert.ok(prefixes.length > 3, 'the scan found the calls: ' + prefixes.length);
  assert.deepEqual([...new Set(prefixes.filter(p => ![...keys].some(k => k.startsWith(p))))], []);
});

// The page's strings and locale rules, run directly in Node (node --test, type stripping). The page tests
// drive the built page in each language for a few scenarios; these cover every key in all nine.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { en, ptBR } from '../../src/core/messages.ts';
import { es } from '../../src/core/messages-es.ts';
import { de } from '../../src/core/messages-de.ts';
import { zhCN } from '../../src/core/messages-zh.ts';
import { pl, plPlurals } from '../../src/core/messages-pl.ts';
import { ru, ruPlurals } from '../../src/core/messages-ru.ts';
import { fr } from '../../src/core/messages-fr.ts';
import { tr } from '../../src/core/messages-tr.ts';
import { LOCALES, formatMoney, formatNumber, interpolate, isLocale, normalizeLocale, pluralKey, resolveLocale } from '../../src/core/i18n-core.ts';
import { formatWeight } from '../../src/logic/spools.ts';

const dicts: Record<string, Record<string, string>> = { 'pt-BR': ptBR, es, de, 'zh-CN': zhCN, pl, ru, fr, tr };
const params = (text: string) => [...text.matchAll(/\{(\w+)\}/g)].map(m => m[1]).sort();
const english = en as Record<string, string>;

test('every language the page offers has a dictionary', () => {
  assert.deepEqual(['en', ...Object.keys(dicts)].sort(), [...LOCALES].sort());
});

for (const [lang, dict] of Object.entries(dicts)) {
  test(`${lang}: every key has a text, and no extra ones`, () => {
    assert.deepEqual(Object.keys(dict).sort(), Object.keys(en).sort());
  });
  test(`${lang}: pressure advance is worded the same in the calibration list and the presets list`, () => {
    assert.equal(dict['presets.key.pressure_advance'], dict['cal.key.pressure_advance']);
  });
  test(`${lang}: the same placeholders as English`, () => {
    // Russian _one also covers 21, 31…, and Portuguese, French and Turkish _one cover 0, so they take the count like _other does
    // (Turkish _one and _other are written the same: the noun stays singular after any number).
    const want = (k: string) => params(english[lang === 'ru' && k.endsWith('_one') ? `${k.slice(0, -4)}_other` : k]).join();
    const other = (k: string) => params(english[k.endsWith('_one') ? `${k.slice(0, -4)}_other` : k]).join();
    const ok = (k: string) => want(k) === params(dict[k]).join() || ((lang === 'pt-BR' || lang === 'fr' || lang === 'tr') && other(k) === params(dict[k]).join());
    assert.deepEqual(Object.keys(en).filter(k => !ok(k)), []);
  });
  test(`${lang}: no text is empty`, () => {
    for (const [k, v] of Object.entries(dict)) assert.ok(v.trim(), `${lang} ${k} is empty`);
  });
}

test('no English text is empty', () => {
  for (const [k, v] of Object.entries(en)) assert.ok(v.trim(), `en ${k} is empty`);
});

// Product, protocol and unit names, and words the language shares with English. Anything else that equals the
// English text was left untranslated by accident.
const NAMES = ['lang.en', 'lang.pt-BR', 'lang.es', 'lang.de', 'lang.zh-CN', 'lang.pl', 'lang.ru', 'lang.fr', 'lang.tr', 'printer.ace', 'printer.ams', 'printer.ht', 'printer.addAms', 'printer.addHt', 'link.button', 'ofd.title'];
// "Gate" is the MMU's own word (Happy Hare, ERCF): Spanish and German keep it.
const GATE = ['printer.gateN'];
// "{n} s": seconds are written the same way.
const UNIT = ['set.refreshOption'];
const SAME: Record<string, string[]> = {
  es: [...NAMES, ...GATE, ...UNIT, 'common.ok', 'status.errorPrefix', 'filters.material', 'disp.material', 'disp.head_material', 'spool.rfid', 'progress.hm', 'progress.m', 'stats.materialsN_one', 'set.page.general',
    'bambu.global', 'bambu.china'],
  de: [...NAMES, ...GATE, ...UNIT, 'common.ok', 'filters.material', 'disp.material', 'disp.head_material', 'spool.rfid', 'progress.hm', 'progress.m',
    'colour.orange', 'bambu.region', 'bambu.global', 'bambu.china', 'link.live', 'usage.slot', 'printer.extruder', 'editor.tabFilament', 'presets.mode.filament'],
  'zh-CN': NAMES,
  // Pressure advance stays in English, as in OrcaSlicer's Polish translation; Z-hop, Region and Slot are Polish too.
  pl: [...NAMES, ...UNIT, 'common.ok', 'spool.rfid', 'progress.hm', 'progress.m', 'cal.key.filament_z_hop', 'cal.key.pressure_advance',
    'presets.key.pressure_advance', 'bambu.region', 'usage.slot', 'printer.slotN', 'stats.waste.model', 'editor.tabFilament'],
  // Pressure advance and Z-hop stay in English: the terms Russian-speaking printer owners use.
  ru: [...NAMES, 'common.ok', 'spool.rfid', 'cal.key.filament_z_hop', 'cal.key.pressure_advance', 'presets.key.pressure_advance'],
  // French shares these words with English: Messages, Orange, Note, Date, Source, Badges, Calibration, Filament, Lot, Supports, Stats.
  fr: [...NAMES, ...UNIT, 'common.ok', 'progress.hm', 'progress.m', 'status.region', 'colour.orange', 'menu.noteLabel', 'stats.col.date',
    'set.page.source', 'set.displayBadges', 'stats.waste.calibration', 'editor.tabFilament', 'presets.mode.filament', 'spool.lot', 'stats.waste.support',
    'nav.stats', 'set.stats'],
  // Turkish shares RFID, Model and Filament with English.
  tr: [...NAMES, 'spool.rfid', 'stats.waste.model', 'presets.mode.filament', 'editor.tabFilament'],
};
for (const [lang, allowed] of Object.entries(SAME)) {
  test(`${lang}: nothing is left in English`, () => {
    assert.deepEqual(Object.keys(en).filter(k => dicts[lang][k] === english[k]).sort(), [...allowed].sort());
  });
}

test('zh-CN: Chinese text with Chinese punctuation', () => {
  const han = /[一-鿿]/;
  for (const [k, v] of Object.entries(zhCN)) {
    // "at 10:42" is just the time, "640 g of 1,000 g" is "640 g / 1,000 g" and RFID is RFID.
    if (NAMES.includes(k) || ['age.at', 'weight.of', 'spool.rfid'].includes(k)) continue;
    assert.ok(han.test(v), `zh-CN ${k} has no Chinese text: ${v}`);
    // A Latin comma, colon, semicolon, question mark or sentence full stop right after a Chinese character.
    assert.ok(!/[一-鿿][,:;?!]|[一-鿿]\.(\s|$)/.test(v), `zh-CN ${k} has Latin punctuation: ${v}`);
  }
});

test('the language names are written in their own language everywhere', () => {
  for (const dict of [english, ...Object.values(dicts)]) {
    assert.deepEqual([dict['lang.en'], dict['lang.pt-BR'], dict['lang.es'], dict['lang.de'], dict['lang.zh-CN'], dict['lang.pl'], dict['lang.ru'], dict['lang.fr'], dict['lang.tr']],
      ['English', 'Português (Brasil)', 'Español', 'Deutsch', '简体中文', 'Polski', 'Русский', 'Français', 'Türkçe']);
  }
});

// Manrope, the page's font, has U+00A0 but neither U+202F (narrow no-break space) nor Ÿ: French spacing uses U+00A0.
test('fr: French spacing with a no-break space before : ; ? ! and inside « », never U+202F or Ÿ', () => {
  for (const [k, v] of Object.entries(fr)) {
    assert.ok(!/[\u202fŸ]/.test(v), `fr ${k} has U+202F or Ÿ: ${v}`);
    assert.ok(!/ [:;?!]/.test(v), `fr ${k} has a breaking space before : ; ? or !: ${v}`);
    // "Spooler: Keep Slots Synced" is the name of OrcaSlicer's menu entry, shown as it is.
    assert.ok(!/[\p{L}\p{N})}»][;?!]|[\p{L})}»]:\s/u.test(v.replace('Spooler: Keep', '')), `fr ${k} lacks the space before : ; ? or !: ${v}`);
    assert.ok(!/«(?!\u00a0)|(?<!\u00a0)»/.test(v), `fr ${k} has « » without no-break spaces: ${v}`);
    assert.ok(!/\} %/.test(v), `fr ${k} has a breaking space before %: ${v}`);
  }
});

test('locale tags', () => {
  assert.equal(normalizeLocale('pt_BR'), 'pt-BR');
  assert.equal(normalizeLocale('PT'), 'pt-BR');
  assert.equal(normalizeLocale('en-GB'), 'en');
  assert.equal(normalizeLocale('es'), 'es');
  assert.equal(normalizeLocale('es_ES'), 'es');
  assert.equal(normalizeLocale('es-MX'), 'es');
  assert.equal(normalizeLocale('de'), 'de');
  assert.equal(normalizeLocale('de_DE'), 'de');
  assert.equal(normalizeLocale('de-AT'), 'de');
  assert.equal(normalizeLocale('zh_CN'), 'zh-CN');
  assert.equal(normalizeLocale('zh-Hans-CN'), 'zh-CN');
  assert.equal(normalizeLocale('zh'), 'zh-CN');
  assert.equal(normalizeLocale('zh_TW'), 'zh-CN', 'Traditional Chinese takes the Simplified page, not English');
  for (const code of ['pl', 'pl_PL', 'pl-PL', 'PL']) assert.equal(normalizeLocale(code), 'pl', code);
  for (const code of ['ru', 'ru_RU', 'ru-RU', 'RU']) assert.equal(normalizeLocale(code), 'ru', code);
  for (const code of ['fr', 'fr_FR', 'fr-FR', 'fr-CA', 'fr_BE', 'FR']) assert.equal(normalizeLocale(code), 'fr', code);
  for (const code of ['tr', 'tr_TR', 'tr-TR', 'TR']) assert.equal(normalizeLocale(code), 'tr', code);
  assert.equal(normalizeLocale('nl_NL'), null);
  assert.equal(normalizeLocale('ja'), null);
  assert.equal(normalizeLocale('desktop'), null, 'only the language subtag counts, not a prefix');
  assert.equal(normalizeLocale(''), null);
  assert.equal(normalizeLocale(42), null);
});

// The same cases as tests/test_i18n.py (test_auto_language_matches_the_page): page and Python texts agree.
const AUTO_CASES: [unknown, string][] = [['pt_BR', 'pt-BR'], ['es_ES', 'es'], ['de', 'de'], ['zh_CN', 'zh-CN'], ['zh_TW', 'zh-CN'], ['pl_PL', 'pl'], ['ru_RU', 'ru'], ['fr_FR', 'fr'], ['fr-CA', 'fr'], ['tr_TR', 'tr'], ['tr-TR', 'tr'], ['tr', 'tr'], ['en_GB', 'en'],
  ['ja_JP', 'en'], ['ko', 'en'], ['', 'en'], [null, 'en']];

test('explicit choice, then the host language, then English (never the browser)', () => {
  for (const [host, want] of AUTO_CASES) assert.equal(resolveLocale('auto', host), want, String(host));
  for (const pref of ['en', 'es', 'de', 'zh-CN', 'pl', 'ru', 'fr', 'tr'] as const) assert.equal(resolveLocale(pref, 'pt_BR'), pref, 'the manual choice wins');
});

test('a saved choice is only taken when the page has that language', () => {
  for (const l of LOCALES) assert.ok(isLocale(l));
  for (const bad of ['auto', 'fr_FR', 'tr_TR', 'ja', 'zh_CN', 'ES', '', null, 7]) assert.ok(!isLocale(bad), String(bad));
});

test('interpolate fills known names and leaves unknown ones visible', () => {
  assert.equal(interpolate('Spool #{id} on {printer}', { id: 7 }), 'Spool #7 on {printer}');
  assert.equal(interpolate('no params'), 'no params');
  assert.equal(interpolate('{a}{a}', { a: '<b>' }), '<b><b>');
});

test('weights follow the language', () => {
  assert.equal(formatWeight(1380, true, 'en'), '1,380 g');
  assert.equal(formatWeight(1380, true, 'pt-BR'), '1.380 g');
  assert.equal(formatWeight(1380, true, 'de'), '1.380 g');
  assert.equal(formatWeight(12380, true, 'es'), '12.380 g');
  assert.equal(formatWeight(1380, true, 'zh-CN'), '1,380 g');
  assert.equal(formatWeight(1380, false, 'en'), '1.38 kg');
  assert.equal(formatWeight(1380, false, 'de'), '1,38 kg');
  assert.equal(formatWeight(1380, false, 'es'), '1,38 kg');
  assert.equal(formatWeight(1380, false, 'zh-CN'), '1.38 kg');
  assert.equal(formatWeight(1380, true, 'pl'), '1380 g');
  assert.equal(formatWeight(12380, true, 'pl'), '12\u00a0380 g');
  assert.equal(formatWeight(1380, false, 'pl'), '1,38 kg');
  assert.equal(formatWeight(1380, true, 'ru'), '1\u00a0380 g');
  assert.equal(formatWeight(1380, false, 'ru'), '1,38 kg');
  // French groups with U+202F in Intl; the page writes U+00A0, which its font has.
  assert.equal(formatWeight(1380, true, 'fr'), '1\u00a0380 g');
  assert.equal(formatWeight(1380, false, 'fr'), '1,38 kg');
  assert.equal(formatNumber('fr', 12345.5, { maximumFractionDigits: 1 }), '12\u00a0345,5');
  // Turkish uses a comma for decimals and a dot for thousands, with no space.
  assert.equal(formatWeight(1380, true, 'tr'), '1.380 g');
  assert.equal(formatWeight(1380, false, 'tr'), '1,38 kg');
  assert.equal(formatNumber('tr', 12345.5, { maximumFractionDigits: 1 }), '12.345,5');
  assert.equal(formatNumber('en', 12345.5, { maximumFractionDigits: 1 }), '12,345.5');
});

test('numbers and dates follow the language', () => {
  const n = (l: string) => new Intl.NumberFormat(l, { minimumFractionDigits: 2, maximumFractionDigits: 2 }).format(41.2);
  assert.deepEqual(LOCALES.map(n), ['41.20', '41,20', '41,20', '41,20', '41.20', '41,20', '41,20', '41,20', '41,20']);
  const day = (l: string) => new Intl.DateTimeFormat(l, { dateStyle: 'medium', timeZone: 'UTC' }).format(new Date(Date.UTC(2026, 10, 16)));
  assert.equal(day('en'), 'Nov 16, 2026');
  assert.equal(day('de'), '16.11.2026');
  assert.equal(day('es'), '16 nov 2026');
  assert.equal(day('zh-CN'), '2026年11月16日');
  assert.equal(day('pl'), '16 lis 2026');
  assert.equal(day('ru'), '16 нояб. 2026 г.');
  assert.equal(day('fr'), '16 nov. 2026');
  assert.equal(day('tr'), '16 Kas 2026');
  assert.match(day('pt-BR'), /^16 de nov\. de 2026$/);
});

test('money: the sign where the language puts it', () => {
  assert.equal(formatMoney('€', '41.20', 'en'), '€41.20');
  assert.equal(formatMoney('€', '41,20', 'pt-BR'), '€41,20');
  assert.equal(formatMoney('€', '41.20', 'zh-CN'), '€41.20');
  assert.equal(formatMoney('€', '41,20', 'pl'), '41,20\u00a0€');
  assert.equal(formatMoney('€', '41,20', 'ru'), '41,20\u00a0€');
  assert.equal(formatMoney('€', '41,20', 'fr'), '41,20\u00a0€');
  assert.equal(formatMoney('CHF ', '1\u00a0234,50', 'fr'), '1\u00a0234,50\u00a0CHF');
  assert.equal(formatMoney('€', '41,20', 'de'), '41,20 €');
  assert.equal(formatMoney('CHF ', '41,20', 'de'), '41,20 CHF');
  assert.equal(formatMoney('$', '41,20', 'es'), '41,20 $');
  assert.equal(formatMoney('', '41,20', 'de'), '41,20', 'no sign, no dangling space');
  assert.equal(formatMoney('€', '41,20', 'tr'), '€41,20');
  assert.equal(formatMoney('₺', '1.234,50', 'tr'), '₺1.234,50');
});

test('plurals: one and other are all the page needs in these languages', () => {
  const pick = (l: string, n: number) => (new Intl.PluralRules(l).select(n) === 'one' ? 'one' : 'other');
  for (const l of ['en', 'es', 'de']) assert.deepEqual([0, 1, 2, 21].map(n => pick(l, n)), ['other', 'one', 'other', 'other'], l);
  assert.deepEqual([0, 1, 2].map(n => pick('zh-CN', n)), ['other', 'other', 'other']);
  // A _one text never shows a number other than 1 (Russian aside: its _one takes {n}), so it may spell the 1 out; an _other text must take {n}.
  for (const [lang, dict] of Object.entries({ en: english, ...dicts })) {
    for (const k of Object.keys(en).filter(k => k.endsWith('_other') && params(english[k]).includes('n'))) {
      assert.ok(dict[k].includes('{n}'), `${lang} ${k} drops the count`);
    }
  }
});

test('pl: one, few and many, from Intl.PluralRules', () => {
  const ns = [1, 2, 5, 12, 22];
  assert.deepEqual(ns.map(n => pluralKey('pl', 'group.count', n, plPlurals)),
    ['group.count_one', 'group.count_few', 'group.count_many', 'group.count_many', 'group.count_few']);
  const text = (n: number) => { const k = pluralKey('pl', 'group.count', n, plPlurals); return interpolate(plPlurals[k] ?? pl[k as keyof typeof pl], { n }); };
  assert.deepEqual(ns.map(text), ['1 szpula', '2 szpule', '5 szpul', '12 szpul', '22 szpule']);
  // Other languages keep their two forms: plPlurals only applies to Polish.
  assert.deepEqual([1, 2, 5].map(n => pluralKey('de', 'group.count', n)), ['group.count_one', 'group.count_other', 'group.count_other']);
});

test('pl: every plural pair has a _few and a _many form, with the same placeholders, and nothing else', () => {
  const bases = Object.keys(en).filter(k => k.endsWith('_one')).map(k => k.slice(0, -4));
  assert.deepEqual(Object.keys(plPlurals).sort(), bases.flatMap(b => [`${b}_few`, `${b}_many`]).sort());
  for (const b of bases) {
    for (const form of ['few', 'many']) {
      const want = params(english[`${b}_other`]).join();
      assert.equal(params(plPlurals[`${b}_${form}`]).join(), want, `${b}_${form}`);
    }
  }
});

test('ru: one, few and many, from Intl.PluralRules', () => {
  const ns = [1, 2, 5, 12, 21, 22, 25];
  assert.deepEqual(ns.map(n => pluralKey('ru', 'group.count', n, ruPlurals)),
    ['group.count_one', 'group.count_few', 'group.count_many', 'group.count_many', 'group.count_one', 'group.count_few', 'group.count_many']);
  const text = (n: number) => { const k = pluralKey('ru', 'group.count', n, ruPlurals); return interpolate(ruPlurals[k] ?? ru[k as keyof typeof ru], { n }); };
  assert.deepEqual(ns.map(text), ['1 катушка', '2 катушки', '5 катушек', '12 катушек', '21 катушка', '22 катушки', '25 катушек']);
});

test('ru: every plural pair has a _few and a _many form, with the same placeholders, and nothing else', () => {
  const bases = Object.keys(en).filter(k => k.endsWith('_one')).map(k => k.slice(0, -4));
  assert.deepEqual(Object.keys(ruPlurals).sort(), bases.flatMap(b => [`${b}_few`, `${b}_many`]).sort());
  for (const b of bases) {
    for (const form of ['few', 'many']) assert.equal(params(ruPlurals[`${b}_${form}`]).join(), params(english[`${b}_other`]).join(), `${b}_${form}`);
  }
});

for (const [lang, dict] of [['pt-BR', ptBR], ['fr', fr]] as const) {
  test(`${lang}: zero takes the _one form, so counts that can be 0 show it, never a fixed 1`, () => {
    assert.equal(pluralKey(lang, 'stats.printsN', 0), 'stats.printsN_one');
    for (const k of ['stats.printsN', 'stats.materialsN', 'stats.unpriced', 'usage.toBook', 'progress.layers', 'linked.count', 'set.previewCount']) {
      assert.match(interpolate(dict[`${k}_one` as keyof typeof dict], { n: 0, g: 100 }), /^0 /, k);
    }
  });
}

test('tr: the noun stays singular after any number, so _one and _other are written the same', () => {
  // Intl puts 0 in _other for Turkish; both forms are written the same, so it makes no difference.
  assert.deepEqual([0, 1, 2, 21].map(n => pluralKey('tr', 'group.count', n)), ['group.count_other', 'group.count_one', 'group.count_other', 'group.count_other']);
  assert.deepEqual([0, 1, 2, 21].map(n => interpolate(tr[pluralKey('tr', 'group.count', n) as keyof typeof tr], { n })), ['0 makara', '1 makara', '2 makara', '21 makara']);
  const bases = Object.keys(en).filter(k => k.endsWith('_one')).map(k => k.slice(0, -4));
  for (const b of bases) assert.equal(tr[`${b}_one` as keyof typeof tr], tr[`${b}_other` as keyof typeof tr], b);
});

test('fr: one and other, with 0 and 1 in the one form', () => {
  assert.deepEqual([0, 1, 2, 21].map(n => pluralKey('fr', 'group.count', n)), ['group.count_one', 'group.count_one', 'group.count_other', 'group.count_other']);
  assert.deepEqual([0, 1, 2].map(n => interpolate(fr[pluralKey('fr', 'group.count', n) as keyof typeof fr], { n })), ['0 bobine', '1 bobine', '2 bobines']);
});

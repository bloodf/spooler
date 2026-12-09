import { computed, ref } from 'vue';
import { en, ptBR, type MessageKey } from './messages';
import { es } from './messages-es';
import { de } from './messages-de';
import { zhCN } from './messages-zh';
import { pl, plPlurals } from './messages-pl';
import { ru, ruPlurals } from './messages-ru';
import { formatMoney, interpolate, isLocale, pluralKey, resolveLocale, type LangPref, type Locale } from './i18n-core';
import { boot } from './boot';

const PREF_KEY = 'spooler.lang';
const dicts: Record<Locale, Record<MessageKey, string>> = { en, 'pt-BR': ptBR, es, de, 'zh-CN': zhCN, pl, ru };
// Plural forms beyond _one/_other, for languages that count in more than two forms.
const morePlurals: Partial<Record<Locale, Record<string, string>>> = { pl: plPlurals, ru: ruPlurals };

// The explicit choice lives in the plugin's settings (boot "pref"); localStorage is only a fallback cache.
let persist: (value: LangPref) => void = () => {};
export function onLangPref(fn: (value: LangPref) => void): void { persist = fn; }
function readPref(): LangPref {
  const fromHost = (boot as { pref?: unknown }).pref;
  if (isLocale(fromHost) || fromHost === 'auto') return fromHost;
  try {
    const v = localStorage.getItem(PREF_KEY);
    return isLocale(v) ? v : 'auto';
  } catch { return 'auto'; }
}

export const langPref = ref<LangPref>(readPref());
const hostLang = ref<unknown>(null);
export const locale = computed<Locale>(() => resolveLocale(langPref.value, hostLang.value));
export const autoLocale = computed<Locale>(() => resolveLocale('auto', hostLang.value));

export function setHostLanguage(value: unknown): void { hostLang.value = value; }
export function setLangPref(value: LangPref): void {
  langPref.value = value;
  persist(value);
  try { if (value === 'auto') localStorage.removeItem(PREF_KEY); else localStorage.setItem(PREF_KEY, value); } catch { /* per-viewer only */ }
}

export function t(key: MessageKey, params?: Record<string, unknown>): string {
  return interpolate(dicts[locale.value][key] ?? en[key] ?? key, params);
}
/** Plural keys come in pairs "<base>_one" / "<base>_other"; Polish and Russian add "<base>_few" / "<base>_many" (plPlurals, ruPlurals). */
export function tn(base: string, n: number, params?: Record<string, unknown>): string {
  const extra = morePlurals[locale.value] ?? {};
  const key = pluralKey(locale.value, base, n, extra);
  return key in extra ? interpolate(extra[key], { n, ...params }) : t(key as MessageKey, { n, ...params });
}
/** A message key when it exists (state names, codes from Python); otherwise the raw value. */
export function tMaybe(key: string, fallback: string, params?: Record<string, unknown>): string {
  return key in en ? t(key as MessageKey, params) : fallback;
}

export const fmt = {
  number: (v: number, digits = 0) => new Intl.NumberFormat(locale.value, { maximumFractionDigits: digits, minimumFractionDigits: digits }).format(v),
  grams: (v: number | null | undefined) => (v == null ? '? g' : `${new Intl.NumberFormat(locale.value, { maximumFractionDigits: 0 }).format(Math.round(v))} g`),
  /** A currency amount with the plugin's sign ("€", "CHF "), placed as the language does. */
  money: (sign: string, v: number) => formatMoney(sign, fmt.number(v, 2), locale.value),
  bytes(b: number | null | undefined): string {
    if (b == null) return '';
    const nf = (x: number, d: number) => new Intl.NumberFormat(locale.value, { maximumFractionDigits: d }).format(x);
    return b > 1e9 ? `${nf(b / 1e9, 1)} GB` : b > 1e6 ? `${nf(b / 1e6, 1)} MB` : `${nf(b / 1e3, 0)} kB`;
  },
  duration(s: number | null | undefined): string {
    if (s == null || !isFinite(s)) return '—';
    const h = Math.floor(s / 3600), m = Math.floor((s % 3600) / 60);
    return (h ? `${h} h ` : '') + `${m} min`;
  },
  dateTime: (unix: number) => new Intl.DateTimeFormat(locale.value, { dateStyle: 'short', timeStyle: 'short' }).format(new Date(unix * 1000)),
  time: (unix: number) => new Intl.DateTimeFormat(locale.value, { timeStyle: 'short' }).format(new Date(unix * 1000)),
  ago(unix: number | null | undefined, now = Date.now() / 1000): string {
    if (unix == null) return '';
    const s = Math.max(0, Math.round(now - unix));
    return s < 5 ? t('age.now') : s < 60 ? t('age.seconds', { n: s }) : s < 3600 ? t('age.minutes', { n: Math.round(s / 60) }) : t('age.at', { time: fmt.time(unix) });
  },
};

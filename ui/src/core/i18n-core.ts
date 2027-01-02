// Locale resolution, kept free of Vue so the unit tests can import it directly.
export const LOCALES = ['en', 'pt-BR', 'es', 'de', 'zh-CN', 'pl', 'ru', 'fr', 'tr'] as const;
export type Locale = typeof LOCALES[number];
export type LangPref = 'auto' | Locale;
export const isLocale = (value: unknown): value is Locale => (LOCALES as readonly unknown[]).includes(value);

// By primary subtag: OrcaSlicer reports "pt_BR", "es", "de", "zh_CN", "zh_TW", "pl_PL", "ru_RU", "fr_FR" or "tr_TR"; browsers "es-MX", "de-AT", "zh-Hans-CN", "fr-CA", "tr-TR".
// Traditional Chinese takes the Simplified page: closer to its reader than English.
const BY_LANGUAGE: Record<string, Locale> = { en: 'en', pt: 'pt-BR', es: 'es', de: 'de', zh: 'zh-CN', pl: 'pl', ru: 'ru', fr: 'fr', tr: 'tr' };

/** "pt_BR", "pt" → "pt-BR"; "es_ES" → "es"; "de-AT" → "de"; "zh_CN", "zh_TW" → "zh-CN"; "pl_PL" → "pl"; "ru_RU" → "ru"; "fr_FR", "fr-CA" → "fr"; "tr_TR", "tr-TR", "tr" → "tr"; any English → "en"; anything else → null. */
export function normalizeLocale(value: unknown): Locale | null {
  if (typeof value !== 'string' || !value.trim()) return null;
  return BY_LANGUAGE[value.trim().toLowerCase().split(/[-_]/)[0]] ?? null;
}

/** Explicit choice first, then the host's language, then English: the same rule as the plugin's own texts (text_language). */
export function resolveLocale(pref: LangPref, host: unknown): Locale {
  if (isLocale(pref)) return pref;
  return normalizeLocale(host) ?? 'en';
}

export function interpolate(text: string, params?: Record<string, unknown>): string {
  if (!params) return text;
  return text.replace(/\{(\w+)\}/g, (_, k: string) => (k in params ? String(params[k]) : `{${k}}`));
}

/** Money as the language writes it: the sign after the amount in German, Spanish, Polish, Russian and French ("41,20 €"), before it elsewhere. */
export function formatMoney(sign: string, amount: string, locale: Locale): string {
  return locale === 'de' || locale === 'es' || locale === 'pl' || locale === 'ru' || locale === 'fr' ? `${amount}\u00a0${sign.trim()}`.trim() : sign + amount;
}

/** A number as Intl.NumberFormat writes it, with French's narrow no-break space (U+202F, "12 345,5") as a plain
 * no-break space (U+00A0): the page's Manrope font has no U+202F. */
export function formatNumber(locale: string, value: number, options?: Intl.NumberFormatOptions): string {
  return new Intl.NumberFormat(locale, options).format(value).replace(/\u202f/g, '\u00a0');
}

/** The key of n's form among a base's plural texts: "<base>_<CLDR category>" when the language has that extra form
 * (Polish and Russian _few and _many), else "<base>_one" or "<base>_other". */
export function pluralKey(locale: string, base: string, n: number, extra: Record<string, string> = {}): string {
  const category = new Intl.PluralRules(locale).select(n);
  const key = `${base}_${category}`;
  return key in extra ? key : category === 'one' ? `${base}_one` : `${base}_other`;
}

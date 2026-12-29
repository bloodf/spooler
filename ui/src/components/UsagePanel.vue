<script setup lang="ts">
import { computed, reactive, ref, watch } from 'vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import Select from '@orca-plugins/ui-foundation/src/ui/Select.vue';
import Dialog from '@orca-plugins/ui-foundation/src/ui/Dialog.vue';
import InputNumber from '@orca-plugins/ui-foundation/src/ui/InputNumber.vue';
import { longList, OuiDisclosure, OuiIcon, OuiPanel, OuiStatus, OuiSwatch } from '@orca-plugins/ui-foundation/src/components';
import { clipboard, undo as undoIcon } from '@orca-plugins/ui-foundation/src/icons';
import * as bridge from '../core/bridge';
import { m, spoolFor, spoolName, usageState, type UsagePrint, type UsageRow } from '../state/main';
import { t, tn, fmt, locale } from '../core/i18n';
import { formatWeight, shown, textOrder } from '../logic/spools';
import { rememberOpener, restoreFocus } from '../core/dialog';
import { decimalKeys } from '../core/decimal';
import { formatNumber } from '../core/i18n-core';

// Filament usage booking: what each print used, booked to the spool in each slot (ask / auto / off).
// A row whose result is unknown is never sent again by itself: the user checks Spoolman and says what happened.
const open = ref(readOpen());
function readOpen() { try { return localStorage.getItem('spooler.bookings') === '1'; } catch { return false; } }
watch(open, v => { try { localStorage.setItem('spooler.bookings', v ? '1' : '0'); } catch { /* per viewer */ } });
const show = computed(() => m.usage.enabled && (m.liveOn || m.usage.prints.length > 0));
// The last 5 prints, and any older one still owed (to book, or to check in Spoolman): the plugin keeps those too.
const list = computed(() => m.usage.prints.filter((p, i) => i < 5 || p.state === 'pending' || p.state === 'unknown'));
const todo = computed(() => list.value.filter(p => p.state === 'pending').length);
const modes = computed(() => (['ask', 'auto', 'off'] as const).map(v => ({ value: v, label: t(`usage.mode.${v}`) })));
const busy = computed(() => !!usageState.booking || usageState.undoing);
const g = (v: number) => `${formatNumber(locale.value, Math.round(v * 10) / 10, { maximumFractionDigits: 1 })} g`;
const hex = (c?: string) => (c ? '#' + String(c).replace(/^#/, '') : null);
const total = (p: UsagePrint, booked = false) => p.rows.filter(r => !booked || r.state === 'booked').reduce((a, r) => a + r.grams, 0);
function when(unix: number) {
  const d = new Date(unix * 1000), days = Math.round((+new Date(new Date().toDateString()) - +new Date(d.toDateString())) / 864e5);
  const hm = fmt.time(unix);
  return days === 0 ? t('when.today', { time: hm }) : days === 1 ? t('when.yesterday', { time: hm })
    : new Intl.DateTimeFormat(locale.value, { day: 'numeric', month: 'short' }).format(d) + ' ' + hm;
}
const result = (p: UsagePrint) => (p.result === 'finished' ? t('usage.finished') : p.result === 'unknown' ? t('usage.resultUnknown') : t('usage.stoppedAt', { pct: p.pct ?? 0 }));

// Edits to a pending print survive the refreshes that arrive while the user types.
const edits = reactive<Record<string, Record<number, { grams?: number | null; spool?: number | null }>>>({});
watch(() => m.usage.prints, ps => { for (const id of Object.keys(edits)) if (!ps.some(p => p.id === id && p.state === 'pending')) delete edits[id]; });
const edit = (p: UsagePrint, slot: number) => ((edits[p.id] ??= {})[slot] ??= {});
// "2.5" typed or pasted is 2.5 g in every language, not 25 (see core/decimal).
const gramKeys = decimalKeys(() => locale.value);
const gramsOf = (p: UsagePrint, r: { slot: number; grams: number }) => (edits[p.id]?.[r.slot]?.grams !== undefined ? edits[p.id][r.slot].grams : r.grams);
// Every spool, the print's material first, then by name. Built once per spool list (and kept per material), not on every
// render: the template asks for each pending slot, and thousands of spools sorted and labelled each time held the page.
// An id on two active spools is ambiguous (spoolFor): neither is offered, as the booking could not say which one is meant.
const named = computed(() => m.spools.filter(s => !s.archived && spoolFor.value(s.id) === s).sort((x, y) => textOrder(locale.value)(x.filament?.name || '', y.filament?.name || ''))
  .map(s => ({ mat: String(s.filament?.material || '').toLowerCase(), value: s.id, label: [s.filament?.vendor?.name,
    s.filament?.name || spoolName(s), s.location || '', formatWeight(s.remaining_weight, shown(m.disp, 'exact_weight'), locale.value)].filter(Boolean).join(' · ') })));
const byMaterial = computed(() => { void named.value; return new Map<string, { value: number; label: string }[]>(); });
const spoolOptions = (material?: string) => {
  const mat = String(material || '').toLowerCase();
  let list = byMaterial.value.get(mat);
  if (!list) {
    list = [...named.value.filter(o => o.mat === mat), ...named.value.filter(o => o.mat !== mat)].map(({ value, label }) => ({ value, label }));
    byMaterial.value.set(mat, list);
  }
  return list;
};
// Only open rows are booked: a booked row is done, an undone one was taken back on purpose and is never booked again.
const toBook = (r: UsagePrint['rows'][number]) => !['booked', 'undone', 'unknown', 'sending'].includes(String(r.state));
// The plugin books 0 to 5,000 g per slot (0: nothing used from it); anything else would stay unbooked silently.
const weightsReady = (p: UsagePrint) => p.rows.filter(toBook).every(r => {
  const v = gramsOf(p, r);
  return typeof v === 'number' && v >= 0 && v <= 5000;
});
// A drafted choice counts only while its id names one active spool: a second one retires it (the draft stays for when the list is clean again).
const chosen = (p: UsagePrint, slot: number) => { const id = edits[p.id]?.[slot]?.spool; return id != null && spoolFor.value(id) ? id : null; };
const assigned = (p: UsagePrint, r: UsageRow) => chosen(p, r.slot) != null || Number(r.spool) > 0;
// A saved tray lets the host match a slot nobody chose a spool for. A choice that was made and is gone must be made again: the host would book the tray's spool.
const needsSpool = (p: UsagePrint, r: UsageRow) => toBook(r) && Number(gramsOf(p, r)) > 0 && !assigned(p, r) && (!r.can_match || edits[p.id]?.[r.slot]?.spool != null);
// A zero settles the slot without a deduction. A saved tray lets the host try a late match.
// Other ready slots can still be booked while the unmatched ones stay pending.
const bookable = (p: UsagePrint) => weightsReady(p) && p.rows.some(r => toBook(r) && !needsSpool(p, r));
function book(p: UsagePrint) {
  if (busy.value || !bookable(p)) return;
  const rows = p.rows.filter(toBook).map(r => {
    // A slot the host identified shows its own spool and no picker: that is the destination, and a draft choice made before is not sent over it.
    const spool = Number(r.spool) > 0 ? null : chosen(p, r.slot);
    // grams: null holds a slot the host would otherwise book to its tray's spool (it skips that row and keeps it open).
    return { slot: r.slot, grams: r.can_match && needsSpool(p, r) ? null : Number(gramsOf(p, r)), ...(spool ? { spool: String(spool) } : {}) };
  });
  usageState.booking = p.id;
  bridge.postMain({ type: 'usage_book', run: p.id, rows, origin: m.origin });
}
function resolve(p: UsagePrint, slot: number, outcome: 'applied' | 'not_applied') {
  if (busy.value) return;
  usageState.booking = p.id;
  bridge.postMain({ type: 'usage_resolve', run: p.id, slot, outcome });
}
function setMode(mode: string) { m.usage = { ...m.usage, mode: mode as any }; bridge.postMain({ type: 'usage_mode', mode }); }
const undoRun = ref<string | null>(null);
const undoPrint = computed(() => m.usage.prints.find(p => p.id === undoRun.value) ?? null);
// Each line previews the resulting weight of one spool, including all slots using it.
const credits = computed(() => {
  const bySpool = new Map<number, UsagePrint['rows'][number]>();
  for (const r of undoPrint.value?.rows || []) {
    if (r.state !== 'booked' || !r.spool || !r.grams) continue;
    const line = bySpool.get(r.spool);
    if (line) line.grams += r.grams;
    else bySpool.set(r.spool, { ...r });
  }
  return [...bySpool.values()];
});
function undo() {
  if (!undoPrint.value || usageState.undoing) return;
  usageState.undoing = true;
  bridge.postMain({ type: 'usage_undo', run: undoPrint.value.id, grams: Math.round(total(undoPrint.value, true) * 10) / 10 });
}
watch(() => usageState.undoing, (now, was) => { if (was && !now) undoRun.value = null; });
// null: no one active spool has that id (archived, missing or on two spools) or no known weight; the dialog then shows only what comes back.
const left = (id?: number | null) => spoolFor.value(id)?.remaining_weight ?? null;
</script>

<template>
  <OuiPanel v-if="show" class="us" :title="t('usage.title')" :icon="clipboard" tone="lime" flush data-test="usage">
    <template #actions>
      <label id="us-mode-l" class="oui-meta us-mode-l">{{ t('usage.whenDone') }}</label>
      <Select :model-value="m.usage.mode" size="small" :options="modes" option-label="label" option-value="value" aria-labelledby="us-mode-l" :disabled="busy" data-test="usage-mode" @update:model-value="setMode" />
    </template>
    <OuiDisclosure v-if="list.length" v-model:open="open" class="us-toggle">
      <template #title>{{ t('usage.recent') }} <span class="oui-meta">{{ tn('usage.lastN', list.length) }}</span></template>
      <template v-if="todo" #meta><OuiStatus state="pending">{{ tn('usage.toBook', todo) }}</OuiStatus></template>
    <div v-if="open" id="us-list" class="us-list">
      <article v-for="(p, index) in list" :key="p.id" class="us-card" :class="{ undone: p.state === 'undone' }" :data-run="p.id">
        <div class="us-head">
          <div class="us-id"><strong class="us-name">{{ p.name }}</strong><span class="oui-meta">{{ p.printer }} · {{ result(p) }} · {{ when(p.time) }}</span>
            <span v-if="p.state === 'pending' && (p.src === 'slice' || p.src === 'none')" class="oui-chip" data-test="usage-src">{{ t(p.src === 'slice' ? 'usage.fromSlice' : 'usage.useUnknown') }}</span></div>
          <OuiStatus v-if="p.state === 'booked'" state="ok">{{ t('usage.booked', { g: g(total(p, true)) }) }}</OuiStatus>
          <OuiStatus v-else-if="p.state === 'undone'" state="idle">{{ t('usage.undone') }}</OuiStatus>
          <OuiStatus v-else-if="p.state === 'unknown'" state="warn">{{ t('usage.check') }}</OuiStatus>
          <OuiStatus v-else state="pending">{{ t('usage.notBooked') }}</OuiStatus>
          <Button v-if="p.state === 'booked'" severity="secondary" size="small" :label="t('usage.undo')" :disabled="busy" data-usage="undo" :data-focus-key="`undo:${p.id}`" @click="rememberOpener(); undoRun = p.id">
            <template #icon><OuiIcon :icon="undoIcon" :size="14" /></template></Button>
          <Button v-else-if="p.state !== 'unknown' && p.state !== 'undone'" size="small" :label="usageState.booking === p.id ? t('usage.booking') : t('usage.book')"
                  :loading="usageState.booking === p.id" :disabled="busy || !bookable(p)" data-usage="book" @click="book(p)" />
        </div>
        <div v-for="r in p.rows" :key="r.slot" class="us-row" :class="{ undone: r.state === 'undone' }" :data-slot="r.slot">
          <OuiSwatch :color="hex(r.colour)" :size="14" />
          <span class="us-slot">{{ t('usage.slot', { n: r.slot }) }}<template v-if="r.material"> · {{ r.material }}</template></span>
          <template v-if="p.state === 'pending'">
            <span class="us-spool">
              <template v-if="r.state === 'booked'">{{ r.label }} <OuiStatus state="ok" variant="plain">{{ t('usage.booked', { g: g(r.grams) }) }}</OuiStatus></template>
              <template v-else-if="Number(r.spool) > 0">{{ r.label }} <span v-if="r.how === 'rfid'" class="oui-chip">{{ t('usage.rfid') }}</span><span v-else-if="r.how === 'link'" class="oui-chip">{{ t('usage.linked') }}</span></template>
              <template v-else><Select :model-value="edit(p, r.slot).spool ?? null" size="small" :options="spoolOptions(r.material)" option-label="label" option-value="value"
                :virtual-scroller-options="longList(spoolOptions(r.material).length, 32)" filter
                :invalid="needsSpool(p, r)" :pt="{ label: { 'aria-describedby': needsSpool(p, r) ? 'us-choice-' + index + '-' + r.slot : undefined } }"
                :placeholder="t('usage.choose')" :aria-label="t('usage.chooseFor', { n: r.slot })" class="us-sel" @update:model-value="v => (edit(p, r.slot).spool = v)" />
                <OuiStatus v-if="!assigned(p, r) && gramsOf(p, r) !== 0" state="warn" variant="plain">{{ t('usage.notIdentified') }}</OuiStatus></template>
            </span>
            <span v-if="toBook(r)" class="us-g" @keypress.capture="gramKeys.onKeypress" @paste.capture="gramKeys.onPaste"><InputNumber
              :model-value="gramsOf(p, r)" size="small" :min="0" :max="5000" :max-fraction-digits="1" :use-grouping="false" :locale="locale" suffix=" g"
              :aria-label="t('usage.gramsFor', { n: r.slot })" :invalid="typeof gramsOf(p, r) !== 'number'"
              @input="e => (edit(p, r.slot).grams = typeof e.value === 'number' ? e.value : null)" @update:model-value="v => (edit(p, r.slot).grams = v)" /></span>
          </template>
          <template v-else><span class="us-spool">{{ r.label }}</span><span class="oui-num">{{ g(r.grams) }}</span></template>
          <p v-if="p.state === 'pending' && needsSpool(p, r)" :id="'us-choice-' + index + '-' + r.slot" class="us-full oui-meta" role="status">{{ t('usage.pickSpool') }}</p>
          <p v-if="r.error" class="us-full" role="status"><OuiStatus state="error" variant="plain">{{ r.error }}</OuiStatus></p>
          <div v-if="r.state === 'unknown'" class="us-full oui-row">
            <span class="oui-meta us-ask">{{ r.op === 'undo' ? t('usage.askUndo') : t('usage.askBook') }}</span>
            <Button severity="secondary" size="small" :disabled="busy" :label="r.op === 'undo' ? t('usage.wasAddedBack') : t('usage.wasBooked')" @click="resolve(p, r.slot, 'applied')" />
            <Button severity="secondary" size="small" :disabled="busy" :label="r.op === 'undo' ? t('usage.wasntAddedBack') : t('usage.wasntBooked')" @click="resolve(p, r.slot, 'not_applied')" />
          </div>
        </div>
        <p v-if="p.state === 'pending' && (p.late || p.result !== 'finished')" class="us-note"><OuiStatus state="warn" variant="plain">{{ p.late ? t('usage.late') : t('usage.estimate') }}</OuiStatus></p>
        <p v-if="p.state === 'pending' && !weightsReady(p)" class="us-note us-why"><OuiStatus state="warn" variant="plain">{{ t('usage.gramsNeeded') }}</OuiStatus></p>
      </article>
    </div>
    </OuiDisclosure>
    <p v-else class="oui-meta us-pad">{{ t('usage.none') }}</p>
    <Dialog :visible="!!undoPrint" modal :header="t('usage.undoTitle')" :closable="!usageState.undoing" :draggable="false" :style="{ width: 'min(520px, calc(100vw - 32px))' }"
            @update:visible="v => { if (!v && !usageState.undoing) undoRun = null; }" @after-hide="restoreFocus">
      <div v-if="undoPrint" class="oui-stack">
        <p>{{ t('usage.undoText', { name: undoPrint.name, g: g(total(undoPrint, true)) }) }}</p>
        <ul class="us-undo oui-well"><li v-for="r in credits" :key="r.spool ?? r.slot">
          <OuiSwatch :color="hex(r.colour)" :size="14" /><span class="oui-truncate">{{ r.label }}</span>
          <span v-if="left(r.spool) !== null" class="oui-num">{{ g(left(r.spool) as number) }} + {{ g(r.grams) }} = <strong>{{ g((left(r.spool) as number) + r.grams) }}</strong></span>
          <span v-else class="oui-num">+ {{ g(r.grams) }}</span></li></ul>
        <p class="oui-meta">{{ t('usage.undoKeep') }}</p>
      </div>
      <template #footer>
        <Button severity="secondary" :label="t('common.goBack')" :disabled="usageState.undoing" autofocus @click="undoRun = null" />
        <Button :label="usageState.undoing ? t('usage.addingBack') : t('usage.addBack')" :loading="usageState.undoing" data-usage="unbook" @click="undo" />
      </template>
    </Dialog>
  </OuiPanel>
</template>
<style>
.us-mode-l { white-space: nowrap; }
.us-pad { padding: var(--oui-s3); }
.us-toggle > .oui-disclosure-summary > .oui-disclosure-head { min-height: 44px; padding-inline: var(--oui-s3); }
.us-toggle > .oui-disclosure-body { padding: 0; }
.us-list { display: grid; }
.us-card { display: grid; gap: var(--oui-s2); padding: var(--oui-s3); border-top: 1px solid var(--oui-border); min-width: 0; }
.us-card.undone .us-name, .us-row.undone .us-spool { color: var(--oui-muted); text-decoration: line-through; }
.us-head { display: flex; flex-wrap: wrap; align-items: center; gap: var(--oui-s2); }
.us-id { flex: 1 1 180px; display: grid; gap: 1px; min-width: 0; }
.us-name { overflow-wrap: anywhere; }
.us-row { display: grid; grid-template-columns: 14px minmax(88px, auto) minmax(0, 1fr) auto; gap: var(--oui-s2); align-items: center; }
.us-full { grid-column: 1 / -1; }
.us-ask { flex: 1 1 200px; }
.us-spool { min-width: 0; overflow-wrap: anywhere; display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
.us-sel { min-width: 0; flex: 1 1 180px; max-width: 100%; }
.us-g input { width: 96px; }
.us-note > .oui-status { white-space: normal; }
.us-undo { list-style: none; display: grid; gap: var(--oui-s2); padding: var(--oui-s3); }
.us-undo li { display: grid; grid-template-columns: 14px minmax(0, 1fr) auto; gap: var(--oui-s2); align-items: center; }
@container oui-page (max-width: 560px) { .us-row { grid-template-columns: 14px minmax(0, 1fr); } .us-spool, .us-g, .us-row > .oui-num { grid-column: 2; } .us-mode-l { display: none; } }
</style>

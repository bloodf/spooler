<script setup lang="ts">
import { computed } from 'vue';
import { OuiIcon, OuiLevel, OuiSlot, OuiStatus, presetDisplayName } from '@orca-plugins/ui-foundation/src/components';
import { rfid } from '@orca-plugins/ui-foundation/src/icons';
import { m, spoolName } from '../state/main';
import { t, locale } from '../core/i18n';
import { LEVEL_KEY, formatWeight, levelTone, lowLevel, originalWeight, percentLeft, shown, spoolFraction, spoolPaint, type Spool } from '../logic/spools';
import type { Tray } from '../logic/printers';

// One live slot (AMS tray, toolhead, external spool) as the printer reports it, with the spool it holds. One amount:
// Spoolman's grams and level when the slot holds one of its spools (the printer's percentage then is a caption under it,
// so the two never disagree in one bar), else the printer's percentage.
const props = defineProps<{ tray?: Tray | null; spool: Spool | null; label: string; tool?: 1 | 2 | 3 | 4; active?: boolean; emptyLabel?: string; emptyHint?: string }>();
const tr = computed<Tray>(() => props.tray ?? { empty: true });
const pct = computed(() => (tr.value.remain == null ? null : Math.round(tr.value.remain)));
const profile = computed(() => (tr.value.profile ? presetDisplayName(tr.value.profile) : ''));
const spool = computed(() => props.spool);
const d = computed(() => m.disp);
// The drawn spool: Spoolman's weight, else the printer's percentage; null when neither is known (the full reel in the
// slot's colour with the unknown badge), never a made-up level.
const fill = computed(() => spoolFraction(spool.value, tr.value.remain));
const ex = computed(() => shown(d.value, 'exact_weight'));
const level = computed(() => lowLevel(spool.value?.remaining_weight, m.low));
const sub = computed(() => [shown(d.value, 'head_vendor') ? spool.value?.filament?.vendor?.name || '' : '', shown(d.value, 'head_material') ? tr.value.type || '' : '',
  shown(d.value, 'head_colour_code') && tr.value.colour ? '#' + tr.value.colour.replace(/^#/, '').toUpperCase() : ''].filter(Boolean).join(' · '));
const weight = computed(() => {
  const s = spool.value;
  if (!shown(d.value, 'head_weight') || !s || typeof s.remaining_weight !== 'number') return '';
  const full = originalWeight(s);
  return t('weight.left', { w: formatWeight(s.remaining_weight, ex.value, locale.value) + (typeof full === 'number' ? ' ' + t('weight.of', { total: formatWeight(full, ex.value, locale.value) }) : '') });
});
// Linked through a Spoolman location that U1 Control, Kobra Control or Spooler reads (the page can change it on these slots).
const by = computed(() => (tr.value.linked === 'u1control' ? ['tray.linkedU1', 'tray.linkedU1Tip'] as const
  : tr.value.linked === 'kobracontrol' ? ['tray.linkedKobra', 'tray.linkedKobraTip'] as const
  : tr.value.linked === 'spooler' ? ['tray.assigned', 'tray.assignedTip'] as const
  : tr.value.linked === 'rfid' ? ['tray.matchedRfid', 'tray.matchedRfidTip'] as const : null));
const where = computed(() => (shown(d.value, 'head_spool') && spool.value
  ? [(spool.value.filament?.name || '') === (tr.value.name || '') ? '' : spoolName(spool.value), spool.value.location || '', by.value ? t(by.value[0]) : ''].filter(Boolean).join(' · ') : ''));
const tip = computed(() => [profile.value ? t('tray.preset', { p: profile.value }) : '', by.value && (spool.value || m.source !== 'spoolman') ? t(by.value[1]) : ''].filter(Boolean).join(' · '));
const empty = computed(() => !!tr.value.empty);
// A slot linked through a Spoolman location is drawn in that spool's colours (all of a multi-colour one), the way its
// name and weight show, never in what the printer's tray still reads of the spool before it (#226).
const LINKS = ['u1control', 'kobracontrol', 'spooler'];
const paint = computed(() => {
  if (empty.value) return { color: null, colors: null };
  const own = spool.value && LINKS.includes(tr.value.linked || '') ? spoolPaint(spool.value.filament || {}) : null;
  return own && (own.color || own.colors?.length) ? own : { color: tr.value.colour ? '#' + tr.value.colour.replace(/^#/, '') : null, colors: null };
});
// The preset has a line of its own only when it says more than the slot already does: Spooler's preset of the loaded
// filament is named after it (manufacturer, material, name), which the card shows above. The tooltip always has it.
const presetLine = computed(() => {
  const name = (tr.value.name || '').trim(), vendor = spool.value?.filament?.vendor?.name || '', same = (parts: string[]) => parts.filter(Boolean).join(' ').toLowerCase() === profile.value.toLowerCase();
  return shown(d.value, 'head_preset') && profile.value && !same([name]) && !same([vendor, name]) && !same([vendor, tr.value.type || '', name]) ? profile.value : '';
});
const spoolPct = computed(() => (weight.value && spool.value ? percentLeft(spool.value) : null));
</script>
<template>
  <OuiSlot class="tc" :label="label" :tool="tool" :active="active && !empty" :empty-label="emptyLabel ?? t('tray.empty')" :title="(!empty && tip) || undefined"
           :name="empty ? null : tr.name || tr.type" :material="empty ? null : tr.type" v-bind="paint"
           :remaining="fill" :initial="1">
    <template v-if="!empty && (active || level)" #state>
      <OuiStatus v-if="active" state="busy">{{ t('progress.inUseSlot') }}</OuiStatus>
      <OuiStatus v-else :state="level === 'low' ? 'warn' : 'error'">{{ t(LEVEL_KEY[level]) }}</OuiStatus>
    </template>
    <template #meta>{{ sub }}</template>
    <template #amount>
      <div v-if="weight" class="oui-slot-amount" data-test="weight">
        <p class="oui-num" data-source="spoolman"><strong>{{ weight }}</strong></p>
        <OuiLevel v-if="shown(d, 'head_bar') && spoolPct !== null" :fraction="spoolPct / 100" :tone="levelTone(level)" :label="t('spool.pctLeft', { pct: spoolPct })" />
        <p v-if="pct !== null" class="oui-num oui-meta" data-source="printer">{{ t('tray.printerSays', { pct }) }}</p>
      </div>
      <div v-else-if="pct !== null" class="oui-slot-amount" data-test="weight">
        <p class="oui-num" data-source="printer"><strong>{{ pct }}%</strong><span class="oui-muted">{{ ' ' + t('tray.fromPrinter') }}</span></p>
        <OuiLevel v-if="shown(d, 'head_bar')" :fraction="pct / 100" :label="t('spool.pctLeft', { pct }) + ' ' + t('tray.fromPrinter')" />
      </div>
    </template>
    <template v-if="empty">
      <p class="oui-meta">{{ emptyHint ?? t('tray.nothing') }}</p><slot />
    </template>
    <template v-else>
      <div v-if="where || presetLine || (tr.rfid && shown(d, 'head_rfid'))" class="tc-lines">
        <p v-if="where" class="oui-meta oui-truncate" :title="where">{{ where }}</p>
        <p v-if="presetLine" class="oui-meta oui-truncate" :title="profile" data-test="slot-preset">{{ presetLine }}</p>
        <span v-if="tr.rfid && shown(d, 'head_rfid')" class="oui-chip tc-chip" :title="t('tray.rfid')"><OuiIcon :icon="rfid" :size="12" />RFID</span>
      </div>
      <slot />
    </template>
    <template v-if="$slots.actions" #actions><slot name="actions" /></template>
  </OuiSlot>
</template>
<style>
/* Each line is as wide as the card and cut with an ellipsis (its full text in the title), never past the edge. */
.tc-lines { display: grid; gap: 2px; min-width: 0; }
.tc-chip { justify-self: start; }
</style>

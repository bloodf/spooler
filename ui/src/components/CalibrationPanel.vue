<script setup lang="ts">
import { reactive } from 'vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import Checkbox from '@orca-plugins/ui-foundation/src/ui/Checkbox.vue';
import { OuiIcon, OuiPanel, presetDisplayName } from '@orca-plugins/ui-foundation/src/components';
import { save as saveIcon, spoolman } from '@orca-plugins/ui-foundation/src/icons';
import { m, answerCalibration, pending } from '../state/main';
import { t, tMaybe, fmt } from '../core/i18n';
import type { MessageKey } from '../core/messages';

// A saved copy of a Spooler preset changed calibrated values: nothing reaches Spoolman until Save here.
// "Also apply to the other colours", per prompt: off until ticked, each time.
const colours = reactive<Record<string, boolean>>({});
const BED = /^(cool|eng|hot|supertack|textured_cool|textured)_plate_temp(_initial_layer)?$/;
function label(key: string): string {
  const bed = BED.exec(key);
  if (bed) return t(bed[2] ? 'cal.bedFirst' : 'cal.bed', { plate: t(`cal.plate.${bed[1]}` as MessageKey) });
  return tMaybe(`cal.key.${key}`, key);
}
// OrcaSlicer's text ("0.95", "15%", "0.95,0.97" for several extruders) with the page language's decimals; other text as it is.
function value(text: string, unit = '', key = ''): string {
  if (!text) return '—';
  if (key === 'filament_notes') return text;   // text, where a comma is just a comma
  // Measurements as OrcaSlicer writes them ("0.04,3.96,3000\n0.033,3.96,10000", quoted): one set per line.
  if (key === 'adaptive_pressure_advance_model') return text.replace(/^"|"$/g, '').split('\\n').map(l => l.split(',').join(', ')).join(' · ');
  const items = text.split(',').map(v => {
    const n = /^(-?\d+(?:\.(\d+))?)(%?)$/.exec(v.trim());
    return n ? fmt.number(Number(n[1]), n[2]?.length ?? 0) + n[3] : v;
  });
  const joined = items.join(' / ');
  return unit && !(unit === '%' && joined.endsWith('%')) ? `${joined} ${unit}` : joined;
}
</script>
<template>
  <OuiPanel v-for="(a, i) in m.calibration" :key="a.name" :title="t(a.edits ? 'cal.titleEdits' : 'cal.title')" :icon="spoolman" tone="magenta" data-test="calibration" :data-name="a.name">
    <p class="cal-text" :title="a.name">{{ t(a.edits ? 'cal.textEdits' : 'cal.text', { name: presetDisplayName(a.name) }) }}</p>
    <table class="cal-table">
      <thead><tr><th scope="col">{{ t('cal.setting') }}</th><th scope="col">{{ t('cal.old') }}</th><th scope="col">{{ t('cal.new') }}</th></tr></thead>
      <tbody><tr v-for="c in a.changes" :key="c.key" :data-key="c.key">
        <th scope="row">{{ label(c.key) }}</th><td class="oui-num cal-old">{{ value(c.old, c.unit, c.key) }}</td><td class="oui-num cal-new">{{ value(c.new, c.unit, c.key) }}</td></tr></tbody>
    </table>
    <p v-if="a.colours" class="oui-row cal-colours" data-test="cal-colours">
      <Checkbox v-model="colours[a.name]" :input-id="`cal-colours-${i}`" binary :aria-describedby="`cal-colours-h-${i}`" />
      <label :for="`cal-colours-${i}`">{{ t('cal.colours', { group: a.group ?? '', n: a.colours }) }}</label>
      <span :id="`cal-colours-h-${i}`" class="oui-meta">{{ t('cal.coloursHelp') }}</span></p>
    <template #footer>
      <Button size="small" :label="t('cal.save')" :aria-label="t('cal.saveFor', { name: presetDisplayName(a.name) })" :disabled="pending('send')" data-test="cal-save" @click="answerCalibration(a.name, true, !!a.colours && !!colours[a.name]); colours[a.name] = false">
        <template #icon><OuiIcon :icon="saveIcon" :size="14" /></template></Button>
      <Button severity="secondary" text size="small" :label="t('cal.skip')" :aria-label="t('cal.skipFor', { name: presetDisplayName(a.name) })" :title="t('cal.skipHelp')" :disabled="pending('send')" data-test="cal-skip"
              @click="answerCalibration(a.name, false)" />
    </template>
  </OuiPanel>
</template>
<style>
.cal-text { margin-block-end: var(--oui-s3); overflow-wrap: anywhere; }
.cal-table { width: 100%; border-collapse: collapse; }
.cal-table :is(th, td) { padding: var(--oui-s1) var(--oui-s2); text-align: start; border-bottom: 1px solid var(--oui-border); }
.cal-table tr > :not(:first-child) { text-align: end; white-space: nowrap; }
.cal-table thead th { font-weight: 600; color: var(--oui-muted); }
.cal-table tbody th { font-weight: 500; overflow-wrap: anywhere; }
.cal-old { color: var(--oui-muted); text-decoration: line-through; }
.cal-new { font-weight: 700; }
.cal-colours { margin-block-start: var(--oui-s3); flex-wrap: wrap; }
.cal-colours .oui-meta { flex-basis: 100%; }
</style>

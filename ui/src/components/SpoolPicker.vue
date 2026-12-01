<script setup lang="ts">
import { computed, nextTick, onMounted, ref } from 'vue';
import { OuiSpoolPick, type OuiColourGroup, type OuiSpoolPickLabels } from '@orca-plugins/ui-foundation/src/components';
import { m } from '../state/main';
import { t, locale } from '../core/i18n';
import { colorFamily, formatWeight, pickSpools, shown } from '../logic/spools';
import { takenIds } from '../logic/printers';

// Pick a spool for a slot, colour first (the shared OuiSpoolPick): one swatch per colour, so 2000 spools in 15 colours
// draw 15 circles. A colour with one spool picks it at once and is named after it; with several, a dialog lists them
// fullest first.
// The search is focused on open; Escape closes (F11). `selected`: the spool in the slot now, marked.
const props = defineProps<{ label: string; excludeTaken?: boolean; selected?: number | null }>();
const emit = defineEmits<{ pick: [id: number]; close: [] }>();
const root = ref<HTMLElement | null>(null);
const spools = computed(() => pickSpools(m.spools, props.excludeTaken ? takenIds(m.cfg) : undefined, m.low));
const labels = computed<OuiSpoolPickLabels>(() => ({ label: props.label, spools: t('picker.spools'), noColour: t('picker.noColour'), choose: t('picker.choose'),
  unknown: t('spool.unknownLeft'), empty: t('picker.none'), search: t('picker.search'), noMatch: t('picker.noMatch'), allMaterials: t('filters.allMaterials'), ...(props.excludeTaken ? { hint: t('picker.takenHint') } : {}) }));
// A swatch of one product is named by it ("Prusament Galaxy Black"): three yellows cannot be told apart by "Yellow".
// A mix is named by its colour's word in the page language, as the Spools tab's colour filter names it; one the families
// don't cover keeps the picker's own name.
const swatchName = (g: OuiColourGroup) => {
  const [first, ...others] = new Set(g.spools.map(s => [s.vendor, s.name || s.material].filter(Boolean).join(' ')));
  return first && !others.length ? first : colourName(g);
};
const colourName = (g: OuiColourGroup) => { const fam = colorFamily({ color_hex: g.colour?.replace('#', ''), multi_color_hexes: g.colours?.map(c => c.replace('#', '')).join(',') }); return fam ? t(`colour.${fam}` as any) : null; };
const grams = (g: number) => formatWeight(g, shown(m.disp, 'exact_weight'), locale.value);
const pick = (id: number | string | null) => { if (id != null) emit('pick', Number(id)); };
onMounted(() => nextTick(() => root.value?.querySelector<HTMLInputElement>('[data-spick="search"]')?.focus()));
</script>
<template>
  <div ref="root" class="pk oui-well" data-test="picker">
    <OuiSpoolPick :spools="spools" :labels="labels" :selected="selected ?? null" :grams="grams" :colour-name="swatchName" @pick="pick" @close="emit('close')" />
  </div>
</template>
<style>
.pk { display: grid; gap: var(--oui-s2); padding: var(--oui-s2); box-shadow: inset 0 0 0 1px var(--oui-primary-mark); min-width: 0; }
/* Room for a brand and a name under each swatch. */
.orca-ui .pk .oui-spick-grid[data-named] .oui-spick-c { width: 92px; }
.orca-ui .pk .oui-spick-name { -webkit-line-clamp: 3; line-clamp: 3; }
</style>

<script setup lang="ts">
import { computed, ref } from 'vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import { OuiEmpty, OuiHint, OuiIcon, OuiMenu, OuiPageHeader, OuiPanel, type OuiMenuItem } from '@orca-plugins/ui-foundation/src/components';
import { chevronDown, plus, printer } from '@orca-plugins/ui-foundation/src/icons';
import ProgressPanel from './ProgressPanel.vue';
import PrinterPanel from './PrinterPanel.vue';
import LinkedPanel from './LinkedPanel.vue';
import PlatePanel from './PlatePanel.vue';
import UsagePanel from './UsagePanel.vue';
import PeerNote from './PeerNote.vue';
import RfidPanel from './RfidPanel.vue';
import { m } from '../state/main';
import { addPrinter, restorePrinter } from '../state/printers';
import { t } from '../core/i18n';
import { isNet, MAX_MANUAL } from '../logic/printers';
// Add printer: a new one, or, once a printer found from the presets was removed, that one back.
const addMenu = ref<InstanceType<typeof OuiMenu>>();
// The plugin keeps MAX_MANUAL printers added by hand: at that many, a new one is not offered, and the tab says why (SPL-008).
const full = computed(() => m.cfg.filter(p => !p.auto).length >= MAX_MANUAL);
const addItems = computed<OuiMenuItem[]>(() => [{ id: 'add-new', label: t('printer.addNew'), icon: plus, disabled: full.value, run: () => void addPrinter() },
  ...m.removedPrinters.map((r, i): OuiMenuItem => ({ id: `add-back-${i}`, label: t('printer.addBack', { printer: r.name }), separator: i === 0, run: () => restorePrinter(r.ip) }))]);
function add(e: MouseEvent) { if (m.removedPrinters.length) addMenu.value?.open(e, addItems.value); else if (!full.value) addPrinter(); }
const linkedAny = computed(() => m.spools.some(s => s.ams && !s.archived));
const liveOf = (id: string) => (m.live.links?.[id] === 'live' ? m.live.printers.find(x => x.link === id) : undefined);
// How booking and linking work, said once for the tab, behind the page header's (i): only the parts true for one of the printers shown.
const how = computed(() => {
  const out: string[] = [];
  if (m.cfg.some(p => p.auto)) out.push(t('printer.autoNote'), t('printer.klipperNote'));
  if (m.cfg.some(p => { const b = liveOf(p.id)?.bind; return b === 'T' || b === 'S'; })) out.push(t('printer.bindNote'));
  // Flashforge cards link with the same "<printer> A<n>" form as Bambu ones; each gets its own note.
  if (m.source === 'spoolman' && m.cfg.some(p => p.type !== 'flashforge' && liveOf(p.id)?.bind === 'A')) out.push(t('printer.bindNoteBambu'));
  if (m.source === 'spoolman' && m.cfg.some(p => p.type === 'flashforge' && liveOf(p.id)?.bind === 'A')) out.push(t('printer.bindNoteFlashforge'));
  if (m.cfg.some(p => { const l = liveOf(p.id); return !!l?.hh && l.units.length > 0; })) out.push(t('printer.hhNote'));
  if (m.cfg.some(isNet)) out.push(t('printer.netNote'));
  if (m.cfg.some(p => !p.auto && !isNet(p) && !liveOf(p.id))) out.push(t('printer.manualNote'));
  return out;
});
</script>
<template>
  <div class="oui-stack pv">
    <OuiPageHeader :title="t('nav.printer')">
      <template #actions>
        <OuiHint v-if="how.length || m.peers.u1control" end :label="t('printer.howTitle')">
          <PeerNote where="printer" />
          <span v-if="how.length" class="sp-hint-p" data-test="how-booking"><strong class="sp-hint-p">{{ t('printer.howTitle') }}</strong><span v-for="(line, i) in how" :key="i" class="sp-hint-p">{{ line }}</span></span>
        </OuiHint>
        <span v-if="full" class="oui-meta" data-test="printer-cap">{{ t('printer.addMax', { n: MAX_MANUAL }) }}</span>
        <Button v-if="m.cfg.length || linkedAny" severity="secondary" :label="t('printer.add')" :disabled="full && !m.removedPrinters.length" data-test="add-printer" :aria-haspopup="m.removedPrinters.length ? 'menu' : undefined" @click="add"><template #icon><OuiIcon :icon="m.removedPrinters.length ? chevronDown : plus" :size="14" /></template></Button>
        <OuiMenu ref="addMenu" />
      </template>
    </OuiPageHeader>
    <RfidPanel />
    <!-- Two regions. What is happening now (the running print, the plate check, the prints to book), side by side where
         they fit; then the printers alone, packed into columns (two from 1160 px, three from 1800 px), each panel under
         the one before it in its column, so a short panel never leaves a gap beside a tall one. -->
    <div class="pv-now" data-test="printer-now">
      <ProgressPanel />
      <PlatePanel />
      <UsagePanel />
    </div>
    <div class="pv-grid" data-test="printer-grid">
      <PrinterPanel v-for="p in m.cfg" :key="p.id" :p="p" />
      <LinkedPanel v-if="linkedAny" />
    </div>
    <OuiPanel v-if="!m.cfg.length && !linkedAny"><OuiEmpty compact class="pv-empty" :icon="printer" :title="t('printer.none')">
      <template #actions><Button :label="t('printer.add')" data-test="add-printer" :aria-haspopup="m.removedPrinters.length ? 'menu' : undefined" @click="add"><template #icon><OuiIcon :icon="plus" :size="14" /></template></Button></template></OuiEmpty></OuiPanel>
  </div>
</template>
<style>
/* min-width: a grid item is otherwise as wide as its widest header's unwrapped text (a long link error in the dock). */
/* Now: one column, two from 1160 px; panels of a row share its height, and an odd last one takes the whole row. */
.pv-now { display: grid; grid-template-columns: minmax(0, 1fr); align-items: start; gap: var(--oui-s3); min-width: 0; }
@container oui-page (min-width: 1160px) { .pv-now { grid-template-columns: repeat(2, minmax(0, 1fr)); } .pv-now > :last-child:nth-child(odd) { grid-column: 1 / -1; } }
.pv-now:empty { display: none; }
.pv-grid { columns: 1; column-gap: var(--oui-s3); min-width: 0; }
.pv-grid > * { break-inside: avoid; margin-block-end: var(--oui-s3); }
.pv-grid:empty { display: none; }
/* Keep long translations of the empty message and Add printer on separate rows in a narrow dock. */
@container oui-page (max-width: 520px) {
  .pv .pv-empty[data-compact] { grid-template-columns: auto minmax(0, auto); }
  .pv-empty > .oui-row { grid-column: 1 / -1; justify-self: center; }
  .pv-empty .oui-empty-text { min-width: 0; overflow-wrap: anywhere; }
}
@container oui-page (min-width: 1160px) { .pv-grid { columns: 2; } }
@container oui-page (min-width: 1800px) { .pv-grid { columns: 3; } }
</style>

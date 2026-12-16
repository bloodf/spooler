<script setup lang="ts">
import { computed, watch } from 'vue';
import Dialog from '@orca-plugins/ui-foundation/src/ui/Dialog.vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import { OuiSpool } from '@orca-plugins/ui-foundation/src/components';
import { m, spoolName, words } from '../state/main';
import { answerPick } from '../state/printers';
import { editor } from '../state/menu';
import { dialog } from '../core/dialog';
import { t, locale } from '../core/i18n';
import { formatWeight, shown, spoolDirection, spoolFraction, spoolPaint, type Spool } from '../logic/spools';
import { unitLabel } from '../logic/printers';

// After a slice, a filament that matched several spools: the user says which one is loaded on the slot it goes on.
// One at a time, never over another dialog; "Leave it as it is" changes nothing.
const pick = computed(() => (dialog.visible || editor.open ? null : m.slicePicks[0] ?? null));   // never over the open spool editor (SPL-124)
const slot = computed(() => {
  const x = pick.value;
  const p = x && m.cfg.find(c => c.id === x.printer);
  const u = p?.units[x?.unit ?? -1];
  if (!x || !p || !u) return x ? `#${x.n}` : '';
  return u.kind === 'gate' ? words.value.gateN(x.slot + 1) : unitLabel(p, u, words.value);
});
const spools = computed(() => (pick.value?.spools ?? []).map(id => m.spools.find(s => s.id === id)).filter((s): s is Spool => !!s && !s.archived));
function answer(spool: number | null) { if (pick.value) answerPick(pick.value, spool); }
// None of its spools is in the list any more (archived or deleted): nothing to choose, so the slot is left as it is.
watch([pick, spools], () => { if (pick.value && m.spools.length && !spools.value.length) answer(null); });
</script>
<template>
  <Dialog :visible="!!pick" modal :header="pick ? t('pick.title', { slot }) : ''" :draggable="false" data-test="slice-pick"
          :style="{ width: 'min(460px, calc(100vw - 32px))' }" :close-button-props="{ severity: 'secondary', text: true, rounded: true, 'aria-label': t('common.close') }"
          @update:visible="v => { if (!v) answer(null); }">
    <div v-if="pick" class="oui-stack">
      <p>{{ t('pick.text', { n: pick.n, material: pick.material || '?', printer: pick.name, slot }) }}</p>
      <div class="pk-list" role="group" :aria-label="t('pick.label', { n: pick.n })">
        <button v-for="s in spools" :key="s.id" type="button" class="pk-item" :data-pick="s.id" @click="answer(s.id)">
          <OuiSpool v-bind="spoolPaint(s.filament || {})" :direction="spoolDirection(s.filament || {})" :fraction="spoolFraction(s)" :size="32" />
          <span class="pk-t"><span class="oui-truncate">{{ s.filament?.name || spoolName(s) }}</span>
            <small class="oui-meta oui-truncate">{{ [s.filament?.vendor?.name, s.location, typeof s.remaining_weight === 'number' ? formatWeight(s.remaining_weight, shown(m.disp, 'exact_weight'), locale) : ''].filter(Boolean).join(' · ') }}</small></span>
          <span class="oui-num">{{ formatWeight(s.remaining_weight, shown(m.disp, 'exact_weight'), locale) }}</span>
        </button>
      </div>
    </div>
    <template #footer><Button severity="secondary" :label="t('pick.leave')" data-test="pick-leave" @click="answer(null)" /></template>
  </Dialog>
</template>
<style>
.pk-list { display: grid; max-height: 240px; overflow: auto; }
.orca-ui .pk-item { display: flex; align-items: center; gap: var(--oui-s2); padding: 6px var(--oui-s2); border: 0; border-radius: var(--oui-radius-sm); background: none; color: var(--oui-text);
  font: inherit; text-align: start; cursor: pointer; min-width: 0; height: 44px; box-sizing: border-box; }
.orca-ui .pk-item:hover, .orca-ui .pk-item:focus-visible { background: var(--oui-control); }
.pk-t { display: grid; flex: 1; min-width: 0; }
</style>

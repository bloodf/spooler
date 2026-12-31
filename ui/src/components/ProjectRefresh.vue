<script setup lang="ts">
import { computed } from 'vue';
import Dialog from '@orca-plugins/ui-foundation/src/ui/Dialog.vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import Checkbox from '@orca-plugins/ui-foundation/src/ui/Checkbox.vue';
import { OuiBanner, OuiSwatch } from '@orca-plugins/ui-foundation/src/components';
import { FIELDS, REPAIRS, apply, changes, closePreview, dismissBanner, openCopy, repairCount, review, rf, showFolder, type RefreshSlot, type RefreshValue } from '../state/refresh';
import { t } from '../core/i18n';

// Refresh project from Spoolman (#235): the banner raised when an opened project differs from Spoolman, and the
// preview: each slot's value now and Spoolman's, the settings to refresh, then where the refreshed copy was saved.
const hex = (c?: string) => (c ? '#' + String(c).replace(/^#/, '') : null);
const label = (f: typeof FIELDS[number]) => t(`cal.key.${f}`);
const count = computed(() => changes(rf.slots, rf.fields) + repairCount(rf.colours, rf.names, rf.repairs));
const renamable = computed(() => rf.names.filter(n => !n.skip).length);
const shown = computed(() => FIELDS.filter(f => rf.fields.includes(f)));
const skipped = computed(() => rf.slots.filter(s => s.skip));
const rows = computed(() => rf.slots.filter(s => !s.skip));
const kind = (s: RefreshSlot) => (s.mix ? t(s.gradient ? 'refresh.gradient' : 'refresh.mix', { slots: s.mix.join(', ') }) : '');
const skipText = (s: RefreshSlot) => t(`refresh.why.${s.skip || 'no_match'}`, { slots: s.skip_slots.join(', ') });
const valueWhy = (v: RefreshValue) => (v.why ? t(`refresh.why.${v.why}`) : '');
const errorText = computed(() => (rf.error ? t(`refresh.err.${rf.error}`) : ''));
function toggle(f: typeof FIELDS[number], on: boolean) {
  rf.fields = FIELDS.filter(x => (x === f ? on : rf.fields.includes(x)));
}
function toggleRepair(r: typeof REPAIRS[number], on: boolean) {
  rf.repairs = REPAIRS.filter(x => (x === r ? on : rf.repairs.includes(x)));
}
function onVisible(v: boolean) { if (!v) closePreview(); }
</script>

<template>
  <OuiBanner :show="!!rf.banner && !rf.open" tone="info" :title="t('refresh.bannerTitle')" dismissible :close-label="t('common.dismiss')" data-test="refresh-banner" @dismiss="dismissBanner">
    <span class="sp-hint-p">{{ t('refresh.bannerText') }}</span>
    <template #actions><Button severity="secondary" size="small" :label="t('refresh.review')" data-test="refresh-review" @click="review" /></template>
  </OuiBanner>
  <Dialog :visible="rf.open" modal :header="t('refresh.title')" :draggable="false" data-dlg data-test="refresh-dialog"
          :style="{ width: 'min(760px, calc(100vw - 32px))' }" :close-button-props="{ severity: 'secondary', text: true, rounded: true, 'aria-label': t('common.close') }"
          @update:visible="onVisible">
    <div class="oui-stack">
      <template v-if="rf.saved">
        <p role="status" data-test="refresh-saved">{{ t('refresh.saved', { n: rf.saved.count, name: rf.saved.name }) }}</p>
        <code class="pr-path" data-test="refresh-path">{{ rf.saved.path }}</code>
        <p v-if="rf.opened" role="status">{{ t('refresh.opened') }}</p>
        <p v-else-if="!rf.saved.can_open" class="oui-meta" data-test="refresh-no-open">{{ t('refresh.noOpen') }}</p>
      </template>
      <p v-else-if="rf.busy && !rf.slots.length" role="status">{{ t('refresh.reading') }}</p>
      <template v-else-if="rf.slots.length">
        <p>{{ t('refresh.intro') }}<template v-if="rf.project"> <strong>{{ rf.project }}</strong></template></p>
        <fieldset class="pr-fields">
          <legend class="oui-label">{{ t('refresh.fields') }}</legend>
          <span v-for="f in FIELDS" :key="f" class="oui-row"><Checkbox :model-value="rf.fields.includes(f)" binary :input-id="`pr-${f}`" :data-test="`refresh-field-${f}`" @update:model-value="(v: boolean) => toggle(f, v)" />
            <label :for="`pr-${f}`">{{ label(f) }}</label></span>
        </fieldset>
        <div v-if="rows.length && shown.length" class="pr-scroll">
          <table class="pr-table" data-test="refresh-table">
            <thead><tr><th scope="col">{{ t('refresh.slot') }}</th><th v-for="f in shown" :key="f" scope="col">{{ label(f) }}</th></tr></thead>
            <tbody>
              <tr v-for="s in rows" :key="s.slot" :data-slot="s.slot">
                <th scope="row"><span class="oui-row pr-slot"><OuiSwatch :color="hex(s.colour)" :size="14" /><span>{{ s.slot }}. {{ s.name }}</span></span>
                  <span v-if="kind(s)" class="oui-meta pr-kind">{{ kind(s) }}</span></th>
                <td v-for="f in shown" :key="f" :data-changed="s.fields[f]?.changed || undefined" :data-field="f">
                  <template v-if="s.fields[f]">
                    <span v-if="s.fields[f]!.changed">{{ s.fields[f]!.old || '—' }} → <strong>{{ s.fields[f]!.new }}</strong></span>
                    <span v-else-if="s.fields[f]!.new === null" class="oui-meta">{{ s.fields[f]!.old || '—' }} · {{ valueWhy(s.fields[f]!) }}</span>
                    <span v-else class="oui-meta">{{ s.fields[f]!.old || '—' }} · {{ t('refresh.same') }}</span>
                    <span v-if="s.fields[f]!.override" class="oui-chip pr-override" :title="t('refresh.overrideHelp')" data-test="refresh-override">{{ t('refresh.override') }}</span>
                  </template>
                </td>
              </tr>
            </tbody>
          </table>
        </div>
        <div v-if="skipped.length" class="oui-stack pr-skipped" data-test="refresh-skipped">
          <h3 class="oui-label">{{ t('refresh.skipped') }}</h3>
          <ul><li v-for="s in skipped" :key="s.slot" :data-skip="s.skip"><span class="oui-row pr-slot"><OuiSwatch :color="hex(s.colour)" :size="14" /><span>{{ s.slot }}. {{ s.name }}</span></span>
            <span class="oui-meta">{{ skipText(s) }}</span></li></ul>
        </div>
        <fieldset v-if="rf.colours.length || rf.names.length" class="oui-stack pr-repairs" data-test="refresh-repairs">
          <legend class="oui-label">{{ t('refresh.repairs') }}</legend>
          <p class="oui-meta">{{ t('refresh.repairsHelp') }}</p>
          <template v-if="rf.colours.length">
            <span class="oui-row"><Checkbox :model-value="rf.repairs.includes('colours')" binary input-id="pr-colours" data-test="refresh-repair-colours" @update:model-value="(v: boolean) => toggleRepair('colours', v)" />
              <label for="pr-colours">{{ t('refresh.repairColours', { n: rf.colours.length }) }}</label></span>
            <ul class="pr-list">
              <li v-for="c in rf.colours" :key="c.slot" :data-colour-slot="c.slot"><span class="oui-row pr-slot"><span>{{ c.slot }}. {{ c.name }}</span>
                <OuiSwatch :color="hex(c.palette[0])" :size="14" /><span aria-hidden="true">→</span><OuiSwatch v-for="(h, i) in c.palette" :key="i" :color="hex(h)" :size="14" /></span></li>
            </ul>
          </template>
          <template v-if="rf.names.length">
            <span class="oui-row"><Checkbox :model-value="rf.repairs.includes('names')" binary input-id="pr-names" :disabled="!renamable" data-test="refresh-repair-names" @update:model-value="(v: boolean) => toggleRepair('names', v)" />
              <label for="pr-names">{{ t('refresh.repairNames', { n: renamable }) }}</label></span>
            <ul class="pr-list">
              <li v-for="n in rf.names" :key="n.old" :data-rename="n.new" :data-skip="n.skip || undefined">
                <span>{{ n.slots.join(', ') }}. <code class="pr-name">{{ n.old }}</code> → <strong>{{ n.new }}</strong></span>
                <span v-if="n.skip" class="oui-meta"> · {{ t(`refresh.why.${n.skip}`) }}</span></li>
            </ul>
          </template>
        </fieldset>
        <p v-if="!count" class="oui-meta" role="status" data-test="refresh-none">{{ t('refresh.none') }}</p>
      </template>
      <p v-if="errorText" class="oui-formrow-error" role="alert" data-test="refresh-error">{{ errorText }}<template v-if="rf.detail"> ({{ rf.detail }})</template></p>
    </div>
    <template #footer>
      <template v-if="rf.saved">
        <Button severity="secondary" :label="t('refresh.showFolder')" data-test="refresh-folder" @click="showFolder" />
        <Button v-if="rf.saved.can_open && !rf.opened" :label="t('refresh.open')" data-test="refresh-open" @click="openCopy" />
        <Button severity="secondary" :label="t('common.close')" @click="closePreview" />
      </template>
      <template v-else>
        <Button severity="secondary" :label="t('common.cancel')" data-dlg="cancel" @click="closePreview" />
        <Button :label="t('refresh.apply', { n: count })" :disabled="!count || rf.busy || !rf.token" :loading="rf.busy && !!rf.slots.length" data-test="refresh-apply" @click="apply" />
      </template>
    </template>
  </Dialog>
</template>

<style>
.pr-path { display: block; overflow-wrap: anywhere; font-size: var(--oui-text-sm); padding: var(--oui-s2); background: var(--oui-raised); border-radius: var(--oui-radius, 6px); }
.pr-fields { display: flex; flex-wrap: wrap; gap: var(--oui-s2) var(--oui-s4); border: 0; padding: 0; margin: 0; }
.pr-fields > legend { margin-bottom: var(--oui-s2); }
.pr-scroll { overflow-x: auto; }
.pr-table { width: 100%; border-collapse: collapse; font-size: var(--oui-text-sm); }
.pr-table th, .pr-table td { text-align: start; vertical-align: top; padding: var(--oui-s1) var(--oui-s2); border-bottom: 1px solid var(--oui-border); }
.pr-table thead th { font-weight: 600; color: var(--oui-muted); }
.pr-table th[scope='row'] { font-weight: 500; }
.pr-table td[data-changed] { background: var(--oui-tone-soft, color-mix(in srgb, var(--oui-accent, #3b82f6) 12%, transparent)); }
.pr-slot { gap: var(--oui-s1); align-items: center; }
.pr-kind { display: block; }
.pr-override { margin-inline-start: var(--oui-s1); }
.pr-skipped ul, .pr-list { margin: 0; padding-inline-start: var(--oui-s4); }
.pr-repairs { border: 0; padding: 0; margin: 0; }
.pr-repairs > legend { margin-bottom: var(--oui-s2); }
.pr-list li { margin-bottom: var(--oui-s1); }
.pr-name { overflow-wrap: anywhere; font-size: var(--oui-text-sm); }
.pr-skipped li { margin-bottom: var(--oui-s1); }
</style>

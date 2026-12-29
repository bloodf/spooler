<script setup lang="ts">
import { computed, onBeforeUnmount, ref, watch } from 'vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import { OuiHint, OuiStatus } from '@orca-plugins/ui-foundation/src/components';
import TrayCard from './TrayCard.vue';
import SpoolPicker from './SpoolPicker.vue';
import { m, refresh, sourceOff, spoolFor, spoolIn, words } from '../state/main';
import { ui, moonActive, moonSet, bindSlot } from '../state/printers';
import { ask } from '../core/dialog';
import { t } from '../core/i18n';
import { BAMBU_EXT, linkSlot, liveUnitName, PROG_LIVE, WAIT_SLOTS_MS, type LivePrinter, type LiveUnit, type Tray } from '../logic/printers';
import { trayAt, trayBindingKey, traySpoolId } from '../logic/traySpool';

// What a live printer reports: toolheads, AMS units, external spool — or, for a single-extruder Klipper printer
// with Spoolman, the active spool Moonraker books usage to (Change Spool / Clear). A U1 toolhead or an Anycubic
// ACE slot takes a spool from here too: the link is the Spoolman location U1 Control or Kobra Control reads.
const props = defineProps<{ lv: LivePrinter; link: string }>();
const act = computed(() => {
  const j = props.lv.job;
  return m.progress.on && m.progress.slot && j && j.tray && PROG_LIVE.includes(j.state) ? j.tray : null;
});
const moon = computed(() => props.lv.spool_set && m.source === 'spoolman');
const units = computed(() => {
  return props.lv.units.map((u: LiveUnit) => {
    if (props.lv.heads) return { u, label: t('printer.toolheads') };
    if (u.kind === 'ht') return { u, label: t('printer.ht') };
    return { u, label: liveUnitName(props.lv, u, words.value) };
  });
});
const picking = computed(() => ui.picking?.moon && ui.picking.p === props.link);
const tool = (i: number) => (props.lv.heads && i < 4 ? (i + 1) as 1 | 2 | 3 | 4 : undefined);
async function clear() {
  const link = props.link, active = moonActive(link), origin = m.origin;
  if (active === null) return;
  const current = () => mounted.value && props.link === link && m.origin === origin && moonActive(link) === active;
  const yes = await ask({ title: t('moon.clearTitle'), text: t('moon.clearText', { printer: props.lv.name }),
    yes: t('moon.clear'), no: t('common.goBack') }, current);
  if (yes && current()) moonSet(link, null);
}
function pick(id: number) { ui.picking = null; moonSet(props.link, id); }

// Linking a slot: the 0-based slot U1 Control (toolhead), Kobra Control or a CANVAS (unit * 4 + slot) counts.
const mounted = ref(true);
const bindable = computed(() => !!props.lv.bind && m.source === 'spoolman');
const slotOf = (u: LiveUnit, i: number) => linkSlot(props.lv, u, i);
// A slot whose spool the printer names, or (Bambu) its RFID tag matches, keeps that spool: nothing to link by hand.
// A Bambu RFID spool not in Spoolman yet is added from its tag (New RFID spools), not linked by hand. An empty slot
// takes none, except a printer's single slot: it may not report what it holds at all (#240).
const canBind = (tr: Tray) => bindable.value && (!tr.empty || !!props.lv.single) && tr.linked !== 'printer' && tr.linked !== 'rfid' && !(props.lv.bind === 'A' && tr.rfid);
const bound = (tr: Tray) => tr.spool != null && ['u1control', 'kobracontrol', 'spooler'].includes(tr.linked || '');
const unconfirmed = (slot: number, tr: Tray) => m.unconfirmedSlots.has(props.link + ':' + slot)
  || (canBind(tr) && bound(tr) && !spoolFor.value(tr.spool));
const isBinding = (slot: number) => !!ui.picking?.bind && ui.picking.p === props.link && ui.picking.s === slot;
const printing = computed(() => !!props.lv.job && PROG_LIVE.includes(props.lv.job.state));
async function busyOk(current: () => boolean): Promise<boolean> {
  // Nothing books a CANVAS print, so changing a slot while one runs costs nothing.
  return !printing.value || props.lv.bind === 'C' || ask({ title: t('bind.busyTitle', { printer: props.lv.name }),
    text: t(props.lv.bind === 'A' ? 'bind.busyTextBambu' : 'bind.busyText', { printer: props.lv.name }),
    yes: t('bind.busyYes'), no: t('common.goBack'), danger: true }, current);
}
// The list origin is read before any question: Settings may move to another server while one is open.
async function changeBinding(slot: number, tr: Tray, picked?: number) {
  const on = picked !== undefined;
  if (on) ui.picking = null;
  const org = m.origin, link = props.link;
  const id = traySpoolId(on ? picked : tr.spool);
  if (id === null) return;
  const spool = spoolFor.value(id);
  if (!spool) return;
  // Both questions belong to this list origin, printer, slot and active row. Re-read
  // the live slot, not the tray object captured by the click (a report replaces it).
  const key = trayBindingKey(props.lv, tr, spool);
  const stillLinked = () => {
    if (!mounted.value || props.link !== link || m.origin !== org || sourceOff.value || m.live.links?.[link] !== 'live') return false;
    const lv = m.live.printers.find(p => p.link === link);
    if (!lv) return false;
    const current = trayAt(lv, slot);
    if (!current || !canBind(current) || (!on && !bound(current)) || unconfirmed(slot, current)) return false;
    const row = spoolFor.value(id);
    return !!row && trayBindingKey(lv, current, row) === key;
  };
  if (!on && !await ask({ title: t('bind.clearTitle'), text: t('bind.clearText', { name: spoolIn(spool) }),
    yes: t('bind.clear'), no: t('common.goBack') }, stillLinked)) return;
  if (stillLinked() && await busyOk(stillLinked) && stillLinked()) bindSlot(link, slot, id, on, org);
}

// A printer that hasn't reported a slot yet: a turning mark while it may still come, then why it may not.
const kobra = computed(() => props.lv.via === 'kobracontrol');
const noSlots = computed(() => !moon.value && !units.value.length && !props.lv.ext);
const emptyReport = computed(() => noSlots.value && kobra.value && props.lv.boxes_reported);
const waiting = computed(() => noSlots.value && !emptyReport.value);
const late = ref(false);
let timer: ReturnType<typeof setTimeout> | undefined;
watch(waiting, on => { clearTimeout(timer); late.value = false; if (on) timer = setTimeout(() => { late.value = true; }, WAIT_SLOTS_MS); }, { immediate: true });
onBeforeUnmount(() => { mounted.value = false; clearTimeout(timer); });
const warnLate = computed(() => late.value && (kobra.value || props.lv.bind === 'S' || !!props.lv.heads || !!props.lv.hh));
</script>
<template>
  <div class="lu oui-stack">
    <template v-if="moon">
      <h3 class="oui-label">{{ t('moon.active') }}</h3>
      <div class="oui-cards">
        <TrayCard :tray="lv.ext" :spool="spoolFor(lv.ext?.spool)" label="E" :empty-label="t('moon.none')" :empty-hint="t('moon.noneHelp')">
          <SpoolPicker v-if="picking" :label="t('moon.change')" :selected="lv.ext?.spool == null ? null : Number(lv.ext.spool)" @pick="pick" @close="ui.picking = null" />
          <template #actions>
            <Button severity="secondary" size="small" :label="picking ? t('common.cancel') : t('moon.change')" :aria-expanded="!!picking" :data-focus-key="`moon-pick:${link}`" data-act="moon-pick"
                    @click="ui.picking = picking ? null : { p: link, moon: true }" />
            <Button v-if="traySpoolId(lv.ext?.spool) !== null" severity="secondary" text size="small" :label="t('moon.clear')" :data-focus-key="`moon-clear:${link}`" @click="clear" />
          </template>
        </TrayCard>
      </div>
    </template>
    <template v-else>
      <template v-for="(x, k) in units" :key="String(x.u.id) + ':' + k">
        <h3 class="oui-label">{{ x.label }}</h3>
        <div class="oui-cards">
          <TrayCard v-for="(tr, i) in x.u.trays" :key="i" :tray="tr" :spool="spoolFor(tr.spool)" :label="lv.heads ? 'T' + (i + 1) : String(i + 1)" :tool="tool(i)" :active="!!act && act.unit === x.u.id && act.slot === i"
                    :empty-hint="canBind(tr) ? t('tray.unassigned') : undefined">
            <div v-if="unconfirmed(slotOf(x.u, i), tr)" role="status" data-test="bind-unconfirmed" class="oui-stack">
              <span class="oui-meta">{{ t('bind.unconfirmed') }}</span>
              <Button size="small" severity="secondary" :label="t('list.refresh')" @click="refresh" />
            </div>
            <SpoolPicker v-else-if="canBind(tr) && isBinding(slotOf(x.u, i))" :label="t(bound(tr) ? 'bind.change' : 'bind.assign')" :selected="tr.spool == null ? null : Number(tr.spool)" @pick="id => changeBinding(slotOf(x.u, i), tr, id)" @close="ui.picking = null" />
            <template v-if="canBind(tr) && !unconfirmed(slotOf(x.u, i), tr)" #actions>
              <Button severity="secondary" size="small" :label="isBinding(slotOf(x.u, i)) ? t('common.cancel') : t(bound(tr) ? 'bind.change' : 'bind.assign')" :aria-expanded="isBinding(slotOf(x.u, i))"
                      :aria-label="t(bound(tr) ? 'bind.changeLabel' : 'bind.assignLabel', { slot: lv.heads ? 'T' + (i + 1) : x.label + ' ' + (i + 1), printer: lv.name })"
                      data-act="bind" @click="ui.picking = isBinding(slotOf(x.u, i)) ? null : { p: link, s: slotOf(x.u, i), bind: true }" />
              <Button v-if="bound(tr)" severity="secondary" text size="small" :label="t('bind.clear')" data-act="unbind" @click="changeBinding(slotOf(x.u, i), tr)" />
            </template>
          </TrayCard>
        </div>
      </template>
      <template v-if="lv.ext && !lv.heads">
        <h3 class="oui-label">{{ t(lv.manual_holder ? 'printer.kobraHolder' : 'printer.external') }}</h3>
        <div class="oui-cards">
          <TrayCard :tray="lv.ext" :spool="spoolFor(lv.ext?.spool)" label="E" :active="!!act && act.unit === 'ext'">
            <div v-if="unconfirmed(BAMBU_EXT, lv.ext)" role="status" data-test="bind-unconfirmed" class="oui-stack">
              <span class="oui-meta">{{ t('bind.unconfirmed') }}</span>
              <Button size="small" severity="secondary" :label="t('list.refresh')" @click="refresh" />
            </div>
            <SpoolPicker v-else-if="lv.bind === 'A' && canBind(lv.ext) && isBinding(BAMBU_EXT)" :label="t(bound(lv.ext) ? 'bind.change' : 'bind.assign')" :selected="lv.ext.spool == null ? null : Number(lv.ext.spool)" @pick="id => changeBinding(BAMBU_EXT, lv.ext!, id)" @close="ui.picking = null" />
            <template v-if="lv.bind === 'A' && canBind(lv.ext) && !unconfirmed(BAMBU_EXT, lv.ext)" #actions>
              <Button severity="secondary" size="small" :label="isBinding(BAMBU_EXT) ? t('common.cancel') : t(bound(lv.ext) ? 'bind.change' : 'bind.assign')" :aria-expanded="isBinding(BAMBU_EXT)"
                      :aria-label="t(bound(lv.ext) ? 'bind.changeLabel' : 'bind.assignLabel', { slot: t('printer.external'), printer: lv.name })"
                      data-act="bind" @click="ui.picking = isBinding(BAMBU_EXT) ? null : { p: link, s: BAMBU_EXT, bind: true }" />
              <Button v-if="bound(lv.ext)" severity="secondary" text size="small" :label="t('bind.clear')" data-act="unbind" @click="changeBinding(BAMBU_EXT, lv.ext)" />
            </template>
          </TrayCard>
        </div>
      </template>
      <div v-if="noSlots" class="lu-wait oui-well" role="status" data-test="waiting">
        <OuiStatus v-if="emptyReport" state="idle">{{ t('printer.kobraEmpty') }}</OuiStatus>
        <OuiStatus v-else :state="warnLate ? 'warn' : 'connecting'">{{ warnLate ? t('printer.waitLate') : lv.heads ? t('printer.waitingHeads') : t('printer.waitingSlots') }}</OuiStatus>
        <span v-if="kobra && warnLate" class="oui-meta">{{ t('printer.kobraLate') }}</span>
        <OuiHint v-else-if="warnLate" :label="t('printer.waitLate')" :text="t('printer.waitLateHelp')" />
        <Button v-if="emptyReport || (warnLate && (kobra || lv.bind === 'S'))" severity="secondary" size="small"
                :label="t('list.refresh')" data-test="slot-refresh" @click="refresh" />
      </div>
    </template>
  </div>
</template>
<style>
.lu-wait { display: flex; flex-wrap: wrap; align-items: center; gap: var(--oui-s2); padding: var(--oui-s3); }
.lu-wait .oui-status { white-space: normal; height: auto; min-height: 22px; padding-block: 3px; }
</style>

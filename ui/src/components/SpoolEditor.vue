<script setup lang="ts">
import { computed, nextTick, ref, watch } from 'vue';
import Dialog from '@orca-plugins/ui-foundation/src/ui/Dialog.vue';
import Button from '@orca-plugins/ui-foundation/src/ui/Button.vue';
import InputText from '@orca-plugins/ui-foundation/src/ui/InputText.vue';
import Listbox from '@orca-plugins/ui-foundation/src/ui/Listbox.vue';
import MultiSelect from '@orca-plugins/ui-foundation/src/ui/MultiSelect.vue';
import Select from '@orca-plugins/ui-foundation/src/ui/Select.vue';
import SelectButton from '@orca-plugins/ui-foundation/src/ui/SelectButton.vue';
import Textarea from '@orca-plugins/ui-foundation/src/ui/Textarea.vue';
import ToggleSwitch from '@orca-plugins/ui-foundation/src/ui/ToggleSwitch.vue';
import { longList, OuiBanner, OuiFormRow, OuiHint, OuiIcon, OuiLevel, OuiPresetMatch, OuiSpool, OuiSwatch } from '@orca-plugins/ui-foundation/src/components';
import { plus, rfid, x } from '@orca-plugins/ui-foundation/src/icons';
import EditorNumber from './EditorNumber.vue';
import EditorExtra from './EditorExtra.vue';
import { boot } from '../core/boot';
import { m, note, spoolIn, spoolName } from '../state/main';
import { editor, ofdSuggest, pickParent, retryEditor, submitEditor } from '../state/menu';
import { ask } from '../core/dialog';
import { t, tn, locale } from '../core/i18n';
import { formatWeight, spoolDirection, spoolPaint, swatchHex, type Filament } from '../logic/spools';
import { matchFilament, rfidPrefill } from '../logic/rfid';
import { changed, densityFor, editable, filamentForm, filamentPayload, filled, previewFilament, problems, spoolForm, spoolPayload, wasOf,
  type FilamentForm, type Raw, type SpoolForm } from '../logic/editor';
import { useWithChanged, useWithPayload, type UseWithInfo } from '../logic/presets';

// Add Spool (pick a Spoolman filament to restock, or make a new one, then the spool) and Edit Spool, with a live preview
// drawn like the list's reels. Edit Spool is three tabs: the spool's own fields, its filament's (which every spool of that
// filament shares) and the OrcaSlicer presets made from it. Every tab stays in the form, so Save sends them all.
const adding = computed(() => editor.id == null);
const data = computed(() => editor.data);
// The editor's own answer (Settings' currency, else Spoolman's) first, else what the page last heard; blank while unknown (#233).
const priceUnit = computed(() => typeof data.value?.cur_code === 'string' ? data.value.cur_code || null : m.curCode || null);
const defs = computed(() => ({ spool: editable(data.value?.fields?.spool, boot.own_fields), filament: editable(data.value?.fields?.filament, boot.own_fields) }));
const raw = computed<Raw | undefined>(() => data.value?.spool ?? undefined);
const rawFil = computed<Raw | undefined>(() => raw.value?.filament ?? undefined);
const step = ref<1 | 2>(1);
type Tab = 'spool' | 'filament' | 'presets';
const tab = ref<Tab>('spool');
// A new filament: what it is first; diameter, density, temperatures and weights are filled from its material and stay folded.
const moreOpen = ref(false);
const source = ref<'existing' | 'new'>('existing');
const pickId = ref<number | null>(null);
const sf = ref<SpoolForm>(spoolForm(undefined, []));
const ff = ref<FilamentForm>(filamentForm(undefined, []));
const tried = ref(false);
// Use with: the printers this spool's own preset is made for, while presets are made per spool (Settings > Presets).
const uw = computed<UseWithInfo | undefined>(() => data.value?.use_with);
const showUseWith = computed(() => !adding.value && !!uw.value?.printers?.length && (uw.value.on || uw.value.value !== null));
const useWith = ref<string[]>([]);
// Add Spool: the Open Filament Database proposal picked for the new spool (its OFD id), see Find a community preset below.
const ofdPick = ref<string | null>(null);
// OrcaSlicer preset (orca_filament_preset): one of your own filament presets for the spool, or for every spool of the filament.
// Typed names are taken too (a preset of a printer not selected now is not listed by OrcaSlicer's compatibility).
const pl = computed<{ presets: string[]; spool: string; filament: string } | undefined>(() => data.value?.preset_link);
const linkSpool = ref('');
const linkFil = ref('');
const linkOf = (v: unknown) => (typeof v === 'string' ? v.trim() : '');
let suggested: number | null = null;
// Based on: per printer, the OrcaSlicer system preset Spooler's preset of this filament copies (filmatch's pick, Advanced
// tuning's, or one picked here by hand); Change picks another at once (remembered by the plugin). The plugin's score and
// reasons stay in the plugin, and so does where the pick came from: the row shows the preset's name, without the printer
// part its label already says. A pick made by hand (or in Add Spool) is known by the Automatic choice Change then offers.
// An Open Filament Database preset is picked in Add Spool only (Find a community preset); here it shows as the pick, and Change
// offers the OrcaSlicer candidates and Automatic.
type MatchRow = { target: string; label: string; name: string; source: 'auto' | 'tuned' | 'remembered' | 'ofd'; confident: boolean; candidates: { name: string }[] };
const matches = computed<MatchRow[]>(() => (Array.isArray(data.value?.preset_match) ? data.value.preset_match : []));
// review: said by a small mark beside a pick the plugin was not sure of (another preset came close).
const matchLabels = computed(() => ({ change: t('match.change'), none: t('match.none'), review: t('match.review'), auto: t('match.auto'), autoHint: t('match.autoHint') }));
const pickMatch = (row: MatchRow, name: string | null) => pickParent(rawFil.value?.id ?? null, row.target, name);
const tabs = computed(() => [{ value: 'spool', label: t('list.col.spool') }, { value: 'filament', label: t('editor.tabFilament') },
  ...(pl.value || matches.value.length || showUseWith.value ? [{ value: 'presets', label: t('presets.title') }] : [])]);
// The keyboard starts in the form (the dialog itself would start on its Close button): the filament search, or the first
// field. The field is marked `autofocus` too: the dialog focuses that when it has opened, if the data came before then.
function focusFirst() {
  void nextTick(() => { const el = document.querySelector<HTMLElement>(adding.value ? '.se-pick input, #se-vendor' : '#se-initial'); el?.setAttribute('autofocus', ''); el?.focus(); });
}

watch(data, d => {
  if (!d) return;
  // A new RFID spool opens as the printer reported it, on the Spoolman filament it restocks when one matches.
  const pre = editor.rfid ? rfidPrefill(editor.rfid.offer) : null;
  sf.value = spoolForm(pre?.spool ?? raw.value, defs.value.spool);
  ff.value = filamentForm(pre?.filament ?? rawFil.value, defs.value.filament);
  step.value = 1; tab.value = 'spool'; moreOpen.value = !adding.value || !!pre;
  pickId.value = editor.rfid ? matchFilament(d.filaments, editor.rfid.offer) : null;
  source.value = (d.filaments ?? []).length && (!pre || pickId.value !== null) ? 'existing' : 'new';
  tried.value = false; suggested = pre?.filament.density ?? null;
  useWith.value = [...(d.use_with?.value ?? [])];
  ofdPick.value = null;
  linkSpool.value = d.preset_link?.spool ?? ''; linkFil.value = d.preset_link?.filament ?? '';
  void nextTick(() => { opened = formState(); });   // after the watchers that fill in from the material
  focusFirst();
}, { immediate: true });
// Escape, X and Cancel ask before unsaved edits are thrown away, as Settings does (SPL-076).
let opened = '';
const formState = () => JSON.stringify([sf.value, ff.value, useWith.value, linkSpool.value, linkFil.value, ofdPick.value, pickId.value, source.value]);
async function close() {
  if (editor.busy) return;
  if (data.value && opened && formState() !== opened && !await ask({ title: t('set.discardTitle'), text: t('editor.discardText'),
    yes: t('set.discard'), no: t('set.keepEditing'), danger: true })) return;
  editor.open = false;
}
// The new filament was made but Spoolman refused the spool: it is an existing filament now, picked for the retry.
watch(() => editor.made, id => {
  if (id == null || !editor.data) return;
  editor.data.filaments = [...(editor.data.filaments ?? []), { ...previewFilament(ff.value), id }];
  source.value = 'existing'; pickId.value = id;
});
// A new filament gets the usual density of its material until the user types another.
watch(() => ff.value.material, mat => {
  const d = densityFor(mat);
  if (adding.value && d !== null && (ff.value.density === null || ff.value.density === suggested)) { ff.value.density = d; suggested = d; }
});

const sources = computed(() => [{ value: 'existing', label: t('editor.existing') }, { value: 'new', label: t('editor.new') }]);
// A filament in the list: its name, then its manufacturer and its material (left out when the name already says it).
const filaments = computed(() => ((data.value?.filaments ?? []) as Raw[])
  .map(f => { const name = f.name || t('editor.unnamed'), material = f.material && !name.toLowerCase().includes(String(f.material).toLowerCase()) ? f.material : '';
    return { value: f.id as number, name, sub: [f.vendor?.name, material].filter(Boolean).join(' · '), label: [f.vendor?.name, name, material].filter(Boolean).join(' · '), f: f as Filament }; })
  .sort((a, b) => a.label.localeCompare(b.label, locale.value)));
// The preview and the wide dialog come with the fields; picking a filament to restock is a list, which shows it already.
const listStep = computed(() => adding.value && step.value === 1 && source.value === 'existing');
// Enter with the keyboard on the row already picked goes on (the list itself would only unpick it): what was picked when the key went down, before the list handles it.
let hadPick: number | null = null;
const enterDown = () => { hadPick = pickId.value; };
const enterOn = () => { if (pickId.value !== null && hadPick === pickId.value) next(); };
const materials = computed(() => [...new Set([...m.spools.map(s => s.filament?.material), ...((data.value?.filaments ?? []) as Raw[]).map(f => f.material)].filter(Boolean) as string[])].sort());
const picked = computed(() => filaments.value.find(o => o.value === pickId.value)?.f ?? null);
const withFilament = computed(() => !adding.value || source.value === 'new');
const baseSpool = computed(() => (raw.value ? spoolForm(raw.value, defs.value.spool) : undefined));
const issues = computed(() => problems(sf.value, withFilament.value ? ff.value : null, defs.value, adding.value, baseSpool.value));
const err = (key: string) => (tried.value || key === 'remaining_weight' || key === 'initial_weight') && issues.value[key] ? t(`editor.problem.${issues.value[key]}` as any) : undefined;
// Which tab holds a field with a problem; Save opens it, so a refused save is never about a field out of sight.
const tabOf = (key: string): Tab => (key === 'density' || key === 'diameter' || key.startsWith('filament.') ? 'filament' : 'spool');
const badTab = (v: string) => tried.value && Object.keys(issues.value).some(k => tabOf(k) === v);
const shared = computed(() => m.spools.filter(s => rawFil.value?.id != null && s.filament?.id === rawFil.value.id && s.id !== editor.id).length);
const title = computed(() => (adding.value ? t('editor.addTitle') : t('editor.editTitle', { name: spoolIn(editor.id) })));

// ------------------------------------------------------------------ preview
const pf = computed<Filament>(() => (adding.value && source.value === 'existing' ? picked.value ?? {} : previewFilament(ff.value)));
const start = computed(() => sf.value.initial_weight ?? pf.value.weight ?? null);
const left = computed(() => sf.value.remaining_weight ?? (adding.value ? start.value : null));
const fraction = computed(() => (typeof start.value === 'number' && start.value > 0 && typeof left.value === 'number' ? Math.max(0, Math.min(1, left.value / start.value)) : null));
const w = (g: number | null) => formatWeight(g, true, locale.value);
const weightLine = computed(() => (left.value === null ? t('spool.unknownLeft')
  : start.value === null ? w(left.value) : `${w(left.value)} ${t('weight.of', { total: w(start.value) })}`));
const sub = computed(() => [pf.value.vendor?.name, pf.value.material, typeof pf.value.diameter === 'number' ? `${new Intl.NumberFormat(locale.value).format(pf.value.diameter)} mm` : ''].filter(Boolean).join(' · '));

// ------------------------------------------------------------------ Find a community preset (Add Spool only)
// The Open Filament Database is contacted only after the user clicks Look up (the plugin keeps that consent; then a later
// Add Spool looks up by itself). A proposal picked here goes with the create: the plugin fetches that preset once and
// remembers it for the filament on every printer it fits, as Edit Spool's Change did.
const ofdFor = computed(() => {
  const f = source.value === 'existing' ? picked.value : null;
  const vendor = (f ? f.vendor?.name : ff.value.vendor) ?? '', material = (f ? f.material : ff.value.material) ?? '';
  return { vendor: vendor.trim(), material: material.trim(), name: ((f ? f.name : ff.value.name) ?? '').trim() };
});
const ofdKey = computed(() => `${ofdFor.value.vendor}|${ofdFor.value.material}`.toLowerCase());
const ofdReady = computed(() => !!ofdFor.value.vendor && !!ofdFor.value.material);
const ofdNow = computed(() => (editor.ofd?.key === ofdKey.value ? editor.ofd : null));
const ofdList = computed(() => ofdNow.value?.list ?? []);
const ofdChosen = computed(() => ofdList.value.find(c => c.id === ofdPick.value) ?? null);
const ofdLabels = computed(() => ({ ...matchLabels.value, none: t('ofd.notPicked') }));
function lookUp(consent: boolean, retry = false) { if (ofdReady.value) ofdSuggest(ofdFor.value.vendor, ofdFor.value.material, ofdFor.value.name, consent, retry); }
const pickOfd = (name: string | null) => { ofdPick.value = (name && ofdList.value.find(c => c.name === name)?.id) || null; };
// With consent given, opening the spool step looks up by itself; another manufacturer or material forgets the pick.
watch([step, ofdKey], () => {
  if (!adding.value || step.value !== 2) return;
  if (ofdChosen.value === null) ofdPick.value = null;
  if (data.value?.ofd_consent && ofdReady.value && !ofdNow.value) lookUp(false);
});

// ------------------------------------------------------------------ colours
// A colour left unset becomes grey once there are several: a multi-colour filament names every one.
const addColour = () => { ff.value.colors = [...ff.value.colors.map(c => c || '#888888'), ff.value.colors.at(-1) || '#888888']; };
const removeColour = (i: number) => { ff.value.colors = ff.value.colors.filter((_, j) => j !== i); };
const setColour = (i: number, v: string) => { ff.value.colors = ff.value.colors.map((c, j) => (j === i ? v : c)); };
function typedHex(i: number, el: HTMLInputElement) {
  const v = el.value.trim();
  const hex = /^#?[0-9a-f]{6}$/i.test(v) ? swatchHex(v) : '';
  if (hex) setColour(i, hex.toLowerCase());
  el.value = swatchHex(ff.value.colors[i]).toUpperCase();   // a partial code is not kept
}
const directions = computed(() => (['coaxial', 'longitudinal'] as const).map(v => ({ value: v, label: t(`editor.${v}`) })));

// ------------------------------------------------------------------ steps and save
const stepOk = computed(() => (source.value === 'existing' ? pickId.value !== null
  : !Object.keys(issues.value).some(k => k === 'density' || k === 'diameter' || k.startsWith('filament.'))));
function next() {
  tried.value = true;
  if (stepOk.value) { step.value = 2; tried.value = false; void nextTick(() => document.getElementById('se-initial')?.focus()); }
  else if (source.value === 'new') moreOpen.value = true;   // the problem may be in the folded details
}
async function save() {
  tried.value = true;
  if (adding.value && step.value === 1) { next(); return; }
  const bad = Object.keys(issues.value);
  if (bad.length && !adding.value && !bad.some(k => tabOf(k) === tab.value)) tab.value = tabOf(bad[0]);
  if (bad.length || editor.busy) return;
  const spool = spoolPayload(sf.value, defs.value.spool);
  if (adding.value) {
    const tag = editor.rfid ? { tag: editor.rfid.offer.tag } : {};
    const ofd = ofdChosen.value ? { ofd: ofdChosen.value.id } : {};
    submitEditor(source.value === 'existing' ? { action: 'create', filament_id: pickId.value, spool: filled(spool), ...tag, ...ofd }
      : { action: 'create', spool: filled(spool), filament: filled(filamentPayload(ff.value, defs.value.filament)), ...tag, ...ofd });
    return;
  }
  const sCh = changed(spool, spoolPayload(spoolForm(raw.value, defs.value.spool), defs.value.spool));
  // Spoolman keeps the used grams: a new starting weight alone would move the grams left, so those go with it.
  if ('initial_weight' in sCh && spool.remaining_weight !== null) sCh.remaining_weight = spool.remaining_weight;
  if (showUseWith.value && useWithChanged(useWith.value, uw.value?.value ?? null)) sCh.use_with = useWithPayload(useWith.value);
  const fCh = changed(filamentPayload(ff.value, defs.value.filament), filamentPayload(filamentForm(rawFil.value, defs.value.filament), defs.value.filament));
  if (pl.value && linkOf(linkSpool.value) !== pl.value.spool) sCh.preset_link = linkOf(linkSpool.value) || null;
  if (pl.value && linkOf(linkFil.value) !== pl.value.filament) fCh.preset_link = linkOf(linkFil.value) || null;
  if (!Object.keys(sCh).length && !Object.keys(fCh).length) { editor.open = false; note('info', t('editor.noChanges')); return; }
  // A new location unlinks a U1 toolhead bound by its location: asked first, as the detail's Move does.
  const listed = m.spools.find(s => s.id === editor.id);
  if ('location' in sCh && listed?.u1_bound && !await ask({ title: t('menu.move'), text: t('confirm.unlink', { location: listed.location }),
    yes: t('confirm.unlinkYes'), no: t('common.goBack'), danger: true })) return;
  // Use with is kept as Spoolman stores it, so the plugin can tell whether it changed there meanwhile.
  const wasSpool = { ...wasOf(raw.value, sCh), ...('use_with' in sCh ? { use_with: raw.value?.extra?.use_with ?? null } : {}),
    ...('preset_link' in sCh ? { preset_link: raw.value?.extra?.orca_filament_preset ?? null } : {}) };
  const wasFil = { ...wasOf(rawFil.value, fCh), id: rawFil.value?.id ?? null,
    ...('preset_link' in fCh ? { preset_link: rawFil.value?.extra?.orca_filament_preset ?? null } : {}) };
  submitEditor({ action: 'save', spool: sCh, filament: fCh, was: { spool: wasSpool, filament: wasFil } });
}
</script>

<template>
  <Dialog :visible="editor.open" modal :header="title" :draggable="false" class="se-dialog" data-test="editor"
          :style="{ width: `min(${listStep ? 600 : 940}px, calc(100vw - 32px))` }" :close-button-props="{ severity: 'secondary', text: true, rounded: true, 'aria-label': t('common.close') }"
          @update:visible="v => { if (!v) void close(); }">
    <div class="se">
      <OuiBanner v-if="editor.error" tone="error" :title="editor.error" role="alert" data-test="editor-error" />
      <Button v-if="!data && editor.error" :label="t('common.retry')" data-test="editor-retry" @click="retryEditor" />
      <OuiBanner v-if="editor.rfid" tone="info" :icon="rfid" :title="t('rfid.editorTitle', { where: editor.rfid.where })" data-test="editor-rfid">{{ t('rfid.editorText') }}</OuiBanner>
      <p v-if="!data && !editor.error" class="oui-meta" role="status">{{ t('common.loading') }}</p>
      <div v-if="data" class="se-grid" :data-solo="listStep || undefined">
        <form id="se-form" class="se-form" novalidate @submit.prevent="save">
          <p v-if="adding" class="oui-label se-step" aria-live="polite">{{ t('editor.step', { n: step, name: step === 1 ? t('editor.stepFilament') : t('editor.stepSpool') }) }}</p>
          <SelectButton v-else v-model="tab" :options="tabs" option-label="label" option-value="value" :allow-empty="false" :aria-label="t('editor.tabs')" class="se-tabs" data-test="editor-tabs">
            <template #option="{ option }"><span :data-tab="option.value">{{ option.label }}</span><span v-if="badTab(option.value)" class="se-tabflag" :title="t('set.hasError')"><span class="oui-sr">{{ t('set.hasError') }}</span></span></template>
          </SelectButton>

          <template v-if="adding && step === 1">
            <SelectButton v-model="source" :options="sources" option-label="label" option-value="value" :allow-empty="false" :aria-label="t('editor.sourceLabel')" data-test="editor-source" />
            <div v-if="source === 'existing'" class="oui-field se-pick" @keydown.enter.capture="enterDown" @keydown.enter="enterOn">
              <label id="se-pick-l">{{ t('editor.pick') }}</label>
              <!-- The list is the step: always open, searched by typing. A double click goes on, and so does Enter: from the search it picks the row the arrows are on and submits the form; on the picked row itself, see enterOn. A picked row stays picked. -->
              <Listbox :model-value="pickId" :options="filaments" option-label="label" option-value="value" filter :filter-placeholder="t('editor.pickSearch')" scroll-height="228px"
                       :virtual-scroller-options="longList(filaments.length, 38)" :invalid="tried && pickId === null" :empty-message="t('editor.noFilaments')" :empty-filter-message="t('picker.noMatch')"
                       aria-labelledby="se-pick-l" aria-describedby="se-pick-h" data-test="editor-pick" @update:model-value="v => { if (v != null) pickId = v; }" @option-dblclick="next">
                <template #option="{ option }"><span class="se-opt" :data-filament="option.value" :data-label="option.label"><OuiSwatch v-bind="spoolPaint(option.f)" /><span class="oui-truncate oui-strong">{{ option.name }}</span>
                  <span v-if="option.sub" class="oui-meta oui-truncate se-opt-sub">{{ option.sub }}</span></span></template>
              </Listbox>
              <p id="se-pick-h" class="oui-meta" :class="{ 'se-bad': tried && pickId === null }">{{ tried && pickId === null ? t('editor.pickPh') : t('editor.pickHelp') }}</p>
            </div>
          </template>

          <section v-if="!adding || step === 2" v-show="adding || tab === 'spool'" class="se-sec" :aria-label="t('editor.stepSpool')" data-test="editor-spool">
            <OuiFormRow :label="t('editor.initial')" for="se-initial" :error="err('initial_weight')">
              <EditorNumber id="se-initial" v-model="sf.initial_weight" :min="0" :max="100000" :digits="1" unit="g" :placeholder="typeof pf.weight === 'number' ? w(pf.weight) : undefined" :invalid="!!err('initial_weight')" /></OuiFormRow>
            <OuiFormRow :label="t('editor.remaining')" for="se-left" :error="err('remaining_weight')">
              <EditorNumber id="se-left" v-model="sf.remaining_weight" :min="0" :max="100000" :digits="1" unit="g" :placeholder="adding ? t('editor.sameAsStart') : undefined" :invalid="!!err('remaining_weight')" /></OuiFormRow>
            <OuiFormRow :label="t('menu.location')" for="se-loc">
              <InputText id="se-loc" v-model="sf.location" maxlength="64" list="se-locs" /></OuiFormRow>
            <datalist id="se-locs"><option v-for="l in [...new Set(m.spools.map(s => s.location).filter(Boolean))]" :key="l" :value="l" /></datalist>
            <OuiFormRow :label="t('editor.lot')" for="se-lot"><InputText id="se-lot" v-model="sf.lot_nr" maxlength="64" /></OuiFormRow>
            <OuiFormRow :label="t('detail.price')" for="se-price"><EditorNumber id="se-price" v-model="sf.price" :min="0" :max="10000000" :digits="2" :unit="priceUnit" /></OuiFormRow>
            <OuiFormRow :label="t('menu.noteLabel')" for="se-note" stacked><Textarea id="se-note" v-model="sf.comment" maxlength="1024" rows="2" auto-resize fluid /></OuiFormRow>
            <OuiFormRow v-if="!adding" :label="t('editor.archived')" for="se-arch"><ToggleSwitch v-model="sf.archived" input-id="se-arch" /></OuiFormRow>
            <h3 v-if="defs.spool.length" class="oui-label se-h" data-test="editor-own-spool">{{ t('editor.ownFields') }}</h3>
            <OuiFormRow v-for="d in defs.spool" :key="d.key" :label="d.name || d.key" :for="`se-sx-${d.key}`" :error="err('spool.' + d.key)">
              <EditorExtra v-model="sf.extra[d.key]" :def="d" :id="`se-sx-${d.key}`" :invalid="!!err('spool.' + d.key)" /></OuiFormRow>
            <!-- The Open Filament Database is asked only from here, by this button (or by itself once that was allowed). -->
            <OuiFormRow v-if="adding" :label="t('ofd.start')" stacked data-test="editor-ofd">
              <p v-if="!ofdReady" class="oui-meta">{{ t('ofd.needVendor') }}</p>
              <template v-else-if="!ofdList.length">
                <div class="oui-row">
                  <Button v-if="!ofdNow || ofdNow.busy || ofdNow.error" severity="secondary" size="small" :label="ofdNow?.error ? t('common.retry') : t('ofd.lookup')" :loading="!!ofdNow?.busy"
                          data-test="ofd-lookup" @click="lookUp(true, !!ofdNow?.error)" />
                  <span v-if="ofdNow && !ofdNow.busy" class="oui-meta" role="status" data-test="ofd-none">{{ ofdNow.error ? t('ofd.failed') : t('ofd.noneFound', { vendor: ofdFor.vendor, material: ofdFor.material }) }}</span>
                  <span v-else-if="ofdNow" class="oui-sr" role="status">{{ t('ofd.looking') }}</span>
                  <span v-else-if="!data.ofd_consent" class="oui-meta">{{ t('ofd.askFirst') }}</span>
                  <OuiHint :label="t('ofd.title')" :text="t('ofd.credit')" data-test="ofd-credit" />
                </div>
                <p class="oui-meta">{{ t('ofd.notPicked') }}</p>
              </template>
              <div v-else class="oui-row se-ofd">
                <OuiPresetMatch :name="ofdChosen?.name ?? null" :confident="true" :remembered="!!ofdChosen" :labels="ofdLabels"
                                :candidates="ofdList.map(c => ({ name: c.name }))" @pick="pickOfd" />
                <OuiHint :label="t('ofd.title')" :text="t('ofd.credit')" data-test="ofd-credit" />
              </div>
            </OuiFormRow>
          </section>

          <section v-if="withFilament && (!adding || step === 1)" v-show="adding || tab === 'filament'" class="se-sec" :aria-label="t('editor.filament')" data-test="editor-filament">
            <h3 v-if="adding" class="oui-label se-h">{{ t('editor.new') }}</h3>
            <OuiBanner v-else tone="info" :title="shared ? tn('editor.shared', shared) : t('editor.sharedNone')" data-test="editor-shared" />
            <datalist id="se-vendors"><option v-for="v in data.vendors" :key="v" :value="v" /></datalist>
            <datalist id="se-mats"><option v-for="v in materials" :key="v" :value="v" /></datalist>
            <OuiFormRow :label="t('disp.head_vendor')" for="se-vendor"><InputText id="se-vendor" v-model="ff.vendor" maxlength="64" list="se-vendors" /></OuiFormRow>
            <OuiFormRow :label="t('editor.name')" for="se-name"><InputText id="se-name" v-model="ff.name" maxlength="64" /></OuiFormRow>
            <OuiFormRow :label="t('filters.material')" for="se-mat"><InputText id="se-mat" v-model="ff.material" maxlength="64" list="se-mats" /></OuiFormRow>
            <OuiFormRow :label="t('editor.colour')" for="se-col-0">
              <span class="se-cols">
                <!-- No colour yet: a hatched box, never a grey that reads as a colour someone chose. -->
                <span v-for="(c, i) in ff.colors" :key="i" class="se-col" :data-none="!swatchHex(c) || undefined">
                  <input :id="`se-col-${i}`" type="color" :value="swatchHex(c) || '#888888'" :aria-label="t('editor.colourN', { n: i + 1 })" @input="e => setColour(i, (e.target as HTMLInputElement).value)">
                  <!-- Typed or pasted (makers print the hex code): taken once it is a whole code, else put back (SPL-081). -->
                  <input class="oui-input se-hex" :value="swatchHex(c).toUpperCase()" maxlength="7" spellcheck="false" autocomplete="off" placeholder="#RRGGBB"
                         :aria-label="t('editor.hexN', { n: i + 1 })" :data-test="`editor-hex-${i}`" @change="e => typedHex(i, e.target as HTMLInputElement)">
                  <Button v-if="ff.colors.length > 1" severity="secondary" text size="small" :aria-label="t('editor.removeColour', { n: i + 1 })" :title="t('editor.removeColour', { n: i + 1 })"
                          @click="removeColour(i)"><template #icon><OuiIcon :icon="x" :size="12" /></template></Button>
                </span>
                <Button v-if="ff.colors.length === 1 && swatchHex(ff.colors[0])" severity="secondary" text size="small" :label="t('editor.noColour')" data-test="editor-no-colour"
                        @click="ff.colors = ['']" />
                <Button v-if="ff.colors.length < 8" severity="secondary" text size="small" :label="t('editor.addColour')" data-test="editor-add-colour" @click="addColour">
                  <template #icon><OuiIcon :icon="plus" :size="14" /></template></Button>
              </span></OuiFormRow>
            <OuiFormRow v-if="ff.colors.length > 1" :label="t('editor.direction')" for="se-dir">
              <Select v-model="ff.direction" input-id="se-dir" :options="directions" option-label="label" option-value="value" /></OuiFormRow>
            <details class="se-more" :open="moreOpen" data-test="editor-more" @toggle="e => (moreOpen = (e.target as HTMLDetailsElement).open)">
              <summary class="oui-label se-h">{{ t('editor.more') }}</summary>
              <div class="se-more-rows">
                <OuiFormRow :label="t('disp.diameter')" for="se-dia" :error="err('diameter')">
                  <EditorNumber id="se-dia" v-model="ff.diameter" :min="0" :max="10" :digits="2" unit="mm" :invalid="!!err('diameter')" /></OuiFormRow>
                <OuiFormRow :label="t('editor.density')" for="se-den" :error="err('density')">
                  <EditorNumber id="se-den" v-model="ff.density" :min="0" :max="100" :digits="3" unit="g/cm³" :invalid="!!err('density')" /></OuiFormRow>
                <OuiFormRow :label="t('editor.nozzle')" for="se-noz"><EditorNumber id="se-noz" v-model="ff.settings_extruder_temp" :min="0" :max="600" unit="°C" /></OuiFormRow>
                <OuiFormRow :label="t('editor.bed')" for="se-bed"><EditorNumber id="se-bed" v-model="ff.settings_bed_temp" :min="0" :max="300" unit="°C" /></OuiFormRow>
                <OuiFormRow :label="t('editor.weight')" for="se-fw"><EditorNumber id="se-fw" v-model="ff.weight" :min="0" :max="100000" :digits="1" unit="g" /></OuiFormRow>
                <OuiFormRow :label="t('editor.spoolWeight')" for="se-sw"><EditorNumber id="se-sw" v-model="ff.spool_weight" :min="0" :max="100000" :digits="1" unit="g" /></OuiFormRow>
              </div>
            </details>
            <h3 v-if="defs.filament.length" class="oui-label se-h" data-test="editor-own-filament">{{ t('editor.ownFields') }}</h3>
            <OuiFormRow v-for="d in defs.filament" :key="d.key" :label="d.name || d.key" :for="`se-fx-${d.key}`" :error="err('filament.' + d.key)">
              <EditorExtra v-model="ff.extra[d.key]" :def="d" :id="`se-fx-${d.key}`" :invalid="!!err('filament.' + d.key)" /></OuiFormRow>
          </section>

          <!-- Presets: your own preset for the spool or for its filament, the OrcaSlicer preset Spooler copies on each printer, and the printers a spool preset is for. -->
          <section v-if="!adding" v-show="tab === 'presets'" class="se-sec" :aria-label="t('presets.title')" data-test="editor-presets">
            <template v-if="pl">
              <OuiFormRow :label="t('editor.linkSpool')" for="se-link">
                <Select v-model="linkSpool" input-id="se-link" :options="pl.presets" :virtual-scroller-options="longList(pl.presets.length, 32)" editable show-clear :placeholder="t('editor.presetLinkNone')" fluid aria-describedby="se-link-h" data-test="editor-link" />
                <OuiHint id="se-link-h" :label="t('editor.linkSpool')" :text="t('editor.presetLinkHelp')" /></OuiFormRow>
              <OuiFormRow :label="t('editor.linkFil')" for="se-link-fil">
                <Select v-model="linkFil" input-id="se-link-fil" :options="pl.presets" :virtual-scroller-options="longList(pl.presets.length, 32)" editable show-clear :placeholder="t('editor.presetLinkNone')" fluid aria-describedby="se-link-fil-h" data-test="editor-link-fil" />
                <OuiHint id="se-link-fil-h" :label="t('editor.linkFil')" :text="t('editor.presetLinkFilHelp')" /></OuiFormRow>
            </template>
            <h3 v-if="matches.length" class="oui-label se-h oui-row">{{ t('match.title') }}<OuiHint :label="t('match.title')" :text="t('match.help')" /></h3>
            <OuiFormRow v-for="row in matches" :key="row.target" :label="row.label" data-test="editor-match">
              <OuiPresetMatch :name="row.name" :confident="row.confident" :remembered="row.source === 'remembered' || row.source === 'ofd'"
                              :candidates="row.candidates.map(c => ({ name: c.name }))" :labels="matchLabels" :busy="editor.busy"
                              @pick="name => pickMatch(row, name)" /></OuiFormRow>
            <OuiFormRow v-if="showUseWith" :label="t('presets.useWith')" for="se-usewith">
              <MultiSelect v-model="useWith" input-id="se-usewith" :options="uw?.printers ?? []" option-label="label" option-value="target" display="chip"
                           :placeholder="t('presets.useWithAuto')" :show-toggle-all="false" aria-describedby="se-usewith-h" data-test="editor-usewith" />
              <OuiHint id="se-usewith-h" :label="t('presets.useWith')" :text="t('presets.useWithHelp')" /></OuiFormRow>
          </section>
        </form>

        <aside v-if="!listStep" class="se-preview" :aria-label="t('editor.preview')" data-test="editor-preview">
          <p class="oui-label">{{ t('editor.preview') }}</p>
          <div class="se-card">
            <div class="se-well oui-well"><OuiSpool v-bind="spoolPaint(pf)" :direction="spoolDirection(pf)" :fraction="fraction" :size="120" /></div>
            <div class="se-id">
              <p class="oui-meta">{{ adding ? t('editor.newSpool') : spoolName(m.spools.find(x => x.id === editor.id), editor.id ?? undefined) }}</p>
              <p class="se-name" data-test="preview-name">{{ pf.name || t('editor.unnamed') }}</p>
              <p v-if="sub" class="oui-meta se-sub"><OuiSwatch v-bind="spoolPaint(pf)" />{{ sub }}</p>
              <p class="oui-num se-w" data-test="preview-weight">{{ weightLine }}</p>
              <OuiLevel :fraction="fraction" />
              <p v-if="sf.location.trim()" class="oui-meta">{{ sf.location.trim() }}</p>
            </div>
          </div>
        </aside>
      </div>
    </div>
    <template #footer>
      <Button severity="secondary" :label="t('common.cancel')" data-test="editor-cancel" @click="close" />
      <Button v-if="adding && step === 2" severity="secondary" :label="t('editor.back')" data-test="editor-back" @click="step = 1" />
      <Button v-if="data && adding && step === 1" :label="t('editor.next')" data-test="editor-next" @click="next" />
      <Button v-else-if="data" type="submit" form="se-form" :label="adding ? t('editor.addTitle') : t('common.save')" :loading="editor.busy" data-test="editor-save" />
    </template>
  </Dialog>
</template>

<style>
.se { display: grid; gap: var(--oui-s3); container: se / inline-size; }
.se-hex { width: 6.5em; font-family: var(--oui-mono, ui-monospace, monospace); }
.se-grid { display: grid; gap: var(--oui-s4); grid-template-columns: minmax(0, 1fr); align-items: start; }
@container se (min-width: 720px) { .se-grid:not([data-solo]) { grid-template-columns: minmax(0, 1fr) 280px; } .se-preview { position: sticky; top: 0; } }
.se-form { display: grid; gap: var(--oui-s3); container: oui-form / inline-size; min-width: 0; }
.se-sec { display: grid; border: 1px solid var(--oui-border); border-radius: var(--oui-radius); }
.se-sec > * + * { border-top: 1px solid var(--oui-border); }
.se-sec > datalist { display: none; }
.se-sec .oui-formrow-control > .oui-multiselect { flex: 1 1 160px; min-width: 0; }
.se-ofd { align-items: flex-start; flex-wrap: nowrap; width: 100%; }
.se-tabs { justify-self: start; }
.se-tabflag { display: inline-block; width: 6px; height: 6px; margin-inline-start: 6px; border-radius: 50%; background: var(--oui-danger); vertical-align: middle; }
.se-more > summary { cursor: pointer; }
.se-more-rows > * { border-top: 1px solid var(--oui-border); }
.se-h { padding: var(--oui-s2) var(--oui-s4); }
.se-step { margin: 0; }
.se-pick { gap: var(--oui-s1); }
.se-opt { display: flex; align-items: center; gap: var(--oui-s2); min-width: 0; width: 100%; }
.se-opt > .oui-swatch { flex: none; }
.se-opt-sub { margin-inline-start: auto; padding-inline-start: var(--oui-s3); flex: none; max-width: 50%; }
.se-bad { color: var(--oui-danger); }
.se-cols { display: flex; flex-wrap: wrap; align-items: center; gap: var(--oui-s2); }
.se-col { display: inline-flex; align-items: center; }
.se-col[data-none] > input[type=color] { background: repeating-linear-gradient(135deg, var(--oui-control-border) 0 2px, transparent 2px 7px); }
.se-col[data-none] > input[type=color]::-webkit-color-swatch { opacity: 0; }
.se-col[data-none] > input[type=color]::-moz-color-swatch { opacity: 0; }
.se-col input[type=color] { width: 40px; height: var(--oui-control-sm, 32px); padding: 0; border: 1px solid var(--oui-control-border); border-radius: var(--oui-radius); background: none; }
.se-preview { display: grid; gap: var(--oui-s2); }
.se-card { display: grid; gap: var(--oui-s3); }
.se-well { display: grid; place-items: center; padding: var(--oui-s4); }
.se-id { display: grid; gap: var(--oui-s1); width: 100%; min-width: 0; }
.se-name { font-size: var(--oui-text-lg, 1.125rem); font-weight: 700; overflow-wrap: anywhere; }
.se-sub { display: flex; align-items: center; gap: 6px; }
.se-w { font-weight: 600; }
</style>

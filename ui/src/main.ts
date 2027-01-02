import { createApp, watch } from 'vue';
import { installOrcaUI, type OrcaLocale } from '@orca-plugins/ui-foundation/src';
import { boot } from './core/boot';
import { locale, setHostLanguage } from './core/i18n';
import { followHostTheme } from './core/theme';
import App from './App.vue';

document.body.classList.add('orca-ui');
setHostLanguage(boot.lang);
watch(locale, l => { document.documentElement.lang = l; }, { immediate: true });
followHostTheme();
const app = createApp(App);
// Orca UI Foundation 6.2 knows no Turkish yet: its shared components (printer list, dialogs, date pickers) keep their
// English default texts under "tr" until the foundation adds it. Spooler's own texts and Python-worded texts are Turkish.
const foundationLocale = (l: string): OrcaLocale => (l === 'tr' ? 'en' : l as OrcaLocale);
installOrcaUI(app, foundationLocale(locale.value), 'magenta');
// An error before or during mount reaches scripts/page_loader.js, which shows it instead of a blank page.
app.config.errorHandler = err => {
  console.error(err);
  (window as { __spoolerError?: (e: unknown) => void }).__spoolerError?.(err);
};
app.mount('#app');
document.getElementById('spooler-failed')?.remove();   // an error before the app ran, which started after all

// A flag set when a message goes to the plugin and cleared only by its answer (Save spinning, Book off, "Loading…")
// must not hold the page for good when no answer comes: the plugin's worker may have failed without posting one.
import { watch } from 'vue';

/** Calls `lost` once `ms` pass while `busy()` keeps the same truthy value; a new value or a falsy one restarts or
 *  stops the wait. Inside a component it stops with it (Vue's watch). */
export function whenLost(busy: () => unknown, lost: () => void, ms: number): void {
  let timer: ReturnType<typeof setTimeout> | undefined;
  watch(busy, v => { clearTimeout(timer); if (v) timer = setTimeout(lost, ms); }, { immediate: true, flush: 'sync' });
}

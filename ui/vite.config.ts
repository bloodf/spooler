import { defineConfig } from 'vite';
import tailwindcss from '@tailwindcss/vite';
import vue from '@vitejs/plugin-vue';
import { viteSingleFile } from 'vite-plugin-singlefile';

// One self-contained page (no CDN, no remote font, no eval). The plugin serves it for the tab and for the
// print setup window; the boot JSON the plugin fills in picks the mode.
export default defineConfig({
  plugins: [tailwindcss(), vue(), viteSingleFile({ removeViteModuleLoader: true })],
  define: { __VUE_OPTIONS_API__: false, __VUE_PROD_DEVTOOLS__: false, __VUE_PROD_HYDRATION_MISMATCH_DETAILS__: false },
  // The shared components and primitives are imported through their indexes, which also name the ones this page never uses: their styles are
  // side effects, so without this every shared component's CSS would ship. Unused ones are dropped.
  build: {
    target: 'safari14',
    cssTarget: ['chrome111', 'safari16.4'],
    outDir: 'dist',
    emptyOutDir: true,
    reportCompressedSize: false,
    rollupOptions: {
      treeshake: {
        moduleSideEffects: (id) => !/\/ui-foundation\/src\/(?:components|ui)\/[^/?]+\.vue$/.test(id),
      },
    },
  },
});

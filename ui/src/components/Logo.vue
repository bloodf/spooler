<script setup lang="ts">
import { boot } from '../core/boot';
import icon from '../../../assets/spooler-icon.svg';

// The development page runs without the plugin's boot data.
const logo = import.meta.env.DEV ? icon : boot.logo;
</script>

<template>
  <img :src="logo" alt="" />
</template>

<style>
.oui-appbar .oui-appbar-mark { background: transparent; }
.oui-appbar .oui-appbar-mark img { width: 100%; height: 100%; }
</style>

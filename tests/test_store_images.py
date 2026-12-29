"""The store and README image scripts build every page they capture (SPL-016): a changed page signature fails here,
without Chrome."""

import sys
import unittest
from pathlib import Path

from plugin_loader import load

sp, orca = load()
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts" / "store_images"))
import install_guide  # noqa: E402
import render  # noqa: E402


class EveryScenePage(unittest.TestCase):
    def test_render_builds_every_scene(self):
        spools_msg, live_msg = render.demo_state(sp)
        for name, scene in render.SCENES.items():
            with self.subTest(scene=name):
                shown = {**spools_msg, "display": {**sp.DISPLAY_DEFAULTS, **scene.get("display", {})}}
                page = render.plugin_page(sp, scene["view"], shown, live_msg, lang="en", host_theme=False,
                                          script=scene["script"])
                self.assertIn("window.orca", page)

    def test_install_guide_builds_every_shot_and_the_guide(self):
        for stem, make in install_guide.SHOTS.items():
            with self.subTest(shot=stem):
                self.assertIn("<", make())
        guide = install_guide.guide_page(sp)
        self.assertIn("<html", guide.lower())
        self.assertNotIn("spoolman_values", guide, "a static illustration cannot load a saved address")
        self.assertIn("spoolman_values", sp._wizard.html_for(sp._guide.spec()))


if __name__ == "__main__":
    unittest.main()

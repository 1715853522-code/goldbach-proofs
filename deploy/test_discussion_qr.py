import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from tools.build_discussion_qr import GROUP, PAYLOAD, build

ROOT = Path(__file__).resolve().parents[1]
SVG = ROOT / "deploy" / "discussion-qr.svg"
SERVER = ROOT / "deploy" / "server.py"


class DiscussionQrTests(unittest.TestCase):
    def test_committed_svg_matches_the_generator(self):
        self.assertEqual(SVG.read_text(encoding="utf-8"), build())

    def test_svg_records_the_group_and_its_invite_link(self):
        first_line = SVG.read_text(encoding="utf-8").splitlines()[0]
        self.assertIn(f"Group {GROUP}", first_line)
        self.assertIn(f"Payload: {PAYLOAD}", first_line)
        self.assertRegex(PAYLOAD, r"^https://qm\.qq\.com/q/\w+$")

    def test_site_copy_points_at_the_vector_code_and_the_same_group(self):
        source = SERVER.read_text(encoding="utf-8")
        self.assertIn('"/discussion-qr.svg": "image/svg+xml"', source)
        self.assertNotIn("discussion-qr.png", source)
        copy = source.split("def qq_discussion_copy", 1)[1].split("\ndef ", 1)[0]
        self.assertEqual(set(re.findall(r"\b\d{6,}\b", copy)), {GROUP})

    @unittest.skipUnless(shutil.which("zbarimg") and shutil.which("rsvg-convert"),
                         "needs zbarimg and rsvg-convert")
    def test_rendered_code_scans_back_to_the_invite_link(self):
        with tempfile.TemporaryDirectory() as folder:
            for size in (96, 328):
                png = Path(folder) / f"qr-{size}.png"
                subprocess.run(["rsvg-convert", "-w", str(size), "-h", str(size), str(SVG), "-o", str(png)],
                               check=True, timeout=30)
                scanned = subprocess.run(["zbarimg", "--quiet", "--raw", str(png)],
                                         check=True, capture_output=True, text=True, timeout=30)
                self.assertEqual(scanned.stdout.strip(), PAYLOAD)


if __name__ == "__main__":
    unittest.main()

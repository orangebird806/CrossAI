"""Draw a nine-item component. A filled vertex belongs to J, a ring to I."""
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


def draw(font_path: str) -> None:
    pdfmetrics.registerFont(TTFont("Letter", font_path))
    target = Path(__file__).with_name("core-9.pdf")
    c = Canvas(str(target), pagesize=(236, 112), invariant=True)
    c.setTitle("A nine-vertex component at the critical test")
    c.setAuthor("")
    ink = HexColor("#172332")
    blue = HexColor("#255e86")
    pos = {"w": (14, 68), "u": (66, 100), "v": (66, 40), "r": (118, 68),
           "z": (170, 100), "t": (170, 40), "b": (222, 68),
           "x": (46, 15), "y": (190, 15)}
    c.setStrokeColor(ink)
    c.setLineWidth(0.9)
    for a, b in "wu wv ur vr rz rt zb tb wx yb".split():
        c.line(*pos[a], *pos[b])
    c.setLineWidth(1.8)
    c.setStrokeColor(blue)
    for a, b in ("xy", "uv", "zt"):
        c.line(*pos[a], *pos[b])
    c.setFont("Letter", 11)
    c.setLineWidth(0.9)
    for s, (x, y) in pos.items():
        fill = s in "wrb"
        c.setStrokeColor(blue if fill else ink)
        c.setFillColor(blue if fill else white)
        c.circle(x, y, 8.55, fill=1)
        if s in "xrb":
            c.circle(x, y, 11.0)
        c.setFillColor(white if fill else ink)
        c.drawCentredString(x, y-3.25, s)
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(sys.argv[1] if len(sys.argv) > 1 else
         "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf")

"""Regenerate the vector illustration for the 13-item example with ReportLab."""
from itertools import combinations
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor, white
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


def draw(font_path: str) -> None:
    pdfmetrics.registerFont(TTFont("Numerals", font_path))
    file = Path(__file__).with_name("blocks-13.pdf")
    c = Canvas(str(file), pagesize=(423, 68), invariant=True)
    c.setTitle("Five blocks for thirteen items")
    c.setAuthor("")
    ink = HexColor("#172332")
    blue = HexColor("#255e86")
    coordinates = {1: (26, 55), 2: (26, 13), 3: (91, 55), 4: (91, 13)}
    for i, x in enumerate((165, 268, 371)):
        coordinates[5 + 3*i] = (x, 55)
        coordinates[6 + 3*i] = (x-29, 13)
        coordinates[7 + 3*i] = (x+29, 13)
    blocks = [(1, 2), (3, 4), (5, 6, 7), (8, 9, 10), (11, 12, 13)]
    c.setLineWidth(0.95)
    c.setStrokeColor(ink)
    for block in blocks:
        for u, v in combinations(block, 2):
            c.line(*coordinates[u], *coordinates[v])
    c.setStrokeColor(blue)
    c.setLineWidth(1.15)
    c.setDash(4, 2.4)
    for u, v in [(1, 3), (1, 4), (2, 3)]:
        c.line(*coordinates[u], *coordinates[v])
    c.setDash()
    c.setStrokeColor(ink)
    c.setLineWidth(0.9)
    for item, (x, y) in coordinates.items():
        c.setFillColor(white)
        c.circle(x, y, 9.8, stroke=1, fill=1)
        c.setFillColor(ink)
        c.setFont("Numerals", 10.2)
        c.drawCentredString(x, y-3.55, str(item))
    c.showPage()
    c.save()


if __name__ == "__main__":
    draw(sys.argv[1] if len(sys.argv) > 1 else
         "/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf")

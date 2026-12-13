"""Draw the gap between the block upper bound and the graph lower bound."""
from math import sqrt, ceil, floor
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "experiments"))
import blocks


def profile(t: float) -> float:
    if t < 1/sqrt(2) or t > sqrt(2):
        return 0.0
    return min((sqrt(2)-t)**2/2, (2*t-sqrt(2))**2/4)


def draw(font_path: str) -> None:
    pdfmetrics.registerFont(TTFont('Serif', font_path))
    pdf = Canvas(str(Path(__file__).with_name('gap-profile.pdf')),
                 pagesize=(430, 150), invariant=True)
    pdf.setTitle('The normalized gap for exact counts')
    pdf.setAuthor('')
    dark = HexColor('#172332')
    blue = HexColor('#136495')
    gray = HexColor('#c5cfd7')
    pdf.setFont("Serif", 9.3)
    pdf.setFillColor(dark)

    def x(t):
        return 35 + (t-.6)/.9*381

    def y(gap):
        return 21 + gap*1230

    for j in range(5):
        h = j*.02
        pdf.setStrokeColor(gray if j else dark)
        pdf.setLineWidth(.5 if j else .7)
        pdf.line(35,y(h),416,y(h))
        pdf.drawRightString(29, y(h)-3, f'{h:g}')
    pdf.setStrokeColor(dark)
    pdf.line(35,21,35,138)
    for i in range(6,16):
        pdf.line(x(i/10),21,x(i/10),18)
        pdf.drawCentredString(x(i/10),5,f'{i/10:.1f}')
    pdf.drawString(42,133,'(U − L) / g')
    pdf.drawString(409,30,'c')
    pdf.setStrokeColor(blue)
    pdf.setLineWidth(1.35)
    g = 200
    scale = g**1.5
    path = pdf.beginPath()
    last = None
    for d in range(ceil(.6*scale),floor(1.5*scale)+1):
        v = (blocks.upper(d+g,d)-blocks.lower(d+g,d))/g
        if last is None:
            path.moveTo(x(d/scale), y(v))
        elif last != v:
            path.lineTo(x(d/scale), y(last))
            path.lineTo(x(d/scale), y(v))
        last = v
    path.lineTo(x(1.5), y(last))
    pdf.drawPath(path)
    pdf.line(316,133,338,133)
    pdf.drawString(344,130,'g = 200')
    path = pdf.beginPath()
    path.moveTo(x(.6), y(0))
    for i in range(601,1501):
        path.lineTo(x(i/1000), y(profile(i/1000)))
    pdf.setLineWidth(1.35)
    pdf.setStrokeColor(dark)
    pdf.setDash(4.2,2.3)
    pdf.drawPath(path)
    pdf.line(316,109,338,109)
    pdf.drawString(344,106,'g → ∞')
    pdf.showPage()
    pdf.save()


if __name__ == '__main__':
    draw(sys.argv[1] if len(sys.argv) > 1 else
         '/usr/share/fonts/truetype/dejavu/DejaVuSerif.ttf')

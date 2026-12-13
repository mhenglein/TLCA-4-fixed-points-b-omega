"""Render the seven-page proof from its Markdown source with ReportLab."""
import html
import os
from pathlib import Path
import re
from reportlab.lib.colors import HexColor
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

root = Path(__file__).resolve().parents[1]
dep = Path.home() / ".cache/codex-runtimes/codex-primary-runtime/dependencies/native/libreoffice-headless"
fonts = Path(os.environ["TLCA_FONTS"]) if "TLCA_FONTS" in os.environ else next(dep.rglob("fonts/truetype"))
for name, stem in [("Book", "LinLibertine_R_G"), ("Strong", "LinLibertine_RB_G"),
                   ("Heading", "NotoSans-Bold"), ("Label", "NotoSans-Regular")]:
    pdfmetrics.registerFont(TTFont(name, str(fonts / (stem + ".ttf"))))
pdfmetrics.registerFontFamily("Book", normal="Book", bold="Strong")

source = (root / "paper/proof.md").read_text()
dest = root / "output/pdf/tlca-4.pdf"
dest.parent.mkdir(parents=True, exist_ok=True)
canvas = Canvas(str(dest), pagesize=A4, invariant=1)
canvas.setTitle("Fixed points from B and omega | TLCA Problem 4")
canvas.setAuthor("Codex | Local research note")
canvas.setSubject("Weak, beta and beta-eta conversion for the BMI basis")
W, H = A4
left = 55
width = W - 2 * left
ink = "#1B2D3B"
teal = "#00655C"
muted = "#516578"
sections = ["QUESTION", "WEAK CONVERSION", "GROWTH", "LAMBDA CONVERSION", "ONE STRING", "TWO STRINGS", "BÖHM TREES"]
blocks = source.strip().split("\n\n---\n\n")
assert len(blocks) == len(sections)


def inline(s):
    escaped = html.escape(s)
    for expr in ("p[Y x] = q[Y x]", "z (x (u t))", "F = M A", "x (Y x)", "Y x", "A₀ Aₙ"):
        escaped = escaped.replace(expr, expr.replace(" ", "&#160;"))
    escaped = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", escaped)
    return re.sub(r"\[([^\]]+)\]\((https://[^)]+)\)",
                  r'<link href="\2" color="#00655C"><u>\1</u></link>', escaped)


def text(x, y, s, font, size, color=ink, right=False):
    canvas.setFillColor(HexColor(color))
    canvas.setFont(font, size)
    fn = canvas.drawRightString if right else canvas.drawString
    fn(x, y, s)


def rule(y):
    canvas.setStrokeColor(HexColor("#CAD7DA"))
    canvas.setLineWidth(0.55)
    canvas.line(left, y, W-left, y)


body = ParagraphStyle("body", fontName="Book", fontSize=13.1, leading=17.6, textColor=HexColor(ink))
eq = ParagraphStyle("eq", fontName="Book", fontSize=14, leading=18, textColor=HexColor(teal),
                    alignment=TA_CENTER)
for index, page in enumerate(blocks):
    text(left, H - 43, "TLCA    /    PROBLEM  4", "Heading", 9.1, teal)
    text(W-left, H - 43, sections[index], "Label", 9, muted, True)
    rule(H - 53)
    rule(51)
    text(left, 34, "Local research note    /    13 December 2026", "Label", 8.6, muted)
    text(W-left, 34, f"{index + 1}   /   {len(blocks)}", "Heading", 9, teal, True)
    y = H - 72
    for chunk in page.strip().split("\n\n"):
        if chunk.startswith("# "):
            title = chunk[2:]
            assert pdfmetrics.stringWidth(title, "Heading", 23) < width
            text(left, y-20, title, "Heading", 23)
            y -= 39
        elif chunk.startswith("## "):
            text(left, y-13, chunk[3:], "Heading", 12.1, teal)
            y -= 23
        elif chunk.startswith("> "):
            s = re.sub(r" {2,}", "&#160;" * 5, inline(chunk[2:]))
            p = Paragraph(s, eq)
            _, h = p.wrap(width-16, H)
            y -= h + 12
            canvas.setFillColor(HexColor("#EFF6F4"))
            canvas.rect(left, y, width, h+14, stroke=0, fill=1)
            p.drawOn(canvas, left+8, y+7)
            y -= 11
        else:
            p = Paragraph(inline(chunk), body)
            _, h = p.wrap(width, H)
            y -= h
            p.drawOn(canvas, left, y)
            y -= 8.5
    print(f"page {index+1} ends {y-51:.1f} points above footer")
    assert y > 62, "text crosses footer"
    canvas.showPage()
canvas.save()

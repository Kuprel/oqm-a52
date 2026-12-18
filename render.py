# /// script
# requires-python = ">=3.11"
# dependencies = ["pypdf", "reportlab", "fonttools"]
# ///
"""Rebuild the typeset note with Tectonic, ReportLab and pypdf. Run from project root."""

from argparse import ArgumentParser
from datetime import datetime, timezone
from io import BytesIO
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from pypdf import PdfReader, PdfWriter
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas


def page_marks(index, section, count):
    stream = BytesIO()
    page = canvas.Canvas(stream, pagesize=(612, 792), invariant=1)
    page.setFont("Helvetica-Bold", 9)
    page.setFillColor(HexColor("#006A68"))
    page.drawString(73.44, 749, "A52     /     QUANTUM ALGORITHMS")
    page.setFillColor(HexColor("#435E6A"))
    page.setFont("Helvetica", 9)
    page.drawRightString(538.56, 749, section)
    page.setLineWidth(0.65)
    page.setStrokeColor(HexColor("#A5BBB9"))
    for y in [740, 62]:
        page.line(73.44, y, 538.56, y)
    page.drawString(73.44, 45, "Hamiltonian learning   /   Two forward durations")
    page.drawRightString(538.56, 45, f"{index}   /   {count}")
    page.save()
    return PdfReader(stream).pages[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare a fresh PDF with the tracked one")
    args = parser.parse_args()
    epoch = int(datetime(2026, 12, 17, tzinfo=timezone.utc).timestamp())
    with TemporaryDirectory() as work:
        subprocess.run(["tectonic", "A52.tex", "--outdir", work], check=True,
                       env=dict(os.environ, SOURCE_DATE_EPOCH=str(epoch)))
        pdf = PdfReader(BytesIO((Path(work) / "A52.pdf").read_bytes()))
    sections = [
        "Theorem and corollary", "Schedule and integer feedback",
        "Circuit and measurement", "Noncommuting evolutions",
        "Finite gate synthesis", "Error of the compiled circuit",
        "Adaptive sampling", "Classical bit model", "Resource bounds",
        "Lean proof and references",
    ]
    writer = PdfWriter()
    for i, (page, title) in enumerate(zip(pdf.pages, sections, strict=True), 1):
        writer.add_page(page).merge_page(page_marks(i, title, len(sections)))
        writer.add_outline_item(title=title, page_number=i - 1)
    writer.add_metadata({
        "/Title": "Learning a Hamiltonian with two long query times",
        "/Author": pdf.metadata.author,
        "/Subject": "A proposed solution to Open Quantum Problems A52",
    })
    out = Path("output/pdf/A52.pdf")
    out.parent.mkdir(parents=True, exist_ok=True)
    data = BytesIO()
    writer.write(data)
    if args.check:
        reference, rebuilt = PdfReader(out), PdfReader(BytesIO(data.getvalue()))
        if len(reference.pages) != len(rebuilt.pages):
            raise SystemExit("Page count changed")
        for i, (left, right) in enumerate(zip(reference.pages, rebuilt.pages, strict=True), 1):
            if (left.extract_text() != right.extract_text() or left.mediabox != right.mediabox
                    or left.get_contents().get_data() != right.get_contents().get_data()):
                raise SystemExit(f"Typeset text or drawing commands changed on page {i}")
        print(f"Checked {len(reference.pages)} pages against A52.tex.")
    else:
        out.write_bytes(data.getvalue())


if __name__ == "__main__":
    main()

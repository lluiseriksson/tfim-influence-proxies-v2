"""Stamp Page 1 left margin with canonical bold serif vertical AIRR.SCIENCE branding via PyMuPDF."""
from __future__ import annotations

import argparse
import datetime
import pathlib
import fitz


def stamp_pdf(in_pdf: pathlib.Path, out_pdf: pathlib.Path, arr_id: str, version: str, subject: str, date_str: str) -> None:
    dt = datetime.date.fromisoformat(date_str[:10])
    pretty_date = f"{dt.day} {dt.strftime('%b %Y')}"
    stamp_text = f"AIRR.SCIENCE  \u00b7  {arr_id} {version}  [{subject}]  {pretty_date}"
    font_sz = 16.0 if len(stamp_text) <= 64 else max(14.5, 16.0 * (64.0 / len(stamp_text)))

    doc = fitz.open(str(in_pdf))
    if len(doc) < 1:
        raise ValueError("Empty PDF")
    page = doc[0]
    rect = page.rect
    text_len = fitz.get_text_length(stamp_text, fontname="tibo", fontsize=font_sz)
    x_pos = 26.0
    y_start = min(rect.height - 36.0, 0.5 * (rect.height + text_len))
    page.insert_text(
        fitz.Point(x_pos, y_start),
        stamp_text,
        fontsize=font_sz,
        fontname="tibo",
        color=(0.29, 0.29, 0.29),
        rotate=90,
        overlay=True,
    )
    doc.save(str(out_pdf), garbage=4, deflate=True)
    doc.close()


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--in-pdf", required=True)
    p.add_argument("--out-pdf", required=True)
    p.add_argument("--arr-id", default="ARR-2026-483TABVBKH939V3Q")
    p.add_argument("--version", default="v2")
    p.add_argument("--subject", default="Quantum Physics")
    p.add_argument("--date", default="2026-12-09")
    args = p.parse_args()
    stamp_pdf(pathlib.Path(args.in_pdf), pathlib.Path(args.out_pdf), args.arr_id, args.version, args.subject, args.date)
    print(f"Stamped PDF saved to {args.out_pdf}")

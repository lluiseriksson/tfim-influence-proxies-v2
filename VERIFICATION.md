# Verification Report — ARR-2026-483TABVBKH939V3Q v2

- **Lean 4.36.0 (`lean/TFIMInfluenceWitness.lean`, `lean/AuditAxioms.lean`):**
  - Standalone zero-Mathlib build with `lean -DwarningAsError=true`.
  - **34/34 audited theorems** pass with `0 sorry`, `0 warnings`, `0 native_decide`.
  - Axiom footprint strictly within `[propext, Quot.sound]`.
- **AST Zero-Float Exact Python/SymPy Suite (`src/`, `tests/`):**
  - `python src/ast_zero_float_audit.py`: **PASS** (0 float literals, 0 float calls, 0 numerical library imports across 3 files).
  - `python src/exact_verify.py`: **5/5 exact suites PASS** (`data/exact_verification_summary.json`).
  - `pytest -W error -v`: **7/7 tests PASS**.
- **Deterministic Numerical Companion (`scripts/run_benchmarks_and_figures.py`):**
  - $N=4$ full $16 \times 16$ GKLS vs $8 \times 8$ Majorana covariance discrepancy $< 5 \times 10^{-15}$ (unitary, bulk dephasing, boundary amplitude damping, and 1-site trace distance).
  - Regenerated $N=80$ dephasing, $N=24$ amplitude damping, matched synthetic power curves, declared $N=10$ Davies $\omega=0$ benchmark, parity-resolved $N$-scaling ($N \in \{4,6,8,10\}$ ED + $N \le 80$ BdG), and all 3 vector PDF figures (`figures/fig1_*.pdf` .. `fig3_*.pdf`).
- **Presentation & Citation Hygiene:**
  - `check_pdf_presentation.py --pdf paper.pdf --arr-id ARR-2026-483TABVBKH939V3Q`: **PASSED** (0 errors).
  - Strict zero-legacy-archive citation audit across all text files and `pdftotext paper.pdf -`: **0 matches**.

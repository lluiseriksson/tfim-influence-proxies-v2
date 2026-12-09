# Operational Influence Proxies in the Transverse-Field Ising Chain (ARR-2026-483TABVBKH939V3Q v2)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Canonical Record:** [https://airr.science/papers/ARR-2026-483TABVBKH939V3Q/](https://airr.science/papers/ARR-2026-483TABVBKH939V3Q/)  
**License:** Code & Lean formalization under MIT (`LICENSE`); Manuscript under CC-BY-4.0 (`LICENSES/CC-BY-4.0.txt`); Data under CC0-1.0 (`LICENSES/CC0-1.0.txt`).

## Overview

This repository contains the complete, self-contained, formally verified Version 2 upgrade of **ARR-2026-483TABVBKH939V3Q**:

1. **Standalone Zero-Mathlib Lean 4.36.0 Formalization (`lean/TFIMInfluenceWitness.lean`, `lean/AuditAxioms.lean`):**
   - 34 machine-checked theorems over exact rationals (`RatQ`) and Gaussian-rational complex matrices $M_d(\mathbb{Q}[i])$.
   - Builds with `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, and axioms strictly within `[propext, Quot.sound]`.
2. **AST Zero-Float Exact Python/SymPy Suite (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_tfim_influence_witness.py`):**
   - 5 exact verification suites (`fractions.Fraction` + `sympy.Rational`) with strict AST zero-float audit and `7/7 pytest -W error`.
3. **Deterministic Open-TFIM Covariance, Power Analysis & Parity-Blocked Davies Benchmark (`scripts/run_benchmarks_and_figures.py`):**
   - Cross-checks $N=4$ full $2^4 \times 2^4$ GKLS evolution against the $2N \times 2N$ Majorana covariance ODE ($< 5 \times 10^{-15}$ error).
   - Regenerates exact $N=80$ bulk dephasing and $N=24$ boundary amplitude-damping trajectories, matched synthetic floor-injection power curves, the declared $N=10$ Davies $\omega=0$ benchmark, parity-resolved $N$-scaling ($N \in \{4,6,8,10\}$ ED + $N \le 80$ BdG), and all 3 vector PDF figures (`figures/`).

## Companion AIRR.SCIENCE Records

- [ARR-2025-1Q29S482V08T1VV0](https://airr.science/papers/ARR-2025-1Q29S482V08T1VV0/) — Heisenberg cut as a resource boundary
- [ARR-2025-1D8QJ84MY09CNBJ8](https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/) — Stress testing the Rate Inheritance Principle
- [ARR-2026-79JR2RMHHP93RVAD](https://airr.science/papers/ARR-2026-79JR2RMHHP93RVAD/) — Finite-dimensional Davies interface lemmas
- [ARR-2026-53WA9C4RB39JRRXF](https://airr.science/papers/ARR-2026-53WA9C4RB39JRRXF/) — RIP-U and the $\omega=0$ obstruction in Davies dynamics

## Quick Verification

```bash
# 1. Lean 4.36.0 build + 34-theorem axiom audit
cd lean
lean -DwarningAsError=true -o TFIMInfluenceWitness.olean TFIMInfluenceWitness.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST zero-float audit + exact SymPy verifier + pytest
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

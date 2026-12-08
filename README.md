# Lattice Gauge Gibbs Thermodynamic Limit (v2)

**AIRR.SCIENCE Record:** [`ARR-2026-5SGNYDASRB9V9VF9`](https://airr.science/papers/ARR-2026-5SGNYDASRB9V9VF9/) (Version 2)  
**Author:** Lluis Eriksson (Independent Researcher, Ostersund, Sweden; `editor@airr.science`)  
**Repository:** `https://github.com/lluiseriksson/lattice-gauge-gibbs-thermolimit-v2`

## Overview

Completely self-contained Version 2 upgrade of `ARR-2026-5SGNYDASRB9V9VF9` establishing a machine-checked thermodynamic limit for bounded local Gibbs expectations in $d$-dimensional ($d \ge 2$) lattice gauge theory within a volume-uniform Kotecky-Preiss strong-coupling regime:

1. **Exact Plaquette Geometry ($d \ge 2$, $N \ge 3$):** Proves $\Delta_{\mathrm{pl}}(d) = 8d - 11$, $D(d) = 8d - 12$, an explicit $N = 2$ opposite-edge wraparound counterexample, and the elementary Catalan rooted plaquette-animal bound $A_d(m) \le C_{m-1} D(d)^{m-1} \le (4D(d))^{m-1}$ (bases $16$ in $d=2$, $80$ in $d=4$).
2. **Signed $\mathbb{Z}^d$-Coordinate Local Observables:** Explicit wraparound-injectivity threshold $N > \mathrm{diam}_\infty(S_O)$ and genuine additive $\mathbb{Z}^d$ group action (including inverses).
3. **Exact Marked Factorization & Purely Algebraic Dobrushin Positivity:** Algebraic far-gas cancellation without bulk oracles, plus an inductive proof of strict partition-function positivity $Z(S) > 0$ and uniform two-sided deletion ratios even for signed real activities, together with a zero-loss rational Kotecky-Preiss reduction.
4. **Full-Sequence Centered Free-Boundary Convergence (All Parities):** Bijection proof equating seam-deleted periodic tori with genuine independent free-boundary boxes $B_N = [-\lfloor(N-1)/2\rfloor, \lfloor N/2\rfloor]^d$ for all $N \ge 2R(S_O)+9$ (both even and odd), with explicit Cauchy modulus $\Delta_O(q)$ decaying as $(4/5)^q$.
5. **General Local Clustering & Instantiated Two-Plaquette Correlations:** Exponential clustering for arbitrary separated local observables, instantiated explicitly on two translated Wilson plaquettes $p_0, \tau_z p_0$.
6. **Non-Vacuous $\mathrm{SU}(2)$ Intervals (All Real $\beta$):** Certified over arbitrary ordered fields on $0 < |\beta| \le 1/125$ ($d=2$), $0 < |\beta| \le 1/350$ ($d=3$), and $0 < |\beta| \le 1/600$ ($d=4$).

## Quick Reproduction

```bash
cd lean
lean -DwarningAsError=true -o LatticeGibbsCore.olean LatticeGibbsCore.lean
LEAN_PATH=. lean -DwarningAsError=true -o LatticeGibbsThermlimit.olean LatticeGibbsThermlimit.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## Scope Disclaimer

Fixed-lattice, strong-coupling statements only. No continuum limit, Osterwalder-Schrader reconstruction, $C^*$-algebraic completion, arbitrary boundary conditions, or progress on the 4D continuum Yang-Mills mass-gap problem is claimed.

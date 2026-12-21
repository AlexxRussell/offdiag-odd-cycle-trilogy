# Exact Three-Color Ramsey Numbers R(C₅, C₇, C₇) = 25, R(C₅, C₉, C₉) = 33, and R(C₅, C₁₁, C₁₁) = 41 via an Asymmetric Independence Bridge and Second-Moment Edge Ceilings

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 ([Zenodo DOI 10.5281/zenodo.25295773](https://doi.org/10.5281/zenodo.25295773))

[Read the paper](paper/offdiag-odd-cycle-trilogy.pdf) · [LaTeX source](paper/offdiag-odd-cycle-trilogy.tex) · [Palomar metadata](formalization.yaml) · [Challenge statements](OffDiagTrilogyChallenge.lean) · [Solution proofs](OffDiagTrilogySolution.lean)

> **Palomar branch (`palomar`):** This branch ports the archived Lean 4.33.1 formalization and all companion modules (preserved immutably at tag [`v1.0.0`](https://github.com/AlexxRussell/offdiag-odd-cycle-trilogy/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295773`](https://doi.org/10.5281/zenodo.25295773)) to Lean `4.37.0` with `module` headers, [`OffDiagTrilogyChallenge.lean`](OffDiagTrilogyChallenge.lean), [`OffDiagTrilogySolution.lean`](OffDiagTrilogySolution.lean), [`comparator.json`](comparator.json), and [`formalization.yaml`](formalization.yaml) for independent verification on the Palomar Registry.

We determine R(C₅, C₂ₖ₊₁, C₂ₖ₊₁) for k = 3, 4 and 5 (Theorem 4 of the manuscript). The values are 25, 33 and 41, respectively. In any three-colouring of K₈ₖ₊₁ avoiding C₅ in colour 0 and C₂ₖ₊₁ in colours 1 and 2, an asymmetric independence bridge (Theorem 1) bounds the independence number of every colour class by 3k. Local second-moment edge inequalities (Theorems 2 and 3) and, for orders 33 and 41, companion extremal bounds (Theorem P4 from the companion paper *A Regularity-Free Resolution of the Bondy–Erdős Three-Color Cycle Ramsey Conjecture*, A. J. D. Russell, [doi:10.5281/zenodo.25295771](https://doi.org/10.5281/zenodo.25295771)) bound the three colour classes. In each case the sum of the edge ceilings is less than the number of edges in K₈ₖ₊₁. Four-block constructions (Proposition 2.1) give the matching lower bounds.

## Reading the proofs on this `palomar` branch

| Prescribed cycles | Last avoiding order | First forced order | Sum of three edge ceilings vs. K₈ₖ₊₁ |
|---|---:|---:|---:|
| 5, 7, 7 | 24 | 25 | 91 + 104 + 104 = 299 < 300 |
| 5, 9, 9 | 32 | 33 | 177 + 175 + 175 = 527 < 528 |
| 5, 11, 11 | 40 | 41 | 273 + 273 + 273 = 819 < 820 |

The table gives the bounds used in Lean. The manuscript uses a colour-0 ceiling of 172 at order 33. Lean uses 177, which still gives 527 < 528.

All 146 Lean 4.37.0 modules live directly in this checkout (no unpacked archives required):

- [`OffDiagTrilogyChallenge.lean`](OffDiagTrilogyChallenge.lean) states the three exact Ramsey equalities (`OffDiagOdd.trilogy_r_c5_c7_c7_eq_25`, `trilogy_r_c5_c9_c9_eq_33`, `trilogy_r_c5_c11_c11_eq_41`) and the six explicit symmetric-colouring upper and lower bounds (`trilogy_raw_upper_c5_c7_c7`, `trilogy_raw_lower_c5_c7_c7`, `trilogy_raw_upper_c5_c9_c9`, `trilogy_raw_lower_c5_c9_c9`, `trilogy_raw_upper_c5_c11_c11`, `trilogy_raw_lower_c5_c11_c11`) directly over Mathlib.
- [`OffDiagTrilogySolution.lean`](OffDiagTrilogySolution.lean) proves all nine declarations by importing [`OffDiagTrilogy/OffDiagTrilogyMain.lean`](OffDiagTrilogy/OffDiagTrilogyMain.lean), using only `propext`, `Classical.choice`, and `Quot.sound`.
- **In-Lean finite certificate checks (orders 33 and 41):**
  - The order-25 theorem (`trilogy_r_c5_c7_c7_eq_25` and `trilogy_raw_upper_c5_c7_c7`) is proved directly without finite certificate checks.
  - The order-33 exact equality (`trilogy_r_c5_c9_c9_eq_33`) and explicit upper bound (`trilogy_raw_upper_c5_c9_c9`) rely on the companion C₉-free edge bound (`e(G) <= 175`). Lean checks ten-cycle configurations in [`C10CertAll.lean`](OffDiagTrilogy/C10CertAll.lean) and [`C10CertBridge.lean`](OffDiagTrilogy/C10CertBridge.lean). When the 23-vertex subgraph has no ten-cycle, the proof uses the separate chord tables for cycles of lengths 11 through 14 in [`ChordTableCert.lean`](OffDiagTrilogy/ChordTableCert.lean).
  - The order-41 exact equality (`trilogy_r_c5_c11_c11_eq_41`) and explicit upper bound (`trilogy_raw_upper_c5_c11_c11`) rely on the companion C₁₁-free edge bound (`e(G) <= 273`). The proof checks chord bounds for shortest long odd cycles, how an exterior triangle can attach to a 12-cycle in [`C11BrandtTriangle.lean`](OffDiagTrilogy/C11BrandtTriangle.lean), and exterior neighbourhoods around 13- and 15-cycles in the [late cases](OffDiagTrilogy/C11Late.lean).
  - All finite certificate checks execute inside the Lean kernel with no external solver or oracle and depend solely on `propext`, `Classical.choice`, and `Quot.sound`.

## Building and verifying this `palomar` branch

This branch targets Lean `4.37.0` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib (pinned in [`lake-manifest.json`](lake-manifest.json)). From the repository root, fetch the Mathlib cache and build the full development:

```sh
lake exe cache get
lake build OffDiagTrilogy OffDiagTrilogyChallenge OffDiagTrilogySolution
```

The repository also carries [`comparator.json`](comparator.json) and the Palomar mechanical preflight workflow (`.github/workflows/palomar-preflight.yml`) checking all nine declarations against `OffDiagTrilogyChallenge` with `con-ron` and `nanoda`.

## Archived `v1.0.0` release verification workflow (Lean 4.33.1)

The original Lean 4.33.1 release (tag [`v1.0.0`](https://github.com/AlexxRussell/offdiag-odd-cycle-trilogy/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295773`](https://doi.org/10.5281/zenodo.25295773)) uses a separate layout with `lean/src/`, `lean/Companion.tar`, and `lean/verify.py` (which are not included on this `palomar` branch because all companion sources are unpacked and ported directly under `OffDiagTrilogy/`). To reproduce the archived Lean 4.33.1 verification, check out tag `v1.0.0` or download the Zenodo archive and follow its `README.md`.

## Typesetting

With Tectonic 0.17.0 and its standard resources, run the following from the repository root. All bibliography entries are in the TeX file.

```sh
tectonic --untrusted -r 2 paper/offdiag-odd-cycle-trilogy.tex
```

## Licence

© 2026 Alexander J. D. Russell. All original files in this repository snapshot (including the Lean 4 formalization, verification files, manuscript files in `paper/`, and explanatory text) are released under the [MIT License](LICENSE), which permits redistribution and archiving of the full snapshot. (The separately archived immutable `v1.0.0` deposit on Zenodo also makes the manuscript available under CC BY 4.0.) External dependencies retain their own licences.

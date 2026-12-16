# Exact Three-Color Ramsey Numbers R(C₅, C₇, C₇) = 25, R(C₅, C₉, C₉) = 33, and R(C₅, C₁₁, C₁₁) = 41 via an Asymmetric Independence Bridge and Second-Moment Edge Ceilings

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 ([Zenodo DOI 10.5281/zenodo.25295773](https://doi.org/10.5281/zenodo.25295773))

[Read the paper](paper/offdiag-odd-cycle-trilogy.pdf) · [LaTeX source](paper/offdiag-odd-cycle-trilogy.tex) · [Citation metadata](ZENODO_METADATA.json) · [Palomar metadata](formalization.yaml)

> **Palomar branch (`palomar`):** This branch ports the archived Lean 4.33.1 formalization and companion modules (preserved immutably at tag [`v1.0.0`](https://github.com/AlexxRussell/offdiag-odd-cycle-trilogy/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25295773`](https://doi.org/10.5281/zenodo.25295773)) to Lean `4.37.0` with `module` headers, `OffDiagTrilogyChallenge.lean`, `OffDiagTrilogySolution.lean`, `comparator.json`, and `formalization.yaml` for independent verification on the Palomar Registry. Run `lake build OffDiagTrilogy OffDiagTrilogyChallenge OffDiagTrilogySolution` to build directly.

We determine R(C₅, C₂ₖ₊₁, C₂ₖ₊₁) for k = 3, 4 and 5. The values are 25, 33 and 41, respectively. In a colouring avoiding the prescribed cycles on 8k + 1 vertices, we bound the independence number of every colour class by 3k. Local degree inequalities then bound the number of edges in each class. Together with companion extremal bounds for the two larger orders, these estimates contradict the total edge count. Four-block constructions give the matching lower bounds. The archive includes Lean proofs of all three equalities and explicit upper and lower statements.

## Reading the proofs

| Prescribed cycles | Last avoiding order | First forced order |
|---|---:|---:|
| 5, 7, 7 | 24 | 25 |
| 5, 9, 9 | 32 | 33 |
| 5, 11, 11 | 40 | 41 |

[The main module](lean/src/OffDiagTrilogyMain.lean) combines the three equalities. [The audit](lean/src/AuditOffDiagTrilogy.lean) gives 14 declarations covering expanded Ramsey definitions, raw colourings, the bridge and the edge bounds. The original stock build reported zero warnings. All 33 primary files (6,819 lines) retain their recorded byte digests.

The companion inputs P1–P4 are stated in Section 2. [Companion.tar](lean/Companion.tar) supplies 110 supporting Lean modules, including the stability, dense-case and sparse-case proofs. Their [separate inventory](lean/COMPANION_SHA256.txt) is checked before use. The verifier reads the archive locally. The companion paper is *A Regularity-Free Resolution of the Bondy–Erdős Three-Color Cycle Ramsey Conjecture*, A. J. D. Russell (2026).

## Proof environment

Use Python 3.11 or newer and the unmodified Lean 4.33.1 release (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Set `LEAN_BIN` to the absolute path of its `lean` executable and `FORMAL_CONJECTURES_DIR` to a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the package libraries built under `.lake/packages`. The [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) is `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks the upstream `EdgeColouring` and `Ramsey` source hashes and compiles them in their original namespaces. No problem statement with an assumed solution is imported. Inspect [the recorded output](lean/KERNEL_AUDIT_RECEIPT.txt) and [the source digests](lean/SOURCES_SHA256.txt). Each headline declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`.

From a fresh working copy at the package root, check the source inventory and import order first. The second command rebuilds the proof into a new temporary directory and compares the resulting axiom lists with the receipt. It discards the temporary output on exit.

```sh
python3 -B lean/verify.py --sources-only
python3 -B lean/verify.py
```

## Typesetting

With Tectonic 0.17.0 and its standard resources, run the following from the package root. All bibliography entries are in the TeX file.

```sh
tectonic --untrusted -r 2 paper/offdiag-odd-cycle-trilogy.tex
```

## Licence

© 2026 Alexander J. D. Russell. The manuscript and explanatory text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code and verification files are released under the [MIT License](LICENSE-CODE.txt). External libraries retain their own licences.

# Hyperbolic Groups Break Abért–Nikolov's (2012) Cost Multiplicativity at Every Index

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/LPQLV.ZZULB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25572898  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25185506  
**Hexagon:** https://hexagonmath.org/2612.02015  

## Summary

We prove four theorems on Gaboriau's cost invariant for torsion-free word-hyperbolic, cocompactly CAT(0) cubulated, virtually compact special, Z-linear, Haagerup free-by-cyclic groups and their countable cyclic amalgams, all with vanishing L^2-Betti numbers. First, for every L > 1, we construct such a finite-rank group whose exact cost spectrum on free probability-measure-preserving actions is a closed interval [1, c] with c > L, realized continuously with a uniform spectral gap and with all-orders mixing endpoints. Second, at every fixed cyclic index d >= 2, we refute Abert and Nikolov's (2012) cost-minus-one multiplicativity problem sharply down to 1/d on fair binary Bernoulli shifts, and fill the closed joint-excess wedge continuously with spectral gap on a single hyperbolic pair. Third, two countable amalgams realize the full extended spectrum [1, infinity], continuously with spectral gap and via all-orders mixing actions. Fourth, for both countable amalgams, finite-cost free actions are Sigma^0_3-complete in the weak and finer Polish mixing topologies.

## Repository Contents

- `paper/hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3.pdf` — Frozen `v3` manuscript PDF (32 pages).
- `paper/hyperbolic_groups_abert_nikolov_cost_multiplicativity_v3.tex` — Public LaTeX source for `v3`.
- Lean 4 companion at tag [`v2.01`](https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v2.01/lean) (Apache License 2.0).
- Earlier releases: tags [`v1.06`](https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v1.06), [`v2.01`](https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v2.01).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hyperbolic-groups-abert-nikolov-cost-multiplicativity/tree/v2.01/lean (checked with `lake comparator` using `nanoda` 0.4.32). 0 of 1 checked statements are proved unconditionally, and 1 (the unified pure-Mathlib theorem establishing five core engines: the free basis and exact malnormality of the rank-100 subgroup in Lemma 2.2, the linear quasi-isometric and free embedding criterion for a Schottky rank-two free subgroup in a left-invariant hyperbolic metric group in Lemma 2.1, the explicit adjacency norm and spectral gap on the four-regular Cayley tree in Section 4.3, conditional negative definiteness of the CAT(0) wall distance and positive semidefiniteness of the Gaussian covariance kernels in Section 4.1, and the unique-witness continuous third-level Borel reduction on Cantor space in Lemma 6.3) is proved from the unformalized Gromov-product separation and generator-length estimates for the Schottky subgroup of Lemma 2.1 (whose remaining four conjuncts are proved without external hypotheses), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A–D, verification of the Schottky separation and length estimates for the paper's group, the Rips, Wise, and Agol virtual specialness and hyperbolicity constructions, vanishing of L2-Betti numbers, Gaboriau cost identities, Bernoulli lower bounds, and Polish weak and mixing action spaces are not formalized as stated.

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:31:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

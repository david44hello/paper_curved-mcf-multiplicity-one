# Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/WSBXM.GNMPJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25679106  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25614218

## Abstract

Bamler and Kleiner settled Ilmanen's (1995) Multiplicity One Conjecture for bounded almost-regular surface mean curvature flows in flat ℝ³, leaving curved three-manifolds open. We prove Ilmanen's Multiplicity One Conjecture over every finite time interval [0, T) (0 < T < ∞) for bounded almost-regular mean curvature flows starting from a smooth compact embedded surface in any connected complete smooth Riemannian three-manifold (N³, g) of bounded geometry. We also establish a curved version of Bamler and Kleiner's local-scale integral lower bound, compactness for blow-ups of a fixed flow and for fixed-ambient sequences with smoothly converging compact initial surfaces and uniformly bounded genus, nonexistence of nontrivial static minimal blow-ups, finitely many separated conical or cylindrical ends for every backward tangent flow, and interior-time singular-set dimension bounds with countable backward-isolated nongeneric singularities on (0, T). For these flows, combining our results with prior curved uniqueness theory yields backward tangent-flow uniqueness at every singular time t₀ ∈ (0, T] without a priori assumptions on the shrinker model, together with polynomial convergence rates in rescaled time (for the localized Gaussian area excess and L² graph norm on a compact core) and spacetime isolation of compact-shrinker singularities (two-sided for t₀ < T, backward at t₀ = T). In general curved three-manifolds, our local-scale bound cannot be independent of T, as seen on the stationary sphere in S² × ℝ and consistent with Chen's higher-multiplicity infinite-time limits in S² × [-ℓ, ℓ]. We overcome three obstructions arising from ambient curvature via a two-point Jacobi boundary value problem for sheet separation, a quartically deformed conjugate-heat supersolution kernel that absorbs mean-curvature cutoff terms, and a dyadically averaged recursion for the excess to control cutoff-annulus tails.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_curved-mcf-multiplicity-one/tree/main/lean

## Contents

- `paper/curved_mcf_multiplicity_one_v3.pdf`: the paper (v3, 91 pages).
- `paper/curved_mcf_multiplicity_one_v3.tex`: its LaTeX source.
- `paper/figures/fig1_regimes.pdf, paper/figures/fig2_quartic_kernel.pdf, paper/figures/fig3_jacobi_bvp.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 21:35:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981477** (`2026-12-24 22:07:31 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 00:08:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981616** (`2026-12-26 00:24:29 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_curved-mcf-multiplicity-one/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:50:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981811** (`2026-12-27 07:59:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

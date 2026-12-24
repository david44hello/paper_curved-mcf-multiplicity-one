# Ilmanen's (1995) Multiplicity One Conjecture Holds for Surface Mean Curvature Flow in Bounded-Geometry 3-Manifolds Over Finite Time

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/WSBXM.GNMPJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25614219  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25614218

## Abstract

We prove Ilmanen's Multiplicity One Conjecture and the curved local-scale regularity, compactness, end-structure, and singular-set stratification theorems of Bamler and Kleiner (Theorems 1.1–1.4 below), together with unconditional all-singular-times uniqueness of backward tangent flows (Theorem 1.5), for bounded almost-regular mean curvature flows of surfaces over arbitrary finite time intervals [0, T) (0 < T < ∞) in any connected complete smooth Riemannian three-manifold (N³, g) of bounded geometry. Because the capped local scale obeys r_loc ≤ r₀ and the curved supersolution kernel carries an exp(16 K₀ τ) curvature factor (as illustrated directly even by the stationary totally geodesic sphere S² × {0} ⊂ S² × R), our weighted local-scale lower bound necessarily depends on the finite horizon T < ∞; independently, recent examples of immortal embedded mean curvature flows in Riemannian manifolds converging as t → ∞ to minimal hypersurfaces with higher multiplicity show that global t → ∞ multiplicity-one convergence also fails in curved ambient spaces (as distinguished from tangent-flow multiplicity at finite spacetime points). Our proof overcomes three curved-ambient obstructions: (i) we establish the exact viscosity inequality □_g log s ≥ -2K₀ for the separation function s (with zero error when Sec_g ≥ 0) by solving a two-point Jacobi boundary value problem with orthonormal terminal frames, canceling all Hessian and second-fundamental-form distortion via Synge's second variation and the Index Lemma; (ii) we introduce a quartically deformed backward heat kernel w_{(x₀,t₀)}(x,t) = (4πτ)^(-1) exp(-(r² - K₀ r⁴)/(4τ) + 16K₀ τ)—which is an exact pointwise conjugate-heat supersolution on B_g(x₀, r₀)—and multiply it by the quartic cutoff ψ_{x₀} = φ(r/r₀)⁴, absorbing all mean-curvature cutoff terms by Young's inequality up to an explicit super-exponentially damped annulus error and yielding a dimensionless scale-invariant monotone Gaussian area Θ̂_{(x₀,t₀)}(τ); and (iii) we absorb the resulting super-exponential cutoff annulus tails in the dyadic local-scale induction using a dyadically averaged excess functional and a regular-time telescoping chain without assuming any L^∞_τ bound. As consequences we obtain finite-time compactness of bounded almost-regular flows, multiplicity one for all finite-time blow-ups, nonexistence of nontrivial minimal blow-ups, finite separated conical or cylindrical ends for every tangent flow, local parabolic Minkowski dimension bounds and backward isolation for interior nongeneric singularities on (0, T), and—by discharging the curved multiplicity-one and separated-end hypotheses of our earlier curved all-times uniqueness theorem—we obtain via that theorem unconditional uniqueness of backward tangent flows, explicit polynomial convergence rates, growing-aperture graphicality, and two-sided compact-shrinker isolation at every singular point and every finite singular time of any bounded almost-regular flow in (N³, g).

## Contents

- `paper/curved_mcf_mult1_263A.pdf`: the paper (v1, 84 pages).
- `paper/curved_mcf_mult1_263A.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 21:35:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981477** (`2026-12-24 22:07:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

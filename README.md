# Finn's (1965) Starting Problem Is Fully Solved in Every Dimension: In the Plane, Slow Flow Past a Body Becomes Steady

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/HWJQB.PJHGJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770118  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770117

## Abstract

Finn's starting problem of 1965 asks whether the flow around a body that is brought from rest to a small constant velocity converges to the steady flow past the body. Finn posed it in three dimensions, where Galdi, Heywood and Shibata solved it in 1997. Takahashi solved it in all higher dimensions in 2021. We solve it in the plane, the last open dimension: for small Reynolds numbers the flow converges to the steady flow, uniformly in space. The speed may increase in any continuous and monotone way, if it reaches its final value u_∞ within the time ν/u_∞², where ν is the viscosity. The fluid may also start with any velocity of finite energy, if the final speed is small enough, depending on this energy. In the plane the critical Lebesgue space is L², and the steady flow does not belong to it, so the difference between the flow and its limit never has finite energy. The proof combines kernel estimates for the whole plane, in which the critical nonlinear term causes no logarithm, with two new ingredients for the body. The vorticity transports the information from a neighbourhood of the body to the wake without any use of the pressure or of the force on the body. A compactness argument, in which the small body disappears, gives linear estimates that are uniform in the size of the body and in time.

## Lean 4 verification

**This is a partial formalization.** Lean 4 and `nanoda 0.4.32` checked Lemmas 4, 8, and 9 (3 of the 9 numbered results) with no custom axioms, and `lake comparator` checked that the five proved declarations in `lean/RegistrySolution.lean` (`Finn.Reference.lemma4`, `Finn.Reference.lemma8_projected`, `Finn.Reference.lemma8_explicit`, `Finn.Reference.lemma8_eLpNorm`, and `Finn.Reference.lemma9`) match `lean/RegistryChallenge.lean`. Theorem 1, Lemmas 2, 3, 5, and 6, and Proposition 7 (6 of the 9 numbered results) have conditional proofs in `lean/Finn/Chain.lean` depending on typed zero-speed Stokes and projection operators, fixed-scale smoothing, derivative bounds, spatial regularity, and stationary uniqueness hypotheses, which Lean does not prove; some steps of this paper's proof still require those extra hypotheses, and a joint construction of all inputs for the exterior domain remains open in this library. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for details and reproduction commands.

Lean 4 source: https://github.com/david44hello/paper_finn_starting_problem_plane/tree/main/lean

## Contents

- `paper/finn_starting_problem_plane_v1.pdf`: the paper (v1, 12 pages).
- `paper/finn_starting_problem_plane_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean code and documentation (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Third-party adaptation (`lean/Finn/FixedPoint.lean`): retains its original third-party terms; see [`lean/third_party/formal-papers/LICENSE`](lean/third_party/formal-papers/LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finn_starting_problem_plane/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_finn_starting_problem_plane/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 00:41:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982231** (`2026-12-30 00:58:51 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_finn_starting_problem_plane/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_finn_starting_problem_plane/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (561 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 10:47:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982295** (`2026-12-30 11:06:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

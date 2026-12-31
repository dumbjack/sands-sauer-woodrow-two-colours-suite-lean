# Sands–Sauer–Woodrow Problem — Two-Colour and Locally Two-Colour Tournament Reachability (Lean 4)

## 1. Mathematical Statement

Unified Lean 4 / Mathlib formalization of two monochromatic-path kernel theorems for finite arc-coloured tournaments from `FormalConjectures/Other/SandsSauerWoodrow.lean`:

1. `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours`: Every 2-arc-coloured finite tournament has a vertex reaching all others by a monochromatic directed path (Sands–Sauer–Woodrow 1982).
2. `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex`: Every rainbow-triangle-free 3-arc-coloured finite tournament in which each vertex sees at most two colours has such a vertex (Galeana-Sánchez–Rojas-Monroy 2005 / Galeana-Sánchez–Strausz 2009).

## 2. Background and Significance

Both theorems share `Digraph.IsTournament`, `SandsSauerWoodrow.MonoReachable`, and `SandsSauerWoodrow.HasRainbowTriangle` from `SandsSauerWoodrow.lean`, covering the 2-colour base theorem and its locally 2-colour 3-colour generalization.

## 3. Scope and Limitations

Formalizes the two known theorems listed above (both `EXACT` matches to upstream). It does not resolve the open general 3-colour rainbow-triangle-free Sands–Sauer–Woodrow conjecture.

## 4. Proof Overview

- `Solution/Defs.lean`: Shared tournament, monochromatic reachability, and rainbow triangle definitions.
- `Solution/TwoColours.lean`: Inductive proof of the 2-colour Sands–Sauer–Woodrow theorem.
- `Solution/TwoColoursAtEachVertex.lean`: Structural decomposition proof for locally 2-coloured 3-colour tournaments.

## 5. Formalization Contributions

- Formalization of 2 theorems from `FormalConjectures/Other/SandsSauerWoodrow.lean` in Lean 4.36.0 / Mathlib within a single cohesive package sharing unified definitions.
- Zero `sorry` in `Solution` (`Challenge.lean` intentionally retains `sorry` placeholders for comparator verification) and dependence strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Relationship to Prior Work

Consolidates the following prior standalone repositories (pinned to their exact commit SHAs) prior to Palomar registration:

- [`dumbjack/sands-sauer-woodrow-two-colours-lean`](https://github.com/dumbjack/sands-sauer-woodrow-two-colours-lean/tree/b806d515ea4399b4f9e7f16e110007211a503585) (`b806d515ea`) — Consolidated into `sands-sauer-woodrow-two-colours-suite-lean`.
- [`dumbjack/sands-sauer-woodrow-two-colours-at-each-vertex-lean`](https://github.com/dumbjack/sands-sauer-woodrow-two-colours-at-each-vertex-lean/tree/2b9518dafdbf4888d74a4c24fff50a506732c8f0) (`2b9518dafd`) — Consolidated into `sands-sauer-woodrow-two-colours-suite-lean`.

## 7. Upstream Alignment

All target theorems are verified against `google-deepmind/formal-conjectures` (`FormalConjectures/Other/SandsSauerWoodrow.lean` at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

| Theorem | Upstream Source | Alignment | Proof Status |
| --- | --- | --- | --- |
| `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours` | `FormalConjectures/Other/SandsSauerWoodrow.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex` | `FormalConjectures/Other/SandsSauerWoodrow.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |

## 8. Verification

- Local build: `lake build Challenge Solution` passes with 0 errors and 0 warnings (`0 sorry` in `Solution`; `Challenge.lean` intentionally retains `sorry` placeholders for comparator verification).
- Standalone re-compilation (`lake env lean -o`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `Challenge.lean <-> Solution.lean` `pp.all` parity checks all pass.
- Official Palomar Preflight: triggered via `.github/workflows/palomar-preflight.yml` (pending official verification upon push to `main`).

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover-community/mathlib4`)

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

- **Author & Responsible Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- Bill Sands, Norbert Sauer, Robert Woodrow, *On monochromatic paths in edge-coloured digraphs*, https://doi.org/10.1016/0095-8956(82)90047-8. Journal of Combinatorial Theory, Series B 33(3) (1982), pp. 271-275. Proves that every finite 2-edge-coloured tournament has a vertex reaching all vertices by monochromatic directed paths. Target theorems in this unified bundle: SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours, SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex.
- Hortensia Galeana-Sánchez, Rocío Rojas-Monroy, *Monochromatic paths and at most 2-coloured arc sets in edge-coloured tournaments*, Graphs and Combinatorics 21 (2005), 307–317. Original proof of the at-most-two-colours-per-vertex case of the 3-colour Sands–Sauer–Woodrow conjecture.
- Agelos Georgakopoulos, Philipp Sprüssel, *On 3-coloured tournaments*, https://arxiv.org/abs/0904.1967. Elementary minimal-counterexample proof (Theorem 3.1) formalized in Solution.lean.
- **google-deepmind/formal-conjectures (FormalConjectures/Other/SandsSauerWoodrow.lean)**: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Other/SandsSauerWoodrow.lean. Source of target statements: SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours, SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex.
- **License**: Apache-2.0 (`LICENSE`). Upstream problem statements and vendored definitions retain their original Apache-2.0 copyright notice (`The Formal Conjectures Authors`).

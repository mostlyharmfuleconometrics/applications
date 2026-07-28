# Navjeevan–Pinto–Santos (2026), Section 4.1–4.2 — Lemmas 4.1, 4.2 and Theorem 4.1

Target paper: Manu Navjeevan, Rodrigo Pinto, and Andres Santos, *Identification in
Instrumental Variables Models: The Central Role of Abadie's Kappa*, **Econometrica**
94(4), July 2026, 1095–1133.

This folder formalizes the model of Section 2, the two key lemmas of Section 4.1,
and the main identification result Theorem 4.1 of Section 4.2.

## Statements

**Lemma 4.1** (p. 1105)
> If Assumptions 2.1 and 2.2 hold, then `Θ₀` is convex and there is a `Q̄ ∈ Θ₀`
> such that all `Q ∈ Θ₀` are absolutely continuous with respect to `Q̄`.

**Lemma 4.2** (p. 1106)
> Let Assumptions 2.1 and 2.2 hold, and `ℓ` satisfy `Q̄(Y(κ) = ℓ) = 1` for some
> `κ ∈ L¹(P)`. Then `ℓ ∈ L¹(Q)` for all `Q ∈ Θ₀` and
> `E_Q[ℓ(Y*, T*, X)] = E_P[κ(Y, T, Z, X)]`.

**Theorem 4.1** (p. 1108)
> If Assumptions 2.1, 2.2, and 4.1 hold, then `λ_{Q₀}` is identified if and only if
> `ℓ` belongs to the `τ`-closure of `R`.

## File layout

```
applications/NavjeevanPintoSantos2026/
├── README.md              this file
├── Setting.lean           S, O, obs, the Model bundle, Assumptions 2.1 and 2.2
├── IdentifiedSet.lean     Θ₀, λ_Q, Identified, Lemma 4.1 (convexity half)
├── Kernel.lean            Lemma A.1, Corollary A.1 (equation 13)
├── Yop.lean               the operator Y (equation 12) and its range R
├── Dominating.lean        Lemma 4.1 (dominating half), equations (47)–(53)
├── Lemma42.lean           Lemma 4.2
├── Separation.lean        abstract weak-topology separation core (Layer A)
├── Perturbation.lean      Lemma A.3
├── Theorem41.lean         the τ topology, ℬ, and Theorem 4.1
└── Sanity.lean            anti-vacuity witnesses
```

Root re-export is `applications/NavjeevanPintoSantos2026.lean`, imported by
`applications.lean`.

## Crosswalk: paper ↔ Lean

Filled in as milestones land.

| Paper object | Page | Lean name |
|---|---|---|
| unobservable space `(Y*, T*, Z, X)` | 1097 | `S` |
| observable space `(Y, T, Z, X)` | 1097 | `O` |
| `T = T*(Z)`, `Y = Y*(T)` (Assumption 2.1(ii)) | 1098 | `obs` |
| `Q₀`, law of the unobservables | 1098 | `Q₀` |
| `P`, law of the observables | 1098 | `P := Q₀.map obs` |
| Assumption 2.2 | 1098 | `Model` |
| identified set `Θ₀` | 1098 | `Theta0` |
| `λ_Q ≡ E_Q[ℓ(Y*, T*, X)]` (eq. 1) | 1098 | `lam` |
| identification of `λ_{Q₀}` | 1098 | `Identified` |
| operator `Y` (eq. 12) | 1106 | `Yop` |
| `Y(f) = E_Q[f(Y,T,Z,X) \| Y*,T*,X]` (eq. 13) | 1106 | `Yop_eq_condExp` |
| range `R` of `Y` | 1107 | `Rrange` |
| `S_Q` | 1108 | `SQ` |
| `ℬ` | 1108 | `Bcal` |
| `τ` topology | 1108 | `tauTopology` |
| Assumption 4.1 | 1107 | `Assumption41` |
| Lemma 4.1 (convexity) | 1105 | `theta0_convex` |
| Lemma 4.1 (dominating measure) | 1105 | `exists_dominating_mem_theta0` |
| Lemma 4.2 | 1106 | `lemma42` |
| Lemma A.1 | 1125 | `condExp_eq_condDistrib` |
| Corollary A.1 | 1125 | `condExp_obs_eq_Yop` |
| Lemma A.3 | 1126 | `exists_perturbation_mem_theta0` |
| Theorem 4.1, ⇐ (sufficiency) | 1108 | `theorem41_if` |
| Theorem 4.1, ⇒ (necessity) | 1108 | `theorem41_only_if` |
| Theorem 4.1 (iff) | 1108 | `theorem41` |

## Status

| Milestone | Description | Status |
|---|---|---|
| M0 | Mathlib reconnaissance | done |
| M1 | Setting, `Θ₀`, Lemma 4.1 convexity | done |
| M2 | `Yop`, Lemma A.1, Corollary A.1 | not started |
| M3 | Lemma 4.2 | not started |
| M4 | Lemma 4.1 dominating half | not started |
| M5 | Layer A separation core | not started |
| M6 | Theorem 4.1 sufficiency | not started |
| M7 | Lemma A.3 and Theorem 4.1 necessity | not started |
| M8 | Anti-vacuity witnesses and crosswalk | not started |

## Faithfulness decisions

Deliberate specializations relative to the paper, each recorded here so a reader
can check what was and was not proved.

* **`T` is a `Fintype`.** The paper assumes `T ≡ {t₁, …, t_d}` in Section 2 and uses
  discreteness throughout Section 4.1–4.2. Remark 4.2 (p. 1109) describes the
  continuous-`T` extension; it is out of scope.
* **`P_{Z|X}` is supplied as a Markov kernel,** not constructed by disintegration.
  The paper itself assumes regular conditional distributions exist (p. 1118, citing
  Bogachev Corollary 10.4.6 with `X`, `Z` Souslin), so this is faithful to its
  hypotheses and avoids formalizing disintegration.
* **`T* : Z → T` carries an abstract measurable structure** together with a
  hypothesis that evaluation `(t*, z) ↦ t* z` is measurable, rather than a
  function-space σ-algebra.
* **`P_{Z|X}` is required to be a Markov kernel.** This is not cosmetic.
  `Measure.compProd` is *defined* to be `0` when the kernel is not s-finite, so without
  `[IsMarkovKernel PZX]` the `condIndep` clause of `MemTheta0` would read `Q.map _ = 0`,
  which no probability measure satisfies. `Θ₀` would then be empty and every result about
  it vacuously true. See `liftKernel_isMarkovKernel` in `Setting.lean`.
* **Closure is stated topologically, not via nets.** Footnote 9 (p. 1108) notes that
  Theorem 4.1 delivers a net rather than a sequence; phrasing membership as
  `ℓ ∈ closure R` in the `τ` topology is the faithful reading and is
  Mathlib-idiomatic.

## Out of scope

Corollaries 4.1–4.4; Theorems 4.2 and 4.3; all of Section 5 (estimation, asymptotic
normality, the multiplier bootstrap); Lemmas A.2, A.4, A.5; the Moving to
Opportunity application of Section 3; the continuous-treatment extension of
Remark 4.2.

## Building

```sh
lake build applications.NavjeevanPintoSantos2026
```

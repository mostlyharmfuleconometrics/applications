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

| Paper object | Page | Lean name | Proved |
|---|---|---|---|
| unobservable space `(Y*, T*, Z, X)` | 1097 | `Unobs` | — |
| observable space `(Y, T, Z, X)` | 1097 | `Obs` | — |
| `T = T*(Z)`, `Y = Y*(T)` (Assumption 2.1(ii)) | 1098 | `obs` | — |
| `P`, law of the observables | 1098 | `Q.map obs` | — |
| Assumption 2.2 | 1098 | `MemTheta0` | — |
| identified set `Θ₀` | 1098 | `Theta0` | — |
| `λ_Q ≡ E_Q[ℓ(Y*, T*, X)]` (eq. 1) | 1098 | `lam` | — |
| identification of `λ_{Q₀}` | 1098 | `Identified` | — |
| `P_{Z\|X}` lifted to `(Y*, T*, X)` | 1106 | `liftKernel` | — |
| operator `Y`, collapsed form (eq. 20) | 1109 | `Yop` | — |
| equation (12) as a finite sum | 1106 | `Yop_eq_sum` | ✅ |
| range `R` of `Y` | 1107 | `Rrange` | — |
| `ℬ`, the span of pairings `⟨·, s⟩_Q` | 1108 | `pairingSum`, `AdmissibleData` | — |
| `ℓ` in the `τ`-closure of `R` | 1108 | `InTauClosure` | — |
| Lemma 4.1 (convexity) | 1105 | `theta0_convex` | ✅ |
| Lemma 4.1 (dominating measure) | 1105 | `exists_dominating_mem_theta0` | ✅ |
| eqs. (47)–(49), the mixture | 1118 | `mixtureMeasure`, `CountablyConvex` | ✅ |
| Assumption 4.1(ii), norm-free | 1107 | `AbsorbsPerturbation` | — |
| equation (53), domination mechanism | 1120 | `absolutelyContinuous_withDensity_of_ae_pos` | ✅ |
| Lemma 4.2 | 1106 | `lemma42` | ✅ |
| Lemma A.1 | 1125 | `condDistrib_eq_liftKernel` | ✅ |
| Corollary A.1 / equation (13) | 1125 | `condExp_obs_eq_Yop` | ✅ |
| equation (54) | 1120 | `chargeVanishes_of_annihilates_Rrange` | ✅ |
| condition (76) | 1126 | `ChargeVanishes` | — |
| Lemma A.3 | 1126 | `exists_perturbation_mem_theta0` | ❌ statement only |
| Aliprantis–Border 5.80 | 1120 | `exists_dual_eq_zero_of_notMem_closed_submodule` | ✅ |
| Aliprantis–Border 5.73 + 5.80, weak form | 1120 | `mem_weak_closure_iff` | ✅ |
| Theorem 4.1, ⇐ (sufficiency) | 1108 | `theorem41_if` | ✅ |
| Theorem 4.1, ⇒ (necessity) | 1108 | `theorem41_only_if` | ⚠️ modulo Lemma A.3 |
| Theorem 4.1 (iff) | 1108 | `theorem41` | ⚠️ modulo Lemma A.3 |

## Status

| Milestone | Description | Status |
|---|---|---|
| M0 | Mathlib reconnaissance | done |
| M1 | Setting, `Θ₀`, Lemma 4.1 convexity | done |
| M2 | `Yop`, Lemma A.1, Corollary A.1 | done |
| M3 | Lemma 4.2 | done |
| M4 | Lemma 4.1 dominating half | done |
| M5 | Layer A separation core | done |
| M6 | Theorem 4.1 sufficiency | done |
| M7 | Lemma A.3 and Theorem 4.1 necessity | **partial** — necessity proved modulo Lemma A.3 |
| M8 | Anti-vacuity witnesses | done — `Sanity.lean` |

### Anti-vacuity (`Sanity.lean`)

`MemTheta0` has five conjuncts; if any were unsatisfiable, `Θ₀` would be empty and every
result above would be vacuously true while still compiling. `Sanity.lean` rules this out
with concrete Dirac witnesses, all proved with standard axioms:

| Result | Content |
|---|---|
| `theta0_nonempty_example` | `Θ₀` is nonempty — all five clauses are jointly satisfiable |
| `theta0_two_distinct_example` | `Θ₀` contains **two distinct** measures |
| `not_identified_example` | `Identified` **fails** for `ℓ(Y*, T*, X) = Y*(1)` |
| `identified_example` | `Identified` holds for `ℓ = 1` |

The last two are the ones that matter. The two witnesses are observationally equivalent —
they induce the same law of `(Y, T, Z, X)` — but differ in the unrealized potential outcome
`Y*(1)`, which is never observed because both types are never-takers. So identification
genuinely fails for that parameter and genuinely holds for others, which is exactly the
distinction Theorem 4.1 characterises. Without `not_identified_example`, `Identified` might
have been true of every `ℓ`, making the sufficiency direction content-free.

One limitation: the witnesses use a degenerate instrument (`Z` is a.s. constant and `P_{Z|X}`
is a point mass). They establish non-vacuity of the definitions; they do not exercise
instrument variation.

### What is and is not established

**Fully proved, standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`):
**Lemma 4.1** (both halves), **Lemma 4.2**, **Theorem 4.1's sufficiency direction**,
Lemma A.1, Corollary A.1, equations (12), (53), (54), and the entire Layer A separation core.

**Not proved:** `exists_perturbation_mem_theta0` (**Lemma A.3**, p. 1126) and the three
equation-(77)–(80) lemmas it is assembled from. `theorem41_only_if` and the combined
`theorem41` are proved *from* Lemma A.3, so they carry `sorryAx`; the reduction of necessity
to Lemma A.3 is itself complete and machine-checked.

### How the Banach-space hypotheses are handled

Assumption 2.2(iii) places `dQ/dμ` in a closed convex subset `𝒬` of a Banach space `𝐐`, and
Assumption 4.1(ii) asks for a density in the *interior* of `𝒬`. We do not model `𝐐`. Instead,
each place the paper uses it, we take as a hypothesis exactly what the Banach argument
*delivers*, stated without a norm:

| Paper | Used for | Lean |
|---|---|---|
| convexity + closedness + completeness, eqs. (48)–(49) | Lemma 4.1 | `CountablyConvex` |
| separability of `μ`, eq. (47) | Lemma 4.1 | `HasDenseCountableSubfamily` |
| Assumption 4.1(ii), interiority | Lemma A.3 | `AbsorbsPerturbation` |

The `L¹` norm is written out as `∫ |f - g| ∂μ`, so no normed-space structure on `Qcal` is
required and `MemTheta0` stays unchanged. `AbsorbsPerturbation` is indexed by the *specific*
perturbation rather than quantified over bounded functions, because the perturbation
`∑_j c_j s_j · dQ_j/dμ` arising in Lemma A.3 is not bounded in general — what makes it
admissible is the second clause of `𝒮_Q` on p. 1108, that `s · dQ/dμ` lie in `𝐐`.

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

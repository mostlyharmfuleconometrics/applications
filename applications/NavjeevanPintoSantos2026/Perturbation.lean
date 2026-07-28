import applications.NavjeevanPintoSantos2026.Lemma42

/-!
# Lemma A.3 — the perturbation construction

Navjeevan–Pinto–Santos (2026), pp. 1126–1127:

> Let Assumptions 2.1, 2.2, and 4.1(ii) hold, and suppose a finite collection
> `{s_j, Q_j}_{j=1}^J` with `s_j ∈ 𝒮_{Q_j}` and `Q_j ∈ Θ₀` satisfies
> `P( ∑_j E_{Q_j}[s_j(Y*, T*, X) | Y, T, Z, X] = 0 ) = 1`.   (76)
> Then there is `Q^a ∈ Θ₀` and `η > 0` such that the measure `Q̄` given by
> `Q̄(A) ≡ Q^a(A) + η ∑_j E_{Q_j}[s_j(Y*, T*, X) 1{(Y*, T*, Z, X) ∈ A}]`
> belongs to `Θ₀`.

This is the engine of Theorem 4.1's necessity direction. Given a functional in `ℬ` that
annihilates `R` but not `ℓ`, it manufactures two elements of `Θ₀` whose `λ` values differ,
contradicting identification.

The construction uses Assumption 4.1(ii) — that some `dQ/dμ` lies in the *interior* of `𝒬`
— to absorb the perturbation while staying inside the admissible density class, which is
the only place in the paper where interiority is needed.

## Status — READ BEFORE ATTEMPTING A PROOF

`exists_perturbation_mem_theta0` is stated but not proved. Per the project plan this is the
one result permitted to remain statement-only; it is isolated here so that Lemma 4.1,
Lemma 4.2, the Layer A separation core, and Theorem 4.1's sufficiency direction do not
depend on it.

**The statement below is deliberately under-hypothesized and should not be expected to be
provable as written.** The paper's proof opens "By Assumption 4.1(ii), there is a `Q^i ∈ Θ₀`
such that `dQ^i/dμ` belongs to the *interior* of `𝒬` in `𝐐`", and interiority is what lets
the perturbation `Q^a + η ∑_j …` be absorbed while keeping its density inside the admissible
class. That hypothesis is absent here because `Qcal : Set (Unobs Ys Ts Z X → ℝ)` carries no
norm and no topology, so "interior of `𝒬` in `𝐐`" cannot currently be expressed — the same
encoding limitation that blocks the dominating half of Lemma 4.1 (see `Dominating.lean`).

Concretely: for a small enough `Qcal` the conclusion is false, since no nonzero perturbation
keeps the density in the class. Anyone completing this proof must **first** restate
`MemTheta0`'s density clause over `MeasureTheory.Lp` and **add** Assumption 4.1(ii) as a
hypothesis. Closing the `sorry` without doing so would mean either an unsound proof or a
silent strengthening of the hypotheses.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Perturbation

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- The signed set function `A ↦ ∑_j c_j E_{Q_j}[s_j · 1_A]` appearing in Lemma A.3. -/
noncomputable def perturbationCharge
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (A : Set (Unobs Ys Ts Z X)) : ℝ :=
  (data.map fun p => p.1 * ∫ s, Set.indicator A (fun s' => p.2.1 (wproj s')) s ∂p.2.2).sum

/-- Condition (76) (p. 1126): `∑_j c_j E_{Q_j}[s_j(Y*, T*, X) | Y, T, Z, X] = 0`, `P`-a.s.

Stated in the equivalent weak form: the charge integrates to zero against every
`g ∈ L¹(P)`. By the defining property of conditional expectation this says exactly that
the sum of conditional expectations vanishes `P`-almost surely, and it is the form that
Theorem 4.1's necessity direction produces from "the functional annihilates `R`" — see
equation (54), p. 1120. -/
def ChargeVanishes
    (P : Measure (Obs T Z X)) (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) : Prop :=
  ∀ g : Obs T Z X → ℝ, Integrable g P →
    (data.map fun p => p.1 * ∫ s, g (obsMap s) * p.2.1 (wproj s) ∂p.2.2).sum = 0

/-- **Lemma A.3** (p. 1126).

Given a finite admissible collection whose conditional charge vanishes as in (76), there is
`Q^a ∈ Θ₀` and `η > 0` such that the perturbed measure also lies in `Θ₀`. The conclusion is
packaged as the existence of two elements of `Θ₀` differing by `η` times the charge, which
is the form Theorem 4.1's necessity direction consumes. -/
theorem exists_perturbation_mem_theta0
    {Sadm : Measure (Unobs Ys Ts Z X) → (Ys × Ts × X → ℝ) → Prop}
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data, p.2.2 ∈ Theta0 μ P (obs ev po) PZX Qcal ∧ Sadm p.2.2 p.2.1)
    (hvanish : ChargeVanishes P (obs ev po) data)
    (ell : Ys × Ts × X → ℝ) :
    ∃ Qa ∈ Theta0 μ P (obs ev po) PZX Qcal, ∃ Qpert ∈ Theta0 μ P (obs ev po) PZX Qcal,
      ∃ η : ℝ, 0 < η ∧
        lam ell Qpert = lam ell Qa
          + η * (data.map fun p => p.1 * ∫ s, ell (wproj s) * p.2.1 (wproj s) ∂p.2.2).sum := by
  sorry

end Perturbation

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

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

This is the engine of Theorem 4.1's necessity direction: given a functional in `ℬ`
annihilating `R` but not `ℓ`, it manufactures two elements of `Θ₀` whose `λ` values differ,
contradicting identification.

## Assumption 4.1(ii), stated without a norm

The paper's proof opens by invoking Assumption 4.1(ii) — some `dQ/dμ` lies in the *interior*
of `𝒬` in the Banach space `𝐐` — and uses it to absorb the perturbation while keeping the
density admissible. We do not model `𝐐`, so we take as a hypothesis exactly what interiority
delivers: `AbsorbsPerturbation`, saying that a small enough multiple `η · h` of the specific
perturbation `h` can be added to the base density while staying in `𝒬` and staying
nonnegative. An interior point of `𝒬` has a `𝐐`-ball around it inside `𝒬`, and `‖·‖_𝐐`
dominates `‖·‖_{μ,1}`, so this is precisely the content of Assumption 4.1(ii).

This is the same device used in `Dominating.lean` for the Banach step of Lemma 4.1, and it
keeps `MemTheta0` unchanged.

The hypothesis is deliberately *density-level* only. It supplies membership in `𝒬` and
nonnegativity; the measure-level content — that the perturbed measure is a probability
measure, induces `P`, and satisfies conditional independence, i.e. equations (77)–(80) — is
what this file has to prove, so the statement is not circular.

## Regularity of the multipliers

The multipliers `s_j` are required to be measurable and bounded, which is what
`s_j ∈ 𝒮_{Q_j} ⊆ L^∞(Q_{Y*T*X})` means on p. 1108. Both are genuinely needed rather than
decorative. Without measurability, `∫ ℓ · s ∂Q` can be `0` by Bochner's convention while the
charge is nonzero, breaking the `λ` identity. Without boundedness — more precisely without
integrability of the score terms — `ChargeVanishes` can hold vacuously for the same reason
while the perturbed measure has infinite total mass, breaking equations (77) and (78).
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

/-- Condition (76) (p. 1126): `∑_j c_j E_{Q_j}[s_j(Y*, T*, X) | Y, T, Z, X] = 0`, `P`-a.s.

Stated in the equivalent weak form: the charge integrates to zero against every
`g ∈ L¹(P)`. By the defining property of conditional expectation this says exactly that the
sum of conditional expectations vanishes `P`-almost surely, and it is the form that
Theorem 4.1's necessity direction produces from "the functional annihilates `R`" — see
equation (54), p. 1120. -/
def ChargeVanishes
    (P : Measure (Obs T Z X)) (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) : Prop :=
  ∀ g : Obs T Z X → ℝ, Integrable g P →
    (data.map fun p => p.1 * ∫ s, g (obsMap s) * p.2.1 (wproj s) ∂p.2.2).sum = 0

/-- The density of the perturbation: `∑_j c_j s_j(Y*, T*, X) dQ_j/dμ`. -/
noncomputable def perturbationDensity
    (μ : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (s : Unobs Ys Ts Z X) : ℝ :=
  (data.map fun p => p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s).sum

/-- The perturbed measure `Q̄` of Lemma A.3, presented through its density with respect to
`μ`: `dQ̄/dμ = dQ^a/dμ + η ∑_j c_j s_j dQ_j/dμ`. -/
noncomputable def perturbedMeasure
    (μ Qa : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) (η : ℝ) :
    Measure (Unobs Ys Ts Z X) :=
  μ.withDensity fun s => ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s)

/-- **Assumption 4.1(ii)**, stated without reference to a norm, for a *specific* perturbation.

Interiority of `dQ^a/dμ` in `𝒬` says that a small enough multiple of an admissible
perturbation can be added while remaining in `𝒬` and remaining nonnegative.

The perturbation is a parameter rather than universally quantified over bounded functions.
That is deliberate and matters: the perturbation arising in Lemma A.3 is
`∑_j c_j s_j · dQ_j/dμ`, which is **not** bounded in general, because Radon–Nikodym
densities need not be. What makes it admissible is the second clause of the paper's
definition of `𝒮_Q` (p. 1108), `𝒮_Q ≡ {s ∈ L^∞(Q_{Y*T*X}) : s · dQ/dμ ∈ 𝐐}` — precisely the
requirement that `s · dQ/dμ` lie in the Banach space. Quantifying over bounded `h` instead
would be both unfaithful and unusable here. -/
def AbsorbsPerturbation
    (μ : Measure (Unobs Ys Ts Z X)) (Qcal : Set (Unobs Ys Ts Z X → ℝ))
    (Qa : Measure (Unobs Ys Ts Z X)) (h : Unobs Ys Ts Z X → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ (fun s => densityOf μ Qa s + η * h s) ∈ Qcal
    ∧ ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * h s

variable {obsMap : Unobs Ys Ts Z X → Obs T Z X}

/-- The perturbed measure is absolutely continuous with respect to `μ`. -/
theorem perturbedMeasure_ac
    (Qa : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) (η : ℝ) :
    perturbedMeasure μ Qa data η ≪ μ :=
  withDensity_absolutelyContinuous _ _

/-- **Equation (77)** (p. 1127): the perturbed measure is a probability measure.

Total mass is preserved because the charge integrates to zero against the constant function,
which is condition (76). -/
theorem perturbedMeasure_isProbability [SigmaFinite μ] [IsProbabilityMeasure P]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    IsProbabilityMeasure (perturbedMeasure μ Qa data η) := by
  sorry

/-- **Equation (78)** (p. 1127): the perturbed measure induces the same law of observables.

This is where condition (76) does its work: the perturbation contributes zero to the
expectation of any function of the observables. -/
theorem perturbedMeasure_induces [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    (hQamap : Qa.map obsMap = P)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    (perturbedMeasure μ Qa data η).map obsMap = P := by
  sorry

/-- **Equations (79)–(80)** (p. 1127): conditional independence survives the perturbation. -/
theorem perturbedMeasure_condIndep [SigmaFinite μ]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    (hQaci : Qa.map (fun s => (wproj s, zproj s))
      = (Qa.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hdata : ∀ p ∈ data, p.2.2.map (fun s => (wproj s, zproj s))
      = (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
    {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    (perturbedMeasure μ Qa data η).map (fun s => (wproj s, zproj s))
      = ((perturbedMeasure μ Qa data η).map
          (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX := by
  sorry

/-- **Lemma A.3** (p. 1126).

Given a finite admissible collection whose conditional charge vanishes as in (76), and a base
measure whose density can absorb bounded perturbations (Assumption 4.1(ii)), the perturbed
measure lies in `Θ₀` and shifts `λ` by `η` times the charge at `ℓ`. -/
theorem exists_perturbation_mem_theta0 [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    {Sadm : Measure (Unobs Ys Ts Z X) → (Ys × Ts × X → ℝ) → Prop}
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data, p.2.2 ∈ Theta0 μ P obsMap PZX Qcal ∧ Sadm p.2.2 p.2.1)
    (hmeas : ∀ p ∈ data, Measurable p.2.1)
    (hbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data)
    {Qa : Measure (Unobs Ys Ts Z X)} (hQa : Qa ∈ Theta0 μ P obsMap PZX Qcal)
    (habs : AbsorbsPerturbation μ Qcal Qa (perturbationDensity μ data))
    (ell : Ys × Ts × X → ℝ) (hellmeas : Measurable ell) (hell : ∃ C, ∀ w, |ell w| ≤ C) :
    ∃ Qpert ∈ Theta0 μ P obsMap PZX Qcal, ∃ η : ℝ, 0 < η ∧
      lam ell Qpert = lam ell Qa
        + η * (data.map fun p => p.1 * ∫ s, ell (wproj s) * p.2.1 (wproj s) ∂p.2.2).sum := by
  sorry

end Perturbation

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

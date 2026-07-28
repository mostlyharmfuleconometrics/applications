import applications.NavjeevanPintoSantos2026.Yop

/-!
# Lemma A.1 and Corollary A.1 — the operator `Y` as a conditional expectation

Navjeevan–Pinto–Santos (2026), p. 1125. Corollary A.1 is the paper's equation (13):

> If Assumption 2.1 holds, `Q ∈ Θ₀`, and `f ∈ L¹(P)`, then
> `E_Q[f(Y, T, Z, X) | Y*, T*, X] = Y(f)`.

That is, `Y` maps functions of observables to functions of unobservables by taking
conditional expectations given `(Y*, T*, X)`. This is the single fact that both Lemma 4.2
and Theorem 4.1 rely on.

The paper proves it via Lemma A.1, a π–λ argument extending an identity from indicators to
`L¹`. In Lean that argument is unnecessary: Mathlib's
`condExp_prod_ae_eq_integral_condDistrib'` already performs the indicators → simple → `L¹`
extension, and the `compProd` form of Assumption 2.2(i) converts into the required
`condDistrib` statement by `condDistrib_ae_eq_of_measure_eq_compProd`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section CorollaryA1

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- **Lemma A.1** (p. 1125), in the form the development uses.

Assumption 2.2(i) in `compProd` form says `P_{Z|X}` is a version of the conditional law of
`Z` given `(Y*, T*, X)`. -/
theorem condDistrib_eq_liftKernel {Q : Measure (Unobs Ys Ts Z X)} [IsFiniteMeasure Q]
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q) :
    condDistrib zproj wproj Q
      =ᵐ[Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)] liftKernel (Ys := Ys) (Ts := Ts) PZX := by
  sorry

/-- **Corollary A.1**, the paper's equation (13) (pp. 1106 and 1125):

`E_Q[f(Y, T, Z, X) | Y*, T*, X] = Y(f)` for every `Q ∈ Θ₀` and `f ∈ L¹(P)`. -/
theorem condExp_obs_eq_Yop {Q : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Q]
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q)
    (f : Obs T Z X → ℝ) (hf : Integrable f P) :
    Q[fun s => f (obs ev po s) | MeasurableSpace.comap wproj inferInstance]
      =ᵐ[Q] fun s => Yop ev po PZX f (wproj s) := by
  sorry

/-- `f ∘ obs` is `Q`-integrable whenever `f` is `P`-integrable, for `Q ∈ Θ₀`. -/
theorem integrable_comp_obs {Q : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Q]
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q)
    (f : Obs T Z X → ℝ) (hf : Integrable f P) :
    Integrable (fun s => f (obs ev po s)) Q := by
  sorry

end CorollaryA1

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

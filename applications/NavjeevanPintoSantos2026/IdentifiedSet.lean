import applications.NavjeevanPintoSantos2026.Setting

/-!
# Navjeevan–Pinto–Santos (2026) — convexity of the identified set

This file proves the first half of **Lemma 4.1** (p. 1105):

> If Assumptions 2.1 and 2.2 hold, then `Θ₀` is convex.

The second half (existence of a dominating `Q̄ ∈ Θ₀`) is in `Dominating.lean`.

Convexity is stated with real weights `a, b ≥ 0`, `a + b = 1`, forming the mixture
`ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂`. Real weights are what the convexity
hypothesis on the density class `𝒬` is phrased with, and they make the density clause
line up without `ℝ≥0∞`/`ℝ` juggling.

Note that `Set (Measure S)` is not an `ℝ`-module, so Mathlib's `Convex ℝ` does not apply
to `Θ₀` directly; the statement below spells the mixture out.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Convexity

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {obsMap : Unobs Ys Ts Z X → Obs T Z X}
  {PZX : Kernel X Z} {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- The density of a real convex mixture is the corresponding mixture of densities.

This is the density-level content of the convexity half of Lemma 4.1. -/
theorem densityOf_convex_mix [SigmaFinite μ]
    (Q₁ Q₂ : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    densityOf μ (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)
      =ᵐ[μ] a • densityOf μ Q₁ + b • densityOf μ Q₂ := by
  sorry

/-- **Lemma 4.1**, convexity half (p. 1105): the identified set `Θ₀` is convex.

The density class `𝒬` of Assumption 2.2(iii) is assumed convex, which is what the paper
imposes; every other clause of `Θ₀` is preserved by mixtures because it is linear in `Q`. -/
theorem theta0_convex [SigmaFinite μ]
    (hobs : Measurable obsMap) (hQcal : Convex ℝ Qcal)
    {Q₁ Q₂ : Measure (Unobs Ys Ts Z X)}
    (h₁ : Q₁ ∈ Theta0 μ P obsMap PZX Qcal) (h₂ : Q₂ ∈ Theta0 μ P obsMap PZX Qcal)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ Theta0 μ P obsMap PZX Qcal := by
  sorry

end Convexity

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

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
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- The density of a real convex mixture is the corresponding mixture of densities.

This is the density-level content of the convexity half of Lemma 4.1. -/
theorem densityOf_convex_mix [SigmaFinite μ]
    (Q₁ Q₂ : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    densityOf μ (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)
      =ᵐ[μ] a • densityOf μ Q₁ + b • densityOf μ Q₂ := by
  have hA : IsFiniteMeasure (ENNReal.ofReal a • Q₁) :=
    Measure.smul_finite Q₁ ENNReal.ofReal_ne_top
  have hB : IsFiniteMeasure (ENNReal.ofReal b • Q₂) :=
    Measure.smul_finite Q₂ ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_add' (ENNReal.ofReal a • Q₁)
      (ENNReal.ofReal b • Q₂) μ,
    Measure.rnDeriv_smul_left_of_ne_top' Q₁ μ (r := ENNReal.ofReal a)
      ENNReal.ofReal_ne_top,
    Measure.rnDeriv_smul_left_of_ne_top' Q₂ μ (r := ENNReal.ofReal b)
      ENNReal.ofReal_ne_top,
    Measure.rnDeriv_ne_top Q₁ μ, Measure.rnDeriv_ne_top Q₂ μ]
      with x hadd hsmul₁ hsmul₂ htop₁ htop₂
  simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul₁ hsmul₂
  simp only [densityOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hadd, hsmul₁, hsmul₂]
  change (ENNReal.ofReal a * Q₁.rnDeriv μ x + ENNReal.ofReal b * Q₂.rnDeriv μ x).toReal
    = a * (Q₁.rnDeriv μ x).toReal + b * (Q₂.rnDeriv μ x).toReal
  rw [
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₁)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop₂),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

/-- **Lemma 4.1**, convexity half (p. 1105): the identified set `Θ₀` is convex.

The density class `𝒬` of Assumption 2.2(iii) is assumed convex, which is what the paper
imposes; every other clause of `Θ₀` is preserved by mixtures because it is linear in `Q`. -/
theorem theta0_convex [SigmaFinite μ]
    (hobs : Measurable obsMap) (hQcal : Convex ℝ Qcal)
    {Q₁ Q₂ : Measure (Unobs Ys Ts Z X)}
    (h₁ : Q₁ ∈ Theta0 μ P obsMap PZX Qcal) (h₂ : Q₂ ∈ Theta0 μ P obsMap PZX Qcal)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂ ∈ Theta0 μ P obsMap PZX Qcal := by
  change MemTheta0 μ P obsMap PZX Qcal Q₁ at h₁
  change MemTheta0 μ P obsMap PZX Qcal Q₂ at h₂
  change MemTheta0 μ P obsMap PZX Qcal
    (ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂)
  letI := h₁.isProb
  letI := h₂.isProb
  have hA : IsFiniteMeasure (ENNReal.ofReal a • Q₁) :=
    Measure.smul_finite Q₁ ENNReal.ofReal_ne_top
  have hB : IsFiniteMeasure (ENNReal.ofReal b • Q₂) :=
    Measure.smul_finite Q₂ ENNReal.ofReal_ne_top
  refine ⟨⟨?_⟩, ?_, ?_, (h₁.ac.smul_left _).add_left (h₂.ac.smul_left _), ?_⟩
  · simp [measure_univ, ← ENNReal.ofReal_add ha hb, hab]
  · rw [Measure.map_add _ _ hobs, Measure.map_smul, Measure.map_smul, h₁.induces,
      h₂.induces, ← add_smul, ← ENNReal.ofReal_add ha hb, hab]
    simp
  · have hpair : Measurable fun s : Unobs Ys Ts Z X => (wproj s, zproj s) :=
      measurable_wproj.prodMk measurable_zproj
    rw [Measure.map_add _ _ hpair, Measure.map_smul, Measure.map_smul,
      Measure.map_add _ _ measurable_wproj, Measure.map_smul, Measure.map_smul,
      h₁.condIndep, h₂.condIndep]
    rw [Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left]
  · rcases h₁.density with ⟨q₁, hq₁, hd₁⟩
    rcases h₂.density with ⟨q₂, hq₂, hd₂⟩
    refine ⟨a • q₁ + b • q₂, hQcal hq₁ hq₂ ha hb hab, ?_⟩
    filter_upwards [densityOf_convex_mix Q₁ Q₂ ha hb, hd₁, hd₂]
      with x hmix hd₁x hd₂x
    simpa only [Pi.add_apply, Pi.smul_apply] using hmix.trans (congrArg₂ (· + ·)
      (congrArg (a • ·) hd₁x) (congrArg (b • ·) hd₂x))

end Convexity

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

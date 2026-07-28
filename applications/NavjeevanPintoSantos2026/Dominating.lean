import applications.NavjeevanPintoSantos2026.IdentifiedSet

/-!
# Lemma 4.1, dominating half

Navjeevan–Pinto–Santos (2026), p. 1105:

> If Assumptions 2.1 and 2.2 hold, then … there is a `Q̄ ∈ Θ₀` such that all `Q ∈ Θ₀` are
> absolutely continuous with respect to `Q̄`.

## How the Banach-space step is handled

The paper's proof (pp. 1118–1120) runs the construction inside the Banach space `𝐐` of
Assumption 2.2(iii): equations (47)–(48) build `f_n = ∑_{i≤n} λ_{in} dQ_i/dμ`, show it is
Cauchy in `‖·‖_𝐐`, and use completeness of `𝐐` together with closedness of `𝒬` to obtain a
limit `q₀ ∈ 𝒬`.

We do not model `𝐐`. Instead we take as hypotheses exactly what that argument *delivers*:

* `CountablyConvex Qcal` — `𝒬` is closed under countable convex combinations. This is
  precisely the conclusion of (48)–(49): a convex combination of elements of `𝒬` stays in
  `𝒬`, and the `‖·‖_𝐐`-limit of such combinations stays in `𝒬` because `𝒬` is closed and
  `𝐐` complete.
* `HasDenseCountableSubfamily` — the density set `D₀ = {dQ/dμ : Q ∈ Θ₀}` has a countable
  `L¹(μ)`-dense subfamily drawn from `Θ₀`. This is the separability step of (47), which the
  paper obtains from Assumption 2.2(ii) via Aliprantis–Border 13.14 and Corollary 3.5.

Both are stated with the `L¹` norm written out as `∫ |f - g| ∂μ`, so no normed-space
structure on `Qcal` is needed. This keeps `MemTheta0` — and therefore every result already
proved against it — unchanged.

## The construction

Rather than build the limiting density and then form a measure, we form the countable
mixture of measures directly:

```
Q̄ = ∑ᵢ 2^{-(i+1)} • Qᵢ
```

Because every `Qᵢ` is a probability measure, the paper's normalisation `λ_{in} =
2^{-i} / max{1, ‖dQ_i/dμ‖_𝐐}` of (47) reduces to `2^{-i}`: the densities all have `L¹` norm
one. Working with the mixture measure rather than the mixture density also avoids needing a
Radon–Nikodym derivative of a countable sum, which Mathlib does not provide.

Domination (equation (53)) is then: if `Q(A) > 0`, pick `k` with
`∫ |dQ/dμ - dQ_k/dμ| ∂μ < Q(A)/2`; then `Q_k(A) > Q(A)/2 > 0`, so `Q̄(A) ≥ 2^{-(k+1)} Q_k(A) > 0`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Dominating

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {obsMap : Unobs Ys Ts Z X → Obs T Z X}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- **Equation (53)** (p. 1120), the domination mechanism in its simplest form.

A measure with an almost-everywhere strictly positive density with respect to `μ` dominates
every measure that is itself absolutely continuous with respect to `μ`. -/
theorem absolutelyContinuous_withDensity_of_ae_pos
    {q₀ : Unobs Ys Ts Z X → ℝ≥0∞} (hq₀ : AEMeasurable q₀ μ) (hpos : ∀ᵐ s ∂μ, q₀ s ≠ 0)
    {Q : Measure (Unobs Ys Ts Z X)} (hQ : Q ≪ μ) :
    Q ≪ μ.withDensity q₀ :=
  hQ.trans (withDensity_absolutelyContinuous' hq₀ hpos)

/-- `𝒬` is closed under countable convex combinations.

This is what Assumption 2.2(iii) delivers through equations (48)–(49): convexity gives the
finite combinations, and closedness of `𝒬` in the complete space `𝐐` gives the limit. -/
def CountablyConvex (Qcal : Set (Unobs Ys Ts Z X → ℝ)) : Prop :=
  ∀ (q : ℕ → Unobs Ys Ts Z X → ℝ) (w : ℕ → ℝ), (∀ i, q i ∈ Qcal) → (∀ i, 0 ≤ w i) →
    HasSum w 1 → (fun s => ∑' i, w i * q i s) ∈ Qcal

/-- The density set `D₀ = {dQ/dμ : Q ∈ Θ₀}` admits a countable `L¹(μ)`-dense subfamily drawn
from `Θ₀` itself.

This is the separability step of equation (47), which the paper derives from Assumption
2.2(ii). The `L¹` distance is written out as an integral so that no normed-space structure
on the density class is required. -/
def HasDenseCountableSubfamily
    (μ : Measure (Unobs Ys Ts Z X)) (Theta : Set (Measure (Unobs Ys Ts Z X))) : Prop :=
  ∃ Qs : ℕ → Measure (Unobs Ys Ts Z X), (∀ i, Qs i ∈ Theta) ∧
    ∀ Q ∈ Theta, ∀ ε : ℝ, 0 < ε →
      ∃ i, ∫ s, |densityOf μ Q s - densityOf μ (Qs i) s| ∂μ < ε

/-- The weights `2^{-(i+1)}` of equation (47). Because every `Qᵢ` is a probability measure,
the paper's normalisation by `max{1, ‖dQ_i/dμ‖_𝐐}` is unnecessary. -/
noncomputable def mixtureWeight (i : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (i + 1)

/-- The countable mixture `Q̄ = ∑ᵢ 2^{-(i+1)} • Qᵢ` of equation (47). -/
noncomputable def mixtureMeasure (Qs : ℕ → Measure (Unobs Ys Ts Z X)) :
    Measure (Unobs Ys Ts Z X) :=
  Measure.sum fun i => mixtureWeight i • Qs i

theorem mixtureWeight_pos (i : ℕ) : 0 < mixtureWeight i := by
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _

theorem mixtureWeight_ne_top (i : ℕ) : mixtureWeight i ≠ ⊤ := by
  exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)

theorem tsum_mixtureWeight : ∑' i, mixtureWeight i = 1 := by
  simp only [mixtureWeight, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Each component of the mixture is dominated by the mixture. -/
theorem le_mixtureMeasure (Qs : ℕ → Measure (Unobs Ys Ts Z X)) (i : ℕ)
    (A : Set (Unobs Ys Ts Z X)) :
    mixtureWeight i * Qs i A ≤ mixtureMeasure Qs A := by
  simpa only [mixtureMeasure, Measure.smul_apply, smul_eq_mul] using
    Measure.le_sum (fun j => mixtureWeight j • Qs j) i A

/-- The mixture of probability measures is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure (Qs : ℕ → Measure (Unobs Ys Ts Z X))
    (hQs : ∀ i, IsProbabilityMeasure (Qs i)) :
    IsProbabilityMeasure (mixtureMeasure Qs) := by
  rw [isProbabilityMeasure_iff, mixtureMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_mixtureWeight]

/-- The mixture induces the same law of observables as its components. -/
theorem mixtureMeasure_map (Qs : ℕ → Measure (Unobs Ys Ts Z X))
    (hQs : ∀ i, IsProbabilityMeasure (Qs i)) (hobs : Measurable obsMap)
    (hmap : ∀ i, (Qs i).map obsMap = P) :
    (mixtureMeasure Qs).map obsMap = P := by
  ext A hA
  rw [Measure.map_apply hobs hA, mixtureMeasure, Measure.sum_apply _ (hobs hA)]
  simp_rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply hobs hA, hmap]
  rw [ENNReal.tsum_mul_right, tsum_mixtureWeight, one_mul]

/-- The mixture is absolutely continuous with respect to `μ`. -/
theorem mixtureMeasure_ac (Qs : ℕ → Measure (Unobs Ys Ts Z X)) (hac : ∀ i, Qs i ≪ μ) :
    mixtureMeasure Qs ≪ μ := by
  exact Measure.absolutelyContinuous_sum_left fun i => (hac i).smul_left (mixtureWeight i)

/-- The conditional independence clause passes to the mixture, since both sides of the
`compProd` identity are countably additive in `Q`. -/
theorem mixtureMeasure_condIndep (Qs : ℕ → Measure (Unobs Ys Ts Z X))
    (hQs : ∀ i, IsProbabilityMeasure (Qs i))
    (hci : ∀ i, (Qs i).map (fun s => (wproj s, zproj s))
      = ((Qs i).map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) :
    (mixtureMeasure Qs).map (fun s => (wproj s, zproj s))
      = ((mixtureMeasure Qs).map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
        ⊗ₘ liftKernel PZX := by
  letI : ∀ i, IsProbabilityMeasure (Qs i) := hQs
  have hpair : Measurable (fun s : Unobs Ys Ts Z X => (wproj s, zproj s)) :=
    measurable_wproj.prodMk measurable_zproj
  rw [mixtureMeasure, Measure.map_sum hpair.aemeasurable,
    Measure.map_sum measurable_wproj.aemeasurable]
  simp_rw [Measure.map_smul]
  rw [Measure.compProd_sum_left]
  congr 1
  funext i
  rw [Measure.compProd_smul_left, hci i]

/-- **Equation (53)** (p. 1120): the mixture dominates every element of `Θ₀` whose density is
`L¹`-approximated by the subfamily.

If `Q(A) > 0`, choose `k` with `∫ |dQ/dμ - dQ_k/dμ| ∂μ < Q(A)/2`. Then `Q_k(A) > Q(A)/2 > 0`,
and `Q̄(A) ≥ 2^{-(k+1)} Q_k(A) > 0`. -/
theorem absolutelyContinuous_mixtureMeasure [SigmaFinite μ]
    (Qs : ℕ → Measure (Unobs Ys Ts Z X)) (hQs : ∀ i, IsProbabilityMeasure (Qs i))
    (hacs : ∀ i, Qs i ≪ μ)
    {Q : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Q] (hQac : Q ≪ μ)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ i, ∫ s, |densityOf μ Q s - densityOf μ (Qs i) s| ∂μ < ε) :
    Q ≪ mixtureMeasure Qs := by
  letI : ∀ i, IsProbabilityMeasure (Qs i) := hQs
  refine Measure.AbsolutelyContinuous.mk fun A _ hbarA => ?_
  have hQsA (i : ℕ) : Qs i A = 0 := by
    have hle := le_mixtureMeasure Qs i A
    rw [hbarA] at hle
    have hmul : mixtureWeight i * Qs i A = 0 := bot_unique hle
    exact (mul_eq_zero.mp hmul).resolve_left (mixtureWeight_pos i).ne'
  by_contra hQA
  have hQApos : 0 < (Q A).toReal := ENNReal.toReal_pos hQA (measure_ne_top Q A)
  obtain ⟨k, hk⟩ := happrox ((Q A).toReal / 2) (half_pos hQApos)
  have hQint : Integrable (densityOf μ Q) μ := Measure.integrable_toReal_rnDeriv
  have hkint : Integrable (densityOf μ (Qs k)) μ := Measure.integrable_toReal_rnDeriv
  have hQset : ∫ s in A, densityOf μ Q s ∂μ = (Q A).toReal := by
    simpa only [densityOf, Measure.real_def] using
      Measure.setIntegral_toReal_rnDeriv hQac A
  have hkset : ∫ s in A, densityOf μ (Qs k) s ∂μ = (Qs k A).toReal := by
    simpa only [densityOf, Measure.real_def] using
      Measure.setIntegral_toReal_rnDeriv (hacs k) A
  have hbound :
      (Q A).toReal ≤ ∫ s, |densityOf μ Q s - densityOf μ (Qs k) s| ∂μ := by
    calc
      (Q A).toReal = |(Q A).toReal - (Qs k A).toReal| := by
        simp only [hQsA k, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = |∫ s in A, densityOf μ Q s ∂μ -
          ∫ s in A, densityOf μ (Qs k) s ∂μ| := by rw [hQset, hkset]
      _ = |∫ s in A, densityOf μ Q s - densityOf μ (Qs k) s ∂μ| := by
        rw [integral_sub hQint.integrableOn hkint.integrableOn]
      _ ≤ ∫ s in A, |densityOf μ Q s - densityOf μ (Qs k) s| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ s, |densityOf μ Q s - densityOf μ (Qs k) s| ∂μ :=
        setIntegral_le_integral (hQint.sub hkint).abs
          (ae_of_all μ fun _ => abs_nonneg _)
  linarith [hbound.trans_lt hk]

/-- **Lemma 4.1**, dominating half (p. 1105): the identified set has a dominating element. -/
theorem exists_dominating_mem_theta0 [SigmaFinite μ]
    (hobs : Measurable obsMap) (hcc : CountablyConvex Qcal)
    (hsep : HasDenseCountableSubfamily μ (Theta0 μ P obsMap PZX Qcal)) :
    ∃ Qbar ∈ Theta0 μ P obsMap PZX Qcal,
      ∀ Q ∈ Theta0 μ P obsMap PZX Qcal, Q ≪ Qbar := by
  classical
  obtain ⟨Qs, hQs_mem, hdense⟩ := hsep
  letI : ∀ i, IsProbabilityMeasure (Qs i) := fun i => (hQs_mem i).isProb
  choose q hq_mem hq_ae using fun i => (hQs_mem i).density
  have hweight_sum : HasSum (fun i => (mixtureWeight i).toReal) 1 := by
    have htop : (∑' i, mixtureWeight i) ≠ ⊤ := by
      rw [tsum_mixtureWeight]
      exact ENNReal.one_ne_top
    have hsum := ENNReal.hasSum_toReal htop
    simpa only [← ENNReal.tsum_toReal_eq (fun i => mixtureWeight_ne_top i),
      tsum_mixtureWeight, ENNReal.toReal_one] using hsum
  have hweight_nonneg : ∀ i, 0 ≤ (mixtureWeight i).toReal :=
    fun _ => ENNReal.toReal_nonneg
  let qbar : Unobs Ys Ts Z X → ℝ :=
    fun s => ∑' i, (mixtureWeight i).toReal * q i s
  have hqbar_mem : qbar ∈ Qcal := hcc q (fun i => (mixtureWeight i).toReal) hq_mem
    hweight_nonneg hweight_sum
  let f : ℕ → Unobs Ys Ts Z X → ℝ≥0∞ :=
    fun i s => mixtureWeight i * (Qs i).rnDeriv μ s
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    measurable_const.mul (Measure.measurable_rnDeriv (Qs i) μ)
  have hmixture_density : mixtureMeasure Qs = μ.withDensity (fun s => ∑' i, f i s) := by
    symm
    rw [show (fun s => ∑' i, f i s) = ∑' i, f i by
      funext s
      exact ENNReal.tsum_apply.symm]
    rw [withDensity_tsum hf_meas]
    unfold mixtureMeasure
    congr 1
    funext i
    calc
      μ.withDensity (f i) = mixtureWeight i • μ.withDensity ((Qs i).rnDeriv μ) := by
        simpa only [f, Pi.smul_apply, smul_eq_mul] using
          withDensity_smul (μ := μ) (mixtureWeight i)
            (Measure.measurable_rnDeriv (Qs i) μ)
      _ = mixtureWeight i • Qs i := by
        rw [Measure.withDensity_rnDeriv_eq _ _ (hQs_mem i).ac]
  have hf_tsum_meas : Measurable (fun s => ∑' i, f i s) :=
    Measurable.ennreal_tsum hf_meas
  have hrn : (mixtureMeasure Qs).rnDeriv μ =ᵐ[μ] fun s => ∑' i, f i s := by
    rw [hmixture_density]
    exact Measure.rnDeriv_withDensity μ hf_tsum_meas
  have hfinite : ∀ᵐ s ∂μ, ∀ i, (Qs i).rnDeriv μ s ≠ ⊤ :=
    ae_all_iff.2 fun i => Measure.rnDeriv_ne_top (Qs i) μ
  have hdensity : densityOf μ (mixtureMeasure Qs) =ᵐ[μ]
      fun s => ∑' i, (mixtureWeight i).toReal * densityOf μ (Qs i) s := by
    filter_upwards [hrn, hfinite] with s hs hfin
    simp only [densityOf, hs]
    rw [ENNReal.tsum_toReal_eq fun i =>
      ENNReal.mul_ne_top (mixtureWeight_ne_top i) (hfin i)]
    simp only [ENNReal.toReal_mul]
  have hq_ae_all : ∀ᵐ s ∂μ, ∀ i, densityOf μ (Qs i) s = q i s :=
    ae_all_iff.2 hq_ae
  have hdensity_qbar : densityOf μ (mixtureMeasure Qs) =ᵐ[μ] qbar := by
    filter_upwards [hdensity, hq_ae_all] with s hs hall
    rw [hs]
    exact tsum_congr fun i => congrArg ((mixtureWeight i).toReal * ·) (hall i)
  refine ⟨mixtureMeasure Qs, ?_, ?_⟩
  · exact
      { isProb := isProbabilityMeasure_mixtureMeasure Qs fun i => (hQs_mem i).isProb
        induces := mixtureMeasure_map Qs (fun i => (hQs_mem i).isProb) hobs
          fun i => (hQs_mem i).induces
        condIndep := mixtureMeasure_condIndep Qs (fun i => (hQs_mem i).isProb)
          fun i => (hQs_mem i).condIndep
        ac := mixtureMeasure_ac Qs fun i => (hQs_mem i).ac
        density := ⟨qbar, hqbar_mem, hdensity_qbar⟩ }
  · intro Q hQ
    letI : IsProbabilityMeasure Q := hQ.isProb
    exact absolutelyContinuous_mixtureMeasure Qs (fun i => (hQs_mem i).isProb)
      (fun i => (hQs_mem i).ac) hQ.ac (hdense Q hQ)

end Dominating

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

import applications.NavjeevanPintoSantos2026.Banach
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lemma 4.1: a dominating law in the identified set

This module proves the dominating half of Lemma 4.1 in
Navjeevan--Pinto--Santos (2026), pp. 1118--1120.

The construction follows the paper's Banach-space proof rather than assuming
its conclusions:

* separability of the probability measure `μ` makes `L¹(μ)` separable and
  supplies a countable density subfamily drawn from `Theta0`;
* `paperWeight` is the limiting equation-(47) weight: its tail is normalized
  by `max 1 ‖qᵢ‖`, while index zero receives the residual mass;
* summability in the complete Banach density space and closed convexity of
  `model.admissible` put the mixture density back in the admissible class;
* the `L¹`-dense family gives the absolute-continuity conclusion in equation
  (53).

The principal result is `exists_dominating_mem_theta0`.  The weight and
mixture declarations are exposed because they directly record equations
(47)--(53); proof-only density-identification machinery remains private.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Dominating

variable {T Z X Ys Ts QSpace : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace] [CompleteSpace QSpace]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {obsMap : Unobs Ys Ts Z X → Obs T Z X}
  {PZX : Kernel X Z} [IsMarkovKernel PZX]
  {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

local notation "U" => Unobs Ys Ts Z X

/-- The geometric numerator `2⁻⁽ⁿ⁺²⁾` in the paper's normalized tail weights. -/
noncomputable def paperBudget (n : ℕ) : ℝ :=
  (1 : ℝ) / 2 / 2 / 2 ^ n

/-- The normalized tail weights in equation (47), with `q (n + 1)` representing
`dQ_{n+2}/dμ` in the Banach density space. -/
noncomputable def paperTailWeight (q : ℕ → QSpace) (n : ℕ) : ℝ :=
  paperBudget n / max 1 ‖q (n + 1)‖

/-- The limiting equation-(47) weights.  Index zero is the residual anchor weight. -/
noncomputable def paperWeight (q : ℕ → QSpace) : ℕ → ℝ
  | 0 => 1 - ∑' n, paperTailWeight q n
  | n + 1 => paperTailWeight q n

private theorem paperBudget_pos (n : ℕ) : 0 < paperBudget n := by
  unfold paperBudget
  positivity

private theorem paperBudget_summable : Summable paperBudget := by
  simpa only [paperBudget] using summable_geometric_two' ((1 : ℝ) / 2)

private theorem paperBudget_tsum : ∑' n, paperBudget n = (1 : ℝ) / 2 := by
  simpa only [paperBudget] using tsum_geometric_two' ((1 : ℝ) / 2)

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- Every normalized tail weight in equation (47) is strictly positive. -/
theorem paperTailWeight_pos (q : ℕ → QSpace) (n : ℕ) :
    0 < paperTailWeight q n := by
  unfold paperTailWeight
  exact div_pos (paperBudget_pos n)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperTailWeight_le_budget (q : ℕ → QSpace) (n : ℕ) :
    paperTailWeight q n ≤ paperBudget n := by
  unfold paperTailWeight
  exact div_le_self (paperBudget_pos n).le (le_max_left _ _)

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperTailWeight_summable (q : ℕ → QSpace) :
    Summable (paperTailWeight q) :=
  Summable.of_nonneg_of_le
    (fun n => (paperTailWeight_pos q n).le)
    (paperTailWeight_le_budget q) paperBudget_summable

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperTailWeight_tsum_le_half (q : ℕ → QSpace) :
    ∑' n, paperTailWeight q n ≤ (1 : ℝ) / 2 := by
  rw [← paperBudget_tsum]
  exact (paperTailWeight_summable q).tsum_le_tsum
    (paperTailWeight_le_budget q) paperBudget_summable

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- Every limiting equation-(47) weight, including the anchor weight, is positive. -/
theorem paperWeight_pos (q : ℕ → QSpace) (n : ℕ) :
    0 < paperWeight q n := by
  cases n with
  | zero =>
      rw [paperWeight]
      linarith [paperTailWeight_tsum_le_half q]
  | succ n =>
      exact paperTailWeight_pos q n

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- Nonnegative form of `paperWeight_pos`. -/
theorem paperWeight_nonneg (q : ℕ → QSpace) (n : ℕ) :
    0 ≤ paperWeight q n :=
  (paperWeight_pos q n).le

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- The limiting equation-(47) weights sum to one. -/
theorem paperWeight_hasSum (q : ℕ → QSpace) :
    HasSum (paperWeight q) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  convert (paperTailWeight_summable q).hasSum using 1
  simp only [Finset.sum_range_one, paperWeight]
  ring

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperTailWeight_norm_le_budget (q : ℕ → QSpace) (n : ℕ) :
    paperTailWeight q n * ‖q (n + 1)‖ ≤ paperBudget n := by
  unfold paperTailWeight
  have hmaxpos : 0 < max 1 ‖q (n + 1)‖ :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hmaxpos).2
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (paperBudget_pos n).le)

/-- Banach-norm normalization makes the weighted density series summable. -/
theorem paperWeight_smul_summable (q : ℕ → QSpace) :
    Summable (fun i => paperWeight q i • q i) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm_bounded paperBudget_summable
  intro n
  simp only [paperWeight]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (paperTailWeight_pos q n)]
  exact paperTailWeight_norm_le_budget q n

private noncomputable def paperWeightMeasure (q : ℕ → QSpace) : Measure ℕ :=
  Measure.sum fun i => ENNReal.ofReal (paperWeight q i) • Measure.dirac i

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperWeightMeasure_isProbability (q : ℕ → QSpace) :
    IsProbabilityMeasure (paperWeightMeasure q) := by
  rw [isProbabilityMeasure_iff, paperWeightMeasure,
    Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (paperWeight_nonneg q) (paperWeight_hasSum q).summable]
  rw [(paperWeight_hasSum q).tsum_eq, ENNReal.ofReal_one]

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem paperWeight_mul_norm_summable (q : ℕ → QSpace) :
    Summable (fun i => paperWeight q i * ‖q i‖) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (paperWeight_nonneg q (n + 1)) (norm_nonneg _))
    (fun n => ?_) paperBudget_summable
  simpa only [paperWeight] using paperTailWeight_norm_le_budget q n

/-- A closed convex set contains the barycenter formed with `paperWeight`. -/
theorem paperWeight_barycenter_mem
    {C : Set QSpace} (hconv : Convex ℝ C) (hclosed : IsClosed C)
    (q : ℕ → QSpace) (hq : ∀ i, q i ∈ C) :
    (∑' i, paperWeight q i • q i) ∈ C := by
  let ν : Measure ℕ := paperWeightMeasure q
  letI : IsProbabilityMeasure ν := paperWeightMeasure_isProbability q
  have hnorm : Summable (fun i => paperWeight q i * ‖q i‖) :=
    paperWeight_mul_norm_summable q
  have hnorm' :
      Summable (fun i =>
        (ENNReal.ofReal (paperWeight q i)).toReal * ‖q i‖) := by
    simpa only [ENNReal.toReal_ofReal (paperWeight_nonneg q _)] using hnorm
  have hint : Integrable q ν := by
    apply integrable_sum_dirac
    · exact fun _ => ENNReal.ofReal_ne_top
    · exact hnorm'
  have hvalue :
      (∫ i, q i ∂ν) = ∑' i, paperWeight q i • q i := by
    simpa only [ν, paperWeightMeasure,
      ENNReal.toReal_ofReal (paperWeight_nonneg q _)] using
        (integral_sum_dirac_eq_tsum
          (f := q) (x := fun i : ℕ => i)
          (c := fun i => ENNReal.ofReal (paperWeight q i))
          (fun _ => ENNReal.ofReal_ne_top) hnorm')
  rw [← hvalue]
  exact hconv.integral_mem hclosed (ae_of_all ν hq) hint

/-- The countable mixture with the limiting equation-(47) weights. -/
noncomputable def mixtureMeasure (q : ℕ → QSpace) (Qs : ℕ → Measure U) :
    Measure U :=
  Measure.sum fun i => ENNReal.ofReal (paperWeight q i) • Qs i

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
private theorem tsum_ofReal_paperWeight (q : ℕ → QSpace) :
    ∑' i, ENNReal.ofReal (paperWeight q i) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (paperWeight_nonneg q)
    (paperWeight_hasSum q).summable, (paperWeight_hasSum q).tsum_eq]
  simp

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- Each positively weighted component is bounded by the full mixture. -/
theorem le_mixtureMeasure (q : ℕ → QSpace) (Qs : ℕ → Measure U) (i : ℕ)
    (A : Set U) :
    ENNReal.ofReal (paperWeight q i) * Qs i A ≤ mixtureMeasure q Qs A := by
  simpa only [mixtureMeasure, Measure.smul_apply, smul_eq_mul] using
    Measure.le_sum (fun j => ENNReal.ofReal (paperWeight q j) • Qs j) i A

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- A mixture with the equation-(47) weights is a probability measure. -/
theorem isProbabilityMeasure_mixtureMeasure
    (q : ℕ → QSpace) (Qs : ℕ → Measure U)
    (hQs : ∀ i, IsProbabilityMeasure (Qs i)) :
    IsProbabilityMeasure (mixtureMeasure q Qs) := by
  rw [isProbabilityMeasure_iff, mixtureMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    tsum_ofReal_paperWeight]

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- A mixture induces the same observable law when all its components do. -/
theorem mixtureMeasure_map
    (q : ℕ → QSpace) (Qs : ℕ → Measure U)
    (hobs : Measurable obsMap)
    (hmap : ∀ i, (Qs i).map obsMap = P) :
    (mixtureMeasure q Qs).map obsMap = P := by
  ext A hA
  rw [Measure.map_apply hobs hA, mixtureMeasure, Measure.sum_apply _ (hobs hA)]
  simp_rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply hobs hA, hmap]
  rw [ENNReal.tsum_mul_right, tsum_ofReal_paperWeight, one_mul]

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- Absolute continuity with respect to `μ` is preserved by the mixture. -/
theorem mixtureMeasure_ac
    (q : ℕ → QSpace) (Qs : ℕ → Measure U) (hac : ∀ i, Qs i ≪ μ) :
    mixtureMeasure q Qs ≪ μ := by
  exact Measure.absolutelyContinuous_sum_left fun i =>
    (hac i).smul_left (ENNReal.ofReal (paperWeight q i))

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- The conditional-independence disintegration identity is preserved by the mixture. -/
theorem mixtureMeasure_condIndep
    (q : ℕ → QSpace) (Qs : ℕ → Measure U)
    (hQs : ∀ i, IsProbabilityMeasure (Qs i))
    (hci : ∀ i, (Qs i).map (fun s => (wproj s, zproj s))
      = ((Qs i).map (wproj : U → Ys × Ts × X)) ⊗ₘ liftKernel PZX) :
    (mixtureMeasure q Qs).map (fun s => (wproj s, zproj s))
      = ((mixtureMeasure q Qs).map (wproj : U → Ys × Ts × X))
        ⊗ₘ liftKernel PZX := by
  letI : ∀ i, IsProbabilityMeasure (Qs i) := hQs
  have hpair : Measurable (fun s : U => (wproj s, zproj s)) :=
    measurable_wproj.prodMk measurable_zproj
  rw [mixtureMeasure, Measure.map_sum hpair.aemeasurable,
    Measure.map_sum measurable_wproj.aemeasurable]
  simp_rw [Measure.map_smul]
  rw [Measure.compProd_sum_left]
  congr 1
  funext i
  rw [Measure.compProd_smul_left, hci i]

omit [NormedSpace ℝ QSpace] [CompleteSpace QSpace] in
/-- The equation-(53) argument: an `L¹(μ)`-dense component family is dominated by
its strictly positive normalized mixture. -/
theorem absolutelyContinuous_mixtureMeasure [SigmaFinite μ]
    (q : ℕ → QSpace) (Qs : ℕ → Measure U)
    (hQs : ∀ i, IsProbabilityMeasure (Qs i))
    (hacs : ∀ i, Qs i ≪ μ)
    {Q : Measure U} [IsProbabilityMeasure Q] (hQac : Q ≪ μ)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ i, ∫ s, |densityOf μ Q s - densityOf μ (Qs i) s| ∂μ < ε) :
    Q ≪ mixtureMeasure q Qs := by
  letI : ∀ i, IsProbabilityMeasure (Qs i) := hQs
  refine Measure.AbsolutelyContinuous.mk fun A _ hbarA => ?_
  have hQsA (i : ℕ) : Qs i A = 0 := by
    have hle := le_mixtureMeasure q Qs i A
    rw [hbarA] at hle
    have hmul : ENNReal.ofReal (paperWeight q i) * Qs i A = 0 := bot_unique hle
    exact (mul_eq_zero.mp hmul).resolve_left
      (ENNReal.ofReal_pos.2 (paperWeight_pos q i)).ne'
  by_contra hQA
  have hQApos : 0 < (Q A).toReal := ENNReal.toReal_pos hQA (measure_ne_top Q A)
  obtain ⟨k, hk⟩ := happrox ((Q A).toReal / 2) (half_pos hQApos)
  have hQint : Integrable (densityOf μ Q) μ :=
    Measure.integrable_toReal_rnDeriv
  have hkint : Integrable (densityOf μ (Qs k)) μ :=
    Measure.integrable_toReal_rnDeriv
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
        simp only [hQsA k, ENNReal.toReal_zero, sub_zero,
          abs_of_nonneg ENNReal.toReal_nonneg]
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

omit [IsMarkovKernel PZX] in
/-- Separability of `μ` supplies the countable `L¹(μ)`-dense family used in equation
(47), with every element chosen from the identified set itself. -/
private theorem exists_dense_density_sequence [SigmaFinite μ] [IsSeparable μ]
    (hne : (Theta0 μ P obsMap PZX Qcal).Nonempty) :
    ∃ Qs : ℕ → Measure U,
      (∀ i, Qs i ∈ Theta0 μ P obsMap PZX Qcal) ∧
      ∀ Q ∈ Theta0 μ P obsMap PZX Qcal, ∀ ε : ℝ, 0 < ε →
        ∃ i, ∫ s, |densityOf μ Q s - densityOf μ (Qs i) s| ∂μ < ε := by
  classical
  let Theta := {Q : Measure U // Q ∈ Theta0 μ P obsMap PZX Qcal}
  let d : Theta → U →₁[μ] ℝ := fun Q => by
    letI : IsProbabilityMeasure Q.1 := Q.2.isProb
    exact densityL1 μ Q.1
  let D : Set (U →₁[μ] ℝ) := Set.range d
  let Q₀ : Theta := ⟨hne.choose, hne.choose_spec⟩
  let d₀ : D := ⟨d Q₀, Set.mem_range_self Q₀⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  letI : Nonempty D := ⟨d₀⟩
  let u : ℕ → D := TopologicalSpace.denseSeq D
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq D
  choose qseq hqseq using fun i => (u i).property
  refine ⟨fun i => (qseq i).1, fun i => (qseq i).2, ?_⟩
  intro Q hQ ε hε
  let Qsub : Theta := ⟨Q, hQ⟩
  let x : D := ⟨d Qsub, Set.mem_range_self Qsub⟩
  obtain ⟨i, hi⟩ := hu.exists_dist_lt x hε
  refine ⟨i, ?_⟩
  have hi' : dist (d Qsub) (d (qseq i)) < ε := by
    simpa only [x, dist_comm, hqseq i] using hi
  calc
    (∫ s, |densityOf μ Q s - densityOf μ (qseq i).1 s| ∂μ) =
        ∫ s, dist ((d Qsub) s) ((d (qseq i)) s) ∂μ := by
      apply integral_congr_ae
      letI : IsProbabilityMeasure Q := hQ.isProb
      letI : IsProbabilityMeasure (qseq i).1 := (qseq i).2.isProb
      have hQcoe : (d Qsub : U → ℝ) =ᵐ[μ] densityOf μ Q := by
        simpa only [d, densityL1] using
          (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := μ)).coeFn_toL1
      have hicoe : (d (qseq i) : U → ℝ) =ᵐ[μ]
          densityOf μ (qseq i).1 := by
        simpa only [d, densityL1] using
          (Measure.integrable_toReal_rnDeriv
            (μ := (qseq i).1) (ν := μ)).coeFn_toL1
      filter_upwards [hQcoe, hicoe] with s hQs his
      rw [hQs, his]
      exact (Real.dist_eq _ _).symm
    _ = dist (d Qsub) (d (qseq i)) :=
      (L1.dist_eq_integral_dist _ _).symm
    _ < ε := hi'

private noncomputable def setIntegralL1CLM (A : Set U) :
    (U →₁[μ] ℝ) →L[ℝ] ℝ :=
  (L1.integralCLM (α := U) (E := ℝ) (μ := μ.restrict A)).comp
    (LpToLpRestrictCLM U ℝ ℝ μ 1 A)

@[simp]
private theorem setIntegralL1CLM_apply (A : Set U) (f : U →₁[μ] ℝ) :
    setIntegralL1CLM A f = ∫ x in A, f x ∂μ := by
  rw [setIntegralL1CLM, ContinuousLinearMap.comp_apply]
  rw [← L1.integral_eq]
  rw [L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ A f)

private theorem setIntegral_densityL1 [SigmaFinite μ]
    (Q : Measure U) [IsFiniteMeasure Q] (hQac : Q ≪ μ)
    (A : Set U) :
    ∫ x in A, (densityL1 μ Q) x ∂μ = (Q A).toReal := by
  have hcoe :
      (densityL1 μ Q : U → ℝ) =ᵐ[μ] densityOf μ Q := by
    simpa only [densityL1] using
      (Measure.integrable_toReal_rnDeriv (μ := Q) (ν := μ)).coeFn_toL1
  calc
    (∫ x in A, (densityL1 μ Q) x ∂μ) =
        ∫ x in A, densityOf μ Q x ∂μ :=
      integral_congr_ae (ae_mono Measure.restrict_le_self hcoe)
    _ = (Q A).toReal := by
      simpa only [densityOf, Measure.real_def] using
        Measure.setIntegral_toReal_rnDeriv hQac A

omit [IsMarkovKernel PZX] in
/-- The Banach-space barycenter of the equation-(47) mixture is its
Radon--Nikodym density. -/
private theorem mixtureMeasure_density_rep [SigmaFinite μ]
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (Qs : ℕ → Measure U) [∀ i, IsProbabilityMeasure (Qs i)]
    (hQs : ∀ i, Qs i ∈ Theta0 μ P obsMap PZX Qcal)
    (q : ℕ → QSpace)
    (hqmem : ∀ i, q i ∈ model.admissible)
    (hqrep : ∀ i, densityL1 μ (Qs i) = model.toL1 (q i)) :
    let qbar := ∑' i, paperWeight q i • q i
    qbar ∈ model.admissible ∧
      densityOf μ (mixtureMeasure q Qs) =ᵐ[μ]
        fun x => model.toL1 qbar x := by
  letI : IsProbabilityMeasure (mixtureMeasure q Qs) :=
    isProbabilityMeasure_mixtureMeasure q Qs fun i => inferInstance
  let qbar : QSpace := ∑' i, paperWeight q i • q i
  let L : U →₁[μ] ℝ := model.toL1 qbar
  let g : U → ℝ≥0∞ := fun x => ENNReal.ofReal (L x)
  have hqsum : Summable (fun i => paperWeight q i • q i) :=
    paperWeight_smul_summable q
  have hqbar : qbar ∈ model.admissible :=
    paperWeight_barycenter_mem model.convex_admissible
      model.closed_admissible q hqmem
  have hdenssum :
      Summable (fun i => paperWeight q i • densityL1 μ (Qs i)) := by
    have hmapped := model.toL1.summable hqsum
    convert hmapped using 1
    funext i
    rw [map_smul, ← hqrep i]
  have hL :
      L = ∑' i, paperWeight q i • densityL1 μ (Qs i) := by
    change model.toL1 (∑' i, paperWeight q i • q i) =
      ∑' i, paperWeight q i • densityL1 μ (Qs i)
    rw [model.toL1.map_tsum hqsum]
    apply tsum_congr
    intro i
    rw [map_smul, ← hqrep i]
  have hset (A : Set U) :
      ∫ x in A, L x ∂μ =
        ∑' i, paperWeight q i * (Qs i A).toReal := by
    calc
      (∫ x in A, L x ∂μ) = setIntegralL1CLM A L :=
        (setIntegralL1CLM_apply A L).symm
      _ = setIntegralL1CLM A
          (∑' i, paperWeight q i • densityL1 μ (Qs i)) := by
        rw [← hL]
      _ = ∑' i,
          setIntegralL1CLM A
            (paperWeight q i • densityL1 μ (Qs i)) :=
        (setIntegralL1CLM A).map_tsum hdenssum
      _ = ∑' i, paperWeight q i * (Qs i A).toReal := by
        apply tsum_congr
        intro i
        rw [map_smul, smul_eq_mul, setIntegralL1CLM_apply,
          setIntegral_densityL1 (Qs i) (hQs i).ac A]
  have hLnonneg : 0 ≤ᵐ[μ] (L : U → ℝ) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (L1.integrable_coeFn L)
    intro A _ _
    rw [hset A]
    exact tsum_nonneg fun i =>
      mul_nonneg (paperWeight_nonneg q i) ENNReal.toReal_nonneg
  have hmixReal (A : Set U) (hA : MeasurableSet A) :
      (mixtureMeasure q Qs A).toReal =
        ∑' i, paperWeight q i * (Qs i A).toReal := by
    rw [mixtureMeasure, Measure.sum_apply _ hA]
    simp_rw [Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_toReal_eq fun i =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (Qs i) A)]
    simp only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (paperWeight_nonneg q _)]
  letI : IsFiniteMeasure (μ.withDensity g) :=
    isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn L).hasFiniteIntegral
  have hmeasure : mixtureMeasure q Qs = μ.withDensity g := by
    ext A hA
    apply (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top (mixtureMeasure q Qs) A)
      (measure_ne_top (μ.withDensity g) A)).mp
    rw [withDensity_apply g hA]
    have hnonnegOn : 0 ≤ᵐ[μ.restrict A] (L : U → ℝ) :=
      ae_mono Measure.restrict_le_self hLnonneg
    rw [← ofReal_integral_eq_lintegral_ofReal
      (L1.integrable_coeFn L).integrableOn hnonnegOn]
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonnegOn)]
    exact (hmixReal A hA).trans (hset A).symm
  have hgmeas : AEMeasurable g μ :=
    (Lp.aestronglyMeasurable L).aemeasurable.ennreal_ofReal
  have hrn :
      (mixtureMeasure q Qs).rnDeriv μ =ᵐ[μ] g := by
    rw [hmeasure]
    exact Measure.rnDeriv_withDensity₀ μ hgmeas
  refine ⟨hqbar, ?_⟩
  filter_upwards [hrn, hLnonneg] with x hrnx hLx
  change ((mixtureMeasure q Qs).rnDeriv μ x).toReal = L x
  rw [hrnx]
  change (ENNReal.ofReal (L x)).toReal = L x
  exact ENNReal.toReal_ofReal hLx

/-- **Lemma 4.1**, dominating half (p. 1105): under Assumptions 2.1 and
2.2, the identified set contains a law that dominates every other law in
the identified set.

The proof constructs the paper's countable `L¹(μ)`-dense sequence from
separability, uses the normalized weights in equation (47), and carries the
limit in the complete Banach density space.  The nonemptiness premise is the
formal content of the true law `Q₀` satisfying Assumptions 2.1 and 2.2, hence
belonging to `Θ₀`. -/
theorem exists_dominating_mem_theta0
    [IsProbabilityMeasure μ] [IsSeparable μ]
    (hobs : Measurable obsMap)
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hne : (Theta0 μ P obsMap PZX Qcal).Nonempty) :
    ∃ Qbar ∈ Theta0 μ P obsMap PZX Qcal,
      ∀ Q ∈ Theta0 μ P obsMap PZX Qcal, Q ≪ Qbar := by
  classical
  obtain ⟨Qs, hQs, hdense⟩ :=
    exists_dense_density_sequence (μ := μ) (P := P) (obsMap := obsMap)
      (PZX := PZX) (Qcal := Qcal) hne
  letI : ∀ i, IsProbabilityMeasure (Qs i) := fun i => (hQs i).isProb
  choose q hqmem hqrep using fun i => model.exists_density_rep (hQs i)
  let qbar : QSpace := ∑' i, paperWeight q i • q i
  obtain ⟨hqbar, hdensity⟩ :=
    mixtureMeasure_density_rep model Qs hQs q hqmem hqrep
  refine ⟨mixtureMeasure q Qs, ?_, ?_⟩
  · exact
      { isProb :=
          isProbabilityMeasure_mixtureMeasure q Qs fun i => (hQs i).isProb
        induces :=
          mixtureMeasure_map q Qs hobs fun i => (hQs i).induces
        condIndep :=
          mixtureMeasure_condIndep q Qs (fun i => (hQs i).isProb)
            fun i => (hQs i).condIndep
        ac := mixtureMeasure_ac q Qs fun i => (hQs i).ac
        density :=
          ⟨fun x => model.toL1 qbar x, model.coe_toL1_mem hqbar, hdensity⟩ }
  · intro Q hQ
    letI : IsProbabilityMeasure Q := hQ.isProb
    exact absolutelyContinuous_mixtureMeasure q Qs
      (fun i => (hQs i).isProb) (fun i => (hQs i).ac)
      hQ.ac (hdense Q hQ)

end Dominating

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

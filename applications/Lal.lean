import applications.ContaminationBias.FiniteCells
import Mathlib.Probability.ConditionalProbability

/-! Population arm-versus-control regressions with saturated finite-cell controls. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal

namespace HansenEconometrics.Applications.MultipleTreatments.Lal

open ContaminationBias

variable {Ω c : Type*} [MeasurableSpace Ω] [Fintype c] [MeasurableSpace c]
  [MeasurableSingletonClass c] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → c}

local instance : MeasurableSpace (Option (Fin 1)) := ⊤
local instance : MeasurableSingletonClass (Option (Fin 1)) := ⟨fun _ => trivial⟩

/-- The two assignment events and their original-population cell probabilities.
Other arms may have positive mass. Cells with no observations of either arm are allowed. -/
structure PairDesign (μ : Measure Ω) (W : Ω → c) (control arm : Set Ω) where
  controls_measurable : Measurable W
  control_measurable : MeasurableSet control
  arm_measurable : MeasurableSet arm
  disjoint : Disjoint control arm
  pair_nonnull : μ (control ∪ arm) ≠ 0
  p0 : c → ℝ
  pk : c → ℝ
  p0_nonneg : ∀ x, 0 ≤ p0 x
  pk_nonneg : ∀ x, 0 ≤ pk x
  control_mass : ∀ x, μ.real (control ∩ {ω | W ω = x}) = cellMass μ W x * p0 x
  arm_mass : ∀ x, μ.real (arm ∩ {ω | W ω = x}) = cellMass μ W x * pk x
  overlap : 0 < ∑ x, cellMass μ W x * (p0 x * pk x / (p0 x + pk x))

namespace PairDesign

variable {control arm : Set Ω} (s : PairDesign μ W control arm)

omit [MeasurableSingletonClass c] in
include s in
private theorem scale_pos : 0 < (μ.real (control ∪ arm))⁻¹ :=
  inv_pos.mpr (ENNReal.toReal_pos s.pair_nonnull (measure_ne_top μ _))

/-- Probability law of the original population conditional on inclusion in the comparison. -/
noncomputable def law (_s : PairDesign μ W control arm) : Measure Ω :=
  ProbabilityTheory.cond μ (control ∪ arm)

instance : IsProbabilityMeasure s.law := cond_isProbabilityMeasure s.pair_nonnull

/-- Binary assignment on the comparison sample. Outside it the law has zero mass. -/
noncomputable def assignment (_s : PairDesign μ W control arm) (ω : Ω) : Option (Fin 1) := by
  classical exact if ω ∈ arm then some 0 else none

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ] in
theorem assignment_measurable : Measurable s.assignment := by
  classical exact Measurable.ite s.arm_measurable measurable_const measurable_const

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ] in
private theorem law_real (t : Set Ω) :
    s.law.real t = (μ.real (control ∪ arm))⁻¹ * μ.real ((control ∪ arm) ∩ t) := by
  simp only [law, Measure.real, cond_apply (s.control_measurable.union s.arm_measurable),
    ENNReal.toReal_mul, ENNReal.toReal_inv]

theorem cell_mass (x : c) :
    cellMass s.law W x = (μ.real (control ∪ arm))⁻¹ *
      pairwiseCellMass (cellMass μ W) s.p0 s.pk x := by
  have hc : MeasurableSet {ω | W ω = x} := s.controls_measurable (measurableSet_singleton x)
  rw [cellMass, s.law_real, Set.union_inter_distrib_right,
    measureReal_union (μ := μ) (s₁ := control ∩ {ω | W ω = x})
      (s.disjoint.mono Set.inter_subset_left Set.inter_subset_left) (s.arm_measurable.inter hc),
    s.control_mass, s.arm_mass]
  simp [pairwiseCellMass, mul_add]

/-- The propensity under the restricted law is the treated share of the two arms in each cell. -/
theorem propensity_version (j : Fin 1) :
    propensity (μ := s.law) s.assignment_measurable W j =ᵐ[s.law]
      fun ω => pairwisePropensity s.p0 s.pk (W ω) := by
  classical
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  have hi := treatmentRegressors_ae (μ := s.law) s.assignment_measurable 0
  have hind : (fun ω => treatmentRegressors (μ := s.law) s.assignment_measurable 0 ω) =ᵐ[s.law]
      arm.indicator (fun _ => (1 : ℝ)) := by
    apply hi.trans
    filter_upwards [] with ω
    by_cases h : ω ∈ arm <;> simp [assignment, Set.indicator, h]
  apply (condExp_congr_ae (m := conditioningSpace W) hind).trans
  let q := pairwisePropensity s.p0 s.pk
  have hq : Integrable q (s.law.map W) := Integrable.of_finite
  have hW : @Measurable Ω c (conditioningSpace W) _ W := measurable_iff_comap_le.mpr le_rfl
  apply condExpOn_eq_of_finite_fiber_integrals s.controls_measurable
    ((integrable_const _).indicator s.arm_measurable) (hq.comp_measurable s.controls_measurable)
    (((measurable_of_countable q).comp hW).stronglyMeasurable.aestronglyMeasurable)
  intro x
  have hc : MeasurableSet {ω | W ω = x} := s.controls_measurable (measurableSet_singleton x)
  rw [setIntegral_congr_fun (μ := s.law) (f := q ∘ W) hc (g := fun _ => q x)
    (fun ω hω => congrArg q hω),
    setIntegral_const, setIntegral_indicator s.arm_measurable, setIntegral_const]
  change cellMass s.law W x * q x = s.law.real ({ω | W ω = x} ∩ arm) * 1
  rw [s.cell_mass, s.law_real, Set.inter_eq_right.mpr
    (Set.inter_subset_right.trans Set.subset_union_right), Set.inter_comm, s.arm_mass, mul_one]
  dsimp [q, pairwisePropensity, pairwiseCellMass]
  by_cases h : s.p0 x + s.pk x = 0
  · have hk := s.pk_nonneg x
    have h0 := s.p0_nonneg x
    have hz : s.pk x = 0 := by linarith
    simp [hz]
  · field_simp [h]

/-- Unnormalized overlap per unit of original cell mass. -/
noncomputable def overlapFactor (x : c) : ℝ := s.p0 x * s.pk x / (s.p0 x + s.pk x)

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ] in
private theorem unnormalized_overlap (x : c) :
    Angrist1998.overlapWeight (pairwiseCellMass (cellMass μ W) s.p0 s.pk)
      (pairwisePropensity s.p0 s.pk) x = cellMass μ W x * s.overlapFactor x := by
  by_cases h : s.p0 x + s.pk x = 0
  · simp [Angrist1998.overlapWeight, pairwiseCellMass, pairwisePropensity, overlapFactor, h]
  · rw [pairwise_overlapWeight_eq_original _ _ _ _ h]
    unfold overlapFactor
    ring

private theorem selected_overlap (x : c) :
    Angrist1998.overlapWeight (cellMass s.law W) (pairwisePropensity s.p0 s.pk) x =
      (μ.real (control ∪ arm))⁻¹ * Angrist1998.overlapWeight
        (pairwiseCellMass (cellMass μ W) s.p0 s.pk) (pairwisePropensity s.p0 s.pk) x := by
  simp [Angrist1998.overlapWeight, s.cell_mass, mul_assoc]

noncomputable def totalOverlap : ℝ := ∑ x, cellMass μ W x * s.overlapFactor x

private theorem sum_overlap_mass :
    (∑ x, Angrist1998.overlapWeight (cellMass s.law W) (pairwisePropensity s.p0 s.pk) x) =
      (μ.real (control ∪ arm))⁻¹ * s.totalOverlap := by
  simp only [s.selected_overlap, s.unnormalized_overlap, totalOverlap, Finset.mul_sum]

@[implicit_reducible] private noncomputable def invertibleCovariance :
    Invertible (residualTreatmentCovariance (cellMass s.law W)
      (fun x (_ : Fin 1) => pairwisePropensity s.p0 s.pk x)) := by
  apply Classical.choice
  apply IsUnit.nonempty_invertible
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_fin_one]
  apply isUnit_iff_ne_zero.mpr
  have hpos : 0 < (μ.real (control ∪ arm))⁻¹ * s.totalOverlap := mul_pos s.scale_pos s.overlap
  rw [← s.sum_overlap_mass] at hpos
  simpa [residualTreatmentCovariance, Matrix.sum_apply, Matrix.smul_apply,
    cellTreatmentCovariance_apply_self, Angrist1998.overlapWeight, mul_assoc, mul_sub]
    using hpos.ne'

/-- The population FWL coefficient for the saturated regression in the selected sample. -/
noncomputable def slope {Y : Option (Fin 1) → Ω → ℝ}
    (h : PotentialOutcomeModel s.law s.assignment W Y) : ℝ := by
  letI := s.invertibleCovariance
  letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized
      (saturatedControls (μ := s.law) h.controls_measurable)
      (treatmentRegressors h.treatment_measurable))) :=
    (saturated_residual_gram_eq (μ := s.law) h.treatment_measurable h.controls_measurable
      (fun x (_ : Fin 1) => pairwisePropensity s.p0 s.pk x) s.propensity_version).symm ▸
      s.invertibleCovariance
  exact regressionCoefficient (saturatedControls h.controls_measurable) h 0

/-- Relative to the original population distribution, normalized overlap weights have mean one. -/
noncomputable def weight (x : c) : ℝ := s.overlapFactor x / s.totalOverlap

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ] in
theorem weight_mean : ∑ x, cellMass μ W x * s.weight x = 1 := by
  simp only [weight, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self (ne_of_gt s.overlap)

/-- The FWL slope under the conditional law equals the existing one-at-a-time
coefficient computed with the original (unnormalized) comparison-sample masses. -/
theorem slope_eq_oneAtATimeCoefficient {Y : Option (Fin 1) → Ω → ℝ}
    (h : PotentialOutcomeModel s.law s.assignment W Y) (y0 yk : c → ℝ)
    (hτ : conditionalEffect s.law W Y 0 =ᵐ[s.law] fun ω => yk (W ω) - y0 (W ω)) :
    s.slope h = oneAtATimeCoefficient (cellMass μ W) s.p0 s.pk y0 yk := by
  letI := s.invertibleCovariance
  have he := populationCoefficient_eq_Angrist h (pairwisePropensity s.p0 s.pk)
    y0 yk s.propensity_version (by intro j; simpa [Subsingleton.elim j (0 : Fin 1)] using hτ)
  unfold slope
  rw [he.2, Angrist1998.cellRegressionCoefficient_eq_overlapWeightedTreatmentEffect,
    oneAtATimeCoefficient_eq_overlapEffect]
  simp only [oneAtATimeOverlapEffect, Angrist1998.overlapWeightedTreatmentEffect,
    s.selected_overlap]
  simp_rw [mul_assoc (μ.real (control ∪ arm))⁻¹]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ s.scale_pos.ne']

/-- A saturated arm-versus-control regression averages within-cell treatment effects
using the original cell shares times the arm-specific normalized overlap weights. -/
theorem slope_eq_weightedEffect {Y : Option (Fin 1) → Ω → ℝ}
    (h : PotentialOutcomeModel s.law s.assignment W Y) (τ : c → ℝ)
    (hτ : conditionalEffect s.law W Y 0 =ᵐ[s.law] fun ω => τ (W ω)) :
    s.slope h = ∑ x, cellMass μ W x * s.weight x * τ x := by
  rw [s.slope_eq_oneAtATimeCoefficient h (fun _ => 0) τ (by simpa using hτ),
    oneAtATimeCoefficient_eq_overlapEffect]
  simp only [oneAtATimeOverlapEffect, Angrist1998.overlapWeightedTreatmentEffect,
    s.unnormalized_overlap, Angrist1998.cellTreatmentEffect, sub_zero, weight, totalOverlap]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

end PairDesign

section SourcePopulation

variable {K : Type*}
  [MeasurableSpace (Option K)] [MeasurableSingletonClass (Option K)]
  {D : Ω → Option K} {Y : Option K → Ω → ℝ} {k : K}

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ] in
private theorem selected_memLp {control arm : Set Ω} (s : PairDesign μ W control arm)
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : MemLp f 2 s.law :=
  (hf.restrict _).smul_measure (ENNReal.inv_ne_top.mpr s.pair_nonnull)

variable (s : PairDesign μ W {ω | D ω = none} {ω | D ω = some k})
  (h : PotentialOutcomeModel μ D W Y)

include h

omit [MeasurableSingletonClass c] in
/-- Selection on assignment preserves the conditional mean given covariates under
source-population conditional mean independence. Test on sets observable in the selected
sample, intersect them with the selection event, and use the source conditional mean. -/
private theorem mean_on_pair (a : Option K) {v : Type*} [MeasurableSpace v] {V : Ω → v}
    (hWm : conditioningSpace W ≤ conditioningSpace V)
    (hmZ : conditioningSpace V ≤ conditioningSpace (fun ω => (D ω, W ω))) :
    condExpOn s.law (Y a) V =ᵐ[s.law] potentialMean μ W Y a := by
  let Z := fun ω => (D ω, W ω)
  have hZ : Measurable Z := h.treatment_measurable.prodMk h.controls_measurable
  have hz : Measurable[conditioningSpace Z] Z := Measurable.of_comap_le le_rfl
  have hd : Measurable[conditioningSpace Z] D := measurable_fst.comp hz
  have hs : MeasurableSet[conditioningSpace Z] ({ω | D ω = none} ∪ {ω | D ω = some k}) :=
    (hd (measurableSet_singleton none)).union (hd (measurableSet_singleton (some k)))
  have hle := hmZ.trans (conditioningSpace_le hZ)
  have hg : StronglyMeasurable[conditioningSpace W] (potentialMean μ W Y a) :=
    stronglyMeasurable_condExp
  apply (ae_eq_condExp_of_forall_setIntegral_eq hle
    ((selected_memLp s (h.potentialOutcome_memLp a)).integrable (by norm_num))
    (fun _ _ _ =>
      ((selected_memLp s (potentialMean_memLp h a)).integrable (by norm_num)).integrableOn)
    ?_ ((hg.mono hWm).aestronglyMeasurable)).symm
  intro t ht _
  simp only [PairDesign.law, ProbabilityTheory.cond, Measure.restrict_smul,
    Measure.restrict_restrict (hle t ht), integral_smul_measure]
  congr 1
  have htest := (hmZ t ht).inter hs
  exact (setIntegral_congr_ae (conditioningSpace_le hZ _ htest)
    ((h.mean_independent a).symm.mono fun _ hω _ => hω)).trans
    (setIntegral_condExp (conditioningSpace_le hZ)
      ((h.potentialOutcome_memLp a).integrable (by norm_num)) htest)

omit [MeasurableSingletonClass c] [IsProbabilityMeasure μ]
  [MeasurableSpace (Option K)] [MeasurableSingletonClass (Option K)] h in
/-- Recoding assignment to a binary indicator preserves the observed outcome on the pair. -/
theorem restricted_observedOutcome :
    observedOutcome s.assignment (fun b => Y (b.map fun _ => k)) =ᵐ[s.law]
      observedOutcome D Y := by
  have hs := s.control_measurable.union s.arm_measurable
  have hsel : ∀ᵐ ω ∂s.law, ω ∈ {ω | D ω = none} ∪ {ω | D ω = some k} :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hs)
  filter_upwards [hsel] with ω hω
  rcases hω with h₀ | hₖ
  · change D ω = none at h₀
    simp [observedOutcome, PairDesign.assignment, h₀]
  · change D ω = some k at hₖ
    simp [observedOutcome, PairDesign.assignment, hₖ]

omit [MeasurableSingletonClass c] in
/-- The binary model is obtained by restricting the original law and retaining the
original potential outcomes of control and the specified arm. -/
theorem restrictedModel : PotentialOutcomeModel s.law s.assignment W
    (fun b => Y (b.map fun _ => k)) := by
  refine ⟨s.assignment_measurable, h.controls_measurable,
    fun b => selected_memLp s (h.potentialOutcome_memLp _), fun b => ?_⟩
  let Z := fun ω => (D ω, W ω)
  have hz : Measurable[conditioningSpace Z] Z := Measurable.of_comap_le le_rfl
  have hd : Measurable[conditioningSpace Z] D := measurable_fst.comp hz
  have hw : Measurable[conditioningSpace Z] W := measurable_snd.comp hz
  have hb : Measurable[conditioningSpace Z] s.assignment := by
    classical
    have ha : MeasurableSet[conditioningSpace Z] {ω | D ω = some k} :=
      hd (measurableSet_singleton (some k))
    exact Measurable.ite ha measurable_const measurable_const
  have hbw := measurable_iff_comap_le.mp (hb.prodMk hw)
  have hwsmall : conditioningSpace W ≤ conditioningSpace (fun ω => (s.assignment ω, W ω)) :=
    conditioningSpace_le_of_factor measurable_snd rfl
  exact (mean_on_pair s h _ hwsmall hbw).trans
    (mean_on_pair s h _ le_rfl (measurable_iff_comap_le.mp hw)).symm

omit [MeasurableSingletonClass c] in
/-- In the selected sample the within-cell causal contrast is the same as in the
original population, even when selecting the two arms changes the cell distribution. -/
theorem restricted_effect :
    conditionalEffect s.law W (fun b : Option (Fin 1) => Y (b.map fun _ => k)) 0 =ᵐ[s.law]
      conditionalEffect μ W Y k := by
  have hle : conditioningSpace W ≤ conditioningSpace (fun ω => (D ω, W ω)) :=
    conditioningSpace_le_of_factor measurable_snd rfl
  exact (mean_on_pair s h (some k) le_rfl hle).sub (mean_on_pair s h none le_rfl hle)

/-- Coefficient of the arm-versus-control regression, starting with a common
multi-arm population and its full-population conditional mean effects. -/
theorem armVsControl_eq_weightedEffect (τ : c → ℝ)
    (hτ : conditionalEffect μ W Y k =ᵐ[μ] fun ω => τ (W ω)) :
    s.slope (restrictedModel s h) = ∑ x, cellMass μ W x * s.weight x * τ x := by
  have hac : s.law ≪ μ := cond_absolutelyContinuous
  exact s.slope_eq_weightedEffect _ τ ((restricted_effect s h).trans (hac.ae_le hτ))

/-- Average effect over the original covariate distribution. -/
noncomputable def cellATE (μ : Measure Ω) (W : Ω → c) (τ : c → ℝ) : ℝ :=
  ∑ x, cellMass μ W x * τ x

/-- Change in an average effect induced by an arm's normalized overlap weights. -/
noncomputable def PairDesign.reweighting {control arm : Set Ω}
    (s : PairDesign μ W control arm) (τ : c → ℝ) : ℝ :=
  ∑ x, cellMass μ W x * (s.weight x - 1) * τ x

variable {j : K} (t : PairDesign μ W {ω | D ω = none} {ω | D ω = some j})

/-- Compare two actual FWL slopes to the two ATEs in the same original population. -/
theorem armVsControl_rankingGap (τj τk : c → ℝ)
    (hj : conditionalEffect μ W Y j =ᵐ[μ] fun ω => τj (W ω))
    (hk : conditionalEffect μ W Y k =ᵐ[μ] fun ω => τk (W ω)) :
    t.slope (restrictedModel t h) - s.slope (restrictedModel s h) =
      (cellATE μ W τj - cellATE μ W τk) + (t.reweighting τj - s.reweighting τk) := by
  rw [armVsControl_eq_weightedEffect t h τj hj, armVsControl_eq_weightedEffect s h τk hk]
  exact weightedRankingGap_eq_ateGap_add_covarianceGap _ _ _ _ _

/-- For two arms ordered by their original ATEs, exactly when their population
regression coefficients strictly reverse that order. -/
theorem armVsControl_rankReversal_iff (τj τk : c → ℝ)
    (hj : conditionalEffect μ W Y j =ᵐ[μ] fun ω => τj (W ω))
    (hk : conditionalEffect μ W Y k =ᵐ[μ] fun ω => τk (W ω)) :
    (cellATE μ W τk < cellATE μ W τj ∧
      t.slope (restrictedModel t h) < s.slope (restrictedModel s h)) ↔
      0 < cellATE μ W τj - cellATE μ W τk ∧
        cellATE μ W τj - cellATE μ W τk < s.reweighting τk - t.reweighting τj := by
  have hgap := armVsControl_rankingGap s h t τj τk hj hk
  constructor
  · rintro ⟨hATE, hlt⟩
    exact ⟨sub_pos.mpr hATE, by linarith only [hgap, hlt]⟩
  · rintro ⟨hATE, hlt⟩
    exact ⟨sub_pos.mp hATE, by linarith only [hgap, hlt]⟩

end SourcePopulation
end HansenEconometrics.Applications.MultipleTreatments.Lal

import applications.MultipleTreatments
import HansenEconometrics.PopulationFWL
import HansenEconometrics.Chapter2CondExp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Contamination bias in population regression

Probability and causal bridges for Goldsmith-Pinkham, Hull and Kolesár,
“Contamination Bias in Linear Regressions”, AER 114 (2024), Proposition 1.
The finite-cell matrix algebra remains in `MultipleTreatments`.

This module starts from potential outcomes and conditional mean independence;
coefficient and causal moment identities are conclusions, not model fields.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace HansenEconometrics.Applications.ContaminationBias

variable {Ω WType k : Type*} [MeasurableSpace Ω] [MeasurableSpace WType]
variable [Fintype k] [DecidableEq k]
variable [MeasurableSpace (Option k)] [MeasurableSingletonClass (Option k)]
variable {μ : Measure Ω}

/-- Primitive causal assumptions for mutually exclusive treatments. `none` is
baseline and `some j` is active treatment `j`. Mean independence is Assumption 1
of the published paper; square integrability supports its least-squares criterion. -/
structure PotentialOutcomeModel (μ : Measure Ω) (D : Ω → Option k)
    (W : Ω → WType) (Ypot : Option k → Ω → ℝ) : Prop where
  treatment_measurable : Measurable D
  controls_measurable : Measurable W
  potentialOutcome_memLp : ∀ a, MemLp (Ypot a) 2 μ
  mean_independent : ∀ a,
    condExpOn μ (Ypot a) (fun ω => (D ω, W ω)) =ᵐ[μ] condExpOn μ (Ypot a) W

omit [Fintype k] [DecidableEq k] [MeasurableSingletonClass (Option k)] in
/-- Covariate-measurable potential outcomes satisfy conditional mean
independence. This constructor supplies concrete nonvacuity examples. -/
theorem PotentialOutcomeModel.of_covariateMeasurable [IsProbabilityMeasure μ]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (hD : Measurable D) (hW : Measurable W)
    (hY : ∀ a, MemLp (Ypot a) 2 μ)
    (hm : ∀ a, XMeasurable μ W (Ypot a)) : PotentialOutcomeModel μ D W Ypot := by
  refine ⟨hD, hW, hY, fun a => ?_⟩
  have hle : conditioningSpace W ≤ conditioningSpace (fun ω => (D ω, W ω)) :=
    conditioningSpace_le_of_factor measurable_snd rfl
  exact (condExp_of_aestronglyMeasurable' (conditioningSpace_le (hD.prodMk hW))
    ((hm a).mono hle) ((hY a).integrable (by norm_num))).trans
    (condExp_of_aestronglyMeasurable' (conditioningSpace_le hW)
      (hm a) ((hY a).integrable (by norm_num))).symm

/-- Consistency defines the observed outcome by the assigned treatment arm. -/
def observedOutcome (D : Ω → Option k) (Ypot : Option k → Ω → ℝ) : Ω → ℝ :=
  fun ω => Ypot (D ω) ω

/-- Conditional mean potential outcome given the covariates. -/
noncomputable def potentialMean (μ : Measure Ω) (W : Ω → WType)
    (Ypot : Option k → Ω → ℝ) (a : Option k) : Ω → ℝ := condExpOn μ (Ypot a) W

/-- Conditional average effect of an active treatment relative to baseline. -/
noncomputable def conditionalEffect (μ : Measure Ω) (W : Ω → WType)
    (Ypot : Option k → Ω → ℝ) (j : k) : Ω → ℝ :=
  fun ω => potentialMean μ W Ypot (some j) ω - potentialMean μ W Ypot none ω

omit [MeasurableSpace Ω] [MeasurableSpace (Option k)]
  [MeasurableSingletonClass (Option k)] [DecidableEq k] in
private theorem observedOutcome_eq_sum (D : Ω → Option k)
    (Ypot : Option k → Ω → ℝ) :
    observedOutcome D Ypot = ∑ a, {ω | D ω = a}.indicator (Ypot a) := by
  classical
  funext ω
  cases hd : D ω <;> simp [observedOutcome, Set.indicator, hd, eq_comm]

omit [MeasurableSpace Ω] [Fintype k] [DecidableEq k] in
private theorem treatment_event_measurable_pair (D : Ω → Option k)
    (W : Ω → WType) (a : Option k) :
    MeasurableSet[conditioningSpace (fun ω => (D ω, W ω))] {ω | D ω = a} := by
  have hp : @Measurable Ω (Option k × WType)
      (conditioningSpace (fun ω => (D ω, W ω))) inferInstance
      (fun ω => (D ω, W ω)) := measurable_iff_comap_le.mpr le_rfl
  exact (measurable_fst.comp hp) (measurableSet_singleton a)

omit [Fintype k] [DecidableEq k] in
/-- Conditional mean independence identifies the observed-outcome regression
on treatment and covariates with the selected potential-outcome conditional mean. -/
theorem observedOutcome_conditionalMean [Finite k] [IsProbabilityMeasure μ]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) :
    condExpOn μ (observedOutcome D Ypot) (fun ω => (D ω, W ω)) =ᵐ[μ]
      fun ω => potentialMean μ W Ypot (D ω) ω := by
  classical
  letI := Fintype.ofFinite k
  let Z := fun ω => (D ω, W ω)
  have hi (a : Option k) : Integrable (Ypot a) μ :=
    (h.potentialOutcome_memLp a).integrable (by norm_num)
  have hs (a : Option k) : MeasurableSet {ω | D ω = a} :=
    h.treatment_measurable (measurableSet_singleton a)
  have hsum := condExp_finset_sum (s := Finset.univ)
    (fun a _ => (hi a).indicator (hs a)) (conditioningSpace Z)
  have hind (a : Option k) :
      condExpOn μ ({ω | D ω = a}.indicator (Ypot a)) Z =ᵐ[μ]
        {ω | D ω = a}.indicator (potentialMean μ W Ypot a) := by
    apply (condExp_indicator (hi a) (treatment_event_measurable_pair D W a)).trans
    filter_upwards [h.mean_independent a] with ω hω
    simp only [Set.indicator_apply]
    split_ifs
    · exact hω
    · rfl
  rw [observedOutcome_eq_sum]
  apply hsum.trans
  filter_upwards [Filter.eventually_all.mpr hind] with ω hω
  simp only [Finset.sum_apply]
  change (∑ a, condExpOn μ ({ω | D ω = a}.indicator (Ypot a)) Z ω) = _
  simp_rw [hω]
  cases hd : D ω <;> simp [Set.indicator, hd, eq_comm]

omit [Fintype k] [DecidableEq k] in
/-- The observed outcome is square integrable because each potential outcome is,
and the finitely many treatment events form a measurable partition. -/
theorem observedOutcome_memLp [Finite k] {D : Ω → Option k} {W : Ω → WType}
    {Ypot : Option k → Ω → ℝ} (h : PotentialOutcomeModel μ D W Ypot) :
    MemLp (observedOutcome D Ypot) 2 μ := by
  classical
  letI := Fintype.ofFinite k
  rw [observedOutcome_eq_sum]
  apply memLp_finset_sum'
  intro a _
  exact (h.potentialOutcome_memLp a).indicator
    (h.treatment_measurable (measurableSet_singleton a))

omit [Fintype k] [DecidableEq k] [MeasurableSingletonClass (Option k)] in
/-- Conditional potential-outcome means retain the square integrability needed
for products with regression residuals. -/
theorem potentialMean_memLp
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (a : Option k) :
    MemLp (potentialMean μ W Ypot a) 2 μ :=
  (h.potentialOutcome_memLp a).condExp

omit [Fintype k] [DecidableEq k] [MeasurableSingletonClass (Option k)] in
/-- Conditional treatment effects are square integrable. -/
theorem conditionalEffect_memLp
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (j : k) :
    MemLp (conditionalEffect μ W Ypot j) 2 μ :=
  (potentialMean_memLp h (some j)).sub (potentialMean_memLp h none)

omit [MeasurableSpace (Option k)] [MeasurableSingletonClass (Option k)]
  [DecidableEq k] in
private theorem selectedMean_eq_baseline_add_effects
    (D : Ω → Option k) (W : Ω → WType) (Ypot : Option k → Ω → ℝ) (ω : Ω) :
    potentialMean μ W Ypot (D ω) ω = potentialMean μ W Ypot none ω +
      ∑ j, {ω | D ω = some j}.indicator (conditionalEffect μ W Ypot j) ω := by
  classical
  cases hd : D ω <;> simp [Set.indicator, hd, conditionalEffect]

omit [DecidableEq k] in
/-- The observed-outcome moment separates into a baseline conditional-mean
moment and active-treatment conditional-effect moments. This is derived from
consistency and conditional mean independence. -/
theorem outcome_moment_decomposition [IsProbabilityMeasure μ]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (f : Ω → ℝ) (hf : MemLp f 2 μ)
    (hfmeas : XMeasurable μ (fun ω => (D ω, W ω)) f) :
    (∫ ω, f ω * observedOutcome D Ypot ω ∂μ) =
      (∫ ω, f ω * potentialMean μ W Ypot none ω ∂μ) +
        ∑ j, ∫ ω, f ω *
          {ω | D ω = some j}.indicator (conditionalEffect μ W Ypot j) ω ∂μ := by
  classical
  have hZ := h.treatment_measurable.prodMk h.controls_measurable
  rw [conditioning_theorem_integral_rv hZ hfmeas
    (hf.integrable_mul (observedOutcome_memLp h))
    ((observedOutcome_memLp h).integrable (by norm_num))]
  rw [integral_congr_ae (by
    filter_upwards [observedOutcome_conditionalMean h] with ω hω
    exact congrArg (fun r => f ω * r) hω)]
  simp_rw [selectedMean_eq_baseline_add_effects D W Ypot, mul_add, Finset.mul_sum]
  have hb : Integrable (fun ω => f ω * potentialMean μ W Ypot none ω) μ :=
    hf.integrable_mul (potentialMean_memLp h none)
  have hj (j : k) : Integrable (fun ω => f ω *
      {ω | D ω = some j}.indicator (conditionalEffect μ W Ypot j) ω) μ :=
    hf.integrable_mul ((conditionalEffect_memLp h j).indicator
      (h.treatment_measurable (measurableSet_singleton (some j))))
  have hsum : Integrable (fun ω => ∑ j, f ω *
      {ω | D ω = some j}.indicator (conditionalEffect μ W Ypot j) ω) μ :=
    integrable_finset_sum _ (fun j _ => hj j)
  rw [integral_add hb hsum, integral_finset_sum _ (fun j _ => hj j)]

omit [Fintype k] [DecidableEq k] in
private theorem effect_moment_eq_conditional_weight [IsProbabilityMeasure μ]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (f : Ω → ℝ) (hf : MemLp f 2 μ) (j : k) :
    (∫ ω, f ω * {ω | D ω = some j}.indicator (conditionalEffect μ W Ypot j) ω ∂μ) =
      ∫ ω, condExpOn μ ({ω | D ω = some j}.indicator f) W ω *
        conditionalEffect μ W Ypot j ω ∂μ := by
  classical
  let s := {ω | D ω = some j}
  let τ := conditionalEffect μ W Ypot j
  have hs : MeasurableSet s := h.treatment_measurable (measurableSet_singleton (some j))
  have hτ : MemLp τ 2 μ := conditionalEffect_memLp h j
  have hτmeas : XMeasurable μ W τ := by
    exact stronglyMeasurable_condExp.aestronglyMeasurable.sub
      stronglyMeasurable_condExp.aestronglyMeasurable
  calc
    (∫ ω, f ω * s.indicator τ ω ∂μ) = ∫ ω, τ ω * s.indicator f ω ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ s <;> simp [Set.indicator, hω, mul_comm]
    _ = ∫ ω, τ ω * condExpOn μ (s.indicator f) W ω ∂μ :=
      conditioning_theorem_integral_rv h.controls_measurable hτmeas
        (hτ.integrable_mul (hf.indicator hs)) ((hf.indicator hs).integrable (by norm_num))
    _ = _ := by apply integral_congr_ae; exact Filter.Eventually.of_forall fun _ => mul_comm _ _

/-- Active treatment indicators as L² random variables. -/
noncomputable def treatmentRegressors [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) (j : k) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (hD (measurableSet_singleton (some j)))
    (measure_ne_top μ _) (1 : ℝ)

omit [Fintype k] in
/-- The L² treatment regressor has the usual indicator representative. -/
theorem treatmentRegressors_ae [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) (j : k) :
    (fun ω => treatmentRegressors (μ := μ) hD j ω) =ᵐ[μ]
      fun ω => if D ω = some j then 1 else 0 := by
  have hi :=
    (indicatorConstLp_coeFn (p := (2 : ℝ≥0∞))
      (hs := hD (measurableSet_singleton (some j))) (hμs := measure_ne_top μ _) (c := (1 : ℝ)))
  filter_upwards [hi] with ω hω
  simpa [treatmentRegressors, Set.indicator] using hω

/-- The observed outcome as an L² random variable, with membership derived from
primitive potential-outcome assumptions. -/
noncomputable def outcomeLp [Finite k] {D : Ω → Option k} {W : Ω → WType}
    {Ypot : Option k → Ω → ℝ} (h : PotentialOutcomeModel μ D W Ypot) : Lp ℝ 2 μ :=
  (observedOutcome_memLp h).toLp (observedOutcome D Ypot)

/-- Assumption 2 of the published paper: the control space contains either every
propensity score or the baseline conditional mean. Membership is modulo a.e.
equality. This does not require both alternatives or uniform overlap. -/
def CorrectSpecification [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) {D : Ω → Option k} {W : Ω → WType}
    {Ypot : Option k → Ω → ℝ} (h : PotentialOutcomeModel μ D W Ypot) : Prop :=
  (∀ j, ∃ g ∈ G, (fun ω => g ω) =ᵐ[μ]
    condExpOn μ (fun ω => treatmentRegressors (μ := μ) h.treatment_measurable j ω) W) ∨
  (∃ g ∈ G, (fun ω => g ω) =ᵐ[μ] potentialMean μ W Ypot none)

/-- All square-integrable covariate-measurable controls. For finite covariates
this is the saturated cell-control space. -/
noncomputable def saturatedControls {W : Ω → WType} (_hW : Measurable W) :
    Submodule ℝ (Lp ℝ 2 μ) := lpMeas ℝ ℝ (conditioningSpace W) 2 μ

instance saturatedControls_hasOrthogonalProjection {W : Ω → WType} (hW : Measurable W) :
    (saturatedControls (μ := μ) hW).HasOrthogonalProjection := by
  letI : Fact (conditioningSpace W ≤ ‹MeasurableSpace Ω›) := ⟨conditioningSpace_le hW⟩
  change (lpMeas ℝ ℝ (conditioningSpace W) 2 μ).HasOrthogonalProjection
  infer_instance

omit [Fintype k] [DecidableEq k] [MeasurableSpace (Option k)]
  [MeasurableSingletonClass (Option k)] in
/-- Every saturated control is covariate-measurable, modulo null sets. -/
theorem saturatedControls_measurable {W : Ω → WType} (hW : Measurable W)
    (g : Lp ℝ 2 μ) (hg : g ∈ saturatedControls hW) : XMeasurable μ W (fun ω => g ω) :=
  (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp hg

omit [Fintype k] [DecidableEq k] in
/-- Saturated controls contain all propensity scores, including zero and one
probabilities. Thus they satisfy the propensity branch of specification. -/
theorem saturatedControls_contain_propensity [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W) (j : k) :
    ∃ g ∈ saturatedControls (μ := μ) hW, (fun ω => g ω) =ᵐ[μ]
      condExpOn μ (fun ω => treatmentRegressors (μ := μ) hD j ω) W := by
  let p := condExpOn μ (fun ω => treatmentRegressors (μ := μ) hD j ω) W
  have hp : MemLp p 2 μ := (Lp.memLp (treatmentRegressors (μ := μ) hD j)).condExp
  refine ⟨hp.toLp p, ?_, hp.coeFn_toLp⟩
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact stronglyMeasurable_condExp.aestronglyMeasurable.congr hp.coeFn_toLp.symm

/-- The actual population treatment coefficient. The imported population FWL
result proves its least-squares characterization without causal assumptions. -/
noncomputable def regressionCoefficient [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) h.treatment_measurable)))] : k → ℝ :=
  PopulationFWL.coefficient G (treatmentRegressors h.treatment_measurable) (outcomeLp h)

/-- The coefficient minimizes the actual population prediction-error criterion.
The control fit is selected by the control-space projection. -/
theorem regressionCoefficient_minimizes [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) h.treatment_measurable)))]
    (b : k → ℝ) {g : Lp ℝ 2 μ} (hg : g ∈ G) :
    (∫ ω, (outcomeLp h ω - (∑ j, regressionCoefficient G h j *
      treatmentRegressors (μ := μ) h.treatment_measurable j ω) -
      PopulationFWL.controlFit G (treatmentRegressors h.treatment_measurable)
        (outcomeLp h) (regressionCoefficient G h) ω) ^ 2 ∂μ) ≤
    ∫ ω, (outcomeLp h ω - (∑ j, b j *
      treatmentRegressors (μ := μ) h.treatment_measurable j ω) - g ω) ^ 2 ∂μ :=
  PopulationFWL.minimizes_expected_sq_error G _ _ b hg

private theorem projection_eq_conditionalMean [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (f g : Lp ℝ 2 μ) (hg : g ∈ G)
    (hgmean : (fun ω => g ω) =ᵐ[μ] condExpOn μ (fun ω => f ω) W) :
    G.starProjection f = g := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hg
  intro v hv
  rw [L2.inner_def]
  change (∫ ω, v ω * (f - g) ω ∂μ) = 0
  have he : (fun ω => (f - g) ω) =ᵐ[μ]
      cefErrorOn μ (fun ω => f ω) W := by
    filter_upwards [Lp.coeFn_sub f g, hgmean] with ω hs hm
    change (f - g) ω = f ω - condExpOn μ (fun ω => f ω) W ω
    rw [hs, Pi.sub_apply, hm]
  have hprod : (fun ω => v ω * (f - g) ω) =ᵐ[μ]
      fun ω => v ω * cefErrorOn μ (fun ω => f ω) W ω := by
    filter_upwards [he] with ω hω
    rw [hω]
  rw [integral_congr_ae hprod]
  apply integral_mul_cefErrorOn_zero hW (hG v hv)
  · exact (Lp.memLp v).integrable_mul ((Lp.memLp f).sub (Lp.memLp f).condExp)
  · exact (Lp.memLp f).integrable (by norm_num)


private theorem dualRegressor_measurable_pair [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j : k) :
    XMeasurable μ (fun ω => (D ω, W ω))
      (fun ω => PopulationFWL.dualRegressor G (treatmentRegressors (μ := μ) hD) j ω) := by
  let Z := fun ω => (D ω, W ω)
  let H := lpMeas ℝ ℝ (conditioningSpace Z) 2 μ
  have hle : conditioningSpace W ≤ conditioningSpace Z :=
    conditioningSpace_le_of_factor measurable_snd rfl
  have hcontrol (g : Lp ℝ 2 μ) (hg : g ∈ G) : g ∈ H :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((hG g hg).mono hle)
  have hreg (i : k) : treatmentRegressors (μ := μ) hD i ∈ H :=
    mem_lpMeas_indicatorConstLp (conditioningSpace_le (hD.prodMk hW))
      (treatment_event_measurable_pair D W (some i)) (measure_ne_top μ _)
  apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
  change PopulationFWL.dualRegressor G (treatmentRegressors (μ := μ) hD) j ∈ H
  unfold PopulationFWL.dualRegressor PopulationFWL.predictor
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact H.sub_mem (hreg i) (hcontrol _ (G.starProjection_apply_mem _))

private theorem residual_inner_measurable_of_correct_projection [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (f g v : Lp ℝ 2 μ) (hg : g ∈ G)
    (hgmean : (fun ω => g ω) =ᵐ[μ] condExpOn μ (fun ω => f ω) W)
    (hv : XMeasurable μ W (fun ω => v ω)) :
    inner ℝ (f - G.starProjection f) v = 0 := by
  rw [projection_eq_conditionalMean G hW hG f g hg hgmean, inner_sub_left]
  apply sub_eq_zero.mpr
  rw [L2.inner_def, L2.inner_def]
  change (∫ ω, v ω * f ω ∂μ) = ∫ ω, v ω * g ω ∂μ
  rw [conditioning_theorem_integral_rv hW hv
    ((Lp.memLp v).integrable_mul (Lp.memLp f)) ((Lp.memLp f).integrable (by norm_num))]
  apply integral_congr_ae
  filter_upwards [hgmean] with ω hm
  rw [hm]

/-- Either correct-specification alternative eliminates the baseline potential-
outcome mean from the coefficient. The alternatives are handled separately. -/
theorem baseline_moment_zero [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) h.treatment_measurable)))]
    (hspec : CorrectSpecification G h) (j : k) :
    (∫ ω, PopulationFWL.dualRegressor G (treatmentRegressors h.treatment_measurable) j ω *
      potentialMean μ W Ypot none ω ∂μ) = 0 := by
  let u : Lp ℝ 2 μ := (potentialMean_memLp h none).toLp (potentialMean μ W Ypot none)
  have hu : (fun ω => u ω) =ᵐ[μ] potentialMean μ W Ypot none :=
    (potentialMean_memLp h none).coeFn_toLp
  have humeas : XMeasurable μ W (fun ω => u ω) := by
    exact stronglyMeasurable_condExp.aestronglyMeasurable.congr hu.symm
  have hi : inner ℝ (PopulationFWL.dualRegressor G
      (treatmentRegressors h.treatment_measurable) j) u = 0 := by
    rcases hspec with hp | hbase
    · unfold PopulationFWL.dualRegressor PopulationFWL.predictor
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [real_inner_smul_left]
      obtain ⟨g, hg, hgp⟩ := hp i
      have hi := residual_inner_measurable_of_correct_projection G
        h.controls_measurable hG (treatmentRegressors h.treatment_measurable i) g u hg hgp humeas
      change inner ℝ (PopulationFWL.residualized G
        (treatmentRegressors h.treatment_measurable) i) u = 0 at hi
      rw [hi, mul_zero]
    · obtain ⟨g, hg, hgm⟩ := hbase
      have hgu : g = u := Lp.ext (hgm.trans hu.symm)
      rw [← hgu]
      exact PopulationFWL.dualRegressor_inner_control G _ j hg
  rw [L2.inner_def] at hi
  change (∫ ω, u ω * PopulationFWL.dualRegressor G
    (treatmentRegressors h.treatment_measurable) j ω ∂μ) = 0 at hi
  calc
    _ = ∫ ω, u ω * PopulationFWL.dualRegressor G
        (treatmentRegressors h.treatment_measurable) j ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with ω hω
      rw [hω, mul_comm]
    _ = 0 := hi

/-- The paper's conditional treatment-effect weight. The dual-regressor
representation equals the auxiliary-residual numerator divided by its variance.
Weights depend on treatment assignment and controls, not potential outcomes. -/
noncomputable def weight [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k) : Ω → ℝ :=
  condExpOn μ (fun ω => PopulationFWL.dualRegressor G
    (treatmentRegressors (μ := μ) hD) j ω * treatmentRegressors (μ := μ) hD l ω) W

/-- The own-effect weight averages to one and each other-treatment weight
averages to zero. These moments require no causal assumptions. -/
theorem weight_mean [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k) :
    (∫ ω, weight G hD W j l ω ∂μ) = if j = l then 1 else 0 := by
  rw [weight, condExpOn, integral_condExp (conditioningSpace_le hW)]
  have hi := PopulationFWL.dualRegressor_inner_regressor G
    (treatmentRegressors (μ := μ) hD) j l
  rw [L2.inner_def] at hi
  change (∫ ω, treatmentRegressors (μ := μ) hD l ω *
    PopulationFWL.dualRegressor G (treatmentRegressors (μ := μ) hD) j ω ∂μ) = _ at hi
  simpa only [mul_comm] using hi

/-- A constant effect of another treatment contributes zero contamination,
because that treatment's weight has mean zero. -/
theorem constant_contamination_zero [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] {j l : k} (hjl : j ≠ l) (effect : ℝ) :
    (∫ ω, weight G hD W j l ω * effect ∂μ) = 0 := by
  rw [integral_mul_const, weight_mean G hD hW j l, if_neg hjl, zero_mul]

/-- The dual-regressor definition is the published auxiliary-regression
weight: conditional residual-treatment moment divided by residual variance.
The denominator is strictly positive by `auxiliaryResidual_norm_sq_pos`. -/
theorem weight_eq_auxiliaryResidual [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k) :
    weight G hD W j l =ᵐ[μ] fun ω =>
      condExpOn μ (fun ω => PopulationFWL.auxiliaryResidual G
        (treatmentRegressors (μ := μ) hD) j ω * treatmentRegressors (μ := μ) hD l ω) W ω /
      (∫ ω, (PopulationFWL.auxiliaryResidual G (treatmentRegressors (μ := μ) hD) j ω) ^ 2 ∂μ) := by
  let T := treatmentRegressors (μ := μ) hD
  let V := PopulationFWL.auxiliaryResidual G T j
  have hn : ‖V‖ ^ 2 = ∫ ω, (V ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    change (∫ ω, V ω * V ω ∂μ) = _
    simp only [pow_two]
  have he : (fun ω => PopulationFWL.dualRegressor G T j ω * T l ω) =ᵐ[μ]
      (‖V‖ ^ 2)⁻¹ • (fun ω => V ω * T l ω) := by
    rw [PopulationFWL.dualRegressor_eq_scaled_auxiliaryResidual]
    filter_upwards [Lp.coeFn_smul ((‖V‖ ^ 2)⁻¹) V] with ω hω
    change ((‖V‖ ^ 2)⁻¹ • V) ω * T l ω = (‖V‖ ^ 2)⁻¹ * (V ω * T l ω)
    rw [hω]
    exact mul_assoc _ _ _
  apply (condExp_congr_ae (m := conditioningSpace W) he).trans
  apply (condExp_smul ((‖V‖ ^ 2)⁻¹) (fun ω => V ω * T l ω) (conditioningSpace W)).trans
  exact Filter.Eventually.of_forall fun ω => by
    change (‖V‖ ^ 2)⁻¹ * condExpOn μ (fun ω => V ω * T l ω) W ω =
      condExpOn μ (fun ω => V ω * T l ω) W ω / (∫ ω, V ω ^ 2 ∂μ)
    rw [hn, div_eq_mul_inv, mul_comm]

/-- Proposition 1's causal coefficient expansion under either correct-
specification alternative, for general control spaces. -/
theorem coefficient_eq_sum_weights [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) h.treatment_measurable)))]
    (hspec : CorrectSpecification G h) (j : k) :
    regressionCoefficient G h j = ∑ l, ∫ ω,
      weight G h.treatment_measurable W j l ω * conditionalEffect μ W Ypot l ω ∂μ := by
  let f := PopulationFWL.dualRegressor G (treatmentRegressors h.treatment_measurable) j
  have hf : MemLp (fun ω => f ω) 2 μ := Lp.memLp f
  have hfm : XMeasurable μ (fun ω => (D ω, W ω)) (fun ω => f ω) :=
    dualRegressor_measurable_pair G h.treatment_measurable h.controls_measurable hG j
  have hm := outcome_moment_decomposition h (fun ω => f ω) hf hfm
  have hb : (∫ ω, f ω * potentialMean μ W Ypot none ω ∂μ) = 0 :=
    baseline_moment_zero G h hG hspec j
  rw [hb, zero_add] at hm
  have hc : regressionCoefficient G h j = ∫ ω, f ω * observedOutcome D Ypot ω ∂μ := by
    rw [regressionCoefficient, PopulationFWL.coefficient_eq_inner_dualRegressor, L2.inner_def]
    change (∫ ω, outcomeLp h ω * f ω ∂μ) = _
    apply integral_congr_ae
    filter_upwards [(observedOutcome_memLp h).coeFn_toLp] with ω hω
    change outcomeLp h ω = observedOutcome D Ypot ω at hω
    rw [hω, mul_comm]
  rw [hc, hm]
  apply Finset.sum_congr rfl
  intro l _
  rw [effect_moment_eq_conditional_weight h (fun ω => f ω) hf l]
  have hp : {ω | D ω = some l}.indicator (fun ω => f ω) =ᵐ[μ]
      fun ω => f ω * treatmentRegressors (μ := μ) h.treatment_measurable l ω := by
    filter_upwards [treatmentRegressors_ae (μ := μ) h.treatment_measurable l] with ω hω
    by_cases hd : D ω = some l <;> simp [Set.indicator, hd, hω]
  have hw := condExp_congr_ae (m := conditioningSpace W) hp
  apply integral_congr_ae
  filter_upwards [hw] with ω hω
  change condExpOn μ ({ω | D ω = some l}.indicator (fun ω => f ω)) W ω =
    weight G h.treatment_measurable W j l ω at hω
  rw [hω]

/-- Goldsmith-Pinkham–Hull–Kolesár Proposition 1, equation (15): the coefficient
contains its own weighted conditional effect plus contamination from other arms. -/
theorem coefficient_eq_own_add_contamination [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} {W : Ω → WType} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) h.treatment_measurable)))]
    (hspec : CorrectSpecification G h) (j : k) :
    regressionCoefficient G h j =
      (∫ ω, weight G h.treatment_measurable W j j ω * conditionalEffect μ W Ypot j ω ∂μ) +
      ∑ l ∈ Finset.univ.erase j, ∫ ω,
        weight G h.treatment_measurable W j l ω * conditionalEffect μ W Ypot l ω ∂μ := by
  rw [coefficient_eq_sum_weights G h hG hspec j,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j), add_comm]

/-- Conditional probability of an active treatment, as an a.e. random variable. -/
noncomputable def propensity [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType) (j : k) : Ω → ℝ :=
  condExpOn μ (fun ω => treatmentRegressors (μ := μ) hD j ω) W

private theorem auxiliary_moment_eq_fittedValue [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k)
    (b : k → ℝ) (g : Lp ℝ 2 μ) (hg : XMeasurable μ W (fun ω => g ω))
    (hfit : PopulationFWL.auxiliaryResidual G (treatmentRegressors (μ := μ) hD) j =
      treatmentRegressors (μ := μ) hD j -
        PopulationFWL.predictor (treatmentRegressors (μ := μ) hD) b - g) :
    condExpOn μ (fun ω => PopulationFWL.auxiliaryResidual G
      (treatmentRegressors (μ := μ) hD) j ω * treatmentRegressors (μ := μ) hD l ω) W =ᵐ[μ]
      fun ω => ((if j = l then 1 else 0) - (g ω + b l)) * propensity (μ := μ) hD W l ω := by
  let T := treatmentRegressors (μ := μ) hD
  let f := fun ω => (if j = l then (1 : ℝ) else 0) - (g ω + b l)
  have he : (fun ω => PopulationFWL.auxiliaryResidual G T j ω * T l ω) =ᵐ[μ]
      f * (fun ω => T l ω) := by
    rw [hfit]
    filter_upwards [Lp.coeFn_sub (T j - PopulationFWL.predictor T b) g,
      Lp.coeFn_sub (T j) (PopulationFWL.predictor T b),
      PopulationFWL.coe_predictor_ae T b,
      Filter.eventually_all.mpr (treatmentRegressors_ae (μ := μ) hD)] with ω h₁ h₂ h₃ ht
    change (T j - PopulationFWL.predictor T b - g) ω * T l ω = f ω * T l ω
    rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃]
    have ht' (i : k) : T i ω = if D ω = some i then 1 else 0 := ht i
    simp_rw [ht']
    by_cases hd : D ω = some l
    · simp [hd, f, eq_comm]
      ring
    · simp [hd]
  have hf : MemLp f 2 μ := (memLp_const _).sub ((Lp.memLp g).add (memLp_const _))
  have hfm : XMeasurable μ W f :=
    aestronglyMeasurable_const.sub (hg.add aestronglyMeasurable_const)
  exact (condExp_congr_ae (m := conditioningSpace W) he).trans
    (condExp_mul_of_aestronglyMeasurable_left hfm
      (hf.integrable_mul (Lp.memLp (T l)))
      ((Lp.memLp (T l)).integrable (by norm_num)))

/-- The additive auxiliary fit exists, and evaluating it at the own-arm pattern
(all other indicators zero) or at another arm gives both displayed weight
formulas in Proposition 1. These evaluations do not condition on null events. -/
theorem weights_eq_fittedValues [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j : k) :
    ∃ b : k → ℝ, b j = 0 ∧ ∃ g ∈ G,
      PopulationFWL.auxiliaryResidual G (treatmentRegressors (μ := μ) hD) j =
        treatmentRegressors (μ := μ) hD j -
        PopulationFWL.predictor (treatmentRegressors (μ := μ) hD) b - g ∧
      (∀ l, weight G hD W j l =ᵐ[μ] fun ω =>
        ((if j = l then 1 else 0) - (g ω + b l)) * propensity (μ := μ) hD W l ω /
          (∫ ω, (PopulationFWL.auxiliaryResidual G
            (treatmentRegressors (μ := μ) hD) j ω) ^ 2 ∂μ)) := by
  obtain ⟨b, hbj, g, hg, hfit⟩ :=
    PopulationFWL.auxiliaryResidual_has_fit G (treatmentRegressors (μ := μ) hD) j
  refine ⟨b, hbj, g, hg, hfit, fun l => ?_⟩
  apply (weight_eq_auxiliaryResidual G hD W j l).trans
  filter_upwards [auxiliary_moment_eq_fittedValue G hD W j l b g (hG g hg) hfit] with ω hω
  rw [hω]

omit [DecidableEq k] in
private theorem propensity_bounds [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W) :
    ∀ᵐ ω ∂μ, (∀ j, 0 ≤ propensity (μ := μ) hD W j ω) ∧ ∑ j, propensity (μ := μ) hD W j ω ≤ 1 := by
  classical
  let T := treatmentRegressors (μ := μ) hD
  have ht (j : k) : Integrable (fun ω => T j ω) μ :=
    (Lp.memLp (T j)).integrable (by norm_num)
  have hnon (j : k) : 0 ≤ᵐ[μ] propensity (μ := μ) hD W j := by
    apply condExp_nonneg
    filter_upwards [treatmentRegressors_ae (μ := μ) hD j] with ω hω
    simp only [hω]
    split_ifs <;> norm_num
  have hsum : (fun ω => ∑ j, T j ω) ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [Filter.eventually_all.mpr (treatmentRegressors_ae (μ := μ) hD)] with ω hω
    dsimp [T]
    simp_rw [hω]
    cases D ω <;> simp
  have hc := condExp_mono (integrable_finset_sum _ (fun j _ => ht j))
    (integrable_const (1 : ℝ)) hsum (m := conditioningSpace W)
  have hs := condExp_finset_sum (s := Finset.univ) (fun j _ => ht j) (conditioningSpace W)
  have he : (fun ω => ∑ i, T i ω) = ∑ i, (fun ω => T i ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [he] at hc
  filter_upwards [Filter.eventually_all.mpr hnon, hc, hs] with ω hn hc hs
  refine ⟨hn, ?_⟩
  rw [condExp_const (conditioningSpace_le hW)] at hc
  simpa only [Finset.sum_apply] using hs.symm.le.trans hc

omit [Fintype k] in
private theorem treatment_product_ae [IsProbabilityMeasure μ]
    {D : Ω → Option k} (hD : Measurable D) (i l : k) :
    (fun ω => treatmentRegressors (μ := μ) hD i ω * treatmentRegressors (μ := μ) hD l ω) =ᵐ[μ]
      fun ω => (if i = l then 1 else 0) * treatmentRegressors (μ := μ) hD i ω := by
  filter_upwards [treatmentRegressors_ae (μ := μ) hD i, treatmentRegressors_ae (μ := μ) hD l]
    with ω hi hl
  by_cases hil : i = l
  · subst l; simp [hi]
  · have hd : ¬(D ω = some i ∧ D ω = some l) := by
      rintro ⟨hi, hl⟩
      exact hil (Option.some.inj (hi.symm.trans hl))
    simp only [hi, hl, if_neg hil, zero_mul]
    split_ifs <;> simp_all

omit [Fintype k] in
private theorem residual_conditionalMoment [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω)) (i l : k) :
    condExpOn μ (fun ω => PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD) i ω * treatmentRegressors (μ := μ) hD l ω) W =ᵐ[μ]
      fun ω => (if i = l then propensity (μ := μ) hD W i ω else 0) -
        G.starProjection (treatmentRegressors (μ := μ) hD i) ω * propensity (μ := μ) hD W l ω := by
  let T := treatmentRegressors (μ := μ) hD
  let q := G.starProjection (T i)
  have he : (fun ω => PopulationFWL.residualized G T i ω * T l ω) =ᵐ[μ]
      (fun ω => T i ω * T l ω) - (fun ω => q ω * T l ω) := by
    filter_upwards [Lp.coeFn_sub (T i) q] with ω hω
    change (T i - q) ω * T l ω = T i ω * T l ω - q ω * T l ω
    rw [hω, Pi.sub_apply, sub_mul]
  have hc := condExp_congr_ae (m := conditioningSpace W) he
  have hs := condExp_sub ((Lp.memLp (T i)).integrable_mul (Lp.memLp (T l)))
    ((Lp.memLp q).integrable_mul (Lp.memLp (T l))) (conditioningSpace W)
  have hp := condExp_mul_of_aestronglyMeasurable_left
    (hG q (G.starProjection_apply_mem _))
    ((Lp.memLp q).integrable_mul (Lp.memLp (T l)))
    ((Lp.memLp (T l)).integrable (by norm_num))
  have ht := (condExp_congr_ae (m := conditioningSpace W)
    (treatment_product_ae (μ := μ) hD i l)).trans
    (condExp_smul (if i = l then (1 : ℝ) else 0) (fun ω => T i ω) (conditioningSpace W))
  filter_upwards [hc, hs, hp, ht] with ω hc hs hp ht
  change μ[(fun ω => PopulationFWL.residualized G T i ω * T l ω) | conditioningSpace W] ω = _
  rw [hc]
  change μ[(fun ω => T i ω * T l ω) - (fun ω => q ω * T l ω) |
    conditioningSpace W] ω =
    μ[(fun ω => T i ω * T l ω) | conditioningSpace W] ω -
      μ[(fun ω => q ω * T l ω) | conditioningSpace W] ω at hs
  rw [hs]
  change μ[(fun ω => q ω * T l ω) | conditioningSpace W] ω =
    q ω * propensity (μ := μ) hD W l ω at hp
  change μ[(fun ω => T i ω * T l ω) | conditioningSpace W] ω =
    (if i = l then (1 : ℝ) else 0) * propensity (μ := μ) hD W i ω at ht
  rw [ht, hp]
  split_ifs <;> simp [q, T]

private theorem weight_eq_sum_conditionalMoments [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) (W : Ω → WType)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k) :
    weight G hD W j l =ᵐ[μ] fun ω => ∑ i,
      (⅟ (Matrix.gram ℝ (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD)))) j i *
        condExpOn μ (fun ω => PopulationFWL.residualized G
          (treatmentRegressors (μ := μ) hD) i ω * treatmentRegressors (μ := μ) hD l ω) W ω := by
  let T := treatmentRegressors (μ := μ) hD
  let R := PopulationFWL.residualized G T
  let a := fun i => (⅟ (Matrix.gram ℝ R)) j i
  have he : (fun ω => PopulationFWL.dualRegressor G T j ω * T l ω) =ᵐ[μ]
      ∑ i, a i • (fun ω => R i ω * T l ω) := by
    filter_upwards [PopulationFWL.coe_predictor_ae R a] with ω hω
    change PopulationFWL.predictor R a ω * T l ω = _
    rw [hω, Finset.sum_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hi (i : k) : Integrable (a i • (fun ω => R i ω * T l ω)) μ :=
    ((Lp.memLp (R i)).integrable_mul (Lp.memLp (T l))).smul (a i)
  have hs := condExp_finset_sum (s := Finset.univ) (fun i _ => hi i) (conditioningSpace W)
  have hc (i : k) := condExp_smul (μ := μ) (a i) (fun ω => R i ω * T l ω) (conditioningSpace W)
  apply (condExp_congr_ae (m := conditioningSpace W) he).trans
  apply hs.trans
  filter_upwards [Filter.eventually_all.mpr hc] with ω hω
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hω i

/-- Under correct propensity specification the weights are the inverse aggregate
residual covariance times the conditional categorical covariance. -/
theorem weight_eq_inverse_covariance [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (hp : ∀ i, ∃ g ∈ G, (fun ω => g ω) =ᵐ[μ] propensity (μ := μ) hD W i)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j l : k) :
    weight G hD W j l =ᵐ[μ] fun ω =>
      (⅟ (Matrix.gram ℝ (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD))) *
        MultipleTreatments.cellTreatmentCovariance
          (fun ω i => propensity (μ := μ) hD W i ω) ω) j l := by
  have he (i : k) : (fun ω => G.starProjection (treatmentRegressors (μ := μ) hD i) ω) =ᵐ[μ]
      propensity (μ := μ) hD W i := by
    obtain ⟨g, hg, he⟩ := hp i
    rw [projection_eq_conditionalMean G hW hG _ g hg he]
    exact he
  have hc (i : k) := residual_conditionalMoment G hD W hG i l
  apply (weight_eq_sum_conditionalMoments G hD W j l).trans
  filter_upwards [Filter.eventually_all.mpr he, Filter.eventually_all.mpr hc] with ω he hc
  simp only [Matrix.mul_apply, MultipleTreatments.cellTreatmentCovariance_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i, he i]

omit [Fintype k] in
/-- The residual Gram matrix is the expectation of the conditional categorical
covariance under propensity specification. Only aggregate nonsingularity is needed. -/
theorem residual_gram_eq_integral_covariance [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (hp : ∀ i, ∃ g ∈ G, (fun ω => g ω) =ᵐ[μ] propensity (μ := μ) hD W i) (i l : k) :
    Matrix.gram ℝ (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD)) i l =
      ∫ ω, MultipleTreatments.cellTreatmentCovariance
        (fun ω i => propensity (μ := μ) hD W i ω) ω i l ∂μ := by
  let T := treatmentRegressors (μ := μ) hD
  let R := PopulationFWL.residualized G T
  have he : inner ℝ (R i) (R l) = inner ℝ (R i) (T l) := by
    change inner ℝ (R i) (T l - G.starProjection (T l)) = _
    rw [inner_sub_right, PopulationFWL.residualized_inner_control G T i
      (G.starProjection_apply_mem _), sub_zero]
  rw [Matrix.gram_apply, he, L2.inner_def]
  change (∫ ω, T l ω * R i ω ∂μ) = _
  rw [show (fun ω => T l ω * R i ω) = (fun ω => R i ω * T l ω) from
    funext fun _ => mul_comm _ _,
    ← integral_condExp (conditioningSpace_le hW)]
  have hc := residual_conditionalMoment G hD W hG i l
  obtain ⟨g, hg, hgmean⟩ := hp i
  have heq := projection_eq_conditionalMean G hW hG (T i) g hg hgmean
  apply integral_congr_ae
  filter_upwards [hc, hgmean] with ω hc hm
  change condExpOn μ (fun ω => R i ω * T l ω) W ω = _
  rw [hc, heq, hm]
  rfl

omit [DecidableEq k] in
private theorem residual_gram_signs [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (hp : ∀ i, ∃ g ∈ G, (fun ω => g ω) =ᵐ[μ] propensity (μ := μ) hD W i) :
    (∀ i l, i ≠ l → Matrix.gram ℝ
      (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD)) i l ≤ 0) ∧
    (∀ i, 0 ≤ ∑ l, Matrix.gram ℝ
      (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD)) i l) := by
  classical
  let p := fun ω i => propensity (μ := μ) hD W i ω
  have hplp (i : k) : MemLp (fun ω => p ω i) 2 μ :=
    (Lp.memLp (treatmentRegressors (μ := μ) hD i)).condExp
  have hi (i l : k) :
      Integrable (fun ω => MultipleTreatments.cellTreatmentCovariance p ω i l) μ := by
    change Integrable (fun ω => (if i = l then p ω i else 0) - p ω i * p ω l) μ
    apply Integrable.sub
    · split_ifs
      · exact (hplp i).integrable (by norm_num)
      · exact integrable_zero _ _ _
    · exact (hplp i).integrable_mul (hplp l)
  constructor
  · intro i l hil
    rw [residual_gram_eq_integral_covariance G hD hW hG hp i l]
    apply integral_nonpos_of_ae
    filter_upwards [propensity_bounds (μ := μ) hD hW] with ω hω
    change (if i = l then p ω i else 0) - p ω i * p ω l ≤ 0
    rw [if_neg hil, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (hω.1 i) (hω.1 l))
  · intro i
    simp_rw [residual_gram_eq_integral_covariance G hD hW hG hp]
    rw [← integral_finset_sum _ (fun l _ => hi i l)]
    apply integral_nonneg_of_ae
    filter_upwards [propensity_bounds (μ := μ) hD hW] with ω hω
    change 0 ≤ ∑ l, ((if i = l then p ω i else 0) - p ω i * p ω l)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hn : 0 ≤ p ω i := hω.1 i
    have hs : ∑ l, p ω l ≤ 1 := hω.2
    nlinarith

private theorem categorical_own_weight_nonneg
    {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    [Invertible A] (hA : A.PosDef) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
    (hrow : ∀ i, 0 ≤ ∑ l, A i l) (p : k → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) (j : k) :
    0 ≤ (⅟ A * Matrix.of (fun i l => (if i = l then p i else 0) - p i * p l)) j j := by
  have hs : Aᵀ = A := hA.1
  have hi : (⅟ A)ᵀ = ⅟ A := by
    simpa only [hs] using (Matrix.transpose_invOf (A := A))
  have hbound (i : k) : (⅟ A) j i ≤ (⅟ A) j j := by
    have he := congrArg (fun M : Matrix k k ℝ => M i j) hi
    change (⅟ A) j i = (⅟ A) i j at he
    rw [he]
    exact invOf_apply_le_diag_of_posDef hA hoff hrow i j
  have hdiag : 0 ≤ (⅟ A) j j := invOf_nonneg_of_posDef hA hoff j j
  have hle : ∑ i, (⅟ A) j i * p i ≤ (⅟ A) j j := by
    calc
      _ ≤ ∑ i, (⅟ A) j j * p i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbound i) (hp i)
      _ = (⅟ A) j j * ∑ i, p i := (Finset.mul_sum _ _ _).symm
      _ ≤ (⅟ A) j j := by nlinarith
  have heq : (⅟ A * Matrix.of (fun i l => (if i = l then p i else 0) - p i * p l)) j j =
      p j * ((⅟ A) j j - ∑ i, (⅟ A) j i * p i) := by
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    ring
  rw [heq]
  exact mul_nonneg (hp j) (sub_nonneg.mpr hle)

/-- The own-treatment weight is nonnegative almost surely under correct
propensity specification (Proposition 1). This is not asserted under the
baseline-mean-only alternative. Boundary probabilities are allowed. -/
theorem weight_self_nonneg [IsProbabilityMeasure μ]
    (G : Submodule ℝ (Lp ℝ 2 μ)) [G.HasOrthogonalProjection]
    {D : Ω → Option k} (hD : Measurable D) {W : Ω → WType} (hW : Measurable W)
    (hG : ∀ g ∈ G, XMeasurable μ W (fun ω => g ω))
    (hp : ∀ i, ∃ g ∈ G, (fun ω => g ω) =ᵐ[μ] propensity (μ := μ) hD W i)
    [Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors (μ := μ) hD)))] (j : k) :
    0 ≤ᵐ[μ] weight G hD W j j := by
  let A := Matrix.gram ℝ (PopulationFWL.residualized G (treatmentRegressors (μ := μ) hD))
  have hA : A.PosDef := (Matrix.posSemidef_gram ℝ _).posDef_iff_isUnit.mpr
    (isUnit_of_invertible A)
  obtain ⟨hoff, hrow⟩ := residual_gram_signs G hD hW hG hp
  filter_upwards [weight_eq_inverse_covariance G hD hW hG hp j j,
    propensity_bounds (μ := μ) hD hW] with ω hw hpω
  rw [hw]
  exact categorical_own_weight_nonneg hA hoff hrow
    (fun i => propensity (μ := μ) hD W i ω) hpω.1 hpω.2 j

end HansenEconometrics.Applications.ContaminationBias

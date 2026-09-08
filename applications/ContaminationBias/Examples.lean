import applications.ContaminationBias.FiniteCells
import Mathlib.Probability.Distributions.Uniform

/-!
# Probability examples for contamination bias

Finite probability models instantiate the causal assumptions and the actual
population regression. The examples are proof obligations, not assumed moments.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace HansenEconometrics.Applications.ContaminationBias.Examples

private instance : MeasurableSpace (Fin 16) := ⊤
private instance : MeasurableSpace (Option (Fin 2)) := ⊤
private instance : MeasurableSingletonClass (Fin 16) := ⟨fun _ => trivial⟩
private instance : MeasurableSingletonClass (Option (Fin 2)) := ⟨fun _ => trivial⟩

/-- Sixteen equally likely observations, with two equally likely covariate cells. -/
noncomputable def sampleMeasure : Measure (Fin 16) := (PMF.uniformOfFintype (Fin 16)).toMeasure

instance : IsProbabilityMeasure sampleMeasure := by
  unfold sampleMeasure
  infer_instance

/-- The first eight points are cell `false`, the remaining eight cell `true`. -/
def covariate (ω : Fin 16) : Bool := decide (8 ≤ ω.val)

/-- Cell probabilities are `(1/4,1/4)` and `(1/2,1/4)` for the two active arms. -/
def assignment (ω : Fin 16) : Option (Fin 2) :=
  if ω.val < 2 ∨ (8 ≤ ω.val ∧ ω.val < 12) then some 0
  else if ω.val < 4 ∨ (12 ≤ ω.val ∧ ω.val < 14) then some 1 else none

/-- The first arm has zero effect; the second has effect one only in cell `true`. -/
def outcomes (a : Option (Fin 2)) (ω : Fin 16) : ℝ :=
  if a = some 1 ∧ covariate ω = true then 1 else 0

/-- Cell propensity table for the example. -/
noncomputable def cellPropensity (x : Bool) (j : Fin 2) : ℝ :=
  if j = 0 then (if x then 1 / 2 else 1 / 4) else 1 / 4

/-- Cell treatment-effect table for the example. -/
def cellEffect (x : Bool) (j : Fin 2) : ℝ := if j = 1 ∧ x = true then 1 else 0

private theorem sample_integral (f : Fin 16 → ℝ) :
    (∫ ω, f ω ∂sampleMeasure) = ∑ ω, (1 / 16 : ℝ) * f ω := by
  rw [integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro ω _
  simp [Measure.real, sampleMeasure, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton ω), PMF.uniformOfFintype_apply]

private theorem sample_memLp (f : Fin 16 → ℝ) : MemLp f 2 sampleMeasure :=
  ⟨(measurable_of_countable f).stronglyMeasurable.aestronglyMeasurable,
    eLpNorm_lt_top_of_finite⟩

private theorem covariate_measurable (f : Bool → ℝ) :
    XMeasurable sampleMeasure covariate (fun ω => f (covariate ω)) := by
  have hx : @Measurable (Fin 16) Bool (conditioningSpace covariate) inferInstance covariate :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_of_countable f).comp hx).stronglyMeasurable.aestronglyMeasurable

/-- Every primitive causal hypothesis holds in the finite sample model. -/
theorem causalModel : PotentialOutcomeModel sampleMeasure assignment covariate outcomes := by
  apply PotentialOutcomeModel.of_covariateMeasurable
    (measurable_of_countable _) (measurable_of_countable _) (fun _ => sample_memLp _)
  intro a
  exact covariate_measurable (fun x => if a = some 1 ∧ x = true then 1 else 0)

private theorem mean_outcome (a : Option (Fin 2)) :
    potentialMean sampleMeasure covariate outcomes a =ᵐ[sampleMeasure] outcomes a :=
  condExp_of_aestronglyMeasurable' (conditioningSpace_le (measurable_of_countable covariate))
    (covariate_measurable (fun x => if a = some 1 ∧ x = true then 1 else 0))
    Integrable.of_finite

/-- The effect table is derived from conditional potential-outcome means. -/
theorem effect_version (j : Fin 2) :
    conditionalEffect sampleMeasure covariate outcomes j =ᵐ[sampleMeasure]
      fun ω => cellEffect (covariate ω) j := by
  filter_upwards [mean_outcome (some j), mean_outcome none] with ω h₁ h₀
  change potentialMean sampleMeasure covariate outcomes (some j) ω -
    potentialMean sampleMeasure covariate outcomes none ω = _
  rw [h₁, h₀]
  simp [outcomes, cellEffect]

/-- The propensity table follows from conditional expectations of assignment. -/
theorem propensity_version (j : Fin 2) :
    propensity (μ := sampleMeasure) (measurable_of_countable assignment) covariate j
      =ᵐ[sampleMeasure]
      fun ω => cellPropensity (covariate ω) j := by
  apply (condExp_congr_ae (m := conditioningSpace covariate)
    (treatmentRegressors_ae (μ := sampleMeasure) (measurable_of_countable assignment) j)).trans
  apply condExpOn_eq_of_finite_fiber_integrals (measurable_of_countable covariate)
    Integrable.of_finite Integrable.of_finite (covariate_measurable (fun x => cellPropensity x j))
  intro x
  have hs : MeasurableSet {ω | covariate ω = x} :=
    measurable_of_countable covariate (measurableSet_singleton x)
  rw [← integral_indicator hs, ← integral_indicator hs,
    sample_integral, sample_integral]
  have hn : (none : Option (Fin 2)) ≠ some 1 := by decide
  fin_cases j <;> cases x <;>
    norm_num [Fin.sum_univ_succ, Set.indicator, covariate, assignment, cellPropensity, hn]

/-- The covariate cells each have probability one half. -/
@[simp] theorem cell_mass (x : Bool) : cellMass sampleMeasure covariate x = 1 / 2 := by
  have hs : MeasurableSet {ω | covariate ω = x} :=
    measurable_of_countable covariate (measurableSet_singleton x)
  have he : cellMass sampleMeasure covariate x =
      ∫ ω, {ω | covariate ω = x}.indicator (fun _ => (1 : ℝ)) ω ∂sampleMeasure := by
    rw [integral_indicator hs, setIntegral_const]
    simp [cellMass]
  rw [he, sample_integral]
  cases x <;> norm_num [Fin.sum_univ_succ, Set.indicator, covariate]

/-- The residual covariance is nonsingular despite different propensities
across the two cells. -/
theorem aggregate_covariance :
    MultipleTreatments.residualTreatmentCovariance
      (cellMass sampleMeasure covariate) cellPropensity =
        !![(7 / 32 : ℝ), -3 / 32; -3 / 32, 3 / 16] := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    norm_num [MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply,
      Fintype.sum_bool, cell_mass, MultipleTreatments.cellTreatmentCovariance, cellPropensity]

private theorem covariance_leftInverse :
    !![(64 / 11 : ℝ), 32 / 11; 32 / 11, 224 / 33] *
      MultipleTreatments.residualTreatmentCovariance
        (cellMass sampleMeasure covariate) cellPropensity = 1 := by
  rw [aggregate_covariance]
  ext i l
  fin_cases i <;> fin_cases l <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable instance : Invertible (MultipleTreatments.residualTreatmentCovariance
    (cellMass sampleMeasure covariate) cellPropensity) :=
  invertibleOfLeftInverse _ _ covariance_leftInverse

noncomputable instance : Invertible (Matrix.gram ℝ
    (PopulationFWL.residualized (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable covariate))
      (treatmentRegressors (measurable_of_countable assignment)))) :=
  (saturated_residual_gram_eq (measurable_of_countable assignment)
    (measurable_of_countable covariate) cellPropensity propensity_version).symm ▸ inferInstance

/-- Nonzero contamination in an actual population regression: the first arm
has no effect anywhere, yet its coefficient is minus one eleventh. -/
theorem nonzero_contamination :
    regressionCoefficient (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable covariate)) causalModel 0 = -1 / 11 := by
  rw [populationCoefficient_eq_simultaneousCoefficient causalModel
    cellPropensity cellEffect propensity_version effect_version]
  unfold MultipleTreatments.simultaneousCoefficient
  rw [invOf_eq_left_inv covariance_leftInverse]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fintype.sum_bool,
    cell_mass, MultipleTreatments.cellTreatmentCovariance, cellPropensity, cellEffect]

/-- A boundary design: nobody receives active treatment in the first cell. -/
def boundaryAssignment (ω : Fin 16) : Option (Fin 2) :=
  if covariate ω then assignment ω else none

/-- Boundary propensity table, with both active probabilities zero in one cell. -/
noncomputable def boundaryPropensity (x : Bool) (j : Fin 2) : ℝ :=
  if x then cellPropensity x j else 0

private theorem boundary_propensity_version (j : Fin 2) :
    propensity (μ := sampleMeasure) (measurable_of_countable boundaryAssignment) covariate j
      =ᵐ[sampleMeasure] fun ω => boundaryPropensity (covariate ω) j := by
  apply (condExp_congr_ae (m := conditioningSpace covariate)
    (treatmentRegressors_ae (μ := sampleMeasure)
      (measurable_of_countable boundaryAssignment) j)).trans
  apply condExpOn_eq_of_finite_fiber_integrals (measurable_of_countable covariate)
    Integrable.of_finite Integrable.of_finite
    (covariate_measurable (fun x => boundaryPropensity x j))
  intro x
  have hs : MeasurableSet {ω | covariate ω = x} :=
    measurable_of_countable covariate (measurableSet_singleton x)
  rw [← integral_indicator hs, ← integral_indicator hs, sample_integral, sample_integral]
  have hn : (none : Option (Fin 2)) ≠ some 1 := by decide
  fin_cases j <;> cases x <;>
    norm_num [Fin.sum_univ_succ, Set.indicator, covariate, boundaryAssignment,
      assignment, cellPropensity, boundaryPropensity, hn]

private theorem boundary_leftInverse :
    !![(12 : ℝ), 8; 8, 16] * MultipleTreatments.residualTreatmentCovariance
      (cellMass sampleMeasure covariate) boundaryPropensity = 1 := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply,
      Fintype.sum_bool, cell_mass, MultipleTreatments.cellTreatmentCovariance,
      cellPropensity, boundaryPropensity]

noncomputable instance : Invertible (MultipleTreatments.residualTreatmentCovariance
    (cellMass sampleMeasure covariate) boundaryPropensity) :=
  invertibleOfLeftInverse _ _ boundary_leftInverse

noncomputable instance : Invertible (Matrix.gram ℝ
    (PopulationFWL.residualized (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable covariate))
      (treatmentRegressors (measurable_of_countable boundaryAssignment)))) :=
  (saturated_residual_gram_eq (measurable_of_countable boundaryAssignment)
    (measurable_of_countable covariate) boundaryPropensity boundary_propensity_version).symm ▸
      inferInstance

/-- Own-weight nonnegativity applies at boundary probabilities with an
invertible aggregate covariance, without imposing cellwise overlap. -/
theorem boundary_own_weight_nonnegative (j : Fin 2) :
    boundaryPropensity false j = 0 ∧
      0 ≤ᵐ[sampleMeasure] weight (saturatedControls (μ := sampleMeasure)
        (measurable_of_countable covariate))
        (measurable_of_countable boundaryAssignment) covariate j j := by
  refine ⟨rfl, ?_⟩
  exact weight_self_nonneg _ (measurable_of_countable boundaryAssignment)
    (measurable_of_countable covariate)
    (saturatedControls_measurable (measurable_of_countable covariate))
    (saturatedControls_contain_propensity (measurable_of_countable boundaryAssignment)
      (measurable_of_countable covariate)) j

/-- An intercept-only control space, represented by one saturated cell. -/
def interceptCovariate (_ : Fin 16) : Unit := ()

private noncomputable def marginalPropensity (_ : Unit) (j : Fin 2) : ℝ :=
  if j = 0 then 3 / 8 else 1 / 4

private theorem marginal_propensity_version (j : Fin 2) :
    propensity (μ := sampleMeasure) (measurable_of_countable assignment) interceptCovariate j
      =ᵐ[sampleMeasure] fun ω => marginalPropensity (interceptCovariate ω) j := by
  apply (condExp_congr_ae (m := conditioningSpace interceptCovariate)
    (treatmentRegressors_ae (μ := sampleMeasure)
      (measurable_of_countable assignment) j)).trans
  apply condExpOn_eq_of_finite_fiber_integrals (measurable_of_countable interceptCovariate)
    Integrable.of_finite Integrable.of_finite aestronglyMeasurable_const
  intro x
  have hs : MeasurableSet {ω | interceptCovariate ω = x} :=
    measurable_of_countable interceptCovariate (measurableSet_singleton x)
  rw [← integral_indicator hs, ← integral_indicator hs, sample_integral, sample_integral]
  have hn : (none : Option (Fin 2)) ≠ some 1 := by decide
  fin_cases j <;> cases x <;>
    norm_num [Fin.sum_univ_succ, Set.indicator, interceptCovariate, assignment,
      marginalPropensity, hn]
  · change 16 * ((1 / 16 : ℝ) * (3 / 8)) = 3 / 8
    norm_num
  · change 16 * ((1 / 16 : ℝ) * (1 / 4)) = 1 / 4
    norm_num

private theorem intercept_mass (x : Unit) : cellMass sampleMeasure interceptCovariate x = 1 := by
  cases x
  simp [cellMass, interceptCovariate]

private theorem intercept_leftInverse :
    !![(16 / 3 : ℝ), 8 / 3; 8 / 3, 20 / 3] *
      MultipleTreatments.residualTreatmentCovariance
        (cellMass sampleMeasure interceptCovariate) marginalPropensity = 1 := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two,
      MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply,
      intercept_mass, MultipleTreatments.cellTreatmentCovariance, marginalPropensity]

private noncomputable instance : Invertible (MultipleTreatments.residualTreatmentCovariance
    (cellMass sampleMeasure interceptCovariate) marginalPropensity) :=
  invertibleOfLeftInverse _ _ intercept_leftInverse

noncomputable instance : Invertible (Matrix.gram ℝ
    (PopulationFWL.residualized (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable interceptCovariate))
      (treatmentRegressors (measurable_of_countable assignment)))) :=
  (saturated_residual_gram_eq (measurable_of_countable assignment)
    (measurable_of_countable interceptCovariate) marginalPropensity
    marginal_propensity_version).symm ▸ inferInstance

/-- Constant potential outcomes with baseline zero. The observed covariate is
assignment itself, so its propensity scores are indicators, not intercepts. -/
def baselineOnlyOutcomes (a : Option (Fin 2)) (_ : Fin 16) : ℝ :=
  if a = none then 0 else if a = some 0 then 1 else 2

/-- A model in which the baseline-mean branch holds and the propensity branch fails. -/
theorem baselineOnlyModel :
    PotentialOutcomeModel sampleMeasure assignment assignment baselineOnlyOutcomes :=
  PotentialOutcomeModel.of_covariateMeasurable (measurable_of_countable assignment)
    (measurable_of_countable assignment) (fun _ => sample_memLp _)
    (fun _ => aestronglyMeasurable_const)

private theorem intercept_measurable_assignment (g : Lp ℝ 2 sampleMeasure)
    (hg : g ∈ saturatedControls (μ := sampleMeasure)
      (measurable_of_countable interceptCovariate)) :
    XMeasurable sampleMeasure assignment (fun ω => g ω) := by
  have hle : conditioningSpace interceptCovariate ≤ conditioningSpace assignment :=
    conditioningSpace_le_of_factor (f := fun (_ : Option (Fin 2)) => ()) measurable_const rfl
  exact (saturatedControls_measurable (measurable_of_countable interceptCovariate) g hg).mono hle

/-- The full specification disjunction is nonvacuous: this model satisfies only
its baseline-mean alternative, with an identified treatment coefficient. -/
theorem baseline_only_specification :
    CorrectSpecification (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable interceptCovariate)) baselineOnlyModel ∧
    ¬(∀ j, ∃ g ∈ saturatedControls (μ := sampleMeasure)
      (measurable_of_countable interceptCovariate), (fun ω => g ω) =ᵐ[sampleMeasure]
        propensity (μ := sampleMeasure) (measurable_of_countable assignment) assignment j) := by
  let G := saturatedControls (μ := sampleMeasure) (measurable_of_countable interceptCovariate)
  let T := treatmentRegressors (μ := sampleMeasure) (measurable_of_countable assignment)
  constructor
  · apply Or.inr
    refine ⟨0, G.zero_mem, ?_⟩
    have he : baselineOnlyOutcomes none = (0 : Fin 16 → ℝ) := by
      funext ω
      simp [baselineOnlyOutcomes]
    rw [potentialMean, he, condExpOn, condExp_zero]
    exact Lp.coeFn_zero ℝ 2 sampleMeasure
  · intro hp
    obtain ⟨g, hg, hgp⟩ := hp 0
    have ht : XMeasurable sampleMeasure assignment (fun ω => T 0 ω) := by
      have hm : @Measurable (Fin 16) (Option (Fin 2))
          (conditioningSpace assignment) inferInstance assignment :=
        measurable_iff_comap_le.mpr le_rfl
      have hf := ((measurable_of_countable
        (fun a : Option (Fin 2) => if a = some 0 then (1 : ℝ) else 0)).comp hm).stronglyMeasurable
      have hfm := hf.aestronglyMeasurable (μ := sampleMeasure)
      exact hfm.congr (treatmentRegressors_ae (μ := sampleMeasure)
        (measurable_of_countable assignment) 0).symm
    have he := condExp_of_aestronglyMeasurable'
      (conditioningSpace_le (measurable_of_countable assignment)) ht
      ((Lp.memLp (T 0)).integrable (by norm_num))
    have hgT : g = T 0 := Lp.ext (hgp.trans he)
    have hmem : T 0 ∈ G := hgT ▸ hg
    have hz := PopulationFWL.dualRegressor_inner_control G T 0 hmem
    rw [PopulationFWL.dualRegressor_inner_regressor] at hz
    norm_num at hz

/-- The causal decomposition is instantiated through the baseline-only branch,
not merely restated with a hypothetical specification assumption. -/
theorem baseline_only_decomposition (j : Fin 2) :
    regressionCoefficient (saturatedControls (μ := sampleMeasure)
      (measurable_of_countable interceptCovariate)) baselineOnlyModel j =
      ∑ l, ∫ ω, weight (saturatedControls (μ := sampleMeasure)
        (measurable_of_countable interceptCovariate))
        (measurable_of_countable assignment) assignment j l ω *
          conditionalEffect sampleMeasure assignment baselineOnlyOutcomes l ω ∂sampleMeasure :=
  coefficient_eq_sum_weights _ baselineOnlyModel intercept_measurable_assignment
    baseline_only_specification.1 j

end HansenEconometrics.Applications.ContaminationBias.Examples

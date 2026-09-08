import applications.ContaminationBias
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite-cell specializations of contamination bias

This module connects actual saturated population regression to the existing
`MultipleTreatments` matrix API. Cell propensity/effect functions are versions
of conditional moments. Zero-mass cells need no arbitrary division by mass.
-/

open MeasureTheory
open scoped ENNReal Matrix

namespace HansenEconometrics.Applications.ContaminationBias

variable {Ω c k : Type*} [MeasurableSpace Ω]
variable [Fintype c] [MeasurableSpace c] [MeasurableSingletonClass c]
variable [Fintype k] [DecidableEq k]
variable [MeasurableSpace (Option k)] [MeasurableSingletonClass (Option k)]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Probability mass of a covariate cell. -/
noncomputable def cellMass (μ : Measure Ω) (W : Ω → c) (x : c) : ℝ :=
  μ.real {ω | W ω = x}

private theorem integral_cellFunction {W : Ω → c} (hW : Measurable W) (f : c → ℝ) :
    (∫ ω, f (W ω) ∂μ) = ∑ x, cellMass μ W x * f x := by
  have hf : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [← integral_map hW.aemeasurable hf.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cellMass, Measure.real, Measure.map_apply hW (measurableSet_singleton x),
    smul_eq_mul]
  congr 2

omit [Fintype k] in
/-- Saturated regression residual covariance is exactly the finite-cell matrix
already used in `MultipleTreatments`. `hp` only chooses cell versions of the
conditional treatment probabilities. -/
theorem saturated_residual_gram_eq {D : Ω → Option k} (hD : Measurable D)
    {W : Ω → c} (hW : Measurable W) (p : c → k → ℝ)
    (hp : ∀ j, propensity (μ := μ) hD W j =ᵐ[μ] fun ω => p (W ω) j) :
    Matrix.gram ℝ (PopulationFWL.residualized (saturatedControls (μ := μ) hW)
      (treatmentRegressors hD)) =
      MultipleTreatments.residualTreatmentCovariance (cellMass μ W) p := by
  ext i l
  rw [residual_gram_eq_integral_covariance _ hD hW
    (saturatedControls_measurable hW) (saturatedControls_contain_propensity hD hW)]
  have he : (fun ω => MultipleTreatments.cellTreatmentCovariance
      (fun ω j => propensity (μ := μ) hD W j ω) ω i l) =ᵐ[μ]
      fun ω => MultipleTreatments.cellTreatmentCovariance p (W ω) i l := by
    filter_upwards [hp i, hp l] with ω hi hl
    simp [MultipleTreatments.cellTreatmentCovariance, hi, hl]
  rw [integral_congr_ae he, integral_cellFunction hW
    (fun x => MultipleTreatments.cellTreatmentCovariance p x i l)]
  simp [MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply]

/-- The finite-cell weights incorporate cell mass. This identity remains valid
at zero-mass cells and never divides by their mass. -/
theorem simultaneousWeight_eq_mass_mul_weight {D : Ω → Option k} (hD : Measurable D)
    {W : Ω → c} (hW : Measurable W) (p : c → k → ℝ)
    (hp : ∀ j, propensity (μ := μ) hD W j =ᵐ[μ] fun ω => p (W ω) j)
    [Invertible (MultipleTreatments.residualTreatmentCovariance (cellMass μ W) p)] (j l : k) :
    letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized
        (saturatedControls (μ := μ) hW) (treatmentRegressors hD))) :=
      (saturated_residual_gram_eq hD hW p hp).symm ▸ inferInstance
    (fun ω => MultipleTreatments.simultaneousWeight (cellMass μ W) p j l (W ω)) =ᵐ[μ]
      fun ω => cellMass μ W (W ω) * weight (saturatedControls (μ := μ) hW) hD W j l ω := by
  letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized
      (saturatedControls (μ := μ) hW) (treatmentRegressors hD))) :=
    (saturated_residual_gram_eq hD hW p hp).symm ▸ inferInstance
  have hw := weight_eq_inverse_covariance (saturatedControls (μ := μ) hW) hD hW
    (saturatedControls_measurable hW) (saturatedControls_contain_propensity hD hW) j l
  filter_upwards [hw, Filter.eventually_all.mpr hp] with ω hw hpω
  rw [hw]
  simp only [Matrix.invOf_eq_nonsing_inv, saturated_residual_gram_eq hD hW p hp,
    MultipleTreatments.simultaneousWeight]
  simp [Matrix.mul_apply, MultipleTreatments.cellTreatmentCovariance, hpω]

/-- The treatment coefficient of the actual saturated least-squares problem
is the existing simultaneous-regression coefficient. Causal effects and
propensities enter only as versions of the model's conditional moments. -/
theorem populationCoefficient_eq_simultaneousCoefficient
    {D : Ω → Option k} {W : Ω → c} {Ypot : Option k → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (p τ : c → k → ℝ)
    (hp : ∀ j, propensity (μ := μ) h.treatment_measurable W j =ᵐ[μ] fun ω => p (W ω) j)
    (hτ : ∀ j, conditionalEffect μ W Ypot j =ᵐ[μ] fun ω => τ (W ω) j)
    [Invertible (MultipleTreatments.residualTreatmentCovariance (cellMass μ W) p)] :
    letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized
        (saturatedControls (μ := μ) h.controls_measurable)
        (treatmentRegressors h.treatment_measurable))) :=
      (saturated_residual_gram_eq h.treatment_measurable h.controls_measurable p hp).symm ▸
        inferInstance
    regressionCoefficient (saturatedControls (μ := μ) h.controls_measurable) h =
      MultipleTreatments.simultaneousCoefficient (cellMass μ W) p τ := by
  let G := saturatedControls (μ := μ) h.controls_measurable
  have hΓ := saturated_residual_gram_eq h.treatment_measurable h.controls_measurable p hp
  letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors h.treatment_measurable))) := hΓ.symm ▸ inferInstance
  funext j
  rw [coefficient_eq_sum_weights G h (saturatedControls_measurable h.controls_measurable)
    (Or.inl (saturatedControls_contain_propensity h.treatment_measurable h.controls_measurable)),
    MultipleTreatments.simultaneousCoefficient_eq_sum_weights]
  apply Finset.sum_congr rfl
  intro l _
  have hw := weight_eq_inverse_covariance G h.treatment_measurable h.controls_measurable
    (saturatedControls_measurable h.controls_measurable)
    (saturatedControls_contain_propensity h.treatment_measurable h.controls_measurable) j l
  have he : (fun ω => weight G h.treatment_measurable W j l ω *
      conditionalEffect μ W Ypot l ω) =ᵐ[μ]
      fun ω => ((⅟ (MultipleTreatments.residualTreatmentCovariance (cellMass μ W) p) *
        MultipleTreatments.cellTreatmentCovariance p (W ω)) j l) * τ (W ω) l := by
    filter_upwards [hw, Filter.eventually_all.mpr hp, hτ l] with ω hw hpω hτ
    rw [hw, hτ]
    simp only [Matrix.invOf_eq_nonsing_inv]
    rw [show Matrix.gram ℝ (PopulationFWL.residualized G
      (treatmentRegressors h.treatment_measurable)) = _ from hΓ]
    simp [Matrix.mul_apply, MultipleTreatments.cellTreatmentCovariance, hpω]
  rw [integral_congr_ae he, integral_cellFunction h.controls_measurable
    (fun x => ((⅟ (MultipleTreatments.residualTreatmentCovariance (cellMass μ W) p) *
      MultipleTreatments.cellTreatmentCovariance p x) j l) * τ x l)]
  apply Finset.sum_congr rfl
  intro x _
  simp only [MultipleTreatments.simultaneousWeight, mul_assoc]

omit [MeasurableSpace Ω] [MeasurableSpace c] [MeasurableSingletonClass c]
  [Fintype k] [DecidableEq k] [MeasurableSpace (Option k)]
  [MeasurableSingletonClass (Option k)] [IsProbabilityMeasure μ] in
private theorem oneArm_coefficient (m p y0 y1 : c → ℝ)
    [Invertible (MultipleTreatments.residualTreatmentCovariance m (fun x (_ : Fin 1) => p x))] :
    MultipleTreatments.simultaneousCoefficient m (fun x (_ : Fin 1) => p x)
      (fun x _ => y1 x - y0 x) 0 = Angrist1998.cellRegressionCoefficient m p y0 y1 := by
  let A := MultipleTreatments.residualTreatmentCovariance m (fun x (_ : Fin 1) => p x)
  have ha : A 0 0 = ∑ x, Angrist1998.overlapWeight m p x := by
    simp only [A, MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, MultipleTreatments.cellTreatmentCovariance_apply_self,
      Angrist1998.overlapWeight, mul_assoc]
  have hainv : (⅟ A) 0 0 = (A 0 0)⁻¹ := by
    simp [Matrix.invOf_eq_nonsing_inv, Matrix.inv_subsingleton]
  rw [Angrist1998.cellRegressionCoefficient_eq_overlapWeightedTreatmentEffect]
  unfold MultipleTreatments.simultaneousCoefficient
  change (⅟ A *ᵥ _) 0 = _
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, MultipleTreatments.cellTreatmentCovariance_apply_self]
  rw [hainv, ha]
  unfold Angrist1998.overlapWeightedTreatmentEffect Angrist1998.cellTreatmentEffect
  simp only [Angrist1998.overlapWeight, mul_assoc, div_eq_mul_inv]
  exact mul_comm _ _
omit [Fintype k] [DecidableEq k] [MeasurableSpace (Option k)]
  [MeasurableSingletonClass (Option k)] in
/-- With one active arm, the actual saturated population coefficient is
Angrist's binary-regression coefficient. Its overlap denominator is positive,
so the old algebraic ratio now has an identified regression interpretation. -/
theorem populationCoefficient_eq_Angrist
    [MeasurableSpace (Option (Fin 1))] [MeasurableSingletonClass (Option (Fin 1))]
    {D : Ω → Option (Fin 1)} {W : Ω → c} {Ypot : Option (Fin 1) → Ω → ℝ}
    (h : PotentialOutcomeModel μ D W Ypot) (p y0 y1 : c → ℝ)
    (hp : ∀ j, propensity (μ := μ) h.treatment_measurable W j =ᵐ[μ] fun ω => p (W ω))
    (hτ : ∀ j, conditionalEffect μ W Ypot j =ᵐ[μ] fun ω => y1 (W ω) - y0 (W ω))
    [Invertible (MultipleTreatments.residualTreatmentCovariance
      (cellMass μ W) (fun x (_ : Fin 1) => p x))] :
    letI : Invertible (Matrix.gram ℝ (PopulationFWL.residualized
        (saturatedControls (μ := μ) h.controls_measurable)
        (treatmentRegressors h.treatment_measurable))) :=
      (saturated_residual_gram_eq h.treatment_measurable h.controls_measurable
        (fun x (_ : Fin 1) => p x) hp).symm ▸ inferInstance
    0 < ∑ x, Angrist1998.overlapWeight (cellMass μ W) p x ∧
      regressionCoefficient (saturatedControls h.controls_measurable) h 0 =
        Angrist1998.cellRegressionCoefficient (cellMass μ W) p y0 y1 := by
  let G := saturatedControls (μ := μ) h.controls_measurable
  let R := PopulationFWL.residualized G (treatmentRegressors h.treatment_measurable)
  have hΓ := saturated_residual_gram_eq h.treatment_measurable h.controls_measurable
    (fun x (_ : Fin 1) => p x) hp
  letI : Invertible (Matrix.gram ℝ R) := hΓ.symm ▸ inferInstance
  constructor
  · have hpos : (Matrix.gram ℝ R).PosDef :=
      (Matrix.posSemidef_gram ℝ R).posDef_iff_isUnit.mpr (isUnit_of_invertible _)
    have hd : 0 < Matrix.gram ℝ R 0 0 := hpos.diag_pos
    rw [show Matrix.gram ℝ R = _ from hΓ] at hd
    simpa only [MultipleTreatments.residualTreatmentCovariance, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, MultipleTreatments.cellTreatmentCovariance_apply_self,
      Angrist1998.overlapWeight, mul_assoc] using hd
  · have he := populationCoefficient_eq_simultaneousCoefficient h
      (fun x (_ : Fin 1) => p x) (fun x _ => y1 x - y0 x) hp hτ
    exact (congrFun he 0).trans (oneArm_coefficient (cellMass μ W) p y0 y1)

end HansenEconometrics.Applications.ContaminationBias

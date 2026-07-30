import applications.NavjeevanPintoSantos2026.Banach

/-!
# Anti-vacuity examples

This file constructs concrete models satisfying every clause of `MemTheta0`.  Its purpose is
to rule out vacuous identification results caused by an accidentally empty `Theta0`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

noncomputable section

/-- Evaluation of a Boolean response type at a Boolean instrument. -/
def exampleEv (t : Bool → Bool) (z : Bool) : Bool := t z

/-- Selection of the potential outcome corresponding to a Boolean treatment. -/
def examplePo (y : Bool → ℝ) (t : Bool) : ℝ := y t

/-- A concrete unobservable state with every Boolean and real coordinate equal to zero. -/
def exampleState : Unobs (Bool → ℝ) (Bool → Bool) Bool Unit :=
  (fun _ => 0, fun _ => false, false, ())

/-- The Dirac law at `exampleState`. -/
def exampleQ : Measure (Unobs (Bool → ℝ) (Bool → Bool) Bool Unit) :=
  Measure.dirac exampleState

/-- A second state differing only in its unrealized outcome under treatment `true`. -/
def exampleState' : Unobs (Bool → ℝ) (Bool → Bool) Bool Unit :=
  (fun t => if t then 1 else 0, fun _ => false, false, ())

/-- The Dirac law at `exampleState'`. -/
def exampleQ' : Measure (Unobs (Bool → ℝ) (Bool → Bool) Bool Unit) :=
  Measure.dirac exampleState'

instance exampleQ_isProbability : IsProbabilityMeasure exampleQ := by
  unfold exampleQ
  infer_instance

instance exampleQ'_isProbability : IsProbabilityMeasure exampleQ' := by
  unfold exampleQ'
  infer_instance

/-- A common dominating measure for the two observationally equivalent example laws. -/
def exampleMu : Measure (Unobs (Bool → ℝ) (Bool → Bool) Bool Unit) :=
  (1 / 2 : ℝ≥0∞) • exampleQ + (1 / 2 : ℝ≥0∞) • exampleQ'

/-- The common dominating measure is itself a probability measure, as required by
Assumption 2.2(ii). -/
instance exampleMu_isProbability : IsProbabilityMeasure exampleMu := by
  rw [isProbabilityMeasure_iff]
  rw [exampleMu, Measure.add_apply _ _ Set.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← two_mul]
  rw [one_div]
  exact ENNReal.mul_inv_cancel
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top

/-- The raw representatives of the canonical `L¹(exampleMu)` Banach density space. -/
def exampleQcal :
    Set (Unobs (Bool → ℝ) (Bool → Bool) Bool Unit → ℝ) :=
  {f | Integrable f exampleMu}

/-- A concrete realization of Assumption 2.2(iii): the Banach space is
`L¹(exampleMu)` itself and the admissible set is the whole space. -/
noncomputable def exampleBanachModel :
    BanachDensityModel
      (QSpace :=
        Unobs (Bool → ℝ) (Bool → Bool) Bool Unit →₁[exampleMu] ℝ)
      exampleMu exampleQcal where
  admissible := Set.univ
  convex_admissible := convex_univ
  closed_admissible := isClosed_univ
  toL1 := ContinuousLinearMap.id ℝ _
  toL1_injective := Function.injective_id
  realizes := by
    intro f
    constructor
    · intro hf
      refine ⟨hf.toL1 f, Set.mem_univ _, ?_⟩
      simpa using hf.coeFn_toL1.symm
    · rintro ⟨q, -, hfq⟩
      exact (L1.integrable_coeFn q).congr hfq.symm

/-- The degenerate conditional instrument law matching `exampleState`. -/
def examplePZX : Kernel Unit Bool :=
  Kernel.const Unit (Measure.dirac false)

private theorem example_liftKernel :
    liftKernel (Ys := Bool → ℝ) (Ts := Bool → Bool) examplePZX =
      Kernel.const ((Bool → ℝ) × (Bool → Bool) × Unit) (Measure.dirac false) := by
  ext w A hA
  rfl

private theorem example_condIndep
    (s : Unobs (Bool → ℝ) (Bool → Bool) Bool Unit) (hz : zproj s = false) :
    (Measure.dirac s).map (fun u => (wproj u, zproj u)) =
      ((Measure.dirac s).map wproj) ⊗ₘ
        liftKernel (Ys := Bool → ℝ) (Ts := Bool → Bool) examplePZX := by
  rw [Measure.map_dirac, Measure.map_dirac, example_liftKernel, Measure.compProd_const,
    Measure.dirac_prod_dirac, hz]

/-- A concrete witness that all five clauses defining `Theta0` are jointly satisfiable. -/
theorem theta0_nonempty_example :
    exampleQ ∈ Theta0 exampleQ (exampleQ.map (obs exampleEv examplePo))
      (obs exampleEv examplePo) examplePZX Set.univ := by
  refine
    { isProb := by
        unfold exampleQ
        infer_instance
      induces := rfl
      condIndep := ?_
      ac := Measure.AbsolutelyContinuous.rfl
      density := ⟨densityOf exampleQ exampleQ, Set.mem_univ _, Filter.EventuallyEq.rfl⟩ }
  exact example_condIndep exampleState rfl

/-- Two distinct laws in the same `Theta0`, differing only in an unrealized outcome. -/
theorem theta0_two_distinct_example :
    exampleQ ≠ exampleQ' ∧
      exampleQ ∈ Theta0 exampleMu (exampleQ.map (obs exampleEv examplePo))
        (obs exampleEv examplePo) examplePZX exampleQcal ∧
      exampleQ' ∈ Theta0 exampleMu (exampleQ.map (obs exampleEv examplePo))
        (obs exampleEv examplePo) examplePZX exampleQcal := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hpoint := congrArg
      (fun m : Measure (Unobs (Bool → ℝ) (Bool → Bool) Bool Unit) =>
        m {s | s.1 true = 0}) h
    simp [exampleQ, exampleQ', exampleState, exampleState'] at hpoint
  · refine
      { isProb := by
          unfold exampleQ
          infer_instance
        induces := rfl
        condIndep := ?_
        ac := ?_
        density :=
          ⟨densityOf exampleMu exampleQ, Measure.integrable_toReal_rnDeriv,
            Filter.EventuallyEq.rfl⟩ }
    · exact example_condIndep exampleState rfl
    · exact
        (Measure.absolutelyContinuous_smul
          (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)).add_right
            ((1 / 2 : ℝ≥0∞) • exampleQ')
  · refine
      { isProb := by
          unfold exampleQ'
          infer_instance
        induces := ?_
        condIndep := ?_
        ac := ?_
        density :=
          ⟨densityOf exampleMu exampleQ', Measure.integrable_toReal_rnDeriv,
            Filter.EventuallyEq.rfl⟩ }
    · simp [exampleQ, exampleQ', exampleState, exampleState', obs, realizedOutcome,
        realizedTreatment, exampleEv, examplePo]
    · exact example_condIndep exampleState' rfl
    · exact
        (Measure.absolutelyContinuous_smul
          (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)).add_right'
            ((1 / 2 : ℝ≥0∞) • exampleQ)

/-- Assumption 4.1(ii) is non-vacuous in the concrete Banach model: every
`L¹(exampleMu)` density is interior because the admissible set is the whole space. -/
theorem example_hasInteriorDensity :
    HasInteriorDensity exampleBanachModel
      (exampleQ.map (obs exampleEv examplePo))
      (obs exampleEv examplePo) examplePZX := by
  obtain ⟨-, hQ, -⟩ := theta0_two_distinct_example
  refine ⟨exampleQ, hQ, densityL1 exampleMu exampleQ, ?_, ?_⟩
  · simp [exampleBanachModel]
  · simpa [exampleBanachModel, densityL1] using
      (Measure.integrable_toReal_rnDeriv
        (μ := exampleQ) (ν := exampleMu)).coeFn_toL1.symm

/-- **`Identified` is a genuine restriction**, not something that holds automatically.

The two witnesses of `theta0_two_distinct_example` are observationally equivalent — they
induce the same law of `(Y, T, Z, X)` — but differ in the *unrealized* potential outcome
`Y*(1)`, which is never observed because both types are never-takers. Taking
`ℓ(Y*, T*, X) = Y*(1)` therefore gives a parameter that is **not** identified.

This is the anti-vacuity check that matters for Theorem 4.1: without it, `Identified` might
have been true of every `ℓ`, which would make the sufficiency direction content-free. -/
theorem not_identified_example :
    ¬ Identified exampleMu (exampleQ.map (obs exampleEv examplePo))
      (obs exampleEv examplePo) examplePZX exampleQcal (fun w => w.1 true) := by
  intro hid
  obtain ⟨-, hQ, hQ'⟩ := theta0_two_distinct_example
  have h := hid.2 exampleQ hQ exampleQ' hQ'
  simp [lam, exampleQ, exampleQ', exampleState, exampleState', wproj] at h

/-- The constant-one functional is identified on the nontrivial example `Theta0`. -/
theorem identified_example :
    Identified exampleMu (exampleQ.map (obs exampleEv examplePo))
      (obs exampleEv examplePo) examplePZX exampleQcal (fun _ => 1) := by
  constructor
  · intro Q hQ
    letI := hQ.isProb
    simp
  · intro Q₁ hQ₁ Q₂ hQ₂
    letI := hQ₁.isProb
    letI := hQ₂.isProb
    simp [lam]

end

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

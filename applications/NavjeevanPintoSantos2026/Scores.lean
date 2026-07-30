import applications.NavjeevanPintoSantos2026.Banach
import applications.NavjeevanPintoSantos2026.Tau
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Admissible scores

The paper's score class is

`𝒮_Q = {s ∈ L∞(Q_{Y*T*X}) : s · dQ/dμ ∈ 𝐐}`.

This file records that definition against `BanachDensityModel`.  Essential boundedness is
measured under the `(Y*, T*, X)` marginal of `Q`, as in the paper; no globally bounded
representative is required.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Scores

variable {T Z X Ys Ts QSpace : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace] [CompleteSpace QSpace]
  {μ : Measure (Unobs Ys Ts Z X)}
  {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- The score class `𝒮_Q` from p. 1108, as an unbundled predicate suitable for
`PairingAtom`.

The first conjunct is the paper's marginal `L∞(Q_{Y*T*X})` condition.  The existential
witness says that `s · dQ/dμ` is represented in the Banach density space `𝐐`; it need not
belong to the admissible density set `𝒬`, since it is a direction rather than a density. -/
def AdmissibleScore
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (Q : Measure (Unobs Ys Ts Z X)) (s : Ys × Ts × X → ℝ) : Prop :=
  MemLp s ∞ (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ∧
    ∃ q : QSpace, (fun x => s (wproj x) * densityOf μ Q x) =ᵐ[μ]
      fun x => model.toL1 q x

namespace AdmissibleScore

variable {model : BanachDensityModel (QSpace := QSpace) μ Qcal}
  {Q : Measure (Unobs Ys Ts Z X)} {s : Ys × Ts × X → ℝ}

/-- The marginal `L∞` half of admissibility. -/
theorem memLp_top (hs : AdmissibleScore model Q s) :
    MemLp s ∞ (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) :=
  hs.1

/-- The score-density direction has a representative in `𝐐`. -/
theorem exists_rep (hs : AdmissibleScore model Q s) :
    ∃ q : QSpace, (fun x => s (wproj x) * densityOf μ Q x) =ᵐ[μ]
      fun x => model.toL1 q x :=
  hs.2

/-- A chosen `𝐐` representative of the score-density direction. -/
noncomputable def rep (hs : AdmissibleScore model Q s) : QSpace :=
  hs.exists_rep.choose

/-- The chosen representative realizes the raw score-density direction. -/
theorem represents (hs : AdmissibleScore model Q s) :
    (fun x => s (wproj x) * densityOf μ Q x) =ᵐ[μ]
      fun x => model.toL1 hs.rep x :=
  hs.exists_rep.choose_spec

/-- An admissible score is integrable under the marginal law. -/
theorem integrable_marginal [IsProbabilityMeasure Q]
    (hs : AdmissibleScore model Q s) :
    Integrable s (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) := by
  letI : IsProbabilityMeasure
      (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) :=
    Measure.isProbabilityMeasure_map measurable_wproj.aemeasurable
  exact hs.memLp_top.integrable (by simp)

/-- Pull marginal integrability back to the full latent law. -/
theorem integrable_comp_wproj [IsProbabilityMeasure Q]
    (hs : AdmissibleScore model Q s) :
    Integrable (fun x : Unobs Ys Ts Z X => s (wproj x)) Q :=
  hs.integrable_marginal.comp_measurable measurable_wproj

/-- The raw score-density direction is integrable under the dominating measure. -/
theorem integrable_mul_density [SigmaFinite μ] [IsProbabilityMeasure Q]
    (hs : AdmissibleScore model Q s) (hQac : Q ≪ μ) :
    Integrable (fun x => s (wproj x) * densityOf μ Q x) μ := by
  have h := (integrable_toReal_rnDeriv_mul_iff hQac).2 hs.integrable_comp_wproj
  simpa only [densityOf, mul_comm] using h

/-- Essential boundedness in a form suitable for the positivity step of Lemma A.3.

The constant is strictly positive, and the inequality is transferred from the marginal law
to `μ` only on the support of `dQ/dμ`, which is exactly all that multiplication by the
density requires. -/
theorem exists_ae_bound [SigmaFinite μ] [IsProbabilityMeasure Q]
    (hs : AdmissibleScore model Q s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᵐ x ∂μ, densityOf μ Q x ≠ 0 → |s (wproj x)| ≤ C := by
  have htop : eLpNormEssSup s
      (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) < ∞ := by
    simpa only [eLpNorm_exponent_top] using hs.memLp_top.eLpNorm_lt_top
  obtain ⟨C, hC⟩ :=
    (eLpNormEssSup_lt_top_iff_isBoundedUnder.mp htop)
  have hCmarg :
      ∀ᵐ w ∂Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X), ‖s w‖₊ ≤ C :=
    hC
  have hCQ : ∀ᵐ x ∂Q, ‖s (wproj x)‖₊ ≤ C :=
    ae_of_ae_map measurable_wproj.aemeasurable hCmarg
  have hCμ : ∀ᵐ x ∂μ, Q.rnDeriv μ x ≠ 0 → ‖s (wproj x)‖₊ ≤ C :=
    Q.ae_rnDeriv_ne_zero_imp_of_ae μ hCQ
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hCμ] with x hx hdx
  have hrn : Q.rnDeriv μ x ≠ 0 := by
    intro hzero
    apply hdx
    simp [densityOf, hzero]
  have hnorm := hx hrn
  calc
    |s (wproj x)| = ‖s (wproj x)‖₊ := by
      rfl
    _ ≤ C := by exact_mod_cast hnorm
    _ ≤ (C : ℝ) + 1 := by linarith

/-- Multiplication by an admissible score preserves integrability under its law. -/
theorem integrable_mul [IsProbabilityMeasure Q]
    (hs : AdmissibleScore model Q s)
    {f : Unobs Ys Ts Z X → ℝ} (hf : Integrable f Q) :
    Integrable (fun x => f x * s (wproj x)) Q := by
  have hsQ : MemLp (fun x : Unobs Ys Ts Z X => s (wproj x)) ∞ Q :=
    hs.memLp_top.comp_of_map measurable_wproj.aemeasurable
  exact hf.mul_of_top_left hsQ

/-- A score pulled back to latent states is measurable with respect to the information
generated by `wproj`. -/
theorem cond_aestronglyMeasurable
    (hs : AdmissibleScore model Q s) :
    AEStronglyMeasurable[MeasurableSpace.comap wproj inferInstance]
      (fun x : Unobs Ys Ts Z X => s (wproj x)) Q := by
  obtain ⟨g, hg, hsg⟩ := hs.memLp_top.aestronglyMeasurable
  refine ⟨g ∘ wproj, hg.comp_measurable (comap_measurable wproj), ?_⟩
  exact ae_of_ae_map measurable_wproj.aemeasurable hsg

/-- Score directions are closed under scalar multiplication. -/
theorem smul (hs : AdmissibleScore model Q s) (c : ℝ) :
    AdmissibleScore model Q (c • s) := by
  refine ⟨hs.memLp_top.const_smul c, c • hs.rep, ?_⟩
  have hrep := hs.represents
  have hcoe := Lp.coeFn_smul c (model.toL1 hs.rep)
  filter_upwards [hrep, hcoe] with x hx hcx
  simp only [Pi.smul_apply, smul_eq_mul] at hcx ⊢
  calc
    c * s (wproj x) * densityOf μ Q x =
        c * (s (wproj x) * densityOf μ Q x) := by ring
    _ = c * model.toL1 hs.rep x := by rw [hx]
    _ = (c • model.toL1 hs.rep) x := hcx.symm
    _ = model.toL1 (c • hs.rep) x := by rw [map_smul]

/-- Score directions for a fixed law are closed under addition. -/
theorem add {t : Ys × Ts × X → ℝ}
    (hs : AdmissibleScore model Q s) (ht : AdmissibleScore model Q t) :
    AdmissibleScore model Q (s + t) := by
  refine ⟨hs.memLp_top.add ht.memLp_top, hs.rep + ht.rep, ?_⟩
  have hsrep := hs.represents
  have htrep := ht.represents
  have hcoe := Lp.coeFn_add (model.toL1 hs.rep) (model.toL1 ht.rep)
  filter_upwards [hsrep, htrep, hcoe] with x hsx htx hcx
  simp only [Pi.add_apply] at hcx ⊢
  calc
    (s (wproj x) + t (wproj x)) * densityOf μ Q x =
        s (wproj x) * densityOf μ Q x + t (wproj x) * densityOf μ Q x := by ring
    _ = model.toL1 hs.rep x + model.toL1 ht.rep x := by rw [hsx, htx]
    _ = (model.toL1 hs.rep + model.toL1 ht.rep) x := hcx.symm
    _ = model.toL1 (hs.rep + ht.rep) x := by rw [map_add]

/-- The constant-one multiplier is admissible for every member of `Θ₀`. -/
theorem one
    {P : Measure (Obs T Z X)} {obsMap : Unobs Ys Ts Z X → Obs T Z X}
    {PZX : Kernel X Z}
    (hQ : Q ∈ Theta0 μ P obsMap PZX Qcal) :
    AdmissibleScore model Q (fun _ => 1) := by
  letI : IsProbabilityMeasure Q := hQ.isProb
  letI : IsProbabilityMeasure
      (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) :=
    Measure.isProbabilityMeasure_map measurable_wproj.aemeasurable
  obtain ⟨q, -, hdq⟩ := model.exists_density_rep_ae hQ
  refine ⟨memLp_top_const 1, q, ?_⟩
  filter_upwards [hdq] with x hx
  simpa only [one_mul] using hx

/-- Every paper-admissible `(Q,s)` pair supplies a generator of the topology `τ`. -/
noncomputable def toPairingAtom
    {P : Measure (Obs T Z X)} {obsMap : Unobs Ys Ts Z X → Obs T Z X}
    {PZX : Kernel X Z}
    (hQ : Q ∈ Theta0 μ P obsMap PZX Qcal)
    (hs : AdmissibleScore model Q s) :
    PairingAtom μ P obsMap PZX Qcal (AdmissibleScore model) := by
  letI : IsProbabilityMeasure Q := hQ.isProb
  exact
    { Q := Q
      hQ := hQ
      s := s
      hs := hs
      cond_aestronglyMeasurable := hs.cond_aestronglyMeasurable
      mul_integrable := by
        intro f
        exact hs.integrable_mul (f.2 Q hQ) }

end AdmissibleScore

end Scores

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

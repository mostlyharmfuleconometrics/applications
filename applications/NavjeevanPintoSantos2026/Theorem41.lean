import applications.NavjeevanPintoSantos2026.Perturbation
import applications.NavjeevanPintoSantos2026.Scores
import applications.NavjeevanPintoSantos2026.Tau

/-!
# Theorem 4.1 — identification and weak closure

Navjeevan–Pinto–Santos (2026), p. 1108:

> If Assumptions 2.1, 2.2, and 4.1 hold, then `λ_{Q₀}` is identified if and only if `ℓ`
> belongs to the `τ`-closure of `R`.

This module assembles the exact measure-theoretic and functional-analytic layers:

* `CommonIntegrable` is the common `L¹` domain on which the paper's pairings are linear.
* `AdmissibleScore` is the paper's class
  `𝒮_Q = {s ∈ L∞(Q_{Y*T*X}) : s dQ/dμ ∈ 𝐐}`.
* `InTauClosure` is actual closure in Mathlib's `WeakBilin` topology; its relative-space
  bridge identifies it with closure in the paper's
  `B' = span (R ∪ {ℓ})`.
* `exists_perturbation_mem_theta0_with_lam` is Lemma A.3 with its base law constructed
  from each finite separating functional and Assumption 4.1(ii).

The finite-support presentation of the pairing span is converted to Lemma A.3's finite
list below.  The conversion preserves evaluation exactly, so no functional is added or
lost.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Theorem41

variable {T Z X Ys Ts QSpace : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace] [CompleteSpace QSpace]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX]
  {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

local notation "W" => Ys × Ts × X
local notation "U" => Unobs Ys Ts Z X
local notation "E" => CommonIntegrable μ P (obs ev po) PZX Qcal

/-- Convert the free finite-support presentation of a pairing into the finite collection
consumed by Lemma A.3. -/
private noncomputable def pairingData
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (b : PairingSpace μ P (obs ev po) PZX Qcal (AdmissibleScore model)) :
    List (ℝ × (W → ℝ) × Measure U) :=
  b.support.toList.map fun a => (b a, a.s, a.Q)

omit [StandardBorelSpace Z] [Nonempty Z] [IsMarkovKernel PZX] in
/-- Evaluation is unchanged by the `Finsupp`-to-list conversion. -/
private theorem pairingData_eval
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (b : PairingSpace μ P (obs ev po) PZX Qcal (AdmissibleScore model))
    (f : E) :
    ((pairingData model b).map fun p =>
      p.1 * ∫ u, f.1 (wproj u) * p.2.1 (wproj u) ∂p.2.2).sum =
        tauPairing (AdmissibleScore model) f b := by
  rw [tauPairing_apply]
  simp [pairingData, Finsupp.sum]

omit [StandardBorelSpace Z] [Nonempty Z] [IsMarkovKernel PZX] in
/-- Every entry produced by `pairingData` is a paper-admissible score paired with a law
in the identified set. -/
private theorem pairingData_admissible
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (b : PairingSpace μ P (obs ev po) PZX Qcal (AdmissibleScore model)) :
    ∀ p ∈ pairingData model b,
      p.2.2 ∈ Theta0 μ P (obs ev po) PZX Qcal ∧
        AdmissibleScore model p.2.2 p.2.1 := by
  intro p hp
  simp only [pairingData, List.mem_map, Finset.mem_toList] at hp
  obtain ⟨a, -, rfl⟩ := hp
  exact ⟨a.hQ, a.hs⟩

private theorem pairingAtom_Yop_eq_charge
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (a : PairingAtom μ P (obs ev po) PZX Qcal (AdmissibleScore model))
    (g : Obs T Z X → ℝ) (hg : Integrable g P) :
    (∫ u, Yop ev po PZX g (wproj u) * a.s (wproj u) ∂a.Q) =
      ∫ u, g (obs ev po u) * a.s (wproj u) ∂a.Q := by
  letI : IsProbabilityMeasure a.Q := a.hQ.isProb
  have hgQ : Integrable (fun u => g (obs ev po u)) a.Q :=
    integrable_comp_obs hev hpo a.hQ g hg
  have hprod : Integrable
      (fun u => g (obs ev po u) * a.s (wproj u)) a.Q :=
    a.hs.integrable_mul hgQ
  have hpull := condExp_mul_of_aestronglyMeasurable_right
    a.cond_aestronglyMeasurable hprod hgQ
  have hcond := condExpOn_obs_eq_Yop hev hpo a.hQ g hg
  calc
    (∫ u, Yop ev po PZX g (wproj u) * a.s (wproj u) ∂a.Q) =
        ∫ u, condExpOn a.Q (fun v => g (obs ev po v)) wproj u *
          a.s (wproj u) ∂a.Q := by
      apply integral_congr_ae
      filter_upwards [hcond] with u hu
      rw [hu]
    _ = ∫ u, condExpOn a.Q
          (fun v => g (obs ev po v) * a.s (wproj v)) wproj u ∂a.Q :=
      integral_congr_ae hpull.symm
    _ = ∫ u, g (obs ev po u) * a.s (wproj u) ∂a.Q :=
      integral_condExp measurable_wproj.comap_le

/-- **Equation (54)** (p. 1120): if a pairing annihilates the range of `Y`, then its
finite conditional charge vanishes in the weak form used by Lemma A.3. -/
theorem chargeVanishes_of_annihilates_RSubmodule
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (b : PairingSpace μ P (obs ev po) PZX Qcal (AdmissibleScore model))
    (hkill :
      ∀ r ∈ RSubmodule (μ := μ) (P := P) (PZX := PZX) (Qcal := Qcal) hev hpo,
        tauPairing (AdmissibleScore model) r b = 0) :
    ChargeVanishes P (obs ev po) (pairingData model b) := by
  have hkillgen :
      ∀ kappa : {k : Obs T Z X → ℝ // Integrable k P},
        tauPairing (AdmissibleScore model) (yopCommon hev hpo kappa) b = 0 :=
    (annihilates_RSubmodule_iff (AdmissibleScore model) hev hpo b).1 hkill
  intro g hg
  simp only [pairingData, List.map_map]
  calc
    (b.support.toList.map fun a =>
        b a * ∫ u, g (obs ev po u) * a.s (wproj u) ∂a.Q).sum =
      (b.support.toList.map fun a =>
        b a * ∫ u, Yop ev po PZX g (wproj u) * a.s (wproj u) ∂a.Q).sum := by
      congr 1
      apply List.map_congr_left
      intro a _
      rw [pairingAtom_Yop_eq_charge model hev hpo a g hg]
    _ = tauPairing (AdmissibleScore model)
        (yopCommon hev hpo ⟨g, hg⟩) b := by
      rw [tauPairing_apply]
      simp [Finsupp.sum, yopCommon]
    _ = 0 := hkillgen ⟨g, hg⟩

/-- **Theorem 4.1, sufficiency** (p. 1108).

The two-term pairing `⟨·,1⟩_{Q₁} - ⟨·,1⟩_{Q₂}` annihilates `R`, because Corollary A.1
and the tower property make the expectation of every `Y(κ)` depend only on `P`.  Weak
closure therefore makes it annihilate `ℓ`. -/
theorem theorem41_if
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (ell : E)
    (hclosure : InTauClosure (AdmissibleScore model) hev hpo ell) :
    Identified μ P (obs ev po) PZX Qcal ell.1 := by
  classical
  constructor
  · exact ell.2
  · intro Q₁ h₁ Q₂ h₂
    let a₁ : PairingAtom μ P (obs ev po) PZX Qcal (AdmissibleScore model) :=
      (AdmissibleScore.one (model := model) h₁).toPairingAtom h₁
    let a₂ : PairingAtom μ P (obs ev po) PZX Qcal (AdmissibleScore model) :=
      (AdmissibleScore.one (model := model) h₂).toPairingAtom h₂
    let b : PairingSpace μ P (obs ev po) PZX Qcal (AdmissibleScore model) :=
      Finsupp.single a₁ 1 + Finsupp.single a₂ (-1)
    have hb : tauPairing (AdmissibleScore model) ell b = 0 := by
      rw [inTauClosure_iff_annihilator] at hclosure
      apply hclosure b
      rw [annihilates_RSubmodule_iff]
      intro kappa
      rw [tauPairing_apply]
      dsimp only [b]
      rw [Finsupp.sum_add_index (by simp) (by intros; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      simp only [one_mul, neg_one_mul, a₁, a₂, AdmissibleScore.toPairingAtom,
        yopCommon, Subtype.coe_mk, mul_one]
      rw [integral_Yop_eq_integral hev hpo h₁ kappa.1 kappa.2,
        integral_Yop_eq_integral hev hpo h₂ kappa.1 kappa.2]
      ring
    rw [tauPairing_apply] at hb
    dsimp only [b] at hb
    rw [Finsupp.sum_add_index (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at hb
    simp only [one_mul, neg_one_mul, a₁, a₂, AdmissibleScore.toPairingAtom,
      mul_one] at hb
    simpa [lam] using sub_eq_zero.mp hb

/-- **Theorem 4.1, necessity** (p. 1108).

An annihilating pairing yields condition (76) by equation (54).  Lemma A.3 constructs,
from that finite pairing and the interior law, data-dependent laws `Qᵃ,Q̃ ∈ Θ₀` whose
parameter difference is `η B(ℓ)`.  Identification forces that difference to vanish. -/
theorem theorem41_only_if [SigmaFinite μ] [IsProbabilityMeasure P]
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hinterior : HasInteriorDensity model P (obs ev po) PZX)
    (ell : E)
    (hid : Identified μ P (obs ev po) PZX Qcal ell.1) :
    InTauClosure (AdmissibleScore model) hev hpo ell := by
  rw [inTauClosure_iff_annihilator]
  intro b hkill
  have hdata := pairingData_admissible model b
  have hvanish :=
    chargeVanishes_of_annihilates_RSubmodule model hev hpo b hkill
  obtain ⟨Qa, hQa, Qpert, hQpert, η, hη, -, hshift⟩ :=
    exists_perturbation_mem_theta0_with_lam
      (measurable_obs hev hpo) model hinterior (pairingData model b)
      hdata hvanish ell.1 ell.2
  have heq : lam ell.1 Qpert = lam ell.1 Qa := hid.2 Qpert hQpert Qa hQa
  rw [heq] at hshift
  have hzero' :
      η * ((pairingData model b).map fun p =>
        p.1 * ∫ x, ell.1 (wproj x) * p.2.1 (wproj x) ∂p.2.2).sum = 0 := by
    linarith
  have heval :
      ((pairingData model b).map fun p =>
        p.1 * ∫ x, ell.1 (wproj x) * p.2.1 (wproj x) ∂p.2.2).sum = 0 :=
    (mul_eq_zero.mp hzero').resolve_left hη.ne'
  rw [pairingData_eval model b ell] at heval
  exact heval

/-- **Theorem 4.1** (p. 1108): under Assumption 4.1, identification is equivalent to
membership in the `τ`-closure of the range `R`. -/
theorem theorem41 [SigmaFinite μ] [IsProbabilityMeasure P]
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hinterior : HasInteriorDensity model P (obs ev po) PZX)
    (ell : W → ℝ)
    (hell : IntegrableOnTheta μ P (obs ev po) PZX Qcal ell) :
    Identified μ P (obs ev po) PZX Qcal ell ↔
      InTauClosure (AdmissibleScore model) hev hpo ⟨ell, hell⟩ :=
  ⟨theorem41_only_if model hev hpo hinterior ⟨ell, hell⟩,
    fun hclosure => theorem41_if model hev hpo ⟨ell, hell⟩ hclosure⟩

end Theorem41

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

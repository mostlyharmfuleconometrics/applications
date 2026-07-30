import applications.NavjeevanPintoSantos2026.Scores
import applications.NavjeevanPintoSantos2026.IdentifiedSet
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Lemma A.3 — the perturbation construction

Navjeevan–Pinto–Santos (2026), pp. 1126–1127:

> Let Assumptions 2.1, 2.2, and 4.1(ii) hold, and suppose a finite collection
> `{s_j, Q_j}_{j=1}^J` with `s_j ∈ 𝒮_{Q_j}` and `Q_j ∈ Θ₀` satisfies
> `P( ∑_j E_{Q_j}[s_j(Y*, T*, X) | Y, T, Z, X] = 0 ) = 1`.   (76)
> Then there is `Q^a ∈ Θ₀` and `η > 0` such that the measure `Q̄` given by
> `Q̄(A) ≡ Q^a(A) + η ∑_j E_{Q_j}[s_j(Y*, T*, X) 1{(Y*, T*, Z, X) ∈ A}]`
> belongs to `Θ₀`.

This is the engine of Theorem 4.1's necessity direction: given a functional in `ℬ`
annihilating `R` but not `ℓ`, it manufactures two elements of `Θ₀` whose `λ` values differ,
contradicting identification.

## Assumption 4.1(ii)

The paper's proof opens by invoking Assumption 4.1(ii) — some `dQ/dμ` lies in the *interior*
of `𝒬` in the Banach space `𝐐` — and uses it to absorb the perturbation while keeping the
density admissible.  `BanachDensityModel` and `HasInteriorDensity` state that assumption
directly.  The proof below constructs `Qᵃ` from the interior law and the finite input
collection, then obtains the admissible perturbation from an actual norm ball.

## Regularity of the multipliers

`AdmissibleScore` follows the paper exactly: `s_j` is essentially bounded under the
`(Y*,T*,X)` marginal of `Q_j`, and `s_j dQ_j/dμ` has a representative in `𝐐`.  In
particular, the implementation neither chooses a globally bounded version nor assumes that
the Radon–Nikodym density is bounded.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

section Perturbation

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- Condition (76) (p. 1126): `∑_j c_j E_{Q_j}[s_j(Y*, T*, X) | Y, T, Z, X] = 0`, `P`-a.s.

Stated in the equivalent weak form: the charge integrates to zero against every
`g ∈ L¹(P)`. By the defining property of conditional expectation this says exactly that the
sum of conditional expectations vanishes `P`-almost surely, and it is the form that
Theorem 4.1's necessity direction produces from "the functional annihilates `R`" — see
equation (54), p. 1120. -/
def ChargeVanishes
    (P : Measure (Obs T Z X)) (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) : Prop :=
  ∀ g : Obs T Z X → ℝ, Integrable g P →
    (data.map fun p => p.1 * ∫ s, g (obsMap s) * p.2.1 (wproj s) ∂p.2.2).sum = 0

/-- The density of the perturbation: `∑_j c_j s_j(Y*, T*, X) dQ_j/dμ`. -/
noncomputable def perturbationDensity
    (μ : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (s : Unobs Ys Ts Z X) : ℝ :=
  (data.map fun p => p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s).sum

/-- The perturbed measure `Q̄` of Lemma A.3, presented through its density with respect to
`μ`: `dQ̄/dμ = dQ^a/dμ + η ∑_j c_j s_j dQ_j/dμ`. -/
noncomputable def perturbedMeasure
    (μ Qa : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) (η : ℝ) :
    Measure (Unobs Ys Ts Z X) :=
  μ.withDensity fun s => ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s)

variable {obsMap : Unobs Ys Ts Z X → Obs T Z X}

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- The perturbed measure is absolutely continuous with respect to `μ`. -/
theorem perturbedMeasure_ac
    (Qa : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) (η : ℝ) :
    perturbedMeasure μ Qa data η ≪ μ :=
  withDensity_absolutelyContinuous _ _

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem integrable_perturbationDensity [SigmaFinite μ]
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdint : ∀ p ∈ data,
      Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ) :
    Integrable (perturbationDensity μ data) μ := by
  induction data with
  | nil =>
      change Integrable (fun _ => 0) μ
      exact integrable_zero _ _ _
  | cons p data ih =>
      have hp_mem : p ∈ p :: data := by simp
      have htail {q} (hq : q ∈ data) : q ∈ p :: data := by simp [hq]
      have hhead : Integrable
          (fun s => p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s) μ := by
        simpa only [mul_assoc] using (hdint p hp_mem).const_mul p.1
      have htail_int := ih (fun q hq => hdint q (htail hq))
      have hdensity_cons : perturbationDensity μ (p :: data) = fun s =>
          p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s
            + perturbationDensity μ data s := by
        funext s
        simp [perturbationDensity]
      rw [hdensity_cons]
      exact hhead.add htail_int

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem exists_perturbation_rep
    {QSpace : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [CompleteSpace QSpace]
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hscore : ∀ p ∈ data, AdmissibleScore model p.2.2 p.2.1) :
    ∃ qh : QSpace, perturbationDensity μ data =ᵐ[μ] fun x => model.toL1 qh x := by
  induction data with
  | nil =>
      refine ⟨0, ?_⟩
      have hzero := Lp.coeFn_zero (α := Unobs Ys Ts Z X) (E := ℝ) (p := (1 : ℝ≥0∞))
        (μ := μ)
      filter_upwards [hzero] with x hx
      simpa [perturbationDensity] using hx.symm
  | cons p data ih =>
      have hp_mem : p ∈ p :: data := by simp
      have htail {q} (hq : q ∈ data) : q ∈ p :: data := by simp [hq]
      obtain ⟨qh, hqh⟩ := ih (fun q hq => hscore q (htail hq))
      have hp := (hscore p hp_mem).represents
      refine ⟨p.1 • (hscore p hp_mem).rep + qh, ?_⟩
      have hsmul := Lp.coeFn_smul p.1 (model.toL1 (hscore p hp_mem).rep)
      have hadd := Lp.coeFn_add
        (p.1 • model.toL1 (hscore p hp_mem).rep) (model.toL1 qh)
      filter_upwards [hp, hqh, hsmul, hadd] with x hpx hqhx hsmulx haddx
      simp only [perturbationDensity, List.map_cons, List.sum_cons, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hsmulx haddx ⊢
      rw [map_add, map_smul, haddx, hsmulx, ← hpx, ← hqhx]
      simp only [perturbationDensity, mul_assoc]

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem exists_supporting_measure
    {QSpace : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [CompleteSpace QSpace]
    [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    {Qi : Measure (Unobs Ys Ts Z X)}
    (hQi : Qi ∈ Theta0 μ P obsMap PZX Qcal)
    {qi : QSpace} (hqi : qi ∈ interior model.admissible)
    (hdi : densityOf μ Qi =ᵐ[μ] fun x => model.toL1 qi x)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data,
      p.2.2 ∈ Theta0 μ P obsMap PZX Qcal ∧ AdmissibleScore model p.2.2 p.2.1) :
    ∃ Qa q,
      Qa ∈ Theta0 μ P obsMap PZX Qcal ∧
      q ∈ interior model.admissible ∧
      densityOf μ Qa =ᵐ[μ] (fun x => model.toL1 q x) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, |η| < δ →
        ∀ᵐ x ∂μ, 0 ≤ densityOf μ Qa x + η * perturbationDensity μ data x := by
  induction data with
  | nil =>
      refine ⟨Qi, qi, hQi, hqi, hdi, 1, by norm_num, ?_⟩
      intro η _
      filter_upwards [] with x
      simp [perturbationDensity, densityOf]
  | cons p data ih =>
      have hp_mem : p ∈ p :: data := by simp
      have htail {q} (hq : q ∈ data) : q ∈ p :: data := by simp [hq]
      obtain ⟨Qt, qt, hQt, hqt, hdt, δt, hδt, hpost⟩ :=
        ih (fun q hq => hdata q (htail hq))
      letI : IsProbabilityMeasure Qt := hQt.isProb
      have hpdata := hdata p hp_mem
      obtain ⟨qp, hqp, hdp⟩ := model.exists_density_rep_ae hpdata.1
      letI : IsProbabilityMeasure p.2.2 := hpdata.1.isProb
      obtain ⟨C, hC, hbound⟩ := hpdata.2.exists_ae_bound
      let Qa : Measure (Unobs Ys Ts Z X) :=
        ENNReal.ofReal (1 / 2 : ℝ) • Qt + ENNReal.ofReal (1 / 2 : ℝ) • p.2.2
      let q : QSpace := (1 / 2 : ℝ) • qt + (1 / 2 : ℝ) • qp
      have hQa : Qa ∈ Theta0 μ P obsMap PZX Qcal := by
        exact theta0_convex hobs model.convex_Qcal hQt hpdata.1
          (by norm_num) (by norm_num) (by norm_num)
      have hq : q ∈ interior model.admissible := by
        exact model.convex_admissible.combo_interior_self_mem_interior hqt hqp
          (by norm_num) (by norm_num) (by norm_num)
      have hdQa : densityOf μ Qa =ᵐ[μ] fun x => model.toL1 q x := by
        have hmix := densityOf_convex_mix (μ := μ) Qt p.2.2
          (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        have hsmul_t := Lp.coeFn_smul (1 / 2 : ℝ) (model.toL1 qt)
        have hsmul_p := Lp.coeFn_smul (1 / 2 : ℝ) (model.toL1 qp)
        have hadd := Lp.coeFn_add
          ((1 / 2 : ℝ) • model.toL1 qt) ((1 / 2 : ℝ) • model.toL1 qp)
        filter_upwards [hmix, hdt, hdp, hsmul_t, hsmul_p, hadd]
          with x hmixx hdtx hdpx hst hsp ha
        simp only [Qa, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmixx hst hsp ha ⊢
        rw [hmixx, map_add, map_smul, map_smul, ha, hst, hsp, ← hdtx, ← hdpx]
      let A : ℝ := |p.1| * C
      let δp : ℝ := 1 / (2 * (A + 1))
      have hA : 0 ≤ A := mul_nonneg (abs_nonneg _) (le_of_lt hC)
      have hδp : 0 < δp := by
        dsimp only [δp]
        positivity
      let δ : ℝ := min (δt / 2) δp
      have hδ : 0 < δ := by
        dsimp only [δ]
        exact lt_min (by positivity) hδp
      refine ⟨Qa, q, hQa, hq, hdQa, δ, hδ, ?_⟩
      intro η hη
      have hηt : |2 * η| < δt := by
        have hlt : |η| < δt / 2 := lt_of_lt_of_le hη (min_le_left _ _)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      have hηp : |η| < δp := lt_of_lt_of_le hη (min_le_right _ _)
      have hpostη := hpost (2 * η) hηt
      have hmix := densityOf_convex_mix (μ := μ) Qt p.2.2
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      filter_upwards [hpostη, hmix, hbound] with x htx hmixx hbx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmixx
      have hpnonneg :
          0 ≤ (1 / 2 : ℝ) * densityOf μ p.2.2 x +
            η * (p.1 * p.2.1 (wproj x) * densityOf μ p.2.2 x) := by
        by_cases hdx : densityOf μ p.2.2 x = 0
        · simp [hdx]
        · have hsle := hbx hdx
          have hscore :
              |η * p.1 * p.2.1 (wproj x)| < (1 / 2 : ℝ) := by
              calc
                |η * p.1 * p.2.1 (wproj x)| =
                    |η| * (|p.1| * |p.2.1 (wproj x)|) := by
                      rw [abs_mul, abs_mul]
                      ring
                _ ≤ |η| * A := by
                      apply mul_le_mul_of_nonneg_left _ (abs_nonneg η)
                      dsimp only [A]
                      exact mul_le_mul_of_nonneg_left hsle (abs_nonneg p.1)
                _ ≤ |η| * (A + 1) := by
                      apply mul_le_mul_of_nonneg_left _ (abs_nonneg η)
                      linarith
                _ < δp * (A + 1) := by
                      exact mul_lt_mul_of_pos_right hηp (by linarith)
                _ = (1 / 2 : ℝ) := by
                      dsimp only [δp]
                      field_simp
          have hcoef : -(1 / 2 : ℝ) <
              η * p.1 * p.2.1 (wproj x) :=
            (abs_lt.mp hscore).1
          have hdnonneg : 0 ≤ densityOf μ p.2.2 x := by
            exact ENNReal.toReal_nonneg
          nlinarith
      calc
        densityOf μ Qa x + η * perturbationDensity μ (p :: data) x =
            (1 / 2 : ℝ) *
                (densityOf μ Qt x + (2 * η) * perturbationDensity μ data x) +
              ((1 / 2 : ℝ) * densityOf μ p.2.2 x +
                η * (p.1 * p.2.1 (wproj x) * densityOf μ p.2.2 x)) := by
                  rw [hmixx]
                  simp only [perturbationDensity, List.map_cons, List.sum_cons]
                  ring
        _ ≥ 0 := add_nonneg (mul_nonneg (by norm_num) htx) hpnonneg

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem integral_compProd_rectangle
    {Q : Measure (Unobs Ys Ts Z X)} [IsFiniteMeasure Q]
    (B : Set (Ys × Ts × X)) (hB : MeasurableSet B) (C : Set Z) (hC : MeasurableSet C)
    (r : Ys × Ts × X → ℝ)
    (hrint : Integrable r (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))) :
    ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 * C.indicator (fun _ => (1 : ℝ)) q.2
        * r q.1 ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
          ⊗ₘ liftKernel PZX) =
      ∫ s, B.indicator (fun w => ((liftKernel PZX) w).real C) (wproj s) * r (wproj s) ∂Q := by
  let f : (Ys × Ts × X) × Z → ℝ := fun q =>
    B.indicator (fun _ => 1) q.1 * C.indicator (fun _ => 1) q.2 * r q.1
  have hrfst : Integrable (fun q : (Ys × Ts × X) × Z => r q.1)
      ((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) := by
    have hrmap : Integrable r
        (((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ
          liftKernel PZX).map Prod.fst) := by
      change Integrable r
        (((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ
          liftKernel PZX).fst)
      rw [Measure.fst_compProd]
      exact hrint
    exact hrmap.comp_measurable measurable_fst
  have hfint : Integrable f
      ((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) := by
    apply (hrfst.indicator (hB.prod hC)).congr
    filter_upwards [] with q
    by_cases hqB : q.1 ∈ B <;> by_cases hqC : q.2 ∈ C <;>
      simp [f, hqB, hqC]
  rw [show (∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
      C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1
        ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)) =
      ∫ q, f q ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
        ⊗ₘ liftKernel PZX) by rfl]
  rw [Measure.integral_compProd hfint]
  have hinner (w : Ys × Ts × X) :
      ∫ z, f (w, z) ∂(liftKernel PZX) w =
        B.indicator (fun u => ((liftKernel PZX) u).real C) w * r w := by
    by_cases hw : w ∈ B
    · simp only [f, Set.indicator_of_mem hw, one_mul]
      rw [integral_mul_const]
      have hcint : ∫ z, C.indicator (fun _ => (1 : ℝ)) z ∂(liftKernel PZX) w =
          ((liftKernel PZX) w).real C := by
        simpa only [Pi.one_apply] using
          integral_indicator_one (μ := (liftKernel PZX) w) hC
      rw [hcint]
    · simp only [f, Set.indicator_of_notMem hw, zero_mul, integral_zero]
  simp_rw [hinner]
  have hfactor : Measurable fun w : Ys × Ts × X =>
      B.indicator (fun u => ((liftKernel PZX) u).real C) w :=
    ((liftKernel PZX).measurable_coe hC).ennreal_toReal.indicator hB
  have hfactor_bound :
      ∀ᵐ w ∂Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X),
        ‖B.indicator (fun u => ((liftKernel PZX) u).real C) w‖ ≤ 1 := by
    filter_upwards [] with w
    by_cases hs : w ∈ B
    · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · simp [hs]
  have hright : Integrable
      (fun w : Ys × Ts × X =>
        B.indicator (fun u => ((liftKernel PZX) u).real C) w * r w)
      (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) := by
    simpa only [mul_comm] using
      hrint.mul_bdd hfactor.aestronglyMeasurable hfactor_bound
  exact integral_map measurable_wproj.aemeasurable hright.aestronglyMeasurable

omit [StandardBorelSpace Z] [Nonempty Z] in
private theorem integral_perturbedMeasure [SigmaFinite μ]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdint : ∀ p ∈ data,
      Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ)
    {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s)
    (F : Unobs Ys Ts Z X → ℝ) (hFQa : Integrable F Qa)
    (hdFint : ∀ p ∈ data,
      Integrable (fun s => F s * p.2.1 (wproj s)) p.2.2) :
    ∫ s, F s ∂perturbedMeasure μ Qa data η = ∫ s, F s ∂Qa
      + η * (data.map fun p =>
        p.1 * ∫ s, F s * p.2.1 (wproj s) ∂p.2.2).sum := by
  have hQa_term_int : Integrable (fun s => densityOf μ Qa s * F s) μ :=
    (integrable_toReal_rnDeriv_mul_iff hQaac).2 hFQa
  have hQa_integral :
      ∫ s, densityOf μ Qa s * F s ∂μ = ∫ s, F s ∂Qa := by
    simpa only [densityOf] using integral_toReal_rnDeriv_mul hQaac
  have hpert :
      ∀ (l : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))),
        (∀ p ∈ l, p.2.2 ≪ μ) →
        (∀ p ∈ l, IsProbabilityMeasure p.2.2) →
        (∀ p ∈ l, Integrable (fun s => F s * p.2.1 (wproj s)) p.2.2) →
        Integrable (fun s => F s * perturbationDensity μ l s) μ ∧
          ∫ s, F s * perturbationDensity μ l s ∂μ =
            (l.map fun p =>
              p.1 * ∫ s, F s * p.2.1 (wproj s) ∂p.2.2).sum := by
    intro l hlac hlprob hlFint
    induction l with
    | nil => simp [perturbationDensity]
    | cons p l ih =>
        have hp_mem : p ∈ p :: l := by simp
        have hl_mem {q} (hq : q ∈ l) : q ∈ p :: l := by simp [hq]
        letI : IsProbabilityMeasure p.2.2 := hlprob p hp_mem
        have hp_weighted_int :
            Integrable (fun s => densityOf μ p.2.2 s *
              (F s * p.2.1 (wproj s))) μ :=
          (integrable_toReal_rnDeriv_mul_iff (hlac p hp_mem)).2 (hlFint p hp_mem)
        have hp_term_int : Integrable
            (fun s => F s * (p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s)) μ := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using
            hp_weighted_int.const_mul p.1
        obtain ⟨hl_term_int, hl_integral⟩ :=
          ih (fun q hq => hlac q (hl_mem hq))
            (fun q hq => hlprob q (hl_mem hq))
            (fun q hq => hlFint q (hl_mem hq))
        have hp_integral :
            ∫ s, F s * (p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s) ∂μ =
              p.1 * ∫ s, F s * p.2.1 (wproj s) ∂p.2.2 := by
          calc
            _ = p.1 * ∫ s, densityOf μ p.2.2 s *
                (F s * p.2.1 (wproj s)) ∂μ := by
              rw [← integral_const_mul]
              congr 1
              funext s
              ring
            _ = _ := by
              rw [show (∫ s, densityOf μ p.2.2 s *
                (F s * p.2.1 (wproj s)) ∂μ) =
                  ∫ s, F s * p.2.1 (wproj s) ∂p.2.2 by
                simpa only [densityOf] using
                  integral_toReal_rnDeriv_mul (hlac p hp_mem)]
        have hdensity_cons : perturbationDensity μ (p :: l) = fun s =>
            p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s
              + perturbationDensity μ l s := by
          funext s
          simp [perturbationDensity]
        constructor
        · rw [hdensity_cons]
          simp only [mul_add]
          exact hp_term_int.add hl_term_int
        · rw [hdensity_cons]
          simp only [mul_add]
          rw [integral_add hp_term_int hl_term_int, hp_integral, hl_integral]
          simp
  obtain ⟨hpert_int, hpert_integral⟩ := hpert data hdac hdprob hdFint
  have hpert_density_int := integrable_perturbationDensity (μ := μ) data hdint
  have hdensity_meas : AEMeasurable (fun s =>
      ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s)) μ :=
    ((Measure.measurable_rnDeriv Qa μ).ennreal_toReal.aemeasurable.add
      (hpert_density_int.aestronglyMeasurable.aemeasurable.const_mul η)).ennreal_ofReal
  rw [perturbedMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hdensity_meas (by simp) F]
  simp only [smul_eq_mul]
  have hdensity_ae : (fun s =>
      (ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s)).toReal * F s)
      =ᵐ[μ] fun s =>
        densityOf μ Qa s * F s + η * (F s * perturbationDensity μ data s) := by
    filter_upwards [hnonneg] with s hs
    rw [ENNReal.toReal_ofReal hs]
    ring
  rw [integral_congr_ae hdensity_ae, integral_add hQa_term_int (hpert_int.const_mul η),
    hQa_integral, integral_const_mul, hpert_integral]

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Equation (77)** (p. 1127): the perturbed measure is a probability measure.

Total mass is preserved because the charge integrates to zero against the constant function,
which is condition (76). -/
theorem perturbedMeasure_isProbability [SigmaFinite μ] [IsProbabilityMeasure P]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdint : ∀ p ∈ data,
      Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ)
    (hdscore : ∀ p ∈ data,
      Integrable p.2.1
        (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)))
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    IsProbabilityMeasure (perturbedMeasure μ Qa data η) := by
  rw [isProbabilityMeasure_iff_real]
  have hcharge : (data.map fun p =>
      p.1 * ∫ s, p.2.1 (wproj s) ∂p.2.2).sum = 0 := by
    simpa only [one_mul] using hvanish (fun _ => 1) (integrable_const 1)
  have hbridge := integral_perturbedMeasure hQaac hdac hdprob hdint hnonneg
    (fun _ => 1) (integrable_const 1) (fun p hp => by
      simpa only [one_mul] using
        (hdscore p hp).comp_measurable measurable_wproj)
  simpa only [integral_const, smul_eq_mul, mul_one, probReal_univ, one_mul, hcharge,
    mul_zero, add_zero] using hbridge

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Equation (78)** (p. 1127): the perturbed measure induces the same law of observables.

This is where condition (76) does its work: the perturbation contributes zero to the
expectation of any function of the observables. -/
theorem perturbedMeasure_induces [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    (hQamap : Qa.map obsMap = P)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdint : ∀ p ∈ data,
      Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ)
    (hdscore : ∀ p ∈ data,
      Integrable p.2.1
        (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)))
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    (perturbedMeasure μ Qa data η).map obsMap = P := by
  letI : IsProbabilityMeasure (perturbedMeasure μ Qa data η) :=
    perturbedMeasure_isProbability hQaac hdac hdprob hdint hdscore hvanish hnonneg
  ext A hA
  rw [← hQamap]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let g : Obs T Z X → ℝ := A.indicator fun _ => 1
  have hgmeas : Measurable g := measurable_const.indicator hA
  have hgint : Integrable g P := (integrable_const 1).indicator hA
  have hcharge := hvanish g hgint
  have hgQa : Integrable (fun s => g (obsMap s)) Qa := by
    have hgmap : Integrable g (Qa.map obsMap) := by
      rw [hQamap]
      exact hgint
    exact hgmap.comp_measurable hobs
  have hdgscore : ∀ p ∈ data,
      Integrable (fun s => g (obsMap s) * p.2.1 (wproj s)) p.2.2 := by
    intro p hp
    have hsint := (hdscore p hp).comp_measurable measurable_wproj
    have hgbound : ∀ᵐ s ∂p.2.2, ‖g (obsMap s)‖ ≤ 1 := by
      filter_upwards [] with s
      by_cases hs : obsMap s ∈ A <;> simp [g, hs]
    simpa only [mul_comm] using
      hsint.mul_bdd (hgmeas.comp hobs).aestronglyMeasurable hgbound
  have hbridge := integral_perturbedMeasure hQaac hdac hdprob hdint hnonneg
    (fun s => g (obsMap s)) hgQa hdgscore
  have hmap_integral (Q : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q] :
      ∫ s, g (obsMap s) ∂Q = (Q.map obsMap).real A := by
    calc
      _ = ∫ y, g y ∂Q.map obsMap := by
        rw [integral_map hobs.aemeasurable hgmeas.aestronglyMeasurable]
      _ = _ := by simpa only [g] using integral_indicator_one (μ := Q.map obsMap) hA
  rw [← Measure.real_def, ← Measure.real_def, ← hmap_integral, ← hmap_integral]
  simpa only [hcharge, mul_zero, add_zero] using hbridge

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Equations (79)–(80)** (p. 1127): conditional independence survives the perturbation. -/
theorem perturbedMeasure_condIndep [SigmaFinite μ]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    (hQaci : Qa.map (fun s => (wproj s, zproj s))
      = (Qa.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdint : ∀ p ∈ data,
      Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ)
    (hdscore : ∀ p ∈ data,
      Integrable p.2.1
        (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)))
    (hdata : ∀ p ∈ data, p.2.2.map (fun s => (wproj s, zproj s))
      = (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
    {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    (perturbedMeasure μ Qa data η).map (fun s => (wproj s, zproj s))
      = ((perturbedMeasure μ Qa data η).map
          (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX := by
  let pairMap : Unobs Ys Ts Z X → (Ys × Ts × X) × Z :=
    fun s => (wproj s, zproj s)
  have hpairMap : Measurable pairMap := measurable_wproj.prodMk measurable_zproj
  let Qpert := perturbedMeasure μ Qa data η
  have hpert_int := integrable_perturbationDensity (μ := μ) data hdint
  have hdensity_int : Integrable
      (fun s => densityOf μ Qa s + η * perturbationDensity μ data s) μ :=
    Measure.integrable_toReal_rnDeriv.add (hpert_int.const_mul η)
  letI : IsFiniteMeasure Qpert := by
    dsimp only [Qpert, perturbedMeasure]
    exact isFiniteMeasure_withDensity_ofReal hdensity_int.hasFiniteIntegral
  have hrectangle (B : Set (Ys × Ts × X)) (hB : MeasurableSet B)
      (C : Set Z) (hC : MeasurableSet C) :
      (Qpert.map pairMap) (B ×ˢ C) =
        ((Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
          ⊗ₘ liftKernel PZX) (B ×ˢ C) := by
    let Fpair : Unobs Ys Ts Z X → ℝ := fun s =>
      B.indicator (fun _ => 1) (wproj s) * C.indicator (fun _ => 1) (zproj s)
    let Fkernel : Unobs Ys Ts Z X → ℝ := fun s =>
      B.indicator (fun w => ((liftKernel PZX) w).real C) (wproj s)
    have hFpair_meas : Measurable Fpair :=
      ((measurable_const.indicator hB).comp measurable_wproj).mul
        ((measurable_const.indicator hC).comp measurable_zproj)
    have hFkernel_meas : Measurable Fkernel :=
      (((liftKernel PZX).measurable_coe hC).ennreal_toReal.indicator hB).comp
        measurable_wproj
    have hFpair_bdd : ∃ D, ∀ s, |Fpair s| ≤ D := ⟨1, by
      intro s
      by_cases hw : wproj s ∈ B <;> by_cases hz : zproj s ∈ C <;>
        simp [Fpair, hw, hz]⟩
    have hFkernel_bdd : ∃ D, ∀ s, |Fkernel s| ≤ D := ⟨1, by
      intro s
      by_cases hw : wproj s ∈ B
      · simp only [Fkernel, Set.indicator_of_mem hw]
        rw [abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      · simp [Fkernel, hw]⟩
    have hci_integral (Q : Measure (Unobs Ys Ts Z X)) [IsProbabilityMeasure Q]
        (hci : Q.map pairMap =
          (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
        (r : Ys × Ts × X → ℝ)
        (hrint : Integrable r
          (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))) :
        ∫ s, Fpair s * r (wproj s) ∂Q =
          ∫ s, Fkernel s * r (wproj s) ∂Q := by
      have hrfst : Integrable
          (fun q : (Ys × Ts × X) × Z => r q.1)
          ((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) := by
        have hrmap : Integrable r
            ((((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ
              liftKernel PZX)).map Prod.fst) := by
          change Integrable r
            (((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ
              liftKernel PZX).fst)
          rw [Measure.fst_compProd]
          exact hrint
        exact hrmap.comp_measurable measurable_fst
      have hpair_prod : Integrable
          (fun q : (Ys × Ts × X) × Z =>
            B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1)
          ((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) := by
        apply (hrfst.indicator (hB.prod hC)).congr
        filter_upwards [] with q
        by_cases hqB : q.1 ∈ B <;> by_cases hqC : q.2 ∈ C <;>
          simp [hqB, hqC]
      have hpair_int : Integrable
          (fun q : (Ys × Ts × X) × Z =>
            B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1)
          (Q.map pairMap) := by
        rw [hci]
        exact hpair_prod
      calc
        _ = ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1 ∂Q.map pairMap := by
            symm
            exact integral_map hpairMap.aemeasurable hpair_int.aestronglyMeasurable
        _ = ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1
                ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
                  ⊗ₘ liftKernel PZX) := by rw [hci]
        _ = _ := by
          simpa only [Fkernel] using
            integral_compProd_rectangle B hB C hC r hrint
    have hQa_integral : ∫ s, Fpair s ∂Qa = ∫ s, Fkernel s ∂Qa := by
      simpa only [mul_one] using
        hci_integral Qa (by simpa only [pairMap] using hQaci) (fun _ => 1)
          (integrable_const 1)
    have hscore_integral (p) (hp : p ∈ data) :
        ∫ s, Fpair s * p.2.1 (wproj s) ∂p.2.2 =
          ∫ s, Fkernel s * p.2.1 (wproj s) ∂p.2.2 := by
      letI : IsProbabilityMeasure p.2.2 := hdprob p hp
      exact hci_integral p.2.2 (by simpa only [pairMap] using hdata p hp) p.2.1
        (hdscore p hp)
    have hsum :
        (data.map fun p =>
          p.1 * ∫ s, Fpair s * p.2.1 (wproj s) ∂p.2.2).sum =
        (data.map fun p =>
          p.1 * ∫ s, Fkernel s * p.2.1 (wproj s) ∂p.2.2).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hscore_integral p hp]
    have hFpair_int (Q : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q] :
        Integrable Fpair Q := by
      obtain ⟨D, hD⟩ := hFpair_bdd
      have hbound : ∀ᵐ s ∂Q, ‖Fpair s‖ ≤ D := by
        filter_upwards [] with s
        simpa only [Real.norm_eq_abs] using hD s
      simpa only [mul_one] using
        (integrable_const (μ := Q) (1 : ℝ)).bdd_mul
          hFpair_meas.aestronglyMeasurable hbound
    have hFkernel_int (Q : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q] :
        Integrable Fkernel Q := by
      obtain ⟨D, hD⟩ := hFkernel_bdd
      have hbound : ∀ᵐ s ∂Q, ‖Fkernel s‖ ≤ D := by
        filter_upwards [] with s
        simpa only [Real.norm_eq_abs] using hD s
      simpa only [mul_one] using
        (integrable_const (μ := Q) (1 : ℝ)).bdd_mul
          hFkernel_meas.aestronglyMeasurable hbound
    have hFpair_score (p) (hp : p ∈ data) :
        Integrable (fun s => Fpair s * p.2.1 (wproj s)) p.2.2 := by
      have hsint := (hdscore p hp).comp_measurable measurable_wproj
      obtain ⟨D, hD⟩ := hFpair_bdd
      have hbound : ∀ᵐ s ∂p.2.2, ‖Fpair s‖ ≤ D := by
        filter_upwards [] with s
        simpa only [Real.norm_eq_abs] using hD s
      exact hsint.bdd_mul hFpair_meas.aestronglyMeasurable hbound
    have hFkernel_score (p) (hp : p ∈ data) :
        Integrable (fun s => Fkernel s * p.2.1 (wproj s)) p.2.2 := by
      have hsint := (hdscore p hp).comp_measurable measurable_wproj
      obtain ⟨D, hD⟩ := hFkernel_bdd
      have hbound : ∀ᵐ s ∂p.2.2, ‖Fkernel s‖ ≤ D := by
        filter_upwards [] with s
        simpa only [Real.norm_eq_abs] using hD s
      exact hsint.bdd_mul hFkernel_meas.aestronglyMeasurable hbound
    have hFpair_bridge :=
      integral_perturbedMeasure hQaac hdac hdprob hdint hnonneg
        Fpair (hFpair_int Qa) hFpair_score
    have hFkernel_bridge :=
      integral_perturbedMeasure hQaac hdac hdprob hdint hnonneg
        Fkernel (hFkernel_int Qa) hFkernel_score
    have hintegral : ∫ s, Fpair s ∂Qpert = ∫ s, Fkernel s ∂Qpert := by
      rw [hFpair_bridge, hFkernel_bridge, hQa_integral, hsum]
    have hleft : (Qpert.map pairMap).real (B ×ˢ C) = ∫ s, Fpair s ∂Qpert := by
      calc
        _ = ∫ q, (B ×ˢ C).indicator (fun _ => (1 : ℝ)) q ∂Qpert.map pairMap := by
          symm
          simpa only [Pi.one_apply] using
            integral_indicator_one (μ := Qpert.map pairMap) (hB.prod hC)
        _ = ∫ s, (B ×ˢ C).indicator (fun _ => (1 : ℝ)) (pairMap s) ∂Qpert := by
          exact integral_map hpairMap.aemeasurable
            (measurable_const.indicator (hB.prod hC)).aestronglyMeasurable
        _ = _ := by
          congr 1
          funext s
          by_cases hw : wproj s ∈ B <;> by_cases hz : zproj s ∈ C <;>
            simp [Fpair, pairMap, hw, hz]
    have hright :
        ((Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
          ⊗ₘ liftKernel PZX).real (B ×ˢ C) = ∫ s, Fkernel s ∂Qpert := by
      calc
        _ = ∫ q, (B ×ˢ C).indicator (fun _ => (1 : ℝ)) q
              ∂((Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
                ⊗ₘ liftKernel PZX) := by
          symm
          simpa only [Pi.one_apply] using integral_indicator_one
            (μ := (Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
              ⊗ₘ liftKernel PZX) (hB.prod hC)
        _ = ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * (1 : ℝ)
                ∂((Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
                  ⊗ₘ liftKernel PZX) := by
          congr 1
          funext q
          by_cases hw : q.1 ∈ B <;> by_cases hz : q.2 ∈ C <;> simp [hw, hz]
        _ = ∫ s, Fkernel s * 1 ∂Qpert := by
          simpa only [Fkernel] using integral_compProd_rectangle B hB C hC
            (fun _ => 1) (integrable_const 1)
        _ = _ := by simp
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [← Measure.real_def, hleft, hright] using hintegral
  ext S hS
  have huniv := hrectangle Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
  have huniv' : (Qpert.map pairMap) Set.univ =
      ((Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
        ⊗ₘ liftKernel PZX) Set.univ := by
    simpa only [Set.univ_prod_univ] using huniv
  induction S, hS using
      MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic S hS =>
      obtain ⟨B, hB, C, hC, rfl⟩ := hS
      exact hrectangle B hB C hC
  | compl S hS ih =>
      rw [measure_compl hS (measure_ne_top _ _), measure_compl hS (measure_ne_top _ _),
        ih, huniv']
  | iUnion f hdisj hmeas ih =>
      rw [measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
      congr 1
      funext i
      exact ih i

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- **Lemma A.3** (p. 1126), with the base law constructed from the data.

Assumption 4.1(ii) supplies one interior density.  The proof mixes its law recursively
with every `Q_j`, so the resulting `Qᵃ` both retains an interior Banach-space density and
contains a positive component of every law supporting a score.  Marginal `L∞` bounds then
give positivity for small `η`; interiority gives membership of the perturbed density in
`𝒬`.  No fixed base law, global pointwise score bound, or separate absorption axiom is
assumed. -/
theorem exists_perturbation_mem_theta0
    {QSpace : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [CompleteSpace QSpace]
    [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hinterior : HasInteriorDensity model P obsMap PZX)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data,
      p.2.2 ∈ Theta0 μ P obsMap PZX Qcal ∧
        AdmissibleScore model p.2.2 p.2.1)
    (hvanish : ChargeVanishes P obsMap data) :
    ∃ Qa ∈ Theta0 μ P obsMap PZX Qcal, ∃ η : ℝ, 0 < η ∧
      (∀ᵐ x ∂μ,
        0 ≤ densityOf μ Qa x + η * perturbationDensity μ data x) ∧
      perturbedMeasure μ Qa data η ∈ Theta0 μ P obsMap PZX Qcal := by
  obtain ⟨Qi, hQi, qi, hqi, hdi⟩ := hinterior
  obtain ⟨Qa, qa, hQa, hqa, hdqa, δ, hδ, hpositive⟩ :=
    exists_supporting_measure hobs model hQi hqi hdi data hdata
  obtain ⟨qh, hqh⟩ :=
    exists_perturbation_rep model data (fun p hp => (hdata p hp).2)
  have hnhds : model.admissible ∈ 𝓝 qa :=
    mem_interior_iff_mem_nhds.mp hqa
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let η : ℝ := min (δ / 2) (ε / (2 * (‖qh‖ + 1)))
  have hη : 0 < η := by
    dsimp only [η]
    exact lt_min (by positivity) (by positivity)
  have hηδ : |η| < δ := by
    rw [abs_of_pos hη]
    have hle : η ≤ δ / 2 := min_le_left _ _
    linarith
  have hηnorm : η * ‖qh‖ < ε := by
    have hle : η ≤ ε / (2 * (‖qh‖ + 1)) := min_le_right _ _
    calc
      η * ‖qh‖ ≤ (ε / (2 * (‖qh‖ + 1))) * ‖qh‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ ≤ (ε / (2 * (‖qh‖ + 1))) * (‖qh‖ + 1) := by
        apply mul_le_mul_of_nonneg_left
        · linarith
        · positivity
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hqpert : qa + η • qh ∈ model.admissible := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
      using hηnorm
  have hrawmem :
      (fun x => densityOf μ Qa x + η * perturbationDensity μ data x) ∈ Qcal := by
    refine (model.realizes _).2 ⟨qa + η • qh, hqpert, ?_⟩
    have hsmul := Lp.coeFn_smul η (model.toL1 qh)
    have hadd := Lp.coeFn_add (model.toL1 qa) (η • model.toL1 qh)
    filter_upwards [hdqa, hqh, hsmul, hadd] with x hdqax hqhx hsx hax
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsx hax ⊢
    rw [map_add, map_smul, hax, hsx, ← hdqax, ← hqhx]
  have hnonneg := hpositive η hηδ
  have hdac : ∀ p ∈ data, p.2.2 ≪ μ :=
    fun p hp => (hdata p hp).1.ac
  have hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2 :=
    fun p hp => (hdata p hp).1.isProb
  have hdint : ∀ p ∈ data,
      Integrable (fun x => p.2.1 (wproj x) * densityOf μ p.2.2 x) μ := by
    intro p hp
    letI : IsProbabilityMeasure p.2.2 := (hdata p hp).1.isProb
    exact (hdata p hp).2.integrable_mul_density (hdata p hp).1.ac
  have hdscore : ∀ p ∈ data,
      Integrable p.2.1
        (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) := by
    intro p hp
    letI : IsProbabilityMeasure p.2.2 := (hdata p hp).1.isProb
    exact (hdata p hp).2.integrable_marginal
  have hdci : ∀ p ∈ data, p.2.2.map (fun x => (wproj x, zproj x)) =
      (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX :=
    fun p hp => (hdata p hp).1.condIndep
  letI : IsProbabilityMeasure Qa := hQa.isProb
  let Qpert := perturbedMeasure μ Qa data η
  have hQpert_prob : IsProbabilityMeasure Qpert :=
    perturbedMeasure_isProbability hQa.ac hdac hdprob hdint hdscore hvanish hnonneg
  have hQpert_induces : Qpert.map obsMap = P :=
    perturbedMeasure_induces hobs hQa.ac hQa.induces hdac hdprob hdint hdscore
      hvanish hnonneg
  have hQpert_ci : Qpert.map (fun x => (wproj x, zproj x)) =
      (Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX :=
    perturbedMeasure_condIndep hQa.ac hQa.condIndep hdac hdprob hdint hdscore hdci hnonneg
  have hpert_int := integrable_perturbationDensity (μ := μ) data hdint
  have hdensity_meas : AEMeasurable (fun x =>
      ENNReal.ofReal (densityOf μ Qa x + η * perturbationDensity μ data x)) μ :=
    ((Measure.measurable_rnDeriv Qa μ).ennreal_toReal.aemeasurable.add
      (hpert_int.aestronglyMeasurable.aemeasurable.const_mul η)).ennreal_ofReal
  have hQpert_density :
      ∃ q ∈ Qcal, densityOf μ Qpert =ᵐ[μ] q := by
    refine ⟨fun x => densityOf μ Qa x + η * perturbationDensity μ data x,
      hrawmem, ?_⟩
    have hrn : Qpert.rnDeriv μ =ᵐ[μ] fun x =>
        ENNReal.ofReal (densityOf μ Qa x + η * perturbationDensity μ data x) := by
      simpa only [Qpert, perturbedMeasure] using
        Measure.rnDeriv_withDensity₀ μ hdensity_meas
    filter_upwards [hrn, hnonneg] with x hx hnn
    change (Qpert.rnDeriv μ x).toReal =
      densityOf μ Qa x + η * perturbationDensity μ data x
    rw [hx, ENNReal.toReal_ofReal hnn]
  have hQpert : Qpert ∈ Theta0 μ P obsMap PZX Qcal :=
    { isProb := hQpert_prob
      induces := hQpert_induces
      condIndep := hQpert_ci
      ac := perturbedMeasure_ac Qa data η
      density := hQpert_density }
  exact ⟨Qa, hQa, η, hη, hnonneg, hQpert⟩

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- Lemma A.3 with the resulting shift of a common-`L¹` target functional.

The integrability premise is Assumption 4.1(i).  Products with scores are integrable
because admissible scores are marginally `L∞`; no boundedness assumption is imposed on
`ell`. -/
theorem exists_perturbation_mem_theta0_with_lam
    {QSpace : Type*} [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [CompleteSpace QSpace]
    [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (hinterior : HasInteriorDensity model P obsMap PZX)
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data,
      p.2.2 ∈ Theta0 μ P obsMap PZX Qcal ∧
        AdmissibleScore model p.2.2 p.2.1)
    (hvanish : ChargeVanishes P obsMap data)
    (ell : Ys × Ts × X → ℝ)
    (hell : ∀ Q ∈ Theta0 μ P obsMap PZX Qcal,
      Integrable (fun x => ell (wproj x)) Q) :
    ∃ Qa ∈ Theta0 μ P obsMap PZX Qcal,
      ∃ Qpert ∈ Theta0 μ P obsMap PZX Qcal, ∃ η : ℝ, 0 < η ∧
        Qpert = perturbedMeasure μ Qa data η ∧
        lam ell Qpert = lam ell Qa +
          η * (data.map fun p =>
            p.1 * ∫ x, ell (wproj x) * p.2.1 (wproj x) ∂p.2.2).sum := by
  obtain ⟨Qa, hQa, η, hη, hnonneg, hQpert⟩ :=
    exists_perturbation_mem_theta0 hobs model hinterior data hdata hvanish
  have hdac : ∀ p ∈ data, p.2.2 ≪ μ :=
    fun p hp => (hdata p hp).1.ac
  have hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2 :=
    fun p hp => (hdata p hp).1.isProb
  have hdint : ∀ p ∈ data,
      Integrable (fun x => p.2.1 (wproj x) * densityOf μ p.2.2 x) μ := by
    intro p hp
    letI : IsProbabilityMeasure p.2.2 := (hdata p hp).1.isProb
    exact (hdata p hp).2.integrable_mul_density (hdata p hp).1.ac
  have hdell : ∀ p ∈ data,
      Integrable (fun x => ell (wproj x) * p.2.1 (wproj x)) p.2.2 := by
    intro p hp
    letI : IsProbabilityMeasure p.2.2 := (hdata p hp).1.isProb
    exact (hdata p hp).2.integrable_mul (hell p.2.2 (hdata p hp).1)
  letI : IsProbabilityMeasure Qa := hQa.isProb
  refine ⟨Qa, hQa, perturbedMeasure μ Qa data η, hQpert, η, hη, rfl, ?_⟩
  simpa only [lam] using
    integral_perturbedMeasure hQa.ac hdac hdprob hdint hnonneg
      (fun x => ell (wproj x)) (hell Qa hQa) hdell

end Perturbation

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

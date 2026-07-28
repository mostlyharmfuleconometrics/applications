import applications.NavjeevanPintoSantos2026.Lemma42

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

## Assumption 4.1(ii), stated without a norm

The paper's proof opens by invoking Assumption 4.1(ii) — some `dQ/dμ` lies in the *interior*
of `𝒬` in the Banach space `𝐐` — and uses it to absorb the perturbation while keeping the
density admissible. We do not model `𝐐`, so we take as a hypothesis exactly what interiority
delivers: `AbsorbsPerturbation`, saying that a small enough multiple `η · h` of the specific
perturbation `h` can be added to the base density while staying in `𝒬` and staying
nonnegative. An interior point of `𝒬` has a `𝐐`-ball around it inside `𝒬`, and `‖·‖_𝐐`
dominates `‖·‖_{μ,1}`, so this is precisely the content of Assumption 4.1(ii).

This is the same device used in `Dominating.lean` for the Banach step of Lemma 4.1, and it
keeps `MemTheta0` unchanged.

The hypothesis is deliberately *density-level* only. It supplies membership in `𝒬` and
nonnegativity; the measure-level content — that the perturbed measure is a probability
measure, induces `P`, and satisfies conditional independence, i.e. equations (77)–(80) — is
what this file has to prove, so the statement is not circular.

## Regularity of the multipliers

The multipliers `s_j` are required to be measurable and bounded, which is what
`s_j ∈ 𝒮_{Q_j} ⊆ L^∞(Q_{Y*T*X})` means on p. 1108. Both are genuinely needed rather than
decorative. Without measurability, `∫ ℓ · s ∂Q` can be `0` by Bochner's convention while the
charge is nonzero, breaking the `λ` identity. Without boundedness — more precisely without
integrability of the score terms — `ChargeVanishes` can hold vacuously for the same reason
while the perturbed measure has infinite total mass, breaking equations (77) and (78).
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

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

/-- **Assumption 4.1(ii)**, stated without reference to a norm, for a *specific* perturbation.

Interiority of `dQ^a/dμ` in `𝒬` says that a small enough multiple of an admissible
perturbation can be added while remaining in `𝒬` and remaining nonnegative.

The perturbation is a parameter rather than universally quantified over bounded functions.
That is deliberate and matters: the perturbation arising in Lemma A.3 is
`∑_j c_j s_j · dQ_j/dμ`, which is **not** bounded in general, because Radon–Nikodym
densities need not be. What makes it admissible is the second clause of the paper's
definition of `𝒮_Q` (p. 1108), `𝒮_Q ≡ {s ∈ L^∞(Q_{Y*T*X}) : s · dQ/dμ ∈ 𝐐}` — precisely the
requirement that `s · dQ/dμ` lie in the Banach space. Quantifying over bounded `h` instead
would be both unfaithful and unusable here. -/
def AbsorbsPerturbation
    (μ : Measure (Unobs Ys Ts Z X)) (Qcal : Set (Unobs Ys Ts Z X → ℝ))
    (Qa : Measure (Unobs Ys Ts Z X)) (h : Unobs Ys Ts Z X → ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ (fun s => densityOf μ Qa s + η * h s) ∈ Qcal
    ∧ ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * h s

variable {obsMap : Unobs Ys Ts Z X → Obs T Z X}

/-- The perturbed measure is absolutely continuous with respect to `μ`. -/
theorem perturbedMeasure_ac
    (Qa : Measure (Unobs Ys Ts Z X))
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))) (η : ℝ) :
    perturbedMeasure μ Qa data η ≪ μ :=
  withDensity_absolutelyContinuous _ _

private theorem measurable_perturbationDensity
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdmeas : ∀ p ∈ data, Measurable p.2.1) :
    Measurable (perturbationDensity μ data) := by
  induction data with
  | nil =>
      change Measurable fun _ => 0
      fun_prop
  | cons p data ih =>
      have hp : Measurable p.2.1 := hdmeas p (by simp)
      have hdata : ∀ q ∈ data, Measurable q.2.1 := by
        intro q hq
        exact hdmeas q (by simp [hq])
      simpa only [perturbationDensity, List.map_cons, List.sum_cons] using
        (measurable_const.mul (hp.comp measurable_wproj)).mul
          (Measure.measurable_rnDeriv p.2.2 μ).ennreal_toReal |>.add (ih hdata)

private theorem integrable_perturbationDensity [SigmaFinite μ]
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C) :
    Integrable (perturbationDensity μ data) μ := by
  induction data with
  | nil =>
      change Integrable (fun _ => 0) μ
      simpa using (integrable_const (μ := μ) (0 : ℝ))
  | cons p data ih =>
      have hp_mem : p ∈ p :: data := by simp
      have htail {q} (hq : q ∈ data) : q ∈ p :: data := by simp [hq]
      letI : IsProbabilityMeasure p.2.2 := hdprob p hp_mem
      obtain ⟨C, hC⟩ := hdbdd p hp_mem
      have hbound : ∀ᵐ s ∂μ, ‖p.2.1 (wproj s)‖ ≤ C := by
        filter_upwards [] with s
        simpa only [Real.norm_eq_abs] using hC (wproj s)
      have hhead : Integrable
          (fun s => p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s) μ := by
        simpa only [mul_assoc] using
          (Measure.integrable_toReal_rnDeriv.bdd_mul
            ((hdmeas p hp_mem).comp measurable_wproj).aestronglyMeasurable hbound).const_mul
            p.1
      have htail_int := ih (fun q hq => hdprob q (htail hq))
        (fun q hq => hdmeas q (htail hq)) (fun q hq => hdbdd q (htail hq))
      have hdensity_cons : perturbationDensity μ (p :: data) = fun s =>
          p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s
            + perturbationDensity μ data s := by
        funext s
        simp [perturbationDensity]
      rw [hdensity_cons]
      exact hhead.add htail_int

private theorem integral_compProd_rectangle
    {Q : Measure (Unobs Ys Ts Z X)} [IsFiniteMeasure Q]
    (B : Set (Ys × Ts × X)) (hB : MeasurableSet B) (C : Set Z) (hC : MeasurableSet C)
    (r : Ys × Ts × X → ℝ) (hrmeas : Measurable r) (hrbdd : ∃ D, ∀ w, |r w| ≤ D) :
    ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 * C.indicator (fun _ => (1 : ℝ)) q.2
        * r q.1 ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
          ⊗ₘ liftKernel PZX) =
      ∫ s, B.indicator (fun w => ((liftKernel PZX) w).real C) (wproj s) * r (wproj s) ∂Q := by
  let f : (Ys × Ts × X) × Z → ℝ := fun q =>
    B.indicator (fun _ => 1) q.1 * C.indicator (fun _ => 1) q.2 * r q.1
  have hfmeas : Measurable f :=
    (((measurable_const.indicator hB).comp measurable_fst).mul
      ((measurable_const.indicator hC).comp measurable_snd)).mul (hrmeas.comp measurable_fst)
  obtain ⟨D, hD⟩ := hrbdd
  have hfbound : ∀ q, |f q| ≤ D := by
    intro q
    have hDnonneg : 0 ≤ D := (abs_nonneg (r q.1)).trans (hD q.1)
    by_cases hqB : q.1 ∈ B <;> by_cases hqC : q.2 ∈ C <;>
      simp [f, hqB, hqC, hD, hDnonneg]
  have hfint : Integrable f
      ((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX) := by
    simpa only [mul_one] using
      (integrable_const (μ :=
          (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
        (1 : ℝ)).bdd_mul
        hfmeas.aestronglyMeasurable (ae_of_all _ fun q => by
          simpa only [Real.norm_eq_abs] using hfbound q)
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
  exact integral_map measurable_wproj.aemeasurable
    (((((liftKernel PZX).measurable_coe hC).ennreal_toReal.indicator hB).mul
      hrmeas).aestronglyMeasurable)

private theorem integral_perturbedMeasure [SigmaFinite μ]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s)
    (F : Unobs Ys Ts Z X → ℝ) (hFmeas : Measurable F)
    (hFbdd : ∃ C, ∀ s, |F s| ≤ C) :
    ∫ s, F s ∂perturbedMeasure μ Qa data η = ∫ s, F s ∂Qa
      + η * (data.map fun p =>
        p.1 * ∫ s, F s * p.2.1 (wproj s) ∂p.2.2).sum := by
  obtain ⟨CF, hCF⟩ := hFbdd
  have hF_bound : ∀ᵐ s ∂μ, ‖F s‖ ≤ CF := by
    filter_upwards [] with s
    simpa only [Real.norm_eq_abs] using hCF s
  have hQa_density_int : Integrable (densityOf μ Qa) μ :=
    Measure.integrable_toReal_rnDeriv
  have hQa_term_int : Integrable (fun s => densityOf μ Qa s * F s) μ :=
    hQa_density_int.mul_bdd hFmeas.aestronglyMeasurable hF_bound
  have hQa_integral :
      ∫ s, densityOf μ Qa s * F s ∂μ = ∫ s, F s ∂Qa := by
    simpa only [densityOf] using integral_toReal_rnDeriv_mul hQaac
  have hpert :
      ∀ (l : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))),
        (∀ p ∈ l, p.2.2 ≪ μ) →
        (∀ p ∈ l, IsProbabilityMeasure p.2.2) →
        (∀ p ∈ l, Measurable p.2.1) →
        (∀ p ∈ l, ∃ C, ∀ w, |p.2.1 w| ≤ C) →
        Integrable (fun s => F s * perturbationDensity μ l s) μ ∧
          ∫ s, F s * perturbationDensity μ l s ∂μ =
            (l.map fun p =>
              p.1 * ∫ s, F s * p.2.1 (wproj s) ∂p.2.2).sum := by
    intro l hlac hlprob hlmeas hlbdd
    induction l with
    | nil => simp [perturbationDensity]
    | cons p l ih =>
        have hp_mem : p ∈ p :: l := by simp
        have hl_mem {q} (hq : q ∈ l) : q ∈ p :: l := by simp [hq]
        letI : IsProbabilityMeasure p.2.2 := hlprob p hp_mem
        obtain ⟨Cp, hCp⟩ := hlbdd p hp_mem
        have hp_bound : ∀ᵐ s ∂μ, ‖p.2.1 (wproj s)‖ ≤ Cp := by
          filter_upwards [] with s
          simpa only [Real.norm_eq_abs] using hCp (wproj s)
        have hp_density_int : Integrable (densityOf μ p.2.2) μ :=
          Measure.integrable_toReal_rnDeriv
        have hp_score_density_int :
            Integrable (fun s => p.2.1 (wproj s) * densityOf μ p.2.2 s) μ :=
          hp_density_int.bdd_mul
            ((hlmeas p hp_mem).comp measurable_wproj).aestronglyMeasurable hp_bound
        have hp_term_int : Integrable
            (fun s => F s * (p.1 * p.2.1 (wproj s) * densityOf μ p.2.2 s)) μ := by
          simpa only [mul_assoc, mul_left_comm, mul_comm] using
            (hp_score_density_int.mul_bdd hFmeas.aestronglyMeasurable hF_bound).const_mul
              p.1
        obtain ⟨hl_term_int, hl_integral⟩ :=
          ih (fun q hq => hlac q (hl_mem hq))
            (fun q hq => hlprob q (hl_mem hq))
            (fun q hq => hlmeas q (hl_mem hq))
            (fun q hq => hlbdd q (hl_mem hq))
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
  obtain ⟨hpert_int, hpert_integral⟩ := hpert data hdac hdprob hdmeas hdbdd
  have hdensity_meas : Measurable fun s =>
      ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s) :=
    ((Measure.measurable_rnDeriv Qa μ).ennreal_toReal.add
      (measurable_const.mul (measurable_perturbationDensity data hdmeas))).ennreal_ofReal
  rw [perturbedMeasure,
    integral_withDensity_eq_integral_toReal_smul hdensity_meas (by simp) F]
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

/-- **Equation (77)** (p. 1127): the perturbed measure is a probability measure.

Total mass is preserved because the charge integrates to zero against the constant function,
which is condition (76). -/
theorem perturbedMeasure_isProbability [SigmaFinite μ] [IsProbabilityMeasure P]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    IsProbabilityMeasure (perturbedMeasure μ Qa data η) := by
  rw [isProbabilityMeasure_iff_real]
  have hcharge : (data.map fun p =>
      p.1 * ∫ s, p.2.1 (wproj s) ∂p.2.2).sum = 0 := by
    simpa only [one_mul] using hvanish (fun _ => 1) (integrable_const 1)
  have hbridge := integral_perturbedMeasure hQaac hdac hdprob hdmeas hdbdd hnonneg
    (fun _ => 1) measurable_const ⟨1, by simp⟩
  simpa only [integral_const, smul_eq_mul, mul_one, probReal_univ, one_mul, hcharge,
    mul_zero, add_zero] using hbridge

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
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data) {η : ℝ}
    (hnonneg : ∀ᵐ s ∂μ, 0 ≤ densityOf μ Qa s + η * perturbationDensity μ data s) :
    (perturbedMeasure μ Qa data η).map obsMap = P := by
  letI : IsProbabilityMeasure (perturbedMeasure μ Qa data η) :=
    perturbedMeasure_isProbability hQaac hdac hdprob hdmeas hdbdd hvanish hnonneg
  ext A hA
  rw [← hQamap]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let g : Obs T Z X → ℝ := A.indicator fun _ => 1
  have hgmeas : Measurable g := measurable_const.indicator hA
  have hgint : Integrable g P := (integrable_const 1).indicator hA
  have hcharge := hvanish g hgint
  have hbridge := integral_perturbedMeasure hQaac hdac hdprob hdmeas hdbdd hnonneg
    (fun s => g (obsMap s)) (hgmeas.comp hobs) ⟨1, by
      intro s
      by_cases hs : obsMap s ∈ A <;> simp [g, hs]⟩
  have hmap_integral (Q : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q] :
      ∫ s, g (obsMap s) ∂Q = (Q.map obsMap).real A := by
    calc
      _ = ∫ y, g y ∂Q.map obsMap := by
        rw [integral_map hobs.aemeasurable hgmeas.aestronglyMeasurable]
      _ = _ := by simpa only [g] using integral_indicator_one (μ := Q.map obsMap) hA
  rw [← Measure.real_def, ← Measure.real_def, ← hmap_integral, ← hmap_integral]
  simpa only [hcharge, mul_zero, add_zero] using hbridge

/-- **Equations (79)–(80)** (p. 1127): conditional independence survives the perturbation. -/
theorem perturbedMeasure_condIndep [SigmaFinite μ]
    {Qa : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Qa] (hQaac : Qa ≪ μ)
    (hQaci : Qa.map (fun s => (wproj s, zproj s))
      = (Qa.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX)
    {data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X))}
    (hdac : ∀ p ∈ data, p.2.2 ≪ μ)
    (hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2)
    (hdmeas : ∀ p ∈ data, Measurable p.2.1)
    (hdbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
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
  have hpert_int := integrable_perturbationDensity (μ := μ) data hdprob hdmeas hdbdd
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
        (r : Ys × Ts × X → ℝ) (hrmeas : Measurable r)
        (hrbdd : ∃ D, ∀ w, |r w| ≤ D) :
        ∫ s, Fpair s * r (wproj s) ∂Q =
          ∫ s, Fkernel s * r (wproj s) ∂Q := by
      have hprod_meas : Measurable fun q : (Ys × Ts × X) × Z =>
          B.indicator (fun _ => (1 : ℝ)) q.1 * C.indicator (fun _ => (1 : ℝ)) q.2
            * r q.1 :=
        (((measurable_const.indicator hB).comp measurable_fst).mul
          ((measurable_const.indicator hC).comp measurable_snd)).mul
            (hrmeas.comp measurable_fst)
      calc
        _ = ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1 ∂Q.map pairMap := by
            symm
            exact integral_map hpairMap.aemeasurable hprod_meas.aestronglyMeasurable
        _ = ∫ q, B.indicator (fun _ => (1 : ℝ)) q.1 *
              C.indicator (fun _ => (1 : ℝ)) q.2 * r q.1
                ∂((Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X))
                  ⊗ₘ liftKernel PZX) := by rw [hci]
        _ = _ := by
          simpa only [Fkernel] using
            integral_compProd_rectangle B hB C hC r hrmeas hrbdd
    have hQa_integral : ∫ s, Fpair s ∂Qa = ∫ s, Fkernel s ∂Qa := by
      simpa only [mul_one] using
        hci_integral Qa (by simpa only [pairMap] using hQaci) (fun _ => 1)
          measurable_const ⟨1, by simp⟩
    have hscore_integral (p) (hp : p ∈ data) :
        ∫ s, Fpair s * p.2.1 (wproj s) ∂p.2.2 =
          ∫ s, Fkernel s * p.2.1 (wproj s) ∂p.2.2 := by
      letI : IsProbabilityMeasure p.2.2 := hdprob p hp
      exact hci_integral p.2.2 (by simpa only [pairMap] using hdata p hp) p.2.1
        (hdmeas p hp) (hdbdd p hp)
    have hsum :
        (data.map fun p =>
          p.1 * ∫ s, Fpair s * p.2.1 (wproj s) ∂p.2.2).sum =
        (data.map fun p =>
          p.1 * ∫ s, Fkernel s * p.2.1 (wproj s) ∂p.2.2).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [hscore_integral p hp]
    have hFpair_bridge :=
      integral_perturbedMeasure hQaac hdac hdprob hdmeas hdbdd hnonneg
        Fpair hFpair_meas hFpair_bdd
    have hFkernel_bridge :=
      integral_perturbedMeasure hQaac hdac hdprob hdmeas hdbdd hnonneg
        Fkernel hFkernel_meas hFkernel_bdd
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
            (fun _ => 1) measurable_const ⟨1, by simp⟩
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

/-- **Lemma A.3** (p. 1126).

Given a finite admissible collection whose conditional charge vanishes as in (76), and a base
measure whose density can absorb bounded perturbations (Assumption 4.1(ii)), the perturbed
measure lies in `Θ₀` and shifts `λ` by `η` times the charge at `ℓ`. -/
theorem exists_perturbation_mem_theta0 [SigmaFinite μ] [IsProbabilityMeasure P]
    (hobs : Measurable obsMap)
    {Sadm : Measure (Unobs Ys Ts Z X) → (Ys × Ts × X → ℝ) → Prop}
    (data : List (ℝ × (Ys × Ts × X → ℝ) × Measure (Unobs Ys Ts Z X)))
    (hdata : ∀ p ∈ data, p.2.2 ∈ Theta0 μ P obsMap PZX Qcal ∧ Sadm p.2.2 p.2.1)
    (hmeas : ∀ p ∈ data, Measurable p.2.1)
    (hbdd : ∀ p ∈ data, ∃ C, ∀ w, |p.2.1 w| ≤ C)
    (hvanish : ChargeVanishes P obsMap data)
    {Qa : Measure (Unobs Ys Ts Z X)} (hQa : Qa ∈ Theta0 μ P obsMap PZX Qcal)
    (habs : AbsorbsPerturbation μ Qcal Qa (perturbationDensity μ data))
    (ell : Ys × Ts × X → ℝ) (hellmeas : Measurable ell) (hell : ∃ C, ∀ w, |ell w| ≤ C) :
    ∃ Qpert ∈ Theta0 μ P obsMap PZX Qcal, ∃ η : ℝ, 0 < η ∧
      lam ell Qpert = lam ell Qa
        + η * (data.map fun p => p.1 * ∫ s, ell (wproj s) * p.2.1 (wproj s) ∂p.2.2).sum := by
  letI : IsProbabilityMeasure Qa := hQa.isProb
  have hdac : ∀ p ∈ data, p.2.2 ≪ μ := fun p hp => (hdata p hp).1.ac
  have hdprob : ∀ p ∈ data, IsProbabilityMeasure p.2.2 :=
    fun p hp => (hdata p hp).1.isProb
  have hdci : ∀ p ∈ data, p.2.2.map (fun s => (wproj s, zproj s)) =
      (p.2.2.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX :=
    fun p hp => (hdata p hp).1.condIndep
  obtain ⟨η, hη, hmem, hnonneg⟩ := habs
  let Qpert := perturbedMeasure μ Qa data η
  have hQpert_prob : IsProbabilityMeasure Qpert :=
    perturbedMeasure_isProbability hQa.ac hdac hdprob hmeas hbdd hvanish hnonneg
  have hQpert_induces : Qpert.map obsMap = P :=
    perturbedMeasure_induces hobs hQa.ac hQa.induces hdac hdprob hmeas hbdd hvanish hnonneg
  have hQpert_ci : Qpert.map (fun s => (wproj s, zproj s)) =
      (Qpert.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX :=
    perturbedMeasure_condIndep hQa.ac hQa.condIndep hdac hdprob hmeas hbdd hdci hnonneg
  have hdensity_meas : Measurable fun s =>
      ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s) :=
    ((Measure.measurable_rnDeriv Qa μ).ennreal_toReal.add
      (measurable_const.mul (measurable_perturbationDensity data hmeas))).ennreal_ofReal
  have hQpert_density : ∃ q ∈ Qcal, densityOf μ Qpert =ᵐ[μ] q := by
    refine ⟨fun s => densityOf μ Qa s + η * perturbationDensity μ data s, hmem, ?_⟩
    have hrn : Qpert.rnDeriv μ =ᵐ[μ] fun s =>
        ENNReal.ofReal (densityOf μ Qa s + η * perturbationDensity μ data s) := by
      simpa only [Qpert, perturbedMeasure] using
        Measure.rnDeriv_withDensity μ hdensity_meas
    filter_upwards [hrn, hnonneg] with s hs hnn
    change (Qpert.rnDeriv μ s).toReal =
      densityOf μ Qa s + η * perturbationDensity μ data s
    rw [hs, ENNReal.toReal_ofReal hnn]
  have hQpert_mem : Qpert ∈ Theta0 μ P obsMap PZX Qcal :=
    { isProb := hQpert_prob
      induces := hQpert_induces
      condIndep := hQpert_ci
      ac := perturbedMeasure_ac Qa data η
      density := hQpert_density }
  refine ⟨Qpert, hQpert_mem, η, hη, ?_⟩
  simpa only [Qpert, lam] using
    integral_perturbedMeasure hQa.ac hdac hdprob hmeas hbdd hnonneg
      (fun s => ell (wproj s)) (hellmeas.comp measurable_wproj) ⟨hell.choose, by
        intro s
        exact hell.choose_spec (wproj s)⟩

end Perturbation

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

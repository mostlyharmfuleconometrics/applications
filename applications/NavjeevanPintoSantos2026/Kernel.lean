import applications.NavjeevanPintoSantos2026.Yop

/-!
# Lemma A.1 and Corollary A.1 — the operator `Y` as a conditional expectation

Navjeevan–Pinto–Santos (2026), p. 1125. Corollary A.1 is the paper's equation (13):

> If Assumption 2.1 holds, `Q ∈ Θ₀`, and `f ∈ L¹(P)`, then
> `E_Q[f(Y, T, Z, X) | Y*, T*, X] = Y(f)`.

That is, `Y` maps functions of observables to functions of unobservables by taking
conditional expectations given `(Y*, T*, X)`. This is the single fact that both Lemma 4.2
and Theorem 4.1 rely on.

The paper proves it via Lemma A.1, a π–λ argument extending an identity from indicators to
`L¹`. In Lean that argument is unnecessary: Mathlib's
`condExp_prod_ae_eq_integral_condDistrib'` already performs the indicators → simple → `L¹`
extension, and the `compProd` form of Assumption 2.2(i) converts into the required
`condDistrib` statement by `condDistrib_ae_eq_of_measure_eq_compProd`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section CorollaryA1

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- **Lemma A.1** (p. 1125), in the form the development uses.

Assumption 2.2(i) in `compProd` form says `P_{Z|X}` is a version of the conditional law of
`Z` given `(Y*, T*, X)`. -/
theorem condDistrib_eq_liftKernel {Q : Measure (Unobs Ys Ts Z X)} [IsFiniteMeasure Q]
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q) :
    condDistrib zproj wproj Q
      =ᵐ[Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)] liftKernel (Ys := Ys) (Ts := Ts) PZX := by
  exact condDistrib_ae_eq_of_measure_eq_compProd wproj measurable_zproj.aemeasurable
    hQ.condIndep

/-- **Corollary A.1**, the paper's equation (13) (pp. 1106 and 1125):

`E_Q[f(Y, T, Z, X) | Y*, T*, X] = Y(f)` for every `Q ∈ Θ₀` and `f ∈ L¹(P)`. -/
theorem condExp_obs_eq_Yop {Q : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Q]
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q)
    (f : Obs T Z X → ℝ) (hf : Integrable f P) :
    Q[fun s => f (obs ev po s) | MeasurableSpace.comap wproj inferInstance]
      =ᵐ[Q] fun s => Yop ev po PZX f (wproj s) := by
  let obsAtMap : (Ys × Ts × X) × Z → Obs T Z X :=
    fun p => obsAt ev po p.1 p.2
  have hT : Measurable fun p : (Ys × Ts × X) × Z => ev p.1.2.1 p.2 :=
    hev.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  have hobsAtMap : Measurable obsAtMap := by
    exact (hpo.comp (measurable_fst.fst.prodMk hT)).prodMk
      (hT.prodMk (measurable_snd.prodMk measurable_fst.snd.snd))
  have hpair : Measurable fun s : Unobs Ys Ts Z X => (wproj s, zproj s) :=
    measurable_wproj.prodMk measurable_zproj
  have hmap : (Q.map fun s => (wproj s, zproj s)).map obsAtMap = P := by
    calc
      (Q.map fun s => (wproj s, zproj s)).map obsAtMap
          = Q.map (obsAtMap ∘ fun s => (wproj s, zproj s)) :=
        Measure.map_map hobsAtMap hpair
      _ = Q.map (obs ev po) := by
        congr 1
      _ = P := hQ.induces
  have hf_int : Integrable (fun p => f (obsAt ev po p.1 p.2))
      (Q.map fun s => (wproj s, zproj s)) := by
    have hf' : Integrable f ((Q.map fun s => (wproj s, zproj s)).map obsAtMap) := by
      rw [hmap]
      exact hf
    simpa only [obsAtMap, Function.comp_apply] using hf'.comp_measurable hobsAtMap
  have hA := condExp_prod_ae_eq_integral_condDistrib'
    (X := wproj) (Y := zproj) (μ := Q)
    (f := fun p => f (obsAt ev po p.1 p.2)) measurable_wproj
    measurable_zproj.aemeasurable hf_int
  have hker := MeasureTheory.ae_of_ae_map measurable_wproj.aemeasurable
    (condDistrib_eq_liftKernel hQ)
  filter_upwards [hA, hker] with s hs hks
  change Q[fun a => f (obsAt ev po (wproj a) (zproj a)) |
    MeasurableSpace.comap wproj inferInstance] s = Yop ev po PZX f (wproj s)
  rw [hs, hks, Yop, liftKernel, Kernel.comap_apply]

/-- `f ∘ obs` is `Q`-integrable whenever `f` is `P`-integrable, for `Q ∈ Θ₀`. -/
theorem integrable_comp_obs {Q : Measure (Unobs Ys Ts Z X)} [IsProbabilityMeasure Q]
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    (hQ : MemTheta0 μ P (obs ev po) PZX Qcal Q)
    (f : Obs T Z X → ℝ) (hf : Integrable f P) :
    Integrable (fun s => f (obs ev po s)) Q := by
  have hf' : Integrable f (Q.map (obs ev po)) := by
    rw [hQ.induces]
    exact hf
  simpa only [Function.comp_apply] using hf'.comp_measurable (measurable_obs hev hpo)

end CorollaryA1

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

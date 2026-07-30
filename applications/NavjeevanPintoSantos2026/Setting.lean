import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Navjeevan–Pinto–Santos (2026), Section 2 — the model

This file sets up the class of instrumental variables models studied in

> Manu Navjeevan, Rodrigo Pinto, and Andres Santos, *Identification in Instrumental
> Variables Models: The Central Role of Abadie's Kappa*, Econometrica 94(4), 2026,
> 1095–1133.

The paper does not fix a probability space: it works with measures on a fixed product
space of unobservables and compares those that induce the same law of observables.
We follow that literally.

## Main definitions

* `obs` — the observation map `(Y*, T*, Z, X) ↦ (Y*(T*(Z)), T*(Z), Z, X)`, which is
  Assumption 2.1(ii) made definitional.
* `Theta0` — the identified set `Θ₀` of Assumption 2.2 (p. 1098).
* `lam` — the parameter `λ_Q ≡ E_Q[ℓ(Y*, T*, X)]` of equation (1).
* `Identified` — well-defined identification of `λ_{Q₀}`: `ℓ` is integrable and `λ_Q`
  takes the same value on all of `Θ₀`.

## Implementation notes

The response type `T* : Z → T` is kept as an abstract measurable space `Ts` together
with an evaluation map `ev : Ts → Z → T`, rather than as the function space `Z → T`.
The paper only ever uses evaluation, and joint measurability of `(t*, z) ↦ t* z` fails
for a function-space σ-algebra unless `Z` is countable. Carrying `ev` abstractly keeps
the development general; `Sanity.lean` instantiates it concretely.

Similarly the potential outcome vector `Y*` is an abstract `Ys` with `po : Ys → T → ℝ`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Setting

variable {T Z X Ys Ts : Type*}

/-- The space of unobservables `(Y*, T*, Z, X)`. -/
abbrev Unobs (Ys Ts Z X : Type*) : Type _ := Ys × Ts × Z × X

/-- The space of observables `(Y, T, Z, X)`. -/
abbrev Obs (T Z X : Type*) : Type _ := ℝ × T × Z × X

variable (ev : Ts → Z → T) (po : Ys → T → ℝ)

/-- The realized treatment `T = T*(Z)`. -/
def realizedTreatment (s : Unobs Ys Ts Z X) : T := ev s.2.1 s.2.2.1

/-- The realized outcome `Y = Y*(T*(Z))`. -/
def realizedOutcome (s : Unobs Ys Ts Z X) : ℝ := po s.1 (realizedTreatment ev s)

/-- **Assumption 2.1(ii)** (p. 1098) as a map: `(Y*, T*, Z, X) ↦ (Y*(T*(Z)), T*(Z), Z, X)`.

A distribution `Q` of unobservables induces the law of observables `Q.map obs`, and two
distributions are *observationally equivalent* exactly when they have the same pushforward
under `obs`. -/
def obs (s : Unobs Ys Ts Z X) : Obs T Z X :=
  (realizedOutcome ev po s, realizedTreatment ev s, s.2.2.1, s.2.2.2)

/-- The covariate coordinate `X`. -/
def xproj (s : Unobs Ys Ts Z X) : X := s.2.2.2

/-- The instrument coordinate `Z`. -/
def zproj (s : Unobs Ys Ts Z X) : Z := s.2.2.1

/-- The unobserved heterogeneity together with covariates, `(Y*, T*, X)`. These are the
arguments of the function `ℓ` whose expectation is the parameter of interest. -/
def wproj (s : Unobs Ys Ts Z X) : Ys × Ts × X := (s.1, s.2.1, s.2.2.2)

variable {ev po}

@[simp] theorem obs_fst (s : Unobs Ys Ts Z X) :
    (obs ev po s).1 = po s.1 (ev s.2.1 s.2.2.1) := rfl

@[simp] theorem obs_snd_fst (s : Unobs Ys Ts Z X) :
    (obs ev po s).2.1 = ev s.2.1 s.2.2.1 := rfl

@[simp] theorem obs_zproj (s : Unobs Ys Ts Z X) : (obs ev po s).2.2.1 = zproj s := rfl

@[simp] theorem obs_xproj (s : Unobs Ys Ts Z X) : (obs ev po s).2.2.2 = xproj s := rfl

variable [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]

theorem measurable_zproj : Measurable (zproj : Unobs Ys Ts Z X → Z) :=
  measurable_snd.snd.fst

theorem measurable_xproj : Measurable (xproj : Unobs Ys Ts Z X → X) :=
  measurable_snd.snd.snd

theorem measurable_wproj : Measurable (wproj : Unobs Ys Ts Z X → Ys × Ts × X) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)

/-- Measurability of the observation map, given joint measurability of evaluation and of
the potential-outcome selector. -/
theorem measurable_obs
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2) :
    Measurable (obs ev po : Unobs Ys Ts Z X → Obs T Z X) := by
  have hT : Measurable fun s : Unobs Ys Ts Z X => realizedTreatment ev s :=
    hev.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)
  exact ((hpo.comp (measurable_fst.prodMk hT)).prodMk
    (hT.prodMk (measurable_zproj.prodMk measurable_xproj)))

end Setting

section IdentifiedSet

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]

/-- The instrument kernel `P_{Z|X}` viewed as a kernel on `(Y*, T*, X)` that ignores the
`(Y*, T*)` coordinates. This is the object Assumption 2.2(i) asserts is a version of the
conditional law of `Z` given `(Y*, T*, X)`. -/
noncomputable def liftKernel (PZX : Kernel X Z) : Kernel (Ys × Ts × X) Z :=
  PZX.comap (fun w : Ys × Ts × X => w.2.2) measurable_snd.snd

/-- `liftKernel` preserves the Markov property.

This instance matters for more than convenience. `Measure.compProd` is *defined* to be `0`
when the kernel is not s-finite, so without it the `condIndep` clause of `MemTheta0` would
read `Q.map _ = 0`, which no probability measure satisfies — making `Θ₀` empty and every
result about it vacuously true. Requiring `PZX` to be Markov rules this out. -/
instance liftKernel_isMarkovKernel (PZX : Kernel X Z) [IsMarkovKernel PZX] :
    IsMarkovKernel (liftKernel (Ys := Ys) (Ts := Ts) PZX) :=
  Kernel.IsMarkovKernel.comap _ _

/-- The real-valued density of `Q` with respect to `μ`.

The paper's `dQ/dμ`. We take `toReal` because Assumption 2.2(iii) places the density in a
Banach space contained in `L¹(μ)`, which is a space of real-valued functions. -/
noncomputable def densityOf (μ Q : Measure (Unobs Ys Ts Z X)) :
    Unobs Ys Ts Z X → ℝ :=
  fun s => (Q.rnDeriv μ s).toReal

/-- **Assumption 2.2** and the identified set `Θ₀` (p. 1098).

`Q` belongs to `Θ₀` when it is a probability measure that

* induces the same law of observables as `Q₀`, i.e. is observationally equivalent to it;
* makes `Z` conditionally independent of `(Y*, T*)` given `X`, in the form "the conditional
  law of `Z` given `(Y*, T*, X)` depends on `X` alone and equals the supplied kernel `PZX`";
* is absolutely continuous with respect to the dominating measure `μ`;
* has density in the admissible class `Qcal`.

The conditional independence clause is stated as the disintegration identity

```
law of ((Y*,T*,X), Z) = (law of (Y*,T*,X)) ⊗ₘ P_{Z|X}
```

rather than via `ProbabilityTheory.CondIndepFun`. This says exactly that `P_{Z|X}` is a
version of the conditional law of `Z` given `(Y*, T*, X)` and that it depends on `X` alone,
which is Assumption 2.2(i) together with the choice of `PZX` as data. Three reasons to
prefer it: it avoids imposing `StandardBorelSpace` on the unobservable space, which would
fail for a genuine function space of response types; it is manifestly *linear* in `Q`, which
is what makes convexity of `Θ₀` (Lemma 4.1) tractable, whereas `CondIndepFun` is not visibly
preserved by mixtures; and it is the form the proof of Lemma A.1 consumes. -/
structure MemTheta0
    (μ : Measure (Unobs Ys Ts Z X)) (P : Measure (Obs T Z X))
    (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (PZX : Kernel X Z) (Qcal : Set (Unobs Ys Ts Z X → ℝ))
    (Q : Measure (Unobs Ys Ts Z X)) : Prop where
  /-- `Q` is a probability measure. -/
  isProb : IsProbabilityMeasure Q
  /-- `Q` is observationally equivalent to `Q₀`: it induces `P`. -/
  induces : Q.map obsMap = P
  /-- Assumption 2.2(i): `(Y*, T*) ⊥⊥ Z | X` under `Q`, as a disintegration identity. -/
  condIndep : Q.map (fun s => (wproj s, zproj s))
    = (Q.map (wproj : Unobs Ys Ts Z X → Ys × Ts × X)) ⊗ₘ liftKernel PZX
  /-- Assumption 2.2(ii): `Q ≪ μ`. -/
  ac : Q ≪ μ
  /-- Assumption 2.2(iii): `dQ/dμ ∈ 𝒬`. -/
  density : ∃ q ∈ Qcal, densityOf μ Q =ᵐ[μ] q

/-- The identified set `Θ₀` of Assumption 2.2 (p. 1098). -/
def Theta0
    (μ : Measure (Unobs Ys Ts Z X)) (P : Measure (Obs T Z X))
    (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (PZX : Kernel X Z) (Qcal : Set (Unobs Ys Ts Z X → ℝ)) :
    Set (Measure (Unobs Ys Ts Z X)) :=
  {Q | MemTheta0 μ P obsMap PZX Qcal Q}

/-- The parameter `λ_Q ≡ E_Q[ℓ(Y*, T*, X)]` of equation (1) (p. 1098). -/
noncomputable def lam (ell : Ys × Ts × X → ℝ) (Q : Measure (Unobs Ys Ts Z X)) : ℝ :=
  ∫ s, ell (wproj s) ∂Q

/-- Assumption 4.1(i): `ℓ(Y*, T*, X)` is integrable under every law in the identified set. -/
def IntegrableOnTheta
    (μ : Measure (Unobs Ys Ts Z X)) (P : Measure (Obs T Z X))
    (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (PZX : Kernel X Z) (Qcal : Set (Unobs Ys Ts Z X → ℝ))
    (ell : Ys × Ts × X → ℝ) : Prop :=
  ∀ Q ∈ Theta0 μ P obsMap PZX Qcal, Integrable (fun s => ell (wproj s)) Q

/-- Identification of `λ_{Q₀}` (p. 1098).

The integrability clause is essential: Mathlib's Bochner integral is totalized to `0` for
non-integrable functions, so equality of bare integrals would otherwise allow spurious
"identification" through two undefined expectations. -/
def Identified
    (μ : Measure (Unobs Ys Ts Z X)) (P : Measure (Obs T Z X))
    (obsMap : Unobs Ys Ts Z X → Obs T Z X)
    (PZX : Kernel X Z) (Qcal : Set (Unobs Ys Ts Z X → ℝ))
    (ell : Ys × Ts × X → ℝ) : Prop :=
  IntegrableOnTheta μ P obsMap PZX Qcal ell ∧
    ∀ Q₁ ∈ Theta0 μ P obsMap PZX Qcal, ∀ Q₂ ∈ Theta0 μ P obsMap PZX Qcal,
      lam ell Q₁ = lam ell Q₂

end IdentifiedSet

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

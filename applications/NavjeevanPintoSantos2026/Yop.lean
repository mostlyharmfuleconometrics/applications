import applications.NavjeevanPintoSantos2026.Setting

/-!
# The operator `Y` of equation (12)

Navjeevan–Pinto–Santos (2026), p. 1106, define for `f ∈ L¹(P)`

```
Y(f)(y, t*, x) = ∑_{t ∈ T} E_{P_{Z|X}}[ f(y(t), t, Z, x) · 1{t*(Z) = t} ]
```

Because exactly one `t ∈ T` satisfies `t = t*(z)` for each `z`, the summand collapses and
this equals

```
Y(f)(y, t*, x) = E_{P_{Z|X}}[ f(y(t*(Z)), t*(Z), Z, x) ].
```

We take the collapsed form as the definition — it is the form every proof consumes, it
needs no finiteness of `T`, and it is literally the paper's own equation (20) of Remark 4.2
(p. 1109). The paper's equation (12) is recovered as `Yop_eq_sum`.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Yop

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]

/-- The observable value seen at unobservable `w = (Y*, T*, X)` when the instrument takes
value `z`. This is `(Y*(T*(z)), T*(z), z, X)`. -/
def obsAt (ev : Ts → Z → T) (po : Ys → T → ℝ) (w : Ys × Ts × X) (z : Z) : Obs T Z X :=
  (po w.1 (ev w.2.1 z), ev w.2.1 z, z, w.2.2)

/-- **The operator `Y`** of equation (12) (p. 1106), in collapsed form. -/
noncomputable def Yop (ev : Ts → Z → T) (po : Ys → T → ℝ) (PZX : Kernel X Z)
    (f : Obs T Z X → ℝ) : Ys × Ts × X → ℝ :=
  fun w => ∫ z, f (obsAt ev po w z) ∂(PZX w.2.2)

variable {ev : Ts → Z → T} {po : Ys → T → ℝ}

/-- `obs` factors through `obsAt`: the observation map is `obsAt` evaluated at the realized
instrument. This is the bridge between `Setting.obs` and `Yop`. -/
theorem obs_eq_obsAt (s : Unobs Ys Ts Z X) :
    obs ev po s = obsAt ev po (wproj s) (zproj s) := rfl

/-- The integrand of equation (12), before integration: for each `z` exactly one term of the
sum survives. -/
theorem obsAt_indicator_sum [Fintype T] [DecidableEq T]
    (f : Obs T Z X → ℝ) (w : Ys × Ts × X) (z : Z) :
    f (obsAt ev po w z)
      = ∑ t : T, Set.indicator {z' | ev w.2.1 z' = t}
          (fun z' => f (po w.1 t, t, z', w.2.2)) z := by
  simp [Set.indicator_apply, obsAt]

/-- **Equation (12)** (p. 1106) in the paper's own form, as a finite sum of integrals.

The integrability hypothesis is what licenses exchanging the finite sum with the integral. -/
theorem Yop_eq_sum [Fintype T] [DecidableEq T]
    (PZX : Kernel X Z) (f : Obs T Z X → ℝ) (w : Ys × Ts × X)
    (hint : ∀ t : T, Integrable (fun z => Set.indicator {z' | ev w.2.1 z' = t}
      (fun z' => f (po w.1 t, t, z', w.2.2)) z) (PZX w.2.2)) :
    Yop ev po PZX f w
      = ∑ t : T, ∫ z, Set.indicator {z' | ev w.2.1 z' = t}
          (fun z' => f (po w.1 t, t, z', w.2.2)) z ∂(PZX w.2.2) := by
  rw [Yop]
  simp_rw [obsAt_indicator_sum (ev := ev) (po := po) f w]
  exact integral_finset_sum Finset.univ fun t _ => hint t

end Yop

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

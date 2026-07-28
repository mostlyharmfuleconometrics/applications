import applications.NavjeevanPintoSantos2026.Kernel

/-!
# Lemma 4.2

Navjeevan–Pinto–Santos (2026), p. 1106:

> Let Assumptions 2.1 and 2.2 hold, and `ℓ` satisfy `Q̄(Y(κ) = ℓ) = 1` for some
> `κ ∈ L¹(P)`. Then `ℓ ∈ L¹(Q)` for all `Q ∈ Θ₀` and
> `E_Q[ℓ(Y*, T*, X)] = E_P[κ(Y, T, Z, X)]`.

The proof (p. 1120) is short once Corollary A.1 is available. Since every `Q ∈ Θ₀` is
absolutely continuous with respect to `Q̄` (Lemma 4.1), the hypothesis `Y(κ) = ℓ` holds
`Q`-almost everywhere too. Corollary A.1 then identifies `ℓ(Y*, T*, X)` with
`E_Q[κ(Y, T, Z, X) | Y*, T*, X]`, from which integrability is immediate and the value
follows by the law of iterated expectations together with `Q.map obs = P`.

The domination hypothesis is taken as an argument here rather than pulled from
`Dominating.lean`, so that Lemma 4.2 — and hence Theorem 4.1's sufficiency direction — does
not wait on the harder half of Lemma 4.1.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Lemma42

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {ev : Ts → Z → T} {po : Ys → T → ℝ}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- **Lemma 4.2** (p. 1106).

`hell` is the paper's hypothesis `Q̄(Y(κ) = ℓ) = 1`, and `hdom` is the conclusion of
Lemma 4.1 that `Q̄` dominates the identified set. -/
theorem lemma42
    (hev : Measurable fun p : Ts × Z => ev p.1 p.2)
    (hpo : Measurable fun p : Ys × T => po p.1 p.2)
    {Qbar : Measure (Unobs Ys Ts Z X)}
    (hdom : ∀ Q ∈ Theta0 μ P (obs ev po) PZX Qcal, Q ≪ Qbar)
    (kappa : Obs T Z X → ℝ) (hkappa : Integrable kappa P)
    (ell : Ys × Ts × X → ℝ)
    (hell : ∀ᵐ s ∂Qbar, Yop ev po PZX kappa (wproj s) = ell (wproj s))
    {Q : Measure (Unobs Ys Ts Z X)} (hQ : Q ∈ Theta0 μ P (obs ev po) PZX Qcal) :
    Integrable (fun s => ell (wproj s)) Q ∧ lam ell Q = ∫ o, kappa o ∂P := by
  sorry

end Lemma42

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

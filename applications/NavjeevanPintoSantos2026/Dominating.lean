import applications.NavjeevanPintoSantos2026.IdentifiedSet

/-!
# Lemma 4.1, dominating half

Navjeevan–Pinto–Santos (2026), p. 1105:

> If Assumptions 2.1 and 2.2 hold, then … there is a `Q̄ ∈ Θ₀` such that all `Q ∈ Θ₀` are
> absolutely continuous with respect to `Q̄`.

The proof (pp. 1118–1120) has two clearly separable parts.

**Part 1 — the domination mechanism.** Once one has a density `q₀` that is `μ`-almost
everywhere strictly positive, the measure `Q̄ = μ.withDensity q₀` dominates *every* measure
absolutely continuous with respect to `μ`, and in particular every element of `Θ₀`. This is
equation (53) of the paper and is proved here as
`absolutelyContinuous_withDensity_of_ae_pos`.

**Part 2 — constructing `q₀`.** Equations (47)–(52): the density set
`D₀ = {dQ/dμ : Q ∈ Θ₀}` is separable in `L¹(μ)` because `μ` is separable; a countable dense
family `{dQ_i/dμ}` is extracted; the weights of (47) form `f_n = ∑_{i≤n} λ_{in} dQ_i/dμ`,
which lies in `𝒬` by convexity and is Cauchy in the Banach space `𝐐` by (48); completeness
and closedness of `𝒬` give the limit `q₀ ∈ 𝒬`, which is a.e. positive because every
`λ_{in} > 0`.

## Status

Part 1 is proved. Part 2 is **not** formalised, and `exists_dominating_mem_theta0` below is
stated but left as `sorry`.

The obstruction is a deliberate and documented limitation of the present encoding, not a
tactic failure. Assumption 2.2(iii) places `dQ/dμ` in a closed convex subset `𝒬` of a
Banach space `𝐐` whose norm dominates `‖·‖_{μ,1}`, and equations (48)–(49) are a Cauchy
argument *in that norm*. Here `Qcal : Set (Unobs Ys Ts Z X → ℝ)` is a set of raw functions
carrying no norm and no topology, so the Cauchy step cannot even be stated. Formalising
Part 2 requires restating the density clause of `MemTheta0` in terms of `MeasureTheory.Lp`
— which the reconnaissance confirmed is well supported (`MeasureTheory.IsSeparable`,
`MeasureTheory.Lp.SecondCountableTopology`, `Convex.sum_mem`,
`cauchySeq_tendsto_of_isComplete`) — and that refactor would change the statement of
`MemTheta0` and hence every result already proved against it.

Downstream results are structured so that nothing depends on this gap: Lemma 4.2 and
Theorem 4.1's sufficiency direction both take the domination property as a hypothesis
(`hdom`) rather than importing it from here.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Dominating

variable {T Z X Ys Ts : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  {μ : Measure (Unobs Ys Ts Z X)} {P : Measure (Obs T Z X)}
  {obsMap : Unobs Ys Ts Z X → Obs T Z X}
  {PZX : Kernel X Z} [IsMarkovKernel PZX] {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- **Equation (53)** (p. 1120), the domination mechanism of Lemma 4.1.

A measure with an almost-everywhere strictly positive density with respect to `μ` dominates
every measure that is itself absolutely continuous with respect to `μ`. -/
theorem absolutelyContinuous_withDensity_of_ae_pos
    {q₀ : Unobs Ys Ts Z X → ℝ≥0∞} (hq₀ : AEMeasurable q₀ μ) (hpos : ∀ᵐ s ∂μ, q₀ s ≠ 0)
    {Q : Measure (Unobs Ys Ts Z X)} (hQ : Q ≪ μ) :
    Q ≪ μ.withDensity q₀ :=
  hQ.trans (withDensity_absolutelyContinuous' hq₀ hpos)

/-- **Lemma 4.1**, dominating half (p. 1105).

Not proved: see the module docstring. The construction of the dominating density needs the
Banach-space structure of Assumption 2.2(iii), which the present encoding of `Qcal` does not
carry. -/
theorem exists_dominating_mem_theta0
    (hne : (Theta0 μ P obsMap PZX Qcal).Nonempty) (hQcal : Convex ℝ Qcal) :
    ∃ Qbar ∈ Theta0 μ P obsMap PZX Qcal,
      ∀ Q ∈ Theta0 μ P obsMap PZX Qcal, Q ≪ Qbar := by
  sorry

end Dominating

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

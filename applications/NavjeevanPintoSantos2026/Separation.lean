import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Weak-topology separation — the abstract core of Theorem 4.1

This file is the functional-analytic layer of Theorem 4.1 of Navjeevan, Pinto and Santos
(2026). It contains no measure theory: everything is stated for a real vector space `E`
paired with a space `F` of linear functionals through a bilinear map `B`, and `E` carries
the weak topology `σ(E, F)` (Mathlib's `WeakBilin B`).

The paper's necessity argument (pp. 1120–1121) invokes four results of Aliprantis and
Border (2006):

* **Theorem 5.73** — the dual of `(B', σ(B', ℬ))` is `ℬ`. This is Mathlib's
  `LinearMap.dualEmbedding_surjective`, the Weak Representation Theorem.
* **Lemma 2.53** — the `τ` topology on `R ∪ {ℓ}` is the relative `σ(B', ℬ)` topology.
  Avoided entirely here by phrasing membership as `ℓ ∈ closure R` in `WeakBilin B`.
* **Corollary 5.80** — separation of a point from a closed subspace. Not in Mathlib in any
  form; `exists_dual_eq_zero_of_notMem_closed_submodule` below derives it from
  `geometric_hahn_banach_closed_point`.
* **Theorem 2.4 / 2.14** — nets and closure. Avoided: `closure` is used directly, which is
  the faithful reading of footnote 9 (p. 1108), where the paper notes that its conclusion
  delivers a net rather than a sequence.

## Main results

* `exists_dual_eq_zero_of_notMem_closed_submodule` — Hahn–Banach for a point outside a
  closed subspace of a locally convex space. This is of independent interest and fills a
  genuine Mathlib gap.
* `mem_weak_closure_iff` — `ℓ` lies in the `σ(E, F)`-closure of a subspace `R` if and only
  if every `b : F` annihilating `R` also annihilates `ℓ`. This is the form Theorem 4.1 uses.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open Topology Filter

/-- **Hahn–Banach separation of a point from a closed subspace**
(Aliprantis–Border 2006, Corollary 5.80).

Mathlib has the convex-*set* version, `geometric_hahn_banach_closed_point`, but not the
subspace version. The derivation is the standard one: separate to get `f a < u` on the
subspace and `u < f x`; then `0 = f 0 < u`, and if `f a ≠ 0` for some `a` in the subspace,
the rescaled point `((u + 1) / f a) • a` also lies in the subspace and has `f`-value
`u + 1 > u`, a contradiction. Hence `f` vanishes on the subspace while `f x > u > 0`. -/
theorem exists_dual_eq_zero_of_notMem_closed_submodule
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ f : StrongDual ℝ E, (∀ a ∈ S, f a = 0) ∧ f x ≠ 0 := by
  obtain ⟨f, u, hfS, hfx⟩ :=
    geometric_hahn_banach_closed_point (s := (S : Set E)) S.convex hS hx
  have hu : (0 : ℝ) < u := by simpa using hfS 0 S.zero_mem
  have hzero : ∀ a ∈ S, f a = 0 := by
    intro a ha
    by_contra h
    have := hfS _ (S.smul_mem ((u + 1) / f a) ha)
    rw [map_smul] at this
    simp only [smul_eq_mul] at this
    rw [div_mul_cancel₀ _ h] at this
    linarith
  exact ⟨f, hzero, by intro h; rw [h] at hfx; linarith⟩

section LayerA

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

set_option backward.isDefEq.respectTransparency false in
/-- **Aliprantis–Border Corollary 5.80, weak-topology form.**

If `ell` is not in the `σ(E, F)`-closure of the subspace `R`, then some `b : F` annihilates
`R` but not `ell`. This is the step that produces the functional `B₀` of the paper's
equation (54). -/
theorem exists_pairing_eq_zero_of_notMem_weak_closure
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (R : Submodule ℝ E) (ell : E)
    (h : ell ∉ closure (X := WeakBilin B) (R : Set E)) :
    ∃ b : F, (∀ r ∈ R, B r b = 0) ∧ B ell b ≠ 0 := by
  let R' : Submodule ℝ (WeakBilin B) := R
  have hell : (ell : WeakBilin B) ∉ R'.topologicalClosure := fun hm => h hm
  obtain ⟨f, hf0, hfne⟩ :=
    exists_dual_eq_zero_of_notMem_closed_submodule (E := WeakBilin B)
      R'.topologicalClosure (Submodule.isClosed_topologicalClosure _) hell
  obtain ⟨b, rfl⟩ := LinearMap.dualEmbedding_surjective B f
  refine ⟨b, fun r hr => ?_, ?_⟩
  · simpa [WeakBilin.eval] using hf0 r (Submodule.le_topologicalClosure R' hr)
  · simpa [WeakBilin.eval] using hfne

/-- The converse direction: an annihilating pairing certifies non-membership in the closure. -/
theorem notMem_weak_closure_of_pairing
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (R : Submodule ℝ E) (ell : E)
    {b : F} (hb : ∀ r ∈ R, B r b = 0) (hell : B ell b ≠ 0) :
    ell ∉ closure (X := WeakBilin B) (R : Set E) := by
  intro hmem
  have hcl : IsClosed (X := WeakBilin B) {x : WeakBilin B | B x b = 0} :=
    isClosed_eq (WeakBilin.eval_continuous B b) continuous_const
  exact hell (closure_minimal (X := WeakBilin B) (fun r hr => hb r hr) hcl hmem)

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the weak closure of a subspace, characterised by annihilators.

This is the workhorse form used by Theorem 4.1: `ℓ` is in the `τ`-closure of `R` exactly
when every functional in `ℬ` that kills `R` also kills `ℓ`. -/
theorem mem_weak_closure_iff (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (R : Submodule ℝ E) (ell : E) :
    ell ∈ closure (X := WeakBilin B) (R : Set E) ↔
      ∀ b : F, (∀ r ∈ R, B r b = 0) → B ell b = 0 := by
  constructor
  · intro hmem b hb
    by_contra hne
    exact notMem_weak_closure_of_pairing B R ell hb hne hmem
  · intro hall
    by_contra hnot
    obtain ⟨b, hb0, hbne⟩ := exists_pairing_eq_zero_of_notMem_weak_closure B R ell hnot
    exact hbne (hall b hb0)

end LayerA

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

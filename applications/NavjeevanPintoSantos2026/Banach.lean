import applications.NavjeevanPintoSantos2026.Setting
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# The Banach density space

Assumption 2.2(iii) of Navjeevan–Pinto–Santos places the Radon–Nikodym densities in a
closed convex subset `𝒬` of a Banach space `𝐐` whose norm is stronger than the `L¹(μ)`
norm.  This module records that structure without choosing a particular function space.

`BanachDensityModel` uses a continuous linear injection `𝐐 → L¹(μ)`.  Continuity is the
formal version of the stronger-norm assumption, and injectivity says that `𝐐` is genuinely
a subspace of `L¹(μ)`.  Its `realizes` field connects the abstract closed convex set to the
raw representatives retained by `MemTheta0`.

The paper's `𝒬` is a subset of `L¹(μ)`, hence consists of almost-everywhere equivalence
classes.  In contrast, the pre-existing `Qcal` field of `MemTheta0` contains raw functions.
Accordingly, `realizes` deliberately makes `Qcal` the `μ`-a.e.-saturation of the represented
subset: pointwise restrictions must first be expressed as their corresponding `L¹` class.
-/

namespace HansenEconometrics
namespace Applications
namespace NavjeevanPintoSantos2026

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

section BanachDensity

variable {T Z X Ys Ts QSpace : Type*}
  [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace X]
  [MeasurableSpace Ys] [MeasurableSpace Ts]
  [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace] [CompleteSpace QSpace]

/-- A realization of the paper's Banach density space `𝐐` and its admissible subset `𝒬`.

The raw set `Qcal` remains in `MemTheta0` so the basic model does not depend on a chosen
Banach presentation.  `realizes` identifies its members, modulo `μ`-a.e. equality, with
the image of `admissible` in `L¹(μ)`.  Its biconditional is intentional: because the
paper's density set lives in `L¹`, `Qcal` represents all raw versions of those equivalence
classes rather than pointwise-selected representatives. -/
structure BanachDensityModel
    (QSpace : Type*) [NormedAddCommGroup QSpace] [NormedSpace ℝ QSpace]
    [CompleteSpace QSpace]
    (μ : Measure (Unobs Ys Ts Z X)) (Qcal : Set (Unobs Ys Ts Z X → ℝ)) where
  /-- The paper's closed convex density set `𝒬`, represented inside `𝐐`. -/
  admissible : Set QSpace
  /-- Convexity in the `𝐐` normed-vector-space layer. -/
  convex_admissible : Convex ℝ admissible
  /-- Closedness in the `𝐐` norm topology. -/
  closed_admissible : IsClosed admissible
  /-- The continuous inclusion `𝐐 ↪ L¹(μ)`; continuity encodes the stronger norm. -/
  toL1 : QSpace →L[ℝ] (Unobs Ys Ts Z X →₁[μ] ℝ)
  /-- `𝐐` is a subspace, rather than merely a parametrization, of `L¹(μ)`. -/
  toL1_injective : Function.Injective toL1
  /-- The abstract admissible set and the raw density representatives agree modulo `μ`. -/
  realizes : ∀ f : Unobs Ys Ts Z X → ℝ, f ∈ Qcal ↔
    ∃ q ∈ admissible, f =ᵐ[μ] fun s => toL1 q s

variable {μ : Measure (Unobs Ys Ts Z X)}
  {Qcal : Set (Unobs Ys Ts Z X → ℝ)}

/-- The Radon–Nikodym density as an element of `L¹(μ)`. -/
noncomputable def densityL1 (μ Q : Measure (Unobs Ys Ts Z X)) [IsFiniteMeasure Q] :
    Unobs Ys Ts Z X →₁[μ] ℝ :=
  Measure.integrable_toReal_rnDeriv.toL1 (densityOf μ Q)

/-- Extract a `𝐐` representative of the density of a member of `Θ₀`. -/
theorem BanachDensityModel.exists_density_rep_ae
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    {P : Measure (Obs T Z X)}
    {obsMap : Unobs Ys Ts Z X → Obs T Z X}
    {PZX : Kernel X Z} {Q : Measure (Unobs Ys Ts Z X)}
    (hQ : Q ∈ Theta0 μ P obsMap PZX Qcal) :
    ∃ q ∈ model.admissible, densityOf μ Q =ᵐ[μ] fun s => model.toL1 q s := by
  obtain ⟨f, hf, hdf⟩ := hQ.density
  obtain ⟨q, hq, hfq⟩ := (model.realizes f).mp hf
  exact ⟨q, hq, hdf.trans hfq⟩

/-- The `L¹(μ)` form of `exists_density_rep_ae`. -/
theorem BanachDensityModel.exists_density_rep
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    {P : Measure (Obs T Z X)}
    {obsMap : Unobs Ys Ts Z X → Obs T Z X}
    {PZX : Kernel X Z} {Q : Measure (Unobs Ys Ts Z X)} [IsFiniteMeasure Q]
    (hQ : Q ∈ Theta0 μ P obsMap PZX Qcal) :
    ∃ q ∈ model.admissible, densityL1 μ Q = model.toL1 q := by
  obtain ⟨q, hq, hdq⟩ := model.exists_density_rep_ae hQ
  refine ⟨q, hq, ?_⟩
  unfold densityL1
  rw [← Integrable.toL1_coeFn (model.toL1 q) (L1.integrable_coeFn (model.toL1 q))]
  exact (Integrable.toL1_eq_toL1_iff
    (densityOf μ Q) (fun s => model.toL1 q s)
    Measure.integrable_toReal_rnDeriv (L1.integrable_coeFn (model.toL1 q))).2
      hdq

/-- A canonical raw representative of an admissible Banach-space density belongs to `Qcal`. -/
theorem BanachDensityModel.coe_toL1_mem
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    {q : QSpace} (hq : q ∈ model.admissible) :
    (fun s => model.toL1 q s) ∈ Qcal :=
  (model.realizes _).2 ⟨q, hq, Filter.EventuallyEq.rfl⟩

/-- The raw representative class is convex because it realizes a convex subset of `𝐐`. -/
theorem BanachDensityModel.convex_Qcal
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal) :
    Convex ℝ Qcal := by
  intro f hf g hg a b ha hb hab
  obtain ⟨qf, hqf, hf⟩ := (model.realizes f).mp hf
  obtain ⟨qg, hqg, hg⟩ := (model.realizes g).mp hg
  refine (model.realizes _).2
    ⟨a • qf + b • qg, model.convex_admissible hqf hqg ha hb hab, ?_⟩
  have hsmul_f := Lp.coeFn_smul a (model.toL1 qf)
  have hsmul_g := Lp.coeFn_smul b (model.toL1 qg)
  have hadd := Lp.coeFn_add (a • model.toL1 qf) (b • model.toL1 qg)
  filter_upwards [hf, hg, hsmul_f, hsmul_g, hadd] with s hfs hgs haf hbg hab'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at haf hbg hab' ⊢
  rw [hfs, hgs, map_add, map_smul, map_smul, hab', haf, hbg]

/-- Assumption 4.1(ii): some admissible law has density in the norm interior of `𝒬`. -/
def HasInteriorDensity
    (model : BanachDensityModel (QSpace := QSpace) μ Qcal)
    (P : Measure (Obs T Z X))
    (obsMap : Unobs Ys Ts Z X → Obs T Z X) (PZX : Kernel X Z) : Prop :=
  ∃ Q ∈ Theta0 μ P obsMap PZX Qcal, ∃ q ∈ interior model.admissible,
    densityOf μ Q =ᵐ[μ] fun s => model.toL1 q s

end BanachDensity

end NavjeevanPintoSantos2026
end Applications
end HansenEconometrics

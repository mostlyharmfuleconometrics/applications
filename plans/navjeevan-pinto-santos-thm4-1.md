# Plan: Formalizing Lemmas 4.1, 4.2 and Theorem 4.1 of Navjeevan–Pinto–Santos (2026)

Target paper: Manu Navjeevan, Rodrigo Pinto, Andres Santos, *Identification in
Instrumental Variables Models: The Central Role of Abadie's Kappa*,
**Econometrica** 94(4), July 2026, 1095–1133.

Branch: `navjeevan-pinto-santos-thm4-1`.
Source PDF: `applications/ecta70060.pdf`.
Proofs live in Appendix A, pp. 1118–1127.

Scope is **Lemma 4.1, Lemma 4.2, and Theorem 4.1** (§4.1–4.2, pp. 1105–1108).
Corollaries 4.1–4.4 and Theorems 4.2, 4.3, 5.1, 5.2 are explicit non-goals; the
scaffolding is designed so Corollary 4.1 and Corollary 4.2 are cheap follow-ons.

---

## 1. Mathematical content

### 1.1 Setting

The paper does not fix a probability space. It works with **measures on a fixed
product space** of unobservables. Formalize that literally:

| Paper | Lean |
|---|---|
| `T ≡ {t₁,…,t_d}` treatment values | `T : Type*`, `[Fintype T]`, `[MeasurableSpace T]`, `[MeasurableSingletonClass T]` |
| `Z` instrument values | `Z : Type*`, `[MeasurableSpace Z]` |
| `X` covariate values | `X : Type*`, `[MeasurableSpace X]` |
| `Y* ≡ (Y*(t₁),…,Y*(t_d)) ∈ 𝐘* ⊆ ℝ^d` | `Ys := T → ℝ` |
| `T* : Z → T` response type | `Ts := Z → T` (with a measurable structure; see §3.1) |
| the unobservable space | `S := Ys × Ts × Z × X` |
| observables `(Y, T, Z, X)` | `O := ℝ × T × Z × X` |
| Assumption 2.1(ii): `T = T*(Z)`, `Y = Y*(T)` | `obs : S → O`, `obs (y, t✱, z, x) = (y (t✱ z), t✱ z, z, x)` |
| `Q₀` = law of `(Y*, T*, Z, X)` | `Q₀ : Measure S`, `IsProbabilityMeasure Q₀` |
| `P` = law of `(Y, T, Z, X)` | `P : Measure O`, defined as `Q₀.map obs` |

This makes Assumption 2.1 definitional rather than a hypothesis, which is the
single biggest simplification available and is faithful: "observationally
equivalent to `Q₀`" is exactly `Q.map obs = P`.

### 1.2 The identified set

```
Θ₀ ≡ { Q : Q is obs. equiv. to Q₀, (Y*,T*) ⊥⊥ Z | X under Q, Q ≪ μ, dQ/dμ ∈ 𝒬 }
```

as a `structure` with four fields (`induces : Q.map obs = P`, `condIndep`,
`ac : Q ≪ μ`, `density : Q.rnDeriv μ ∈ 𝒬`), plus `IsProbabilityMeasure Q`.

Background data carried in a `structure Model`: the dominating separable
probability measure `μ : Measure S` (Assumption 2.2(ii)), the Banach space
`𝐐` with `‖·‖_𝐐` weakly stronger than `‖·‖_{μ,1}`, and the closed convex
`𝒬 ⊆ 𝐐 ∩ L¹(μ)` (Assumption 2.2(iii)).

The parameter is `λ Q ≡ ∫ ℓ(y, t✱, x) dQ` for a fixed `ℓ`, and

```
Identified ℓ ≡ ∀ Q₁ Q₂ ∈ Θ₀, λ Q₁ = λ Q₂
```

### 1.3 The operator `Y`, equation (12)

For `f ∈ L¹(P)`,

```
Y(f)(y, t✱, x) ≡ Σ_{t ∈ T} E_{P_{Z|X}}[ f(y(t), t, Z, x) · 1{t✱(Z) = t} ]
```

`P_{Z|X}` is supplied as a **Markov kernel** `PZX : Kernel X Z` together with a
hypothesis tying it to `P` (see §3.2), rather than constructed by
disintegration. Since `T` is a `Fintype`, the outer sum is a `Finset.sum` and
the whole definition is elementary:

```lean
noncomputable def Yop (PZX : Kernel X Z) (f : O → ℝ) : Ys × Ts × X → ℝ :=
  fun p => ∑ t : T, ∫ z, f (p.1 t, t, z, p.2.2) * Set.indicator {z | p.2.1 z = t} 1 z
             ∂(PZX p.2.2)
```

`R ≡ { Y(κ) : κ ∈ L¹(P) }`, viewed inside the space of functions of `(Y*, T*, X)`.

### 1.4 The three targets

**Lemma 4.1** (p. 1105; proof pp. 1118–1120).
> If Assumptions 2.1 and 2.2 hold, then `Θ₀` is convex and there is a
> `Q̄ ∈ Θ₀` such that all `Q ∈ Θ₀` are absolutely continuous w.r.t. `Q̄`.

**Lemma 4.2** (p. 1106; proof p. 1120).
> Let Assumptions 2.1 and 2.2 hold, and `ℓ` satisfy `Q̄(Y(κ) = ℓ) = 1` for some
> `κ ∈ L¹(P)`. Then `ℓ ∈ L¹(Q)` for all `Q ∈ Θ₀` and
> `E_Q[ℓ(Y*,T*,X)] = E_P[κ(Y,T,Z,X)]`.

**Theorem 4.1** (p. 1108; proof pp. 1120–1121).
> If Assumptions 2.1, 2.2, and 4.1 hold, then `λ_{Q₀}` is identified if and only
> if `ℓ` belongs to the `τ`-closure of `R`.

### 1.5 Proof shapes

**Lemma 4.1.** Two independent halves.

*Convexity* is the easy half: for `Q_γ = γQ₁ + (1−γ)Q₂`, the density is
`γ dQ₁/dμ + (1−γ) dQ₂/dμ ∈ 𝒬` by convexity of `𝒬`; `Q_γ` induces `P` by
linearity of pushforward; conditional independence transfers by the (51)–(52)
argument.

*Dominating measure* is the hard half:
1. `D₀ ≡ {dQ/dμ : Q ∈ Θ₀} ⊆ L¹(μ)` is separable, because `μ` is separable
   (Aliprantis–Border 13.14 + Cor. 3.5: a subset of a separable metric space is
   separable). Extract a countable `𝒟 = {Q_i} ⊆ Θ₀` with `{dQ_i/dμ}` dense in `D₀`.
2. Weights `λ_{in}` from (47): `λ_{in} = 2^{-i}/max{1, ‖dQ_i/dμ‖_𝐐}` for
   `2 ≤ i ≤ n`, `λ_{1n} = 1 − Σ_{i≥2} λ_{in}`, `0` beyond `n`.
3. `f_n ≡ Σ_{i≤n} λ_{in} dQ_i/dμ ∈ 𝒬` by convexity; `{f_n}` is Cauchy in `𝐐` by
   (48); `𝒬` closed and `𝐐` complete give `f_n → q₀ ∈ 𝒬`.
4. `Q̄(A) ≡ ∫_A q₀ dμ`. Then (49) gives `Q̄` is a probability measure, (50)–(52)
   give `Q̄ ∈ Θ₀`, and (53) gives `Q ≪ Q̄` for every `Q ∈ Θ₀`.

**Lemma 4.2.** Short, given Lemma 4.1 and Corollary A.1:
`Q ≪ Q̄` upgrades `Q̄(Y(κ)=ℓ)=1` to `Q(Y(κ)=ℓ)=1` for all `Q ∈ Θ₀`; Corollary A.1
identifies `ℓ(Y*,T*,X) = E_Q[κ(Y,T,Z,X) | Y*,T*,X]`; Jensen gives integrability;
the tower property plus `Q.map obs = P` gives `E_Q[ℓ] = E_P[κ]`.

**Theorem 4.1.** Two directions, very different in cost.

*(⇐, sufficiency — cheap).* If `ℓ` is in the `τ`-closure of `R`, take a net
`{f_α} ⊆ R` with `B(f_α) → B(ℓ)` for all `B ∈ ℬ`. For any `Q₁, Q₂ ∈ Θ₀`,

```
λ_{Q₁} = ⟨ℓ,1⟩_{Q₁} = limₐ ⟨f_α,1⟩_{Q₁} = limₐ ⟨f_α,1⟩_{Q₂} = ⟨ℓ,1⟩_{Q₂} = λ_{Q₂}
```

The middle equality is exactly Lemma 4.2: `f_α = Y(κ_α)` so `⟨f_α,1⟩_Q = E_P[κ_α]`
does not depend on `Q`. Uniqueness of limits closes it.

*(⇒, necessity — expensive).* By contradiction. `B'` is the linear span of
`R ∪ {ℓ}`; `ℬ` is a space of linear functionals on `B'`; under `σ(B', ℬ)` the
dual of `B'` is `ℬ` (Aliprantis–Border 5.73), and the `τ`-topology on `R ∪ {ℓ}`
is the relative `σ(B', ℬ)` topology (A–B 2.53). If `ℓ ∉ closure(R)`, A–B
Corollary 5.80 (Hahn–Banach separation of a point from a closed subspace) yields
`B₀ ∈ ℬ` with `B₀(ℓ) ≠ 0` and `B₀ ≡ 0` on `closure(R)`. Writing
`B₀ = Σ_{j≤J} ⟨·, s_j⟩_{Q_j}`, vanishing on `R` gives (54), hence
`P(Σ_j E_{Q_j}[s_j | Y,T,Z,X] = 0) = 1`. Lemma A.3 then produces `Q^a ∈ Θ₀`,
`η > 0` and `Q̄ ∈ Θ₀` with `λ_{Q̄} = λ_{Q^a} + η B₀(ℓ) ≠ λ_{Q^a}` — contradicting
identification.

### 1.6 Appendix support lemmas that must come along

| Result | Page | Role |
|---|---|---|
| Lemma A.1 | 1125 | `(Y*,T*) ⊥⊥ Z\|X` ⇒ `E_Q[f(Y*,T*,Z,X)\|Y*,T*,X] = E_{Q_{Z\|X}}[f]`. π–λ argument. |
| Corollary A.1 | 1125 | `E_Q[f(Y,T,Z,X)\|Y*,T*,X] = Y(f)`, i.e. equation (13). Needed by both Lemma 4.2 and Thm 4.1. |
| Lemma A.3 | 1126–1127 | The perturbation `Q̄(A) = Q^a(A) + η Σ_j E_{Q_j}[s_j 1{· ∈ A}] ∈ Θ₀`. The engine of Theorem 4.1's necessity half. |

Lemma A.2, A.4, A.5 serve Corollaries 4.1–4.4 only and are **out of scope**.

---

## 2. Honest scoping

Theorem 4.1's necessity direction is a genuine functional-analysis proof over an
abstract Banach space with a weak topology generated by an arbitrary family of
integral functionals, and it invokes four separate Aliprantis–Border results.
This is materially harder than Poirier–Słoczyński Theorem 3.1 (the previous
application), whose hard half was a measure-construction argument.

The plan therefore commits to a **two-layer architecture** and states up front
which layer each result lands in.

**Layer A — abstract core (`Separation.lean`).** Theorem 4.1's necessity half,
stated over a real vector space `V`, a subspace `Rsub ≤ V`, a distinguished
`ℓ ∈ V`, and a family `ℬ` of linear functionals, with the conclusion "if `ℓ` is
not in the `σ(V, ℬ)`-closure of `Rsub`, there is `B₀ ∈ span ℬ` vanishing on
`Rsub` with `B₀ ℓ ≠ 0`." This is provable from Mathlib's
`geometric_hahn_banach_closed_point` and `WeakBilin`, is fully reusable, and
carries no measure theory.

**Layer B — measure-theoretic instantiation.** Everything else: `Θ₀`, `Y`,
`R`, Lemmas 4.1/4.2, Lemma A.1/A.3, and the assembly of Theorem 4.1 from Layer A.

This follows the repo's `AGENTS.md` rule: *prove the strongest reusable theorem
once, add the textbook-shaped corollary afterwards.*

**Declared fallback.** If Lemma A.3 does not close within its milestone budget,
it is retained as a named hypothesis bundle (a `structure` with the exact
statement of (76)⇒(77)–(80)) that Theorem 4.1's necessity half takes as an
argument, and the README status table records it as statement-only. This is
exactly the precedent set by `Subpopulations.Proposition31PartTwo` in
`PoirierSloczynski2025`. Sufficiency, both lemmas, and Layer A are **not**
allowed to use this escape hatch.

---

## 3. Faithfulness decisions

Each is a deliberate specialization; each is recorded in the README crosswalk.

### 3.1 `T*` as a measurable space
`Ts = Z → T` needs a measurable structure. For finite/countable `Z` this is
`MeasurableSpace.pi` and unproblematic. For general `Z` the paper works on the
σ-field `𝓕_{T*}` on which `Q_{T*}` is defined and never needs more. **Decision:**
carry `[MeasurableSpace Ts]` abstractly plus a hypothesis that evaluation
`(t✱, z) ↦ t✱ z` is measurable. Faithful and avoids a function-space σ-algebra fight.

### 3.2 `P_{Z|X}` as a supplied kernel
The paper assumes regular conditional distributions exist (`X`, `Z` Souslin;
Bogachev Cor. 10.4.6, p. 1118). **Decision:** take `PZX : Kernel X Z` as data
with `[IsMarkovKernel PZX]` and the compatibility hypothesis
`P.map (·.2.2) = ((P.map (·.2.2.2)) ⊗ₘ PZX)` (law of `(Z, X)` factorizes).
This is faithful to the paper's own assumption and avoids formalizing
disintegration.

### 3.3 Finite `T`
Assumption stated in §2 of the paper (`T ≡ {t₁,…,t_d}`) and used throughout §4.
Remark 4.2 notes the continuous-`T` extension; that is out of scope.

### 3.4 Nets vs. sequences
Footnote 9 (p. 1108) is explicit that Theorem 4.1 delivers a **net**, not a
sequence. **Decision:** state closure membership via `Filter`/`closure` directly
(`ℓ ∈ closure Rsub` in the `τ` topology) rather than via an indexed net. This is
strictly more faithful than a sequence formulation and is Mathlib-idiomatic.
The sequence formulations of Corollary 4.2 are out of scope precisely because
they need Lemma A.4's separability upgrade.

### 3.5 Anti-vacuity obligation
`Θ₀` has four conjuncts. If a conjunct is mis-stated, `Θ₀` can silently become
empty or a singleton and **every** result becomes vacuously true while
compiling cleanly. This is the dominant correctness risk in this project, not
tactic failure.

**Mitigation — `Sanity.lean` is a required deliverable, not optional:**
- `Q₀ ∈ Θ₀` (the truth is in the identified set).
- A concrete instantiation (binary `T`, `Z`, no covariates, Imbens–Angrist
  Example 2.2) in which `Θ₀` provably contains **two distinct** measures, so
  `Identified` is not trivially true.
- A concrete `ℓ` (the complier probability, Example 2.2) that **is** identified
  and a concrete `ℓ` (e.g. `1{Y*(1) ≥ Y*(0)}`, Example 2.1) that **is not**,
  so both directions of Theorem 4.1 have non-vacuous content.

The precedent is `not_hasFixedOutcomeUniformCausalRepresentation_TauAll_of_denominator_pos`
in `PoirierSloczynski2025`, which exists solely to prove a predicate was not
accidentally vacuous.

---

## 4. Mathlib inventory

**Verified present** (grepped in `.lake/packages/mathlib` on this branch):

| Need | Mathlib |
|---|---|
| Hahn–Banach separation, point vs. closed convex set, locally convex | `geometric_hahn_banach_closed_point` — `Mathlib/Analysis/LocallyConvex/Separation.lean:230` |
| Weak topology from a bilinear pairing | `WeakBilin` — `Mathlib/Topology/Algebra/Module/WeakBilin.lean` |
| Convergence in the weak topology = pointwise on the pairing | `WeakBilin.tendsto_iff_forall_eval_tendsto` — `WeakBilin.lean:108` |
| Continuity of evaluation | `WeakBilin.eval_continuous` — `WeakBilin.lean:96` |
| Dual separation abstraction | `SeparatingDual` — `Mathlib/Analysis/LocallyConvex/SeparatingDual.lean:42` |

**To verify in M0** (assumed available, not yet confirmed — treat as the first
task, not as settled):
`Measure.rnDeriv` / `withDensity` API and `rnDeriv` of a convex combination;
`MeasureTheory.Lp` separability instance for separable `μ`;
`condIndepFun` API and the π–λ machinery (`MeasurableSpace.induction_on_inter`)
for Lemma A.1; `ProbabilityTheory.Kernel` composition/`compProd` lemmas;
`condExp` tower property in the form needed by Lemma 4.2.

**Available from `lean-hansen-econometrics`:**
`ProbabilityUtils.lean` (`condExpOn`, conditioning helpers, coordinatewise
integral bridges), `Chapter2CondExp.lean` (tower property, law of iterated
expectations), `Chapter2PotentialOutcomes.lean` (potential-outcome scaffolding,
`CondIndepFun` packaging).

**Expected gaps requiring new code:** the `Yop` operator and its
conditional-expectation characterization (Corollary A.1); the `Θ₀` structure and
its convexity; the `f_n → q₀` construction in Lemma 4.1; the Lemma A.3
perturbation measure.

---

## 5. File layout

```
applications/NavjeevanPintoSantos2026/
├── README.md              summary, paper↔Lean crosswalk, status table
├── Setting.lean           S, O, obs, Model bundle, Assumptions 2.1/2.2
├── IdentifiedSet.lean     Θ₀ structure, λ_Q, Identified, convexity (Lemma 4.1a)
├── Kernel.lean            Lemma A.1, Corollary A.1, i.e. equation (13)
├── Yop.lean               the operator Y (12), R, basic properties
├── Dominating.lean        Lemma 4.1b: construction of Q̄
├── Lemma42.lean           Lemma 4.2
├── Separation.lean        Layer A: abstract weak-topology separation core
├── Perturbation.lean      Lemma A.3
├── Theorem41.lean         τ topology, ℬ, theorem41_if, theorem41_only_if, theorem41
└── Sanity.lean            anti-vacuity witnesses (§3.5)
```

Root re-export `applications/NavjeevanPintoSantos2026.lean`, imported by
`applications.lean`.

---

## 6. Milestones

Each milestone ends in a green `lake build applications`, zero `sorry` in the
touched files (or an explicitly documented statement-only declaration), a clean
`#print axioms`, and a git commit.

| M | Content | Depends on | Risk |
|---|---|---|---|
| **M0** | Mathlib reconnaissance (§4 "to verify" list). Written up as a short findings note. No Lean deliverable beyond scratch files. | — | low |
| **M1** | `Setting.lean` + `IdentifiedSet.lean`: `S`, `obs`, `Model`, `Θ₀`, `λ`, `Identified`. Lemma 4.1 **convexity half**. | M0 | low |
| **M2** | `Yop.lean` + `Kernel.lean`: definition (12), Lemma A.1 (π–λ), Corollary A.1 (13). | M1 | **medium-high** — π–λ over a product σ-algebra |
| **M3** | `Lemma42.lean`: Lemma 4.2, taking the Lemma 4.1 dominating measure as a hypothesis. Unblocks Theorem 4.1 sufficiency before M4 lands. | M2 | low |
| **M4** | `Dominating.lean`: Lemma 4.1 **dominating half**, (47)–(53). Discharge M3's hypothesis. | M1, M2 | **high** — separability, Cauchy-in-𝐐, (50)–(53) |
| **M5** | `Separation.lean`: Layer A abstract core. Independent of M2–M4; can run in parallel. | M0 | medium |
| **M6** | `Theorem41.lean` **sufficiency** (`theorem41_if`). | M3 | low |
| **M7** | `Perturbation.lean` (Lemma A.3) + `Theorem41.lean` **necessity** + the `iff`. | M4, M5, M6 | **high** — the fallback in §2 applies here only |
| **M8** | `Sanity.lean` anti-vacuity witnesses + `README.md` crosswalk and status table. | M7 | medium |

M5 is deliberately schedulable in parallel with M2–M4 since it shares no
dependencies — it is the natural place to spend a second concurrent Codex thread.

---

## 7. The Opus × Codex workflow

This is the operational core of the plan.

### 7.1 Verified tooling

- `mcp__codex__codex` / `mcp__codex__codex-reply` are live. **Model slug is
  `gpt-5.6-sol`** (confirmed by probe; `gpt-5.6-codex` is rejected on this
  account). Reasoning levels: `low | medium | high | xhigh | max | ultra`, set
  via `config: {"model_reasoning_effort": "..."}`.
- `/Users/psg24/repos/lean-applications` is a trusted project in
  `~/.codex/config.toml`, so `sandbox: workspace-write` +
  `approval-policy: never` runs unattended.
- **Warm `lake build applications` is ~20s.** This is the single most important
  operational fact: the compile loop is cheap enough that Codex should be told
  to iterate against the compiler itself rather than one-shot a proof.
- **`lean-lsp` MCP is NOT available in this session.** No `lean_goal`,
  `lean_loogle`, `lean_leansearch`. Consequence: the `lean4:*` subagent types
  are degraded and will not be used. Goal inspection is via `set_option
  pp.all`/`trace.Meta` and error output; Mathlib search is via `grep` over
  `.lake/packages/mathlib` and the plugin's `search_mathlib.sh` /
  `smart_search.sh`.
- Plugin verification scripts at
  `/Users/psg24/.claude/plugins/cache/lean4-skills/lean4/4.4.9/lib/scripts/`:
  `sorry_analyzer.py`, `check_axioms_inline.sh`, `parse_lean_errors.py`,
  `find_exact_candidates.py`, `solver_cascade.py`.

### 7.2 Division of labor

**Opus owns everything that determines whether the formalization is *correct*:**

1. Reading the paper and writing every **statement** — definitions, structures,
   theorem signatures — with `sorry` bodies.
2. Mathlib reconnaissance; assembling a hint packet of candidate lemma names and
   exact signatures for each sorry.
3. Decomposing hard proofs into small, individually-closable lemmas. *A sorry
   that Codex cannot close is usually a decomposition failure, not a tactic
   failure.*
4. Reviewing every Codex diff and gating on §7.5.
5. Integration, commits, README.

**Codex `gpt-5.6-sol` owns tactic search:** filling `sorry` bodies against a
frozen statement, iterating against `lake build`.

The asymmetry is deliberate. Codex is strong at grinding a compiler loop and
weak at noticing that a *statement* has drifted from the paper. Opus never
delegates statement authorship, and never accepts a Codex diff without reading it.

### 7.3 Execution mode: sequential and in-place

Codex runs **in-place on the branch, one file at a time, sequentially**, with a
git commit after each green build.

Rationale: `.lake` is 6.4 GB and a git worktree would force a cold Mathlib
rebuild per worktree, destroying the 20s cycle time that makes this workflow
viable. Parallel worktrees are the wrong trade here. The one exception is M5
(`Separation.lean`), which shares no imports with M2–M4 and can run as a second
Codex thread against the same checkout on a disjoint file.

Batching: within a leaf file, dispatch **all independent sorries in one call**
rather than one call per sorry. Codex uses the compiler more efficiently with
more context.

### 7.4 Dispatch prompt template

```
Repo: /Users/psg24/repos/lean-applications   Branch: navjeevan-pinto-santos-thm4-1
File: applications/NavjeevanPintoSantos2026/<F>.lean
Build: `lake build applications` (warm ≈20s). Mathlib: .lake/packages/mathlib.

TASK
Replace exactly these `sorry`s: <names + line numbers>.

HARD CONSTRAINTS — violating any of these fails the task:
1. Do NOT modify any theorem/lemma/def signature, docstring, hypothesis, or
   statement anywhere in the repo. Bodies only.
2. Do NOT add `axiom`, `sorry`, `native_decide`, or `@[implemented_by]`.
3. Do NOT add hypotheses, strengthen assumptions, or weaken conclusions.
4. Do NOT edit any file other than <F>.lean.
5. Mathlib line width is 100 chars.

MATHEMATICAL CONTEXT
<paper statement, page ref, and the informal proof from the appendix, verbatim>

HINT PACKET
<exact mathlib lemma names + signatures Opus located, with file:line>

METHOD
Iterate against `lake build applications`. Search .lake/packages/mathlib with
grep before inventing a lemma. If a sorry will not close, leave it as `sorry`
and report precisely which goal state defeated you — do NOT restate the theorem
to make it closable.

REPORT
For each sorry: closed / not closed, and which mathlib lemmas did the work.
```

Constraint 3 and the last sentence of METHOD exist because the characteristic
LLM failure mode on this paper is quietly making `Θ₀` smaller (or the conclusion
weaker) until the goal becomes trivial.

### 7.5 Verification gate — every Codex run, no exceptions

```bash
# 1. clean build
lake build applications 2>&1 | tee /tmp/build.log

# 2. no new sorries / no unexpected ones
python3 $PLUGIN/lib/scripts/sorry_analyzer.py applications/NavjeevanPintoSantos2026/

# 3. statements unchanged  -- the critical check
git diff -U0 | grep -E '^[+-].*(theorem|lemma|def|structure|axiom|instance) ' 

# 4. axiom hygiene: propext / Classical.choice / Quot.sound only
bash $PLUGIN/lib/scripts/check_axioms_inline.sh <decl names>
```

Then **Opus reads the full diff** looking for the failure modes the automated
checks miss: a hypothesis silently added to a `variable` block; a `Nonempty`/
`Subsingleton` instance that trivializes the goal; a definition unfolded to
something weaker; `simp` closing a goal because a definition is vacuous.

Step 3 is the highest-value check in this project. It runs on the whole diff,
not just the target file, because signature drift in `Setting.lean` would
invalidate results already committed.

### 7.6 Escalation ladder for a stuck sorry

1. `gpt-5.6-sol` at `high` with the hint packet. (default)
2. Same thread via `codex-reply` at `xhigh`, plus the failing goal state dumped
   from the build log and fresh grep results.
3. **Opus re-decomposes.** Two consecutive Codex failures is the signal that the
   lemma is too big, not that the model is too weak. Split and return to 1.
4. Opus proves it directly.
5. Statement-only, per the §2 fallback — permitted for Lemma A.3 / M7 only,
   and only with a README status-table entry.

Budget: **two escalations per sorry before mandatory re-decomposition.** This
cap exists to prevent burning a long session on a badly-shaped lemma.

### 7.7 Checkpointing

Commit after every green milestone with the paper reference in the message.
Keep this plan file updated with actual status as milestones land — the
Poirier–Słoczyński precedent kept `plans/*.md` live through the work and deleted
them at the end.

---

## 8. Principal risks

| Risk | Likelihood | Mitigation |
|---|---|---|
| **Vacuous `Θ₀`** — everything compiles and proves nothing | medium | `Sanity.lean` (§3.5) is a required deliverable; two-distinct-measures witness |
| Statement drift under Codex | medium | §7.5 step 3 on every run; statements authored only by Opus |
| Lemma A.3 does not close | **high** | §2 declared fallback; isolated to M7 so it cannot block M1–M6 |
| Lemma 4.1 separability step (M4) | medium-high | M3 is structured to take the dominating measure as a hypothesis, so M4 does not block M6 |
| `Ts = Z → T` σ-algebra friction | medium | §3.1: carry abstractly + evaluation-measurability hypothesis |
| No `lean-lsp` ⇒ slower goal inspection | certain | Accepted; compensated by the 20s build loop and grep-based search |
| Mathlib's locally-convex API does not fit `σ(B', ℬ)` | medium | Layer A (M5) is scheduled early and independently precisely to surface this before M7 depends on it |

---

## 9. Out of scope

Corollaries 4.1, 4.2, 4.3, 4.4; Theorems 4.2, 4.3; all of Section 5 (estimation,
asymptotic normality, the multiplier bootstrap); Lemmas A.2, A.4, A.5; the MTO
empirical application of Section 3; the continuous-`T` extension of Remark 4.2.

Corollary 4.1 (p. 1106) becomes cheap once Lemma 4.2 and Lemma A.2 exist and is
the natural first follow-on.

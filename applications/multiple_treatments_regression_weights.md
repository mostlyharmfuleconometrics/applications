---
documentclass: amsart
classoption: 10pt
geometry: margin=0.35in
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - '\usepackage{amssymb}'
  - '\usepackage{newunicodechar}'
  - '\newunicodechar{→}{\ensuremath{\to}}'
  - '\newunicodechar{ℝ}{\ensuremath{\mathbb{R}}}'
  - '\newunicodechar{∑}{\ensuremath{\sum}}'
  - '\newunicodechar{•}{\ensuremath{\bullet}}'
  - '\newunicodechar{⅟}{\ensuremath{\operatorname{invOf}}}'
  - '\newunicodechar{ᵥ}{\ensuremath{_{\mathrm{v}}}}'
  - '\newunicodechar{τ}{\ensuremath{\tau}}'
---

# Multiple-Treatment Regression Weights

This note extends the Angrist-style regression-weighting calculation from one
binary treatment to settings with several treatment arms. The important point is
that there are two distinct extensions.

First, Goldsmith-Pinkham, Hull, and Kolesar study the regression that includes
several treatment indicators on the right-hand side at the same time. This is
not just the Angrist weighted average repeated once for each treatment. The
coefficient on one treatment contains its own weighted average effect and, in
general, zero-sum weighted averages of the effects of the other treatments.

Second, Lal studies the one-at-a-time regression-adjustment approach. This
removes the simultaneous-regression contamination term, but it still targets a
treatment-specific overlap-weighted average rather than the unweighted ATE.
Consequently, the ordering of regression-adjusted treatment coefficients can
differ from the ordering of ATEs.

The finite-cell algebra remains in [MultipleTreatments.lean](MultipleTreatments.lean),
which reuses [Angrist1998.lean](Angrist1998.lean). The probability layer in
[ContaminationBias.lean](ContaminationBias.lean) now derives the published
Proposition 1 from an actual population least-squares problem. Its
[finite-cell bridges](ContaminationBias/FiniteCells.lean) recover the existing
matrix formulas, and its [examples](ContaminationBias/Examples.lean) discharge
the causal and rank assumptions in explicit probability models.

## 1. General Population Regression and Proposition 1

Let $D$ take one baseline value and finitely many active treatment values,
$T_j=1\{D=j\}$, and let $W$ denote observed covariates. Each potential outcome
$Y(a)$ is square integrable, and the observed outcome is $Y=Y(D)$.
Let $G$ be a linear subspace of square-integrable, $W$-measurable controls
that admits orthogonal projection. A closed subspace suffices; finite-dimensional
controls and saturated covariate controls are included. Define

$$
R=T-\operatorname{Proj}_G T, \qquad \Gamma=E[RR'].
$$

Assume only that the aggregate matrix $\Gamma$ is nonsingular. The coefficient
$\beta$ is the treatment component of the minimizer of

$$
\min_{b,\,g\in G} E[(Y-T'b-g)^2].
$$

The upstream population FWL theorem proves existence of this fit, uniqueness of
its treatment coefficient, and $\beta=\Gamma^{-1}E[RY]$. These are conclusions
about the squared-error criterion, not causal model assumptions.

For the causal interpretation, impose conditional mean independence for every arm:

$$
E[Y(a)\mid D,W]=E[Y(a)\mid W].
$$

In addition, impose either of the published specification alternatives:
all propensities $p_j=E[T_j\mid W]$ belong to $G$, or the baseline mean
$\mu_0=E[Y(0)\mid W]$ belongs to $G$. The Lean condition
`CorrectSpecification` retains this disjunction. Neither full conditional
independence nor both specification alternatives are required.

Write $\tau_j=E[Y(j)\mid W]-E[Y(0)\mid W]$.
Let $V_j$ be the residual from projecting $T_j$ on $G$ and the other treatment
indicators. The auxiliary fit is proved to exist, its residual variance is
positive, and its FWL ratio is

$$
\beta_j=\frac{E[V_jY]}{E[V_j^2]}.
$$

Proposition 1 uses conditional weights

$$
\lambda_{j\ell}(W)=\frac{E[V_jT_\ell\mid W]}{E[V_j^2]}.
$$

In Lean, weights are covariate-measurable random variables up to almost-sure
equality. This avoids assuming a chosen conditional-expectation surface exists
on an arbitrary covariate space. Finite-cell results accept versions pulled back
along $W$.

The formalized conclusions are

$$
\beta_j=E[\lambda_{jj}\tau_j]
 +\sum_{\ell\ne j}E[\lambda_{j\ell}\tau_\ell],
\qquad
E[\lambda_{j\ell}]=1\{j=\ell\}.
$$

For an additive auxiliary fit $g_j(W)+\sum_{i\ne j}b_{ji}T_i$, with
$b_{jj}=0$, both displayed fitted-value formulas follow:

$$
\lambda_{jj}=\frac{(1-g_j(W))p_j(W)}{E[V_j^2]},
\qquad
\lambda_{j\ell}=\frac{-(g_j(W)+b_{j\ell})p_\ell(W)}{E[V_j^2]}
\quad(\ell\ne j).
$$

The evaluations at hypothetical treatment patterns refer to this additive fitted
function. They do not condition on treatment events that might have zero probability.

Under the propensity specification alternative, additionally

$$
\Lambda(W)=\Gamma^{-1}[\operatorname{diag}(p(W))-p(W)p(W)'],
\qquad \lambda_{jj}(W)\ge0 \quad\text{almost surely}.
$$

The sign proof uses nonpositive off-diagonal entries and nonnegative row sums
of $\Gamma$, together with proved entrywise inverse bounds. Positive definiteness
of the inverse alone would not give the needed entrywise inequalities.
Own-weight nonnegativity is asserted only under propensity specification.
The decomposition and normalization also hold under baseline-mean specification.

No finite-covariate assumption, uniform overlap, or invertibility of every
conditional covariance matrix appears in this general result. Probability-zero
and probability-one boundaries are permitted when aggregate rank remains full.

### From Conditional Weights to the Existing Cell Weights

For saturated finite covariate cells, $m_x=\Pr(W=x)$ and
$\Sigma_x=\operatorname{diag}(p_x)-p_xp_x'$. The population bridge proves
$\Gamma=\sum_xm_x\Sigma_x$ and identifies the actual coefficient with
the existing `simultaneousCoefficient` definition.
The existing `simultaneousWeight` includes cell mass:

$$
w_{j\ell}(x)=m_x\lambda_{j\ell}(x).
$$

The finite-cell sections below use $w$, while the published conditional weight
uses $\lambda$. No bridge divides by cell mass. With one active arm,
`populationCoefficient_eq_Angrist` recovers the existing Angrist coefficient and
proves its overlap denominator positive.

## 2. Baseline: One Binary Treatment

Let $D \in \{0,1\}$, let $X$ be a finite cell, and write

$$
p_x = \Pr(D=1 \mid X=x), \qquad
\tau_x = E[Y(1)-Y(0) \mid X=x].
$$

After residualizing $D$ and $Y$ on cell indicators, the population regression
coefficient is

$$
\beta
=
\frac{\sum_x m_x p_x(1-p_x)\tau_x}
       {\sum_x m_x p_x(1-p_x)}.
$$

Thus the coefficient is a convex average of conditional treatment effects, with
weights proportional to within-cell treatment variance:

$$
\omega_x =
\frac{m_x p_x(1-p_x)}
     {\sum_z m_z p_z(1-p_z)}.
$$

This is the Angrist overlap-weight result. It is convex because
$m_x p_x(1-p_x) \ge 0$, and it puts no weight on cells with no within-cell
treatment variation.

## 3. Simultaneous Multiple-Treatment Regression

Goldsmith-Pinkham, Hull, and Kolesar consider regressions with multiple
treatment indicators included jointly. Let treatment take values
$D \in \{0,1,\ldots,K\}$, where $0$ is the control arm. Define treatment
indicators

$$
T_k = 1\{D=k\}, \qquad k=1,\ldots,K.
$$

The population regression residualizes the vector $T=(T_1,\ldots,T_K)$ and the
outcome on controls or cell indicators. In the saturated finite-cell case, the
within-cell covariance matrix of the treatment indicators is

$$
\Sigma_x
=
\operatorname{diag}(p_x) - p_x p_x',
$$

where $p_x=(p_{1x},\ldots,p_{Kx})'$ and
$p_{kx}=\Pr(D=k \mid X=x)$. The population residual covariance matrix is

$$
\Gamma = \sum_x m_x \Sigma_x.
$$

If $\tau_x=(\tau_{1x},\ldots,\tau_{Kx})'$ collects treatment effects relative to
control,

$$
\tau_{kx}=E[Y(k)-Y(0) \mid X=x],
$$

then the vector of simultaneous-regression coefficients is

$$
\beta
=
\Gamma^{-1}
\sum_x m_x \Sigma_x \tau_x.
$$

The population bridge above derives this formula from the causal model. It is
the vector analogue of the Angrist numerator-denominator formula. The
difference is that $\Sigma_x$ is no longer a scalar variance. It has off-diagonal
entries

$$
(\Sigma_x)_{k\ell} = -p_{kx}p_{\ell x}, \qquad k \ne \ell,
$$

for mutually exclusive arms. These off-diagonal terms are the source of
contamination.

For the $k$-th coefficient,

$$
\beta_k
=
\sum_{\ell=1}^K \sum_x w_{k\ell}(x)\tau_{\ell x},
$$

where

$$
w_{k\ell}(x)
=
m_x e_k' \Gamma^{-1} \Sigma_x e_\ell.
$$

Summing the weights over cells gives

$$
\sum_x w_{k\ell}(x)
=
e_k' \Gamma^{-1}\left(\sum_x m_x\Sigma_x\right)e_\ell
=
e_k'\Gamma^{-1}\Gamma e_\ell
=
1\{k=\ell\}.
$$

So the own-treatment weights sum to one, while the weights on every other
treatment's effects sum to zero:

$$
\sum_x w_{kk}(x)=1, \qquad
\sum_x w_{k\ell}(x)=0 \quad \text{for } \ell \ne k.
$$

This is the clean algebraic content of the Goldsmith-Pinkham, Hull, and Kolesar
decomposition. The $k$-th coefficient equals an own-treatment weighted average
plus contamination terms from the other treatment effects:

$$
\beta_k
=
\underbrace{\sum_x w_{kk}(x)\tau_{kx}}_{\text{own-treatment component}}
+
\underbrace{\sum_{\ell \ne k}\sum_x
w_{k\ell}(x)\tau_{\ell x}}_{\text{contamination components}}.
$$

The contamination weights integrate to zero, not one. Therefore they cannot be
interpreted as convex averaging weights. They disappear under special cases, for
example if the other treatment's conditional effects are constant across cells,
because a zero-sum weighting of a constant is zero. In general they do not
disappear.

This explains why the single-treatment Angrist result does not mechanically
extend to simultaneous multiple-treatment regressions. With one treatment,
$\Sigma_x$ is the scalar $p_x(1-p_x)$ and there are no off-diagonal covariance
terms. With multiple mutually exclusive treatments, the residualized treatment
indicators are mechanically related within cells, and the inverse covariance
matrix propagates those relationships across all coefficients.

### Formalized Finite-Cell Statement

The existing finite-cell theorem is a matrix identity. Assume:

- a finite cell type $C$ with masses $m_c$;
- a finite treatment type with $K$ active arms and one omitted control arm;
- cell propensities $p_c : \{1,\ldots,K\}\to\mathbb{R}$;
- conditional effects $\tau_c : \{1,\ldots,K\}\to\mathbb{R}$;
- $\Gamma=\sum_c m_c(\operatorname{diag}(p_c)-p_c p_c')$ is invertible.

Define

$$
\beta =
\Gamma^{-1}\sum_c m_c
(\operatorname{diag}(p_c)-p_cp_c')\tau_c.
$$

Then for each active arm $k$,

$$
\beta_k
=
\sum_{\ell=1}^K\sum_c
m_c e_k'\Gamma^{-1}
(\operatorname{diag}(p_c)-p_cp_c')e_\ell
\tau_{\ell c},
$$

with the normalization identity

$$
\sum_c
m_c e_k'\Gamma^{-1}
(\operatorname{diag}(p_c)-p_cp_c')e_\ell
=
1\{k=\ell\}.
$$

This theorem is mostly linear algebra: expand the $k$th coordinate of the vector
equation and then use $\Gamma^{-1}\Gamma=I$. The econometric interpretation is
attached afterwards: the $\ell=k$ block is the own weighted component, while the
$\ell\ne k$ blocks are contamination components.

The Lean implementation is in `applications/MultipleTreatments.lean`:

- `cellTreatmentCovariance` defines $\Sigma_c$.
- `residualTreatmentCovariance` defines $\Gamma$.
- `simultaneousCoefficient` defines $\beta$.
- `simultaneousWeight` defines the cell-arm weights $w_{k\ell}(c)$.
- `simultaneousCoefficient_eq_sum_weights` proves the coefficient expansion.
- `simultaneousWeight_sum_cell`, `simultaneousWeight_sum_cell_self`, and
  `simultaneousWeight_sum_cell_ne` prove the one-or-zero normalization.

Here is the Lean shape of the Goldsmith-Pinkham, Hull, and Kolesar block. The
finite cell type is `c`, the active treatment-arm type is `k`, and the omitted
control arm is implicit. The type `k` indexes only active treatments
$1,\ldots,K$.

```lean
variable {c k : Type*}
variable [Fintype c] [Fintype k] [DecidableEq k]
```

The assumptions `[Fintype c]` and `[Fintype k]` tell Lean that all cell and arm
sums are finite. The assumption `[DecidableEq k]` lets Lean decide whether two
active arms are equal, which is needed to write diagonal entries like
`if i = j then ... else ...`.

The within-cell treatment covariance matrix is defined entrywise:

```lean
noncomputable def cellTreatmentCovariance (p : c → k → ℝ) (x : c) : Matrix k k ℝ :=
  fun i j => (if i = j then p x i else 0) - p x i * p x j
```

This is the Lean version of

$$
\Sigma_x=\operatorname{diag}(p_x)-p_xp_x'.
$$

The entrywise definition is intentionally simple for Lean. We still expose the
usual mathematical shape through simp and helper theorems:

```lean
@[simp] theorem cellTreatmentCovariance_apply
theorem cellTreatmentCovariance_apply_self
theorem cellTreatmentCovariance_apply_ne
```

These say, respectively,

$$
\Sigma_x(j,\ell)
=
1\{j=\ell\}p_{jx}-p_{jx}p_{\ell x},
$$

$$
\Sigma_x(j,j)=p_{jx}(1-p_{jx}),
$$

and, when $j\ne \ell$,

$$
\Sigma_x(j,\ell)=-p_{jx}p_{\ell x}.
$$

The aggregate covariance matrix is the cell-mass weighted sum:

```lean
noncomputable def residualTreatmentCovariance
    (cellMass : c → ℝ) (p : c → k → ℝ) : Matrix k k ℝ :=
  ∑ x : c, cellMass x • cellTreatmentCovariance p x
```

Mathematically this is

$$
\Gamma=\sum_x m_x\Sigma_x.
$$

The coefficient vector is defined as

```lean
noncomputable def simultaneousCoefficient
    (cellMass : c → ℝ) (p τ : c → k → ℝ)
    [Invertible (residualTreatmentCovariance cellMass p)] : k → ℝ :=
  ⅟ (residualTreatmentCovariance cellMass p) *ᵥ
    ∑ x : c, cellMass x • (cellTreatmentCovariance p x *ᵥ τ x)
```

Lean's Unicode notation `⅟` means `invOf`, and `*ᵥ` means matrix-vector
multiplication. The typeclass assumption
`[Invertible (residualTreatmentCovariance cellMass p)]` is the finite-sample
full-rank condition. It is the Lean-side version of assuming $\Gamma^{-1}$
exists.

The coefficient weights are then

```lean
noncomputable def simultaneousWeight
    (cellMass : c → ℝ) (p : c → k → ℝ)
    [Invertible (residualTreatmentCovariance cellMass p)] (j l : k) (x : c) :
    ℝ :=
  cellMass x *
    ((⅟ (residualTreatmentCovariance cellMass p) *
      cellTreatmentCovariance p x) j l)
```

This is exactly

$$
w_{j\ell}(x)=m_x(\Gamma^{-1}\Sigma_x)_{j\ell}.
$$

### Lean Proof Of The Coefficient Expansion

The theorem

```lean
theorem simultaneousCoefficient_eq_sum_weights
```

proves

$$
\beta_j
=
\sum_\ell\sum_x w_{j\ell}(x)\tau_{\ell x}.
$$

The proof has three conceptual steps.

First, a private helper lemma pushes matrix-vector multiplication through the
finite cell sum:

```lean
private theorem mulVec_sum_smul_mulVec
```

It proves

$$
A\left(\sum_x m_x B_x v_x\right)
=
\sum_x m_x (AB_x)v_x.
$$

In Lean this is just `Matrix.mulVec_sum`, `Matrix.mulVec_smul`, and
`Matrix.mulVec_mulVec`.

Second, the theorem unfolds `simultaneousCoefficient` and applies that helper
with $A=\Gamma^{-1}$, $B_x=\Sigma_x$, and $v_x=\tau_x$.

Third, Lean expands the $j$th coordinate and swaps the finite sums over cells
and arms using `Finset.sum_comm`. That is the point where the vector equation
becomes the displayed double sum over $\ell$ and $x$.

The proof is short in the final file, but that concision hides the actual Lean
work: most of the effort is getting the finite sums, scalar multiplication, and
matrix-vector coordinates into exactly the same normal form.

### Lean Proof Of Weight Normalization

The theorem

```lean
theorem simultaneousWeight_sum_cell
```

proves

$$
\sum_x w_{j\ell}(x)=1\{j=\ell\}.
$$

The proof again uses one private helper:

```lean
private theorem matrix_mul_sum_smul_apply
```

It proves the entrywise identity

$$
\left(A\sum_x m_xB_x\right)_{j\ell}
=
\sum_x m_x(AB_x)_{j\ell}.
$$

Applying this with $A=\Gamma^{-1}$ and $B_x=\Sigma_x$ rewrites the sum of
weights as

$$
\left(\Gamma^{-1}\sum_x m_x\Sigma_x\right)_{j\ell}
=
(\Gamma^{-1}\Gamma)_{j\ell}.
$$

The remaining Lean step is the full-rank condition:

```lean
invOf_mul_self (residualTreatmentCovariance cellMass p)
```

which proves $\Gamma^{-1}\Gamma=I$. Reading off the $(j,\ell)$ entry of the
identity matrix gives `if j = l then 1 else 0`. The wrappers
`simultaneousWeight_sum_cell_self` and `simultaneousWeight_sum_cell_ne` state the
two econometric cases directly: own weights sum to one, and contamination
weights sum to zero.

## 4. One-at-a-Time Regression Adjustment

Lal studies the alternative approach of estimating treatment-arm effects one at
a time. Instead of putting all treatment indicators into one regression, fix an
arm $k$ and run a binary-treatment adjustment for that arm. In its cleanest
control-comparison version, restrict attention to units with
$D\in\{0,k\}$ and define

$$
Q_k = 1\{D=k\}.
$$

Within that pairwise comparison sample, let

$$
q_{kx} = \Pr(Q_k=1 \mid X=x, D\in\{0,k\}).
$$

The same FWL argument as in the Angrist calculation gives

$$
\beta_k^{\mathrm{one}}
=
\frac{\sum_x m_x^{(k)} q_{kx}(1-q_{kx})\tau_{kx}}
       {\sum_x m_x^{(k)} q_{kx}(1-q_{kx})},
$$

where $m_x^{(k)}=\Pr(X=x,D\in\{0,k\})$. Equivalently, in terms of the original
cell probabilities $p_{0x}$ and $p_{kx}$,

$$
m_x^{(k)} q_{kx}(1-q_{kx})
=
m_x\frac{p_{0x}p_{kx}}{p_{0x}+p_{kx}},
$$

whenever $p_{0x}+p_{kx}>0$.

Thus the one-at-a-time coefficient is again an overlap-weighted average of
$k$'s conditional effect relative to control:

$$
\beta_k^{\mathrm{one}}
=
\sum_x \omega_{kx}^{\mathrm{one}}\tau_{kx},
$$

with

$$
\omega_{kx}^{\mathrm{one}}
=
\frac{m_x^{(k)}q_{kx}(1-q_{kx})}
       {\sum_z m_z^{(k)}q_{kz}(1-q_{kz})}.
$$

These weights are nonnegative and sum to one. This is why one-at-a-time
regression adjustment avoids the Goldsmith-Pinkham, Hull, and Kolesar
contamination term: after fixing $k$, the treatment is binary again.

The Lean implementation reuses the Angrist binary primitives:

- `Lal.pairwiseCellMass` defines $m_x^{(k)}$.
- `Lal.pairwisePropensity` defines $q_{kx}$.
- `Lal.oneAtATimeCoefficient` is the pairwise binary regression coefficient.
- `Lal.oneAtATimeOverlapEffect` is the corresponding overlap-weighted estimand.
- `Lal.oneAtATimeCoefficient_eq_overlapEffect` proves the one-at-a-time
  coefficient is the Angrist overlap estimand.
- `Lal.pairwise_overlapWeight_eq_original` rewrites the pairwise overlap mass
  as $m_x p_{0x}p_{kx}/(p_{0x}+p_{kx})$ when the pairwise denominator is nonzero.

The key design choice is that the Lal block does not reprove Angrist. It
specializes the Angrist finite-cell theorem to the pairwise comparison sample.
The namespace is nested under `MultipleTreatments`:

```lean
namespace Lal
```

The pairwise sample mass is

```lean
def pairwiseCellMass (cellMass p0 pk : g → ℝ) (x : g) : ℝ :=
  cellMass x * (p0 x + pk x)
```

This is $m_x^{(k)}=m_x(p_{0x}+p_{kx})$.

The pairwise treatment probability is

```lean
noncomputable def pairwisePropensity (p0 pk : g → ℝ) (x : g) : ℝ :=
  pk x / (p0 x + pk x)
```

This is

$$
q_{kx}=\frac{p_{kx}}{p_{0x}+p_{kx}}.
$$

The one-at-a-time coefficient is then not a new regression object. It is exactly
the Angrist binary coefficient applied to the pairwise mass and pairwise
propensity:

```lean
noncomputable def oneAtATimeCoefficient
    (cellMass p0 pk y0 yk : g → ℝ) : ℝ :=
  Angrist1998.cellRegressionCoefficient
    (pairwiseCellMass cellMass p0 pk) (pairwisePropensity p0 pk) y0 yk
```

Likewise, the target estimand is exactly the Angrist overlap estimand applied to
the same pairwise objects:

```lean
noncomputable def oneAtATimeOverlapEffect
    (cellMass p0 pk y0 yk : g → ℝ) : ℝ :=
  Angrist1998.overlapWeightedTreatmentEffect
    (pairwiseCellMass cellMass p0 pk) (pairwisePropensity p0 pk) y0 yk
```

The theorem

```lean
theorem oneAtATimeCoefficient_eq_overlapEffect
```

then proves the Lal one-at-a-time target with one unfold and one call to the
Angrist theorem:

```lean
exact Angrist1998.cellRegressionCoefficient_eq_overlapWeightedTreatmentEffect
```

This is the formal payoff from keeping Angrist self-contained. The pairwise
Lal result becomes a reuse theorem, not a parallel proof.

The theorem

```lean
theorem pairwise_overlapWeight_eq_original
```

connects the pairwise notation back to the original multi-arm cell
probabilities:

$$
m_x^{(k)}q_{kx}(1-q_{kx})
=
m_x\frac{p_{0x}p_{kx}}{p_{0x}+p_{kx}}.
$$

The Lean proof is exactly the algebra one would do on paper: unfold the
definitions, clear the nonzero denominator with `field_simp`, and finish the
polynomial identity with `ring`.

But avoiding contamination does not mean recovering the ATE. The target is

$$
\mathrm{WATE}_k
=
\sum_x \omega_{kx}^{\mathrm{one}}\tau_{kx},
$$

not

$$
\mathrm{ATE}_k
=
\sum_x m_x \tau_{kx}.
$$

The weights depend on the overlap pattern for treatment $k$ versus control.
Different treatments can therefore be averaged over different parts of the
covariate distribution.

## 5. Lal's Ranking-Reversal Point

The ranking issue is easiest to state by normalizing the one-at-a-time weights.
Let $\gamma_k(X)$ be the normalized overlap weight for treatment $k$, so that
$E[\gamma_k(X)]=1$. Then

$$
\mathrm{WATE}_k
=
E[\gamma_k(X)\tau_k(X)].
$$

Since $E[\gamma_k(X)]=1$,

$$
\mathrm{WATE}_k
=
E[\tau_k(X)]
+
\operatorname{Cov}(\gamma_k(X),\tau_k(X)).
$$

Therefore

$$
\mathrm{WATE}_j - \mathrm{WATE}_k
=
\left(\mathrm{ATE}_j-\mathrm{ATE}_k\right)
+
\left[
\operatorname{Cov}(\gamma_j(X),\tau_j(X))
-
\operatorname{Cov}(\gamma_k(X),\tau_k(X))
\right].
$$

If $\mathrm{ATE}_j>\mathrm{ATE}_k$ but
$\mathrm{WATE}_j<\mathrm{WATE}_k$, the regression-adjusted ranking reverses the
ATE ranking. Algebraically, the reversal condition is

$$
\operatorname{Cov}(\gamma_j(X),\tau_j(X))
-
\operatorname{Cov}(\gamma_k(X),\tau_k(X))
<
-(\mathrm{ATE}_j-\mathrm{ATE}_k).
$$

This is the sense in which Lal's problem is different from the simultaneous
multiple-treatment problem. The one-at-a-time regression does not mix in the
effects of other arms through zero-sum contamination weights. Instead, each arm
gets its own overlap-weighted estimand. Rankings can still fail because the
estimands being ranked are not the ATEs and are not averaged with common
weights.

The Lean implementation records this bookkeeping as:

- `Lal.weightedAverage_eq_ate_add_covariance`, the finite-cell identity
  $\mathrm{WATE}_k=\mathrm{ATE}_k$ plus the weight-effect deviation term.
- `Lal.weightedRankingGap_eq_ateGap_add_covarianceGap`, the corresponding
  two-treatment ranking-gap identity.

The ranking theorems are intentionally stated as algebraic identities over
finite cells. The theorem name uses "covariance" because that is the
econometric reading, but the Lean statement is slightly more primitive. It
proves

$$
\sum_x m_x\gamma_x\tau_x
=
\sum_x m_x\tau_x
+
\sum_x m_x(\gamma_x-1)\tau_x.
$$

When the cell masses sum to one and the normalized weights satisfy
$\sum_x m_x\gamma_x=1$, the last term is the usual covariance-style
weight-effect deviation:

$$
\sum_x m_x(\gamma_x-1)\tau_x
=
\operatorname{Cov}_m(\gamma_x,\tau_x).
$$

Lean does not need those normalization assumptions for the algebraic identity
itself. This is a useful theorem shape: later we can add probability-weighted
corollaries without changing the core finite-sum proof.

The ranking theorem applies this identity twice:

```lean
rw [weightedAverage_eq_ate_add_covariance cellMass weightJ τJ,
  weightedAverage_eq_ate_add_covariance cellMass weightK τK]
ring
```

After rewriting both WATEs into ATE plus deviation, the final theorem is just
the ring identity

$$
(a+c)-(b+d)=(a-b)+(c-d).
$$

This is the finite-sum accounting identity underlying the Lal discussion. The
substantive content is not that Lean discovers a reversal; it proves that any
ranking gap in the one-at-a-time regression estimands decomposes exactly into
an ATE gap plus the difference in the two treatment-specific overlap deviations.

## 6. Probability Examples and Scope

The sixteen-point model in `Examples.lean` has cell masses $1/2$, active
propensities $(1/4,1/4)$ and $(1/2,1/4)$, and effects $\tau_1=0$ and
$\tau_2=(0,1)$. Its residual covariance is

$$
\Gamma=\begin{pmatrix}7/32&-3/32\\-3/32&3/16\end{pmatrix},
$$

and Lean proves that the first treatment's actual population regression
coefficient is $-1/11$. Thus zero causal effect does not force a zero coefficient.
The conditional moments, causal assumptions, and nonsingularity are all proved.

A boundary design assigns nobody to active treatment in the first cell, while
its aggregate residual covariance remains invertible. A separate model includes
only an intercept and uses assignment itself as the observed covariate. Its
baseline potential-outcome mean is zero, but its propensity indicators are not
intercepts. Lean proves that only the baseline-mean specification branch holds
and instantiates the general causal decomposition through that branch.
The general constant-effect lemma also proves cancellation of contamination
from a constant effect of any other arm.

The completed scope is the published Proposition 1 for mutually exclusive
finite treatment arms, with the square-integrability and projection-existence
conditions stated above. The existing Angrist and Lal finite-cell APIs remain
compatible. Sampling limits, asymptotic inference, the paper's efficiency results,
non-mutually-exclusive treatments, and a named Lal ranking-reversal inequality
remain outside this change. No theorem for those claims is implied by the
finite-sum identities.

## 7. Canonical Result Crosswalk

This note is the applications repository's canonical crosswalk; the repository
has no Hansen chapter inventories. Names below are in
`HansenEconometrics.Applications.ContaminationBias` unless prefixed otherwise.
Links point to modules so that line shifts do not invalidate them.

| Published conclusion or bridge | Lean result |
|---|---|
| Expected-square-error regression in equation (8) | [regressionCoefficient_minimizes](ContaminationBias.lean) |
| Unique treatment coefficient of a minimizing fit | Upstream `PopulationFWL.coefficient_unique` |
| Conditional observed-outcome mean from Assumption 1 | [observedOutcome_conditionalMean](ContaminationBias.lean) |
| Baseline contribution vanishes under either clause of Assumption 2 | [baseline_moment_zero](ContaminationBias.lean) |
| Proposition 1 decomposition, equation (15) | [coefficient_eq_own_add_contamination](ContaminationBias.lean) |
| Own weight has expectation one; every other-arm weight has expectation zero | [weight_mean](ContaminationBias.lean) |
| Weight equals the auxiliary residual ratio | [weight_eq_auxiliaryResidual](ContaminationBias.lean) |
| Both displayed fitted-value weight expressions | [weights_eq_fittedValues](ContaminationBias.lean) |
| Own weight is nonnegative under propensity specification | [weight_self_nonneg](ContaminationBias.lean) |
| Propensity-case conditional covariance weight formula | [weight_eq_inverse_covariance](ContaminationBias.lean) |
| Constant other-arm effects give zero contamination | [constant_contamination_zero](ContaminationBias.lean) |
| Saturated finite-cell residual covariance | [saturated_residual_gram_eq](ContaminationBias/FiniteCells.lean) |
| Actual coefficient equals existing finite-cell formula | [populationCoefficient_eq_simultaneousCoefficient](ContaminationBias/FiniteCells.lean) |
| Existing cell weight equals cell mass times conditional weight | [simultaneousWeight_eq_mass_mul_weight](ContaminationBias/FiniteCells.lean) |
| One-arm regression and positive overlap denominator | [populationCoefficient_eq_Angrist](ContaminationBias/FiniteCells.lean) |
| Nonzero contamination in an actual probability model | [Examples.nonzero_contamination](ContaminationBias/Examples.lean) |
| Zero-propensity boundary with aggregate full rank | [Examples.boundary_own_weight_nonnegative](ContaminationBias/Examples.lean) |
| Baseline-only specification and instantiated decomposition | [Examples.baseline_only_specification, Examples.baseline_only_decomposition](ContaminationBias/Examples.lean) |
| Sample OLS convergence and inference | |
| Efficiency conclusions | |
| Named Lal rank-reversal inequality | |

### Lean-only Infrastructure

`PopulationFWL` belongs upstream: it uses Mathlib's orthogonal projection and
Gram matrix machinery and the existing Hansen population normal equations.
Its dual regressor is an internal mathematical representation of the same
coefficient; `weight_eq_auxiliaryResidual` identifies that representation with
the paper's weights. `auxiliaryResidual_has_fit` supplies the additive fit used
in the displayed weight expressions. The upstream finite-fiber-integral lemma
identifies conditional expectations in the examples without dividing by
zero-probability cells. The inverse sign and diagonal-bound lemmas are generic
matrix results in `LinearAlgebraUtils`.

## References

- Angrist (1998), "Estimating the Labor Market Impact of Voluntary Military
  Service Using Social Security Data on Military Applicants."
- Goldsmith-Pinkham, Hull, and Kolesar (2024), "Contamination Bias in Linear
  Regressions," American Economic Review 114(12), 4015-4051.
  [Published article](https://doi.org/10.1257/aer.20221116),
  [published PDF](https://par.nsf.gov/servlets/purl/10574892).
  Proposition 1 is on pages 4026-4027; the published version governs this crosswalk.
- Lal, "Does Regression Produce Representative Causal Rankings?" Local
  reference: `refs/regrank.pdf`.

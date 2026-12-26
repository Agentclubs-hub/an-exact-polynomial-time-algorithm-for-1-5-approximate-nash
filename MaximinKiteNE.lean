/-
  MaximinKiteNE.lean

  Lean 4 / Mathlib formalization (statement level) of the paper

    "An Exact Polynomial-Time Algorithm for 1/5-Approximate Nash Equilibria
     in Bimatrix Games"
    (google-research/cogentic_research_papers/bimatrix_nash_equilibrium/paper.pdf)

  Scope and conventions
  ---------------------
  * Every definition, lemma, proposition and theorem of the paper is written
    down with a faithful Lean statement.  Results that are proved here are
    marked `-- PROVED`; all others end in `sorry` and are the proof
    obligations left to discharge.
  * The *logical skeleton* of the paper is fully proved here:
      Prop 4.1(2) + Lemma 5.2 + Lemma 5.4 + error budget  ⟹  Theorem 5.5,
      Theorem 5.5 + Volterra embedding (§2.4)             ⟹  the loop halts.
    So once the `sorry`s are filled in, the halting theorem
    `no_nonHaltingRun` follows with no further work.
  * Running-time / bit-length claims ("poly(L)") are NOT formalized: Mathlib
    has no complexity theory for real-arithmetic LP algorithms.  They are
    recorded in docstrings only.  What is formalized is the mathematics
    that makes the algorithm correct and makes it halt.
  * Indexing: the paper's scales k = 1..K are 0-based here (k = 0..K-1),
    so the paper's α_k = 64^{-(k-1)} is `alpha k = (1/64)^k`, and the
    paper's `k-1` becomes `k`.
  * `pos x = max x 0` is the paper's `x_+`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Set Finset MeasureTheory Real
open scoped BigOperators

noncomputable section

namespace KiteNE

/-! ## 0. Small helpers -/

/-- The positive part `x_+ := max x 0`. -/
def pos (x : ℝ) : ℝ := max x 0

/-- ℓ¹ norm on `Fin d → ℝ`. -/
def l1 {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, |x i|

/-- Standard basis vector `e_i`. -/
def basis {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

/-- A real vector all of whose entries are rational. -/
def IsRatVec {d : ℕ} (x : Fin d → ℝ) : Prop := ∀ i, ∃ q : ℚ, x i = q

/-- The probability simplex `Δ_d`. -/
abbrev Δ (d : ℕ) : Set (Fin d → ℝ) := stdSimplex ℝ (Fin d)

/-! ## 1. Bimatrix games, regrets, approximate Nash equilibria (§1.1, eq. (1.1)) -/

/-- An `m × n` payoff matrix. -/
abbrev Payoff (m n : ℕ) := Fin m → Fin n → ℝ

variable {m n : ℕ}

/-- Bilinear payoff `xᵀ A y`. -/
def bil (A : Payoff m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

/-- `e_iᵀ A y`. -/
def rowPay (A : Payoff m n) (i : Fin m) (y : Fin n → ℝ) : ℝ := ∑ j, A i j * y j

/-- `xᵀ A e_j`. -/
def colPay (A : Payoff m n) (x : Fin m → ℝ) (j : Fin n) : ℝ := ∑ i, x i * A i j

/-- Row best-response payoff `M₁(y) = max_i e_iᵀ R y`. -/
def M1 [NeZero m] (R : Payoff m n) (y : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => rowPay R i y)

/-- Column best-response payoff `M₂(x) = max_j xᵀ C e_j`. -/
def M2 [NeZero n] (C : Payoff m n) (x : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => colPay C x j)

/-- Row regret `f₁(x,y) = M₁(y) − xᵀRy`. -/
def f1 [NeZero m] (R : Payoff m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  M1 R y - bil R x y

/-- Column regret `f₂(x,y) = M₂(x) − xᵀCy`. -/
def f2 [NeZero n] (C : Payoff m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  M2 C x - bil C x y

/-- Maximum regret `f(x,y) = max{f₁, f₂}`. -/
def regret [NeZero m] [NeZero n] (R C : Payoff m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  max (f1 R x y) (f2 C x y)

/-- `(x,y)` is an `ε`-approximate Nash equilibrium of `(R, C)`. -/
def IsApproxNE [NeZero m] [NeZero n] (ε : ℝ) (R C : Payoff m n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  x ∈ Δ m ∧ y ∈ Δ n ∧ regret R C x y ≤ ε

/-- A `[0,1]`-bimatrix game. -/
def IsUnitGame (R C : Payoff m n) : Prop :=
  ∀ i j, R i j ∈ Icc (0 : ℝ) 1 ∧ C i j ∈ Icc (0 : ℝ) 1

/-- The `s`-kite region `K_s ⊆ ℝ²_{≥0}` (§1.3, Lemma 2.3). -/
def kite (s : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (1 - s) * p.1 + s * p.2 ≤ s ∧ s * p.1 + (1 - s) * p.2 ≤ s}

/-- Transpose of a payoff matrix (used for player-role swapping, Step 2). -/
def tr (A : Payoff m n) : Payoff n m := fun j i => A i j

/-! ## 2. LP primitives, the algorithm, and the Volterra system (§2) -/

/-! ### Lemma 2.1 (exponential inequalities and simplex rounding) -/

-- PROVED
theorem lemma2_1a_one_sub_exp {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - exp (-x) ∧ 1 - exp (-x) ≤ x := by
  refine ⟨?_, ?_⟩
  · have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  · have := add_one_le_exp (-x)
    linarith

-- PROVED (lower bound)
theorem lemma2_1a_exp_sub_lower {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ exp (-x) - (1 - x) := by
  have := add_one_le_exp (-x)
  linarith

/-- Lemma 2.1(a), quadratic upper bound `e^{-x} − (1−x) ≤ x²/2` for `x ≥ 0`. -/
theorem lemma2_1a_exp_sub_upper {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  sorry

/-- Lemma 2.1(a), `e^{-x} ≤ 1 − x/2` on `[0,1]`. -/
theorem lemma2_1a_exp_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp (-x) ≤ 1 - x / 2 := by
  sorry

/-- Lemma 2.1(b), exact denominator-`D` simplex rounding (mathematical content;
the `poly(d, B_w, log D)` running time and the bit-length bound
`size(x) ≤ d(1 + 2⌈log₂(D+1)⌉)` are not formalized). -/
theorem lemma2_1b_round {d : ℕ} (w : Fin d → ℝ) (hw : w ∈ Δ d) (D : ℕ) (hD : 1 ≤ D) :
    ∃ x : Fin d → ℝ, x ∈ Δ d ∧ (∀ i, ∃ q : ℕ, q ≤ D ∧ x i = (q : ℝ) / D) ∧
      l1 (x - w) ≤ (d : ℝ) / D := by
  sorry

/-! ### Lemma 2.2 (zero-sum security values and minimax regret) -/

/-- Lemma 2.2, existence part (strong LP duality / von Neumann minimax;
the rational, poly-size computation via Khachiyan is not formalized). -/
theorem lemma2_2_exists [NeZero m] [NeZero n] (R C : Payoff m n) (hG : IsUnitGame R C) :
    ∃ (vR vC : ℝ) (xmm xmin : Fin m → ℝ) (ymm ymin : Fin n → ℝ),
      vR ∈ Icc (0 : ℝ) 1 ∧ vC ∈ Icc (0 : ℝ) 1 ∧
      xmm ∈ Δ m ∧ xmin ∈ Δ m ∧ ymm ∈ Δ n ∧ ymin ∈ Δ n ∧
      (∀ j, vR ≤ colPay R xmm j) ∧ (∀ i, rowPay R i ymin ≤ vR) ∧      -- (2.1)
      (∀ i, vC ≤ rowPay C i ymm) ∧ (∀ j, colPay C xmin j ≤ vC) := by   -- (2.2)
  sorry

-- PROVED : nonnegativity of payoffs on the simplex
theorem bil_nonneg (A : Payoff m n) (hA : ∀ i j, 0 ≤ A i j) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : x ∈ Δ m) (hy : y ∈ Δ n) : 0 ≤ bil A x y := by
  unfold bil
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (hx.1 i) (hA i j)) (hy.1 j)

-- PROVED : Lemma 2.2, "in particular" part (minimax regret bound)
theorem lemma2_2_minimax_regret [NeZero m] [NeZero n] (R C : Payoff m n)
    (hG : IsUnitGame R C) {vR vC : ℝ} {xmin : Fin m → ℝ} {ymin : Fin n → ℝ}
    (hx : xmin ∈ Δ m) (hy : ymin ∈ Δ n)
    (hR : ∀ i, rowPay R i ymin ≤ vR) (hC : ∀ j, colPay C xmin j ≤ vC) :
    f1 R xmin ymin ≤ vR ∧ f2 C xmin ymin ≤ vC := by
  have hR0 : 0 ≤ bil R xmin ymin := bil_nonneg R (fun i j => (hG i j).1.1) hx hy
  have hC0 : 0 ≤ bil C xmin ymin := bil_nonneg C (fun i j => (hG i j).2.1) hx hy
  have h1 : M1 R ymin ≤ vR := Finset.sup'_le _ _ fun i _ => hR i
  have h2 : M2 C xmin ≤ vC := Finset.sup'_le _ _ fun j _ => hC j
  exact ⟨by unfold f1; linarith, by unfold f2; linarith⟩

/-! ### Lemma 2.3 (kite best-response mixing and the primal–dual welfare-cap LP) -/

/-- Lemma 2.3(a): a profile whose regret pair lies in the `s`-kite converts, by
unilateral best-response mixing (no LP), into an exact `s`-NE; rational input
gives rational output. -/
theorem lemma2_3a [NeZero m] [NeZero n] (R C : Payoff m n) (hG : IsUnitGame R C)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : x ∈ Δ m) (hy : y ∈ Δ n) (hK : (f1 R x y, f2 C x y) ∈ kite s) :
    ∃ x' y', IsApproxNE s R C x' y' ∧
      ((∀ i j, ∃ q : ℚ, R i j = q) → (∀ i j, ∃ q : ℚ, C i j = q) → (∃ q : ℚ, s = q) →
        IsRatVec x → IsRatVec y → IsRatVec x' ∧ IsRatVec y') := by
  sorry

/-- Lemma 2.3(b), outcome (2), the separation half: if no column strategy puts
`(x̄, y)` into `K_r`, LP duality yields `(λ*, u*)` with `λ* ∈ [r, 1−r]` satisfying
the strict dual inequality for every column `j` (eq. (1.2)). -/
theorem lemma2_3b_dual [NeZero m] [NeZero n] (R C : Payoff m n) (hG : IsUnitGame R C)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) {xbar : Fin m → ℝ} (hx : xbar ∈ Δ m)
    (hno : ∀ y ∈ Δ n, (f1 R xbar y, f2 C xbar y) ∉ kite r) :
    ∃ (lam : ℝ) (u : Fin m → ℝ), lam ∈ Icc r (1 - r) ∧ u ∈ Δ m ∧
      ∀ j, (1 - lam) * (colPay R u j - colPay R xbar j) +
          lam * (M2 C xbar - colPay C xbar j) > r := by
  sorry

/-- Lemma 2.3(b), outcome (2), the welfare cap: if a pure-column profile
`(u, e_j)` escapes `K_r`, then `uᵀ(R+C)e_j < 2 − r/(1−r)`. -/
theorem lemma2_3b_welfare_cap [NeZero m] [NeZero n] (R C : Payoff m n) (hG : IsUnitGame R C)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) {u : Fin m → ℝ} (hu : u ∈ Δ m) (j : Fin n)
    (hj : (f1 R u (basis j), f2 C u (basis j)) ∉ kite r) :
    colPay R u j + colPay C u j < 2 - r / (1 - r) := by
  sorry

/-! ### §2.3  Universal constants of `MaximinKiteNE` -/

/-- Anchoring weight `γ₁ = 1/4`. -/
def γ1 : ℝ := 1 / 4
/-- Number of scales `K₁ = 3·2⁵⁶`. -/
def K1 : ℕ := 3 * 2 ^ 56
/-- Horizon exponent `M_hor = 30`. -/
def Mhor : ℕ := 30
/-- Discretization slack `ε₀,₁ = 2⁻²⁴`. -/
def ε01 : ℝ := (1 / 2) ^ 24
/-- Iteration cap `T₁ = 40·2⁵⁴·64^{K₁−1} + 1` (= ⌈40 S₁/ε₀,₁⌉ + 1). -/
def T1 : ℕ := 40 * 2 ^ 54 * 64 ^ (K1 - 1) + 1

/-- Geometric decay rates with base `ρ` (0-based): `α_k = ρ^{-k}`. -/
def alphaB (ρ : ℝ) (k : ℕ) : ℝ := ρ⁻¹ ^ k
/-- The paper's rates `α_k = 64^{-(k-1)}` (0-based here). -/
def alpha (k : ℕ) : ℝ := alphaB 64 k

/-- Horizon `S = 2^{M} · 64^{K−1}`. -/
def horizon (K M : ℕ) : ℝ := 2 ^ M * 64 ^ (K - 1)
/-- `S₁ = 2³⁰ · 64^{K₁−1}`. -/
def S1 : ℝ := horizon K1 Mhor
/-- Euler step `h₁ = S₁ / T₁`. -/
def h1 : ℝ := S1 / T1
/-- Rounding denominator `D₁(m̃) = ⌈100 m̃ T₁ / ε₀,₁⌉`. -/
def D1 (d : ℕ) : ℕ := ⌈100 * (d : ℝ) * T1 / ε01⌉₊

/-! ### Kernels of the filter bank (Def. 2.4, Lemma 3.1, Lemma 3.3) -/

/-- `k_k(u) = α_k e^{−α_k u}` with base `ρ`. -/
def kkB (ρ : ℝ) (k : ℕ) (u : ℝ) : ℝ := alphaB ρ k * exp (-(alphaB ρ k) * u)
/-- `k₀(u) = (1/K) Σ_k k_k(u)` with base `ρ`. -/
def k0B (ρ : ℝ) (K : ℕ) (u : ℝ) : ℝ := (1 / (K : ℝ)) * ∑ k ∈ range K, kkB ρ k u
/-- `e₀(u) = (1/K) Σ_k e^{−α_k u}` with base `ρ`. -/
def e0B (ρ : ℝ) (K : ℕ) (u : ℝ) : ℝ := (1 / (K : ℝ)) * ∑ k ∈ range K, exp (-(alphaB ρ k) * u)

/-- Base-64 versions used throughout the paper. -/
def kk (k : ℕ) (u : ℝ) : ℝ := kkB 64 k u
def k0 (K : ℕ) (u : ℝ) : ℝ := k0B 64 K u
def e0 (K : ℕ) (u : ℝ) : ℝ := e0B 64 K u

/-- The filtered profile `X̄(τ) = e₀(τ) p₀ + ∫₀^τ k₀(τ−v) X(v) dv`. -/
def filt (K : ℕ) (p0 : ℝ) (X : ℝ → ℝ) (τ : ℝ) : ℝ :=
  e0 K τ * p0 + ∫ v in (0 : ℝ)..τ, k0 K (τ - v) * X v

/-! ### Definition 2.4 (anchored 1/5-kite Volterra system `V_{1/5}(K, M_hor, ε₀; v_R)`) -/

/-- A solution of the anchored `1/5`-kite Volterra system on `[0, S]`,
`S = 2^{M_hor}·64^{K−1}`.  Here `X̃_j = r_j/4 + 3X̄_j/4`, `Ỹ_j = c_j/4 + 3Ȳ_j/4`,
`M₂(τ) = max_i Ỹ_i(τ)`.  (The paper's standing assumptions `K ≥ 2`, `M_hor ≥ 1`,
`ε₀ ∈ (0,1]`, `v_R ∈ [1/5,1]` are hypotheses of the theorems that use it.) -/
structure VolterraSolution (K M : ℕ) (ε vR : ℝ) where
  n : ℕ
  n_pos : 0 < n
  r : Fin n → ℝ
  c : Fin n → ℝ
  p0 : Fin n → ℝ
  q0 : Fin n → ℝ
  r_mem : ∀ j, r j ∈ Icc vR 1
  c_mem : ∀ j, c j ∈ Icc (0 : ℝ) 1
  p0_mem : ∀ j, p0 j ∈ Icc (0 : ℝ) 1
  q0_mem : ∀ j, q0 j ∈ Icc (0 : ℝ) 1
  a : ℝ → ℝ
  X : Fin n → ℝ → ℝ
  Y : Fin n → ℝ → ℝ
  a_meas : Measurable a
  X_meas : ∀ j, Measurable (X j)
  Y_meas : ∀ j, Measurable (Y j)
  a_mem : ∀ τ ∈ Icc 0 (horizon K M), a τ ∈ Icc (1 / 4 : ℝ) 4
  X_mem : ∀ j, ∀ τ ∈ Icc 0 (horizon K M), X j τ ∈ Icc (0 : ℝ) 1
  Y_mem : ∀ j, ∀ τ ∈ Icc 0 (horizon K M), Y j τ ∈ Icc (0 : ℝ) 1
  /-- Condition (1): pointwise welfare cap. -/
  welfare : ∀ τ ∈ Icc 0 (horizon K M), ∀ j, X j τ + Y j τ ≤ 7 / 4
  /-- Condition (2): anchored dual separation inequality. -/
  dual : ∀ τ ∈ Icc 0 (horizon K M), ∀ j,
    X j τ - (1 / 4 * r j + 3 / 4 * filt K (p0 j) (X j) τ) +
      a τ * ((⨆ i, (1 / 4 * c i + 3 / 4 * filt K (q0 i) (Y i) τ)) -
        (1 / 4 * c j + 3 / 4 * filt K (q0 j) (Y j) τ)) ≥ 1 / 5 * (1 + a τ) - ε

/-! ### §2.3–2.4  A hypothetical non-halting run of Step 3 of `MaximinKiteNE` -/

/-- The data produced if Step 3 of `MaximinKiteNE` runs all `T₁` iterations on the
(role-normalized) game `(R, C)` without halting.  `x t k` is the `k`-th filter-bank
iterate at step `t`; the query point is `x̃(t) = γ₁ x_mm + (1−γ₁) x̄(t)`; in every
step Lemma 2.3(b) returned outcome (2) with witness `(λ(t), u(t))`; and the
rounding step `Round_{D₁(m)}` is modelled by its ℓ¹ guarantee (Lemma 2.1(b)). -/
structure NonHaltingRun [NeZero m] [NeZero n] (R C : Payoff m n) (vR : ℝ) where
  xmm : Fin m → ℝ
  xmm_mem : xmm ∈ Δ m
  xmm_secure : ∀ j, vR ≤ colPay R xmm j
  x : ℕ → ℕ → Fin m → ℝ
  lam : ℕ → ℝ
  u : ℕ → Fin m → ℝ
  x_zero : ∀ k, x 0 k = basis (0 : Fin m)
  x_mem : ∀ t k, x t k ∈ Δ m
  round : ∀ t < T1, ∀ k < K1,
    l1 (x (t + 1) k - ((1 - alpha k * h1) • x t k + (alpha k * h1) • u t)) ≤ (m : ℝ) / D1 m
  lam_mem : ∀ t < T1, lam t ∈ Icc (1 / 5 : ℝ) (4 / 5)
  u_mem : ∀ t < T1, u t ∈ Δ m
  /-- (2.3), at the anchored query `x̃(t)`. -/
  dual : ∀ t < T1, ∀ j,
    let q : Fin m → ℝ := γ1 • xmm + (1 - γ1) • ((1 / (K1 : ℝ)) • ∑ k ∈ range K1, x t k)
    (1 - lam t) * (colPay R (u t) j - colPay R q j) + lam t * (M2 C q - colPay C q j) > 1 / 5
  /-- (2.4), the welfare cap. -/
  welfare : ∀ t < T1, ∀ j, colPay R (u t) j + colPay C (u t) j < 7 / 4

/-- §2.4, "Unconditional halting via Volterra embedding": the piecewise-constant
interpolation of a non-halting run solves `V_{1/5}(K₁, M_hor, ε₀,₁; ṽ_R)`. -/
theorem nonHaltingRun_volterra [NeZero m] [NeZero n] (R C : Payoff m n)
    (hG : IsUnitGame R C) {vR : ℝ} (hvR : vR ∈ Ioc (1 / 5 : ℝ) 1)
    (run : NonHaltingRun R C vR) : Nonempty (VolterraSolution K1 Mhor ε01 vR) := by
  sorry

/-! ## 3. Multi-scale geometric kernels and Plancherel filter-bank estimates -/

/-- `z_k(ξ) = ∫₀^∞ k_k(u) e^{−iξu} du = 1/(1 + iξ/α_k)`. -/
def zk (k : ℕ) (ξ : ℝ) : ℂ := 1 / (1 + Complex.I * (ξ / alpha k : ℝ))
/-- `k̂₀(ξ) = (1/K) Σ_k z_k(ξ) = x(ξ) + i y(ξ)`. -/
def khat (K : ℕ) (ξ : ℝ) : ℂ := (1 / (K : ℂ)) * ∑ k ∈ range K, zk k ξ
/-- Dissipative symbol `D(ξ) = Re k̂₀ − |k̂₀|² = x(1−x) − y²`. -/
def Dsym (K : ℕ) (ξ : ℝ) : ℝ := (khat K ξ).re * (1 - (khat K ξ).re) - (khat K ξ).im ^ 2
/-- Scale weights `w_k = min{k, K+1−k}` (0-based: `min{k+1, K−k}`). -/
def wsc (K k : ℕ) : ℝ := min ((k : ℝ) + 1) ((K : ℝ) - k)

/-- Lemma 3.1(1): normalization and tail mass. -/
theorem lemma3_1_1 {K : ℕ} (hK : 2 ≤ K) :
    (∫ u in Ioi (0 : ℝ), k0 K u) = 1 ∧
    IntegrableOn (e0 K) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), e0 K u) = ((64 : ℝ) ^ K - 1) / (63 * K) ∧
    ((64 : ℝ) ^ K - 1) / (63 * K) < (64 : ℝ) ^ (K - 1) := by
  sorry

/-- Lemma 3.1(2): spectral dominance of the multi-scale symbol (`K ≥ 10`). -/
theorem lemma3_1_2 {K : ℕ} (hK : 10 ≤ K) :
    (∑ k ∈ range K, 1 / wsc K k ≤ 2 * (1 + log K)) ∧
    ∀ ξ : ℝ,
      let x := (khat K ξ).re
      let y := (khat K ξ).im
      y ^ 2 ≤ 5 / K * (x * (1 - x)) ∧
      Complex.normSq (khat K ξ - (starRingEnd ℂ) (khat K ξ)) = 4 * y ^ 2 ∧
      4 * y ^ 2 ≤ 40 / K * Dsym K ξ ∧
      (1 - 5 / (K : ℝ)) * (x * (1 - x)) ≤ Dsym K ξ ∧
      1 / 2 * (x * (1 - x)) ≤ (1 - 5 / (K : ℝ)) * (x * (1 - x)) ∧
      0 ≤ 1 / 2 * (x * (1 - x)) ∧
      ∑ k ∈ range K, wsc K k * Complex.normSq (zk k ξ - (starRingEnd ℂ) (zk k ξ)) ≤
        56 * K * Dsym K ξ := by
  sorry

/-- Mean `μ_a = (1/S) ∫₀^S a`. -/
def meanOn (S : ℝ) (a : ℝ → ℝ) : ℝ := (1 / S) * ∫ u in (0 : ℝ)..S, a u
/-- Causal filter `A_k(v) = e^{−α_k v} μ_a + ∫₀^v k_k(v−u) a(u) du`. -/
def Afilt (S : ℝ) (a : ℝ → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  exp (-(alpha k) * v) * meanOn S a + ∫ u in (0 : ℝ)..v, kk k (v - u) * a u
/-- Anticausal filter `B_k(v) = ∫_v^S k_k(u−v) a(u) du`. -/
def Bfilt (S : ℝ) (a : ℝ → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  ∫ u in v..S, kk k (u - v) * a u

/-- Lemma 3.2: Plancherel adjoint-shift and filter-bank regularity bounds. -/
theorem lemma3_2 {K M : ℕ} (hK : 10 ≤ K) (hM : 4 ≤ M) (a : ℝ → ℝ) (ha : Measurable a)
    (haI : ∀ u ∈ Icc 0 (horizon K M), a u ∈ Icc (1 / 4 : ℝ) 4) :
    let S := horizon K M
    -- (1) range, Lipschitz, a.e. ODE `A_k' = α_k (a − A_k)`, mean conservation
    (∀ k < K,
      (∀ v ∈ Icc 0 S, Afilt S a k v ∈ Icc (1 / 4 : ℝ) 4) ∧
      LipschitzOnWith (Real.toNNReal (4 * alpha k)) (Afilt S a k) (Icc 0 S) ∧
      (∀ᵐ v ∂(volume.restrict (Icc 0 S)),
        HasDerivAt (Afilt S a k) (alpha k * (a v - Afilt S a k v)) v) ∧
      |(1 / S) * (∫ v in (0 : ℝ)..S, Afilt S a k v) - meanOn S a| ≤ 4 * (1 / 2) ^ M) ∧
    -- (2) adjoint-shift bound
    (1 / (K : ℝ)) * ∑ k ∈ range K, (1 / S) * ∫ v in (0 : ℝ)..S, |Bfilt S a k v - Afilt S a k v|
      ≤ 22 * sqrt ((1 + log K) / K) + 4 * (1 / 2) ^ M := by
  sorry

/-- Lemma 3.3: scale-weighted exponential convolution bound.  Weights `w : ℕ → ℝ`
are used on `range K`; `W k = (1/K) Σ_{i<k} w_i`. -/
theorem lemma3_3 {K : ℕ} {ρ : ℝ} (hK : 2 ≤ K) (hρ : 4 ≤ ρ) (hρint : ∃ N : ℕ, ρ = N)
    (w : ℕ → ℝ) (hw : ∀ k < K, 0 ≤ w k) (hw1 : (1 / (K : ℝ)) * ∑ k ∈ range K, w k = 1) :
    let wmax := (range K).sup' (nonempty_range_iff.mpr (by omega)) w
    let mw : ℝ → ℝ := fun u => (1 / (K : ℝ)) * ∑ k ∈ range K, w k * kkB ρ k u
    let em : ℝ → ℝ := fun u => (1 / (K : ℝ)) * ∑ k ∈ range K, w k * exp (-(alphaB ρ k) * u)
    let conv : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, mw (u - v) * k0B ρ K v
    let W : ℕ → ℝ := fun k => (1 / (K : ℝ)) * ∑ i ∈ range k, w i
    let Ew : ℝ → ℝ := fun u =>
      (1 / (K : ℝ)) * ∑ k ∈ range K, (W k + (k : ℝ) / K * w k) * kkB ρ k u - conv u
    let αw : ℕ → ℝ := fun k => w k * (1 - (k : ℝ) / K) - W k
    let βw : ℕ → ℝ := fun k => 1 - W k - (k : ℝ) / K * w k
    (∀ u, 0 ≤ u → em u ∈ Ioc (0 : ℝ) 1 ∧ (∫ v in (0 : ℝ)..u, mw v) = 1 - em u) ∧
    IntegrableOn em (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), em u) ≤ wmax * ρ ^ (K - 1) ∧
    (∫ u in Ioi (0 : ℝ), e0B ρ K u) < ρ ^ (K - 1) ∧
    IntegrableOn Ew (Ioi 0) ∧ (∫ u in Ioi (0 : ℝ), |Ew u|) ≤ (1 + 2 * wmax) / K ∧
    (∀ u, 0 ≤ u →
      mw u - conv u = (1 / (K : ℝ)) * ∑ k ∈ range K, αw k * kkB ρ k u + Ew u) ∧
    (∀ γ0 : ℝ, ∀ u, 0 ≤ u →
      (1 + γ0) * k0B ρ K u - conv u =
        (1 / (K : ℝ)) * ∑ k ∈ range K, (βw k + γ0) * kkB ρ k u + Ew u) := by
  sorry

/-! ## 4. Gate-conditioned multi-scale Volterra-to-3D reduction -/

/-- Gate function (4.1): `1` on `[1/4,1]`, `(4z+1)/5` on `(1,2]`, `9/5` on `(2,4]`. -/
def gate (z : ℝ) : ℝ := if z ≤ 1 then 1 else if z ≤ 2 then (4 * z + 1) / 5 else 9 / 5

/-- (4.2) `λ_K(z,y)` (it does not actually depend on `K`). -/
def lamK (z y : ℝ) : ℝ :=
  gate z / 128 * min 1 (8 * pos (z - 7 / 8)) * (1 + min 1 (4 * pos (y - z)))

/-- (4.3) `Λ(z,y)`. -/
def Lam (z y : ℝ) : ℝ :=
  1 / 8 * gate z +
    (3 * (y + gate z * z) + pos (y + gate z * z - 2 * gate z) + 4 * pos (y - gate z * z)) / 32 -
    1 / 8 * pos (y - z) - 1 / 5 * gate z * z + lamK z y

/-- (4.4) `J(f₀; c₁, c₂)`. -/
def J (f0 c1 c2 : ℝ) : ℝ :=
  3 / 16 * ∫ u in (0 : ℝ)..(2 / 3), pos ((c2 + f0 * c1 - 2 * f0) / 2 + 3 / 2 * f0 * (1 - c1) * u)

/-- (4.5) `J_mid(f₀; c₁, c₂)`. -/
def Jmid (f0 c1 c2 : ℝ) : ℝ :=
  (pos (c2 + f0 * c1 - 2 * f0) + 2 * pos (c2 - f0) + pos (c2 - f0 * c1)) / 64

/-- The part of (4.6) common to `F` and `F_up`. -/
def Fcore (f0 c1 c2 : ℝ) : ℝ :=
  1 / 8 * f0 * c1 - 1 / 8 * c2 +
    (3 * (c2 + f0 * c1) ^ 2 + pos (c2 + f0 * c1 - 2 * f0) ^ 2 - 4 * pos (c2 - f0 * c1) ^ 2) /
      (64 * f0) +
    1 / 16 * pos (c2 - c1) ^ 2 - 1 / 10 * f0 * c1 ^ 2 - 1 / 10 * c2 ^ 2

/-- (4.6) `F(f₀; c₁, c₂)`. -/
def F (f0 c1 c2 : ℝ) : ℝ := Fcore f0 c1 c2 + J f0 c1 c2

/-- (4.7) head-variance term `E_var(z; c₁, c₂)`. -/
def Evar (z c1 c2 : ℝ) : ℝ :=
  if z ≤ 3 / 4 ∧ c1 + c2 ≤ 2 then min (5 / 1536) (5 / 162 * pos ((c1 + c2) / 2 - 1 / 4) ^ 3)
  else if z ≤ 7 / 8 then 5 / 1536
  else 5 * gate z / 6144

/-- (4.8) the three-variable functional `H(z, c₁, c₂)`. -/
def H (z c1 c2 : ℝ) : ℝ :=
  F (gate z) c1 c2 - Lam z c2 * (c1 - z) - (1 / 8 - 1 / 80 * c2) * (z - c2) + Evar z c1 c2

/-- The cube `[1/4, 4]`. -/
def I14 : Set ℝ := Icc (1 / 4) 4

/-- Proposition 4.1(1): `J ≤ J_mid`. -/
theorem prop4_1_1 {f0 c1 c2 : ℝ} (hf : f0 ∈ Icc (1 : ℝ) 2) (h1 : c1 ∈ I14) (h2 : c2 ∈ I14) :
    J f0 c1 c2 ≤ Jmid f0 c1 c2 := by
  sorry

/-- Total reduction error of Proposition 4.1(2). -/
def Etot (K L M : ℕ) (ε : ℝ) : ℝ :=
  6 * ε + 360 * (1 / 2) ^ M + 450 * (1 / 64) ^ L + (600 + 800 * (L : ℝ)) / K +
    600 * sqrt ((1 + log K) / K)

/-- Proposition 4.1(2): a Volterra solution forces `H ≥ −E_tot` somewhere on `[1/4,4]³`. -/
theorem prop4_1_2 {K Lbuf M : ℕ} (hK3 : 3 ∣ K) (hK : 10 ≤ K) (hL : 1 ≤ Lbuf) (hM : 10 ≤ M)
    (hLK : 12 * Lbuf < K) {ε vR : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (hvR : vR ∈ Icc (1 / 5 : ℝ) 1)
    (sol : VolterraSolution K M ε vR) :
    ∃ z ∈ I14, ∃ c1 ∈ I14, ∃ c2 ∈ I14, H z c1 c2 ≥ -Etot K Lbuf M ε := by
  sorry

/-! ## 5. Exact algebraic certification and Volterra infeasibility -/

/-- `F_up`: `F` with `J` replaced by `J_mid`. -/
def Fup (f0 c1 c2 : ℝ) : ℝ := Fcore f0 c1 c2 + Jmid f0 c1 c2

/-- Diagonal slice `G(z, c₂)`. -/
def G (z c2 : ℝ) : ℝ := F (gate z) z c2 - (1 / 8 - 1 / 80 * c2) * (z - c2)
/-- Diagonal slice `G_mid(z, c₂)`. -/
def Gmid (z c2 : ℝ) : ℝ := Fup (gate z) z c2 - (1 / 8 - 1 / 80 * c2) * (z - c2)

/-- Lemma 5.1(1): closed form of `J`, and `J = J_mid` when `AB ≥ 0`. -/
theorem lemma5_1_1 {f0 c1 c2 : ℝ} (hf : f0 ∈ Icc (1 : ℝ) 2) (h1 : c1 ∈ I14) (h2 : c2 ∈ I14) :
    let A := (c2 + f0 * c1 - 2 * f0) / 2
    let B := (c2 - f0 * c1) / 2
    (A ≤ 0 → B ≤ 0 → J f0 c1 c2 = 0) ∧
    (0 ≤ A → 0 ≤ B → J f0 c1 c2 = (c2 - f0) / 16) ∧
    (0 < A → B < 0 → J f0 c1 c2 = (c2 + f0 * c1 - 2 * f0) ^ 2 / (64 * f0 * (c1 - 1))) ∧
    (A < 0 → 0 < B → J f0 c1 c2 = (c2 - f0 * c1) ^ 2 / (64 * f0 * (1 - c1))) ∧
    (0 ≤ A * B → J f0 c1 c2 = Jmid f0 c1 c2) := by
  sorry

/-- Lemma 5.1(2): the smooth part `Ψ_sm` (for fixed `f₀, c₂`). -/
def Psism (f0 c2 t : ℝ) : ℝ :=
  1 / 8 * f0 * t +
    (3 * (c2 + f0 * t) ^ 2 + pos (c2 + f0 * t - 2 * f0) ^ 2 - 4 * pos (c2 - f0 * t) ^ 2) / (64 * f0) +
    1 / 16 * pos (c2 - t) ^ 2 - 1 / 10 * f0 * t ^ 2
/-- Lemma 5.1(2): the kink part `K_kink`. -/
def Kkink (f0 c2 t : ℝ) : ℝ := (pos (c2 + f0 * t - 2 * f0) + pos (c2 - f0 * t)) / 64
/-- Lemma 5.1(2): the fiber excess `h_comb`. -/
def hcomb (z c2 t : ℝ) : ℝ :=
  Psism (gate z) c2 t - Psism (gate z) c2 z - deriv (Psism (gate z) c2) z * (t - z) +
    Kkink (gate z) c2 t - Kkink (gate z) c2 z - lamK z c2 * (t - z)

/-- Lemma 5.1(2): `Ψ_sm ∈ C¹`, `Λ = Ψ_sm' + λ_K`, and the decomposition (5.1).
(The curvature table (5.2) for `Ψ_sm''` and the slopes of `K_kink` are used only
inside the proofs of Lemmas 5.2–5.4 and are not stated separately.) -/
theorem lemma5_1_2 {z c2 : ℝ} (hz : z ∈ I14) (h2 : c2 ∈ I14) :
    ContDiff ℝ 1 (Psism (gate z) c2) ∧
    Lam z c2 = deriv (Psism (gate z) c2) z + lamK z c2 ∧
    ∀ c1 ∈ I14, H z c1 c2 ≤ Gmid z c2 + hcomb z c2 c1 + Evar z c1 c2 := by
  sorry

/-- Lemma 5.1(3), inequality (5.3). -/
-- PROVED
theorem lemma5_1_3 {f0 : ℝ} (hf : f0 ∈ Icc (1 : ℝ) (5 / 3)) :
    let z := (5 * f0 - 1) / 4
    (-f0 / 128 + (5 - 3 * f0) * (f0 - 1) * z / (40 * f0) < -7 / (4000 * f0)) ∧
      -7 / (4000 * f0) < 0 := by
  intro z
  obtain ⟨h1, h2⟩ := hf
  have hpos : 0 < f0 := by linarith
  refine ⟨?_, by apply div_neg_of_neg_of_pos <;> nlinarith⟩
  -- put everything over the denominator `640 f₀`: numerator `Q(f₀) + 28/25`
  have key : -f0 / 128 + (5 - 3 * f0) * (f0 - 1) * z / (40 * f0) + 7 / (4000 * f0)
      = (-60 * f0 ^ 3 + 167 * f0 ^ 2 - 132 * f0 + 20 + 28 / 25) / (640 * f0) := by
    simp only [z]; field_simp; ring
  have hQ : -60 * f0 ^ 3 + 167 * f0 ^ 2 - 132 * f0 + 20 + 28 / 25 < 0 := by
    have ht : 0 ≤ (f0 - 4 / 3) ^ 2 * (60 * (f0 - 1)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith [sq_nonneg (f0 - 4 / 3 + 10 / 159)]
  have : (-60 * f0 ^ 3 + 167 * f0 ^ 2 - 132 * f0 + 20 + 28 / 25) / (640 * f0) < 0 :=
    div_neg_of_neg_of_pos hQ (by positivity)
  have e : -7 / (4000 * f0) = -(7 / (4000 * f0)) := by ring
  linarith

/-- `α₁(f₀) = (8f₀−5)/40` and `α₂(f₀) = (37f₀−20)/160` of Lemma 5.1(2),(4). -/
def α1 (f0 : ℝ) : ℝ := (8 * f0 - 5) / 40
def α2 (f0 : ℝ) : ℝ := (37 * f0 - 20) / 160

/-- `M(r)` of Lemma 5.1(4). -/
def Mfun (f0 s0 r : ℝ) : ℝ :=
  (s0 + f0 / 64) * r - α1 f0 / 2 * r ^ 2 + pos (s0 + f0 / 32 - α1 f0 * r) ^ 2 / (2 * α2 f0)

/-- Lemma 5.1(4): one-dimensional comparison bounds (5.4)–(5.5). -/
theorem lemma5_1_4 {f0 s0 g : ℝ} (hf : f0 ∈ Icc (1 : ℝ) (9 / 5))
    (hs0 : s0 ∈ Icc (0 : ℝ) ((27 * f0 - 20) / 320)) (hg : 0 ≤ g)
    (y : ℝ → ℝ) (hyc : ContinuousOn y (Ici 0)) (hy0 : y 0 = 0)
    (hy1 : ∀ x ∈ Ioo 0 g, HasDerivAt y (s0 + f0 / 64 - α1 f0 * x) x)
    (hy2 : ∀ x ∈ Ioi g, HasDerivAt y (s0 + f0 / 32 - α1 f0 * g - α2 f0 * (x - g)) x) :
    AntitoneOn (Mfun f0 s0) (Ici 0) ∧
    (∀ g0 ∈ Icc 0 g, ∀ x, 0 ≤ x → y x ≤ max ((s0 + f0 / 64) ^ 2 / (2 * α1 f0)) (Mfun f0 s0 g0)) ∧
    (∀ x, 0 ≤ x → y x ≤ Mfun f0 s0 0) ∧
    Mfun f0 s0 0 = (s0 + f0 / 32) ^ 2 / (2 * α2 f0) ∧
    Mfun f0 s0 0 = 80 / (37 * f0 - 20) * (s0 + f0 / 32) ^ 2 := by
  sorry

/-- Lemma 5.2: exact certification on the low-gate region `z ∈ [1/4, 1]`. -/
theorem lemma5_2 {z c1 c2 : ℝ} (hz : z ∈ Icc (1 / 4 : ℝ) 1) (h1 : c1 ∈ I14) (h2 : c2 ∈ I14) :
    H z c1 c2 ≤ -1 / 3000 := by
  sorry

/-- Lemma 5.3 (exact diagonal bounds on `z ∈ [1,4]`), coarse form actually used:
`G_mid(z, c₂) < 0` throughout.  The paper's subinterval constants (Regimes I, III,
IIa-low, IIa-high/IIb; Table 3) should be transcribed from the PDF if a sharper
form is needed in the proof of Lemma 5.4. -/
theorem lemma5_3_coarse {z c2 : ℝ} (hz : z ∈ Icc (1 : ℝ) 4) (h2 : c2 ∈ I14) :
    Gmid z c2 < 0 := by
  sorry

/-- Lemma 5.4: exact certification on the high-gate region `z ∈ [1, 4]`. -/
theorem lemma5_4 {z c1 c2 : ℝ} (hz : z ∈ Icc (1 : ℝ) 4) (h1 : c1 ∈ I14) (h2 : c2 ∈ I14) :
    H z c1 c2 ≤ -1 / 3000 := by
  sorry

/-- The two certifications combined: `H ≤ −1/3000` on all of `[1/4,4]³`. -/
-- PROVED (from Lemmas 5.2 and 5.4)
theorem H_le_on_cube {z c1 c2 : ℝ} (hz : z ∈ I14) (h1 : c1 ∈ I14) (h2 : c2 ∈ I14) :
    H z c1 c2 ≤ -1 / 3000 := by
  rcases le_or_gt z 1 with hz1 | hz1
  · exact lemma5_2 ⟨hz.1, hz1⟩ h1 h2
  · exact lemma5_4 ⟨hz1.le, hz.2⟩ h1 h2

/-- Error budget in the proof of Theorem 5.5 (`L_buf = 20`):
`E < 2⁻¹⁴ < 1/3000`. -/
theorem error_budget : Etot K1 20 Mhor ε01 < 1 / 3000 := by
  sorry

/-- Theorem 5.5: unconditional infeasibility of `V_{1/5}(K₁, M_hor, ε₀,₁; v_R)`. -/
-- PROVED (from Prop 4.1(2), Lemmas 5.2/5.4 and the error budget)
theorem thm5_5 {vR : ℝ} (hvR : vR ∈ Icc (1 / 5 : ℝ) 1) :
    IsEmpty (VolterraSolution K1 Mhor ε01 vR) := by
  refine ⟨fun sol => ?_⟩
  have hK3 : 3 ∣ K1 := ⟨2 ^ 56, rfl⟩
  have hK : 10 ≤ K1 := by unfold K1; norm_num
  have hLK : 12 * 20 < K1 := by unfold K1; norm_num
  have hM : 10 ≤ Mhor := by unfold Mhor; norm_num
  have hε : ε01 ∈ Ioc (0 : ℝ) 1 := by unfold ε01; constructor <;> norm_num
  obtain ⟨z, hz, c1, hc1, c2, hc2, hH⟩ :=
    prop4_1_2 (Lbuf := 20) hK3 hK (by norm_num) hM hLK hε hvR sol
  have hup := H_le_on_cube hz hc1 hc2
  have hE := error_budget
  linarith

/-- Halting of Step 3 of `MaximinKiteNE`: no non-halting run exists, for any
`[0,1]`-game and any security value `ṽ_R ∈ (1/5, 1]`. -/
-- PROVED (from Theorem 5.5 and the Volterra embedding of §2.4)
theorem no_nonHaltingRun [NeZero m] [NeZero n] (R C : Payoff m n) (hG : IsUnitGame R C)
    {vR : ℝ} (hvR : vR ∈ Ioc (1 / 5 : ℝ) 1) : IsEmpty (NonHaltingRun R C vR) := by
  refine ⟨fun run => ?_⟩
  obtain ⟨sol⟩ := nonHaltingRun_volterra R C hG hvR run
  exact (thm5_5 ⟨hvR.1.le, hvR.2⟩).false sol

/-! ## Main results -/

/-- Player-role swap identity used in Step 2 / the proof of Theorem 1.1:
`f^G(ỹ, x̃) = f^{G̃}(x̃, ỹ)` for `G̃ = (Cᵀ, Rᵀ)`. -/
theorem regret_swap [NeZero m] [NeZero n] (R C : Payoff m n) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    regret R C y x = regret (tr C) (tr R) x y := by
  sorry

/-- Theorem 1.1 (mathematical content).  For every rational `[0,1]`-bimatrix game,
`MaximinKiteNE` outputs a rational `1/5`-approximate Nash equilibrium.  Formally:
such an equilibrium exists and is obtained by the case analysis of the algorithm
(Step 1 via `lemma2_2_*`; Step 3 via `lemma2_3a`, `lemma2_3b_*`, and halting by
`no_nonHaltingRun`).  The claims "runs in time poly(L)" and "output has encoding
length poly(L)" are not formalized. -/
theorem thm1_1 [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (hG : IsUnitGame (fun i j => (R i j : ℝ)) (fun i j => (C i j : ℝ))) :
    ∃ x y, IsRatVec x ∧ IsRatVec y ∧
      IsApproxNE (1 / 5) (fun i j => (R i j : ℝ)) (fun i j => (C i j : ℝ)) x y := by
  sorry

/-- Corollary 1.2 (PTAS form at threshold `r = 1/5`). -/
-- PROVED (from Theorem 1.1)
theorem cor1_2 [NeZero m] [NeZero n] (R C : Fin m → Fin n → ℚ)
    (hG : IsUnitGame (fun i j => (R i j : ℝ)) (fun i j => (C i j : ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y, IsRatVec x ∧ IsRatVec y ∧
      IsApproxNE (1 / 5 + δ) (fun i j => (R i j : ℝ)) (fun i j => (C i j : ℝ)) x y := by
  obtain ⟨x, y, hx, hy, h1, h2, h3⟩ := thm1_1 R C hG
  exact ⟨x, y, hx, hy, h1, h2, by linarith⟩

end KiteNE

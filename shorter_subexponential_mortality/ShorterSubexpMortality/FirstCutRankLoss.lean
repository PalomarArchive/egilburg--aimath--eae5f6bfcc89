module

public import ShorterSubexpMortality.Defs
public import ShorterSubexpMortality.BinaryInterpolation
public import ShorterSubexpMortality.NonnegativeTransfer
public import ShorterSubexpMortality.DifferenceBound
public import ShorterSubexpMortality.GaussianCoset
public import ShorterSubexpMortality.ModTwoDescent
public import ShorterSubexpMortality.IntegralReturnModel

@[expose] public section

set_option autoImplicit false

/-!
# First-Cut Rank Loss, Ordinary Minimum Rank, Main Theorem, and Nonnegative Corollary (§§4–5)

Formalizes the central engine and main rational/nonnegative theorems of *Shorter subexponential
zero words for finite rational matrix monoids*:

1. **Section 1 (Lattice & Frobenius Helpers)**:
   `dualLattice_scaleLattice`, `rhoLattice_scaleLattice`, `rectFrobeniusNormSq_comp_orthProj_le`.
2. **Section 2 (Single-Batch First-Cut Descent)**:
   Given a finite rational matrix monoid `M : A → M_d(ℚ)`, a word `h` of rank `k > s = minRank M`,
   and a step size `Δ ≥ 1`, sets horizon `D = ⌈exp(C₀ · (s + 1) · Δ · L³)⌉` and proves:
   either some product of `≤ 3d` short returns (`|v| ≤ D`) has `stableRank < k - Δ` (yielding a
   lifted word of rank `≤ k - Δ` and length `≤ (3d² + 1)|h| + 3d² D`), or the first-cut lattice
   counting + binary interpolation descent over every binary composition factor reaches rank `s`
   in a single lifted word of length `≤ (d² + 1)|h| + d² D`.
3. **Section 3 (Batching, Balancing, and Main Theorems)**:
   * **`theorem_ordinary_minRank`** (Theorem 3, `γ = 1`):
     `log (1 + shortestMinRankLen M) ≤ C * ordinaryExp d (minRank M)`.
   * **`theorem_ordinary_annals`** (Theorem 3, `γ = 2` Annals variant).
   * **`theorem_main_shorter`** (Theorem 1, `γ = 1`):
     `log (1 + shortestZeroLen M) ≤ C * shorterExp d`.
   * **`theorem_main_annals`** (Theorem 1, `γ = 2` Annals variant):
     `log (1 + shortestZeroLen M) ≤ C * annalsExp d`.
   * **`corollary_nonnegative_shorter`** & **`corollary_nonnegative_annals`** (Corollary 2):
     unconditional transfer to finite mortal entrywise nonnegative real matrix monoids.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators Matrix
open RystsovSubexponentialMortality

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Lattice Scaling & Projection Helpers -/

section LatticeHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma latticeSpan_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    latticeSpan (scaleLattice c L) = latticeSpan L := by
  apply le_antisymm
  · rw [latticeSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span hx)
  · rw [latticeSpan, Submodule.span_le]
    intro x hx
    have hcx : c • x ∈ scaleLattice c L := ⟨x, hx, rfl⟩
    have hmem : c⁻¹ • (c • x) ∈ latticeSpan (scaleLattice c L) :=
      Submodule.smul_mem _ c⁻¹ (Submodule.subset_span hcx)
    rwa [inv_smul_smul₀ hc] at hmem

omit [FiniteDimensional ℝ E] in
lemma dualLattice_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    dualLattice (scaleLattice c L) = scaleLattice c⁻¹ (dualLattice L) := by
  ext y
  constructor
  · rintro ⟨hy_span, hy_int⟩
    rw [latticeSpan_scaleLattice hc] at hy_span
    refine ⟨c • y, ⟨Submodule.smul_mem _ c hy_span, fun x hx => ?_⟩, ?_⟩
    · have h1 := hy_int (c • x) ⟨x, hx, rfl⟩
      simpa only [real_inner_smul_left, real_inner_smul_right] using h1
    · change c⁻¹ • (c • y) = y
      rw [inv_smul_smul₀ hc]
  · rintro ⟨w, ⟨hw_span, hw_int⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [latticeSpan_scaleLattice hc]
      exact Submodule.smul_mem _ c⁻¹ hw_span
    · rintro _ ⟨x, hx, rfl⟩
      change ∃ z : ℤ, inner ℝ (c • x) (c⁻¹ • w) = (z : ℝ)
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hc, one_mul]
      exact hw_int x hx

lemma rectFrobeniusNormSq_comp_orthProj_le (U : Submodule ℝ E) (T : E →ₗ[ℝ] E) :
    rectFrobeniusNormSq (U.starProjection.toLinearMap ∘ₗ T) ≤ frobeniusNormSq T := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [rectFrobeniusNormSq_eq_sum_orthonormalBasis b, ← rectFrobeniusNormSq_self,
    rectFrobeniusNormSq_eq_sum_orthonormalBasis b]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : ‖(U.starProjection.toLinearMap ∘ₗ T) (b i)‖ ≤ ‖T (b i)‖ :=
    Submodule.norm_starProjection_apply_le U (T (b i))
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

lemma latticeRank_le_finrank (L : Submodule ℤ E) :
    latticeRank L ≤ Module.finrank ℝ E :=
  Submodule.finrank_le (latticeSpan L)

/-- Elementary bound `(2 + √5)^2 ≤ 21`. -/
private lemma two_add_sqrt_five_sq_le : (2 + Real.sqrt 5) ^ 2 ≤ 21 := by
  have h5 : Real.sqrt 5 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h5nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private lemma toEuclideanLin_mul_apply {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change (A * B).mulVec v.ofLp i = A.mulVec (B.mulVec v.ofLp) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) v = v := by
  ext i
  change (1 : Matrix (Fin k) (Fin k) ℝ).mulVec v.ofLp i = v.ofLp i
  simp

end LatticeHelpers

/-! ## Section 2: Single-Batch First-Cut Descent (§§4–5) -/

section SingleBatchDescent

/-- Evaluation of a list of return matrices in `Matrix (Fin k) (Fin k) R`. -/
private def prodReturns {A R : Type*} [Semiring R] {k : ℕ}
    (ret : List A → Matrix (Fin k) (Fin k) R) (ws : List (List A)) : Matrix (Fin k) (Fin k) R :=
  (ws.map ret).prod

private lemma prodReturns_map_ringHom {A R S : Type*} [Semiring R] [Semiring S] {k : ℕ}
    (φ : R →+* S) (ret : List A → Matrix (Fin k) (Fin k) R) (ws : List (List A)) :
    (prodReturns ret ws).map φ = prodReturns (fun v => (ret v).map φ) ws := by
  induction ws with
  | nil =>
    simp only [prodReturns, List.map_nil, List.prod_nil]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  | cons v vs ih =>
    simp only [prodReturns, List.map_cons, List.prod_cons, Matrix.map_mul]
    exact congrArg (fun X => (ret v).map φ * X) ih

/-- Flatten a list of middle words into a single middle word representing the same return matrix
(with anchor `h` inserted between consecutive middles), when `ws ≠ []`. -/
private def joinReturnMiddles {A : Type*} (h : List A) : List (List A) → List A
  | [] => []
  | [v] => v
  | v :: v' :: vs => v ++ h ++ joinReturnMiddles h (v' :: vs)

private lemma returnMat_joinReturnMiddles {A R : Type*} [Field R] {d k : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (h : List A)
    (P : Matrix (Fin d) (Fin k) R) (Q : Matrix (Fin k) (Fin d) R)
    (hPQ : matrixWord M h = P * Q) (ws : List (List A)) (hne : ws ≠ []) :
    returnMat M P Q (joinReturnMiddles h ws) = prodReturns (returnMat M P Q) ws := by
  match ws with
  | [] => exact absurd rfl hne
  | [v] => simp [joinReturnMiddles, prodReturns]
  | v :: v' :: vs =>
    have ih := returnMat_joinReturnMiddles M h P Q hPQ (v' :: vs) (List.cons_ne_nil v' vs)
    simp only [joinReturnMiddles, prodReturns, List.map_cons, List.prod_cons] at ih ⊢
    change Q * matrixWord M (v ++ h ++ joinReturnMiddles h (v' :: vs)) * P =
      (Q * matrixWord M v * P) * (returnMat M P Q v' * (vs.map (returnMat M P Q)).prod)
    rw [matrixWord_append, matrixWord_append, hPQ, ← ih]
    simp only [returnMat, Matrix.mul_assoc]

/-- Integer return matrix `(Qℤ * matrixWord Mℤ v * Pℤ)` lifts a list of returns `ws` with
`M_h = P * Q` to `liftReturnWords h ws`. -/
private lemma matrixWord_liftReturnWords_eq {A : Type*} {d k : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℚ) (h : List A)
    (P : Matrix (Fin d) (Fin k) ℚ) (Q : Matrix (Fin k) (Fin d) ℚ)
    (hPQ : matrixWord M h = P * Q) (ws : List (List A)) :
    matrixWord M (liftReturnWords h ws) = P * prodReturns (returnMat M P Q) ws * Q := by
  induction ws with
  | nil =>
    simp [liftReturnWords, prodReturns, hPQ]
  | cons v vs ih =>
    simp only [liftReturnWords, prodReturns, List.map_cons, List.prod_cons, matrixWord_append,
      returnMat] at ih ⊢
    rw [hPQ, ih]
    simp only [Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- **Main single-batch first-cut descent step (§§4–5)**:
There exists an absolute constant `C₀ ≥ 8` such that for any finite rational matrix monoid
`M : A → M_d(ℚ)` (`d ≥ 1`), any word `h` of rank `k` with `s = minRank M < k`, and any step
size `Δ ≥ 1`, letting `L = logDim d` and `D = ⌈exp(C₀ · (s + 1) · Δ · L³)⌉`, there exists a
word `h' : List A` such that:
1. `(matrixWord M h').rank ≤ max s (k - Δ)` (either reaches `s` or drops rank by `≥ Δ`), and
2. `h'.length ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D`. -/
theorem exists_first_cut_batch_step :
    ∃ C₀ : ℝ, 8 ≤ C₀ ∧ ∀ {d k Δ : ℕ} (_ : 1 ≤ d) (_ : 1 ≤ Δ) {A : Type*}
      (M : A → Matrix (Fin d) (Fin d) ℚ)
      (_ : (Set.range (matrixWord M)).Finite)
      (h : List A) (_ : (matrixWord M h).rank = k) (_ : minRank M < k),
      let D : ℕ := Nat.ceil (Real.exp (C₀ * ((minRank M + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3))
      ∃ h' : List A,
        (matrixWord M h').rank ≤ max (minRank M) (k - Δ) ∧
        h'.length ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D := by
  obtain ⟨c_rho, hc_rho_pos, hrho_ws⟩ := exists_rhoLattice_le_three_halves.{0}
  obtain ⟨C_cnt, hC_cnt_pos, hcount_ws⟩ := eq_count_weakly_stable.{0}
  -- Choose explicit absolute constants `C_1`, `C_deg`, `C₀` once and for all.
  let C_1 : ℝ := C_cnt * (2 + 2352 / c_rho ^ 2)
  have hC1_pos : 0 < C_1 := by positivity
  let C_deg : ℝ := 4 + 2 * C_1
  have hCdeg_pos : 0 < C_deg := by positivity
  let C₀ : ℝ := max 8 (2 * C_deg)
  refine ⟨C₀, le_max_left _ _, ?_⟩
  intro d k Δ hd hΔ A M hfin h hrank hgt D
  classical
  let s := minRank M
  have hk1 : 1 ≤ k := by omega
  have hk_le_d : k ≤ d := by
    rw [← hrank]
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (matrixWord M h).mulVecLin
  have hL_pos : 0 < logDim d := logDim_pos hd
  have hL_half : (1 / 2 : ℝ) ≤ logDim d := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    exact hlog2.trans (logDim_ge_log_two hd)
  -- Check `d ^ 2 ≤ D`.
  have hd2_le_D : d ^ 2 ≤ D := by
    have h1 : ((d ^ 2 : ℕ) : ℝ) ≤ Real.exp (2 * logDim d) := by
      have h2d : ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ 2 := by
        have : d ^ 2 ≤ (2 * d) ^ 2 := by nlinarith
        exact_mod_cast this
      calc ((d ^ 2 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ 2 := h2d
        _ = Real.exp (2 * Real.log ((2 * d : ℕ) : ℝ)) := by
            rw [show (2 : ℝ) * Real.log ((2 * d : ℕ) : ℝ) = ((2 : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ) by norm_num,
              Real.exp_natCast_mul, Real.exp_log (by positivity)]
        _ = Real.exp (2 * logDim d) := by unfold logDim; push_cast; ring_nf
    have h2 : 2 * logDim d ≤ C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := by
      have hC0_ge8 : 8 ≤ C₀ := le_max_left _ _
      have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      have hsΔ : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hΔ1
      have hL2 : (1 / 4 : ℝ) ≤ (logDim d) ^ 2 := by nlinarith
      have hprod : 2 ≤ C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 2 := by
        have hC0_sΔ : 8 ≤ C₀ * (((s + 1 : ℕ) : ℝ) * (Δ : ℝ)) := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_right hprod hL_pos.le
      linarith
    exact Nat.cast_le.mp (h1.trans ((Real.exp_le_exp.mpr h2).trans (Nat.le_ceil _)))
  -- Step 1: Construct the integral return model `(N, P, Q, Mℤ, Pℤ, Qℤ)`.
  obtain ⟨N, hN_le, P, Q, Mℤ, Pℤ, Qℤ, hPQ, hP_rank, hQ_rank, hret_eq⟩ :=
    exists_integral_return_model hk1 M hfin h hrank
  let retℤ : List A → Matrix (Fin k) (Fin k) ℤ := fun v => Qℤ * matrixWord Mℤ v * Pℤ
  let retℚ : List A → Matrix (Fin k) (Fin k) ℚ := fun v => returnMat M P Q v
  let retℝ : List A → Matrix (Fin k) (Fin k) ℝ := fun v => (retℤ v).map (Int.castRingHom ℝ)
  let ret₂ : List A → Matrix (Fin k) (Fin k) (ZMod 2) := fun v => (retℤ v).map (Int.castRingHom (ZMod 2))
  have hret_q : ∀ v : List A, (retℤ v).map (Int.castRingHom ℚ) = retℚ v := hret_eq
  -- Short words (`|v| ≤ D`) and initial short words (`|v| ≤ d^2`).
  -- Case split on whether some product of `≤ 3 * d` returns with middle length `≤ D` has `stableRank < k - Δ`!
  by_cases hlow : ∃ ws : List (List A), ws.length ≤ 3 * d ∧ (∀ v ∈ ws, v.length ≤ D) ∧
      stableRank (prodReturns retℚ ws) < k - Δ
  · -- **Case 1 (Low stable rank)**: take the `k`-th power and lift!
    rcases hlow with ⟨ws, hws_len, hws_short, hws_srank⟩
    let ws_pow : List (List A) := (List.replicate k ws).flatten
    let h' : List A := liftReturnWords h ws_pow
    have hprod_pow : prodReturns retℚ ws_pow = (prodReturns retℚ ws) ^ k := by
      have hgen : ∀ m : ℕ, prodReturns retℚ (List.replicate m ws).flatten = (prodReturns retℚ ws) ^ m := by
        intro m
        induction m with
        | zero => simp [prodReturns]
        | succ m ih =>
          rw [List.replicate_succ, List.flatten_cons, prodReturns, List.map_append, List.prod_append,
            pow_succ']
          exact congrArg ((prodReturns retℚ ws) * ·) ih
      exact hgen k
    have hrank' : (matrixWord M h').rank = stableRank (prodReturns retℚ ws) := by
      rw [matrixWord_liftReturnWords_eq M h P Q hPQ ws_pow, rank_sandwich_eq hP_rank hQ_rank,
        hprod_pow]
      rfl
    have hlen_pow : ws_pow.length ≤ 3 * d ^ 2 := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      calc k * ws.length ≤ d * (3 * d) := Nat.mul_le_mul hk_le_d hws_len
        _ = 3 * d ^ 2 := by ring
    have hshort_pow : ∀ v ∈ ws_pow, v.length ≤ D := by
      intro v hv
      rw [List.mem_flatten] at hv
      rcases hv with ⟨l, hl, hvl⟩
      rw [List.mem_replicate] at hl
      exact hws_short v (hl.2 ▸ hvl)
    have hlen' : h'.length ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D := by
      have h1 := length_liftReturnWords_le h ws_pow hshort_pow
      calc h'.length ≤ (ws_pow.length + 1) * h.length + ws_pow.length * D := h1
        _ ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D := by
            gcongr
    exact ⟨h', by omega, hlen'⟩
  · -- **Case 2 (High stable rank)**: every product of `≤ 3 * d` short returns (`|v| ≤ D`) has `k - Δ ≤ stableRank`.
    push Not at hlow
    -- Build the finite return monoids `Sℤ`, `Sℝ` and place `Sℝ` in John position!
    let Sℤ : Set (Matrix (Fin k) (Fin k) ℤ) := {1} ∪ Set.range retℤ
    have hSℤ_fin : Sℤ.Finite := by
      refine (Set.finite_singleton 1).union ?_
      have hinj : Function.Injective (Matrix.map · (Int.castRingHom ℚ) :
          Matrix (Fin k) (Fin k) ℤ → Matrix (Fin k) (Fin k) ℚ) := fun A B hAB => by
        ext i j; exact Int.cast_injective (congrFun (congrFun hAB i) j)
      have hsub : (fun X => X.map (Int.castRingHom ℚ)) '' Set.range retℤ ⊆
          (fun Y => Q * Y * P) '' Set.range (matrixWord M) := by
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        exact ⟨matrixWord M v, ⟨v, rfl⟩, (hret_q v).symm⟩
      exact Set.Finite.of_finite_image ((hfin.image _).subset hsub) hinj.injOn
    have hSℤ_mul : ∀ A ∈ Sℤ, ∀ B ∈ Sℤ, A * B ∈ Sℤ := by
      rintro A (rfl | ⟨v₁, rfl⟩) B (rfl | ⟨v₂, rfl⟩)
      · left; simp
      · right; exact ⟨v₂, by simp⟩
      · right; exact ⟨v₁, by simp⟩
      · right
        refine ⟨v₁ ++ h ++ v₂, ?_⟩
        apply Matrix.ext; intro i j
        apply Int.cast_injective (α := ℚ)
        have hmat : (retℤ (v₁ ++ h ++ v₂)).map (Int.castRingHom ℚ) =
            (retℤ v₁ * retℤ v₂).map (Int.castRingHom ℚ) := by
          rw [hret_q, Matrix.map_mul, hret_q, hret_q]
          simp only [retℚ, returnMat, matrixWord_append, hPQ, Matrix.mul_assoc]
        exact congrFun (congrFun hmat i) j
    have hprod_mem_Sℤ : ∀ ws : List (List A), prodReturns retℤ ws ∈ Sℤ := by
      intro ws
      induction ws with
      | nil => exact Or.inl rfl
      | cons v vs ih =>
        rw [prodReturns, List.map_cons, List.prod_cons]
        exact hSℤ_mul _ (Or.inr ⟨v, rfl⟩) _ ih
    let Sℝ : Set (Matrix (Fin k) (Fin k) ℝ) := (fun X => X.map (Int.castRingHom ℝ)) '' Sℤ
    have hSℝ_fin : Sℝ.Finite := hSℤ_fin.image _
    have hSℝ_one : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ Sℝ :=
      ⟨1, Or.inl rfl, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)⟩
    have hSℝ_mul : ∀ A ∈ Sℝ, ∀ B ∈ Sℝ, A * B ∈ Sℝ := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨A * B, hSℤ_mul A hA B hB, Matrix.map_mul⟩
    -- Put `Sℝ` into John position `J`!
    obtain ⟨J, hJ_pd, hJ_unit, hJ_frob⟩ := exists_john_conjugation_frobenius_le hk1 Sℝ hSℝ_fin hSℝ_one hSℝ_mul
    have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ_unit
    have hJ_inv : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
    have hJ_inv' : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det
    -- Helper: John-conjugated matrix `J⁻¹ * Xℝ * J` and Euclidean operator `T_J X`.
    let conjJ : Matrix (Fin k) (Fin k) ℤ → Matrix (Fin k) (Fin k) ℝ :=
      fun X => J⁻¹ * X.map (Int.castRingHom ℝ) * J
    have hconjJ_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℤ, conjJ (X * Y) = conjJ X * conjJ Y := by
      intro X Y
      simp only [conjJ, Matrix.map_mul]
      calc J⁻¹ * (X.map (Int.castRingHom ℝ) * Y.map (Int.castRingHom ℝ)) * J
        _ = J⁻¹ * X.map (Int.castRingHom ℝ) * (1 * Y.map (Int.castRingHom ℝ)) * J := by
            simp only [Matrix.one_mul, Matrix.mul_assoc]
        _ = J⁻¹ * X.map (Int.castRingHom ℝ) * ((J * J⁻¹) * Y.map (Int.castRingHom ℝ)) * J := by
            rw [hJ_inv']
        _ = (J⁻¹ * X.map (Int.castRingHom ℝ) * J) * (J⁻¹ * Y.map (Int.castRingHom ℝ) * J) := by
            simp only [Matrix.mul_assoc]
    have hconjJ_sub : ∀ X Y : Matrix (Fin k) (Fin k) ℤ, conjJ (X - Y) = conjJ X - conjJ Y := by
      intro X Y
      have hsub : (X - Y).map (Int.castRingHom ℝ) =
          X.map (Int.castRingHom ℝ) - Y.map (Int.castRingHom ℝ) := by
        ext i j; simp
      dsimp only [conjJ]
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul]
    -- Build the John lattice `Λ_J := range (J⁻¹ · ℤ^k) ⊆ EuclideanSpace ℝ (Fin k)`.
    let embedZ : (Fin k → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin k) :=
      { toFun := fun z => Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 (fun i => (z i : ℝ)))
        map_add' := fun a b => by
          have : WithLp.toLp 2 (fun i => ((a + b) i : ℝ)) =
              WithLp.toLp 2 (fun i => (a i : ℝ)) + WithLp.toLp 2 (fun i => (b i : ℝ)) := by
            ext i; simp
          rw [this, map_add]
        map_smul' := fun c a => by
          have : WithLp.toLp 2 (fun i => ((c • a) i : ℝ)) =
              c • WithLp.toLp 2 (fun i => (a i : ℝ)) := by
            ext i; simp
          rw [this, map_zsmul]; rfl }
    have hembedZ_inj : Function.Injective embedZ := by
      intro a b hab
      have h1 := congrArg (Matrix.toEuclideanLin J) hab
      change Matrix.toEuclideanLin J (Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 fun i => (a i : ℝ))) =
        Matrix.toEuclideanLin J (Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 fun i => (b i : ℝ))) at h1
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hJ_inv',
        toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h1
      funext i
      have hi : (a i : ℝ) = (b i : ℝ) := congrFun (congrArg WithLp.ofLp h1) i
      exact Int.cast_injective hi
    let Λ_J : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := LinearMap.range embedZ
    have hΛJ_disc : DiscreteTopology Λ_J := by
      have hcont : Continuous (fun x : Λ_J => Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k))) :=
        (Matrix.toEuclideanLin J).continuous_of_finiteDimensional.comp continuous_subtypeVal
      have hrange : ∀ x : Λ_J, ∃ z : Fin k → ℤ,
          Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k)) = WithLp.toLp 2 (fun i => (z i : ℝ)) := by
        rintro ⟨_, ⟨z, rfl⟩⟩
        refine ⟨z, ?_⟩
        change Matrix.toEuclideanLin J (Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 fun i => (z i : ℝ))) = _
        rw [← toEuclideanLin_mul_apply, hJ_inv', toEuclideanLin_one_apply]
      -- Discrete because `‖J x - J y‖ ≥ 1` for distinct `x, y ∈ Λ_J`!
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      obtain ⟨zx, hzx⟩ := hrange x
      let U_open : Set Λ_J := (fun y : Λ_J => Matrix.toEuclideanLin J (y : EuclideanSpace ℝ (Fin k))) ⁻¹'
        Metric.ball (Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k))) 1
      have hopen : IsOpen U_open := Metric.isOpen_ball.preimage hcont
      have heq : ({x} : Set Λ_J) = U_open := by
        ext y
        simp only [Set.mem_singleton_iff, U_open, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
        constructor
        · rintro rfl; simp
        · intro hlt
          obtain ⟨zy, hzy⟩ := hrange y
          have hzeq : zy = zx := by
            funext i
            have hi : |(zy i : ℝ) - (zx i : ℝ)| < 1 := by
              have hle := PiLp.norm_apply_le (Matrix.toEuclideanLin J (y : EuclideanSpace ℝ (Fin k)) -
                Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k))) i
              have hval : (Matrix.toEuclideanLin J (y : EuclideanSpace ℝ (Fin k)) -
                  Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k))) i = (zy i : ℝ) - (zx i : ℝ) := by
                rw [hzy, hzx]; rfl
              rw [hval, Real.norm_eq_abs] at hle
              exact hle.trans_lt hlt
            have hint : |(zy i - zx i : ℤ)| < 1 := by exact_mod_cast hi
            have habs := abs_lt.mp hint
            omega
          have hJeq : Matrix.toEuclideanLin J (y : EuclideanSpace ℝ (Fin k)) =
              Matrix.toEuclideanLin J (x : EuclideanSpace ℝ (Fin k)) := by rw [hzy, hzx, hzeq]
          have hxy := congrArg (Matrix.toEuclideanLin J⁻¹) hJeq
          rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hJ_inv,
            toEuclideanLin_one_apply, toEuclideanLin_one_apply] at hxy
          exact Subtype.ext hxy
      rw [heq]; exact hopen
    have hΛJ_full : latticeSpan Λ_J = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let y := Matrix.toEuclideanLin J x
      have hx : x = ∑ i : Fin k, y.ofLp i • embedZ (Pi.single i 1) := by
        have h1 : y = ∑ i : Fin k, y.ofLp i • WithLp.toLp 2 (fun j : Fin k => ((Pi.single i (1 : ℤ) : Fin k → ℤ) j : ℝ)) := by
          ext j
          have hsum : ∀ (s : Finset (Fin k)) (g : Fin k → EuclideanSpace ℝ (Fin k)),
              (∑ i ∈ s, g i).ofLp j = ∑ i ∈ s, (g i).ofLp j := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [hsum, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_apply, Ne.symm hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have h2 := congrArg (Matrix.toEuclideanLin J⁻¹) h1
        change Matrix.toEuclideanLin J⁻¹ (Matrix.toEuclideanLin J x) = _ at h2
        rw [← toEuclideanLin_mul_apply, hJ_inv, toEuclideanLin_one_apply, map_sum] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
      rw [hx]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, rfl⟩)
    -- `embedZ` equivariance: `toEuclideanLin (conjJ X) (embedZ z) = embedZ (X *ᵥ z)`.
    have hembedZ_equiv : ∀ (X : Matrix (Fin k) (Fin k) ℤ) (z : Fin k → ℤ),
        Matrix.toEuclideanLin (conjJ X) (embedZ z) = embedZ (X.mulVec z) := by
      intro X z
      change Matrix.toEuclideanLin (J⁻¹ * X.map (Int.castRingHom ℝ) * J)
        (Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 fun i => (z i : ℝ))) =
        Matrix.toEuclideanLin J⁻¹ (WithLp.toLp 2 fun i => ((X.mulVec z) i : ℝ))
      rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, hJ_inv', Matrix.mul_one,
        toEuclideanLin_mul_apply]
      congr 1
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast,
        Int.cast_sum, Int.cast_mul]
    -- Mod-2 residue map `res : Λ_J →ₗ[ℤ] (Fin k → ZMod 2)` via `embedZ`.
    let eΛ : (Fin k → ℤ) ≃ₗ[ℤ] Λ_J := LinearEquiv.ofInjective embedZ hembedZ_inj
    let res : Λ_J → (Fin k → ZMod 2) := fun x i => (eΛ.symm x i : ZMod 2)
    have hres_embed : ∀ z : Fin k → ℤ, res ⟨embedZ z, ⟨z, rfl⟩⟩ = fun i => (z i : ZMod 2) := by
      intro z; funext i; dsimp [res]
      have : eΛ.symm ⟨embedZ z, ⟨z, rfl⟩⟩ = z := eΛ.symm_apply_apply z
      rw [this]
    have hres_add : ∀ x y : Λ_J, res (x + y) = res x + res y := by
      intro x y; funext i; dsimp [res]; rw [map_add]; simp
    have hres_sub : ∀ x y : Λ_J, res (x - y) = res x - res y := by
      intro x y; funext i; dsimp [res]; rw [map_sub]; simp
    have hres_zero : res 0 = 0 := by funext i; dsimp [res]; rw [map_zero]; simp
    have hres_two_zero : ∀ x : Λ_J, res (2 • x) = 0 := by
      intro x; funext i; dsimp [res]; rw [map_nsmul]; simp only [Pi.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul]
    have hres_equiv : ∀ (X : Matrix (Fin k) (Fin k) ℤ) (x : Λ_J),
        ∃ hx' : Matrix.toEuclideanLin (conjJ X) (x : EuclideanSpace ℝ (Fin k)) ∈ Λ_J,
          res ⟨_, hx'⟩ = (X.map (Int.castRingHom (ZMod 2))).mulVec (res x) := by
      intro X x
      let z := eΛ.symm x
      have hx_eq : (x : EuclideanSpace ℝ (Fin k)) = embedZ z := congrArg Subtype.val (eΛ.apply_symm_apply x).symm
      have hmem : Matrix.toEuclideanLin (conjJ X) (x : EuclideanSpace ℝ (Fin k)) ∈ Λ_J := by
        rw [hx_eq, hembedZ_equiv]; exact ⟨X.mulVec z, rfl⟩
      refine ⟨hmem, ?_⟩
      have hval_eq : Matrix.toEuclideanLin (conjJ X) (x : EuclideanSpace ℝ (Fin k)) = embedZ (X.mulVec z) := by
        rw [hx_eq, hembedZ_equiv]
      have hsub_eq : (⟨Matrix.toEuclideanLin (conjJ X) (x : EuclideanSpace ℝ (Fin k)), hmem⟩ : Λ_J) =
          ⟨embedZ (X.mulVec z), ⟨X.mulVec z, rfl⟩⟩ := Subtype.ext hval_eq
      rw [hsub_eq, hres_embed]
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul, res, z]
    -- Step 2: Binary composition series `F` for short returns (`|v| ≤ d^2`) on `Fin k → ZMod 2`!
    let T_init : {v : List A // v.length ≤ d ^ 2} → Module.End (ZMod 2) (Fin k → ZMod 2) :=
      fun v => (ret₂ v.1).mulVecLin
    obtain ⟨F⟩ := exists_invariantSimpleFlag T_init
    -- Every `ret₂ w` (for ANY word `w : List A`) lies in the `ZMod 2`-span of `{ret₂ v | |v| ≤ d^2}`,
    -- so EVERY `F.sub i` is invariant under `ret₂ w` for ALL `w : List A`!
    let M₂ : A → Matrix (Fin N) (Fin N) (ZMod 2) := fun a => (Mℤ a).map (Int.castRingHom (ZMod 2))
    let P₂ : Matrix (Fin N) (Fin k) (ZMod 2) := Pℤ.map (Int.castRingHom (ZMod 2))
    let Q₂ : Matrix (Fin k) (Fin N) (ZMod 2) := Qℤ.map (Int.castRingHom (ZMod 2))
    have hret₂_eq : ∀ w : List A, ret₂ w = Q₂ * matrixWord M₂ w * P₂ := by
      intro w
      have hmw : (matrixWord Mℤ w).map (Int.castRingHom (ZMod 2)) = matrixWord M₂ w := by
        induction w with
        | nil =>
          simp only [matrixWord_nil]
          exact Matrix.map_one (Int.castRingHom (ZMod 2)) (map_zero _) (map_one _)
        | cons a w ih =>
          rw [matrixWord_cons, matrixWord_cons, Matrix.map_mul, ih]
      simp only [ret₂, retℤ, Matrix.map_mul, hmw, Q₂, P₂]
    have hF_inv_all : ∀ (w : List A) (i : Fin (F.len + 1)) (x : Fin k → ZMod 2),
        x ∈ F.sub i → (ret₂ w).mulVecLin x ∈ F.sub i := by
      intro w i x hx
      let actM : A → Module.End (ZMod 2) (Matrix (Fin N) (Fin N) (ZMod 2)) :=
        fun a => LinearMap.mulLeft (ZMod 2) (M₂ a)
      have hact_w : ∀ u : List A, (u.map actM).prod 1 = matrixWord M₂ u := by
        intro u
        induction u with
        | nil => simp [matrixWord]
        | cons a u ih =>
          rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, matrixWord_cons]
          rfl
      have hspan := orbit_span_stabilizes actM (1 : Matrix (Fin N) (Fin N) (ZMod 2)) w
      rw [hact_w w] at hspan
      have hdimM : Module.finrank (ZMod 2) (Matrix (Fin N) (Fin N) (ZMod 2)) ≤ d ^ 2 := by
        simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
        nlinarith [hN_le]
      -- Linear map `X ↦ (Q₂ * X * P₂).mulVec x` maps `{matrixWord M₂ u | u.length ≤ d^2}` into `F.sub i`!
      let evalX : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
        { toFun := fun X => (Q₂ * X * P₂).mulVec x
          map_add' := fun X Y => by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
          map_smul' := fun c X => by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, RingHom.id_apply] }
      have hmem_eval : evalX (matrixWord M₂ w) ∈ F.sub i := by
        refine Submodule.span_induction (p := fun X _ => evalX X ∈ F.sub i) ?_ ?_ ?_ ?_ hspan
        · rintro _ ⟨u, hu, rfl⟩
          rw [hact_w u]
          have hle : u.length ≤ d ^ 2 := hu.trans hdimM
          change (Q₂ * matrixWord M₂ u * P₂).mulVec x ∈ F.sub i
          rw [← hret₂_eq u]
          exact F.inv i ⟨u, hle⟩ x hx
        · rw [map_zero]; exact (F.sub i).zero_mem
        · intro X Y _ _ hX hY; rw [map_add]; exact (F.sub i).add_mem hX hY
        · intro c X _ hX; rw [map_smul]; exact (F.sub i).smul_mem c hX
      rw [hret₂_eq w]
      exact hmem_eval
    have hF_inv_prod : ∀ (ws : List (List A)) (i : Fin (F.len + 1)) (x : Fin k → ZMod 2),
        x ∈ F.sub i → (prodReturns ret₂ ws).mulVecLin x ∈ F.sub i := by
      intro ws
      induction ws with
      | nil => intro i x hx; simpa [prodReturns] using hx
      | cons v vs ih =>
        intro i x hx
        rw [prodReturns, List.map_cons, List.prod_cons, Matrix.mulVecLin_mul, LinearMap.comp_apply]
        exact hF_inv_all v i _ (ih i x hx)
    -- Quotient space `V_i` and quotient map `q_i` for each factor `i : Fin F.len`.
    let Vq (i : Fin F.len) := F.sub i.succ ⧸ (F.sub i.castSucc).comap (F.sub i.succ).subtype
    let q_end (i : Fin F.len) (ws : List (List A)) : Module.End (ZMod 2) (Vq i) :=
      flagQuotEnd (F.mono i).le (prodReturns ret₂ ws).mulVecLin
        (hF_inv_prod ws i.castSucc) (hF_inv_prod ws i.succ)
    have hq_end_mul : ∀ (i : Fin F.len) (ws₁ ws₂ : List (List A)),
        q_end i (ws₁ ++ ws₂) = q_end i ws₁ * q_end i ws₂ := by
      intro i ws₁ ws₂
      apply LinearMap.ext; intro y
      induction y using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (⟨(prodReturns ret₂ (ws₁ ++ ws₂)).mulVec x.1, _⟩ : F.sub i.succ) =
          Submodule.Quotient.mk (⟨(prodReturns ret₂ ws₁).mulVec ((prodReturns ret₂ ws₂).mulVec x.1), _⟩ : F.sub i.succ)
        congr 1; apply Subtype.ext
        simp only [prodReturns, List.map_append, List.prod_append, Matrix.mulVec_mulVec]
    have hq_end_nil : ∀ (i : Fin F.len), q_end i [] = 1 := by
      intro i; apply LinearMap.ext; intro y
      induction y using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (⟨(1 : Matrix (Fin k) (Fin k) (ZMod 2)).mulVec x.1, _⟩ : F.sub i.succ) =
          Submodule.Quotient.mk x
        congr 1; apply Subtype.ext; simp
    -- Define `s_i` = minimum rank of `q_end i ws` over products `ws` of initial short returns (`|v| ≤ d^2`).
    let initRetSet : Set (List (List A)) := {ws : List (List A) | ∀ v ∈ ws, v.length ≤ d ^ 2}
    let s_fac (i : Fin F.len) : ℕ :=
      sInf {r : ℕ | ∃ ws ∈ initRetSet, Module.finrank (ZMod 2) (LinearMap.range (q_end i ws)) = r}
    have hs_fac_mem : ∀ i : Fin F.len, ∃ ws ∈ initRetSet,
        Module.finrank (ZMod 2) (LinearMap.range (q_end i ws)) = s_fac i := fun i =>
      Nat.sInf_mem (⟨_, [], fun _ hv => absurd hv (List.not_mem_nil), rfl⟩ :
        {r : ℕ | ∃ ws ∈ initRetSet, Module.finrank (ZMod 2) (LinearMap.range (q_end i ws)) = r}.Nonempty)
    have hs_fac_le : ∀ (i : Fin F.len) (ws : List (List A)), ws ∈ initRetSet →
        s_fac i ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i ws)) := fun i ws hws =>
      Nat.sInf_le ⟨ws, hws, rfl⟩
    -- Prove `∑ i, s_fac i = s`!
    have hsum_sfac_eq_s : ∑ i : Fin F.len, s_fac i = s := by
      apply le_antisymm
      · -- `∑ s_fac i ≤ s`: from `short_returns_attain_rank_le`!
        obtain ⟨w₀, hw₀⟩ := minRank_mem M
        obtain ⟨ws₀, hws₀_rank⟩ := short_returns_attain_rank_le M hfin h P Q hPQ hrank w₀ hw₀.le
        let ws : List (List A) := ws₀.map Subtype.val
        have hws_init : ws ∈ initRetSet := by
          intro v hv; rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
        have hprod_fin : (Set.range fun n : ℕ => (prodReturns retℤ ws) ^ n).Finite := by
          have hsub : (Set.range fun n : ℕ => (prodReturns retℤ ws) ^ n) ⊆ Sℤ := by
            rintro _ ⟨n, rfl⟩
            dsimp only
            induction n with
            | zero => exact Or.inl rfl
            | succ n ih => rw [pow_succ']; exact hSℤ_mul _ (hprod_mem_Sℤ ws) _ ih
          exact hSℤ_fin.subset hsub
        have hsrank_eq : stableRank (prodReturns ret₂ ws) = stableRank (prodReturns retℚ ws) := by
          have h1 := stableRank_mod_two_eq (prodReturns retℤ ws) hprod_fin
          rw [prodReturns_map_ringHom, prodReturns_map_ringHom] at h1
          have h2 : prodReturns (fun v => (retℤ v).map (Int.castRingHom ℚ)) ws = prodReturns retℚ ws := by
            simp only [prodReturns]; congr 1; exact List.map_congr_left fun v _ => hret_q v
          rw [h2] at h1; exact h1
        have hflag := stableRankEnd_flag_sum F (prodReturns ret₂ ws).mulVecLin (hF_inv_prod ws)
        rw [stableRankEnd_mulVecLin, hsrank_eq] at hflag
        have hle_each : ∀ i : Fin F.len, s_fac i ≤ stableRankEnd (q_end i ws) := by
          intro i
          let m_i := Module.finrank (ZMod 2) (Vq i)
          have hpow_q : (q_end i ws) ^ m_i = q_end i (List.replicate m_i ws).flatten := by
            have hgen : ∀ t : ℕ, (q_end i ws) ^ t = q_end i (List.replicate t ws).flatten := by
              intro t
              induction t with
              | zero => simp [hq_end_nil]
              | succ t ih =>
                calc (q_end i ws) ^ (t + 1) = q_end i ws * (q_end i ws) ^ t := pow_succ' _ _
                  _ = q_end i ws * q_end i (List.replicate t ws).flatten := by rw [ih]
                  _ = q_end i (ws ++ (List.replicate t ws).flatten) := (hq_end_mul i ws _).symm
                  _ = q_end i (List.replicate (t + 1) ws).flatten := by rw [List.replicate_succ, List.flatten_cons]
            exact hgen m_i
          have hrep_init : (List.replicate m_i ws).flatten ∈ initRetSet := by
            intro v hv
            rw [List.mem_flatten] at hv
            rcases hv with ⟨l, hl, hvl⟩
            rw [List.mem_replicate] at hl
            exact hws_init v (hl.2 ▸ hvl)
          unfold stableRankEnd
          rw [hpow_q]
          exact hs_fac_le i _ hrep_init
        have hprod_eq : prodReturns retℚ ws = matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat M P Q v.1) ws₀ := by
          simp only [prodReturns, ws, matrixWord, List.map_map]; rfl
        have hsrank_le_s : stableRank (prodReturns retℚ ws) ≤ s := by
          unfold stableRank
          have hpow_split : ∀ (X : Matrix (Fin k) (Fin k) ℚ) (m : ℕ), 1 ≤ m → X ^ m = X * X ^ (m - 1) := by
            intro X m hm; cases m with
            | zero => omega
            | succ m => simp [pow_succ']
          calc ((prodReturns retℚ ws) ^ k).rank
            _ ≤ (prodReturns retℚ ws).rank := by
                rw [hpow_split _ k hk1]
                exact Matrix.rank_mul_le_left _ _
            _ ≤ s := by rw [hprod_eq]; exact hws₀_rank
        calc ∑ i : Fin F.len, s_fac i
          _ ≤ ∑ i : Fin F.len, stableRankEnd (q_end i ws) := Finset.sum_le_sum fun i _ => hle_each i
          _ = stableRank (prodReturns retℚ ws) := hflag.symm
          _ ≤ s := hsrank_le_s
      · -- `s ≤ ∑ s_fac i`: concatenate factor minimizers and take `k`-th power!
        choose ws_f hws_f_init hws_f_rank using hs_fac_mem
        let ws_cat : List (List A) := (List.finRange F.len).flatMap ws_f
        have hcat_fin : (Set.range fun n : ℕ => (prodReturns retℤ ws_cat) ^ n).Finite := by
          have hsub : (Set.range fun n : ℕ => (prodReturns retℤ ws_cat) ^ n) ⊆ Sℤ := by
            rintro _ ⟨n, rfl⟩
            dsimp only
            induction n with
            | zero => exact Or.inl rfl
            | succ n ih => rw [pow_succ']; exact hSℤ_mul _ (hprod_mem_Sℤ ws_cat) _ ih
          exact hSℤ_fin.subset hsub
        have hsrank_eq : stableRank (prodReturns ret₂ ws_cat) = stableRank (prodReturns retℚ ws_cat) := by
          have h1 := stableRank_mod_two_eq (prodReturns retℤ ws_cat) hcat_fin
          rw [prodReturns_map_ringHom, prodReturns_map_ringHom] at h1
          have h2 : prodReturns (fun v => (retℤ v).map (Int.castRingHom ℚ)) ws_cat = prodReturns retℚ ws_cat := by
            simp only [prodReturns]; congr 1; exact List.map_congr_left fun v _ => hret_q v
          rw [h2] at h1; exact h1
        have hflag := stableRankEnd_flag_sum F (prodReturns ret₂ ws_cat).mulVecLin (hF_inv_prod ws_cat)
        rw [stableRankEnd_mulVecLin, hsrank_eq] at hflag
        have hle_each : ∀ i : Fin F.len, stableRankEnd (q_end i ws_cat) ≤ s_fac i := by
          intro i
          have hsplit : ∃ l₁ l₂ : List (List A), ws_cat = l₁ ++ ws_f i ++ l₂ := by
            have hmem : i ∈ List.finRange F.len := List.mem_finRange i
            rcases List.append_of_mem hmem with ⟨a, b, hab⟩
            refine ⟨a.flatMap ws_f, b.flatMap ws_f, ?_⟩
            simp only [ws_cat, hab, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          rcases hsplit with ⟨l₁, l₂, hl⟩
          calc stableRankEnd (q_end i ws_cat)
            _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i ws_cat)) := stableRankEnd_le_rank _
            _ = Module.finrank (ZMod 2) (LinearMap.range (q_end i l₁ ∘ₗ (q_end i (ws_f i) ∘ₗ q_end i l₂))) := by
                rw [hl, hq_end_mul, hq_end_mul]; rfl
            _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i (ws_f i) ∘ₗ q_end i l₂)) := by
                rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
            _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i (ws_f i))) :=
                Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
            _ = s_fac i := hws_f_rank i
        have hs_le_cat : s ≤ stableRank (prodReturns retℚ ws_cat) := by
          let ws_pow := (List.replicate k ws_cat).flatten
          have hpow : prodReturns retℚ ws_pow = (prodReturns retℚ ws_cat) ^ k := by
            have hgen : ∀ m : ℕ, prodReturns retℚ (List.replicate m ws_cat).flatten = (prodReturns retℚ ws_cat) ^ m := by
              intro m; induction m with
              | zero => simp [prodReturns]
              | succ m ih =>
                rw [List.replicate_succ, List.flatten_cons, prodReturns, List.map_append, List.prod_append, pow_succ']
                exact congrArg ((prodReturns retℚ ws_cat) * ·) ih
            exact hgen k
          have h1 := minRank_le M (liftReturnWords h ws_pow)
          rw [matrixWord_liftReturnWords_eq M h P Q hPQ ws_pow, rank_sandwich_eq hP_rank hQ_rank, hpow] at h1
          exact h1
        calc s ≤ stableRank (prodReturns retℚ ws_cat) := hs_le_cat
          _ = ∑ i : Fin F.len, stableRankEnd (q_end i ws_cat) := hflag
          _ ≤ ∑ i : Fin F.len, s_fac i := Finset.sum_le_sum fun i _ => hle_each i
    -- Step 3: For each composition factor `i : Fin F.len`, build a product `G_i` of `≤ m_i - s_fac i`
    -- short returns (`|v| ≤ D`) such that `rank (q_end i G_i) ≤ s_fac i`!
    have hfactor_kill : ∀ i : Fin F.len, ∃ ws_i : List (List A),
        ws_i.length ≤ Module.finrank (ZMod 2) (Vq i) - s_fac i ∧
        (∀ v ∈ ws_i, v.length ≤ D) ∧
        Module.finrank (ZMod 2) (LinearMap.range (q_end i ws_i)) ≤ s_fac i := by
      intro i
      let m := Module.finrank (ZMod 2) (Vq i)
      have hm_pos : 1 ≤ m := by
        have hlt := F.mono i
        have hne : (F.sub i.castSucc).comap (F.sub i.succ).subtype ≠ ⊤ := by
          intro htop
          have hle : F.sub i.succ ≤ F.sub i.castSucc := fun x hx => by
            have : (⟨x, hx⟩ : F.sub i.succ) ∈ (⊤ : Submodule (ZMod 2) (F.sub i.succ)) := trivial
            rw [← htop] at this; exact this
          exact (not_le_of_gt hlt) hle
        have : Nontrivial (Vq i) := Submodule.Quotient.nontrivial_iff.mpr hne
        exact Module.finrank_pos
      have hm_le_k : m ≤ k := by
        have hsum := finrank_flag_sum F
        rw [Module.finrank_fin_fun] at hsum
        have hle : Module.finrank (ZMod 2) (Vq i) ≤
            ∑ j : Fin F.len, Module.finrank (ZMod 2) (Vq j) :=
          Finset.single_le_sum (f := fun j : Fin F.len => Module.finrank (ZMod 2) (Vq j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact hle.trans hsum.le
      by_cases hfull_i : m ≤ s_fac i
      · refine ⟨[], Nat.zero_le _, fun _ hv => absurd hv (List.not_mem_nil), ?_⟩
        rw [hq_end_nil]
        exact (Submodule.finrank_le _).trans hfull_i
      · push Not at hfull_i
        -- `s_fac i < m`: there exists an initial short return `v_a` (`|v_a| ≤ d^2`) singular on `Vq i`!
        obtain ⟨ws_min_i, hws_min_init, hws_min_rank⟩ := hs_fac_mem i
        have hws_min_ne : ws_min_i ≠ [] := by
          intro hnil; rw [hnil, hq_end_nil] at hws_min_rank
          have : LinearMap.range (1 : Module.End (ZMod 2) (Vq i)) = ⊤ := by
            ext y; exact ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
          rw [this, finrank_top] at hws_min_rank
          omega
        have hex_sing_i : ∃ v_a : List A, v_a.length ≤ d ^ 2 ∧
            Module.finrank (ZMod 2) (LinearMap.range (q_end i [v_a])) < m := by
          by_contra hall
          push Not at hall
          have hbij_gen : ∀ l : List (List A), (∀ v ∈ l, v.length ≤ d ^ 2) →
              Function.Bijective (q_end i l) := by
            intro l
            induction l with
            | nil => intro _; rw [hq_end_nil]; exact Function.bijective_id
            | cons v vs ih =>
              intro hl
              have hv_ge : m ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i [v])) :=
                hall v (hl v (List.mem_cons_self ..))
              have hv_top : LinearMap.range (q_end i [v]) = ⊤ :=
                Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hv_ge)
              have hv_surj : Function.Surjective (q_end i [v]) := LinearMap.range_eq_top.mp hv_top
              have hv_bij : Function.Bijective (q_end i [v]) :=
                ⟨LinearMap.injective_iff_surjective.mpr hv_surj, hv_surj⟩
              have hcons : v :: vs = [v] ++ vs := rfl
              rw [hcons, hq_end_mul]
              exact hv_bij.comp (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
          have hbij := hbij_gen ws_min_i hws_min_init
          have htop : LinearMap.range (q_end i ws_min_i) = ⊤ := LinearMap.range_eq_top.mpr hbij.2
          rw [htop, finrank_top] at hws_min_rank
          omega
        rcases hex_sing_i with ⟨v_a, hva_len, hva_sing⟩
        -- Take positive idempotent power `E = (retℤ v_a) ^ ω` in `Sℤ`!
        let aℤ := retℤ v_a
        have ha_fin : (Set.range fun n : ℕ => aℤ ^ n).Finite := by
          have hsub : (Set.range fun n : ℕ => aℤ ^ n) ⊆ Sℤ := by
            rintro _ ⟨n, rfl⟩
            dsimp only
            induction n with
            | zero => exact Or.inl rfl
            | succ n ih => rw [pow_succ']; exact hSℤ_mul _ (Or.inr ⟨v_a, rfl⟩) _ ih
          exact hSℤ_fin.subset hsub
        have hex_idem_a : ∃ ω : ℕ, 0 < ω ∧ aℤ ^ ω * aℤ ^ ω = aℤ ^ ω := by
          let Sℚ : Set (Matrix (Fin k) (Fin k) ℚ) := (fun X => X.map (Int.castRingHom ℚ)) '' Sℤ
          have hSℚ_fin : Sℚ.Finite := hSℤ_fin.image _
          have hSℚ_mul : ∀ A ∈ Sℚ, ∀ B ∈ Sℚ, A * B ∈ Sℚ := by
            rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
            exact ⟨A * B, hSℤ_mul A hA B hB, Matrix.map_mul⟩
          have haℚ_mem : aℤ.map (Int.castRingHom ℚ) ∈ Sℚ := ⟨aℤ, Or.inr ⟨v_a, rfl⟩, rfl⟩
          obtain ⟨ω, hω_pos, _, hω_idem⟩ := exists_idempotent_power_of_finite hSℚ_fin hSℚ_mul haℚ_mem
          refine ⟨ω, hω_pos, ?_⟩
          have hpow_map : ∀ t : ℕ, (aℤ ^ t).map (Int.castRingHom ℚ) = (aℤ.map (Int.castRingHom ℚ)) ^ t := by
            intro t; induction t with
            | zero => exact Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)
            | succ t ih => rw [pow_succ', pow_succ', Matrix.map_mul, ih]
          apply Matrix.ext; intro r1 c1
          apply Int.cast_injective (α := ℚ)
          have hEq : (aℤ ^ ω * aℤ ^ ω).map (Int.castRingHom ℚ) = (aℤ ^ ω).map (Int.castRingHom ℚ) := by
            rw [Matrix.map_mul, hpow_map, hω_idem]
          exact congrFun (congrFun hEq r1) c1
        obtain ⟨ω, hω_pos, hE_idem⟩ := hex_idem_a
        let Eℤ : Matrix (Fin k) (Fin k) ℤ := aℤ ^ ω
        let Fℤ : Matrix (Fin k) (Fin k) ℤ := 1 - Eℤ
        have hE_mem : Eℤ ∈ Sℤ := by
          have hgen : ∀ t : ℕ, aℤ ^ t ∈ Sℤ := by
            intro t; induction t with
            | zero => exact Or.inl rfl
            | succ t ih => rw [pow_succ']; exact hSℤ_mul _ (Or.inr ⟨v_a, rfl⟩) _ ih
          exact hgen ω
        -- `Eℤ` has rank `≥ k - Δ` over `ℝ` (hence `Fℤ` has rank `≤ Δ` over `ℝ`).
        have ha_srank : k - Δ ≤ stableRank (retℚ v_a) := by
          have h1 := hlow [v_a] (by simp; omega) (by intro v hv; simp at hv; subst hv; exact hva_len.trans hd2_le_D)
          simpa [prodReturns] using h1
        have hF_rank_ℝ : (Fℤ.map (Int.castRingHom ℝ)).rank ≤ Δ := by
          -- First `Eℚ.rank = stableRank (retℚ v_a) ≥ k - Δ`.
          let Eℚ := Eℤ.map (Int.castRingHom ℚ)
          let aℚ := retℚ v_a
          have hEℚ_eq : Eℚ = aℚ ^ ω := by
            have hgen : ∀ t, (aℤ ^ t).map (Int.castRingHom ℚ) = aℚ ^ t := by
              intro t; induction t with
              | zero => exact Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)
              | succ t ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih, hret_q]
            exact hgen ω
          have hEℚ_idem : Eℚ * Eℚ = Eℚ := by
            rw [← Matrix.map_mul]; exact congrArg (Matrix.map · (Int.castRingHom ℚ)) hE_idem
          have hEℚ_rank_ge : k - Δ ≤ Eℚ.rank := by
            -- Since `Eℚ = aℚ ^ ω` is idempotent, `Eℚ = (aℚ ^ ω) ^ k = aℚ ^ (ω * k)` has range `≤ range (aℚ ^ k)`,
            -- and conversely `range (aℚ ^ k) = range (aℚ ^ (ω * k))` by `range_pow_stabilizes`!
            have hEpow : Eℚ ^ k = Eℚ := by
              have hgen : ∀ t, 1 ≤ t → Eℚ ^ t = Eℚ := by
                intro t ht; induction t with
                | zero => omega
                | succ t ih =>
                  cases t with
                  | zero => simp
                  | succ t => rw [pow_succ, ih (by omega), hEℚ_idem]
              exact hgen k hk1
            have hle_stab : stableRank aℚ ≤ Eℚ.rank := by
              -- `aℚ ^ (ω * k) = Eℚ ^ k = Eℚ`, and `range (aℚ ^ (ω * k)) = range (aℚ ^ k)` since `ω * k ≥ k`!
              have hstab_all : ∀ t : ℕ, LinearMap.range (aℚ.mulVecLin ^ (k + t)) =
                  LinearMap.range (aℚ.mulVecLin ^ k) := by
                intro t
                induction t with
                | zero => simp
                | succ t ih =>
                  have h1 : LinearMap.range (aℚ.mulVecLin ^ (k + 1)) = LinearMap.range (aℚ.mulVecLin ^ k) := by
                    simpa [Module.finrank_fin_fun] using range_pow_stabilizes aℚ.mulVecLin
                  have hmap : ∀ j, LinearMap.range (aℚ.mulVecLin ^ (j + 1)) =
                      Submodule.map aℚ.mulVecLin (LinearMap.range (aℚ.mulVecLin ^ j)) := by
                    intro j; ext y
                    simp only [LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
                    constructor
                    · rintro ⟨z, rfl⟩; exact ⟨(aℚ.mulVecLin ^ j) z, ⟨z, rfl⟩, rfl⟩
                    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
                  rw [show k + (t + 1) = (k + t) + 1 by omega, hmap, ih, ← hmap k, h1]
              have hpow_lin : ∀ t, aℚ.mulVecLin ^ t = (aℚ ^ t).mulVecLin := by
                intro t; induction t with
                | zero => ext x j; simp
                | succ t ih => rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]; rfl
              have hge_k : k ≤ ω * k := Nat.le_mul_of_pos_left k hω_pos
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge_k
              have hEq_pow : aℚ ^ (ω * k) = Eℚ := by rw [pow_mul, ← hEℚ_eq, hEpow]
              have hrange_eq : LinearMap.range Eℚ.mulVecLin = LinearMap.range (aℚ ^ k).mulVecLin := by
                rw [← hEq_pow, ← hpow_lin, ht, hstab_all t, hpow_lin]
              unfold stableRank
              rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrange_eq]
            exact ha_srank.trans hle_stab
          have hFℚ_rank : (Fℤ.map (Int.castRingHom ℚ)).rank ≤ Δ := by
            have hFℚ_eq : Fℤ.map (Int.castRingHom ℚ) = 1 - Eℚ := by
              ext r c; by_cases hrc : r = c <;> simp [Fℤ, Eℚ, hrc]
            have hker : LinearMap.range Eℚ.mulVecLin ≤ LinearMap.ker (1 - Eℚ).mulVecLin := by
              rintro _ ⟨x, rfl⟩
              change (1 - Eℚ) *ᵥ (Eℚ *ᵥ x) = 0
              rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hEℚ_idem, sub_self, Matrix.zero_mulVec]
            have hadd := LinearMap.finrank_range_add_finrank_ker (1 - Eℚ).mulVecLin
            rw [Module.finrank_fin_fun] at hadd
            have hker_ge : k - Δ ≤ Module.finrank ℚ (LinearMap.ker (1 - Eℚ).mulVecLin) :=
              (by rw [← Matrix.finrank_range_mulVecLin] at hEℚ_rank_ge; exact hEℚ_rank_ge.trans (Submodule.finrank_mono hker))
            rw [hFℚ_eq]
            rw [← Matrix.finrank_range_mulVecLin]
            omega
          have hmap_R : Fℤ.map (Int.castRingHom ℝ) = (Fℤ.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) := by
            ext r c; simp
          rw [hmap_R, rank_map_field]
          exact hFℚ_rank
        -- `q_F := 1 - (q_end i [v_a]) ^ ω ≠ 0` on `Vq i`!
        let E₂ : Matrix (Fin k) (Fin k) (ZMod 2) := Eℤ.map (Int.castRingHom (ZMod 2))
        let F₂ : Matrix (Fin k) (Fin k) (ZMod 2) := Fℤ.map (Int.castRingHom (ZMod 2))
        have hF₂_eq : F₂ = 1 - E₂ := by
          ext r c; by_cases hrc : r = c <;> simp [F₂, Fℤ, E₂, hrc]
        have hF_inv_E₂ : ∀ j : Fin (F.len + 1), ∀ x ∈ F.sub j, E₂.mulVecLin x ∈ F.sub j := by
          have hE₂_pow : E₂ = prodReturns ret₂ (List.replicate ω v_a) := by
            have hgen : ∀ t, (aℤ ^ t).map (Int.castRingHom (ZMod 2)) = prodReturns ret₂ (List.replicate t v_a) := by
              intro t; induction t with
              | zero =>
                simp only [pow_zero, List.replicate_zero, prodReturns, List.map_nil, List.prod_nil]
                exact Matrix.map_one (Int.castRingHom (ZMod 2)) (map_zero _) (map_one _)
              | succ t ih =>
                rw [pow_succ', List.replicate_succ, prodReturns, List.map_cons, List.prod_cons,
                  Matrix.map_mul, ih]; rfl
            exact hgen ω
          rw [hE₂_pow]; exact hF_inv_prod (List.replicate ω v_a)
        have hF_inv_F₂ : ∀ j : Fin (F.len + 1), ∀ x ∈ F.sub j, F₂.mulVecLin x ∈ F.sub j := by
          intro j x hx
          change (F₂ *ᵥ x) ∈ F.sub j
          rw [hF₂_eq, Matrix.sub_mulVec, Matrix.one_mulVec]
          exact (F.sub j).sub_mem hx (hF_inv_E₂ j x hx)
        let q_F : Module.End (ZMod 2) (Vq i) :=
          flagQuotEnd (F.mono i).le F₂.mulVecLin (hF_inv_F₂ i.castSucc) (hF_inv_F₂ i.succ)
        have hq_F_ne : q_F ≠ 0 := by
          intro hq0
          -- If `q_F = 0`, then `q_end i [v_a] ^ ω = 1`, contradicting `rank (q_end i [v_a]) < m`!
          have hqE_one : (q_end i [v_a]) ^ ω = 1 := by
            have hE₂_pow : E₂ = prodReturns ret₂ (List.replicate ω v_a) := by
              have hgen : ∀ t, (aℤ ^ t).map (Int.castRingHom (ZMod 2)) = prodReturns ret₂ (List.replicate t v_a) := by
                intro t; induction t with
                | zero =>
                  simp only [pow_zero, List.replicate_zero, prodReturns, List.map_nil, List.prod_nil]
                  exact Matrix.map_one (Int.castRingHom (ZMod 2)) (map_zero _) (map_one _)
                | succ t ih =>
                  rw [pow_succ', List.replicate_succ, prodReturns, List.map_cons, List.prod_cons,
                    Matrix.map_mul, ih]; rfl
              exact hgen ω
            have hpow_q : (q_end i [v_a]) ^ ω = q_end i (List.replicate ω v_a) := by
              have hgen : ∀ t, (q_end i [v_a]) ^ t = q_end i (List.replicate t v_a) := by
                intro t; induction t with
                | zero => simp [hq_end_nil]
                | succ t ih =>
                  calc (q_end i [v_a]) ^ (t + 1) = q_end i [v_a] * (q_end i [v_a]) ^ t := pow_succ' _ _
                    _ = q_end i [v_a] * q_end i (List.replicate t v_a) := by rw [ih]
                    _ = q_end i ([v_a] ++ List.replicate t v_a) := (hq_end_mul i [v_a] _).symm
                    _ = q_end i (List.replicate (t + 1) v_a) := by rw [List.replicate_succ]; rfl
              exact hgen ω
            rw [hpow_q]
            apply LinearMap.ext; intro y
            induction y using Submodule.Quotient.induction_on with
            | _ x =>
              have h0 := LinearMap.congr_fun hq0 (Submodule.Quotient.mk x)
              have hx_sub : F₂.mulVec x.1 ∈ F.sub i.castSucc :=
                (Submodule.Quotient.mk_eq_zero ((F.sub i.castSucc).comap (F.sub i.succ).subtype)).mp h0
              have hx_eq : x.1 - (prodReturns ret₂ (List.replicate ω v_a)).mulVec x.1 ∈ F.sub i.castSucc := by
                rw [← hE₂_pow]
                simpa [hF₂_eq, Matrix.sub_mulVec, Matrix.one_mulVec] using hx_sub
              symm
              rw [← sub_eq_zero]
              change Submodule.Quotient.mk (⟨x.1 - (prodReturns ret₂ (List.replicate ω v_a)).mulVec x.1, _⟩ : F.sub i.succ) = 0
              exact (Submodule.Quotient.mk_eq_zero ((F.sub i.castSucc).comap (F.sub i.succ).subtype)).mpr hx_eq
          -- From `(q_end i [v_a]) ^ ω = 1` with `ω ≥ 1`, `q_end i [v_a]` is surjective, contradicting `hva_sing`!
          have hsurj : Function.Surjective (q_end i [v_a]) := by
            intro y
            have hpow_split : (q_end i [v_a]) ^ ω = q_end i [v_a] * (q_end i [v_a]) ^ (ω - 1) := by
              have hgen : ∀ n : ℕ, 0 < n → (q_end i [v_a]) ^ n = q_end i [v_a] * (q_end i [v_a]) ^ (n - 1) := by
                intro n hn; cases n with | zero => omega | succ n => simp [pow_succ']
              exact hgen ω hω_pos
            refine ⟨((q_end i [v_a]) ^ (ω - 1)) y, ?_⟩
            rw [hpow_split] at hqE_one
            exact LinearMap.congr_fun hqE_one y
          have htop : LinearMap.range (q_end i [v_a]) = ⊤ := LinearMap.range_eq_top.mpr hsurj
          rw [htop, finrank_top] at hva_sing
          exact lt_irrefl _ hva_sing
        -- Step 3a: First lattice cut on `Λ_J` for the factor `V_i = F.sub i.succ / F.sub i.castSucc`!
        let P_cut : Submodule ℝ (EuclideanSpace ℝ (Fin k)) → Prop :=
          fun U => ∃ x : Λ_J, (x : EuclideanSpace ℝ (Fin k)) ∈ U ∧ res x ∈ F.sub i.succ ∧ res x ∉ F.sub i.castSucc
        have hP_mono : ∀ U V, U ≤ V → P_cut U → P_cut V := by
          rintro U V hUV ⟨x, hxU, hW, hZ⟩; exact ⟨x, hUV hxU, hW, hZ⟩
        have hP_bot : ¬ P_cut ⊥ := by
          rintro ⟨x, hx0, _, hZ⟩
          have hx_zero : x = 0 := Subtype.ext (by simpa using hx0)
          rw [hx_zero, hres_zero] at hZ
          exact hZ (F.sub i.castSucc).zero_mem
        have hP_top : P_cut (latticeSpan Λ_J) := by
          rw [hΛJ_full]
          -- Pick `y ∈ F.sub i.succ \ F.sub i.castSucc` and lift to `ℤ^k` via `ZMod.val`!
          have hex_y : ∃ y : Fin k → ZMod 2, y ∈ F.sub i.succ ∧ y ∉ F.sub i.castSucc := by
            by_contra hall; push Not at hall
            exact (not_le_of_gt (F.mono i)) hall
          rcases hex_y with ⟨y, hyW, hyZ⟩
          let z : Fin k → ℤ := fun t => (ZMod.val (y t) : ℤ)
          have hz_eq : (fun t => (z t : ZMod 2)) = y := by funext t; simp [z]
          refine ⟨⟨embedZ z, ⟨z, rfl⟩⟩, trivial, ?_, ?_⟩
          · rw [hres_embed, hz_eq]; exact hyW
          · rw [hres_embed, hz_eq]; exact hyZ
        obtain ⟨g_cut, U_left, hg_pos, hUleft_rat, hUg_rat, hUleft_le, hP_Ug, hnotP_Uleft,
            hws_out, hws_dual⟩ := exists_first_cut_scale Λ_J P_cut hP_mono hP_bot hP_top
        rcases hP_Ug with ⟨v_cut, hv_Ug, hv_W, hv_notZ⟩
        -- Step 3b: Choose `ws_R` of `≤ m - 1` initial short returns (`|v| ≤ d^2`) with `x₀ = q_F (q_end i ws_R [res v_cut]) ≠ 0`!
        let v_quot : Vq i := Submodule.Quotient.mk ⟨res v_cut, hv_W⟩
        have hv_quot_ne : v_quot ≠ 0 := by
          intro h0
          exact hv_notZ ((Submodule.Quotient.mk_eq_zero ((F.sub i.castSucc).comap (F.sub i.succ).subtype)).mp h0)
        -- Irreducibility of `Vq i` under `T_init` means the orbit of any nonzero `y : Vq i` spans `⊤`!
        have horbit_top : ∀ y : Vq i, y ≠ 0 →
            Submodule.span (ZMod 2) {z : Vq i | ∃ ws : List (List A), ws.length ≤ m - 1 ∧
              (∀ v ∈ ws, v.length ≤ d ^ 2) ∧ q_end i ws y = z} = ⊤ := by
          intro y hy
          let T_q : {v : List A // v.length ≤ d ^ 2} → Module.End (ZMod 2) (Vq i) :=
            fun v => q_end i [v.1]
          have hact_q : ∀ (l : List {v : List A // v.length ≤ d ^ 2}),
              (l.map T_q).prod = q_end i (l.map Subtype.val) := by
            intro l; induction l with
            | nil => simp [hq_end_nil]
            | cons v vs ih =>
              rw [List.map_cons, List.prod_cons, ih, List.map_cons,
                show v.1 :: vs.map Subtype.val = [v.1] ++ vs.map Subtype.val from rfl, hq_end_mul]
          let O : Submodule (ZMod 2) (Vq i) := Submodule.span (ZMod 2)
            {z : Vq i | ∃ u : List {v : List A // v.length ≤ d ^ 2},
              u.length ≤ m - 1 ∧ (u.map T_q).prod y = z}
          have hO_inv : ∀ v : {v : List A // v.length ≤ d ^ 2}, ∀ z ∈ O, T_q v z ∈ O := by
            intro v z hz
            refine Submodule.span_induction (p := fun z _ => T_q v z ∈ O) ?_ (by simp)
              (fun a b _ _ ha hb => by rw [map_add]; exact O.add_mem ha hb)
              (fun c a _ ha => by rw [map_smul]; exact O.smul_mem c ha) hz
            rintro _ ⟨u, _, rfl⟩
            have hmem := orbit_span_stabilizes_pred T_q hy (v :: u)
            simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp] using hmem
          -- Pull `O` back to a `T_init`-invariant subspace between `F.sub i.castSucc` and `F.sub i.succ`!
          let L_sub : Submodule (ZMod 2) (F.sub i.succ) := (F.sub i.castSucc).comap (F.sub i.succ).subtype
          let U_lift : Submodule (ZMod 2) (Fin k → ZMod 2) :=
            Submodule.map (F.sub i.succ).subtype (Submodule.comap L_sub.mkQ O)
          have hU_lo : F.sub i.castSucc ≤ U_lift := by
            intro x hx
            refine ⟨⟨x, (F.mono i).le hx⟩, ?_, rfl⟩
            change L_sub.mkQ ⟨x, (F.mono i).le hx⟩ ∈ O
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L_sub).mpr hx]
            exact O.zero_mem
          have hU_hi : U_lift ≤ F.sub i.succ := by
            rintro _ ⟨x, _, rfl⟩; exact x.2
          have hU_inv : ∀ v : {v : List A // v.length ≤ d ^ 2}, ∀ x ∈ U_lift, T_init v x ∈ U_lift := by
            rintro v _ ⟨x, hxO, rfl⟩
            refine ⟨⟨T_init v x.1, F.inv i.succ v x.1 x.2⟩, ?_, rfl⟩
            have hTq_eq : L_sub.mkQ ⟨T_init v x.1, F.inv i.succ v x.1 x.2⟩ = T_q v (L_sub.mkQ x) := by
              change Submodule.Quotient.mk (⟨(ret₂ v.1).mulVec x.1, _⟩ : F.sub i.succ) =
                Submodule.Quotient.mk (⟨(prodReturns ret₂ [v.1]).mulVec x.1, _⟩ : F.sub i.succ)
              congr 1; apply Subtype.ext; simp [prodReturns]
            change L_sub.mkQ ⟨T_init v x.1, F.inv i.succ v x.1 x.2⟩ ∈ O
            rw [hTq_eq]
            exact hO_inv v (L_sub.mkQ x) hxO
          have hO_eq_top : O = ⊤ := by
            rcases F.simple i U_lift hU_lo hU_hi hU_inv with hbot | htop
            · exfalso
              obtain ⟨x, rfl⟩ := L_sub.mkQ_surjective y
              have hxU : x.1 ∈ U_lift := by
                refine ⟨x, ?_, rfl⟩
                exact Submodule.subset_span ⟨[], Nat.zero_le _, by simp⟩
              rw [hbot] at hxU
              exact hy ((Submodule.Quotient.mk_eq_zero L_sub).mpr hxU)
            · rw [eq_top_iff]
              intro z _
              obtain ⟨x, rfl⟩ := L_sub.mkQ_surjective z
              have hxU : x.1 ∈ U_lift := htop.symm ▸ x.2
              rcases hxU with ⟨x', hx'O, hx'eq⟩
              have : x = x' := Subtype.ext hx'eq.symm
              rw [this]; exact hx'O
          rw [eq_top_iff, ← hO_eq_top]
          refine Submodule.span_mono ?_
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨u.map Subtype.val, by simpa using hu,
            fun v hv => by rcases List.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2,
            by rw [← hact_q u]⟩
        -- Since `q_F ≠ 0` and the `(≤ m - 1)`-orbit of `v_quot` spans `Vq i`, some `ws_R` gives `q_F (q_end i ws_R v_quot) ≠ 0`!
        have hex_R : ∃ ws_R : List (List A), ws_R.length ≤ m - 1 ∧
            (∀ v ∈ ws_R, v.length ≤ d ^ 2) ∧ q_F (q_end i ws_R v_quot) ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : q_F = 0 := by
            apply LinearMap.ext; intro z
            have hz : z ∈ Submodule.span (ZMod 2) {z' : Vq i | ∃ ws : List (List A),
                ws.length ≤ m - 1 ∧ (∀ v ∈ ws, v.length ≤ d ^ 2) ∧ q_end i ws v_quot = z'} := by
              rw [horbit_top v_quot hv_quot_ne]; trivial
            refine Submodule.span_induction (p := fun z _ => q_F z = 0) ?_ (map_zero _)
              (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
              (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hz
            rintro _ ⟨ws, hlen, hshort, rfl⟩; exact hall ws hlen hshort
          exact hq_F_ne h0
        rcases hex_R with ⟨ws_R, hwsR_len, hwsR_init, hx0_ne⟩
        let x₀ : Vq i := q_F (q_end i ws_R v_quot)
        -- Step 3c: Count distinct values of `q_end i ws_U x₀` over all `ws_U` with `ws_U.length ≤ 2 * m` and `∀ v ∈ ws_U, v.length ≤ D`!
        let U_valid (ws_U : List (List A)) : Prop := ws_U.length ≤ 2 * m ∧ ∀ v ∈ ws_U, v.length ≤ D
        let CountedSet : Set (Vq i) := {y : Vq i | ∃ ws_U, U_valid ws_U ∧ q_end i ws_U x₀ = y}
        -- Weakly stable output lattice `Γ_out := scaleLattice g_cut⁻¹ (projLattice Λ_J U_left)` and radius `R_out`.
        let Γ_out : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
          scaleLattice g_cut⁻¹ (projLattice Λ_J U_left)
        have hΓout_disc : DiscreteTopology Γ_out := by
          have : DiscreteTopology (projLattice Λ_J U_left) := projLattice_discrete_of_rational hUleft_rat
          exact scaleLattice_discrete (inv_ne_zero hg_pos.ne') _
        let R_out : ℝ := Real.sqrt ((1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ)))
        have hRout_nn : 0 ≤ R_out := Real.sqrt_nonneg _
        -- Construct the map from `CountedSet` into `{z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out}` and prove injectivity!
        have hex_witness_out : ∀ ws_U, U_valid ws_U →
            ∃ z : {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out},
              ∃ X : Λ_J, res X = res v_cut ∧
                (z.1 : EuclideanSpace ℝ (Fin k)) =
                  g_cut⁻¹ • U_leftᗮ.starProjection
                    (Matrix.toEuclideanLin (conjJ (prodReturns retℤ ws_U * Fℤ * prodReturns retℤ ws_R)) (X : EuclideanSpace ℝ (Fin k))) := by
          intro ws_U ⟨hU_len, hU_short⟩
          -- Frobenius norm bound on `conjJ (prodReturns retℤ ws_U * Fℤ * prodReturns retℤ ws_R)` via Lemma 7!
          let Uℤ := prodReturns retℤ ws_U
          let Rℤ := prodReturns retℤ ws_R
          let A_mat := conjJ (Uℤ * Rℤ)
          let B_mat := conjJ (Uℤ * Eℤ * Rℤ)
          have hUR_mem : Uℤ * Rℤ ∈ Sℤ := hSℤ_mul _ (hprod_mem_Sℤ ws_U) _ (hprod_mem_Sℤ ws_R)
          have hUER_mem : Uℤ * Eℤ * Rℤ ∈ Sℤ :=
            hSℤ_mul _ (hSℤ_mul _ (hprod_mem_Sℤ ws_U) _ hE_mem) _ (hprod_mem_Sℤ ws_R)
          have hA_frob : frobeniusNormSq (Matrix.toEuclideanLin A_mat) ≤ (k : ℝ) :=
            hJ_frob _ ⟨Uℤ * Rℤ, hUR_mem, rfl⟩
          have hB_frob : frobeniusNormSq (Matrix.toEuclideanLin B_mat) ≤ (k : ℝ) :=
            hJ_frob _ ⟨Uℤ * Eℤ * Rℤ, hUER_mem, rfl⟩
          have hA_fin : (Set.range fun n : ℕ => A_mat ^ n).Finite := by
            have hsub : (Set.range fun n : ℕ => A_mat ^ n) ⊆
                (fun X => J⁻¹ * X * J) '' Sℝ := by
              rintro _ ⟨n, rfl⟩
              dsimp only
              have hpow : A_mat ^ n = J⁻¹ * ((Uℤ * Rℤ) ^ n).map (Int.castRingHom ℝ) * J := by
                induction n with
                | zero =>
                  rw [pow_zero, pow_zero, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _),
                    Matrix.mul_one, hJ_inv]
                | succ n ih =>
                  rw [pow_succ, pow_succ, ih, Matrix.map_mul]
                  simp only [A_mat, conjJ, Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc J J⁻¹, hJ_inv', Matrix.one_mul]
              have hmem_n : ∀ m, (Uℤ * Rℤ) ^ m ∈ Sℤ := by
                intro m; induction m with
                | zero => exact Or.inl rfl
                | succ m ih => rw [pow_succ']; exact hSℤ_mul _ hUR_mem _ ih
              exact ⟨((Uℤ * Rℤ) ^ n).map (Int.castRingHom ℝ), ⟨_, hmem_n n, rfl⟩, hpow.symm⟩
            exact (hSℝ_fin.image _).subset hsub
          -- `k - Δ ≤ stableRank A_mat` since `ws_U ++ ws_R` has length `≤ 2m + (m - 1) ≤ 3d`!
          have hA_srank : k - Δ ≤ stableRank A_mat := by
            have hUR_len : (ws_U ++ ws_R).length ≤ 3 * d := by
              rw [List.length_append]; omega
            have hUR_short : ∀ v ∈ ws_U ++ ws_R, v.length ≤ D := by
              intro v hv
              rcases List.mem_append.mp hv with hv1 | hv2
              · exact hU_short v hv1
              · exact (hwsR_init v hv2).trans hd2_le_D
            have hsr_q : k - Δ ≤ stableRank (prodReturns retℚ (ws_U ++ ws_R)) :=
              hlow (ws_U ++ ws_R) hUR_len hUR_short
            have hsr_eq : stableRank A_mat = stableRank (prodReturns retℚ (ws_U ++ ws_R)) := by
              unfold stableRank
              have hpow : A_mat ^ k = J⁻¹ * ((Uℤ * Rℤ) ^ k).map (Int.castRingHom ℝ) * J := by
                have hgen : ∀ n, A_mat ^ n = J⁻¹ * ((Uℤ * Rℤ) ^ n).map (Int.castRingHom ℝ) * J := by
                  intro n; induction n with
                  | zero =>
                    rw [pow_zero, pow_zero, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _),
                      Matrix.mul_one, hJ_inv]
                  | succ n ih =>
                    rw [pow_succ, pow_succ, ih, Matrix.map_mul]
                    simp only [A_mat, conjJ, Matrix.mul_assoc]
                    rw [← Matrix.mul_assoc J J⁻¹, hJ_inv', Matrix.one_mul]
                exact hgen k
              rw [hpow]
              have hJ_rank : J.rank = k := by
                have hinj : Function.Injective J.mulVecLin := fun x y hxy => by
                  have := congrArg J⁻¹.mulVec hxy
                  change J⁻¹ *ᵥ (J *ᵥ x) = J⁻¹ *ᵥ (J *ᵥ y) at this
                  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ_inv, Matrix.one_mulVec, Matrix.one_mulVec] at this
                rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
              have hJinv_rank : J⁻¹.rank = k := by
                have hinj : Function.Injective J⁻¹.mulVecLin := fun x y hxy => by
                  have := congrArg J.mulVec hxy
                  change J *ᵥ (J⁻¹ *ᵥ x) = J *ᵥ (J⁻¹ *ᵥ y) at this
                  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJ_inv', Matrix.one_mulVec, Matrix.one_mulVec] at this
                rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
              rw [rank_sandwich_eq hJinv_rank hJ_rank]
              have hmap_R : ((Uℤ * Rℤ) ^ k).map (Int.castRingHom ℝ) =
                  ((prodReturns retℚ (ws_U ++ ws_R)) ^ k).map (algebraMap ℚ ℝ) := by
                have hUR_q : (Uℤ * Rℤ).map (Int.castRingHom ℚ) = prodReturns retℚ (ws_U ++ ws_R) := by
                  rw [Matrix.map_mul, prodReturns_map_ringHom, prodReturns_map_ringHom]
                  simp only [prodReturns, List.map_append, List.prod_append]
                  congr 1 <;> (congr 1; exact List.map_congr_left fun v _ => hret_q v)
                have hpow_q : ((Uℤ * Rℤ) ^ k).map (Int.castRingHom ℚ) = (prodReturns retℚ (ws_U ++ ws_R)) ^ k := by
                  have hgen : ∀ n, ((Uℤ * Rℤ) ^ n).map (Int.castRingHom ℚ) = (prodReturns retℚ (ws_U ++ ws_R)) ^ n := by
                    intro n; induction n with
                    | zero => exact Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _)
                    | succ n ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih, hUR_q]
                  exact hgen k
                rw [← hpow_q]; ext r c; simp
              rw [hmap_R, rank_map_field]
            rw [hsr_eq]; exact hsr_q
          have hdiff_eq : A_mat - B_mat = conjJ (Uℤ * Fℤ * Rℤ) := by
            rw [← hconjJ_sub]
            congr 1
            simp only [Fℤ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          have hdiff_rank : (A_mat - B_mat).rank ≤ Δ := by
            rw [hdiff_eq]
            simp only [conjJ, Matrix.map_mul]
            calc (J⁻¹ * (Uℤ.map (Int.castRingHom ℝ) * Fℤ.map (Int.castRingHom ℝ) * Rℤ.map (Int.castRingHom ℝ)) * J).rank
              _ ≤ (J⁻¹ * (Uℤ.map (Int.castRingHom ℝ) * Fℤ.map (Int.castRingHom ℝ) * Rℤ.map (Int.castRingHom ℝ))).rank :=
                  Matrix.rank_mul_le_left _ _
              _ ≤ (Uℤ.map (Int.castRingHom ℝ) * Fℤ.map (Int.castRingHom ℝ) * Rℤ.map (Int.castRingHom ℝ)).rank :=
                  Matrix.rank_mul_le_right _ _
              _ ≤ (Uℤ.map (Int.castRingHom ℝ) * Fℤ.map (Int.castRingHom ℝ)).rank := Matrix.rank_mul_le_left _ _
              _ ≤ (Fℤ.map (Int.castRingHom ℝ)).rank := Matrix.rank_mul_le_right _ _
              _ ≤ Δ := hF_rank_ℝ
          have hfrob_UFR : frobeniusNormSq (Matrix.toEuclideanLin (conjJ (Uℤ * Fℤ * Rℤ))) ≤ 21 * (Δ : ℝ) := by
            rw [← hdiff_eq]
            have hlem := difference_frobenius_le_real A_mat B_mat hA_frob hB_frob hA_fin hA_srank hdiff_rank
            have h21 := two_add_sqrt_five_sq_le
            have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
            have hfn_nn : 0 ≤ frobeniusNormSq (Matrix.toEuclideanLin (A_mat - B_mat)) := by
              rw [frobeniusNormSq_eq_complexMatFrobSq]; exact complexMatFrobSq_nonneg _
            calc frobeniusNormSq (Matrix.toEuclideanLin (A_mat - B_mat))
              _ = (Real.sqrt (frobeniusNormSq (Matrix.toEuclideanLin (A_mat - B_mat)))) ^ 2 :=
                  (Real.sq_sqrt hfn_nn).symm
              _ ≤ ((2 + Real.sqrt 5) * Real.sqrt (Δ : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (Real.sqrt_nonneg _) hlem 2
              _ = (2 + Real.sqrt 5) ^ 2 * (Δ : ℝ) := by rw [mul_pow, Real.sq_sqrt hΔnn]
              _ ≤ 21 * (Δ : ℝ) := mul_le_mul_of_nonneg_right h21 hΔnn
          -- Apply Lemma 9 (`exists_coset_rep_on_subspace`) to `Γ_in := scaleLattice 2 (Λ_J ∩ cutSubspace Λ_J g_cut)`!
          let Λ_in : Submodule ℤ (EuclideanSpace ℝ (Fin k)) :=
            Λ_J ⊓ (cutSubspace Λ_J g_cut).restrictScalars ℤ
          have hΛin_disc : DiscreteTopology Λ_in := discreteTopology_of_le inf_le_left
          let Γ_in : Submodule ℤ (EuclideanSpace ℝ (Fin k)) := scaleLattice 2 Λ_in
          have hΓin_disc : DiscreteTopology Γ_in := scaleLattice_discrete (by norm_num) Λ_in
          have hlog2k_pos : 0 < Real.log (2 + (k : ℝ)) := by
            apply Real.log_pos; have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            linarith
          let s_coset : ℝ := (2 * g_cut / c_rho) * Real.sqrt (Real.log (2 + (k : ℝ)))
          have hs_pos : 0 < s_coset := by positivity
          have hrho_dual : rhoLattice (1 / s_coset) (dualLattice Γ_in) ≤ 3 / 2 := by
            rw [dualLattice_scaleLattice (by norm_num : (2 : ℝ) ≠ 0),
              rhoLattice_scaleLattice (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)]
            have hdual_eq : dualLattice Λ_in = scaleLattice g_cut⁻¹ (scaleLattice g_cut (dualLattice Λ_in)) := by
              rw [scaleLattice_scaleLattice, inv_mul_cancel₀ hg_pos.ne', scaleLattice_one]
            rw [hdual_eq, rhoLattice_scaleLattice (inv_pos.mpr hg_pos)]
            have hscale_eq : (1 / s_coset / (2 : ℝ)⁻¹ / g_cut⁻¹) = c_rho / Real.sqrt (Real.log (2 + (k : ℝ))) := by
              dsimp only [s_coset]
              field_simp [hg_pos.ne', hc_rho_pos.ne', (Real.sqrt_pos.mpr hlog2k_pos).ne']
            rw [hscale_eq]
            have : DiscreteTopology (dualLattice Λ_in) := dualLattice_discrete Λ_in
            have : DiscreteTopology (scaleLattice g_cut (dualLattice Λ_in)) := scaleLattice_discrete hg_pos.ne' _
            apply hrho_ws _ hws_dual (by positivity)
            have hrk_le : latticeRank (scaleLattice g_cut (dualLattice Λ_in)) ≤ k := by
              have h1 := latticeRank_le_finrank (scaleLattice g_cut (dualLattice Λ_in))
              simpa [finrank_euclideanSpace_fin] using h1
            have hlog_le : Real.log (2 + (latticeRank (scaleLattice g_cut (dualLattice Λ_in)) : ℝ)) ≤
                Real.log (2 + (k : ℝ)) := by
              apply Real.log_le_log (by positivity)
              have : (latticeRank (scaleLattice g_cut (dualLattice Λ_in)) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk_le
              linarith
            have hlog_pos' : 0 < Real.log (2 + (latticeRank (scaleLattice g_cut (dualLattice Λ_in)) : ℝ)) := by
              apply Real.log_pos; linarith [Nat.cast_nonneg (α := ℝ) (latticeRank (scaleLattice g_cut (dualLattice Λ_in)))]
            exact div_le_div_of_nonneg_left hc_rho_pos.le (Real.sqrt_pos.mpr hlog_pos') (Real.sqrt_le_sqrt hlog_le)
          have hv_span : (v_cut : EuclideanSpace ℝ (Fin k)) ∈ latticeSpan Γ_in := by
            rw [latticeSpan_scaleLattice (by norm_num : (2 : ℝ) ≠ 0)]
            exact Submodule.subset_span ⟨v_cut.2, hv_Ug⟩
          let B_op : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
            U_leftᗮ.starProjection.toLinearMap ∘ₗ Matrix.toEuclideanLin (conjJ (Uℤ * Fℤ * Rℤ))
          obtain ⟨y, hy_Γin, hy_norm⟩ := exists_coset_rep_on_subspace Γ_in hs_pos hrho_dual hv_span B_op
          rcases hy_Γin with ⟨y₀, ⟨hy₀_ΛJ, hy₀_Ug⟩, rfl⟩
          let X : Λ_J := v_cut + (2 : ℕ) • ⟨y₀, hy₀_ΛJ⟩
          have hX_coe : (X : EuclideanSpace ℝ (Fin k)) = (v_cut : EuclideanSpace ℝ (Fin k)) + (2 : ℝ) • y₀ := by
            change (v_cut : EuclideanSpace ℝ (Fin k)) + (2 : ℕ) • y₀ = _
            rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
          have hres_X : res X = res v_cut := by
            dsimp only [X]
            rw [hres_add, hres_two_zero, add_zero]
          -- Output vector `z := g_cut⁻¹ • B_op X` lies in `Γ_out` and has `‖z‖ ≤ R_out`!
          have hT_mem_ΛJ : Matrix.toEuclideanLin (conjJ (Uℤ * Fℤ * Rℤ)) (X : EuclideanSpace ℝ (Fin k)) ∈ Λ_J :=
            (hres_equiv (Uℤ * Fℤ * Rℤ) X).1
          let z_vec : EuclideanSpace ℝ (Fin k) := g_cut⁻¹ • B_op (X : EuclideanSpace ℝ (Fin k))
          have hz_mem : z_vec ∈ Γ_out :=
            ⟨B_op (X : EuclideanSpace ℝ (Fin k)), ⟨_, hT_mem_ΛJ, rfl⟩, rfl⟩
          have hz_norm : ‖z_vec‖ ≤ R_out := by
            have hB_frob : rectFrobeniusNormSq B_op ≤ 21 * (Δ : ℝ) :=
              (rectFrobeniusNormSq_comp_orthProj_le U_leftᗮ _).trans hfrob_UFR
            have hBX_sq : ‖B_op (X : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤
                g_cut ^ 2 * ((1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ))) := by
              rw [hX_coe]
              calc ‖B_op ((v_cut : EuclideanSpace ℝ (Fin k)) + (2 : ℝ) • y₀)‖ ^ 2
                _ ≤ 14 * s_coset ^ 2 * rectFrobeniusNormSq B_op := hy_norm
                _ ≤ 14 * s_coset ^ 2 * (21 * (Δ : ℝ)) := by gcongr
                _ = 14 * ((2 * g_cut / c_rho) ^ 2 * Real.log (2 + (k : ℝ))) * (21 * (Δ : ℝ)) := by
                    dsimp only [s_coset]; rw [mul_pow, Real.sq_sqrt hlog2k_pos.le]
                _ = g_cut ^ 2 * ((1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ))) := by ring
            have hz_sq : ‖z_vec‖ ^ 2 ≤ (1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ)) := by
              dsimp only [z_vec]
              rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg_pos).le, mul_pow]
              have := mul_le_mul_of_nonneg_left hBX_sq (sq_nonneg g_cut⁻¹)
              have hcancel : (g_cut⁻¹) ^ 2 * (g_cut ^ 2 * ((1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ)))) =
                  (1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ)) := by
                field_simp [hg_pos.ne']
              linarith
            exact Real.le_sqrt_of_sq_le hz_sq
          exact ⟨⟨⟨z_vec, hz_mem⟩, hz_norm⟩, X, hres_X, rfl⟩
        -- Prove cardinality bound on `CountedSet`!
        have hCounted_card : (Nat.card CountedSet : ℝ) ≤ Real.exp (C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
          -- Map each `y ∈ CountedSet` to the chosen witness `z ∈ {z : Γ_out // ‖z‖ ≤ R_out}` and show injectivity!
          let ψ : CountedSet → {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} :=
            fun y => (hex_witness_out y.2.choose y.2.choose_spec.1).choose
          have hψ_inj : Function.Injective ψ := by
            intro y₁ y₂ hEq
            apply Subtype.ext
            let ws₁ := y₁.2.choose
            let ws₂ := y₂.2.choose
            have hspec₁ := (hex_witness_out ws₁ y₁.2.choose_spec.1).choose_spec
            have hspec₂ := (hex_witness_out ws₂ y₂.2.choose_spec.1).choose_spec
            rcases hspec₁ with ⟨X₁, hresX₁, hz₁⟩
            rcases hspec₂ with ⟨X₂, hresX₂, hz₂⟩
            have hz_val : (ψ y₁).1.1 = (ψ y₂).1.1 := congrArg (fun t => t.1.1) hEq
            rw [hz₁, hz₂] at hz_val
            have hproj_eq : U_leftᗮ.starProjection
                (Matrix.toEuclideanLin (conjJ (prodReturns retℤ ws₁ * Fℤ * prodReturns retℤ ws_R)) (X₁ : EuclideanSpace ℝ (Fin k))) =
                U_leftᗮ.starProjection
                (Matrix.toEuclideanLin (conjJ (prodReturns retℤ ws₂ * Fℤ * prodReturns retℤ ws_R)) (X₂ : EuclideanSpace ℝ (Fin k))) := by
              have := congrArg (g_cut • ·) hz_val
              rwa [smul_inv_smul₀ hg_pos.ne', smul_inv_smul₀ hg_pos.ne'] at this
            obtain ⟨hm₁, hr₁⟩ := hres_equiv (prodReturns retℤ ws₁ * Fℤ * prodReturns retℤ ws_R) X₁
            obtain ⟨hm₂, hr₂⟩ := hres_equiv (prodReturns retℤ ws₂ * Fℤ * prodReturns retℤ ws_R) X₂
            let w₁ : Λ_J := ⟨_, hm₁⟩
            let w₂ : Λ_J := ⟨_, hm₂⟩
            have hdiff_Uleft : ((w₁ - w₂ : Λ_J) : EuclideanSpace ℝ (Fin k)) ∈ U_left := by
              have h0 : U_leftᗮ.starProjection ((w₁ - w₂ : Λ_J) : EuclideanSpace ℝ (Fin k)) = 0 := by
                change U_leftᗮ.starProjection ((w₁ : EuclideanSpace ℝ (Fin k)) - (w₂ : EuclideanSpace ℝ (Fin k))) = 0
                rw [map_sub, hproj_eq, sub_self]
              have hdecomp := U_left.starProjection_add_starProjection_orthogonal ((w₁ - w₂ : Λ_J) : EuclideanSpace ℝ (Fin k))
              rw [h0, add_zero] at hdecomp
              rw [← hdecomp]
              exact Submodule.starProjection_apply_mem U_left _
            have hres_w1 : res w₁ = (prodReturns ret₂ ws₁ * F₂ * prodReturns ret₂ ws_R).mulVec (res v_cut) := by
              rw [hr₁, hresX₁, Matrix.map_mul, Matrix.map_mul, prodReturns_map_ringHom, prodReturns_map_ringHom]
            have hres_w2 : res w₂ = (prodReturns ret₂ ws₂ * F₂ * prodReturns ret₂ ws_R).mulVec (res v_cut) := by
              rw [hr₂, hresX₂, Matrix.map_mul, Matrix.map_mul, prodReturns_map_ringHom, prodReturns_map_ringHom]
            have hw1_W : res w₁ ∈ F.sub i.succ := by
              rw [hres_w1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
              exact hF_inv_prod ws₁ i.succ _ (hF_inv_F₂ i.succ _ (hF_inv_prod ws_R i.succ _ hv_W))
            have hw2_W : res w₂ ∈ F.sub i.succ := by
              rw [hres_w2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
              exact hF_inv_prod ws₂ i.succ _ (hF_inv_F₂ i.succ _ (hF_inv_prod ws_R i.succ _ hv_W))
            have hdiff_W : res (w₁ - w₂) ∈ F.sub i.succ := by
              rw [hres_sub]; exact (F.sub i.succ).sub_mem hw1_W hw2_W
            have hdiff_Z : res (w₁ - w₂) ∈ F.sub i.castSucc := by
              by_contra hnotZ
              exact hnotP_Uleft ⟨w₁ - w₂, hdiff_Uleft, hdiff_W, hnotZ⟩
            -- Therefore `[res w₁] = [res w₂]` in `Vq i`, which equals `q_end i ws₁ x₀` and `q_end i ws₂ x₀`!
            have hq1 : (Submodule.Quotient.mk ⟨res w₁, hw1_W⟩ : Vq i) = q_end i ws₁ x₀ := by
              change Submodule.Quotient.mk (⟨res w₁, hw1_W⟩ : F.sub i.succ) =
                Submodule.Quotient.mk (⟨(prodReturns ret₂ ws₁).mulVec (F₂.mulVec ((prodReturns ret₂ ws_R).mulVec (res v_cut))), _⟩ : F.sub i.succ)
              congr 1; apply Subtype.ext
              change res w₁ = (prodReturns ret₂ ws₁) *ᵥ (F₂ *ᵥ ((prodReturns ret₂ ws_R) *ᵥ res v_cut))
              rw [hres_w1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have hq2 : (Submodule.Quotient.mk ⟨res w₂, hw2_W⟩ : Vq i) = q_end i ws₂ x₀ := by
              change Submodule.Quotient.mk (⟨res w₂, hw2_W⟩ : F.sub i.succ) =
                Submodule.Quotient.mk (⟨(prodReturns ret₂ ws₂).mulVec (F₂.mulVec ((prodReturns ret₂ ws_R).mulVec (res v_cut))), _⟩ : F.sub i.succ)
              congr 1; apply Subtype.ext
              change res w₂ = (prodReturns ret₂ ws₂) *ᵥ (F₂ *ᵥ ((prodReturns ret₂ ws_R) *ᵥ res v_cut))
              rw [hres_w2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have heq_q : (Submodule.Quotient.mk ⟨res w₁, hw1_W⟩ : Vq i) = Submodule.Quotient.mk ⟨res w₂, hw2_W⟩ := by
              rw [← sub_eq_zero]
              change Submodule.Quotient.mk (⟨res w₁ - res w₂, (F.sub i.succ).sub_mem hw1_W hw2_W⟩ : F.sub i.succ) = 0
              have hsub_val : (⟨res w₁ - res w₂, (F.sub i.succ).sub_mem hw1_W hw2_W⟩ : F.sub i.succ) =
                  ⟨res (w₁ - w₂), hdiff_W⟩ := Subtype.ext (hres_sub w₁ w₂).symm
              rw [hsub_val]
              exact (Submodule.Quotient.mk_eq_zero ((F.sub i.castSucc).comap (F.sub i.succ).subtype)).mpr hdiff_Z
            rw [← y₁.2.choose_spec.2, ← y₂.2.choose_spec.2, ← hq1, ← hq2, heq_q]
          have hfin_ball : Finite {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} := by
            let S_b : Set (EuclideanSpace ℝ (Fin k)) := (Γ_out : Set _) ∩ {x | ‖x‖ ≤ R_out}
            have hcb : IsCompact ({x : EuclideanSpace ℝ (Fin k) | ‖x‖ ≤ R_out}) := by
              simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) R_out
            have hcomp : IsCompact S_b :=
              hcb.inter_left (AddSubgroup.isClosed_of_discreteTopology (U := Γ_out.toAddSubgroup))
            have hdisc : IsDiscrete S_b := by
              rw [isDiscrete_iff_discreteTopology]
              let f_to : S_b → Γ_out := fun x => ⟨x.1, x.2.1⟩
              have hf_cont : Continuous f_to := continuous_subtypeVal.subtype_mk _
              have hf_inj : Function.Injective f_to := fun a b hab =>
                Subtype.ext (congrArg (fun x : Γ_out => x.1) hab)
              exact DiscreteTopology.of_continuous_injective hf_cont hf_inj
            have : Finite S_b := (hcomp.finite hdisc).to_subtype
            let g_to : {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} → S_b :=
              fun z => ⟨z.1.1, z.1.2, z.2⟩
            exact Finite.of_injective g_to (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x : S_b => x.1) hab)))
          have hcard_le : Nat.card CountedSet ≤ Nat.card {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} :=
            Nat.card_le_card_of_injective ψ hψ_inj
          have hball_le := hcount_ws Γ_out hws_out R_out hRout_nn
          -- Handle `latticeRank Γ_out = 0` separately (`card ≤ 1 ≤ exp(...)`) vs `≥ 1`!
          by_cases hrk0 : latticeRank Γ_out = 0
          · have hbot : Γ_out = ⊥ := by
              have hspan_bot : latticeSpan Γ_out = ⊥ := Submodule.finrank_eq_zero.mp hrk0
              rw [eq_bot_iff]
              intro z hz
              have : z ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := hspan_bot ▸ Submodule.subset_span hz
              simpa using this
            have hsub : Subsingleton {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} := by
              constructor; intro a b; apply Subtype.ext; apply Subtype.ext
              have ha : (a.1 : EuclideanSpace ℝ (Fin k)) = 0 := by
                have ha_mem : (a.1 : EuclideanSpace ℝ (Fin k)) ∈ (⊥ : Submodule ℤ _) := hbot ▸ a.1.2
                simpa using ha_mem
              have hb : (b.1 : EuclideanSpace ℝ (Fin k)) = 0 := by
                have hb_mem : (b.1 : EuclideanSpace ℝ (Fin k)) ∈ (⊥ : Submodule ℤ _) := hbot ▸ b.1.2
                simpa using hb_mem
              rw [ha, hb]
            have hle1 : Nat.card {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} ≤ 1 := by
              have := Fintype.ofFinite {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out}
              rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr hsub
            have h1 : (Nat.card CountedSet : ℝ) ≤ 1 := by exact_mod_cast (hcard_le.trans hle1)
            exact h1.trans (Real.one_le_exp (by positivity))
          · have hrk_pos : 1 ≤ latticeRank Γ_out := Nat.pos_of_ne_zero hrk0
            have hrk_le_d : latticeRank Γ_out ≤ d := by
              have h1 := latticeRank_le_finrank Γ_out
              rw [finrank_euclideanSpace_fin] at h1
              exact h1.trans hk_le_d
            have hlog_out : Real.log (2 * (latticeRank Γ_out : ℝ)) ≤ logDim d := by
              unfold logDim
              apply Real.log_le_log (by positivity)
              have : (latticeRank Γ_out : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrk_le_d
              linarith
            have hlog2k_le : Real.log (2 + (k : ℝ)) ≤ 2 * logDim d := by
              unfold logDim
              have h1 : 2 + (k : ℝ) ≤ (2 * (d : ℝ)) ^ 2 := by
                have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                have hkd : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk_le_d
                nlinarith
              calc Real.log (2 + (k : ℝ)) ≤ Real.log ((2 * (d : ℝ)) ^ 2) :=
                    Real.log_le_log (by positivity) h1
                _ = 2 * Real.log (2 * (d : ℝ)) := by rw [Real.log_pow]; ring
            have hRout_sq : R_out ^ 2 ≤ (2352 / c_rho ^ 2) * (Δ : ℝ) * logDim d := by
              dsimp only [R_out]
              have hlog2k_nn : 0 ≤ Real.log (2 + (k : ℝ)) := Real.log_nonneg (by
                have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                linarith)
              rw [Real.sq_sqrt (by positivity)]
              calc (1176 / c_rho ^ 2) * (Δ : ℝ) * Real.log (2 + (k : ℝ))
                _ ≤ (1176 / c_rho ^ 2) * (Δ : ℝ) * (2 * logDim d) := by gcongr
                _ = (2352 / c_rho ^ 2) * (Δ : ℝ) * logDim d := by ring
            have hexp_le : C_cnt * (1 + R_out ^ 2) * Real.log (2 * (latticeRank Γ_out : ℝ)) ≤
                C_1 * (Δ : ℝ) * (logDim d) ^ 2 := by
              have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
              have h1_le : (1 : ℝ) ≤ 2 * (Δ : ℝ) * logDim d := by nlinarith
              have hsum_le : 1 + R_out ^ 2 ≤ (2 + 2352 / c_rho ^ 2) * (Δ : ℝ) * logDim d := by nlinarith
              have hlog_nn : 0 ≤ Real.log (2 * (latticeRank Γ_out : ℝ)) := by
                apply Real.log_nonneg
                have : (1 : ℝ) ≤ (latticeRank Γ_out : ℝ) := by exact_mod_cast hrk_pos
                linarith
              calc C_cnt * (1 + R_out ^ 2) * Real.log (2 * (latticeRank Γ_out : ℝ))
                _ ≤ C_cnt * ((2 + 2352 / c_rho ^ 2) * (Δ : ℝ) * logDim d) * logDim d := by
                    have ha : C_cnt * (1 + R_out ^ 2) ≤ C_cnt * ((2 + 2352 / c_rho ^ 2) * (Δ : ℝ) * logDim d) :=
                      mul_le_mul_of_nonneg_left hsum_le hC_cnt_pos.le
                    exact mul_le_mul ha hlog_out hlog_nn (by positivity)
                _ = C_1 * (Δ : ℝ) * (logDim d) ^ 2 := by dsimp only [C_1]; ring
            calc (Nat.card CountedSet : ℝ)
              _ ≤ (Nat.card {z : Γ_out // ‖(z : EuclideanSpace ℝ (Fin k))‖ ≤ R_out} : ℝ) := by exact_mod_cast hcard_le
              _ ≤ Real.exp (C_cnt * (1 + R_out ^ 2) * Real.log (2 * (latticeRank Γ_out : ℝ))) := hball_le
              _ ≤ Real.exp (C_1 * (Δ : ℝ) * (logDim d) ^ 2) := Real.exp_le_exp.mpr hexp_le
        -- Step 3d: Binary interpolation descent on `Vq i` (at most `m - s_fac i` short-return steps)!
        -- Induct on `t` (`0 ≤ t ≤ m - s_fac i`): there is `ws` of length `≤ t` (all `≤ D`) with `rank (q_end i ws) ≤ m - t`!
        let bVq := Module.finBasis (ZMod 2) (Vq i)
        have hstep_fac : ∀ t : ℕ, t ≤ m - s_fac i →
            ∃ ws : List (List A), ws.length ≤ t ∧ (∀ v ∈ ws, v.length ≤ D) ∧
              Module.finrank (ZMod 2) (LinearMap.range (q_end i ws)) ≤ m - t := by
          intro t
          induction t with
          | zero =>
            intro _
            refine ⟨[], le_rfl, fun _ hv => absurd hv (List.not_mem_nil), ?_⟩
            rw [Nat.sub_zero]; exact Submodule.finrank_le _
          | succ t ih =>
            intro ht
            obtain ⟨wsG, hG_len, hG_short, hG_rank⟩ := ih (by omega)
            by_cases halready : Module.finrank (ZMod 2) (LinearMap.range (q_end i wsG)) ≤ m - (t + 1)
            · exact ⟨wsG, hG_len.trans (Nat.le_succ t), hG_short, halready⟩
            · -- `rank (q_end i wsG) ≥ s_fac i + 1`!
              have hG_gt : s_fac i < Module.finrank (ZMod 2) (LinearMap.range (q_end i wsG)) := by omega
              -- Vectors `q_end i (wsG ++ ws_S) x₀` (with `ws_S.length ≤ m - 1`, `ws_S ∈ initRetSet`) span `range (q_end i wsG)`!
              let OrbG : Set (Vq i) :=
                {y : Vq i | ∃ ws_S : List (List A), ws_S.length ≤ m - 1 ∧
                  (∀ v ∈ ws_S, v.length ≤ d ^ 2) ∧ q_end i (wsG ++ ws_S) x₀ = y}
              have hOrbG_span : Submodule.span (ZMod 2) OrbG = LinearMap.range (q_end i wsG) := by
                apply le_antisymm
                · rw [Submodule.span_le]
                  rintro _ ⟨ws_S, _, _, rfl⟩
                  rw [hq_end_mul]; exact ⟨q_end i ws_S x₀, rfl⟩
                · rintro _ ⟨z, rfl⟩
                  have hz : z ∈ Submodule.span (ZMod 2) {z' : Vq i | ∃ ws_S : List (List A),
                      ws_S.length ≤ m - 1 ∧ (∀ v ∈ ws_S, v.length ≤ d ^ 2) ∧ q_end i ws_S x₀ = z'} := by
                    rw [horbit_top x₀ hx0_ne]; trivial
                  refine Submodule.span_induction (p := fun z _ => q_end i wsG z ∈ Submodule.span (ZMod 2) OrbG)
                    ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
                    (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
                    (fun c a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ c ha) hz
                  rintro _ ⟨ws_S, hlenS, hinitS, rfl⟩
                  apply Submodule.subset_span
                  refine ⟨ws_S, hlenS, hinitS, ?_⟩
                  rw [hq_end_mul]; rfl
              -- Extract a basis of `range (q_end i wsG)` from `OrbG`, then pick `s_fac i + 1` independent vectors!
              obtain ⟨I_bas, hI_sub, hI_span_eq, hI_lin⟩ := exists_linearIndependent (ZMod 2) OrbG
              have hI_card_ge : s_fac i + 1 ≤ Nat.card I_bas := by
                have hfin_I : Finite I_bas := Finite.of_fintype _
                have hspan_I : Submodule.span (ZMod 2) (I_bas : Set (Vq i)) = LinearMap.range (q_end i wsG) :=
                  hI_span_eq.trans hOrbG_span
                have hcard := finrank_span_le_card (R := ZMod 2) (I_bas : Set (Vq i))
                rw [hspan_I] at hcard
                have hcard_eq : (I_bas.toFinset).card = Nat.card I_bas := by
                  rw [Set.toFinset_card, Nat.card_eq_fintype_card]
                omega
              have : Fintype I_bas := Fintype.ofFinite I_bas
              have hfin_ge : s_fac i + 1 ≤ Fintype.card I_bas := by rwa [← Nat.card_eq_fintype_card]
              let eI : Fin (Fintype.card I_bas) ≃ I_bas := (Fintype.equivFin I_bas).symm
              let y_vec : Fin (s_fac i + 1) → Vq i := fun j => (eI ⟨j.1, by omega⟩).1
              have hy_lin : LinearIndependent (ZMod 2) y_vec := by
                have hinj : Function.Injective (fun j : Fin (s_fac i + 1) => eI ⟨j.1, by omega⟩) :=
                  fun a b hab => Fin.ext (by have := congrArg Fin.val (eI.injective hab); simpa using this)
                exact hI_lin.comp _ hinj
              have hy_Orb : ∀ j : Fin (s_fac i + 1), y_vec j ∈ OrbG := fun j => hI_sub (eI ⟨j.1, by omega⟩).2
              -- Single (possibly long) word `w_min` realizing `q_end i [w_min] = q_end i ws_min_i`!
              let w_min : List A := joinReturnMiddles h ws_min_i
              have hret_wmin : ret₂ w_min = prodReturns ret₂ ws_min_i := by
                have hq : retℚ w_min = prodReturns retℚ ws_min_i :=
                  returnMat_joinReturnMiddles M h P Q hPQ ws_min_i hws_min_ne
                have hZ : retℤ w_min = prodReturns retℤ ws_min_i := by
                  apply Matrix.ext; intro r c
                  apply Int.cast_injective (α := ℚ)
                  change ((retℤ w_min).map (Int.castRingHom ℚ)) r c =
                    ((prodReturns retℤ ws_min_i).map (Int.castRingHom ℚ)) r c
                  rw [hret_q, prodReturns_map_ringHom]
                  have : prodReturns (fun v => (retℤ v).map (Int.castRingHom ℚ)) ws_min_i = prodReturns retℚ ws_min_i := by
                    simp only [prodReturns]; congr 1; exact List.map_congr_left fun v _ => hret_q v
                  rw [this, hq]
                have := congrArg (Matrix.map · (Int.castRingHom (ZMod 2))) hZ
                rwa [prodReturns_map_ringHom] at this
              have hq_wmin : q_end i [w_min] = q_end i ws_min_i := by
                apply LinearMap.ext; intro z
                induction z using Submodule.Quotient.induction_on with
                | _ x =>
                  change Submodule.Quotient.mk (⟨(ret₂ w_min * 1).mulVec x.1, _⟩ : F.sub i.succ) =
                    Submodule.Quotient.mk (⟨(prodReturns ret₂ ws_min_i).mulVec x.1, _⟩ : F.sub i.succ)
                  congr 1; apply Subtype.ext
                  change (ret₂ w_min * 1) *ᵥ x.1 = (prodReturns ret₂ ws_min_i) *ᵥ x.1
                  rw [Matrix.mul_one, hret_wmin]
              -- Since `s_fac i + 1 > rank (q_end i [w_min])`, `q_end i [w_min] ∘ y_vec` is linearly dependent!
              have hdep : ¬ LinearIndependent (ZMod 2) (fun j => q_end i [w_min] (y_vec j)) := by
                intro hind
                have hle' : s_fac i + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i [w_min])) := by
                  let f_rng : Fin (s_fac i + 1) → LinearMap.range (q_end i [w_min]) :=
                    fun j => ⟨q_end i [w_min] (y_vec j), ⟨y_vec j, rfl⟩⟩
                  have hf_lin : LinearIndependent (ZMod 2) f_rng :=
                    LinearIndependent.of_comp (LinearMap.range (q_end i [w_min])).subtype hind
                  simpa [Fintype.card_fin] using hf_lin.fintype_card_le_finrank
                rw [hq_wmin, hws_min_rank] at hle'
                omega
              rw [Fintype.linearIndependent_iff] at hdep
              push Not at hdep
              rcases hdep with ⟨coeff, hcoeff_sum, j₀, hj₀⟩
              let y_kill : Vq i := ∑ j : Fin (s_fac i + 1), coeff j • y_vec j
              have hy_kill_ne : y_kill ≠ 0 := by
                intro h0
                exact hj₀ (Fintype.linearIndependent_iff.mp hy_lin coeff h0 j₀)
              have hy_kill_mem : y_kill ∈ LinearMap.range (q_end i wsG) := by
                refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
                rw [← hOrbG_span]; exact Submodule.subset_span (hy_Orb j)
              have hy_kill_zero : q_end i [w_min] y_kill = 0 := by
                dsimp only [y_kill]; rw [map_sum]
                simpa only [map_smul] using hcoeff_sum
              -- Linear readout `L_y : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)`!
              obtain ⟨y_lift, hy_lift⟩ := ((F.sub i.castSucc).comap (F.sub i.succ).subtype).mkQ_surjective y_kill
              obtain ⟨M_c, hMc⟩ := Submodule.exists_isCompl (F.sub i.succ)
              let projW : (Fin k → ZMod 2) →ₗ[ZMod 2] F.sub i.succ :=
                (LinearMap.fst (ZMod 2) (F.sub i.succ) M_c).comp (Submodule.prodEquivOfIsCompl (F.sub i.succ) M_c hMc).symm.toLinearMap
              have hprojW_self : ∀ z : F.sub i.succ, projW z.1 = z := by
                intro z
                have h1 : (Submodule.prodEquivOfIsCompl (F.sub i.succ) M_c hMc) (z, (0 : M_c)) = z.1 := by simp
                dsimp only [projW]; rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← h1]
                simp
              let π_i : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
                bVq.equivFun.toLinearMap.comp (((F.sub i.castSucc).comap (F.sub i.succ).subtype).mkQ.comp projW)
              let L_y : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
                { toFun := fun X => π_i ((Q₂ * X * P₂).mulVec y_lift.1)
                  map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, map_add]
                  map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, map_smul]; rfl }
              have hLy_word : ∀ w : List A, L_y (matrixWord M₂ w) = bVq.equivFun (q_end i [w] y_kill) := by
                intro w
                dsimp only [L_y, LinearMap.coe_mk, AddHom.coe_mk, π_i]
                rw [← hret₂_eq w]
                have hmemW : (ret₂ w).mulVec y_lift.1 ∈ F.sub i.succ := hF_inv_all w i.succ y_lift.1 y_lift.2
                rw [LinearMap.comp_apply, LinearMap.comp_apply, hprojW_self ⟨(ret₂ w).mulVec y_lift.1, hmemW⟩]
                change bVq.equivFun (Submodule.Quotient.mk ⟨(ret₂ w) *ᵥ y_lift.1, hmemW⟩) =
                  bVq.equivFun (q_end i [w] y_kill)
                congr 1
                rw [← hy_lift]
                change Submodule.Quotient.mk (⟨(ret₂ w).mulVec y_lift.1, hmemW⟩ : F.sub i.succ) =
                  Submodule.Quotient.mk (⟨(ret₂ w * 1).mulVec y_lift.1, _⟩ : F.sub i.succ)
                congr 1; apply Subtype.ext
                change (ret₂ w) *ᵥ y_lift.1 = (ret₂ w * 1) *ᵥ y_lift.1
                rw [Matrix.mul_one]
              -- Bound the size of `S_vals := {0} ∪ {L_y (matrixWord M₂ w) | w.length ≤ D}`!
              let S_vals : Finset (Fin m → ZMod 2) :=
                insert 0 (Finset.univ.filter fun v : Fin m → ZMod 2 =>
                  ∃ w : List A, w.length ≤ D ∧ L_y (matrixWord M₂ w) = v)
              have hSvals_ne : S_vals.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
              have hSvals_card : S_vals.card ≤ 1 + (Nat.card CountedSet) ^ (s_fac i + 1) := by
                -- Every `v = L_y (matrixWord M₂ w)` (`|w| ≤ D`) is `bVq.equivFun (∑ j, coeff j • q_end i (w :: wsG ++ ws_S j) x₀)`!
                choose ws_S hwsS_len hwsS_init hwsS_eq using hy_Orb
                have hfin_CS : Finite CountedSet := Finite.of_fintype _
                have : Fintype CountedSet := Fintype.ofFinite CountedSet
                let evalTuple : (Fin (s_fac i + 1) → CountedSet) → (Fin m → ZMod 2) :=
                  fun f => bVq.equivFun (∑ j : Fin (s_fac i + 1), coeff j • (f j).1)
                let F_short : Finset (Fin m → ZMod 2) :=
                  Finset.univ.filter fun v : Fin m → ZMod 2 =>
                    ∃ w : List A, w.length ≤ D ∧ L_y (matrixWord M₂ w) = v
                have hFshort_sub : F_short ⊆ Finset.univ.image evalTuple := by
                  intro v hv
                  rcases (Finset.mem_filter.mp hv).2 with ⟨w, hwD, rfl⟩
                  rw [Finset.mem_image]
                  have hmem_CS : ∀ j : Fin (s_fac i + 1), q_end i [w] (y_vec j) ∈ CountedSet := by
                    intro j
                    refine ⟨[w] ++ wsG ++ ws_S j, ⟨?_, ?_⟩, ?_⟩
                    · simp only [List.length_append, List.length_singleton]
                      have hG_le_m : wsG.length ≤ m := hG_len.trans (by omega)
                      have hS_le_m : (ws_S j).length ≤ m - 1 := hwsS_len j
                      omega
                    · intro u hu
                      rcases List.mem_append.mp hu with hu1 | hu2
                      · rcases List.mem_append.mp hu1 with hu1a | hu1b
                        · simp at hu1a; subst hu1a; exact hwD
                        · exact hG_short u hu1b
                      · exact (hwsS_init j u hu2).trans hd2_le_D
                    · rw [List.append_assoc, hq_end_mul, mul_apply_eq_comp, hwsS_eq j]
                  refine ⟨fun j => ⟨q_end i [w] (y_vec j), hmem_CS j⟩, Finset.mem_univ _, ?_⟩
                  rw [hLy_word w]
                  dsimp only [evalTuple, y_kill]
                  rw [map_sum, map_sum, map_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [map_smul, map_smul, map_smul]
                have hFshort_card : F_short.card ≤ (Nat.card CountedSet) ^ (s_fac i + 1) := by
                  calc F_short.card ≤ (Finset.univ.image evalTuple).card := Finset.card_le_card hFshort_sub
                    _ ≤ (Finset.univ : Finset (Fin (s_fac i + 1) → CountedSet)).card := Finset.card_image_le
                    _ = (Fintype.card CountedSet) ^ (s_fac i + 1) := by simp [Fintype.card_pi]
                    _ = (Nat.card CountedSet) ^ (s_fac i + 1) := by rw [Nat.card_eq_fintype_card]
                calc S_vals.card ≤ 1 + F_short.card := by
                      have hle := Finset.card_insert_le 0 F_short
                      change (insert 0 F_short).card ≤ 1 + F_short.card
                      omega
                  _ ≤ 1 + (Nat.card CountedSet) ^ (s_fac i + 1) := by omega
              -- Apply Lemma 10 (`binary_interpolation`) to the indicator `fun v => if v = 0 then 1 else 0` on `S_vals`!
              let b_deg := Nat.log 2 S_vals.card
              obtain ⟨c_poly, hc_deg, hc_eval⟩ := binary_interpolation S_vals (fun v => if v.1 = 0 then 1 else 0)
              -- Verify `(N ^ 2 + 1) ^ b_deg ≤ D`!
              have hbdeg_le_D : (N ^ 2 + 1) ^ b_deg ≤ D := by
                have hsfac_le_s : s_fac i ≤ s := by
                  rw [← hsum_sfac_eq_s]
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                have hCS_pos : 1 ≤ Nat.card CountedSet := by
                  have hx0_mem : x₀ ∈ CountedSet := ⟨[], ⟨Nat.zero_le _, fun _ hv => absurd hv (List.not_mem_nil)⟩, by rw [hq_end_nil]; rfl⟩
                  have hfin_CS : Finite CountedSet := Finite.of_fintype _
                  have := Fintype.ofFinite CountedSet
                  rw [Nat.card_eq_fintype_card]
                  exact Fintype.card_pos_iff.mpr ⟨⟨x₀, hx0_mem⟩⟩
                have hSvals_exp : (S_vals.card : ℝ) ≤ 2 * Real.exp (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
                  have h1 : (S_vals.card : ℝ) ≤ 1 + (Nat.card CountedSet : ℝ) ^ (s_fac i + 1) := by exact_mod_cast hSvals_card
                  have h2 : (Nat.card CountedSet : ℝ) ^ (s_fac i + 1) ≤ (Nat.card CountedSet : ℝ) ^ (s + 1) :=
                    pow_le_pow_right₀ (by exact_mod_cast hCS_pos) (by omega)
                  have h3 : (Nat.card CountedSet : ℝ) ^ (s + 1) ≤
                      Real.exp (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
                    calc (Nat.card CountedSet : ℝ) ^ (s + 1)
                      _ ≤ (Real.exp (C_1 * (Δ : ℝ) * (logDim d) ^ 2)) ^ (s + 1) :=
                          pow_le_pow_left₀ (Nat.cast_nonneg _) hCounted_card (s + 1)
                      _ = Real.exp (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
                          rw [← Real.exp_natCast_mul]; congr 1; ring
                  have h4 : (1 : ℝ) ≤ Real.exp (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) :=
                    Real.one_le_exp (by positivity)
                  linarith
                have hbdeg_real : (b_deg : ℝ) ≤ C_deg * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 2 := by
                  have h2pow : (2 : ℝ) ^ b_deg ≤ (S_vals.card : ℝ) := by
                    have hne0 : S_vals.card ≠ 0 := Finset.card_ne_zero.mpr hSvals_ne
                    exact_mod_cast Nat.pow_log_le_self 2 hne0
                  have hlog_le : (b_deg : ℝ) * Real.log 2 ≤
                      Real.log 2 + ((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2 := by
                    calc (b_deg : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ b_deg) := (Real.log_pow 2 b_deg).symm
                      _ ≤ Real.log (S_vals.card : ℝ) := Real.log_le_log (by positivity) h2pow
                      _ ≤ Real.log (2 * Real.exp (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2)) :=
                          Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hSvals_ne) hSvals_exp
                      _ = Real.log 2 + ((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2 := by
                          rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
                  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
                    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
                      rw [← Real.exp_natCast_mul]; norm_num
                      exact Real.exp_one_lt_d9.le.trans (by norm_num)
                    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
                  have hlog2_pos : 0 < Real.log 2 := by linarith
                  have h1_le : (1 : ℝ) ≤ 4 * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 2 := by
                    have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
                    have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
                    have hL2 : (1 / 4 : ℝ) ≤ (logDim d) ^ 2 := by nlinarith
                    have hsΔ : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) := by nlinarith
                    nlinarith [hsΔ, hL2]
                  have hdiv : (b_deg : ℝ) ≤ 1 + 2 * (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
                    have hle1 : (b_deg : ℝ) ≤ 1 + (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) / Real.log 2 := by
                      apply sub_nonneg.mp
                      have hsub : 1 + (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) / Real.log 2 - (b_deg : ℝ) =
                          (Real.log 2 + ((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2 - (b_deg : ℝ) * Real.log 2) / Real.log 2 := by
                        field_simp [hlog2_pos.ne']
                      rw [hsub]
                      exact div_nonneg (by linarith) hlog2_pos.le
                    have hle2 : (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) / Real.log 2 ≤
                        2 * (((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2) := by
                      rw [div_le_iff₀ hlog2_pos]
                      have hpos_num : 0 ≤ ((s + 1 : ℕ) : ℝ) * C_1 * (Δ : ℝ) * (logDim d) ^ 2 := by positivity
                      nlinarith [hlog2_half, hpos_num]
                    linarith
                  dsimp only [C_deg]
                  linarith
                have hbase_le : ((N ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (2 * logDim d) := by
                  have hN2 : N ^ 2 + 1 ≤ (2 * d) ^ 2 := by nlinarith
                  calc ((N ^ 2 + 1 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN2
                    _ = Real.exp (((2 : ℕ) : ℝ) * logDim d) := by
                        unfold logDim; rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]; push_cast; ring
                    _ = Real.exp (2 * logDim d) := by norm_num
                have hpow_le : (((N ^ 2 + 1) ^ b_deg : ℕ) : ℝ) ≤
                    Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) := by
                  calc (((N ^ 2 + 1) ^ b_deg : ℕ) : ℝ)
                    _ = ((N ^ 2 + 1 : ℕ) : ℝ) ^ b_deg := by push_cast; rfl
                    _ ≤ (Real.exp (2 * logDim d)) ^ b_deg := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le b_deg
                    _ = Real.exp ((b_deg : ℝ) * (2 * logDim d)) := by rw [← Real.exp_natCast_mul]
                    _ ≤ Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) := by
                        apply Real.exp_le_exp.mpr
                        have hC0_ge : 2 * C_deg ≤ C₀ := le_max_right _ _
                        have h1 := mul_le_mul_of_nonneg_right hbdeg_real (by linarith : 0 ≤ 2 * logDim d)
                        have h2 : (C_deg * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 2) * (2 * logDim d) =
                            (2 * C_deg) * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := by ring
                        have h3 : (2 * C_deg) * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 ≤
                            C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := by gcongr
                        linarith
                exact Nat.cast_le.mp (hpow_le.trans (Nat.le_ceil _))
              -- `w_min` passes the polynomial test (`L_y (matrixWord M₂ w_min) = 0 ∈ S_vals`)!
              have hpass_wmin : (∑ J : Finset (Fin m), c_poly J * sqfreeEval J (L_y (matrixWord M₂ w_min))) = 1 := by
                rw [hLy_word w_min, hy_kill_zero, map_zero]
                simpa using hc_eval ⟨0, Finset.mem_insert_self 0 _⟩
              -- Apply `exists_short_word_passing_sqfreePoly` to get `u : List A` with `u.length ≤ (N^2 + 1)^b_deg ≤ D`!
              obtain ⟨u, hu_len, hu_pass⟩ :=
                exists_short_word_passing_sqfreePoly M₂ L_y c_poly hc_deg w_min hpass_wmin
              have hu_short : u.length ≤ D := hu_len.trans hbdeg_le_D
              -- Since `u.length ≤ D`, `L_y (matrixWord M₂ u) ∈ S_vals`, so `L_y (matrixWord M₂ u) = 0`!
              have hu_mem_Svals : L_y (matrixWord M₂ u) ∈ S_vals :=
                Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_short, rfl⟩)
              have hu_zero : q_end i [u] y_kill = 0 := by
                have hev := hc_eval ⟨L_y (matrixWord M₂ u), hu_mem_Svals⟩
                dsimp only at hev
                rw [hev] at hu_pass
                by_contra hne
                have hLne : L_y (matrixWord M₂ u) ≠ 0 := by
                  rw [hLy_word u]
                  intro h0; exact hne (bVq.equivFun.injective (by simpa using h0))
                rw [ite_eq_right hLne] at hu_pass
                exact zero_ne_one hu_pass
              -- Prepending `u` to `wsG` strictly lowers the rank of `q_end i`!
              have hdrop_rank : Module.finrank (ZMod 2) (LinearMap.range (q_end i (u :: wsG))) <
                  Module.finrank (ZMod 2) (LinearMap.range (q_end i wsG)) := by
                have hcons : u :: wsG = [u] ++ wsG := rfl
                rw [hcons, hq_end_mul]
                -- Restrict `q_end i [u]` to `R_G := range (q_end i wsG)`: its kernel contains `y_kill ≠ 0`!
                let R_G := LinearMap.range (q_end i wsG)
                let φ : R_G →ₗ[ZMod 2] Vq i := (q_end i [u]).comp R_G.subtype
                have hrng_eq : LinearMap.range (q_end i [u] * q_end i wsG) = LinearMap.range φ := by
                  ext z
                  simp only [LinearMap.mem_range, mul_apply_eq_comp, φ, LinearMap.comp_apply,
                    Submodule.coe_subtype]
                  constructor
                  · rintro ⟨a, rfl⟩; exact ⟨⟨q_end i wsG a, ⟨a, rfl⟩⟩, rfl⟩
                  · rintro ⟨⟨_, ⟨a, rfl⟩⟩, rfl⟩; exact ⟨a, rfl⟩
                rw [hrng_eq]
                have hadd : Module.finrank (ZMod 2) (LinearMap.range φ) + Module.finrank (ZMod 2) (LinearMap.ker φ) =
                    Module.finrank (ZMod 2) (LinearMap.range (q_end i wsG)) :=
                  LinearMap.finrank_range_add_finrank_ker φ
                have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker φ) := by
                  have hne : LinearMap.ker φ ≠ ⊥ := by
                    intro hbot
                    have hmem : (⟨y_kill, hy_kill_mem⟩ : R_G) ∈ LinearMap.ker φ := hu_zero
                    rw [hbot, Submodule.mem_bot] at hmem
                    exact hy_kill_ne (congrArg Subtype.val hmem)
                  exact Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
                omega
              refine ⟨u :: wsG, by simp; omega, ?_, by omega⟩
              intro v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hu_short
              · exact hG_short v hv'
        obtain ⟨ws_i, hlen_i, hshort_i, hrank_i⟩ := hstep_fac (m - s_fac i) le_rfl
        exact ⟨ws_i, hlen_i, hshort_i, by omega⟩
    -- Step 4: Concatenate `ws_i` across all composition factors `i : Fin F.len`, take `k`-th power, and lift!
    choose ws_f hws_f_len hws_f_short hws_f_rank using hfactor_kill
    let ws_all : List (List A) := (List.finRange F.len).flatMap ws_f
    have hws_all_len : ws_all.length ≤ k := by
      have hlen_sum : ws_all.length = ∑ i : Fin F.len, (ws_f i).length := by
        dsimp only [ws_all]
        rw [List.length_flatMap]
        have : ((List.finRange F.len).map (fun i => (ws_f i).length)).sum =
            ∑ i : Fin F.len, (ws_f i).length := by
          rw [← Fin.sum_univ_def]
        exact this
      rw [hlen_sum]
      calc ∑ i : Fin F.len, (ws_f i).length
        _ ≤ ∑ i : Fin F.len, (Module.finrank (ZMod 2) (Vq i) - s_fac i) :=
            Finset.sum_le_sum fun i _ => hws_f_len i
        _ ≤ ∑ i : Fin F.len, Module.finrank (ZMod 2) (Vq i) :=
            Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        _ = k := by simpa [Module.finrank_fin_fun] using finrank_flag_sum F
    have hws_all_short : ∀ v ∈ ws_all, v.length ≤ D := by
      intro v hv
      rw [List.mem_flatMap] at hv
      rcases hv with ⟨i, _, hvi⟩
      exact hws_f_short i v hvi
    -- `stableRank (prodReturns retℚ ws_all) ≤ s`!
    have hall_fin : (Set.range fun n : ℕ => (prodReturns retℤ ws_all) ^ n).Finite := by
      have hsub : (Set.range fun n : ℕ => (prodReturns retℤ ws_all) ^ n) ⊆ Sℤ := by
        rintro _ ⟨n, rfl⟩
        dsimp only
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih => rw [pow_succ']; exact hSℤ_mul _ (hprod_mem_Sℤ ws_all) _ ih
      exact hSℤ_fin.subset hsub
    have hsrank_all_eq : stableRank (prodReturns ret₂ ws_all) = stableRank (prodReturns retℚ ws_all) := by
      have h1 := stableRank_mod_two_eq (prodReturns retℤ ws_all) hall_fin
      rw [prodReturns_map_ringHom, prodReturns_map_ringHom] at h1
      have h2 : prodReturns (fun v => (retℤ v).map (Int.castRingHom ℚ)) ws_all = prodReturns retℚ ws_all := by
        simp only [prodReturns]; congr 1; exact List.map_congr_left fun v _ => hret_q v
      rw [h2] at h1; exact h1
    have hsrank_all_le : stableRank (prodReturns retℚ ws_all) ≤ s := by
      rw [← hsrank_all_eq, ← stableRankEnd_mulVecLin, stableRankEnd_flag_sum F _ (hF_inv_prod ws_all),
        ← hsum_sfac_eq_s]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsplit : ∃ l₁ l₂ : List (List A), ws_all = l₁ ++ ws_f i ++ l₂ := by
        rcases List.append_of_mem (List.mem_finRange i) with ⟨a, b, hab⟩
        refine ⟨a.flatMap ws_f, b.flatMap ws_f, ?_⟩
        simp only [ws_all, hab, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rcases hsplit with ⟨l₁, l₂, hl⟩
      calc stableRankEnd (q_end i ws_all)
        _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i ws_all)) := stableRankEnd_le_rank _
        _ = Module.finrank (ZMod 2) (LinearMap.range (q_end i l₁ ∘ₗ (q_end i (ws_f i) ∘ₗ q_end i l₂))) := by
            rw [hl, hq_end_mul, hq_end_mul]; rfl
        _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i (ws_f i) ∘ₗ q_end i l₂)) := by
            rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
        _ ≤ Module.finrank (ZMod 2) (LinearMap.range (q_end i (ws_f i))) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
        _ ≤ s_fac i := hws_f_rank i
    let ws_pow : List (List A) := (List.replicate k ws_all).flatten
    let h' : List A := liftReturnWords h ws_pow
    have hprod_pow : prodReturns retℚ ws_pow = (prodReturns retℚ ws_all) ^ k := by
      have hgen : ∀ m : ℕ, prodReturns retℚ (List.replicate m ws_all).flatten = (prodReturns retℚ ws_all) ^ m := by
        intro m; induction m with
        | zero => simp [prodReturns]
        | succ m ih =>
          rw [List.replicate_succ, List.flatten_cons, prodReturns, List.map_append, List.prod_append, pow_succ']
          exact congrArg ((prodReturns retℚ ws_all) * ·) ih
      exact hgen k
    have hrank' : (matrixWord M h').rank = stableRank (prodReturns retℚ ws_all) := by
      rw [matrixWord_liftReturnWords_eq M h P Q hPQ ws_pow, rank_sandwich_eq hP_rank hQ_rank, hprod_pow]
      rfl
    have hlen_pow : ws_pow.length ≤ 3 * d ^ 2 := by
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      calc k * ws_all.length ≤ d * d := Nat.mul_le_mul hk_le_d (hws_all_len.trans hk_le_d)
        _ ≤ 3 * d ^ 2 := by nlinarith
    have hshort_pow : ∀ v ∈ ws_pow, v.length ≤ D := by
      intro v hv
      rw [List.mem_flatten] at hv
      rcases hv with ⟨l, hl, hvl⟩
      rw [List.mem_replicate] at hl
      exact hws_all_short v (hl.2 ▸ hvl)
    have hlen' : h'.length ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D := by
      have h1 := length_liftReturnWords_le h ws_pow hshort_pow
      calc h'.length ≤ (ws_pow.length + 1) * h.length + ws_pow.length * D := h1
        _ ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D := by gcongr
    exact ⟨h', by omega, hlen'⟩

end SingleBatchDescent

/-! ## Section 3: Batching, Balancing, and Main Theorems (Theorems 3, 1, Corollary 2) -/

section MainTheorems

/-- **Theorem 3 (`thm:ordinary`, `γ = 1`)**:
There is an absolute constant `C > 0` such that for every finite rational matrix action
`M : A → M_d(ℚ)` (`d ≥ 1`) with ordinary minimum rank `s = minRank M`,
`Real.log (1 + shortestMinRankLen M) ≤ C * ordinaryExp d s`.
(When `s = d`, `shortestMinRankLen M = 0` so the left-hand side is `0`.) -/
theorem theorem_ordinary_minRank.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      (Set.range (matrixWord M)).Finite →
      Real.log (1 + (shortestMinRankLen M : ℝ)) ≤ C * ordinaryExp d (minRank M) := by
  obtain ⟨C₀, hC0_ge8, hbatch⟩ := exists_first_cut_batch_step
  refine ⟨max 16 (4 * C₀ + 24), by positivity, ?_⟩
  intro d hd A M hfin
  let s := minRank M
  let b := d - s
  have hs_le_d : s ≤ d := minRank_le_dim M
  by_cases hsd : s = d
  · have h0 : shortestMinRankLen M = 0 := shortestMinRankLen_eq_zero_of_minRank_eq_dim hsd
    rw [h0]; simp only [Nat.cast_zero, add_zero, Real.log_one]
    have hord_nn : 0 ≤ ordinaryExp d s := by
      unfold ordinaryExp
      have hL_nn : 0 ≤ logDim d := (logDim_pos hd).le
      exact le_min (by positivity) (by positivity)
    exact mul_nonneg (by positivity) hord_nn
  · have hlt : s < d := lt_of_le_of_ne hs_le_d hsd
    have hb_pos : 1 ≤ b := by omega
    have hL_pos : 0 < logDim d := logDim_pos hd
    have hL_half : (1 / 2 : ℝ) ≤ logDim d := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
      exact hlog2.trans (logDim_ge_log_two hd)
    -- Elementary bound always gives `log(1 + ℓ_s) ≤ 4 * (b + L)`.
    have helem := elementary_ordinary_minRank_bound hd M hfin hlt
    -- Also prove `log(1 + ℓ_s) ≤ max 16 (4 * C₀ + 24) * (√((s + 1) * b) * L²)`.
    have hsubexp : Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
        max 16 (4 * C₀ + 24) * (Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) * (logDim d) ^ 2) := by
      -- Compare `√(b / (s + 1)) / L` with `1`:
      let target : ℝ := Real.sqrt ((b : ℝ) / ((s + 1 : ℕ) : ℝ)) / logDim d
      by_cases hsmall : target < 1
      · -- Small regime: `b < (s + 1) * L²`, so `b + L ≤ 4 * √((s + 1) * b) * L²`!
        have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
        have hsqrt_lt : Real.sqrt ((b : ℝ) / ((s + 1 : ℕ) : ℝ)) < logDim d := (div_lt_one hL_pos).mp hsmall
        have hb_lt : (b : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (logDim d) ^ 2 := by
          have hsq : (b : ℝ) / ((s + 1 : ℕ) : ℝ) ≤ (logDim d) ^ 2 := by
            have := sq_le_sq' (by linarith [Real.sqrt_nonneg ((b : ℝ) / ((s + 1 : ℕ) : ℝ))]) hsqrt_lt.le
            rwa [Real.sq_sqrt (div_nonneg hb_pos_r.le hs1_pos.le)] at this
          have hmul := (div_le_iff₀ hs1_pos).mp hsq
          linarith
        have hrad : Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) = Real.sqrt (((s + 1 : ℕ) : ℝ) * (b : ℝ)) := by
          push_cast; rfl
        have hb_le_prod : (b : ℝ) ≤ Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) * logDim d := by
          rw [hrad]
          have hsq : (b : ℝ) ^ 2 ≤ (((s + 1 : ℕ) : ℝ) * (b : ℝ)) * (logDim d) ^ 2 := by nlinarith
          have h1 : (b : ℝ) ≤ Real.sqrt ((((s + 1 : ℕ) : ℝ) * (b : ℝ)) * (logDim d) ^ 2) :=
            Real.le_sqrt_of_sq_le hsq
          rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hL_pos.le] at h1
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.mul_pos (Nat.succ_pos s) hb_pos
        have hb_le2 : (b : ℝ) ≤ 2 * (Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) * (logDim d) ^ 2) := by nlinarith
        have hL_le2 : logDim d ≤ 2 * (Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) * (logDim d) ^ 2) := by nlinarith
        have h16 : (16 : ℝ) ≤ max 16 (4 * C₀ + 24) := le_max_left _ _
        have hnn : 0 ≤ Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) * (logDim d) ^ 2 := by positivity
        nlinarith
      · -- Asymptotic regime: `target ≥ 1`, so `Δ := Nat.floor target ≥ 1`!
        push Not at hsmall
        let Δ : ℕ := Nat.floor target
        have hΔ1 : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          dsimp only [Δ] at h0
          have hlt1 : target < 1 := by
            have := Nat.lt_floor_add_one target
            rw [h0] at this; simpa using this
          linarith)
        have hΔ_le : (Δ : ℝ) ≤ target := Nat.floor_le (by linarith)
        have hΔ_ge : target / 2 ≤ (Δ : ℝ) := by
          have h1 : target < (Δ : ℝ) + 1 := Nat.lt_floor_add_one target
          have h2 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
          linarith
        let D : ℕ := Nat.ceil (Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3))
        have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          dsimp only [D] at h0
          have h1 : Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) ≤ 0 := by
            have := Nat.le_ceil (Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3))
            rw [h0] at this; simpa using this
          linarith [Real.exp_pos (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3)])
        -- Iterate `hbatch` at most `T := 1 + b / Δ` times!
        -- Invariant after `t` batches: `∃ h, (matrixWord M h).rank ≤ max s (d - t * Δ) ∧ h.length + D ≤ (4 * d^2)^t * D`.
        have hiter : ∀ t : ℕ, ∃ h : List A,
            (matrixWord M h).rank ≤ max s (d - t * Δ) ∧
            h.length + D ≤ (4 * d ^ 2) ^ t * D := by
          intro t
          induction t with
          | zero =>
            refine ⟨[], ?_, by simp⟩
            simp [matrixWord_nil, Matrix.rank_one, Fintype.card_fin]
          | succ t ih =>
            obtain ⟨h, hrank_le, hlen_le⟩ := ih
            by_cases hdone : (matrixWord M h).rank ≤ s
            · refine ⟨h, le_trans hdone (le_max_left _ _), ?_⟩
              have h4d2 : 1 ≤ 4 * d ^ 2 := by nlinarith
              calc h.length + D ≤ (4 * d ^ 2) ^ t * D := hlen_le
                _ = 1 * ((4 * d ^ 2) ^ t * D) := by ring
                _ ≤ (4 * d ^ 2) * ((4 * d ^ 2) ^ t * D) := Nat.mul_le_mul_right _ h4d2
                _ = (4 * d ^ 2) ^ (t + 1) * D := by rw [pow_succ']; ring
            · have hgt : s < (matrixWord M h).rank := by omega
              obtain ⟨h', hrank', hlen'⟩ := hbatch hd hΔ1 M hfin h rfl hgt
              change h'.length ≤ (3 * d ^ 2 + 1) * h.length + 3 * d ^ 2 * D at hlen'
              refine ⟨h', ?_, ?_⟩
              · have : (matrixWord M h).rank ≤ d - t * Δ := by omega
                have : (matrixWord M h).rank - Δ ≤ d - (t + 1) * Δ := by
                  rw [add_one_mul]; omega
                omega
              · have h1 : h'.length + D ≤ (4 * d ^ 2) * (h.length + D) := by
                  have hd2 : 1 ≤ d ^ 2 := by nlinarith
                  calc h'.length + D ≤ (3 * d ^ 2 + 1) * h.length + (3 * d ^ 2 + 1) * D := by
                        linarith
                    _ = (3 * d ^ 2 + 1) * (h.length + D) := by ring
                    _ ≤ (4 * d ^ 2) * (h.length + D) := Nat.mul_le_mul_right _ (by omega)
                calc h'.length + D ≤ (4 * d ^ 2) * (h.length + D) := h1
                  _ ≤ (4 * d ^ 2) * ((4 * d ^ 2) ^ t * D) := Nat.mul_le_mul_left _ hlen_le
                  _ = (4 * d ^ 2) ^ (t + 1) * D := by rw [pow_succ']; ring
        let T := 1 + b / Δ
        obtain ⟨h_fin, hrank_fin, hlen_fin⟩ := hiter T
        have hT_ge : b ≤ T * Δ := by
          dsimp only [T]
          have hdiv := Nat.div_add_mod b Δ
          have hmod : b % Δ < Δ := Nat.mod_lt b (by omega)
          nlinarith
        have hrank_eq : (matrixWord M h_fin).rank = s := by
          have : d - T * Δ ≤ s := by omega
          exact le_antisymm (by omega) (minRank_le M h_fin)
        have hℓ_le : 1 + shortestMinRankLen M ≤ (4 * d ^ 2) ^ T * D := by
          have h1 := shortestMinRankLen_le hrank_eq
          omega
        -- Take logarithms!
        have hD_le_exp : (D : ℝ) ≤ 2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) := by
          have h1 : (D : ℝ) < Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) + 1 :=
            Nat.ceil_lt_add_one (Real.exp_pos _).le
          have h2 : (1 : ℝ) ≤ Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) :=
            Real.one_le_exp (by positivity)
          linarith
        have h4d2_eq : ((4 * d ^ 2 : ℕ) : ℝ) = ((2 * d : ℕ) : ℝ) ^ 2 := by push_cast; ring
        have hlog_main : Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
            2 * (T : ℝ) * logDim d + Real.log 2 +
            C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := by
          have hle_r : (1 : ℝ) + (shortestMinRankLen M : ℝ) ≤
              (((2 * d : ℕ) : ℝ) ^ 2) ^ T *
              (2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3)) := by
            calc (1 : ℝ) + (shortestMinRankLen M : ℝ)
              _ ≤ ((4 * d ^ 2 : ℕ) : ℝ) ^ T * (D : ℝ) := by exact_mod_cast hℓ_le
              _ = (((2 * d : ℕ) : ℝ) ^ 2) ^ T * (D : ℝ) := by rw [h4d2_eq]
              _ ≤ (((2 * d : ℕ) : ℝ) ^ 2) ^ T *
                  (2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3)) :=
                  mul_le_mul_of_nonneg_left hD_le_exp (by positivity)
          have hp1 : (0 : ℝ) < (((2 * d : ℕ) : ℝ) ^ 2) ^ T := by positivity
          have hp2 : (0 : ℝ) < 2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3) := by positivity
          calc Real.log (1 + (shortestMinRankLen M : ℝ))
            _ ≤ Real.log ((((2 * d : ℕ) : ℝ) ^ 2) ^ T *
                (2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3))) :=
                Real.log_le_log (by positivity) hle_r
            _ = Real.log ((((2 * d : ℕ) : ℝ) ^ 2) ^ T) +
                Real.log (2 * Real.exp (C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3)) :=
                Real.log_mul hp1.ne' hp2.ne'
            _ = 2 * (T : ℝ) * logDim d + Real.log 2 +
                C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := by
                rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
                unfold logDim; push_cast; ring
        -- Bound both terms by `O(√((s + 1) * b) * L²)`!
        let R := Real.sqrt ((((s + 1) * b : ℕ) : ℝ))
        have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
        have hR_ge1 : (1 : ℝ) ≤ R := by
          dsimp only [R]; rw [Real.one_le_sqrt]; exact_mod_cast Nat.mul_pos (Nat.succ_pos s) hb_pos
        have hprod_id : ((s + 1 : ℕ) : ℝ) * target = R / logDim d := by
          dsimp only [target, R]
          rw [← mul_div_assoc]
          congr 1
          rw [Real.sqrt_div hb_pos_r.le]
          have hmul : ((s + 1 : ℕ) : ℝ) = Real.sqrt ((s + 1 : ℕ) : ℝ) * Real.sqrt ((s + 1 : ℕ) : ℝ) :=
            (Real.mul_self_sqrt hs1_pos.le).symm
          conv_lhs => rw [hmul]
          have hne : Real.sqrt ((s + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs1_pos).ne'
          field_simp [hne]
          rw [Real.sqrt_sq (Real.sqrt_nonneg _), Nat.cast_mul, Real.sqrt_mul hs1_pos.le]
          ring
        have hterm2 : C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 ≤ C₀ * (R * (logDim d) ^ 2) := by
          have h1 : ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * target :=
            mul_le_mul_of_nonneg_left hΔ_le hs1_pos.le
          rw [hprod_id] at h1
          have h2 : (((s + 1 : ℕ) : ℝ) * (Δ : ℝ)) * (logDim d) ^ 3 ≤
              (R / logDim d) * (logDim d) ^ 3 := mul_le_mul_of_nonneg_right h1 (by positivity)
          have h3 : (R / logDim d) * (logDim d) ^ 3 = R * (logDim d) ^ 2 := by
            field_simp [hL_pos.ne']
          have h4 := mul_le_mul_of_nonneg_left (h3 ▸ h2) (by linarith : 0 ≤ C₀)
          linarith
        have hterm1 : 2 * (T : ℝ) * logDim d ≤ 8 * (R * (logDim d) ^ 2) := by
          have hT_le : (T : ℝ) ≤ 1 + (b : ℝ) / (Δ : ℝ) := by
            dsimp only [T]; push_cast
            have hdiv : ((b / Δ : ℕ) : ℝ) ≤ (b : ℝ) / (Δ : ℝ) := Nat.cast_div_le
            linarith
          have hb_div_Δ : (b : ℝ) / (Δ : ℝ) ≤ 2 * (R * logDim d) := by
            have htarget_pos : 0 < target := by linarith
            have hdiv1 : (b : ℝ) / (Δ : ℝ) ≤ (b : ℝ) / (target / 2) :=
              div_le_div_of_nonneg_left hb_pos_r.le (by positivity) hΔ_ge
            have hdiv_eq : (b : ℝ) / (target / 2) = 2 * (R * logDim d) := by
              dsimp only [target, R]
              rw [Real.sqrt_div hb_pos_r.le]
              have hne_b : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_pos_r).ne'
              have hne_s : Real.sqrt ((s + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hs1_pos).ne'
              have hsq_b : (b : ℝ) = Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) := (Real.mul_self_sqrt hb_pos_r.le).symm
              conv_lhs => rw [hsq_b]
              field_simp [hne_b, hne_s, hL_pos.ne']
              rw [Real.sqrt_sq (Real.sqrt_nonneg _), Nat.cast_mul, Real.sqrt_mul hs1_pos.le]
              ring
            linarith
          have h1_le : (1 : ℝ) ≤ 2 * (R * logDim d) := by nlinarith
          have hT_bd : (T : ℝ) ≤ 4 * (R * logDim d) := by linarith
          nlinarith
        have hlog2_bd : Real.log 2 ≤ 4 * (R * (logDim d) ^ 2) := by
          have hlog2_le : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hL2 : (1 / 4 : ℝ) ≤ (logDim d) ^ 2 := by nlinarith
          nlinarith
        have hC_ge : C₀ + 12 ≤ max 16 (4 * C₀ + 24) := by
          have : C₀ + 12 ≤ 4 * C₀ + 24 := by linarith
          exact this.trans (le_max_right _ _)
        have hRL2_nn : 0 ≤ R * (logDim d) ^ 2 := by positivity
        calc Real.log (1 + (shortestMinRankLen M : ℝ))
          _ ≤ 2 * (T : ℝ) * logDim d + Real.log 2 + C₀ * ((s + 1 : ℕ) : ℝ) * (Δ : ℝ) * (logDim d) ^ 3 := hlog_main
          _ ≤ (C₀ + 12) * (R * (logDim d) ^ 2) := by linarith
          _ ≤ max 16 (4 * C₀ + 24) * (R * (logDim d) ^ 2) := mul_le_mul_of_nonneg_right hC_ge hRL2_nn
    -- Combine elementary and subexponential bounds into `ordinaryExp d s`!
    unfold ordinaryExp
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ hsubexp
    have h4_le : (4 : ℝ) ≤ max 16 (4 * C₀ + 24) := (by norm_num : (4 : ℝ) ≤ 16).trans (le_max_left _ _)
    exact helem.trans (mul_le_mul_of_nonneg_right h4_le (by positivity))

/-- **Theorem 1 (`thm:main`, `γ = 1`)**:
There exists an absolute constant `C > 0` such that for every finite mortal rational matrix action
`M : A → M_d(ℚ)` (`d ≥ 1`),
`Real.log (1 + shortestZeroLen M) ≤ C * shorterExp d = C * √d * log²(2d)`. -/
theorem theorem_main_shorter.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * shorterExp d := by
  obtain ⟨C, hC_pos, hord⟩ := theorem_ordinary_minRank.{u}
  refine ⟨C, hC_pos, ?_⟩
  intro d hd A M hm
  have hs0 : minRank M = 0 := minRank_eq_zero_of_mortal hm
  have hlen_eq : shortestZeroLen M = shortestMinRankLen M := by
    unfold shortestZeroLen shortestMinRankLen
    congr 1; ext k
    simp only [Set.mem_ofPred_eq, hs0]
    constructor
    · rintro ⟨w, hwlen, hw0⟩; exact ⟨w, hwlen, by rw [hw0, Matrix.rank_zero]⟩
    · rintro ⟨w, hwlen, hwr0⟩
      refine ⟨w, hwlen, ?_⟩
      have hbot : LinearMap.range (matrixWord M w).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin _).trans hwr0)
      ext i j
      have hmem : (matrixWord M w).mulVec (Pi.single j 1) ∈ (⊥ : Submodule ℚ (Fin d → ℚ)) :=
        hbot ▸ ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hi := congrFun hmem i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  rw [hlen_eq]
  have h1 := hord hd M hm.1
  have hord_le : ordinaryExp d (minRank M) ≤ shorterExp d := by
    rw [hs0]; unfold ordinaryExp shorterExp
    calc min (((d - 0 : ℕ) : ℝ) + logDim d) (Real.sqrt ((((0 + 1) * (d - 0) : ℕ) : ℝ)) * (logDim d) ^ 2)
      _ ≤ Real.sqrt ((((0 + 1) * (d - 0) : ℕ) : ℝ)) * (logDim d) ^ 2 := min_le_right _ _
      _ = Real.sqrt (d : ℝ) * (logDim d) ^ 2 := by simp
  exact h1.trans (mul_le_mul_of_nonneg_left hord_le hC_pos.le)

/-- **Theorem 1 (`thm:main`, `γ = 2` Annals variant)**:
`Real.log (1 + shortestZeroLen M) ≤ C * annalsExp d = C * √d * log³(2d)`. -/
theorem theorem_main_annals.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * annalsExp d := by
  obtain ⟨C, hC_pos, hmain⟩ := theorem_main_shorter.{u}
  refine ⟨2 * C, by positivity, ?_⟩
  intro d hd A M hm
  calc Real.log (1 + (shortestZeroLen M : ℝ))
    _ ≤ C * shorterExp d := hmain hd M hm
    _ ≤ C * (2 * annalsExp d) := mul_le_mul_of_nonneg_left (shorterExp_le_two_mul_annalsExp hd) hC_pos.le
    _ = 2 * C * annalsExp d := by ring

/-- **Theorem 3 (`thm:ordinary`, `γ = 2` Annals variant)**:
Same bound as `theorem_ordinary_minRank` with `L³` in the second term. -/
theorem theorem_ordinary_annals.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      (Set.range (matrixWord M)).Finite →
      Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
        C * min (((d - minRank M : ℕ) : ℝ) + logDim d)
          (Real.sqrt ((((minRank M + 1) * (d - minRank M) : ℕ) : ℝ)) * (logDim d) ^ 3) := by
  obtain ⟨C, hC_pos, hord⟩ := theorem_ordinary_minRank.{u}
  refine ⟨2 * C, by positivity, ?_⟩
  intro d hd A M hfin
  have h1 := hord hd M hfin
  have hL_half : (1 / 2 : ℝ) ≤ logDim d := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    exact hlog2.trans (logDim_ge_log_two hd)
  have hle : ordinaryExp d (minRank M) ≤
      2 * min (((d - minRank M : ℕ) : ℝ) + logDim d)
        (Real.sqrt ((((minRank M + 1) * (d - minRank M) : ℕ) : ℝ)) * (logDim d) ^ 3) := by
    unfold ordinaryExp
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ((min_le_left _ _).trans (by linarith [Nat.cast_nonneg (α := ℝ) (d - minRank M), (logDim_pos hd).le])) ?_
    refine (min_le_right _ _).trans ?_
    have hnn : 0 ≤ Real.sqrt ((((minRank M + 1) * (d - minRank M) : ℕ) : ℝ)) * (logDim d) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hL_half hnn
    nlinarith
  calc Real.log (1 + (shortestMinRankLen M : ℝ))
    _ ≤ C * ordinaryExp d (minRank M) := h1
    _ ≤ C * (2 * min _ _) := mul_le_mul_of_nonneg_left hle hC_pos.le
    _ = 2 * C * min _ _ := by ring

/-- **Corollary 2 (`cor:nonnegative`, `γ = 1`)**:
Unconditional `O(√d · log²(2d))` mortality bound for finite entrywise nonnegative real matrix monoids. -/
theorem corollary_nonnegative_shorter.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℝ),
      IsNonnegMatrix M → IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * shorterExp d :=
  corollary_nonnegative_shorter_of_rat.{u} theorem_main_shorter.{u}

/-- **Corollary 2 (`cor:nonnegative`, `γ = 2` Annals variant)**:
Unconditional `O(√d · log³(2d))` mortality bound for finite entrywise nonnegative real matrix monoids. -/
theorem corollary_nonnegative_annals.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℝ),
      IsNonnegMatrix M → IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * annalsExp d := by
  obtain ⟨C, hC_pos, hnn⟩ := corollary_nonnegative_shorter.{u}
  refine ⟨2 * C, by positivity, ?_⟩
  intro d hd A M hpos hm
  calc Real.log (1 + (shortestZeroLen M : ℝ))
    _ ≤ C * shorterExp d := hnn hd M hpos hm
    _ ≤ C * (2 * annalsExp d) := mul_le_mul_of_nonneg_left (shorterExp_le_two_mul_annalsExp hd) hC_pos.le
    _ = 2 * C * annalsExp d := by ring

end MainTheorems

end ShorterSubexpMortality

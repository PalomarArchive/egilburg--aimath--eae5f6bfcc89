module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Hurwitz–Radon Numbers, Complex Clifford Bounds, and Lemma 5

This module provides a 100% elementary, axiom-free formalization of:
- The `2`-adic valuation `v2`, the Hurwitz–Radon function `hurwitzRadon` (`ρ(r)`),
  and the complex Clifford bound `complexCliffordBound` (`2 * v2 r + 2`).
- Anticommuting skew-adjoint involutive families `AnticommSkewFamily 𝕜 r k`:
  `k` matrices `J : Fin k → Matrix (Fin r) (Fin r) 𝕜` with `(J i)ᴴ = -J i`,
  `J i * J i = -1`, and `∀ i ≠ j, J i * J j = -(J j * J i)`.
- **Complex Clifford theorem** (`complex_clifford_upper`, `complex_clifford_exists`):
  `m_ℂ(r) = 2 * v2 r + 2` (upper bound via `j / 2` commuting Hermitian involutions
  `I • (J (2a) * J (2a+1))`; lower bound via Pauli `X, Y, Z` tensor construction
  and block-diagonal direct sum over odd factor).
- **Real Hurwitz–Radon theorem** (`real_hurwitzRadon_upper`, `real_hurwitzRadon_exists`):
  `m_ℝ(r) = ρ(r)` proved purely elementarily (no external representation theory):
  - Upper bound: `v2 = 0` via `(det J₀)² = (-1)^r`; `v2 = 1` via `Quaternion ℝ`-module
    structure (`4 ∣ r`); `v2 = 2` via symmetric involution `S = J₀J₁J₂J₃` restricting to
    `2` operators on `V₊` of dimension `r / 2`; `v2 ≥ 3` via 4 commuting symmetric
    involutions `S₁, S₂, S₃, S₄` giving `16` isomorphic joint eigenspaces (`16 ∣ r`) and
    induction to `(r / 16, k - 8)`.
  - Lower bound: base cases `r = 1, 2, 4, 8`, explicit `16`-fold Bott tensor step,
    and block-diagonal direct sum for odd factors.
- **Lemma 5** (`lemma_5_isometry_diff_bound_real`, `lemma_5_isometry_diff_bound_complex`):
  a family of `p` isometries `D₁, …, Dₚ` on `𝕜^r` whose pairwise differences `Dᵢ - Dⱼ`
  (`i ≠ j`) are also isometries satisfies `p ≤ hurwitzRadon r` (over `ℝ`) and
  `p ≤ complexCliffordBound r` (over `ℂ`).
-/

set_option autoImplicit false

namespace ExactHalfRankMortality

open Matrix

section ValuationsAndBounds

/-- The `2`-adic valuation `ν₂(r)` of `r : ℕ`. -/
def v2 (r : ℕ) : ℕ :=
  padicValNat 2 r

/-- The Hurwitz–Radon number `ρ(r) = 8 * (ν₂(r) / 4) + 2 ^ (ν₂(r) % 4)`. -/
def hurwitzRadon (r : ℕ) : ℕ :=
  8 * (v2 r / 4) + 2 ^ (v2 r % 4)

/-- The complex Clifford bound `m_ℂ(r) = 2 * ν₂(r) + 2`. -/
def complexCliffordBound (r : ℕ) : ℕ :=
  2 * v2 r + 2

@[simp]
lemma v2_zero : v2 0 = 0 := by
  simp [v2, Nat.padicValNat_def]

@[simp]
lemma v2_one : v2 1 = 0 := by
  simp [v2, Nat.padicValNat_def]

@[simp]
lemma v2_two : v2 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [v2, Nat.padicValNat_def]

lemma v2_two_mul {r : ℕ} (hr : 0 < r) : v2 (2 * r) = v2 r + 1 := by
  simpa [v2, Nat.padicValNat_def] using multiplicity_base_mul (by decide : 1 < 2) hr.ne'

lemma v2_pow_two_mul_odd {s k : ℕ} (hk : Odd k) : v2 (2 ^ s * k) = s := by
  have hnot : ¬ 2 ∣ k := by
    intro h
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hk
  have hmul := multiplicity_base_pow_mul (by decide : 1 < 2) hk.pos.ne' s
  simpa [v2, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hnot] using hmul

lemma v2_eq_zero_of_odd {r : ℕ} (hr : Odd r) : v2 r = 0 := by
  simpa using v2_pow_two_mul_odd (s := 0) hr

lemma pow_two_v2_dvd (r : ℕ) : 2 ^ v2 r ∣ r := by
  simp [v2, Nat.padicValNat_def, pow_multiplicity_dvd]

lemma v2_div_two_pow {r s : ℕ} (hr : 0 < r) (hs : s ≤ v2 r) :
    v2 (r / 2 ^ s) = v2 r - s := by
  have hdvd : 2 ^ s ∣ r := (Nat.pow_dvd_pow 2 hs).trans (pow_two_v2_dvd r)
  have hq : 0 < r / 2 ^ s := Nat.div_pos (Nat.le_of_dvd hr hdvd) (Nat.pos_of_ne_zero (by positivity))
  have hmul : r = 2 ^ s * (r / 2 ^ s) := (Nat.mul_div_cancel' hdvd).symm
  have hv := multiplicity_base_pow_mul (by decide : 1 < 2) hq.ne' s
  rw [← hmul] at hv
  simp only [v2, Nat.padicValNat_def] at hv ⊢
  omega

lemma hurwitzRadon_pos (r : ℕ) : 1 ≤ hurwitzRadon r := by
  unfold hurwitzRadon
  have h1 : 1 ≤ 2 ^ (v2 r % 4) := Nat.one_le_pow _ _ (by decide)
  omega

lemma hurwitzRadon_odd {r : ℕ} (hr : Odd r) : hurwitzRadon r = 1 := by
  simp [hurwitzRadon, v2_eq_zero_of_odd hr]

lemma hurwitzRadon_mul_odd {r k : ℕ} (hr : 0 < r) (hk : Odd k) :
    hurwitzRadon (r * k) = hurwitzRadon r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : v2 (r * k) = v2 r := by
    simp only [v2, Nat.padicValNat_def, Nat.multiplicity_mul hr.ne' hk.pos.ne']
    have h0 : multiplicity 2 k = 0 := by
      simpa [v2, Nat.padicValNat_def] using v2_eq_zero_of_odd hk
    omega
  simp [hurwitzRadon, hv]

lemma hurwitzRadon_sixteen_mul {r : ℕ} (hr : 0 < r) :
    hurwitzRadon (16 * r) = hurwitzRadon r + 8 := by
  have hv : v2 (16 * r) = v2 r + 4 := by
    have h := multiplicity_base_pow_mul (by decide : 1 < 2) hr.ne' 4
    have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [h16] at h
    simp only [v2, Nat.padicValNat_def] at h ⊢
    omega
  unfold hurwitzRadon
  rw [hv]
  have hdiv : (v2 r + 4) / 4 = v2 r / 4 + 1 := by omega
  have hmod : (v2 r + 4) % 4 = v2 r % 4 := by omega
  rw [hdiv, hmod]
  omega

lemma complexCliffordBound_mul_odd {r k : ℕ} (hr : 0 < r) (hk : Odd k) :
    complexCliffordBound (r * k) = complexCliffordBound r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : v2 (r * k) = v2 r := by
    simp only [v2, Nat.padicValNat_def, Nat.multiplicity_mul hr.ne' hk.pos.ne']
    have h0 : multiplicity 2 k = 0 := by
      simpa [v2, Nat.padicValNat_def] using v2_eq_zero_of_odd hk
    omega
  simp [complexCliffordBound, hv]

lemma complexCliffordBound_two_mul {r : ℕ} (hr : 0 < r) :
    complexCliffordBound (2 * r) = complexCliffordBound r + 2 := by
  simp [complexCliffordBound, v2_two_mul hr]
  omega

lemma hurwitzRadon_lt_of_v2_lt {a b : ℕ} (h : v2 a < v2 b) :
    hurwitzRadon a < hurwitzRadon b := by
  unfold hurwitzRadon
  set m := v2 a
  set n := v2 b
  have hmono : ∀ k : ℕ, 8 * (k / 4) + 2 ^ (k % 4) < 8 * ((k + 1) / 4) + 2 ^ ((k + 1) % 4) := by
    intro k
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
    · have hk1 : (k + 1) / 4 = k / 4 := by omega
      have hk2 : (k + 1) % 4 = 1 := by omega
      rw [h0, hk1, hk2]; norm_num
    · have hk1 : (k + 1) / 4 = k / 4 := by omega
      have hk2 : (k + 1) % 4 = 2 := by omega
      rw [h1, hk1, hk2]; norm_num
    · have hk1 : (k + 1) / 4 = k / 4 := by omega
      have hk2 : (k + 1) % 4 = 3 := by omega
      rw [h2, hk1, hk2]; norm_num
    · have hk1 : (k + 1) / 4 = k / 4 + 1 := by omega
      have hk2 : (k + 1) % 4 = 0 := by omega
      rw [h3, hk1, hk2]; norm_num; omega
  have hle : ∀ d : ℕ, 8 * (m / 4) + 2 ^ (m % 4) < 8 * ((m + 1 + d) / 4) + 2 ^ ((m + 1 + d) % 4) := by
    intro d
    induction d with
    | zero => simpa using hmono m
    | succ d ih =>
      calc 8 * (m / 4) + 2 ^ (m % 4)
          < 8 * ((m + 1 + d) / 4) + 2 ^ ((m + 1 + d) % 4) := ih
        _ < 8 * ((m + 1 + d + 1) / 4) + 2 ^ ((m + 1 + d + 1) % 4) := hmono (m + 1 + d)
  have hdiff : n = m + 1 + (n - (m + 1)) := by omega
  rw [hdiff]
  exact hle (n - (m + 1))

lemma complexCliffordBound_lt_of_v2_lt {a b : ℕ} (h : v2 a < v2 b) :
    complexCliffordBound a < complexCliffordBound b := by
  unfold complexCliffordBound
  omega

lemma hurwitzRadon_le_complexCliffordBound (r : ℕ) :
    hurwitzRadon r ≤ complexCliffordBound r := by
  unfold hurwitzRadon complexCliffordBound
  have hq : v2 r = 4 * (v2 r / 4) + v2 r % 4 := (Nat.div_add_mod (v2 r) 4).symm
  have hmod : v2 r % 4 < 4 := Nat.mod_lt _ (by decide)
  have hpow : 2 ^ (v2 r % 4) ≤ 2 * (v2 r % 4) + 2 := by
    interval_cases (v2 r % 4) <;> norm_num
  omega

lemma exists_odd_decomp {r : ℕ} (hr : 0 < r) :
    ∃ (s k : ℕ), Odd k ∧ 0 < k ∧ r = 2 ^ s * k ∧ s = v2 r := by
  refine ⟨v2 r, r / 2 ^ v2 r, ?_, ?_, ?_, rfl⟩
  · have hnot : ¬ 2 ∣ r / 2 ^ v2 r := by
      intro hdvd
      have hmul : 2 ^ (v2 r + 1) ∣ r := by
        rw [pow_succ]
        calc 2 ^ v2 r * 2
            ∣ 2 ^ v2 r * (r / 2 ^ v2 r) := Nat.mul_dvd_mul_left _ hdvd
          _ = r := Nat.mul_div_cancel' (pow_two_v2_dvd r)
      have hle : v2 r + 1 ≤ v2 r := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        simpa [v2, Nat.padicValNat_def] using (multiplicity_dvd_iff_le hr.ne').mp hmul
      omega
    exact Nat.not_even_iff_odd.mp (fun he => hnot (even_iff_two_dvd.mp he))
  · exact Nat.div_pos (Nat.le_of_dvd hr (pow_two_v2_dvd r)) (by positivity)
  · exact (Nat.mul_div_cancel' (pow_two_v2_dvd r)).symm

end ValuationsAndBounds

section AnticommFamilies

/-- A family of `k` pairwise anticommuting skew-adjoint operators with square `-1`
on `𝕜^r` (equipped with the standard inner product). -/
structure AnticommSkewFamily (𝕜 : Type*) [RCLike 𝕜] (r k : ℕ) where
  op : Fin k → Matrix (Fin r) (Fin r) 𝕜
  skew : ∀ i : Fin k, (op i)ᴴ = -op i
  sq_neg_one : ∀ i : Fin k, op i * op i = -1
  anticomm : ∀ {i j : Fin k}, i ≠ j → op i * op j = -(op j * op i)

/-- Every operator in an `AnticommSkewFamily` is unitary/orthogonal (`Jᴴ * J = 1`). -/
lemma AnticommSkewFamily.conjTranspose_mul_self {𝕜 : Type*} [RCLike 𝕜] {r k : ℕ}
    (J : AnticommSkewFamily 𝕜 r k) (i : Fin k) :
    (J.op i)ᴴ * J.op i = 1 := by
  rw [J.skew, neg_mul, J.sq_neg_one, neg_neg]

/-- Every operator in an `AnticommSkewFamily` satisfies `J * Jᴴ = 1`. -/
lemma AnticommSkewFamily.mul_conjTranspose_self {𝕜 : Type*} [RCLike 𝕜] {r k : ℕ}
    (J : AnticommSkewFamily 𝕜 r k) (i : Fin k) :
    J.op i * (J.op i)ᴴ = 1 := by
  rw [J.skew, mul_neg, J.sq_neg_one, neg_neg]

/-- Reindexing/restricting an `AnticommSkewFamily` to a subset of indices via an injection. -/
def AnticommSkewFamily.subfamily {𝕜 : Type*} [RCLike 𝕜] {r k l : ℕ}
    (J : AnticommSkewFamily 𝕜 r k) (f : Fin l ↪ Fin k) :
    AnticommSkewFamily 𝕜 r l where
  op i := J.op (f i)
  skew i := J.skew (f i)
  sq_neg_one i := J.sq_neg_one (f i)
  anticomm hij := J.anticomm (f.injective.ne hij)

/-- Conjugating an `AnticommSkewFamily` by a unitary matrix preserves the structure. -/
def AnticommSkewFamily.conjUnitary {𝕜 : Type*} [RCLike 𝕜] {r k : ℕ}
    (U : Matrix (Fin r) (Fin r) 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (J : AnticommSkewFamily 𝕜 r k) :
    AnticommSkewFamily 𝕜 r k where
  op i := U * J.op i * Uᴴ
  skew i := by
    simp [conjTranspose_mul, J.skew, mul_assoc]
  sq_neg_one i := by
    calc (U * J.op i * Uᴴ) * (U * J.op i * Uᴴ)
        = U * (J.op i * (Uᴴ * U) * J.op i) * Uᴴ := by simp only [mul_assoc]
      _ = U * (-1) * Uᴴ := by rw [hU1, mul_one, J.sq_neg_one]
      _ = -1 := by simp [hU2]
  anticomm {i j} hij := by
    calc (U * J.op i * Uᴴ) * (U * J.op j * Uᴴ)
        = U * (J.op i * (Uᴴ * U) * J.op j) * Uᴴ := by simp only [mul_assoc]
      _ = U * (-(J.op j * J.op i)) * Uᴴ := by rw [hU1, mul_one, J.anticomm hij]
      _ = -(U * (J.op j * (Uᴴ * U) * J.op i) * Uᴴ) := by
          rw [hU1, mul_one, Matrix.mul_neg, Matrix.neg_mul]
      _ = -((U * J.op j * Uᴴ) * (U * J.op i * Uᴴ)) := by simp only [mul_assoc]

/-- Block-diagonal direct sum of `m` copies of an `AnticommSkewFamily` on `𝕜^r`,
yielding an `AnticommSkewFamily` on `𝕜^(r * m)` (used to extend constructions by an odd factor). -/
noncomputable def AnticommSkewFamily.directSum {𝕜 : Type*} [RCLike 𝕜] {r m k : ℕ}
    (J : AnticommSkewFamily 𝕜 r k) :
    AnticommSkewFamily 𝕜 (r * m) k where
  op i := (Matrix.blockDiagonal (fun _ : Fin m => J.op i)).reindex
    finProdFinEquiv finProdFinEquiv
  skew := by
    intro i
    rw [Matrix.conjTranspose_reindex, Matrix.blockDiagonal_conjTranspose]
    ext a b
    simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, J.skew]
    split_ifs <;> simp
  sq_neg_one := by
    intro i
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [← Matrix.blockDiagonal_mul]
    have hsq : (fun _ : Fin m => J.op i * J.op i) = fun _ : Fin m => -1 :=
      funext fun _ => J.sq_neg_one i
    rw [hsq]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b :=
        fun heq => h (finProdFinEquiv.symm.injective heq)
      simp only [h, ↓reduceIte, neg_zero]
      split_ifs with h1 h2
      · exfalso; exact hne (Prod.ext h2 h1)
      · simp
      · simp
  anticomm := by
    intro i j hij
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
    have hanti : (fun _ : Fin m => J.op i * J.op j) = fun _ : Fin m => -(J.op j * J.op i) :=
      funext fun _ => J.anticomm hij
    rw [hanti]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.neg_apply, Matrix.blockDiagonal_apply]
    split_ifs <;> simp

end AnticommFamilies

section ComplexClifford

private noncomputable def complexCliffordH {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  if h : 2 * a + 1 < k then
    Complex.I • (J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩)
  else 1

private noncomputable def complexCliffordP {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a : ℕ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((2 : ℂ)⁻¹) • (1 + complexCliffordH J a)

private noncomputable def complexCliffordQ {r k : ℕ} (J : AnticommSkewFamily ℂ r k) :
    ℕ → Matrix (Fin r) (Fin r) ℂ
  | 0 => 1
  | n + 1 => complexCliffordQ J n * complexCliffordP J n

private lemma complexCliffordH_sq {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a : ℕ) :
    complexCliffordH J a * complexCliffordH J a = 1 := by
  unfold complexCliffordH
  by_cases h : 2 * a + 1 < k
  · rw [dite_eq_left h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    have hne : (⟨2 * a, by omega⟩ : Fin k) ≠ ⟨2 * a + 1, h⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h10 := J.anticomm hne.symm
    have h00 := J.sq_neg_one ⟨2 * a, by omega⟩
    have h11 := J.sq_neg_one ⟨2 * a + 1, h⟩
    have hprod : (J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩) *
        (J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩) = -1 := by
      calc (J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩) *
            (J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩)
          = J.op ⟨2 * a, by omega⟩ * (J.op ⟨2 * a + 1, h⟩ * J.op ⟨2 * a, by omega⟩) *
              J.op ⟨2 * a + 1, h⟩ := by simp only [Matrix.mul_assoc]
        _ = J.op ⟨2 * a, by omega⟩ * (-(J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a + 1, h⟩)) *
              J.op ⟨2 * a + 1, h⟩ := by rw [h10]
        _ = -((J.op ⟨2 * a, by omega⟩ * J.op ⟨2 * a, by omega⟩) *
              (J.op ⟨2 * a + 1, h⟩ * J.op ⟨2 * a + 1, h⟩)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [h00, h11]; simp
    rw [hprod, neg_smul, one_smul, neg_neg]
  · rw [dite_eq_right h, Matrix.one_mul]

private lemma complexCliffordH_comm {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a b : ℕ) :
    complexCliffordH J a * complexCliffordH J b = complexCliffordH J b * complexCliffordH J a := by
  by_cases hab : a = b
  · subst hab; rfl
  unfold complexCliffordH
  by_cases ha : 2 * a + 1 < k
  · by_cases hb : 2 * b + 1 < k
    · rw [dite_eq_left ha, dite_eq_left hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul, mul_comm Complex.I Complex.I]
      refine congrArg (fun M => (Complex.I * Complex.I) • M) ?_
      have h1 : (⟨2 * a, by omega⟩ : Fin k) ≠ ⟨2 * b, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h2 : (⟨2 * a, by omega⟩ : Fin k) ≠ ⟨2 * b + 1, hb⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h3 : (⟨2 * a + 1, ha⟩ : Fin k) ≠ ⟨2 * b, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have h4 : (⟨2 * a + 1, ha⟩ : Fin k) ≠ ⟨2 * b + 1, hb⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      set A0 := J.op ⟨2 * a, by omega⟩
      set A1 := J.op ⟨2 * a + 1, ha⟩
      set B0 := J.op ⟨2 * b, by omega⟩
      set B1 := J.op ⟨2 * b + 1, hb⟩
      calc (A0 * A1) * (B0 * B1)
          = A0 * (A1 * B0) * B1 := by simp only [Matrix.mul_assoc]
        _ = A0 * (-(B0 * A1)) * B1 := by rw [J.anticomm h3]
        _ = -((A0 * B0) * (A1 * B1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((-(B0 * A0)) * (-(B1 * A1))) := by rw [J.anticomm h1, J.anticomm h4]
        _ = -(B0 * (A0 * B1) * A1) := by simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
        _ = -(B0 * (-(B1 * A0)) * A1) := by rw [J.anticomm h2]
        _ = (B0 * B1) * (A0 * A1) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    · rw [dite_eq_right hb, Matrix.mul_one, Matrix.one_mul]
  · rw [dite_eq_right ha, Matrix.one_mul, Matrix.mul_one]

private lemma complexCliffordP_idem {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a : ℕ) :
    complexCliffordP J a * complexCliffordP J a = complexCliffordP J a := by
  unfold complexCliffordP
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
    Matrix.one_mul, Matrix.mul_one, complexCliffordH_sq J a]
  have hsum : (1 + 1 * complexCliffordH J a + (complexCliffordH J a + 1) : Matrix (Fin r) (Fin r) ℂ) =
      (2 : ℂ) • (1 + complexCliffordH J a) := by
    rw [Matrix.one_mul, two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

private lemma complexCliffordPH_comm {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (a b : ℕ) :
    complexCliffordP J a * complexCliffordH J b = complexCliffordH J b * complexCliffordP J a := by
  unfold complexCliffordP
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    complexCliffordH_comm J a b]

private lemma complexCliffordQ_comm_H {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (n a : ℕ) :
    complexCliffordQ J n * complexCliffordH J a = complexCliffordH J a * complexCliffordQ J n := by
  induction n with
  | zero => simp [complexCliffordQ]
  | succ n ih =>
    rw [complexCliffordQ, Matrix.mul_assoc, complexCliffordPH_comm J n a,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private lemma complexCliffordQP_comm {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (n a : ℕ) :
    complexCliffordQ J n * complexCliffordP J a = complexCliffordP J a * complexCliffordQ J n := by
  unfold complexCliffordP
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
    complexCliffordQ_comm_H J n a]

private lemma complexCliffordQ_idem {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (n : ℕ) :
    complexCliffordQ J n * complexCliffordQ J n = complexCliffordQ J n := by
  induction n with
  | zero => simp [complexCliffordQ]
  | succ n ih =>
    rw [complexCliffordQ]
    calc (complexCliffordQ J n * complexCliffordP J n) * (complexCliffordQ J n * complexCliffordP J n)
        = complexCliffordQ J n * (complexCliffordP J n * complexCliffordQ J n) * complexCliffordP J n := by
            simp only [Matrix.mul_assoc]
      _ = complexCliffordQ J n * (complexCliffordQ J n * complexCliffordP J n) * complexCliffordP J n := by
            rw [← complexCliffordQP_comm J n n]
      _ = (complexCliffordQ J n * complexCliffordQ J n) * (complexCliffordP J n * complexCliffordP J n) := by
            simp only [Matrix.mul_assoc]
      _ = complexCliffordQ J n * complexCliffordP J n := by rw [ih, complexCliffordP_idem J n]

private lemma complexClifford_J_anticomm_H {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (n : ℕ)
    (hlt : 2 * n + 1 < k) :
    J.op ⟨2 * n, by omega⟩ * complexCliffordH J n =
      -(complexCliffordH J n * J.op ⟨2 * n, by omega⟩) := by
  unfold complexCliffordH
  rw [dite_eq_left hlt, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
  refine congrArg (fun M => Complex.I • M) ?_
  have hne : (⟨2 * n, by omega⟩ : Fin k) ≠ ⟨2 * n + 1, hlt⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hsq := J.sq_neg_one ⟨2 * n, by omega⟩
  have ha := J.anticomm hne
  calc J.op ⟨2 * n, by omega⟩ * (J.op ⟨2 * n, by omega⟩ * J.op ⟨2 * n + 1, hlt⟩)
      = (J.op ⟨2 * n, by omega⟩ * J.op ⟨2 * n, by omega⟩) * J.op ⟨2 * n + 1, hlt⟩ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = -J.op ⟨2 * n + 1, hlt⟩ := by rw [hsq, Matrix.neg_mul, Matrix.one_mul]
    _ = J.op ⟨2 * n + 1, hlt⟩ * (J.op ⟨2 * n, by omega⟩ * J.op ⟨2 * n, by omega⟩) := by
          rw [hsq, Matrix.mul_neg, Matrix.mul_one]
    _ = (J.op ⟨2 * n + 1, hlt⟩ * J.op ⟨2 * n, by omega⟩) * J.op ⟨2 * n, by omega⟩ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (-(J.op ⟨2 * n, by omega⟩ * J.op ⟨2 * n + 1, hlt⟩)) * J.op ⟨2 * n, by omega⟩ := by
          rw [J.anticomm hne.symm]
    _ = -((J.op ⟨2 * n, by omega⟩ * J.op ⟨2 * n + 1, hlt⟩) * J.op ⟨2 * n, by omega⟩) :=
          Matrix.neg_mul _ _

private lemma complexCliffordQ_comm_J {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (m n : ℕ)
    (hm : m ≤ n) (hn : 2 * n + 1 < k) :
    complexCliffordQ J m * J.op ⟨2 * n, by omega⟩ =
      J.op ⟨2 * n, by omega⟩ * complexCliffordQ J m := by
  induction m with
  | zero => simp [complexCliffordQ]
  | succ m ihm =>
    have hm1 : 2 * m + 1 < k := by omega
    have h1 : (⟨2 * m, by omega⟩ : Fin k) ≠ ⟨2 * n, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨2 * m + 1, hm1⟩ : Fin k) ≠ ⟨2 * n, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have hHm : complexCliffordH J m * J.op ⟨2 * n, by omega⟩ =
        J.op ⟨2 * n, by omega⟩ * complexCliffordH J m := by
      unfold complexCliffordH
      rw [dite_eq_left hm1, Matrix.smul_mul, Matrix.mul_smul]
      refine congrArg (fun M => Complex.I • M) ?_
      rw [Matrix.mul_assoc, J.anticomm h2, Matrix.mul_neg,
        ← Matrix.mul_assoc (J.op ⟨2 * m, by omega⟩), J.anticomm h1, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc]
    have hPm : complexCliffordP J m * J.op ⟨2 * n, by omega⟩ =
        J.op ⟨2 * n, by omega⟩ * complexCliffordP J m := by
      unfold complexCliffordP
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hHm]
    rw [complexCliffordQ, Matrix.mul_assoc, hPm, ← Matrix.mul_assoc, ihm (by omega),
      Matrix.mul_assoc]

private lemma complexCliffordQ_trace {r k : ℕ} (J : AnticommSkewFamily ℂ r k) (n : ℕ)
    (hn : 2 * n ≤ k) :
    (2 ^ n : ℂ) * (complexCliffordQ J n).trace = (r : ℂ) := by
  induction n with
  | zero =>
    simp [complexCliffordQ]
  | succ n ih =>
    have hn' : 2 * n ≤ k := by omega
    have hlt : 2 * n + 1 < k := by omega
    set J0 := J.op ⟨2 * n, by omega⟩
    have hcomm_anti := complexClifford_J_anticomm_H J n hlt
    have hcomm_Qn := complexCliffordQ_comm_J J n n (le_refl n) hlt
    have hconj : J0 * (complexCliffordQ J n * complexCliffordH J n) * (-J0) =
        -(complexCliffordQ J n * complexCliffordH J n) := by
      calc J0 * (complexCliffordQ J n * complexCliffordH J n) * (-J0)
          = ((J0 * complexCliffordQ J n) * complexCliffordH J n) * (-J0) := by
              simp only [Matrix.mul_assoc]
        _ = ((complexCliffordQ J n * J0) * complexCliffordH J n) * (-J0) := by
              rw [hcomm_Qn]
        _ = (complexCliffordQ J n * (J0 * complexCliffordH J n)) * (-J0) := by
              simp only [Matrix.mul_assoc]
        _ = (complexCliffordQ J n * (-(complexCliffordH J n * J0))) * (-J0) := by
              rw [hcomm_anti]
        _ = (complexCliffordQ J n * complexCliffordH J n) * (J0 * J0) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = (complexCliffordQ J n * complexCliffordH J n) * (-1) := by rw [J.sq_neg_one]
        _ = -(complexCliffordQ J n * complexCliffordH J n) := by simp
    have htr_QH : (complexCliffordQ J n * complexCliffordH J n).trace = 0 := by
      have h1 := congrArg Matrix.trace hconj
      have hcyc0 : (J0 * (complexCliffordQ J n * complexCliffordH J n) * (-J0)).trace =
          (complexCliffordQ J n * complexCliffordH J n).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.neg_mul, J.sq_neg_one, neg_neg,
          Matrix.one_mul]
      rw [hcyc0, Matrix.trace_neg] at h1
      have h2 : (2 : ℂ) * (complexCliffordQ J n * complexCliffordH J n).trace = 0 := by
        calc (2 : ℂ) * (complexCliffordQ J n * complexCliffordH J n).trace
            = (complexCliffordQ J n * complexCliffordH J n).trace +
                (complexCliffordQ J n * complexCliffordH J n).trace := two_mul _
          _ = (complexCliffordQ J n * complexCliffordH J n).trace +
                -(complexCliffordQ J n * complexCliffordH J n).trace := by rw [← h1]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have htr_succ : (complexCliffordQ J (n + 1)).trace =
        (2 : ℂ)⁻¹ * (complexCliffordQ J n).trace := by
      rw [complexCliffordQ]
      unfold complexCliffordP
      rw [Matrix.mul_smul, Matrix.trace_smul, mul_add, Matrix.mul_one, Matrix.trace_add, htr_QH,
        add_zero, smul_eq_mul]
    rw [pow_succ, htr_succ]
    have hinv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
    calc (2 ^ n : ℂ) * 2 * ((2 : ℂ)⁻¹ * (complexCliffordQ J n).trace)
        = (2 ^ n : ℂ) * (2 * (2 : ℂ)⁻¹) * (complexCliffordQ J n).trace := by ring
      _ = (2 ^ n : ℂ) * 1 * (complexCliffordQ J n).trace := by rw [hinv]
      _ = (2 ^ n : ℂ) * (complexCliffordQ J n).trace := by ring
      _ = (r : ℂ) := ih hn'

/-- Commuting Hermitian involutions `H a = I • (J (2a) * J (2a+1))` extracted from a complex
`AnticommSkewFamily` of size `k`. -/
lemma complex_hermitian_involutions_div_dvd {r k : ℕ} (hr : 0 < r)
    (J : AnticommSkewFamily ℂ r k) :
    2 ^ (k / 2) ∣ r := by
  let _ := hr
  let qLin : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) := Matrix.mulVecLin (complexCliffordQ J (k / 2))
  have hq_idem : IsIdempotentElem qLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, complexCliffordQ_idem]
  have hq_tr : LinearMap.trace ℂ (Fin r → ℂ) qLin =
      (Module.finrank ℂ (LinearMap.range qLin) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range qLin hq_idem).trace
  have hq_tr2 : LinearMap.trace ℂ (Fin r → ℂ) qLin = (complexCliffordQ J (k / 2)).trace := by
    simp [qLin]
  have hpow : (2 ^ (k / 2) : ℂ) * (Module.finrank ℂ (LinearMap.range qLin) : ℂ) = (r : ℂ) := by
    rw [← hq_tr, hq_tr2]
    exact complexCliffordQ_trace J (k / 2) (Nat.mul_div_le k 2)
  have hnat : 2 ^ (k / 2) * Module.finrank ℂ (LinearMap.range qLin) = r := by
    exact_mod_cast hpow
  exact ⟨Module.finrank ℂ (LinearMap.range qLin), hnat.symm⟩

/-- **Complex Clifford upper bound**: at most `2 * ν₂(r) + 1` pairwise anticommuting
skew-adjoint `J² = -I` operators exist on `ℂ^r`, i.e., `k + 1 ≤ complexCliffordBound r`. -/
theorem complex_clifford_upper {r k : ℕ} (hr : 0 < r)
    (J : AnticommSkewFamily ℂ r k) :
    k + 1 ≤ complexCliffordBound r := by
  have hdvd : 2 ^ (k / 2) ∣ r := complex_hermitian_involutions_div_dvd hr J
  have hle : k / 2 ≤ v2 r := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa [v2, Nat.padicValNat_def] using (multiplicity_dvd_iff_le hr.ne').mp hdvd
  unfold complexCliffordBound
  omega

/-- Explicit Pauli matrices `X, Y, Z` over `ℂ` used for the `2^s` Clifford construction. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

open scoped Kronecker in
private lemma pauli_props :
    pauliXᴴ = pauliX ∧ pauliYᴴ = pauliY ∧ pauliZᴴ = pauliZ ∧
    pauliX * pauliX = 1 ∧ pauliY * pauliY = 1 ∧ pauliZ * pauliZ = 1 ∧
    pauliX * pauliY = -(pauliY * pauliX) ∧
    pauliX * pauliZ = -(pauliZ * pauliX) ∧
    pauliY * pauliZ = -(pauliZ * pauliY) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, pauliZ, Matrix.mul_apply]

open scoped Kronecker in
noncomputable def complexCliffordStep {r k : ℕ}
    (prev : AnticommSkewFamily ℂ r k) :
    AnticommSkewFamily ℂ (r * 2) (k + 2) where
  op i :=
    let e := finProdFinEquiv (m := r) (n := 2)
    if h : i.1 < k then
      ((prev.op ⟨i.1, h⟩) ⊗ₖ pauliZ).reindex e e
    else if i.1 = k then
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (Complex.I • pauliX)).reindex e e
    else
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (Complex.I • pauliY)).reindex e e
  skew i := by
    have ⟨hX_h, hY_h, hZ_h, _⟩ := pauli_props
    dsimp only
    by_cases h1 : i.1 < k
    · rw [dite_eq_left h1, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
        prev.skew, hZ_h]
      ext a b; simp [Matrix.reindex_apply]
    · by_cases h2 : i.1 = k
      · rw [dite_eq_right h1, ite_eq_left h2, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hX_h]
        have hc : star Complex.I = -Complex.I := Complex.conj_I
        rw [hc]
        ext a b; simp [Matrix.reindex_apply]
      · rw [dite_eq_right h1, ite_eq_right h2, Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hY_h]
        have hc : star Complex.I = -Complex.I := Complex.conj_I
        rw [hc]
        ext a b; simp [Matrix.reindex_apply]
  sq_neg_one i := by
    have ⟨_, _, _, hX_sq, hY_sq, hZ_sq, _⟩ := pauli_props
    have hone : (1 : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ).reindex finProdFinEquiv
        finProdFinEquiv = (1 : Matrix (Fin (r * 2)) (Fin (r * 2)) ℂ) := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
        EmbeddingLike.apply_eq_iff_eq]
    dsimp only
    by_cases h1 : i.1 < k
    · rw [dite_eq_left h1, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        ← Matrix.mul_kronecker_mul, prev.sq_neg_one, hZ_sq,
        ← neg_one_smul ℂ (1 : Matrix (Fin r) (Fin r) ℂ), Matrix.smul_kronecker,
        Matrix.one_kronecker_one, neg_one_smul]
      change -((1 : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ).reindex finProdFinEquiv
          finProdFinEquiv) = -1
      rw [hone]
    · by_cases h2 : i.1 = k
      · rw [dite_eq_right h1, ite_eq_left h2, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Complex.I_mul_I, hX_sq, neg_smul, one_smul,
          ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.kronecker_smul,
          Matrix.one_kronecker_one, neg_one_smul]
        change -((1 : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ).reindex finProdFinEquiv
            finProdFinEquiv) = -1
        rw [hone]
      · rw [dite_eq_right h1, ite_eq_right h2, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Complex.I_mul_I, hY_sq, neg_smul, one_smul,
          ← neg_one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.kronecker_smul,
          Matrix.one_kronecker_one, neg_one_smul]
        change -((1 : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ).reindex finProdFinEquiv
            finProdFinEquiv) = -1
        rw [hone]
  anticomm {i j} hij := by
    have ⟨_, _, _, _, _, _, hXY, hXZ, hYZ⟩ := pauli_props
    have hval : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    dsimp only
    by_cases hi1 : i.1 < k
    · by_cases hj1 : j.1 < k
      · have hne : (⟨i.1, hi1⟩ : Fin k) ≠ ⟨j.1, hj1⟩ := Fin.ne_of_val_ne hval
        rw [dite_eq_left hi1, dite_eq_left hj1, Matrix.reindex_apply, Matrix.reindex_apply,
          Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, prev.anticomm hne]
        ext a b; simp [Matrix.submatrix_apply]
      · by_cases hj2 : j.1 = k
        · rw [dite_eq_left hi1, dite_eq_right hj1, ite_eq_left hj2, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, hXZ]
          ext a b; simp [Matrix.submatrix_apply]
        · rw [dite_eq_left hi1, dite_eq_right hj1, ite_eq_right hj2, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, hYZ]
          ext a b; simp [Matrix.submatrix_apply]
    · by_cases hi2 : i.1 = k
      · by_cases hj1 : j.1 < k
        · rw [dite_eq_right hi1, ite_eq_left hi2, dite_eq_left hj1, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hXZ]
          ext a b; simp [Matrix.submatrix_apply]
        · have hj2 : j.1 ≠ k := fun e => hval (hi2.trans e.symm)
          rw [dite_eq_right hi1, ite_eq_left hi2, dite_eq_right hj1, ite_eq_right hj2, Matrix.reindex_apply,
            Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, mul_comm Complex.I Complex.I, hXY]
          ext a b; simp [Matrix.submatrix_apply]
      · have hjlt : j.1 ≤ k := by omega
        by_cases hj1 : j.1 < k
        · rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_left hj1, Matrix.reindex_apply, Matrix.reindex_apply,
            Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, hYZ]
          ext a b; simp [Matrix.submatrix_apply]
        · have hj2 : j.1 = k := by omega
          rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_right hj1, ite_eq_left hj2, Matrix.reindex_apply,
            Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, mul_comm Complex.I Complex.I, hXY]
          ext a b; simp [Matrix.submatrix_apply]

noncomputable def complexCliffordPowTwoZero :
    AnticommSkewFamily ℂ (2 ^ 0) (2 * 0 + 1) where
  op _ := !![Complex.I]
  skew _ := by ext a b; fin_cases a; fin_cases b; simp
  sq_neg_one _ := by ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  anticomm {i j} hij := by
    exfalso
    apply hij
    ext
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- Base complex anticommuting Hermitian involutions on `ℂ^(2^s)` of size `2 * s + 1`:
`Z^⊗a ⊗ X ⊗ I`, `Z^⊗a ⊗ Y ⊗ I` (`0 ≤ a < s`), and `Z^⊗s`.
Multiplying each by `Complex.I` gives an `AnticommSkewFamily ℂ (2 ^ s) (2 * s + 1)`. -/
noncomputable def complexCliffordPowTwo (s : ℕ) :
    AnticommSkewFamily ℂ (2 ^ s) (2 * s + 1) :=
  match s with
  | 0 => complexCliffordPowTwoZero
  | s + 1 =>
    have hdim : 2 ^ s * 2 = 2 ^ (s + 1) := (pow_succ 2 s).symm
    have hnum : (2 * s + 1) + 2 = 2 * (s + 1) + 1 := by omega
    hnum ▸ hdim ▸ complexCliffordStep (complexCliffordPowTwo s)

/-- **Complex Clifford existence (lower bound)**: for every `r ≥ 1`, there exist
`complexCliffordBound r - 1 = 2 * v2 r + 1` pairwise anticommuting skew-adjoint
operators with square `-1` on `ℂ^r`. -/
theorem complex_clifford_exists {r : ℕ} (hr : 0 < r) :
    Nonempty (AnticommSkewFamily ℂ r (complexCliffordBound r - 1)) := by
  obtain ⟨s, k, _, _, hr_eq, hs_eq⟩ := exists_odd_decomp hr
  have hbound : complexCliffordBound r - 1 = 2 * s + 1 := by
    unfold complexCliffordBound
    omega
  rw [hbound]
  refine ⟨?_⟩
  have hdim : 2 ^ s * k = r := hr_eq.symm
  exact hdim ▸ (complexCliffordPowTwo s).directSum

end ComplexClifford

section RealHurwitzRadon

/-- Helper for `v2 r = 0` (`Odd r`): over `ℝ`, a matrix `J` with `J² = -1` cannot exist in odd dimension. -/
lemma not_sq_neg_one_of_odd {r : ℕ} (hr : Odd r) (A : Matrix (Fin r) (Fin r) ℝ) :
    A * A ≠ -1 := by
  intro h
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, hr.neg_one_pow] at hdet
  have hsq : 0 ≤ A.det * A.det := mul_self_nonneg A.det
  linarith

/-- Helper for `v2 r = 1` (`r = 2 * odd`): two anticommuting matrices `J₀, J₁` with `J₀² = J₁² = -1`
over `ℝ` turn `Fin r → ℝ` into a `Quaternion ℝ`-module, forcing `4 ∣ r`. -/
lemma four_dvd_of_two_anticomm_sq_neg_one {r : ℕ}
    (J : AnticommSkewFamily ℝ r 2) :
    4 ∣ r := by
  let J0 := J.op 0
  let J1 := J.op 1
  let J2 := J0 * J1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hJ0_sq : J0 * J0 = -1 := J.sq_neg_one 0
  have hJ1_sq : J1 * J1 = -1 := J.sq_neg_one 1
  have hanti : J0 * J1 = -(J1 * J0) := J.anticomm h01
  have hJ1J0 : J1 * J0 = -J2 := by
    dsimp only [J2]
    rw [hanti, neg_neg]
  have hJ2_sq : J2 * J2 = -1 := by
    dsimp only [J2]
    calc (J0 * J1) * (J0 * J1)
        = J0 * (J1 * J0) * J1 := by simp only [Matrix.mul_assoc]
      _ = J0 * (-(J0 * J1)) * J1 := by rw [J.anticomm h01.symm]
      _ = -((J0 * J0) * (J1 * J1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -1 := by rw [hJ0_sq, hJ1_sq]; simp
  have hJ0J2 : J0 * J2 = -J1 := by
    dsimp only [J2]
    rw [← Matrix.mul_assoc, hJ0_sq, Matrix.neg_mul, Matrix.one_mul]
  have hJ2J0 : J2 * J0 = J1 := by
    dsimp only [J2]
    rw [Matrix.mul_assoc, J.anticomm h01.symm, Matrix.mul_neg, ← Matrix.mul_assoc, hJ0_sq,
      Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have hJ1J2 : J1 * J2 = J0 := by
    dsimp only [J2]
    rw [← Matrix.mul_assoc, J.anticomm h01.symm, Matrix.neg_mul, Matrix.mul_assoc, hJ1_sq,
      Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have hJ2J1 : J2 * J1 = -J0 := by
    dsimp only [J2]
    rw [Matrix.mul_assoc, hJ1_sq, Matrix.mul_neg, Matrix.mul_one]
  let φ : Quaternion ℝ →ₐ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    { toFun := fun q => q.re • 1 + q.imI • J0 + q.imJ • J1 + q.imK • J2
      map_one' := by
        change (1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) +
            (0 : ℝ) • J0 + (0 : ℝ) • J1 + (0 : ℝ) • J2 = 1
        simp
      map_zero' := by
        change (0 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) +
            (0 : ℝ) • J0 + (0 : ℝ) • J1 + (0 : ℝ) • J2 = 0
        simp
      map_add' := fun a b => by
        change (a.re + b.re) • 1 + (a.imI + b.imI) • J0 +
            (a.imJ + b.imJ) • J1 + (a.imK + b.imK) • J2 =
            (a.re • 1 + a.imI • J0 + a.imJ • J1 + a.imK • J2) +
            (b.re • 1 + b.imI • J0 + b.imJ • J1 + b.imK • J2)
        simp only [add_smul]
        abel
      map_mul' := fun a b => by
        change (a * b : Quaternion ℝ).re • 1 + (a * b : Quaternion ℝ).imI • J0 +
            (a * b : Quaternion ℝ).imJ • J1 + (a * b : Quaternion ℝ).imK • J2 =
            (a.re • 1 + a.imI • J0 + a.imJ • J1 + a.imK • J2) *
            (b.re • 1 + b.imI • J0 + b.imJ • J1 + b.imK • J2)
        have hre : (a * b : Quaternion ℝ).re =
            a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
          change a.re * b.re + (-1) * a.imI * b.imI + (-1) * a.imJ * b.imJ +
              0 * (-1) * a.imJ * b.imK - (-1) * (-1) * a.imK * b.imK = _
          ring
        have hi : (a * b : Quaternion ℝ).imI =
            a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
          change a.re * b.imI + a.imI * b.re + 0 * a.imI * b.imI - (-1) * a.imJ * b.imK +
              (-1) * a.imK * b.imJ = _
          ring
        have hj : (a * b : Quaternion ℝ).imJ =
            a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
          change a.re * b.imJ + (-1) * a.imI * b.imK + a.imJ * b.re + 0 * a.imJ * b.imI -
              (-1) * a.imK * b.imI = _
          ring
        have hk : (a * b : Quaternion ℝ).imK =
            a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
          change a.re * b.imK + a.imI * b.imJ + 0 * a.imI * b.imK - a.imJ * b.imI +
              a.imK * b.re = _
          ring
        rw [hre, hi, hj, hk]
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.one_mul, Matrix.mul_one, hJ0_sq, hJ1_sq, hJ2_sq, hJ1J0, hJ0J2, hJ2J0, hJ1J2,
          hJ2J1]
        simp only [sub_smul, add_smul, smul_neg]
        module
      commutes' := fun c => by
        change c • (1 : Matrix (Fin r) (Fin r) ℝ) +
            (0 : ℝ) • J0 + (0 : ℝ) • J1 + (0 : ℝ) • J2 =
            algebraMap ℝ (Matrix (Fin r) (Fin r) ℝ) c
        simp [Algebra.algebraMap_eq_smul_one] }
  let : Module (Quaternion ℝ) (Fin r → ℝ) :=
    { smul := fun q v => (φ q) *ᵥ v
      one_smul := fun v => by
        change φ 1 *ᵥ v = v
        rw [map_one, Matrix.one_mulVec]
      mul_smul := fun q1 q2 v => by
        change φ (q1 * q2) *ᵥ v = φ q1 *ᵥ (φ q2 *ᵥ v)
        rw [map_mul, Matrix.mulVec_mulVec]
      smul_zero := fun q => Matrix.mulVec_zero _
      smul_add := fun q u v => Matrix.mulVec_add _ u v
      add_smul := fun q1 q2 v => by
        change φ (q1 + q2) *ᵥ v = φ q1 *ᵥ v + φ q2 *ᵥ v
        rw [map_add, Matrix.add_mulVec]
      zero_smul := fun v => by
        change φ 0 *ᵥ v = 0
        rw [map_zero, Matrix.zero_mulVec] }
  let : IsScalarTower ℝ (Quaternion ℝ) (Fin r → ℝ) :=
    ⟨fun c q v => by
      change φ (c • q) *ᵥ v = c • (φ q *ᵥ v)
      rw [map_smul, Matrix.smul_mulVec]⟩
  have : Module.Free (Quaternion ℝ) (Fin r → ℝ) :=
    Module.Free.of_divisionRing (Quaternion ℝ) (Fin r → ℝ)
  have hmul : Module.finrank ℝ (Quaternion ℝ) * Module.finrank (Quaternion ℝ) (Fin r → ℝ) =
      Module.finrank ℝ (Fin r → ℝ) :=
    Module.finrank_mul_finrank ℝ (Quaternion ℝ) (Fin r → ℝ)
  have hq4 : Module.finrank ℝ (Quaternion ℝ) = 4 :=
    QuaternionAlgebra.finrank_eq_four (-1) 0 (-1)
  have hr_eq : Module.finrank ℝ (Fin r → ℝ) = r := by
    simp
  rw [hq4, hr_eq] at hmul
  exact ⟨Module.finrank (Quaternion ℝ) (Fin r → ℝ), hmul.symm⟩

/-- Symmetric involution subspace splitting: for a symmetric involution `S : Matrix (Fin r) (Fin r) ℝ`
(`Sᵀ = S`, `S * S = 1`), if `J₀` anticommutes with `S` and `J₀² = -1`, then the `+1` and `-1`
eigenspaces of `S` are isomorphic and have equal dimension `r / 2` (so `2 ∣ r`). Moreover, any
`AnticommSkewFamily` commuting with `S` restricts to `AnticommSkewFamily ℝ (r / 2) m` on `V₊`. -/
lemma symmetric_involution_halving {r m : ℕ}
    (S J₀ : Matrix (Fin r) (Fin r) ℝ)
    (hS_symm : Sᵀ = S) (hS_sq : S * S = 1)
    (hJ₀_sq : J₀ * J₀ = -1) (hanti : J₀ * S = -(S * J₀))
    (op : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (hop_skew : ∀ i, (op i)ᴴ = -op i)
    (hop_sq : ∀ i, op i * op i = -1)
    (hop_anti : ∀ {i j}, i ≠ j → op i * op j = -(op j * op i))
    (hop_comm : ∀ i, op i * S = S * op i) :
    2 ∣ r ∧ Nonempty (AnticommSkewFamily ℝ (r / 2) m) := by
  let _ := hS_symm
  let E := EuclideanSpace ℝ (Fin r)
  let sLin : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 S
  let jLin : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 J₀
  have hsLin_sq : ∀ x : E, sLin (sLin x) = x := by
    intro x
    change (Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 S) x = x
    rw [← Matrix.toLpLin_mul, hS_sq, Matrix.toLpLin_one, LinearMap.id_apply]
  have hjLin_sq : ∀ x : E, jLin (jLin x) = -x := by
    intro x
    change (Matrix.toLpLin 2 2 J₀ ∘ₗ Matrix.toLpLin 2 2 J₀) x = -x
    rw [← Matrix.toLpLin_mul, hJ₀_sq, map_neg, Matrix.toLpLin_one, LinearMap.neg_apply,
      LinearMap.id_apply]
  have hantiLin : ∀ x : E, jLin (sLin x) = -(sLin (jLin x)) := by
    intro x
    change (Matrix.toLpLin 2 2 J₀ ∘ₗ Matrix.toLpLin 2 2 S) x =
      -(Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 J₀) x
    rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, hanti, map_neg, LinearMap.neg_apply]
  let Vp : Submodule ℝ E := LinearMap.ker (sLin - LinearMap.id)
  let Vm : Submodule ℝ E := LinearMap.ker (sLin + LinearMap.id)
  have hmem_Vp : ∀ x : E, x ∈ Vp ↔ sLin x = x := by
    intro x
    simp [Vp, LinearMap.mem_ker, sub_eq_zero]
  have hmem_Vm : ∀ x : E, x ∈ Vm ↔ sLin x = -x := by
    intro x
    simp [Vm, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have h_compl : IsCompl Vp Vm := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot, hmem_Vp, hmem_Vm]
      constructor
      · intro ⟨hp, hm⟩
        have hxneg : x = -x := hp.symm.trans hm
        have h2 : (2 : ℝ) • x = 0 := by
          calc (2 : ℝ) • x = x + x := two_smul ℝ x
            _ = x + -x := by conv_rhs => rw [← hxneg]
            _ = 0 := add_neg_cancel x
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      · intro hx; subst hx; simp
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hp_mem : ((2 : ℝ)⁻¹ • (x + sLin x)) ∈ Vp := by
        rw [hmem_Vp, map_smul, map_add, hsLin_sq x, add_comm]
      have hm_mem : ((2 : ℝ)⁻¹ • (x - sLin x)) ∈ Vm := by
        rw [hmem_Vm, map_smul, map_sub, hsLin_sq x, ← smul_neg, neg_sub]
      have hsum : (2 : ℝ)⁻¹ • (x + sLin x) + (2 : ℝ)⁻¹ • (x - sLin x) = x := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
        norm_num
      rw [← hsum]
      exact Submodule.add_mem_sup hp_mem hm_mem
  have h_iso : Vp ≃ₗ[ℝ] Vm :=
    { toFun := fun v => ⟨jLin v.1, by
        rw [hmem_Vm, ← neg_eq_iff_eq_neg.mpr (hantiLin v.1)]
        have hv : sLin v.1 = v.1 := (hmem_Vp v.1).mp v.2
        rw [hv]⟩
      invFun := fun w => ⟨-(jLin w.1), by
        rw [hmem_Vp, map_neg, ← hantiLin w.1]
        have hw : sLin w.1 = -w.1 := (hmem_Vm w.1).mp w.2
        rw [hw, map_neg]⟩
      left_inv := fun v => Subtype.ext (by simp [hjLin_sq])
      right_inv := fun w => Subtype.ext (by simp [hjLin_sq])
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ _ _) }
  have hfin_eq : Module.finrank ℝ Vp = Module.finrank ℝ Vm := h_iso.finrank_eq
  have hfin_sum : Module.finrank ℝ Vp + Module.finrank ℝ Vm = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl h_compl
    have hE : Module.finrank ℝ E = r := by simp [E]
    omega
  have hr_half : 2 * Module.finrank ℝ Vp = r := by omega
  have hdvd : 2 ∣ r := ⟨Module.finrank ℝ Vp, hr_half.symm⟩
  have hdim_eq : Module.finrank ℝ Vp = r / 2 := by omega
  let bVp : OrthonormalBasis (Fin (r / 2)) ℝ Vp :=
    (stdOrthonormalBasis ℝ Vp).reindex (finCongr hdim_eq)
  let hinv_op : ∀ i (x : E), x ∈ Vp → Matrix.toLpLin 2 2 (op i) x ∈ Vp := fun i x hx => by
    rw [hmem_Vp]
    have hcomm : sLin (Matrix.toLpLin 2 2 (op i) x) = Matrix.toLpLin 2 2 (op i) (sLin x) := by
      change (Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 (op i)) x =
        (Matrix.toLpLin 2 2 (op i) ∘ₗ Matrix.toLpLin 2 2 S) x
      rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, hop_comm i]
    rw [hcomm, (hmem_Vp x).mp hx]
  let T_Vp : Fin m → (Vp →ₗ[ℝ] Vp) := fun i => (Matrix.toLpLin 2 2 (op i)).restrict (hinv_op i)
  let restrictOp : Fin m → Matrix (Fin (r / 2)) (Fin (r / 2)) ℝ := fun i =>
    LinearMap.toMatrixOrthonormal bVp (T_Vp i)
  have hT_adj : ∀ i, LinearMap.adjoint (T_Vp i) = -(T_Vp i) := by
    intro i
    refine ((LinearMap.eq_adjoint_iff (-T_Vp i) (T_Vp i)).mpr ?_).symm
    intro u v
    rw [LinearMap.neg_apply, inner_neg_left]
    change -inner ℝ (Matrix.toLpLin 2 2 (op i) u.1 : E) v.1 =
      inner ℝ u.1 (Matrix.toLpLin 2 2 (op i) v.1 : E)
    have hadj : Matrix.toLpLin 2 2 (op i)ᴴ = LinearMap.adjoint (Matrix.toLpLin 2 2 (op i)) :=
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint (op i)
    have hskew_lin : LinearMap.adjoint (Matrix.toLpLin 2 2 (op i)) = -(Matrix.toLpLin 2 2 (op i)) := by
      rw [← hadj, hop_skew i, map_neg]
    calc -inner ℝ (Matrix.toLpLin 2 2 (op i) u.1) v.1
        = inner ℝ ((-Matrix.toLpLin 2 2 (op i)) u.1) v.1 := by simp [inner_neg_left]
      _ = inner ℝ (LinearMap.adjoint (Matrix.toLpLin 2 2 (op i)) u.1) v.1 := by rw [hskew_lin]
      _ = inner ℝ u.1 (Matrix.toLpLin 2 2 (op i) v.1) := LinearMap.adjoint_inner_left _ _ _
  have hT_sq : ∀ i, T_Vp i * T_Vp i = -1 := by
    intro i
    ext1
    apply Subtype.ext
    change Matrix.toLpLin 2 2 (op i) (Matrix.toLpLin 2 2 (op i) _) = -_
    calc Matrix.toLpLin 2 2 (op i) (Matrix.toLpLin 2 2 (op i) _)
        = (Matrix.toLpLin 2 2 (op i) ∘ₗ Matrix.toLpLin 2 2 (op i)) _ := rfl
      _ = (-1 : E →ₗ[ℝ] E) _ := by
          rw [← Matrix.toLpLin_mul, hop_sq i, map_neg, Matrix.toLpLin_one]; rfl
      _ = -_ := rfl
  have hT_anti : ∀ {i j}, i ≠ j → T_Vp i * T_Vp j = -(T_Vp j * T_Vp i) := by
    intro i j hij
    ext1
    apply Subtype.ext
    change Matrix.toLpLin 2 2 (op i) (Matrix.toLpLin 2 2 (op j) _) =
      -(Matrix.toLpLin 2 2 (op j) (Matrix.toLpLin 2 2 (op i) _))
    calc Matrix.toLpLin 2 2 (op i) (Matrix.toLpLin 2 2 (op j) _)
        = (Matrix.toLpLin 2 2 (op i) ∘ₗ Matrix.toLpLin 2 2 (op j)) _ := rfl
      _ = (-(Matrix.toLpLin 2 2 (op j) ∘ₗ Matrix.toLpLin 2 2 (op i))) _ := by
          rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, hop_anti hij, map_neg]
      _ = -(Matrix.toLpLin 2 2 (op j) (Matrix.toLpLin 2 2 (op i) _)) := rfl
  refine ⟨hdvd, ⟨{ op := restrictOp, skew := ?_, sq_neg_one := ?_, anticomm := ?_ }⟩⟩
  · intro i
    dsimp only [restrictOp]
    change (LinearMap.toMatrixOrthonormal bVp (T_Vp i))ᴴ = -LinearMap.toMatrixOrthonormal bVp (T_Vp i)
    rw [← Matrix.star_eq_conjTranspose, ← map_star, LinearMap.star_eq_adjoint, hT_adj i, map_neg]
  · intro i
    dsimp only [restrictOp]
    rw [← map_mul, hT_sq i, map_neg, map_one]
  · intro i j hij
    dsimp only [restrictOp]
    rw [← map_mul, hT_anti hij, map_neg, map_mul]

private lemma swap_anticomm {α : Type*} [InvolutiveNeg α] {x y : α} (h : x = -y) : y = -x :=
  neg_eq_iff_eq_neg.mp h.symm

private lemma invol_of_four {r : ℕ} (A B C D : Matrix (Fin r) (Fin r) ℝ)
    (hAs : Aᴴ = -A) (hBs : Bᴴ = -B) (hCs : Cᴴ = -C) (hDs : Dᴴ = -D)
    (hAsq : A * A = -1) (hBsq : B * B = -1) (hCsq : C * C = -1) (hDsq : D * D = -1)
    (hAB : A * B = -(B * A)) (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A))
    (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B)) (hCD : C * D = -(D * C)) :
    (A * B * C * D)ᵀ = A * B * C * D ∧ (A * B * C * D) * (A * B * C * D) = 1 := by
  have hTr : (A * B * C * D)ᵀ = Dᵀ * Cᵀ * Bᵀ * Aᵀ := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hAt : Aᵀ = -A := hAs
  have hBt : Bᵀ = -B := hBs
  have hCt : Cᵀ = -C := hCs
  have hDt : Dᵀ = -D := hDs
  have hBA : B * A = -(A * B) := swap_anticomm hAB
  have hCA : C * A = -(A * C) := swap_anticomm hAC
  have hCB : C * B = -(B * C) := swap_anticomm hBC
  have hDA : D * A = -(A * D) := swap_anticomm hAD
  have hDB : D * B = -(B * D) := swap_anticomm hBD
  have hDC : D * C = -(C * D) := swap_anticomm hCD
  constructor
  · rw [hTr, hAt, hBt, hCt, hDt]
    calc (-D) * (-C) * (-B) * (-A)
        = (D * C) * (B * A) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = (-(C * D)) * (-(A * B)) := by rw [hDC, hBA]
      _ = C * D * A * B := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = C * (D * A) * B := by simp only [Matrix.mul_assoc]
      _ = C * (-(A * D)) * B := by rw [hDA]
      _ = -(C * A * (D * B)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((-(A * C)) * (-(B * D))) := by rw [hCA, hDB]
      _ = -(A * C * B * D) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(A * (C * B) * D) := by simp only [Matrix.mul_assoc]
      _ = -(A * (-(B * C)) * D) := by rw [hCB]
      _ = A * B * C * D := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  · calc (A * B * C * D) * (A * B * C * D)
        = A * B * C * (D * A) * B * C * D := by simp only [Matrix.mul_assoc]
      _ = A * B * C * (-(A * D)) * B * C * D := by rw [hDA]
      _ = -(A * B * (C * A) * (D * B) * C * D) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(A * B * (-(A * C)) * (-(B * D)) * C * D) := by rw [hCA, hDB]
      _ = -(A * (B * A) * C * B * D * C * D) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = -(A * (-(A * B)) * C * B * D * C * D) := by rw [hBA]
      _ = ((A * A) * B * (C * B) * (D * C) * D) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = (-B * (-(B * C)) * (-(C * D)) * D) := by
            rw [hAsq, hCB, hDC]; simp only [Matrix.neg_mul, Matrix.one_mul]
      _ = -((B * B) * (C * C) * (D * D)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [hBsq, hCsq, hDsq]; simp

private lemma anticomm_four_of_single {r : ℕ} (X A B C D : Matrix (Fin r) (Fin r) ℝ)
    (hXA : X * A = -(A * X)) (hXB : X * B = -(B * X))
    (hXC : X * C = -(C * X)) (hXD : X * D = -(D * X)) :
    X * (A * B * C * D) = (A * B * C * D) * X := by
  calc X * (A * B * C * D)
      = (X * A) * B * C * D := by simp only [Matrix.mul_assoc]
    _ = (-(A * X)) * B * C * D := by rw [hXA]
    _ = -(A * (X * B) * C * D) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(A * (-(B * X)) * C * D) := by rw [hXB]
    _ = A * B * (X * C) * D := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    _ = A * B * (-(C * X)) * D := by rw [hXC]
    _ = -(A * B * C * (X * D)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(A * B * C * (-(D * X))) := by rw [hXD]
    _ = (A * B * C * D) * X := by simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma invol_of_eight {r : ℕ} (J0 J1 J2 J3 J4 J5 J6 J7 : Matrix (Fin r) (Fin r) ℝ)
    (hS1_t : (J0 * J1 * J2 * J3)ᵀ = J0 * J1 * J2 * J3)
    (hS1_sq : (J0 * J1 * J2 * J3) * (J0 * J1 * J2 * J3) = 1)
    (hS2_t : (J4 * J5 * J6 * J7)ᵀ = J4 * J5 * J6 * J7)
    (hS2_sq : (J4 * J5 * J6 * J7) * (J4 * J5 * J6 * J7) = 1)
    (hcomm : (J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7) =
      (J4 * J5 * J6 * J7) * (J0 * J1 * J2 * J3)) :
    ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7))ᵀ =
      (J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7) ∧
    ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)) *
      ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)) = 1 := by
  constructor
  · rw [Matrix.transpose_mul, hS1_t, hS2_t, hcomm]
  · calc ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)) *
          ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7))
        = (J0 * J1 * J2 * J3) * ((J4 * J5 * J6 * J7) * (J0 * J1 * J2 * J3)) *
            (J4 * J5 * J6 * J7) := by simp only [Matrix.mul_assoc]
      _ = (J0 * J1 * J2 * J3) * ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)) *
            (J4 * J5 * J6 * J7) := by rw [hcomm]
      _ = ((J0 * J1 * J2 * J3) * (J0 * J1 * J2 * J3)) *
            ((J4 * J5 * J6 * J7) * (J4 * J5 * J6 * J7)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS1_sq, hS2_sq, Matrix.one_mul]

private lemma anticomm_two_even {r : ℕ} (X A B : Matrix (Fin r) (Fin r) ℝ)
    (hXA : X * A = -(A * X)) (hXB : X * B = -(B * X)) :
    X * (A * B) = (A * B) * X := by
  calc X * (A * B) = (X * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = (-(A * X)) * B := by rw [hXA]
    _ = -(A * (X * B)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(A * (-(B * X))) := by rw [hXB]
    _ = (A * B) * X := by simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma comm_four_overlap2 {r : ℕ} (A B C D E F : Matrix (Fin r) (Fin r) ℝ)
    (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A))
    (hBC : B * C = -(C * B)) (hBD : B * D = -(D * B))
    (hAE : A * E = -(E * A)) (hAF : A * F = -(F * A))
    (hBE : B * E = -(E * B)) (hBF : B * F = -(F * B))
    (hCE : C * E = -(E * C)) (hCF : C * F = -(F * C))
    (hDE : D * E = -(E * D)) (hDF : D * F = -(F * D)) :
    (A * B * C * D) * (A * B * E * F) = (A * B * E * F) * (A * B * C * D) := by
  have hCA : C * A = -(A * C) := swap_anticomm hAC
  have hCB : C * B = -(B * C) := swap_anticomm hBC
  have hDA : D * A = -(A * D) := swap_anticomm hAD
  have hDB : D * B = -(B * D) := swap_anticomm hBD
  have hCD_AB : (C * D) * (A * B) = (A * B) * (C * D) := by
    calc (C * D) * (A * B) = C * (D * (A * B)) := Matrix.mul_assoc _ _ _
      _ = C * ((A * B) * D) := by rw [anticomm_two_even D A B hDA hDB]
      _ = (C * (A * B)) * D := (Matrix.mul_assoc _ _ _).symm
      _ = ((A * B) * C) * D := by rw [anticomm_two_even C A B hCA hCB]
      _ = (A * B) * (C * D) := Matrix.mul_assoc _ _ _
  have hCD_EF : (C * D) * (E * F) = (E * F) * (C * D) := by
    calc (C * D) * (E * F) = C * (D * (E * F)) := Matrix.mul_assoc _ _ _
      _ = C * ((E * F) * D) := by rw [anticomm_two_even D E F hDE hDF]
      _ = (C * (E * F)) * D := (Matrix.mul_assoc _ _ _).symm
      _ = ((E * F) * C) * D := by rw [anticomm_two_even C E F hCE hCF]
      _ = (E * F) * (C * D) := Matrix.mul_assoc _ _ _
  have hAB_EF : (A * B) * (E * F) = (E * F) * (A * B) := by
    calc (A * B) * (E * F) = A * (B * (E * F)) := Matrix.mul_assoc _ _ _
      _ = A * ((E * F) * B) := by rw [anticomm_two_even B E F hBE hBF]
      _ = (A * (E * F)) * B := (Matrix.mul_assoc _ _ _).symm
      _ = ((E * F) * A) * B := by rw [anticomm_two_even A E F hAE hAF]
      _ = (E * F) * (A * B) := Matrix.mul_assoc _ _ _
  calc (A * B * C * D) * (A * B * E * F)
      = (A * B) * ((C * D) * (A * B) * (E * F)) := by simp only [Matrix.mul_assoc]
    _ = (A * B) * ((A * B) * (C * D) * (E * F)) := by rw [hCD_AB]
    _ = ((A * B) * (A * B)) * ((C * D) * (E * F)) := by simp only [Matrix.mul_assoc]
    _ = ((A * B) * (A * B)) * ((E * F) * (C * D)) := by rw [hCD_EF]
    _ = (A * B) * (((A * B) * (E * F)) * (C * D)) := by simp only [Matrix.mul_assoc]
    _ = (A * B) * (((E * F) * (A * B)) * (C * D)) := by rw [hAB_EF]
    _ = (A * B * E * F) * (A * B * C * D) := by simp only [Matrix.mul_assoc]

private lemma comm_four_disjoint {r : ℕ} (A B C D E F G H : Matrix (Fin r) (Fin r) ℝ)
    (hAE : A * E = -(E * A)) (hAF : A * F = -(F * A)) (hAG : A * G = -(G * A)) (hAH : A * H = -(H * A))
    (hBE : B * E = -(E * B)) (hBF : B * F = -(F * B)) (hBG : B * G = -(G * B)) (hBH : B * H = -(H * B))
    (hCE : C * E = -(E * C)) (hCF : C * F = -(F * C)) (hCG : C * G = -(G * C)) (hCH : C * H = -(H * C))
    (hDE : D * E = -(E * D)) (hDF : D * F = -(F * D)) (hDG : D * G = -(G * D)) (hDH : D * H = -(H * D)) :
    (A * B * C * D) * (E * F * G * H) = (E * F * G * H) * (A * B * C * D) := by
  have hA := anticomm_four_of_single A E F G H hAE hAF hAG hAH
  have hB := anticomm_four_of_single B E F G H hBE hBF hBG hBH
  have hC := anticomm_four_of_single C E F G H hCE hCF hCG hCH
  have hD := anticomm_four_of_single D E F G H hDE hDF hDG hDH
  calc (A * B * C * D) * (E * F * G * H)
      = A * B * C * (D * (E * F * G * H)) := Matrix.mul_assoc _ _ _
    _ = A * B * C * ((E * F * G * H) * D) := by rw [hD]
    _ = A * B * (C * (E * F * G * H)) * D := by simp only [Matrix.mul_assoc]
    _ = A * B * ((E * F * G * H) * C) * D := by rw [hC]
    _ = A * (B * (E * F * G * H)) * C * D := by simp only [Matrix.mul_assoc]
    _ = A * ((E * F * G * H) * B) * C * D := by rw [hB]
    _ = (A * (E * F * G * H)) * B * C * D := by simp only [Matrix.mul_assoc]
    _ = ((E * F * G * H) * A) * B * C * D := by rw [hA]
    _ = (E * F * G * H) * (A * B * C * D) := by simp only [Matrix.mul_assoc]

private lemma anticomm_four_odd {r : ℕ} (X A B C D : Matrix (Fin r) (Fin r) ℝ)
    (hXA : X * A = -(A * X)) (hXB : X * B = -(B * X))
    (hXC : X * C = -(C * X)) (hXD : X * D = -(D * X)) :
    (A * B * C * D) * X = X * (A * B * C * D) :=
  (anticomm_four_of_single X A B C D hXA hXB hXC hXD).symm

private lemma anticomm_four_hit {r : ℕ} (A B C D : Matrix (Fin r) (Fin r) ℝ)
    (hAsq : A * A = -1)
    (hAB : A * B = -(B * A)) (hAC : A * C = -(C * A)) (hAD : A * D = -(D * A)) :
    A * (A * B * C * D) = -((A * B * C * D) * A) := by
  have h1 : A * (A * B * C * D) = -(B * C * D) := by
    calc A * (A * B * C * D)
        = (A * A) * (B * C * D) := by simp only [Matrix.mul_assoc]
      _ = -(B * C * D) := by rw [hAsq, Matrix.neg_mul, Matrix.one_mul]
  have h2 : (A * B * C * D) * A = B * C * D := by
    calc (A * B * C * D) * A
        = A * (B * C * (D * A)) := by simp only [Matrix.mul_assoc]
      _ = A * (B * C * (-(A * D))) := by rw [swap_anticomm hAD]
      _ = -(A * (B * (C * A) * D)) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -(A * (B * (-(A * C)) * D)) := by rw [swap_anticomm hAC]
      _ = A * ((B * A) * C * D) := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = A * ((-(A * B)) * C * D) := by rw [swap_anticomm hAB]
      _ = -((A * A) * (B * C * D)) := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = B * C * D := by rw [hAsq, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  rw [h1, h2]

private lemma submodule_involution_halving {r : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (S W : Matrix (Fin r) (Fin r) ℝ)
    (hS_sq : S * S = 1) (hW_sq : W * W = -1) (hanti : W * S = -(S * W))
    (hSU : ∀ x ∈ U, Matrix.toLpLin 2 2 S x ∈ U)
    (hWU : ∀ x ∈ U, Matrix.toLpLin 2 2 W x ∈ U) :
    2 * Module.finrank ℝ ↥(U ⊓ LinearMap.ker (Matrix.toLpLin 2 2 S - LinearMap.id)) =
      Module.finrank ℝ U := by
  let E := EuclideanSpace ℝ (Fin r)
  let sLin : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 S
  let wLin : E →ₗ[ℝ] E := Matrix.toLpLin 2 2 W
  have hsLin_sq : ∀ x : E, sLin (sLin x) = x := fun x => by
    change (Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 S) x = x
    rw [← Matrix.toLpLin_mul, hS_sq, Matrix.toLpLin_one, LinearMap.id_apply]
  have hwLin_sq : ∀ x : E, wLin (wLin x) = -x := fun x => by
    change (Matrix.toLpLin 2 2 W ∘ₗ Matrix.toLpLin 2 2 W) x = -x
    rw [← Matrix.toLpLin_mul, hW_sq, map_neg, Matrix.toLpLin_one, LinearMap.neg_apply,
      LinearMap.id_apply]
  have hantiLin : ∀ x : E, wLin (sLin x) = -(sLin (wLin x)) := fun x => by
    change (Matrix.toLpLin 2 2 W ∘ₗ Matrix.toLpLin 2 2 S) x =
      -(Matrix.toLpLin 2 2 S ∘ₗ Matrix.toLpLin 2 2 W) x
    rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, hanti, map_neg, LinearMap.neg_apply]
  let Up : Submodule ℝ E := U ⊓ LinearMap.ker (sLin - LinearMap.id)
  let Um : Submodule ℝ E := U ⊓ LinearMap.ker (sLin + LinearMap.id)
  have hmem_Up : ∀ x : E, x ∈ Up ↔ x ∈ U ∧ sLin x = x := by
    intro x
    simp [Up, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  have hmem_Um : ∀ x : E, x ∈ Um ↔ x ∈ U ∧ sLin x = -x := by
    intro x
    simp [Um, Submodule.mem_inf, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have h_disj : Disjoint Up Um := by
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, hmem_Up, hmem_Um]
    constructor
    · intro ⟨⟨_, hp⟩, ⟨_, hm⟩⟩
      have hxneg : x = -x := hp.symm.trans hm
      have h2 : (2 : ℝ) • x = 0 := by
        calc (2 : ℝ) • x = x + x := two_smul ℝ x
          _ = x + -x := by conv_rhs => rw [← hxneg]
          _ = 0 := add_neg_cancel x
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro hx; subst hx; simp
  have h_sup : Up ⊔ Um = U := by
    apply le_antisymm
    · exact sup_le inf_le_left inf_le_left
    · intro x hx
      have hp_mem : ((2 : ℝ)⁻¹ • (x + sLin x)) ∈ Up := by
        rw [hmem_Up]
        refine ⟨U.smul_mem _ (U.add_mem hx (hSU x hx)), ?_⟩
        rw [map_smul, map_add, hsLin_sq x, add_comm]
      have hm_mem : ((2 : ℝ)⁻¹ • (x - sLin x)) ∈ Um := by
        rw [hmem_Um]
        refine ⟨U.smul_mem _ (U.sub_mem hx (hSU x hx)), ?_⟩
        rw [map_smul, map_sub, hsLin_sq x, ← smul_neg, neg_sub]
      have hsum : (2 : ℝ)⁻¹ • (x + sLin x) + (2 : ℝ)⁻¹ • (x - sLin x) = x := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
        norm_num
      rw [← hsum]
      exact Submodule.add_mem_sup hp_mem hm_mem
  have h_iso : Up ≃ₗ[ℝ] Um :=
    { toFun := fun v => ⟨wLin v.1, by
        rw [hmem_Um]
        have hv := (hmem_Up v.1).mp v.2
        refine ⟨hWU v.1 hv.1, ?_⟩
        rw [← neg_eq_iff_eq_neg.mpr (hantiLin v.1)]
        rw [hv.2]⟩
      invFun := fun w => ⟨-(wLin w.1), by
        rw [hmem_Up]
        have hw := (hmem_Um w.1).mp w.2
        refine ⟨U.neg_mem (hWU w.1 hw.1), ?_⟩
        rw [map_neg, ← hantiLin w.1]
        rw [hw.2, map_neg]⟩
      left_inv := fun v => Subtype.ext (by simp [hwLin_sq])
      right_inv := fun w => Subtype.ext (by simp [hwLin_sq])
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (map_smul _ _ _) }
  have hdim_sum : Module.finrank ℝ Up + Module.finrank ℝ Um = Module.finrank ℝ U := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq Up Um
    rw [h_sup, h_disj.eq_bot, finrank_bot, add_zero] at hmod
    exact hmod.symm
  have hdim_eq : Module.finrank ℝ Up = Module.finrank ℝ Um := h_iso.finrank_eq
  change 2 * Module.finrank ℝ Up = Module.finrank ℝ U
  omega

private lemma prod_two_sq_neg_one {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℝ)
    (hAsq : A * A = -1) (hBsq : B * B = -1) (hAB : A * B = -(B * A)) :
    (A * B) * (A * B) = -1 := by
  calc (A * B) * (A * B)
      = A * (B * A) * B := by simp only [Matrix.mul_assoc]
    _ = A * (-(A * B)) * B := by rw [swap_anticomm hAB]
    _ = -((A * A) * (B * B)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -1 := by rw [hAsq, hBsq]; simp

private lemma prod_two_anticomm_four {r : ℕ} (X Y A B C D : Matrix (Fin r) (Fin r) ℝ)
    (hX_comm : X * (A * B * C * D) = (A * B * C * D) * X)
    (hY_anti : Y * (A * B * C * D) = -((A * B * C * D) * Y)) :
    (X * Y) * (A * B * C * D) = -((A * B * C * D) * (X * Y)) := by
  calc (X * Y) * (A * B * C * D)
      = X * (Y * (A * B * C * D)) := Matrix.mul_assoc _ _ _
    _ = X * (-((A * B * C * D) * Y)) := by rw [hY_anti]
    _ = -((X * (A * B * C * D)) * Y) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(((A * B * C * D) * X) * Y) := by rw [hX_comm]
    _ = -((A * B * C * D) * (X * Y)) := by simp only [Matrix.mul_assoc]

private lemma prod_two_comm_four {r : ℕ} (X Y S : Matrix (Fin r) (Fin r) ℝ)
    (hX : X * S = -(S * X)) (hY : Y * S = -(S * Y)) :
    (X * Y) * S = S * (X * Y) := by
  calc (X * Y) * S = X * (Y * S) := Matrix.mul_assoc _ _ _
    _ = X * (-(S * Y)) := by rw [hY]
    _ = -((X * S) * Y) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((-(S * X)) * Y) := by rw [hX]
    _ = S * (X * Y) := by simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- **General Bott-periodicity step (k ≥ 8):** Given `AnticommSkewFamily ℝ r k` with `k ≥ 8`,
the 4 pairwise commuting symmetric involutions
`S₁ = J₀J₁J₂J₃`, `S₂ = J₀J₁J₄J₅`, `S₃ = J₀J₂J₄J₆`, `S₄ = J₀J₁J₂J₃J₄J₅J₆J₇`
split `ℝ^r` into `16` isomorphic joint eigenspaces, forcing `16 ∣ r`, and `J₈, …, J_{k-1}`
restrict to `AnticommSkewFamily ℝ (r / 16) (k - 8)`. -/
lemma hurwitzRadon_step_eight {r k : ℕ} (hk : 8 ≤ k)
    (J : AnticommSkewFamily ℝ r k) :
    16 ∣ r ∧ Nonempty (AnticommSkewFamily ℝ (r / 16) (k - 8)) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let i3 : Fin k := ⟨3, by omega⟩
  let i4 : Fin k := ⟨4, by omega⟩
  let i5 : Fin k := ⟨5, by omega⟩
  let i6 : Fin k := ⟨6, by omega⟩
  let i7 : Fin k := ⟨7, by omega⟩
  let J0 := J.op i0; let J1 := J.op i1; let J2 := J.op i2; let J3 := J.op i3
  let J4 := J.op i4; let J5 := J.op i5; let J6 := J.op i6; let J7 := J.op i7
  have hne : ∀ a b : Fin k, a.1 ≠ b.1 → a ≠ b := fun _ _ h e => h (congrArg Fin.val e)
  have h01 := J.anticomm (hne i0 i1 (by dsimp [i0, i1]; omega))
  have h02 := J.anticomm (hne i0 i2 (by dsimp [i0, i2]; omega))
  have h03 := J.anticomm (hne i0 i3 (by dsimp [i0, i3]; omega))
  have h04 := J.anticomm (hne i0 i4 (by dsimp [i0, i4]; omega))
  have h05 := J.anticomm (hne i0 i5 (by dsimp [i0, i5]; omega))
  have h06 := J.anticomm (hne i0 i6 (by dsimp [i0, i6]; omega))
  have h07 := J.anticomm (hne i0 i7 (by dsimp [i0, i7]; omega))
  have h12 := J.anticomm (hne i1 i2 (by dsimp [i1, i2]; omega))
  have h13 := J.anticomm (hne i1 i3 (by dsimp [i1, i3]; omega))
  have h14 := J.anticomm (hne i1 i4 (by dsimp [i1, i4]; omega))
  have h15 := J.anticomm (hne i1 i5 (by dsimp [i1, i5]; omega))
  have h16 := J.anticomm (hne i1 i6 (by dsimp [i1, i6]; omega))
  have h17 := J.anticomm (hne i1 i7 (by dsimp [i1, i7]; omega))
  have h23 := J.anticomm (hne i2 i3 (by dsimp [i2, i3]; omega))
  have h24 := J.anticomm (hne i2 i4 (by dsimp [i2, i4]; omega))
  have h25 := J.anticomm (hne i2 i5 (by dsimp [i2, i5]; omega))
  have h26 := J.anticomm (hne i2 i6 (by dsimp [i2, i6]; omega))
  have h27 := J.anticomm (hne i2 i7 (by dsimp [i2, i7]; omega))
  have h34 := J.anticomm (hne i3 i4 (by dsimp [i3, i4]; omega))
  have h35 := J.anticomm (hne i3 i5 (by dsimp [i3, i5]; omega))
  have h36 := J.anticomm (hne i3 i6 (by dsimp [i3, i6]; omega))
  have h37 := J.anticomm (hne i3 i7 (by dsimp [i3, i7]; omega))
  have h45 := J.anticomm (hne i4 i5 (by dsimp [i4, i5]; omega))
  have h46 := J.anticomm (hne i4 i6 (by dsimp [i4, i6]; omega))
  have h47 := J.anticomm (hne i4 i7 (by dsimp [i4, i7]; omega))
  have h56 := J.anticomm (hne i5 i6 (by dsimp [i5, i6]; omega))
  have h57 := J.anticomm (hne i5 i7 (by dsimp [i5, i7]; omega))
  have h67 := J.anticomm (hne i6 i7 (by dsimp [i6, i7]; omega))
  have hS1 := invol_of_four J0 J1 J2 J3 (J.skew i0) (J.skew i1) (J.skew i2) (J.skew i3)
      (J.sq_neg_one i0) (J.sq_neg_one i1) (J.sq_neg_one i2) (J.sq_neg_one i3)
      h01 h02 h03 h12 h13 h23
  have hS2 := invol_of_four J0 J1 J4 J5 (J.skew i0) (J.skew i1) (J.skew i4) (J.skew i5)
      (J.sq_neg_one i0) (J.sq_neg_one i1) (J.sq_neg_one i4) (J.sq_neg_one i5)
      h01 h04 h05 h14 h15 h45
  have hS3 := invol_of_four J0 J2 J4 J6 (J.skew i0) (J.skew i2) (J.skew i4) (J.skew i6)
      (J.sq_neg_one i0) (J.sq_neg_one i2) (J.sq_neg_one i4) (J.sq_neg_one i6)
      h02 h04 h06 h24 h26 h46
  have hS4_half := invol_of_four J4 J5 J6 J7 (J.skew i4) (J.skew i5) (J.skew i6) (J.skew i7)
      (J.sq_neg_one i4) (J.sq_neg_one i5) (J.sq_neg_one i6) (J.sq_neg_one i7)
      h45 h46 h47 h56 h57 h67
  have hcomm_03_47 : (J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7) =
      (J4 * J5 * J6 * J7) * (J0 * J1 * J2 * J3) :=
    comm_four_disjoint J0 J1 J2 J3 J4 J5 J6 J7
      h04 h05 h06 h07 h14 h15 h16 h17 h24 h25 h26 h27 h34 h35 h36 h37
  have hS4 := invol_of_eight J0 J1 J2 J3 J4 J5 J6 J7 hS1.1 hS1.2 hS4_half.1 hS4_half.2 hcomm_03_47
  let S1 := J0 * J1 * J2 * J3
  let S2 := J0 * J1 * J4 * J5
  let S3 := J0 * J2 * J4 * J6
  let S4 := (J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)
  have hS1_S2 : S1 * S2 = S2 * S1 :=
    comm_four_overlap2 J0 J1 J2 J3 J4 J5 h02 h03 h12 h13 h04 h05 h14 h15 h24 h25 h34 h35
  have hS1_S3 : S1 * S3 = S3 * S1 := by
    have h21 : J2 * J1 = -(J1 * J2) := swap_anticomm h12
    have hS1_swap : S1 = -(J0 * J2 * J1 * J3) := by
      dsimp only [S1]
      calc J0 * J1 * J2 * J3 = J0 * (J1 * J2) * J3 := by simp only [Matrix.mul_assoc]
        _ = J0 * (-(J2 * J1)) * J3 := by rw [h12]
        _ = -(J0 * J2 * J1 * J3) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hcomm' := comm_four_overlap2 J0 J2 J1 J3 J4 J6 h01 h03 h21 h23 h04 h06 h24 h26 h14 h16 h34 h36
    rw [hS1_swap, Matrix.neg_mul, Matrix.mul_neg, hcomm']
  have hS2_S3 : S2 * S3 = S3 * S2 := by
    have h41 : J4 * J1 = -(J1 * J4) := swap_anticomm h14
    have h42 : J4 * J2 = -(J2 * J4) := swap_anticomm h24
    have h52 : J5 * J2 = -(J2 * J5) := swap_anticomm h25
    have hS2_swap : S2 = -(J0 * J4 * J1 * J5) := by
      dsimp only [S2]
      calc J0 * J1 * J4 * J5 = J0 * (J1 * J4) * J5 := by simp only [Matrix.mul_assoc]
        _ = J0 * (-(J4 * J1)) * J5 := by rw [h14]
        _ = -(J0 * J4 * J1 * J5) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hS3_swap : S3 = -(J0 * J4 * J2 * J6) := by
      dsimp only [S3]
      calc J0 * J2 * J4 * J6 = J0 * (J2 * J4) * J6 := by simp only [Matrix.mul_assoc]
        _ = J0 * (-(J4 * J2)) * J6 := by rw [h24]
        _ = -(J0 * J4 * J2 * J6) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have hcomm' := comm_four_overlap2 J0 J4 J1 J5 J2 J6 h01 h05 h41 h45 h02 h06 h42 h46 h12 h16 h52 h56
    rw [hS2_swap, hS3_swap]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hcomm']
  have hS1_S4 : S1 * S4 = S4 * S1 := by
    dsimp only [S1, S4]
    calc (J0 * J1 * J2 * J3) * ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7))
        = ((J0 * J1 * J2 * J3) * (J0 * J1 * J2 * J3)) * (J4 * J5 * J6 * J7) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = J4 * J5 * J6 * J7 := by rw [hS1.2, Matrix.one_mul]
      _ = (J4 * J5 * J6 * J7) * ((J0 * J1 * J2 * J3) * (J0 * J1 * J2 * J3)) := by
            rw [hS1.2, Matrix.mul_one]
      _ = ((J4 * J5 * J6 * J7) * (J0 * J1 * J2 * J3)) * (J0 * J1 * J2 * J3) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = ((J0 * J1 * J2 * J3) * (J4 * J5 * J6 * J7)) * (J0 * J1 * J2 * J3) := by
            rw [hcomm_03_47]
  have hS2_S4 : S2 * S4 = S4 * S2 := by
    have hS45 : S2 * (J4 * J5 * J6 * J7) = (J4 * J5 * J6 * J7) * S2 := by
      have h60 : J6 * J0 = -(J0 * J6) := swap_anticomm h06
      have h70 : J7 * J0 = -(J0 * J7) := swap_anticomm h07
      have h61 : J6 * J1 = -(J1 * J6) := swap_anticomm h16
      have h71 : J7 * J1 = -(J1 * J7) := swap_anticomm h17
      have h64 : J6 * J4 = -(J4 * J6) := swap_anticomm h46
      have h74 : J7 * J4 = -(J4 * J7) := swap_anticomm h47
      have h65 : J6 * J5 = -(J5 * J6) := swap_anticomm h56
      have h75 : J7 * J5 = -(J5 * J7) := swap_anticomm h57
      have h40 : J4 * J0 = -(J0 * J4) := swap_anticomm h04
      have h41 : J4 * J1 = -(J1 * J4) := swap_anticomm h14
      have h50 : J5 * J0 = -(J0 * J5) := swap_anticomm h05
      have h51 : J5 * J1 = -(J1 * J5) := swap_anticomm h15
      have hS2_swap : S2 = J4 * J5 * J0 * J1 := by
        dsimp only [S2]
        have h04' : J0 * J4 = -(J4 * J0) := h04
        have h05' : J0 * J5 = -(J5 * J0) := h05
        have h14' : J1 * J4 = -(J4 * J1) := h14
        have h15' : J1 * J5 = -(J5 * J1) := h15
        calc J0 * J1 * J4 * J5
            = (J0 * J1) * (J4 * J5) := Matrix.mul_assoc _ _ _
          _ = J0 * (J1 * (J4 * J5)) := Matrix.mul_assoc _ _ _
          _ = J0 * ((J4 * J5) * J1) := by rw [anticomm_two_even J1 J4 J5 h14' h15']
          _ = (J0 * (J4 * J5)) * J1 := (Matrix.mul_assoc _ _ _).symm
          _ = ((J4 * J5) * J0) * J1 := by rw [anticomm_two_even J0 J4 J5 h04' h05']
          _ = J4 * J5 * J0 * J1 := by simp only [Matrix.mul_assoc]
      rw [hS2_swap]
      exact comm_four_overlap2 J4 J5 J0 J1 J6 J7 h40 h41 h50 h51 h46 h47 h56 h57 h06 h07 h16 h17
    dsimp only [S4]
    calc S2 * (S1 * (J4 * J5 * J6 * J7))
        = (S2 * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * S2) * (J4 * J5 * J6 * J7) := by rw [hS1_S2]
      _ = S1 * (S2 * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * ((J4 * J5 * J6 * J7) * S2) := by rw [hS45]
      _ = (S1 * (J4 * J5 * J6 * J7)) * S2 := (Matrix.mul_assoc _ _ _).symm
  have hS3_S4 : S3 * S4 = S4 * S3 := by
    have h40 : J4 * J0 = -(J0 * J4) := swap_anticomm h04
    have h42 : J4 * J2 = -(J2 * J4) := swap_anticomm h24
    have h60 : J6 * J0 = -(J0 * J6) := swap_anticomm h06
    have h62 : J6 * J2 = -(J2 * J6) := swap_anticomm h26
    have h65 : J6 * J5 = -(J5 * J6) := swap_anticomm h56
    have hS3_47 : S3 * (J4 * J5 * J6 * J7) = (J4 * J5 * J6 * J7) * S3 := by
      have hS3_swap : S3 = J4 * J6 * J0 * J2 := by
        dsimp only [S3]
        calc J0 * J2 * J4 * J6
            = (J0 * J2) * (J4 * J6) := Matrix.mul_assoc _ _ _
          _ = J0 * (J2 * (J4 * J6)) := Matrix.mul_assoc _ _ _
          _ = J0 * ((J4 * J6) * J2) := by rw [anticomm_two_even J2 J4 J6 h24 h26]
          _ = (J0 * (J4 * J6)) * J2 := (Matrix.mul_assoc _ _ _).symm
          _ = ((J4 * J6) * J0) * J2 := by rw [anticomm_two_even J0 J4 J6 h04 h06]
          _ = J4 * J6 * J0 * J2 := by simp only [Matrix.mul_assoc]
      have h47_swap : J4 * J5 * J6 * J7 = -(J4 * J6 * J5 * J7) := by
        calc J4 * J5 * J6 * J7 = J4 * (J5 * J6) * J7 := by simp only [Matrix.mul_assoc]
          _ = J4 * (-(J6 * J5)) * J7 := by rw [h56]
          _ = -(J4 * J6 * J5 * J7) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have hcomm' := comm_four_overlap2 J4 J6 J0 J2 J5 J7 h40 h42 h60 h62 h45 h47 h65 h67 h05 h07 h25 h27
      rw [hS3_swap, h47_swap, Matrix.mul_neg, Matrix.neg_mul, hcomm']
    dsimp only [S4]
    calc S3 * (S1 * (J4 * J5 * J6 * J7))
        = (S3 * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * S3) * (J4 * J5 * J6 * J7) := by rw [hS1_S3]
      _ = S1 * (S3 * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * ((J4 * J5 * J6 * J7) * S3) := by rw [hS3_47]
      _ = (S1 * (J4 * J5 * J6 * J7)) * S3 := (Matrix.mul_assoc _ _ _).symm
  let W1 := J3 * J7
  let W2 := J5 * J7
  let W3 := J6 * J7
  let W4 := J7
  have hW1_sq : W1 * W1 = -1 := prod_two_sq_neg_one J3 J7 (J.sq_neg_one i3) (J.sq_neg_one i7) h37
  have hW2_sq : W2 * W2 = -1 := prod_two_sq_neg_one J5 J7 (J.sq_neg_one i5) (J.sq_neg_one i7) h57
  have hW3_sq : W3 * W3 = -1 := prod_two_sq_neg_one J6 J7 (J.sq_neg_one i6) (J.sq_neg_one i7) h67
  have hW4_sq : W4 * W4 = -1 := J.sq_neg_one i7
  have h30 : J3 * J0 = -(J0 * J3) := swap_anticomm h03
  have h31 : J3 * J1 = -(J1 * J3) := swap_anticomm h13
  have h32 : J3 * J2 = -(J2 * J3) := swap_anticomm h23
  have h50 : J5 * J0 = -(J0 * J5) := swap_anticomm h05
  have h51 : J5 * J1 = -(J1 * J5) := swap_anticomm h15
  have h52 : J5 * J2 = -(J2 * J5) := swap_anticomm h25
  have h53 : J5 * J3 = -(J3 * J5) := swap_anticomm h35
  have h54 : J5 * J4 = -(J4 * J5) := swap_anticomm h45
  have h60 : J6 * J0 = -(J0 * J6) := swap_anticomm h06
  have h61 : J6 * J1 = -(J1 * J6) := swap_anticomm h16
  have h62 : J6 * J2 = -(J2 * J6) := swap_anticomm h26
  have h63 : J6 * J3 = -(J3 * J6) := swap_anticomm h36
  have h64 : J6 * J4 = -(J4 * J6) := swap_anticomm h46
  have h65 : J6 * J5 = -(J5 * J6) := swap_anticomm h56
  have h70 : J7 * J0 = -(J0 * J7) := swap_anticomm h07
  have h71 : J7 * J1 = -(J1 * J7) := swap_anticomm h17
  have h72 : J7 * J2 = -(J2 * J7) := swap_anticomm h27
  have h73 : J7 * J3 = -(J3 * J7) := swap_anticomm h37
  have h74 : J7 * J4 = -(J4 * J7) := swap_anticomm h47
  have h75 : J7 * J5 = -(J5 * J7) := swap_anticomm h57
  have h76 : J7 * J6 = -(J6 * J7) := swap_anticomm h67
  have hJ3_S1 : J3 * S1 = -(S1 * J3) := by
    have hS1' : S1 = -(J3 * J0 * J1 * J2) := by
      dsimp only [S1]
      calc (J0 * J1 * J2) * J3
          = (J0 * J1) * (J2 * J3) := Matrix.mul_assoc _ _ _
        _ = (J0 * J1) * (-(J3 * J2)) := by rw [h23]
        _ = -((J0 * (J1 * J3)) * J2) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -((J0 * (-(J3 * J1))) * J2) := by rw [h13]
        _ = (J0 * J3) * J1 * J2 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = (-(J3 * J0)) * J1 * J2 := by rw [h03]
        _ = -(J3 * J0 * J1 * J2) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hS1', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    exact anticomm_four_hit J3 J0 J1 J2 (J.sq_neg_one i3) h30 h31 h32
  have hJ7_S1 : J7 * S1 = S1 * J7 :=
    anticomm_four_of_single J7 J0 J1 J2 J3 h70 h71 h72 h73
  have hJ7_S2 : J7 * S2 = S2 * J7 :=
    anticomm_four_of_single J7 J0 J1 J4 J5 h70 h71 h74 h75
  have hJ7_S3 : J7 * S3 = S3 * J7 :=
    anticomm_four_of_single J7 J0 J2 J4 J6 h70 h72 h74 h76
  have hJ7_S4 : J7 * S4 = -(S4 * J7) := by
    have hJ7_47 : J7 * (J4 * J5 * J6 * J7) = -((J4 * J5 * J6 * J7) * J7) := by
      have h47' : J4 * J5 * J6 * J7 = -(J7 * J4 * J5 * J6) := by
        calc (J4 * J5 * J6) * J7
            = (J4 * J5) * (J6 * J7) := Matrix.mul_assoc _ _ _
          _ = (J4 * J5) * (-(J7 * J6)) := by rw [h67]
          _ = -((J4 * (J5 * J7)) * J6) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
          _ = -((J4 * (-(J7 * J5))) * J6) := by rw [h57]
          _ = (J4 * J7) * J5 * J6 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
          _ = (-(J7 * J4)) * J5 * J6 := by rw [h47]
          _ = -(J7 * J4 * J5 * J6) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [h47', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
      exact anticomm_four_hit J7 J4 J5 J6 (J.sq_neg_one i7) h74 h75 h76
    dsimp only [S4]
    calc J7 * (S1 * (J4 * J5 * J6 * J7))
        = (J7 * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J7) * (J4 * J5 * J6 * J7) := by rw [hJ7_S1]
      _ = S1 * (J7 * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * (-((J4 * J5 * J6 * J7) * J7)) := by rw [hJ7_47]
      _ = -((S1 * (J4 * J5 * J6 * J7)) * J7) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hJ5_S2 : J5 * S2 = -(S2 * J5) := by
    have hS2' : S2 = -(J5 * J0 * J1 * J4) := by
      dsimp only [S2]
      calc (J0 * J1 * J4) * J5
          = (J0 * J1) * (J4 * J5) := Matrix.mul_assoc _ _ _
        _ = (J0 * J1) * (-(J5 * J4)) := by rw [h45]
        _ = -((J0 * (J1 * J5)) * J4) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -((J0 * (-(J5 * J1))) * J4) := by rw [h15]
        _ = (J0 * J5) * J1 * J4 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = (-(J5 * J0)) * J1 * J4 := by rw [h05]
        _ = -(J5 * J0 * J1 * J4) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hS2', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    exact anticomm_four_hit J5 J0 J1 J4 (J.sq_neg_one i5) h50 h51 h54
  have hJ5_S1 : J5 * S1 = S1 * J5 := anticomm_four_of_single J5 J0 J1 J2 J3 h50 h51 h52 h53
  have hJ5_S3 : J5 * S3 = S3 * J5 := anticomm_four_of_single J5 J0 J2 J4 J6 h50 h52 h54 h56
  have hJ5_S4 : J5 * S4 = -(S4 * J5) := by
    have hJ5_47 : J5 * (J4 * J5 * J6 * J7) = -((J4 * J5 * J6 * J7) * J5) := by
      have h47' : J4 * J5 * J6 * J7 = -(J5 * J4 * J6 * J7) := by
        calc J4 * J5 * J6 * J7 = (J4 * J5) * (J6 * J7) := Matrix.mul_assoc _ _ _
          _ = (-(J5 * J4)) * (J6 * J7) := by rw [h45]
          _ = -(J5 * J4 * J6 * J7) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [h47', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
      exact anticomm_four_hit J5 J4 J6 J7 (J.sq_neg_one i5) h54 h56 h57
    dsimp only [S4]
    calc J5 * (S1 * (J4 * J5 * J6 * J7))
        = (J5 * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J5) * (J4 * J5 * J6 * J7) := by rw [hJ5_S1]
      _ = S1 * (J5 * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * (-((J4 * J5 * J6 * J7) * J5)) := by rw [hJ5_47]
      _ = -((S1 * (J4 * J5 * J6 * J7)) * J5) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hJ6_S3 : J6 * S3 = -(S3 * J6) := by
    have hS3' : S3 = -(J6 * J0 * J2 * J4) := by
      dsimp only [S3]
      calc (J0 * J2 * J4) * J6
          = (J0 * J2) * (J4 * J6) := Matrix.mul_assoc _ _ _
        _ = (J0 * J2) * (-(J6 * J4)) := by rw [h46]
        _ = -((J0 * (J2 * J6)) * J4) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
        _ = -((J0 * (-(J6 * J2))) * J4) := by rw [h26]
        _ = (J0 * J6) * J2 * J4 := by simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = (-(J6 * J0)) * J2 * J4 := by rw [h06]
        _ = -(J6 * J0 * J2 * J4) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    rw [hS3', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    exact anticomm_four_hit J6 J0 J2 J4 (J.sq_neg_one i6) h60 h62 h64
  have hJ6_S1 : J6 * S1 = S1 * J6 := anticomm_four_of_single J6 J0 J1 J2 J3 h60 h61 h62 h63
  have hJ6_S2 : J6 * S2 = S2 * J6 := anticomm_four_of_single J6 J0 J1 J4 J5 h60 h61 h64 h65
  have hJ6_S4 : J6 * S4 = -(S4 * J6) := by
    have hJ6_47 : J6 * (J4 * J5 * J6 * J7) = -((J4 * J5 * J6 * J7) * J6) := by
      have h47' : J4 * J5 * J6 * J7 = J6 * J4 * J5 * J7 := by
        calc J4 * J5 * J6 * J7 = J4 * (J5 * J6) * J7 := by simp only [Matrix.mul_assoc]
          _ = J4 * (-(J6 * J5)) * J7 := by rw [h56]
          _ = -(J4 * J6) * J5 * J7 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = (J6 * J4) * J5 * J7 := by rw [h46, neg_neg]
      rw [h47']
      exact anticomm_four_hit J6 J4 J5 J7 (J.sq_neg_one i6) h64 h65 h67
    dsimp only [S4]
    calc J6 * (S1 * (J4 * J5 * J6 * J7))
        = (J6 * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J6) * (J4 * J5 * J6 * J7) := by rw [hJ6_S1]
      _ = S1 * (J6 * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * (-((J4 * J5 * J6 * J7) * J6)) := by rw [hJ6_47]
      _ = -((S1 * (J4 * J5 * J6 * J7)) * J6) := by simp only [Matrix.mul_neg, Matrix.mul_assoc]
  have hW1_S1 : W1 * S1 = -(S1 * W1) := by
    calc (J3 * J7) * S1 = J3 * (J7 * S1) := Matrix.mul_assoc _ _ _
      _ = J3 * (S1 * J7) := by rw [hJ7_S1]
      _ = (J3 * S1) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (-(S1 * J3)) * J7 := by rw [hJ3_S1]
      _ = -(S1 * (J3 * J7)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hW2_S1 : W2 * S1 = S1 * W2 := by
    calc (J5 * J7) * S1 = J5 * (J7 * S1) := Matrix.mul_assoc _ _ _
      _ = J5 * (S1 * J7) := by rw [hJ7_S1]
      _ = (J5 * S1) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J5) * J7 := by rw [hJ5_S1]
      _ = S1 * (J5 * J7) := Matrix.mul_assoc _ _ _
  have hW2_S2 : W2 * S2 = -(S2 * W2) := by
    calc (J5 * J7) * S2 = J5 * (J7 * S2) := Matrix.mul_assoc _ _ _
      _ = J5 * (S2 * J7) := by rw [hJ7_S2]
      _ = (J5 * S2) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (-(S2 * J5)) * J7 := by rw [hJ5_S2]
      _ = -(S2 * (J5 * J7)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
  have hW3_S1 : W3 * S1 = S1 * W3 := by
    calc (J6 * J7) * S1 = J6 * (J7 * S1) := Matrix.mul_assoc _ _ _
      _ = J6 * (S1 * J7) := by rw [hJ7_S1]
      _ = (J6 * S1) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J6) * J7 := by rw [hJ6_S1]
      _ = S1 * (J6 * J7) := Matrix.mul_assoc _ _ _
  have hW3_S2 : W3 * S2 = S2 * W3 := by
    calc (J6 * J7) * S2 = J6 * (J7 * S2) := Matrix.mul_assoc _ _ _
      _ = J6 * (S2 * J7) := by rw [hJ7_S2]
      _ = (J6 * S2) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (S2 * J6) * J7 := by rw [hJ6_S2]
      _ = S2 * (J6 * J7) := Matrix.mul_assoc _ _ _
  have hW3_S3 : W3 * S3 = -(S3 * W3) := by
    calc (J6 * J7) * S3 = J6 * (J7 * S3) := Matrix.mul_assoc _ _ _
      _ = J6 * (S3 * J7) := by rw [hJ7_S3]
      _ = (J6 * S3) * J7 := (Matrix.mul_assoc _ _ _).symm
      _ = (-(S3 * J6)) * J7 := by rw [hJ6_S3]
      _ = -(S3 * (J6 * J7)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
  let E := EuclideanSpace ℝ (Fin r)
  let K1 := LinearMap.ker (Matrix.toLpLin 2 2 S1 - LinearMap.id)
  let K2 := LinearMap.ker (Matrix.toLpLin 2 2 S2 - LinearMap.id)
  let K3 := LinearMap.ker (Matrix.toLpLin 2 2 S3 - LinearMap.id)
  let K4 := LinearMap.ker (Matrix.toLpLin 2 2 S4 - LinearMap.id)
  let U0 : Submodule ℝ E := ⊤
  let U1 := U0 ⊓ K1
  let U2 := U1 ⊓ K2
  let U3 := U2 ⊓ K3
  let U4 := U3 ⊓ K4
  have hcomm_ker : ∀ (A B : Matrix (Fin r) (Fin r) ℝ),
      A * B = B * A → ∀ x ∈ LinearMap.ker (Matrix.toLpLin 2 2 B - LinearMap.id),
      Matrix.toLpLin 2 2 A x ∈ LinearMap.ker (Matrix.toLpLin 2 2 B - LinearMap.id) := by
    intro A B hAB x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
    change (Matrix.toLpLin 2 2 B ∘ₗ Matrix.toLpLin 2 2 A) x = Matrix.toLpLin 2 2 A x
    rw [← Matrix.toLpLin_mul, ← hAB, Matrix.toLpLin_mul, LinearMap.comp_apply, hx]
  have hhalf1 : 2 * Module.finrank ℝ U1 = Module.finrank ℝ U0 :=
    submodule_involution_halving U0 S1 W1 hS1.2 hW1_sq hW1_S1
      (fun _ _ => trivial) (fun _ _ => trivial)
  have hhalf2 : 2 * Module.finrank ℝ U2 = Module.finrank ℝ U1 :=
    submodule_involution_halving U1 S2 W2 hS2.2 hW2_sq hW2_S2
      (fun x hx => ⟨trivial, hcomm_ker S2 S1 hS1_S2.symm x hx.2⟩)
      (fun x hx => ⟨trivial, hcomm_ker W2 S1 hW2_S1 x hx.2⟩)
  have hhalf3 : 2 * Module.finrank ℝ U3 = Module.finrank ℝ U2 :=
    submodule_involution_halving U2 S3 W3 hS3.2 hW3_sq hW3_S3
      (fun x hx => ⟨⟨trivial, hcomm_ker S3 S1 hS1_S3.symm x hx.1.2⟩,
        hcomm_ker S3 S2 hS2_S3.symm x hx.2⟩)
      (fun x hx => ⟨⟨trivial, hcomm_ker W3 S1 hW3_S1 x hx.1.2⟩,
        hcomm_ker W3 S2 hW3_S2 x hx.2⟩)
  have hhalf4 : 2 * Module.finrank ℝ U4 = Module.finrank ℝ U3 :=
    submodule_involution_halving U3 S4 W4 hS4.2 hW4_sq hJ7_S4
      (fun x hx => ⟨⟨⟨trivial, hcomm_ker S4 S1 hS1_S4.symm x hx.1.1.2⟩,
        hcomm_ker S4 S2 hS2_S4.symm x hx.1.2⟩, hcomm_ker S4 S3 hS3_S4.symm x hx.2⟩)
      (fun x hx => ⟨⟨⟨trivial, hcomm_ker J7 S1 hJ7_S1 x hx.1.1.2⟩,
        hcomm_ker J7 S2 hJ7_S2 x hx.1.2⟩, hcomm_ker J7 S3 hJ7_S3 x hx.2⟩)
  have hU0_dim : Module.finrank ℝ U0 = r := by
    simp [U0, E]
  have hr16 : 16 * Module.finrank ℝ U4 = r := by omega
  have hdvd : 16 ∣ r := ⟨Module.finrank ℝ U4, hr16.symm⟩
  have hdim_eq : Module.finrank ℝ U4 = r / 16 := by omega
  let bU4 : OrthonormalBasis (Fin (r / 16)) ℝ U4 :=
    (stdOrthonormalBasis ℝ U4).reindex (finCongr hdim_eq)
  let tailIdx : Fin (k - 8) → Fin k := fun a => ⟨a.1 + 8, by omega⟩
  have htail_comm_S1 : ∀ a : Fin (k - 8), J.op (tailIdx a) * S1 = S1 * J.op (tailIdx a) := by
    intro a
    have ha0 : tailIdx a ≠ i0 := hne _ _ (by dsimp [tailIdx, i0]; omega)
    have ha1 : tailIdx a ≠ i1 := hne _ _ (by dsimp [tailIdx, i1]; omega)
    have ha2 : tailIdx a ≠ i2 := hne _ _ (by dsimp [tailIdx, i2]; omega)
    have ha3 : tailIdx a ≠ i3 := hne _ _ (by dsimp [tailIdx, i3]; omega)
    exact anticomm_four_of_single (J.op (tailIdx a)) J0 J1 J2 J3
      (J.anticomm ha0) (J.anticomm ha1) (J.anticomm ha2) (J.anticomm ha3)
  have htail_comm_S2 : ∀ a : Fin (k - 8), J.op (tailIdx a) * S2 = S2 * J.op (tailIdx a) := by
    intro a
    have ha0 : tailIdx a ≠ i0 := hne _ _ (by dsimp [tailIdx, i0]; omega)
    have ha1 : tailIdx a ≠ i1 := hne _ _ (by dsimp [tailIdx, i1]; omega)
    have ha4 : tailIdx a ≠ i4 := hne _ _ (by dsimp [tailIdx, i4]; omega)
    have ha5 : tailIdx a ≠ i5 := hne _ _ (by dsimp [tailIdx, i5]; omega)
    exact anticomm_four_of_single (J.op (tailIdx a)) J0 J1 J4 J5
      (J.anticomm ha0) (J.anticomm ha1) (J.anticomm ha4) (J.anticomm ha5)
  have htail_comm_S3 : ∀ a : Fin (k - 8), J.op (tailIdx a) * S3 = S3 * J.op (tailIdx a) := by
    intro a
    have ha0 : tailIdx a ≠ i0 := hne _ _ (by dsimp [tailIdx, i0]; omega)
    have ha2 : tailIdx a ≠ i2 := hne _ _ (by dsimp [tailIdx, i2]; omega)
    have ha4 : tailIdx a ≠ i4 := hne _ _ (by dsimp [tailIdx, i4]; omega)
    have ha6 : tailIdx a ≠ i6 := hne _ _ (by dsimp [tailIdx, i6]; omega)
    exact anticomm_four_of_single (J.op (tailIdx a)) J0 J2 J4 J6
      (J.anticomm ha0) (J.anticomm ha2) (J.anticomm ha4) (J.anticomm ha6)
  have htail_comm_S4 : ∀ a : Fin (k - 8), J.op (tailIdx a) * S4 = S4 * J.op (tailIdx a) := by
    intro a
    have h47 : J.op (tailIdx a) * (J4 * J5 * J6 * J7) = (J4 * J5 * J6 * J7) * J.op (tailIdx a) :=
      anticomm_four_of_single (J.op (tailIdx a)) J4 J5 J6 J7
        (J.anticomm (hne _ _ (by dsimp [tailIdx, i4]; omega)))
        (J.anticomm (hne _ _ (by dsimp [tailIdx, i5]; omega)))
        (J.anticomm (hne _ _ (by dsimp [tailIdx, i6]; omega)))
        (J.anticomm (hne _ _ (by dsimp [tailIdx, i7]; omega)))
    dsimp only [S4]
    calc J.op (tailIdx a) * (S1 * (J4 * J5 * J6 * J7))
        = (J.op (tailIdx a) * S1) * (J4 * J5 * J6 * J7) := (Matrix.mul_assoc _ _ _).symm
      _ = (S1 * J.op (tailIdx a)) * (J4 * J5 * J6 * J7) := by rw [htail_comm_S1 a]
      _ = S1 * (J.op (tailIdx a) * (J4 * J5 * J6 * J7)) := Matrix.mul_assoc _ _ _
      _ = S1 * ((J4 * J5 * J6 * J7) * J.op (tailIdx a)) := by rw [h47]
      _ = (S1 * (J4 * J5 * J6 * J7)) * J.op (tailIdx a) := (Matrix.mul_assoc _ _ _).symm
  let hinv_tail : ∀ a (x : E), x ∈ U4 → Matrix.toLpLin 2 2 (J.op (tailIdx a)) x ∈ U4 := fun a x hx =>
    ⟨⟨⟨⟨trivial, hcomm_ker _ _ (htail_comm_S1 a) x hx.1.1.1.2⟩,
      hcomm_ker _ _ (htail_comm_S2 a) x hx.1.1.2⟩,
      hcomm_ker _ _ (htail_comm_S3 a) x hx.1.2⟩,
      hcomm_ker _ _ (htail_comm_S4 a) x hx.2⟩
  let T_U4 : Fin (k - 8) → (U4 →ₗ[ℝ] U4) := fun a =>
    (Matrix.toLpLin 2 2 (J.op (tailIdx a))).restrict (hinv_tail a)
  let restrictOp : Fin (k - 8) → Matrix (Fin (r / 16)) (Fin (r / 16)) ℝ := fun a =>
    LinearMap.toMatrixOrthonormal bU4 (T_U4 a)
  have hT_adj : ∀ a, LinearMap.adjoint (T_U4 a) = -(T_U4 a) := by
    intro a
    refine ((LinearMap.eq_adjoint_iff (-T_U4 a) (T_U4 a)).mpr ?_).symm
    intro u v
    rw [LinearMap.neg_apply, inner_neg_left]
    change -inner ℝ (Matrix.toLpLin 2 2 (J.op (tailIdx a)) u.1 : E) v.1 =
      inner ℝ u.1 (Matrix.toLpLin 2 2 (J.op (tailIdx a)) v.1 : E)
    have hadj : Matrix.toLpLin 2 2 (J.op (tailIdx a))ᴴ =
        LinearMap.adjoint (Matrix.toLpLin 2 2 (J.op (tailIdx a))) :=
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint (J.op (tailIdx a))
    have hskew_lin : LinearMap.adjoint (Matrix.toLpLin 2 2 (J.op (tailIdx a))) =
        -(Matrix.toLpLin 2 2 (J.op (tailIdx a))) := by
      rw [← hadj, J.skew (tailIdx a), map_neg]
    calc -inner ℝ (Matrix.toLpLin 2 2 (J.op (tailIdx a)) u.1) v.1
        = inner ℝ ((-Matrix.toLpLin 2 2 (J.op (tailIdx a))) u.1) v.1 := by simp [inner_neg_left]
      _ = inner ℝ (LinearMap.adjoint (Matrix.toLpLin 2 2 (J.op (tailIdx a))) u.1) v.1 := by rw [hskew_lin]
      _ = inner ℝ u.1 (Matrix.toLpLin 2 2 (J.op (tailIdx a)) v.1) := LinearMap.adjoint_inner_left _ _ _
  have hT_sq : ∀ a, T_U4 a * T_U4 a = -1 := by
    intro a
    ext1
    apply Subtype.ext
    change Matrix.toLpLin 2 2 (J.op (tailIdx a))
      (Matrix.toLpLin 2 2 (J.op (tailIdx a)) _) = -_
    calc Matrix.toLpLin 2 2 (J.op (tailIdx a))
          (Matrix.toLpLin 2 2 (J.op (tailIdx a)) _)
        = (Matrix.toLpLin 2 2 (J.op (tailIdx a)) ∘ₗ
            Matrix.toLpLin 2 2 (J.op (tailIdx a))) _ := rfl
      _ = (-1 : E →ₗ[ℝ] E) _ := by
          rw [← Matrix.toLpLin_mul, J.sq_neg_one (tailIdx a), map_neg, Matrix.toLpLin_one]; rfl
      _ = -_ := rfl
  have hT_anti : ∀ {a b}, a ≠ b → T_U4 a * T_U4 b = -(T_U4 b * T_U4 a) := by
    intro a b hab
    have hab' : tailIdx a ≠ tailIdx b := hne _ _ (by dsimp [tailIdx]; omega)
    ext1
    apply Subtype.ext
    change Matrix.toLpLin 2 2 (J.op (tailIdx a))
      (Matrix.toLpLin 2 2 (J.op (tailIdx b)) _) =
      -(Matrix.toLpLin 2 2 (J.op (tailIdx b))
        (Matrix.toLpLin 2 2 (J.op (tailIdx a)) _))
    calc Matrix.toLpLin 2 2 (J.op (tailIdx a))
          (Matrix.toLpLin 2 2 (J.op (tailIdx b)) _)
        = (Matrix.toLpLin 2 2 (J.op (tailIdx a)) ∘ₗ
            Matrix.toLpLin 2 2 (J.op (tailIdx b))) _ := rfl
      _ = (-(Matrix.toLpLin 2 2 (J.op (tailIdx b)) ∘ₗ
            Matrix.toLpLin 2 2 (J.op (tailIdx a)))) _ := by
          rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, J.anticomm hab', map_neg]
      _ = -(Matrix.toLpLin 2 2 (J.op (tailIdx b))
            (Matrix.toLpLin 2 2 (J.op (tailIdx a)) _)) := rfl
  refine ⟨hdvd, ⟨{ op := restrictOp, skew := ?_, sq_neg_one := ?_, anticomm := ?_ }⟩⟩
  · intro a
    dsimp only [restrictOp]
    change (LinearMap.toMatrixOrthonormal bU4 (T_U4 a))ᴴ =
      -LinearMap.toMatrixOrthonormal bU4 (T_U4 a)
    rw [← Matrix.star_eq_conjTranspose, ← map_star, LinearMap.star_eq_adjoint, hT_adj a, map_neg]
  · intro a
    dsimp only [restrictOp]
    rw [← map_mul, hT_sq a, map_neg, map_one]
  · intro a b hab
    dsimp only [restrictOp]
    rw [← map_mul, hT_anti hab, map_neg, map_mul]

/-- **Real Hurwitz–Radon upper bound**: `k + 1 ≤ hurwitzRadon r` for any
`AnticommSkewFamily ℝ r k` with `r ≥ 1`. -/
theorem real_hurwitzRadon_upper {r k : ℕ} (hr : 0 < r)
    (J : AnticommSkewFamily ℝ r k) :
    k + 1 ≤ hurwitzRadon r := by
  induction k using Nat.strong_induction_on generalizing r with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      exact hurwitzRadon_pos r
    rcases (by omega : v2 r = 0 ∨ v2 r = 1 ∨ v2 r = 2 ∨ 3 ≤ v2 r) with hv0 | hv1 | hv2 | hv3
    · exfalso
      have hodd : Odd r := by
        have hdecomp := exists_odd_decomp hr
        obtain ⟨s, m, hm_odd, _, hr_eq, hs_eq⟩ := hdecomp
        rw [hr_eq, hs_eq, hv0, pow_zero, one_mul]
        exact hm_odd
      exact not_sq_neg_one_of_odd hodd (J.op ⟨0, Nat.pos_of_ne_zero hk0⟩)
        (J.sq_neg_one ⟨0, Nat.pos_of_ne_zero hk0⟩)
    · have hk_le : k ≤ 1 := by
        by_contra hgt
        have hk2 : 2 ≤ k := by omega
        let f : Fin 2 ↪ Fin k :=
          ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
        have hdvd4 : 4 ∣ r := four_dvd_of_two_anticomm_sq_neg_one (J.subfamily f)
        have hle2 : 2 ≤ v2 r := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          simpa [v2, Nat.padicValNat_def] using
            (multiplicity_dvd_iff_le (p := 2) (n := 2) hr.ne').mp (by simpa using hdvd4)
        omega
      have hhr : hurwitzRadon r = 2 := by
        unfold hurwitzRadon
        rw [hv1]
        norm_num
      omega
    · have hk_le : k ≤ 3 := by
        by_contra hgt
        have hk4 : 4 ≤ k := by omega
        let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
        let i2 : Fin k := ⟨2, by omega⟩; let i3 : Fin k := ⟨3, by omega⟩
        have hne : ∀ a b : Fin k, a.1 ≠ b.1 → a ≠ b := fun _ _ h e => h (congrArg Fin.val e)
        let J0 := J.op i0; let J1 := J.op i1; let J2 := J.op i2; let J3 := J.op i3
        have h01 := J.anticomm (hne i0 i1 (by dsimp [i0, i1]; omega))
        have h02 := J.anticomm (hne i0 i2 (by dsimp [i0, i2]; omega))
        have h03 := J.anticomm (hne i0 i3 (by dsimp [i0, i3]; omega))
        have h12 := J.anticomm (hne i1 i2 (by dsimp [i1, i2]; omega))
        have h13 := J.anticomm (hne i1 i3 (by dsimp [i1, i3]; omega))
        have h23 := J.anticomm (hne i2 i3 (by dsimp [i2, i3]; omega))
        let S := J0 * J1 * J2 * J3
        have hS := invol_of_four J0 J1 J2 J3 (J.skew i0) (J.skew i1) (J.skew i2) (J.skew i3)
          (J.sq_neg_one i0) (J.sq_neg_one i1) (J.sq_neg_one i2) (J.sq_neg_one i3)
          h01 h02 h03 h12 h13 h23
        have hanti0 : J0 * S = -(S * J0) :=
          anticomm_four_hit J0 J1 J2 J3 (J.sq_neg_one i0) h01 h02 h03
        have hanti1 : J1 * S = -(S * J1) := by
          have hS' : S = -(J1 * J0 * J2 * J3) := by
            dsimp only [S]
            calc J0 * J1 * J2 * J3 = (J0 * J1) * (J2 * J3) := Matrix.mul_assoc _ _ _
              _ = (-(J1 * J0)) * (J2 * J3) := by rw [h01]
              _ = -(J1 * J0 * J2 * J3) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
          rw [hS', Matrix.mul_neg, Matrix.neg_mul, neg_inj]
          exact anticomm_four_hit J1 J0 J2 J3 (J.sq_neg_one i1)
            (swap_anticomm h01) h12 h13
        have hanti2 : J2 * S = -(S * J2) := by
          have hS' : S = J2 * J0 * J1 * J3 := by
            dsimp only [S]
            calc J0 * J1 * J2 * J3 = J0 * (J1 * J2) * J3 := by simp only [Matrix.mul_assoc]
              _ = J0 * (-(J2 * J1)) * J3 := by rw [h12]
              _ = -(J0 * J2) * J1 * J3 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = (J2 * J0) * J1 * J3 := by rw [h02, neg_neg]
          rw [hS']
          exact anticomm_four_hit J2 J0 J1 J3 (J.sq_neg_one i2)
            (swap_anticomm h02) (swap_anticomm h12) h23
        let op2 : Fin 2 → Matrix (Fin r) (Fin r) ℝ := ![J0 * J1, J0 * J2]
        have hop2_skew : ∀ i, (op2 i)ᴴ = -op2 i := by
          intro i
          fin_cases i
          · change (J0 * J1)ᴴ = -(J0 * J1)
            rw [Matrix.conjTranspose_mul, J.skew i1, J.skew i0, Matrix.neg_mul, Matrix.mul_neg,
              neg_neg, swap_anticomm h01]
          · change (J0 * J2)ᴴ = -(J0 * J2)
            rw [Matrix.conjTranspose_mul, J.skew i2, J.skew i0, Matrix.neg_mul, Matrix.mul_neg,
              neg_neg, swap_anticomm h02]
        have hop2_sq : ∀ i, op2 i * op2 i = -1 := by
          intro i
          fin_cases i
          · exact prod_two_sq_neg_one J0 J1 (J.sq_neg_one i0) (J.sq_neg_one i1) h01
          · exact prod_two_sq_neg_one J0 J2 (J.sq_neg_one i0) (J.sq_neg_one i2) h02
        have hop2_anti : ∀ {i j}, i ≠ j → op2 i * op2 j = -(op2 j * op2 i) := by
          have hL : (J0 * J1) * (J0 * J2) = J1 * J2 := by
            calc (J0 * J1) * (J0 * J2)
                = J0 * (J1 * J0) * J2 := by simp only [Matrix.mul_assoc]
              _ = J0 * (-(J0 * J1)) * J2 := by rw [swap_anticomm h01]
              _ = -((J0 * J0) * (J1 * J2)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = J1 * J2 := by rw [J.sq_neg_one i0, Matrix.neg_mul, Matrix.one_mul, neg_neg]
          have hR : (J0 * J2) * (J0 * J1) = J2 * J1 := by
            calc (J0 * J2) * (J0 * J1)
                = J0 * (J2 * J0) * J1 := by simp only [Matrix.mul_assoc]
              _ = J0 * (-(J0 * J2)) * J1 := by rw [swap_anticomm h02]
              _ = -((J0 * J0) * (J2 * J1)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = J2 * J1 := by rw [J.sq_neg_one i0, Matrix.neg_mul, Matrix.one_mul, neg_neg]
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · change (J0 * J1) * (J0 * J2) = -((J0 * J2) * (J0 * J1))
            rw [hL, hR, h12]
          · change (J0 * J2) * (J0 * J1) = -((J0 * J1) * (J0 * J2))
            rw [hL, hR, swap_anticomm h12]
          · exact absurd rfl hij
        have hop2_comm : ∀ i, op2 i * S = S * op2 i := by
          intro i
          fin_cases i
          · exact prod_two_comm_four J0 J1 S hanti0 hanti1
          · exact prod_two_comm_four J0 J2 S hanti0 hanti2
        obtain ⟨hdvd2, ⟨J2_half⟩⟩ := symmetric_involution_halving S J0 hS.1 hS.2
          (J.sq_neg_one i0) hanti0 op2 hop2_skew hop2_sq hop2_anti hop2_comm
        have hdvd4_half : 4 ∣ r / 2 := four_dvd_of_two_anticomm_sq_neg_one J2_half
        have hdvd8 : 8 ∣ r := by
          obtain ⟨q, hq⟩ := hdvd4_half
          refine ⟨q, ?_⟩
          have hr2 : 2 * (r / 2) = r := Nat.mul_div_cancel' hdvd2
          omega
        have hle3 : 3 ≤ v2 r := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          simpa [v2, Nat.padicValNat_def] using
            (multiplicity_dvd_iff_le (p := 2) (n := 3) hr.ne').mp (by simpa using hdvd8)
        omega
      have hhr : hurwitzRadon r = 4 := by
        unfold hurwitzRadon
        rw [hv2]
        norm_num
      omega
    · by_cases hk8 : k < 8
      · have hhr : 8 ≤ hurwitzRadon r := by
          unfold hurwitzRadon
          have hq : v2 r = 4 * (v2 r / 4) + v2 r % 4 := (Nat.div_add_mod (v2 r) 4).symm
          have hpow1 : 1 ≤ 2 ^ (v2 r % 4) := Nat.one_le_pow _ _ (by decide)
          rcases (by omega : v2 r / 4 = 0 ∨ 1 ≤ v2 r / 4) with h0 | h1
          · have hm : v2 r % 4 = 3 := by omega
            rw [h0, hm]; norm_num
          · omega
        omega
      · have hk_ge : 8 ≤ k := by omega
        obtain ⟨hdvd16, ⟨J'⟩⟩ := hurwitzRadon_step_eight hk_ge J
        have hr16 : 0 < r / 16 := Nat.div_pos (Nat.le_of_dvd hr hdvd16) (by decide)
        have hrec := ih (k - 8) (by omega) hr16 J'
        have hmul16 : 16 * (r / 16) = r := Nat.mul_div_cancel' hdvd16
        have hhr16 : hurwitzRadon r = hurwitzRadon (r / 16) + 8 := by
          calc hurwitzRadon r = hurwitzRadon (16 * (r / 16)) := by rw [hmul16]
            _ = hurwitzRadon (r / 16) + 8 := hurwitzRadon_sixteen_mul hr16
        omega

/-- Explicit real Hurwitz–Radon construction for `r = 1` (`0` matrices). -/
def realHRBase1 : AnticommSkewFamily ℝ 1 0 where
  op i := Fin.elim0 i
  skew i := Fin.elim0 i
  sq_neg_one i := Fin.elim0 i
  anticomm {i} := Fin.elim0 i

/-- Explicit real Hurwitz–Radon construction for `r = 2` (`1` matrix: `[[0, -1], [1, 0]]`). -/
def realHRBase2 : AnticommSkewFamily ℝ 2 1 where
  op _ := !![(0 : ℝ), -1; 1, 0]
  skew _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  sq_neg_one _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  anticomm {i j} hij := by
    exfalso
    exact hij (Subsingleton.elim i j)

/-- Explicit real Hurwitz–Radon construction for `r = 4` (`3` matrices from left-multiplication
by `i, j, k` on `ℍ ≃ ℝ^4`). -/
def realHRBase4 : AnticommSkewFamily ℝ 4 3 where
  op :=
    ![ !![(0 : ℝ), -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
       !![(0 : ℝ), 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0],
       !![(0 : ℝ), 0, 0, -1; 0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0] ]
  skew i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  sq_neg_one i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  anticomm {i j} hij := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four]

open scoped Kronecker in
private lemma kronecker_reindex_mul {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : α × β ≃ γ) (A A' : Matrix α α ℝ) (B B' : Matrix β β ℝ) :
    ((A ⊗ₖ B).reindex e e) * ((A' ⊗ₖ B').reindex e e) = ((A * A') ⊗ₖ (B * B')).reindex e e := by
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.mul_kronecker_mul]

open scoped Kronecker in
private lemma kronecker_reindex_conjTranspose {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (e : α × β ≃ γ) (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (((A ⊗ₖ B).reindex e e))ᴴ = (Aᴴ ⊗ₖ Bᴴ).reindex e e := by
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]

open scoped Kronecker in
private lemma kronecker_reindex_neg_left {α β γ : Type*}
    (e : α × β ≃ γ) (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    ((-A) ⊗ₖ B).reindex e e = -((A ⊗ₖ B).reindex e e) := by
  ext a b; simp [Matrix.reindex_apply]

open scoped Kronecker in
private lemma kronecker_reindex_neg_right {α β γ : Type*}
    (e : α × β ≃ γ) (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (A ⊗ₖ (-B)).reindex e e = -((A ⊗ₖ B).reindex e e) := by
  ext a b; simp [Matrix.reindex_apply]

open scoped Kronecker in
private lemma kronecker_reindex_one_one {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (e : α × β ≃ γ) :
    (((1 : Matrix α α ℝ) ⊗ₖ (1 : Matrix β β ℝ)).reindex e e) = (1 : Matrix γ γ ℝ) := by
  rw [Matrix.one_kronecker_one]
  ext a b
  simp [Matrix.reindex_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

def realRI : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
def realRX : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
def realRZ : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 0, -1]

private lemma realPauli_props :
    realRIᴴ = -realRI ∧ realRXᴴ = realRX ∧ realRZᴴ = realRZ ∧
    realRI * realRI = -1 ∧ realRX * realRX = 1 ∧ realRZ * realRZ = 1 ∧
    realRI * realRX = -(realRX * realRI) ∧
    realRI * realRZ = -(realRZ * realRI) ∧
    realRX * realRZ = -(realRZ * realRX) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRI]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRX]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRZ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRI, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRX, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRZ, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRI, realRX, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRI, realRZ, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [realRX, realRZ, Matrix.mul_apply]

def realRightQuat : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![ !![(0 : ℝ), -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
     !![(0 : ℝ), 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
     !![(0 : ℝ), 0, 0, -1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0] ]

private lemma realRightQuat_skew (b : Fin 3) : (realRightQuat b)ᴴ = -realRightQuat b := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [realRightQuat]

private lemma realRightQuat_sq (b : Fin 3) : realRightQuat b * realRightQuat b = -1 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [realRightQuat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma realRightQuat_anticomm {a b : Fin 3} (hab : a ≠ b) :
    realRightQuat a * realRightQuat b = -(realRightQuat b * realRightQuat a) := by
  fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [realRightQuat, Matrix.mul_apply, Fin.sum_univ_four]

private lemma realLeft_comm_right (a b : Fin 3) :
    realHRBase4.op a * realRightQuat b = realRightQuat b * realHRBase4.op a := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [realHRBase4, realRightQuat, Matrix.mul_apply, Fin.sum_univ_four]

open scoped Kronecker in
def realHRBase8Op (i : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  let e := finProdFinEquiv (m := 2) (n := 4)
  if h : i.1 < 3 then
    (realRZ ⊗ₖ realHRBase4.op ⟨i.1, h⟩).reindex e e
  else if i.1 = 3 then
    (realRI ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ)).reindex e e
  else
    (realRX ⊗ₖ realRightQuat ⟨i.1 - 4, by omega⟩).reindex e e

open scoped Kronecker in
/-- Explicit real Hurwitz–Radon construction for `r = 8` (`7` matrices from octonion units /
`2 × 2` blocks built from `realHRBase4` and Pauli-like signs). -/
def realHRBase8 : AnticommSkewFamily ℝ 8 7 where
  op := realHRBase8Op
  skew i := by
    have ⟨hIh, hXh, hZh, _⟩ := realPauli_props
    dsimp only [realHRBase8Op]
    by_cases h1 : i.1 < 3
    · rw [dite_eq_left h1, kronecker_reindex_conjTranspose, hZh, realHRBase4.skew,
        kronecker_reindex_neg_right]
    · by_cases h2 : i.1 = 3
      · rw [dite_eq_right h1, ite_eq_left h2, kronecker_reindex_conjTranspose, hIh, Matrix.conjTranspose_one,
          kronecker_reindex_neg_left]
      · rw [dite_eq_right h1, ite_eq_right h2, kronecker_reindex_conjTranspose, hXh, realRightQuat_skew,
          kronecker_reindex_neg_right]
  sq_neg_one i := by
    have ⟨_, _, _, hIsq, hXsq, hZsq, _⟩ := realPauli_props
    dsimp only [realHRBase8Op]
    by_cases h1 : i.1 < 3
    · rw [dite_eq_left h1, kronecker_reindex_mul, hZsq, realHRBase4.sq_neg_one,
        kronecker_reindex_neg_right, kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 4))]
    · by_cases h2 : i.1 = 3
      · rw [dite_eq_right h1, ite_eq_left h2, kronecker_reindex_mul, hIsq, Matrix.one_mul,
          kronecker_reindex_neg_left, kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 4))]
      · rw [dite_eq_right h1, ite_eq_right h2, kronecker_reindex_mul, hXsq, realRightQuat_sq,
          kronecker_reindex_neg_right, kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 4))]
  anticomm {i j} hij := by
    have ⟨_, _, _, _, _, _, hIX, hIZ, hXZ⟩ := realPauli_props
    have hXI : realRX * realRI = -(realRI * realRX) := swap_anticomm hIX
    have hZI : realRZ * realRI = -(realRI * realRZ) := swap_anticomm hIZ
    have hZX : realRZ * realRX = -(realRX * realRZ) := swap_anticomm hXZ
    have hval : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    dsimp only [realHRBase8Op]
    by_cases hi1 : i.1 < 3 <;> by_cases hj1 : j.1 < 3
    · have hne : (⟨i.1, hi1⟩ : Fin 3) ≠ ⟨j.1, hj1⟩ := Fin.ne_of_val_ne hval
      rw [dite_eq_left hi1, dite_eq_left hj1, kronecker_reindex_mul, kronecker_reindex_mul,
        realHRBase4.anticomm hne, kronecker_reindex_neg_right]
    · by_cases hj2 : j.1 = 3
      · rw [dite_eq_left hi1, dite_eq_right hj1, ite_eq_left hj2, kronecker_reindex_mul, kronecker_reindex_mul,
          hZI, Matrix.mul_one, Matrix.one_mul, kronecker_reindex_neg_left]
      · rw [dite_eq_left hi1, dite_eq_right hj1, ite_eq_right hj2, kronecker_reindex_mul, kronecker_reindex_mul,
          hZX, realLeft_comm_right, kronecker_reindex_neg_left]
    · by_cases hi2 : i.1 = 3
      · rw [dite_eq_right hi1, ite_eq_left hi2, dite_eq_left hj1, kronecker_reindex_mul, kronecker_reindex_mul,
          hIZ, Matrix.one_mul, Matrix.mul_one, kronecker_reindex_neg_left]
      · rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_left hj1, kronecker_reindex_mul, kronecker_reindex_mul,
          hXZ, ← realLeft_comm_right, kronecker_reindex_neg_left]
    · by_cases hi2 : i.1 = 3 <;> by_cases hj2 : j.1 = 3
      · exfalso; exact hval (hi2.trans hj2.symm)
      · rw [dite_eq_right hi1, ite_eq_left hi2, dite_eq_right hj1, ite_eq_right hj2,
          kronecker_reindex_mul, kronecker_reindex_mul, hIX, Matrix.one_mul, Matrix.mul_one,
          kronecker_reindex_neg_left]
      · rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_right hj1, ite_eq_left hj2,
          kronecker_reindex_mul, kronecker_reindex_mul, hXI, Matrix.mul_one, Matrix.one_mul,
          kronecker_reindex_neg_left]
      · have hne : (⟨i.1 - 4, by omega⟩ : Fin 3) ≠ ⟨j.1 - 4, by omega⟩ := fun h =>
          hval (by have hv := congrArg Fin.val h; dsimp at hv; omega)
        rw [dite_eq_right hi1, ite_eq_right hi2, dite_eq_right hj1, ite_eq_right hj2,
          kronecker_reindex_mul, kronecker_reindex_mul, realRightQuat_anticomm hne,
          kronecker_reindex_neg_right]

open scoped Kronecker in
def realK16 (a : Fin 8) : Matrix (Fin 16) (Fin 16) ℝ :=
  let e := finProdFinEquiv (m := 2) (n := 8)
  if h : a.1 < 7 then
    (realRZ ⊗ₖ realHRBase8.op ⟨a.1, h⟩).reindex e e
  else
    (realRI ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℝ)).reindex e e

open scoped Kronecker in
def realGamma16 : Matrix (Fin 16) (Fin 16) ℝ :=
  (realRX ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℝ)).reindex
    (finProdFinEquiv (m := 2) (n := 8)) (finProdFinEquiv (m := 2) (n := 8))

open scoped Kronecker in
private lemma realK16_props :
    (∀ a, (realK16 a)ᴴ = -realK16 a) ∧
    (∀ a, realK16 a * realK16 a = -1) ∧
    (∀ {a b : Fin 8}, a ≠ b → realK16 a * realK16 b = -(realK16 b * realK16 a)) ∧
    realGamma16ᴴ = realGamma16 ∧
    realGamma16 * realGamma16 = 1 ∧
    (∀ a, realK16 a * realGamma16 = -(realGamma16 * realK16 a)) := by
  have ⟨hIh, hXh, hZh, hIsq, hXsq, hZsq, hIX, hIZ, hXZ⟩ := realPauli_props
  have hZI : realRZ * realRI = -(realRI * realRZ) := swap_anticomm hIZ
  have hZX : realRZ * realRX = -(realRX * realRZ) := swap_anticomm hXZ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    dsimp only [realK16]
    by_cases h : a.1 < 7
    · rw [dite_eq_left h, kronecker_reindex_conjTranspose, hZh, realHRBase8.skew,
        kronecker_reindex_neg_right]
    · rw [dite_eq_right h, kronecker_reindex_conjTranspose, hIh, Matrix.conjTranspose_one,
        kronecker_reindex_neg_left]
  · intro a
    dsimp only [realK16]
    by_cases h : a.1 < 7
    · rw [dite_eq_left h, kronecker_reindex_mul, hZsq, realHRBase8.sq_neg_one,
        kronecker_reindex_neg_right, kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 8))]
    · rw [dite_eq_right h, kronecker_reindex_mul, hIsq, Matrix.one_mul,
        kronecker_reindex_neg_left, kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 8))]
  · intro a b hab
    have hval : a.1 ≠ b.1 := fun e => hab (Fin.ext e)
    dsimp only [realK16]
    by_cases ha : a.1 < 7 <;> by_cases hb : b.1 < 7
    · have hne : (⟨a.1, ha⟩ : Fin 7) ≠ ⟨b.1, hb⟩ := Fin.ne_of_val_ne hval
      rw [dite_eq_left ha, dite_eq_left hb, kronecker_reindex_mul, kronecker_reindex_mul,
        realHRBase8.anticomm hne, kronecker_reindex_neg_right]
    · rw [dite_eq_left ha, dite_eq_right hb, kronecker_reindex_mul, kronecker_reindex_mul,
        hZI, Matrix.mul_one, Matrix.one_mul, kronecker_reindex_neg_left]
    · rw [dite_eq_right ha, dite_eq_left hb, kronecker_reindex_mul, kronecker_reindex_mul,
        hIZ, Matrix.one_mul, Matrix.mul_one, kronecker_reindex_neg_left]
    · exfalso; exact hval (by omega)
  · dsimp only [realGamma16]
    rw [kronecker_reindex_conjTranspose, hXh, Matrix.conjTranspose_one]
  · dsimp only [realGamma16]
    rw [kronecker_reindex_mul, hXsq, Matrix.one_mul,
      kronecker_reindex_one_one (finProdFinEquiv (m := 2) (n := 8))]
  · intro a
    dsimp only [realK16, realGamma16]
    by_cases h : a.1 < 7
    · rw [dite_eq_left h, kronecker_reindex_mul, kronecker_reindex_mul, hZX,
        Matrix.mul_one, Matrix.one_mul, kronecker_reindex_neg_left]
    · rw [dite_eq_right h, kronecker_reindex_mul, kronecker_reindex_mul, hIX,
        Matrix.one_mul, kronecker_reindex_neg_left]

open scoped Kronecker in
/-- Explicit `16`-fold Bott periodicity step: given `AnticommSkewFamily ℝ r k`, builds
`AnticommSkewFamily ℝ (16 * r) (k + 8)` using `realHRBase8` (`8` operators `K₁..K₈` plus
symmetric involution `Γ` on `ℝ^16` anticommuting with `K₁..K₈`) tensored with `L_j` on `ℝ^r`. -/
noncomputable def realHRStep16 {r k : ℕ} (J : AnticommSkewFamily ℝ r k) :
    AnticommSkewFamily ℝ (16 * r) (k + 8) where
  op i :=
    let e := finProdFinEquiv (m := 16) (n := r)
    if h : i.1 < 8 then
      (realK16 ⟨i.1, h⟩ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)).reindex e e
    else
      (realGamma16 ⊗ₖ J.op ⟨i.1 - 8, by omega⟩).reindex e e
  skew i := by
    have ⟨hK_sk, _, _, hG_sk, _, _⟩ := realK16_props
    dsimp only
    by_cases h : i.1 < 8
    · rw [dite_eq_left h, kronecker_reindex_conjTranspose, hK_sk, Matrix.conjTranspose_one,
        kronecker_reindex_neg_left]
    · rw [dite_eq_right h, kronecker_reindex_conjTranspose, hG_sk, J.skew, kronecker_reindex_neg_right]
  sq_neg_one i := by
    have ⟨_, hK_sq, _, _, hG_sq, _⟩ := realK16_props
    dsimp only
    by_cases h : i.1 < 8
    · rw [dite_eq_left h, kronecker_reindex_mul, hK_sq, Matrix.one_mul,
        kronecker_reindex_neg_left, kronecker_reindex_one_one (finProdFinEquiv (m := 16) (n := r))]
    · rw [dite_eq_right h, kronecker_reindex_mul, hG_sq, J.sq_neg_one,
        kronecker_reindex_neg_right, kronecker_reindex_one_one (finProdFinEquiv (m := 16) (n := r))]
  anticomm {i j} hij := by
    have ⟨_, _, hK_anti, _, _, hKG⟩ := realK16_props
    have hGK : ∀ a, realGamma16 * realK16 a = -(realK16 a * realGamma16) := fun a =>
      swap_anticomm (hKG a)
    have hval : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    dsimp only
    by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
    · have hne : (⟨i.1, hi⟩ : Fin 8) ≠ ⟨j.1, hj⟩ := Fin.ne_of_val_ne hval
      rw [dite_eq_left hi, dite_eq_left hj, kronecker_reindex_mul, kronecker_reindex_mul,
        hK_anti hne, Matrix.one_mul, kronecker_reindex_neg_left]
    · rw [dite_eq_left hi, dite_eq_right hj, kronecker_reindex_mul, kronecker_reindex_mul,
        hKG, Matrix.one_mul, Matrix.mul_one, kronecker_reindex_neg_left]
    · rw [dite_eq_right hi, dite_eq_left hj, kronecker_reindex_mul, kronecker_reindex_mul,
        hGK, Matrix.mul_one, Matrix.one_mul, kronecker_reindex_neg_left]
    · have hne : (⟨i.1 - 8, by omega⟩ : Fin k) ≠ ⟨j.1 - 8, by omega⟩ := fun h =>
        hval (by have hv := congrArg Fin.val h; dsimp at hv; omega)
      rw [dite_eq_right hi, dite_eq_right hj, kronecker_reindex_mul, kronecker_reindex_mul,
        J.anticomm hne, kronecker_reindex_neg_right]

/-- **Real Hurwitz–Radon existence (lower bound)**: for every `r ≥ 1`, there exists
`AnticommSkewFamily ℝ r (hurwitzRadon r - 1)`. -/
theorem real_hurwitzRadon_exists {r : ℕ} (hr : 0 < r) :
    Nonempty (AnticommSkewFamily ℝ r (hurwitzRadon r - 1)) := by
  obtain ⟨s, k, hk_odd, _, hr_eq, hs_eq⟩ := exists_odd_decomp hr
  have hpow_build : ∀ t : ℕ, Nonempty (AnticommSkewFamily ℝ (2 ^ t) (8 * (t / 4) + 2 ^ (t % 4) - 1)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t) with rfl | rfl | rfl | rfl | ht4
      · exact ⟨realHRBase1⟩
      · exact ⟨realHRBase2⟩
      · exact ⟨realHRBase4⟩
      · exact ⟨realHRBase8⟩
      · obtain ⟨F⟩ := ih (t - 4) (by omega)
        have hstep := realHRStep16 F
        have hdim : 16 * 2 ^ (t - 4) = 2 ^ t := by
          have : t = (t - 4) + 4 := by omega
          conv_rhs => rw [this]
          rw [pow_add]
          norm_num
          ring
        have hnum : 8 * ((t - 4) / 4) + 2 ^ ((t - 4) % 4) - 1 + 8 = 8 * (t / 4) + 2 ^ (t % 4) - 1 := by
          have hdiv : t / 4 = (t - 4) / 4 + 1 := by omega
          have hmod : t % 4 = (t - 4) % 4 := by omega
          have hpow1 : 1 ≤ 2 ^ ((t - 4) % 4) := Nat.one_le_pow _ _ (by decide)
          rw [hdiv, hmod]
          omega
        exact ⟨hnum ▸ hdim ▸ hstep⟩
  obtain ⟨F⟩ := hpow_build s
  have hbound : hurwitzRadon r - 1 = 8 * (s / 4) + 2 ^ (s % 4) - 1 := by
    unfold hurwitzRadon
    rw [hs_eq]
  rw [hbound]
  have hdim : 2 ^ s * k = r := hr_eq.symm
  exact ⟨hdim ▸ F.directSum⟩

end RealHurwitzRadon

section Lemma5

private lemma lemma5_cross_eq_one {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (D : Fin p → Matrix (Fin r) (Fin r) 𝕜)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hdiff : ∀ {i j : Fin p}, i ≠ j → (D i - D j)ᴴ * (D i - D j) = 1)
    {i j : Fin p} (hij : i ≠ j) :
    (D i)ᴴ * D j + (D j)ᴴ * D i = 1 := by
  have hd := hdiff hij
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hiso i, hiso j] at hd
  have hsub : (1 : Matrix (Fin r) (Fin r) 𝕜) - (D i)ᴴ * D j -
      ((D j)ᴴ * D i - 1) = 1 := hd
  have h1 : (D i)ᴴ * D j + (D j)ᴴ * D i =
      (1 + 1) - ((1 - (D i)ᴴ * D j) - ((D j)ᴴ * D i - 1)) := by
    abel
  rw [hsub, add_sub_cancel_right] at h1
  exact h1

private lemma lemma5_sum_cross {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (D : Fin p → Matrix (Fin r) (Fin r) 𝕜)
    (hcross : ∀ {i j : Fin p}, i ≠ j → (D i)ᴴ * D j + (D j)ᴴ * D i = 1)
    (k : ℕ) (_hk : k ≤ p) (a : Fin p) (ha : k ≤ a.1) :
    (D a)ᴴ * (∑ j : Fin k, D ⟨j.1, by omega⟩) +
      (∑ j : Fin k, D ⟨j.1, by omega⟩)ᴴ * D a = (k : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
  have hsum : (D a)ᴴ * (∑ j : Fin k, D ⟨j.1, by omega⟩) +
      (∑ j : Fin k, D ⟨j.1, by omega⟩)ᴴ * D a =
      ∑ j : Fin k, ((D a)ᴴ * D ⟨j.1, by omega⟩ + (D ⟨j.1, by omega⟩)ᴴ * D a) := by
    rw [Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [hsum]
  have hterm : ∀ j : Fin k,
      (D a)ᴴ * D ⟨j.1, by omega⟩ + (D ⟨j.1, by omega⟩)ᴴ * D a =
        (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    intro j
    apply hcross
    intro h_eq
    have : a.1 = j.1 := congrArg Fin.val h_eq
    omega
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul 𝕜 k (1 : Matrix (Fin r) (Fin r) 𝕜)).symm

private lemma lemma5_sum_mul_self {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (D : Fin p → Matrix (Fin r) (Fin r) 𝕜)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hcross : ∀ {i j : Fin p}, i ≠ j → (D i)ᴴ * D j + (D j)ᴴ * D i = 1) :
    ∀ k : ℕ, (hk : k ≤ p) →
      (2 : 𝕜) • ((∑ j : Fin k, D ⟨j.1, by omega⟩)ᴴ * (∑ j : Fin k, D ⟨j.1, by omega⟩)) =
        ((k * (k + 1) : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_le : k ≤ p := by omega
    have ih := lemma5_sum_mul_self D hiso hcross k hk_le
    let S : Matrix (Fin r) (Fin r) 𝕜 := ∑ j : Fin k, D ⟨j.1, by omega⟩
    let Dk : Matrix (Fin r) (Fin r) 𝕜 := D ⟨k, hk⟩
    have hsplit : (∑ j : Fin (k + 1), D ⟨j.1, by omega⟩) = S + Dk := by
      simpa [S, Dk] using Fin.sum_univ_castSucc (fun j : Fin (k + 1) => D ⟨j.1, by omega⟩)
    rw [hsplit, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have hcross_k := lemma5_sum_cross D hcross k hk_le ⟨k, hk⟩ (le_refl k)
    change (2 : 𝕜) • (Sᴴ * S + Sᴴ * Dk + (Dkᴴ * S + Dkᴴ * Dk)) =
      (((k + 1) * (k + 1 + 1) : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜)
    have hcross' : Dkᴴ * S + Sᴴ * Dk = (k : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := hcross_k
    have hDk_sq : Dkᴴ * Dk = 1 := hiso ⟨k, hk⟩
    have hS_sq : (2 : 𝕜) • (Sᴴ * S) = ((k * (k + 1) : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := ih
    have hexpand : (2 : 𝕜) • (Sᴴ * S + Sᴴ * Dk + (Dkᴴ * S + Dkᴴ * Dk)) =
        (2 : 𝕜) • (Sᴴ * S) + (2 : 𝕜) • (Dkᴴ * S + Sᴴ * Dk) + (2 : 𝕜) • (Dkᴴ * Dk) := by
      simp only [smul_add]; abel
    rw [hexpand, hS_sq, hcross', hDk_sq, smul_smul, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

private lemma lemma5_sum_cross_inside {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (D : Fin p → Matrix (Fin r) (Fin r) 𝕜)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hcross : ∀ {i j : Fin p}, i ≠ j → (D i)ᴴ * D j + (D j)ᴴ * D i = 1)
    (k : ℕ) (hk : k ≤ p) (a : Fin p) (ha : a.1 < k) :
    (D a)ᴴ * (∑ j : Fin k, D ⟨j.1, by omega⟩) +
      (∑ j : Fin k, D ⟨j.1, by omega⟩)ᴴ * D a =
      ((k + 1 : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
  have hsum : (D a)ᴴ * (∑ j : Fin k, D ⟨j.1, by omega⟩) +
      (∑ j : Fin k, D ⟨j.1, by omega⟩)ᴴ * D a =
      ∑ j : Fin k, ((D a)ᴴ * D ⟨j.1, by omega⟩ + (D ⟨j.1, by omega⟩)ᴴ * D a) := by
    rw [Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [hsum]
  let a0 : Fin k := ⟨a.1, ha⟩
  have herase := Finset.add_sum_erase Finset.univ
    (fun j : Fin k => (D a)ᴴ * D ⟨j.1, by omega⟩ + (D ⟨j.1, by omega⟩)ᴴ * D a)
    (Finset.mem_univ a0)
  rw [← herase]
  have ha0 : (D a)ᴴ * D ⟨a0.1, by omega⟩ + (D ⟨a0.1, by omega⟩)ᴴ * D a =
      (2 : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    have ha_eq : (⟨a0.1, by omega⟩ : Fin p) = a := Fin.ext rfl
    rw [ha_eq, hiso a, two_smul]
  have hrest : ∀ j ∈ Finset.univ.erase a0,
      (D a)ᴴ * D ⟨j.1, by omega⟩ + (D ⟨j.1, by omega⟩)ᴴ * D a =
        (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    intro j hj
    have hj_ne : j ≠ a0 := Finset.ne_of_mem_erase hj
    apply hcross
    intro h_eq
    apply hj_ne
    exact Fin.ext (congrArg Fin.val h_eq).symm
  rw [Finset.sum_congr rfl hrest, ha0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0),
    Finset.card_univ, Fintype.card_fin]
  have hk1 : (k - 1 : ℕ) + 2 = k + 1 := by omega
  have h2 : (2 : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) +
      (k - 1 : ℕ) • (1 : Matrix (Fin r) (Fin r) 𝕜) =
      ((2 + (k - 1) : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜 (k - 1), ← add_smul, Nat.cast_add, Nat.cast_ofNat]
  rw [h2, show (2 + (k - 1) : ℕ) = k + 1 by omega]

private noncomputable def lemma5_anticomm_family {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (hp : 1 ≤ p)
    (D : Fin p → Matrix (Fin r) (Fin r) 𝕜)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hdiff : ∀ {i j : Fin p}, i ≠ j → (D i - D j)ᴴ * (D i - D j) = 1) :
    AnticommSkewFamily 𝕜 r (p - 1) := by
  have hcross : ∀ {i j : Fin p}, i ≠ j → (D i)ᴴ * D j + (D j)ᴴ * D i = 1 :=
    fun hij => lemma5_cross_eq_one D hiso hdiff hij
  let S : Fin p → Matrix (Fin r) (Fin r) 𝕜 := fun k => ∑ j : Fin k.1, D ⟨j.1, by omega⟩
  let W : Fin p → Matrix (Fin r) (Fin r) 𝕜 := fun k =>
    D k - (((k.1 + 1 : ℕ) : 𝕜)⁻¹) • S k
  have hW_norm : ∀ k : Fin p,
      (W k)ᴴ * W k =
        ((((k.1 + 2 : ℕ) : ℝ) / (2 * ((k.1 + 1 : ℕ) : ℝ)) : ℝ) : 𝕜) •
          (1 : Matrix (Fin r) (Fin r) 𝕜) := by
    intro k
    let c : 𝕜 := ((k.1 + 1 : ℕ) : 𝕜)⁻¹
    have hck_ne : ((k.1 + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.1)
    have hconj_c : star c = c := by
      dsimp only [c]
      simp
    dsimp only [W]
    change (D k - c • S k)ᴴ * (D k - c • S k) = _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hconj_c,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hSS : (S k)ᴴ * S k =
        ((((k.1 * (k.1 + 1) : ℕ) : 𝕜)) * (2 : 𝕜)⁻¹) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
      have h2 := lemma5_sum_mul_self D hiso hcross k.1 k.2.le
      calc (S k)ᴴ * S k
          = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • ((S k)ᴴ * S k)) := by
              rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
        _ = (2 : 𝕜)⁻¹ • (((k.1 * (k.1 + 1) : ℕ) : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜)) := by
              rw [h2]
        _ = (((k.1 * (k.1 + 1) : ℕ) : 𝕜) * (2 : 𝕜)⁻¹) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
              rw [smul_smul, mul_comm]
    have hcross_k : (D k)ᴴ * S k + (S k)ᴴ * D k = (k.1 : 𝕜) • (1 : Matrix (Fin r) (Fin r) 𝕜) :=
      lemma5_sum_cross D hcross k.1 k.2.le k (le_refl k.1)
    have hsub_cross : c • ((D k)ᴴ * S k) + c • ((S k)ᴴ * D k) =
        (c * (k.1 : 𝕜)) • (1 : Matrix (Fin r) (Fin r) 𝕜) := by
      rw [← smul_add, hcross_k, smul_smul]
    have hrearr : ((D k)ᴴ * D k - c • ((D k)ᴴ * S k)) - (c • ((S k)ᴴ * D k) - (c * c) • ((S k)ᴴ * S k)) =
        (D k)ᴴ * D k - (c • ((D k)ᴴ * S k) + c • ((S k)ᴴ * D k)) + (c * c) • ((S k)ᴴ * S k) := by
      abel
    rw [hrearr, hiso k, hsub_cross, hSS, smul_smul]
    conv_lhs =>
      lhs; lhs
      rw [← one_smul 𝕜 (1 : Matrix (Fin r) (Fin r) 𝕜)]
    rw [← sub_smul, ← add_smul]
    congr 1
    dsimp only [c]
    push_cast
    field_simp [hck_ne]
    ring
  have hW_orth : ∀ {i k : Fin p}, i.1 < k.1 →
      (W i)ᴴ * W k + (W k)ᴴ * W i = 0 := by
    have hDW_orth : ∀ (a : Fin p) (k : Fin p), a.1 < k.1 →
        (D a)ᴴ * W k + (W k)ᴴ * D a = 0 := by
      intro a k hak
      let c : 𝕜 := ((k.1 + 1 : ℕ) : 𝕜)⁻¹
      have hck_ne : ((k.1 + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.1)
      have hconj_c : star c = c := by
        dsimp only [c]; simp
      dsimp only [W]
      change (D a)ᴴ * (D k - c • S k) + (D k - c • S k)ᴴ * D a = 0
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hconj_c,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hrearr : ((D a)ᴴ * D k - c • ((D a)ᴴ * S k)) +
          ((D k)ᴴ * D a - c • ((S k)ᴴ * D a)) =
          ((D a)ᴴ * D k + (D k)ᴴ * D a) - c • ((D a)ᴴ * S k + (S k)ᴴ * D a) := by
        rw [smul_add]; abel
      have ha_ne_k : a ≠ k := fun h => by omega
      have h_ak := hcross ha_ne_k
      have h_in := lemma5_sum_cross_inside D hiso hcross k.1 k.2.le a hak
      rw [hrearr, h_ak, h_in, smul_smul]
      conv_lhs => lhs; rw [← one_smul 𝕜 (1 : Matrix (Fin r) (Fin r) 𝕜)]
      rw [← sub_smul]
      have hzero : (1 : 𝕜) - c * ((k.1 + 1 : ℕ) : 𝕜) = 0 := by
        dsimp only [c]
        rw [inv_mul_cancel₀ hck_ne, sub_self]
      rw [hzero, zero_smul]
    intro i k hik
    let ci : 𝕜 := ((i.1 + 1 : ℕ) : 𝕜)⁻¹
    have hconj_ci : star ci = ci := by
      dsimp only [ci]; simp
    have hSW : (S i)ᴴ * W k + (W k)ᴴ * S i = 0 := by
      have hsum : (S i)ᴴ * W k + (W k)ᴴ * S i =
          ∑ j : Fin i.1, ((D ⟨j.1, by omega⟩)ᴴ * W k + (W k)ᴴ * D ⟨j.1, by omega⟩) := by
        dsimp only [S]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hsum]
      refine Finset.sum_eq_zero fun j _ => hDW_orth ⟨j.1, by omega⟩ k (lt_trans j.2 hik)
    have hWi : W i = D i - ci • S i := rfl
    change (W i)ᴴ * W k + (W k)ᴴ * W i = 0
    rw [hWi, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hconj_ci,
      Matrix.sub_mul, Matrix.mul_sub ((W k)ᴴ), Matrix.smul_mul, Matrix.mul_smul ((W k)ᴴ)]
    have hrearr : ((D i)ᴴ * W k - ci • ((S i)ᴴ * W k)) + ((W k)ᴴ * D i - ci • ((W k)ᴴ * S i)) =
        ((D i)ᴴ * W k + (W k)ᴴ * D i) - ci • ((S i)ᴴ * W k + (W k)ᴴ * S i) := by
      rw [smul_add]; abel
    rw [hrearr, hDW_orth i k hik, hSW, smul_zero, sub_zero]
  let scale : Fin p → ℝ := fun k => Real.sqrt (2 * ((k.1 + 1 : ℕ) : ℝ) / ((k.1 + 2 : ℕ) : ℝ))
  let U : Fin p → Matrix (Fin r) (Fin r) 𝕜 := fun k => ((scale k : ℝ) : 𝕜) • W k
  have hU_sq : ∀ k : Fin p, (U k)ᴴ * U k = 1 := by
    intro k
    have hpos_num : (0 : ℝ) < 2 * ((k.1 + 1 : ℕ) : ℝ) := by positivity
    have hpos_den : (0 : ℝ) < ((k.1 + 2 : ℕ) : ℝ) := by positivity
    have hsq_real : scale k * scale k =
        2 * ((k.1 + 1 : ℕ) : ℝ) / ((k.1 + 2 : ℕ) : ℝ) := by
      dsimp only [scale]
      exact Real.mul_self_sqrt (div_nonneg hpos_num.le hpos_den.le)
    have hconj_s : star ((scale k : ℝ) : 𝕜) = ((scale k : ℝ) : 𝕜) := RCLike.conj_ofReal _
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, hconj_s, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hW_norm k, smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, hsq_real]
    have hone : (2 * ((k.1 + 1 : ℕ) : ℝ) / ((k.1 + 2 : ℕ) : ℝ)) *
        (((k.1 + 2 : ℕ) : ℝ) / (2 * ((k.1 + 1 : ℕ) : ℝ))) = 1 := by
      field_simp [hpos_num.ne', hpos_den.ne']
    rw [hone, RCLike.ofReal_one, one_smul]
  have hU_mul_conj : ∀ k : Fin p, U k * (U k)ᴴ = 1 :=
    fun k => mul_eq_one_comm.mp (hU_sq k)
  have hU_orth : ∀ {i j : Fin p}, i ≠ j → (U i)ᴴ * U j = -((U j)ᴴ * U i) := by
    have hW_anti : ∀ {i j : Fin p}, i ≠ j → (W i)ᴴ * W j = -((W j)ᴴ * W i) := by
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact eq_neg_of_add_eq_zero_left (hW_orth hlt)
      · exact eq_neg_of_add_eq_zero_right (hW_orth hgt)
    intro i j hij
    have hconj_si : star ((scale i : ℝ) : 𝕜) = ((scale i : ℝ) : 𝕜) := RCLike.conj_ofReal _
    have hconj_sj : star ((scale j : ℝ) : 𝕜) = ((scale j : ℝ) : 𝕜) := RCLike.conj_ofReal _
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hconj_si, hconj_sj,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm (scale i : 𝕜) (scale j : 𝕜), hW_anti hij, smul_neg]
  let idx0 : Fin p := ⟨0, hp⟩
  let idxSucc : Fin (p - 1) → Fin p := fun i => ⟨i.1 + 1, by omega⟩
  have hidx_ne : ∀ i : Fin (p - 1), idx0 ≠ idxSucc i := fun i h => by
    have := congrArg Fin.val h
    dsimp [idx0, idxSucc] at this
    omega
  refine
    { op := fun i => (U idx0)ᴴ * U (idxSucc i)
      skew := ?_
      sq_neg_one := ?_
      anticomm := ?_ }
  · intro i
    have hanti := hU_orth (hidx_ne i)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact (neg_eq_iff_eq_neg.mpr hanti).symm
  · intro i
    have hanti := hU_orth (hidx_ne i)
    calc ((U idx0)ᴴ * U (idxSucc i)) * ((U idx0)ᴴ * U (idxSucc i))
        = -(((U (idxSucc i))ᴴ * U idx0) * ((U idx0)ᴴ * U (idxSucc i))) := by
            rw [hanti, Matrix.neg_mul]
      _ = -((U (idxSucc i))ᴴ * (U idx0 * (U idx0)ᴴ) * U (idxSucc i)) := by
            simp only [Matrix.mul_assoc]
      _ = -((U (idxSucc i))ᴴ * U (idxSucc i)) := by
            rw [hU_mul_conj idx0, Matrix.mul_one]
      _ = -1 := by rw [hU_sq (idxSucc i)]
  · intro i j hij
    have hij' : idxSucc i ≠ idxSucc j := fun h =>
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp [idxSucc] at this; omega))
    have hij_orth := hU_orth hij'
    have hU_0_adj : U idx0 * (U idx0)ᴴ = 1 := hU_mul_conj idx0
    calc ((U idx0)ᴴ * U (idxSucc i)) * ((U idx0)ᴴ * U (idxSucc j))
        = -((U (idxSucc i))ᴴ * U idx0) * ((U idx0)ᴴ * U (idxSucc j)) := by
            rw [hU_orth (hidx_ne i), Matrix.neg_mul]
      _ = -((U (idxSucc i))ᴴ * (U idx0 * (U idx0)ᴴ) * U (idxSucc j)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((U (idxSucc i))ᴴ * U (idxSucc j)) := by
            rw [hU_0_adj, Matrix.mul_one]
      _ = (U (idxSucc j))ᴴ * U (idxSucc i) := by
            rw [hij_orth, neg_neg]
      _ = (U (idxSucc j))ᴴ * (U idx0 * (U idx0)ᴴ) * U (idxSucc i) := by
            rw [hU_0_adj, Matrix.mul_one]
      _ = ((U (idxSucc j))ᴴ * U idx0) * ((U idx0)ᴴ * U (idxSucc i)) := by
            simp only [Matrix.mul_assoc]
      _ = -(((U idx0)ᴴ * U (idxSucc j)) * ((U idx0)ᴴ * U (idxSucc i))) := by
            rw [hU_orth (hidx_ne j).symm, Matrix.neg_mul]

/-- **Lemma 5 (Real case)**: If `D : Fin p → Matrix (Fin r) (Fin r) ℝ` consists of isometries
(`Dᵢᴴ * Dᵢ = 1`) whose pairwise differences `Dᵢ - Dⱼ` (`i ≠ j`) are also isometries,
then `p ≤ hurwitzRadon r`. -/
theorem lemma_5_isometry_diff_bound_real {r p : ℕ} (hr : 0 < r)
    (D : Fin p → Matrix (Fin r) (Fin r) ℝ)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hdiff : ∀ {i j : Fin p}, i ≠ j → (D i - D j)ᴴ * (D i - D j) = 1) :
    p ≤ hurwitzRadon r := by
  by_cases hp : p = 0
  · subst hp
    exact Nat.zero_le _
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
  have hup := real_hurwitzRadon_upper hr (lemma5_anticomm_family hp1 D hiso hdiff)
  omega

/-- **Lemma 5 (Complex case)**: If `D : Fin p → Matrix (Fin r) (Fin r) ℂ` consists of isometries
(`Dᵢᴴ * Dᵢ = 1`) whose pairwise differences `Dᵢ - Dⱼ` (`i ≠ j`) are also isometries,
then `p ≤ complexCliffordBound r = 2 * v2 r + 2`. -/
theorem lemma_5_isometry_diff_bound_complex {r p : ℕ} (hr : 0 < r)
    (D : Fin p → Matrix (Fin r) (Fin r) ℂ)
    (hiso : ∀ i : Fin p, (D i)ᴴ * D i = 1)
    (hdiff : ∀ {i j : Fin p}, i ≠ j → (D i - D j)ᴴ * (D i - D j) = 1) :
    p ≤ complexCliffordBound r := by
  by_cases hp : p = 0
  · subst hp
    exact Nat.zero_le _
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp
  have hup := complex_clifford_upper hr (lemma5_anticomm_family hp1 D hiso hdiff)
  omega

end Lemma5

end ExactHalfRankMortality

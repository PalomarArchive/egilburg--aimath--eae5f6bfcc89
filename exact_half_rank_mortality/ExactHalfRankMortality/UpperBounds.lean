module

public import ExactHalfRankMortality.HurwitzRadon
public import ExactHalfRankMortality.Profiles
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Weyl Averaging, Anchor Coordinates, and Theorems 1 & 2 Upper Bounds

This module formalizes Section 4 (*The upper bound at half rank*) and Section 6
(*One additional real dimension*) of *Exact mortality at half rank* (public revision r4):
- **Weyl group-averaged unitary/orthogonal conjugation (`exists_unitary_conj_of_finite_subgroup`)**:
  for any finite subgroup `H ≤ GL (Fin r) 𝕜` (`RCLike 𝕜`), averaging `gᴴ * g` over `H` yields
  a positive-definite Hermitian matrix `P`, and `T := CFC.sqrt P` conjugates `H` into isometries:
  `∀ g ∈ H, (T * g * T⁻¹)ᴴ * (T * g * T⁻¹) = 1`.
- **Anchor-coordinate decomposition (`anchor_coordinates_of_matched_table`)**:
  given a `MatchedProfileTable` of size `q ≥ 2` in dimension `d = 2 * r + δ` (`δ ∈ {0, 1}`),
  converting the `q - 2` remaining rows and columns into anchor coordinates relative to two
  matched anchor positions produces `D, C : Fin (q - 2) → Matrix (Fin r) (Fin r) 𝕜` of
  isometries and remainder blocks `h : Fin (q - 2) → Matrix (Fin δ) (Fin r) 𝕜`,
  `t : Fin (q - 2) → Matrix (Fin r) (Fin δ) 𝕜` satisfying `D j + C j = -(t j * h j)`,
  off-diagonal isometric blocks `D i + C j + t i * h j = D i - D j + (t i - t j) * h j`
  (agreeing with `D i - D j` on `ker (h j)`, and similarly for `C iᴴ - C jᴴ` on `ker (t i)ᴴ`),
  and isometric off-diagonal differences when `δ = 0`.
- **Theorem 1 upper bounds**:
  - `theorem_1_upper_bound_real`: for `d = 2 * r` (`r ≥ 1`) over `ℝ`, `ℓ₀ ≤ hurwitzRadon r + 3`.
  - `theorem_1_upper_bound_complex`: for `d = 2 * r` (`r ≥ 1`) over `ℂ`, `ℓ₀ ≤ 2 * v2 r + 5`.
- **Theorem 2 upper bound**:
  - `theorem_2_upper_bound_real_2r_add_1_even_r`: even `r ≥ 2` via determinant parity +
    reflection replacement `R_j` (`-C_j = D_j * R_j`).
  - `theorem_2_upper_bound_real_2r_add_1_odd_r`: odd `r ≥ 3` (`q = 4`) via unique shared real
    eigenline `E` of `D₁ᵀ D₂`, `F = D_j E`, and `4 × 4` mod-2 invertible line table (`ZMod 2`).
  - `theorem_2_upper_bound_real_2r_add_1`: for `d = 2 * r + 1` (`r ≥ 2`) over `ℝ`,
    `ℓ₀ ≤ hurwitzRadon r + 3`.
-/

set_option autoImplicit false

namespace ExactHalfRankMortality

open Matrix

section WeylAveraging

/-- **Weyl group-averaging lemma**: Every finite subgroup `H ≤ GL (Fin r) 𝕜` (`RCLike 𝕜`)
can be conjugated into the unitary/orthogonal group: there exists an invertible `T` such that
`(T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹)ᴴ * (T * g * T⁻¹) = 1` for all `g ∈ H`. -/
theorem exists_unitary_conj_of_finite_subgroup {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    (H : Subgroup (GL (Fin r) 𝕜)) (hH : Set.Finite (H : Set (GL (Fin r) 𝕜))) :
    ∃ T : Matrix (Fin r) (Fin r) 𝕜, IsUnit T ∧
      ∀ g ∈ H,
        (T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹)ᴴ *
          (T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹) = 1 := by
  classical
  open scoped MatrixOrder ComplexOrder in
  let S : Finset (GL (Fin r) 𝕜) := hH.toFinset
  have hS_mem : ∀ g : GL (Fin r) 𝕜, g ∈ S ↔ g ∈ H := fun g => hH.mem_toFinset
  have hS_ne : S.Nonempty := ⟨1, (hS_mem 1).2 H.one_mem⟩
  let P : Matrix (Fin r) (Fin r) 𝕜 :=
    ∑ g ∈ S, (g : Matrix (Fin r) (Fin r) 𝕜)ᴴ * (g : Matrix (Fin r) (Fin r) 𝕜)
  have hP_posDef : P.PosDef := by
    refine Matrix.posDef_sum hS_ne fun g _ => ?_
    refine Matrix.PosDef.conjTranspose_mul_self _ ?_
    exact Matrix.mulVec_injective_of_isUnit g.isUnit
  have hP_unit : IsUnit P := hP_posDef.isUnit
  have hP_nonneg : (0 : Matrix (Fin r) (Fin r) 𝕜) ≤ P := hP_posDef.posSemidef.nonneg
  let T : Matrix (Fin r) (Fin r) 𝕜 := CFC.sqrt P
  have hT_sq : T * T = P := by
    simpa [T, sq] using CFC.sq_sqrt P hP_nonneg
  have hT_herm : Tᴴ = T := (CFC.sqrt_nonneg P).star_eq
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det] at hP_unit ⊢
    have hdet : T.det * T.det = P.det := by rw [← Matrix.det_mul, hT_sq]
    exact IsUnit.of_mul_eq_one (T.det * P.det⁻¹) (by
      calc T.det * (T.det * P.det⁻¹)
          = (T.det * T.det) * P.det⁻¹ := by ring
        _ = P.det * P.det⁻¹ := by rw [hdet]
        _ = 1 := mul_inv_cancel₀ hP_unit.ne_zero)
  have hT_det_unit : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).1 hT_unit
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT_det_unit
  have hT_mul_inv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT_det_unit
  have hT_inv_herm : (T⁻¹)ᴴ = T⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hT_herm]
  have hP_inv : ∀ g ∈ H, (g : Matrix (Fin r) (Fin r) 𝕜)ᴴ * P * (g : Matrix (Fin r) (Fin r) 𝕜) = P := by
    intro g hg
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_bij (fun x _ => x * g) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hS_mem] at hx ⊢
      exact H.mul_mem hx hg
    · intro x₁ _ x₂ _ h
      exact mul_right_cancel h
    · intro y hy
      refine ⟨y * g⁻¹, ?_, ?_⟩
      · rw [hS_mem] at hy ⊢
        exact H.mul_mem hy (H.inv_mem hg)
      · simp
    · intro x _
      have hmul : ((x * g : GL (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜) =
          (x : Matrix (Fin r) (Fin r) 𝕜) * (g : Matrix (Fin r) (Fin r) 𝕜) := rfl
      rw [hmul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  refine ⟨T, hT_unit, fun g hg => ?_⟩
  calc
    (T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹)ᴴ * (T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹)
        = (T⁻¹)ᴴ * (g : Matrix (Fin r) (Fin r) 𝕜)ᴴ * Tᴴ * (T * (g : Matrix (Fin r) (Fin r) 𝕜) * T⁻¹) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = T⁻¹ * ((g : Matrix (Fin r) (Fin r) 𝕜)ᴴ * (T * T) * (g : Matrix (Fin r) (Fin r) 𝕜)) * T⁻¹ := by
            rw [hT_inv_herm, hT_herm]
            simp only [Matrix.mul_assoc]
    _ = T⁻¹ * ((g : Matrix (Fin r) (Fin r) 𝕜)ᴴ * P * (g : Matrix (Fin r) (Fin r) 𝕜)) * T⁻¹ := by
            rw [hT_sq]
    _ = T⁻¹ * P * T⁻¹ := by rw [hP_inv g hg]
    _ = T⁻¹ * (T * T) * T⁻¹ := by rw [hT_sq]
    _ = (T⁻¹ * T) * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hT_inv_mul, hT_mul_inv, Matrix.mul_one]

end WeylAveraging

section AnchorCoordinates

/-- Anchor-coordinate normal form of a `MatchedProfileTable` with `q ≥ 2` in dimension `2 * r + δ`.
Taking matched positions `0` and `1` as anchors (conjugating the corner group `H` to isometries),
the remaining `p := q - 2` rows and columns have block forms `(I, C_j, h_j)ᵀ` and `(D_i, I, t_i)`
with `D_i, C_j` isometries, diagonal identity `D_j + C_j = -(t_j * h_j)`, and off-diagonal
blocks `D_i + C_j + t_i * h_j = D_i - D_j + (t_i - t_j) * h_j` (which are isometries, agreeing
with `D_i - D_j` on `ker (h_j)` and everywhere when `δ = 0`). -/
structure AnchorForm (𝕜 : Type*) [RCLike 𝕜] (r δ p : ℕ) where
  D : Fin p → Matrix (Fin r) (Fin r) 𝕜
  C : Fin p → Matrix (Fin r) (Fin r) 𝕜
  h : Fin p → Matrix (Fin δ) (Fin r) 𝕜
  t : Fin p → Matrix (Fin r) (Fin δ) 𝕜
  D_iso : ∀ i : Fin p, (D i)ᴴ * D i = 1
  C_iso : ∀ j : Fin p, (C j)ᴴ * C j = 1
  diag_rel : ∀ j : Fin p, D j + C j = -(t j * h j)
  off_diag_iso : ∀ {i j : Fin p}, i ≠ j →
    (D i - D j + (t i - t j) * h j)ᴴ * (D i - D j + (t i - t j) * h j) = 1

/-- **Anchor-coordinate decomposition**: Given a `MatchedProfileTable` of size `q ≥ 2`
in dimension `d = 2 * r + δ` (`r ≥ 1`), there exists an `AnchorForm 𝕜 r δ (q - 2)`. -/
theorem anchor_coordinates_of_matched_table {𝕜 : Type*} [RCLike 𝕜] {d r δ : ℕ}
    (hr : 0 < r) (hd : d = 2 * r + δ)
    {G : Set (Matrix (Fin d) (Fin d) 𝕜)}
    (T : MatchedProfileTable (r := r) G) (hq : 2 ≤ T.q) :
    Nonempty (AnchorForm 𝕜 r δ (T.q - 2)) := by
  classical
  let _ := hr
  obtain ⟨W, hW_unit, hW_iso⟩ := exists_unitary_conj_of_finite_subgroup T.H T.H_finite
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW_unit
  have hW_inv_mul : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW_det
  have hW_mul_inv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
  let i0 : Fin T.q := ⟨0, by omega⟩
  let i1 : Fin T.q := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
  have hi10 : i1 ≠ i0 := hi01.symm
  obtain ⟨g01, hg01_mem, hg01_eq⟩ := T.off_diag_mem hi01
  obtain ⟨g10, hg10_mem, hg10_eq⟩ := T.off_diag_mem hi10
  let R0 : Matrix (Fin r) (Fin d) 𝕜 := W * (↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * T.rowMat i0
  let R1 : Matrix (Fin r) (Fin d) 𝕜 := W * (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * T.rowMat i1
  let C0 : Matrix (Fin d) (Fin r) 𝕜 := T.colMat i0 * W⁻¹
  let C1 : Matrix (Fin d) (Fin r) 𝕜 := T.colMat i1 * W⁻¹
  have hR0C0 : R0 * C0 = 0 := by
    calc R0 * C0
        = W * (↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (T.rowMat i0 * T.colMat i0) * W⁻¹ := by
            simp only [R0, C0, Matrix.mul_assoc]
      _ = 0 := by rw [T.diag_zero i0, Matrix.mul_zero, Matrix.zero_mul]
  have hR1C1 : R1 * C1 = 0 := by
    calc R1 * C1
        = W * (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (T.rowMat i1 * T.colMat i1) * W⁻¹ := by
            simp only [R1, C1, Matrix.mul_assoc]
      _ = 0 := by rw [T.diag_zero i1, Matrix.mul_zero, Matrix.zero_mul]
  have hR0C1 : R0 * C1 = 1 := by
    calc R0 * C1
        = W * (↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (T.rowMat i0 * T.colMat i1) * W⁻¹ := by
            simp only [R0, C1, Matrix.mul_assoc]
      _ = W * ((↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (g01 : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
            rw [hg01_eq]; simp only [Matrix.mul_assoc]
      _ = W * 1 * W⁻¹ := by
            have hinv : (↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
                (g01 : Matrix (Fin r) (Fin r) 𝕜) = 1 := by
              change ((g01⁻¹ * g01 : GL (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜) = 1
              simp
            rw [hinv]
      _ = 1 := by rw [Matrix.mul_one, hW_mul_inv]
  have hR1C0 : R1 * C0 = 1 := by
    calc R1 * C0
        = W * (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (T.rowMat i1 * T.colMat i0) * W⁻¹ := by
            simp only [R1, C0, Matrix.mul_assoc]
      _ = W * ((↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (g10 : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
            rw [hg10_eq]; simp only [Matrix.mul_assoc]
      _ = W * 1 * W⁻¹ := by
            have hinv : (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
                (g10 : Matrix (Fin r) (Fin r) 𝕜) = 1 := by
              change ((g10⁻¹ * g10 : GL (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜) = 1
              simp
            rw [hinv]
      _ = 1 := by rw [Matrix.mul_one, hW_mul_inv]
  -- Split `Fin d → 𝕜` into `im C0 ⊕ im C1 ⊕ (ker R0 ∩ ker R1)` using projection `P = C0*R1 + C1*R0`.
  let P : Matrix (Fin d) (Fin d) 𝕜 := C0 * R1 + C1 * R0
  have hPR1 : R1 * P = R1 := by
    calc R1 * (C0 * R1 + C1 * R0)
        = (R1 * C0) * R1 + (R1 * C1) * R0 := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = R1 := by rw [hR1C0, hR1C1, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hPR0 : R0 * P = R0 := by
    calc R0 * (C0 * R1 + C1 * R0)
        = (R0 * C0) * R1 + (R0 * C1) * R0 := by simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = R0 := by rw [hR0C0, hR0C1, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hP_idem : P * P = P := by
    calc P * P
        = (C0 * R1 + C1 * R0) * P := rfl
      _ = C0 * (R1 * P) + C1 * (R0 * P) := by simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = P := by rw [hPR1, hPR0]
  have hP_rank : P.rank = 2 * r := by
    have hprod : Matrix.fromRows R1 R0 * P * Matrix.fromCols C0 C1 = 1 := by
      calc Matrix.fromRows R1 R0 * P * Matrix.fromCols C0 C1
          = Matrix.fromRows (R1 * P) (R0 * P) * Matrix.fromCols C0 C1 := by
              rw [Matrix.fromRows_mul]
        _ = Matrix.fromRows R1 R0 * Matrix.fromCols C0 C1 := by rw [hPR1, hPR0]
        _ = Matrix.fromBlocks (R1 * C0) (R1 * C1) (R0 * C0) (R0 * C1) :=
              Matrix.fromRows_mul_fromCols _ _ _ _
        _ = 1 := by rw [hR1C0, hR1C1, hR0C0, hR0C1, Matrix.fromBlocks_one]
    have hlo : 2 * r ≤ P.rank := by
      calc 2 * r = (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) 𝕜).rank := by
            rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin]; omega
        _ = (Matrix.fromRows R1 R0 * P * Matrix.fromCols C0 C1).rank := by rw [hprod]
        _ ≤ (Matrix.fromRows R1 R0 * P).rank := Matrix.rank_mul_le_left _ _
        _ ≤ P.rank := Matrix.rank_mul_le_right _ _
    have hhi : P.rank ≤ 2 * r := by
      have h1 : P.rank = (Matrix.fromCols C0 C1 * Matrix.fromRows R1 R0).rank := by
        rw [Matrix.fromCols_mul_fromRows]
      rw [h1]
      calc (Matrix.fromCols C0 C1 * Matrix.fromRows R1 R0).rank
          ≤ (Matrix.fromCols C0 C1).rank := Matrix.rank_mul_le_left _ _
        _ ≤ Fintype.card (Fin r ⊕ Fin r) := Matrix.rank_le_card_width _
        _ = 2 * r := by simp [two_mul]
    omega
  let kerLin : Submodule 𝕜 (Fin d → 𝕜) := LinearMap.range (1 - P).mulVecLin
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP_idem]; abel
  have hker_dim : Module.finrank 𝕜 kerLin = δ := by
    have hcomp : IsCompl (LinearMap.range P.mulVecLin) kerLin := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff]
        ext v
        simp only [Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_range]
        constructor
        · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
          have h1 : P.mulVecLin ((1 - P).mulVecLin y) = 0 := by
            rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_sub, Matrix.mul_one,
              hP_idem, sub_self, Matrix.mulVecLin_zero, LinearMap.zero_apply]
          have h2 : P.mulVecLin (P.mulVecLin x) = P.mulVecLin x := by
            rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hP_idem]
          rw [← h2, ← hy, h1]
        · intro hv; subst hv; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        have hsum : P.mulVecLin v + (1 - P).mulVecLin v = v := by
          rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
          abel
        rw [← hsum]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)
    have hsum := Submodule.finrank_add_eq_of_isCompl hcomp
    have hfin_d : Module.finrank 𝕜 (Fin d → 𝕜) = d := by simp
    rw [Matrix.finrank_range_mulVecLin] at hsum
    omega
  let bKer : Module.Basis (Fin δ) 𝕜 kerLin := Module.finBasisOfFinrankEq 𝕜 kerLin hker_dim
  let projKer : (Fin d → 𝕜) →ₗ[𝕜] kerLin :=
    { toFun := fun v => ⟨(1 - P).mulVecLin v, LinearMap.mem_range_self _ v⟩
      map_add' := fun u v => Subtype.ext (map_add _ u v)
      map_smul' := fun c u => Subtype.ext (map_smul _ c u) }
  have hprojKer_sub : projKer.comp kerLin.subtype = LinearMap.id := by
    ext1 ⟨x, y, rfl⟩
    apply Subtype.ext
    change (1 - P).mulVecLin ((1 - P).mulVecLin y) = (1 - P).mulVecLin y
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, h1P_idem]
  have hsub_projKer : kerLin.subtype.comp projKer = (1 - P).mulVecLin := by
    ext v
    rfl
  let C_ker : Matrix (Fin d) (Fin δ) 𝕜 :=
    LinearMap.toMatrix' (kerLin.subtype.comp bKer.equivFun.symm.toLinearMap)
  let R_ker : Matrix (Fin δ) (Fin d) 𝕜 :=
    LinearMap.toMatrix' (bKer.equivFun.toLinearMap.comp projKer)
  have hRker_Cker : R_ker * C_ker = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    change bKer.equivFun (projKer (kerLin.subtype (bKer.equivFun.symm x))) = x
    have h1 := congrArg (fun f : kerLin →ₗ[𝕜] kerLin => f (bKer.equivFun.symm x)) hprojKer_sub
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
    exact bKer.equivFun.apply_symm_apply x
  have hCker_Rker : C_ker * R_ker = 1 - P := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : (kerLin.subtype.comp bKer.equivFun.symm.toLinearMap).comp
        (bKer.equivFun.toLinearMap.comp projKer) = (1 - P).mulVecLin := by
      apply LinearMap.ext
      intro v
      change kerLin.subtype (bKer.equivFun.symm (bKer.equivFun (projKer v))) = (1 - P).mulVecLin v
      rw [bKer.equivFun.symm_apply_apply]
      exact congrArg (fun f : (Fin d → 𝕜) →ₗ[𝕜] (Fin d → 𝕜) => f v) hsub_projKer
    rw [hcomp, Matrix.toMatrix'_mulVecLin]
  have h1P_Cker : (1 - P) * C_ker = C_ker := by
    calc (1 - P) * C_ker
        = (C_ker * R_ker) * C_ker := by rw [hCker_Rker]
      _ = C_ker * (R_ker * C_ker) := Matrix.mul_assoc _ _ _
      _ = C_ker := by rw [hRker_Cker, Matrix.mul_one]
  have hRker_1P : R_ker * (1 - P) = R_ker := by
    calc R_ker * (1 - P)
        = R_ker * (C_ker * R_ker) := by rw [hCker_Rker]
      _ = (R_ker * C_ker) * R_ker := (Matrix.mul_assoc _ _ _).symm
      _ = R_ker := by rw [hRker_Cker, Matrix.one_mul]
  have hR1_Cker : R1 * C_ker = 0 := by
    calc R1 * C_ker
        = R1 * ((1 - P) * C_ker) := by rw [h1P_Cker]
      _ = (R1 * (1 - P)) * C_ker := (Matrix.mul_assoc _ _ _).symm
      _ = (R1 - R1 * P) * C_ker := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hPR1, sub_self, Matrix.zero_mul]
  have hR0_Cker : R0 * C_ker = 0 := by
    calc R0 * C_ker
        = R0 * ((1 - P) * C_ker) := by rw [h1P_Cker]
      _ = (R0 * (1 - P)) * C_ker := (Matrix.mul_assoc _ _ _).symm
      _ = (R0 - R0 * P) * C_ker := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 0 := by rw [hPR0, sub_self, Matrix.zero_mul]
  have hRker_C0 : R_ker * C0 = 0 := by
    calc R_ker * C0
        = (R_ker * (1 - P)) * C0 := by rw [hRker_1P]
      _ = R_ker * ((1 - P) * C0) := Matrix.mul_assoc _ _ _
      _ = R_ker * (C0 - (C0 * R1 + C1 * R0) * C0) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = R_ker * (C0 - C0) := by
            rw [Matrix.add_mul, Matrix.mul_assoc C0 R1 C0, hR1C0, Matrix.mul_one,
              Matrix.mul_assoc C1 R0 C0, hR0C0, Matrix.mul_zero, add_zero]
      _ = 0 := by rw [sub_self, Matrix.mul_zero]
  have hRker_C1 : R_ker * C1 = 0 := by
    calc R_ker * C1
        = (R_ker * (1 - P)) * C1 := by rw [hRker_1P]
      _ = R_ker * ((1 - P) * C1) := Matrix.mul_assoc _ _ _
      _ = R_ker * (C1 - (C0 * R1 + C1 * R0) * C1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = R_ker * (C1 - C1) := by
            rw [Matrix.add_mul, Matrix.mul_assoc C0 R1 C1, hR1C1, Matrix.mul_zero, zero_add,
              Matrix.mul_assoc C1 R0 C1, hR0C1, Matrix.mul_one]
      _ = 0 := by rw [sub_self, Matrix.mul_zero]
  have hCR_completeness : C0 * R1 + C1 * R0 + C_ker * R_ker = 1 := by
    change P + C_ker * R_ker = 1
    rw [hCker_Rker]
    abel
  -- Define remaining indices `idx j = ⟨j.1 + 2, _⟩` for `j : Fin (T.q - 2)`.
  let p := T.q - 2
  let idx : Fin p → Fin T.q := fun j => ⟨j.1 + 2, by omega⟩
  have hidx_ne_i0 : ∀ j : Fin p, idx j ≠ i0 := fun j h => by
    have := congrArg Fin.val h; dsimp [idx, i0] at this; omega
  have hidx_ne_i1 : ∀ j : Fin p, idx j ≠ i1 := fun j h => by
    have := congrArg Fin.val h; dsimp [idx, i1] at this; omega
  have hidx_inj : Function.Injective idx := fun a b h => by
    have := congrArg Fin.val h; dsimp [idx] at this; exact Fin.ext (by omega)
  let g1_col : Fin p → GL (Fin r) 𝕜 := fun j => (T.off_diag_mem (hidx_ne_i1 j).symm).choose
  have hg1_col_mem : ∀ j : Fin p, g1_col j ∈ T.H := fun j =>
    (T.off_diag_mem (hidx_ne_i1 j).symm).choose_spec.1
  have hg1_col_eq : ∀ j : Fin p, T.rowMat i1 * T.colMat (idx j) = (g1_col j : Matrix (Fin r) (Fin r) 𝕜) :=
    fun j => (T.off_diag_mem (hidx_ne_i1 j).symm).choose_spec.2
  let g1_row : Fin p → GL (Fin r) 𝕜 := fun i => (T.off_diag_mem (hidx_ne_i1 i)).choose
  have hg1_row_mem : ∀ i : Fin p, g1_row i ∈ T.H := fun i =>
    (T.off_diag_mem (hidx_ne_i1 i)).choose_spec.1
  have hg1_row_eq : ∀ i : Fin p, T.rowMat (idx i) * T.colMat i1 = (g1_row i : Matrix (Fin r) (Fin r) 𝕜) :=
    fun i => (T.off_diag_mem (hidx_ne_i1 i)).choose_spec.2
  -- Normalized columns `colNorm j = T.colMat (idx j) * (g1_col j)⁻¹ * g10 * W⁻¹` satisfy `R1 * colNorm j = 1`.
  -- Normalized rows `rowNorm i = W * (g1_row i)⁻¹ * T.rowMat (idx i)` satisfy `rowNorm i * C1 = 1`.
  let colNorm : Fin p → Matrix (Fin d) (Fin r) 𝕜 := fun j =>
    T.colMat (idx j) * (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹
  let rowNorm : Fin p → Matrix (Fin r) (Fin d) 𝕜 := fun i =>
    W * (↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * T.rowMat (idx i)
  have hR1_colNorm : ∀ j : Fin p, R1 * colNorm j = 1 := by
    intro j
    calc R1 * colNorm j
        = W * (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (T.rowMat i1 * T.colMat (idx j)) *
            (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
            simp only [R1, colNorm, Matrix.mul_assoc]
      _ = W * ((↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
            (g1_col j : Matrix (Fin r) (Fin r) 𝕜) *
            (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
            rw [hg1_col_eq j]; simp only [Matrix.mul_assoc]
      _ = W * 1 * W⁻¹ := by
            have hid : (↑g10⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
                (g1_col j : Matrix (Fin r) (Fin r) 𝕜) *
                (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) = 1 := by
              change ((g10⁻¹ * g1_col j * ((g1_col j)⁻¹ * g10) : GL (Fin r) 𝕜) :
                Matrix (Fin r) (Fin r) 𝕜) = 1
              simp
            rw [hid]
      _ = 1 := by rw [Matrix.mul_one, hW_mul_inv]
  have hrowNorm_C1 : ∀ i : Fin p, rowNorm i * C1 = 1 := by
    intro i
    calc rowNorm i * C1
        = W * (↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
            (T.rowMat (idx i) * T.colMat i1) * W⁻¹ := by
            simp only [rowNorm, C1, Matrix.mul_assoc]
      _ = W * ((↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
            (g1_row i : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
            rw [hg1_row_eq i]; simp only [Matrix.mul_assoc]
      _ = W * 1 * W⁻¹ := by
            have hid : (↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
                (g1_row i : Matrix (Fin r) (Fin r) 𝕜) = 1 := by
              change (((g1_row i)⁻¹ * g1_row i : GL (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜) = 1
              simp
            rw [hid]
      _ = 1 := by rw [Matrix.mul_one, hW_mul_inv]
  let D : Fin p → Matrix (Fin r) (Fin r) 𝕜 := fun i => rowNorm i * C0
  let C : Fin p → Matrix (Fin r) (Fin r) 𝕜 := fun j => R0 * colNorm j
  let h : Fin p → Matrix (Fin δ) (Fin r) 𝕜 := fun j => R_ker * colNorm j
  let t : Fin p → Matrix (Fin r) (Fin δ) 𝕜 := fun i => rowNorm i * C_ker
  have hD_mem_H : ∀ i : Fin p, ∃ g ∈ T.H, D i = W * (g : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
    intro i
    obtain ⟨g, hgH, hg_eq⟩ := T.off_diag_mem (hidx_ne_i0 i)
    refine ⟨(g1_row i)⁻¹ * g, T.H.mul_mem (T.H.inv_mem (hg1_row_mem i)) hgH, ?_⟩
    calc D i = W * (↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
          (T.rowMat (idx i) * T.colMat i0) * W⁻¹ := by
          simp only [D, rowNorm, C0, Matrix.mul_assoc]
      _ = W * ((↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
            (g : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
          rw [hg_eq]; simp only [Matrix.mul_assoc]
      _ = W * (((g1_row i)⁻¹ * g : GL (Fin r) 𝕜) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := rfl
  have hC_mem_H : ∀ j : Fin p, ∃ g ∈ T.H, C j = W * (g : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
    intro j
    obtain ⟨g, hgH, hg_eq⟩ := T.off_diag_mem (hidx_ne_i0 j).symm
    refine ⟨g01⁻¹ * g * (g1_col j)⁻¹ * g10,
        T.H.mul_mem (T.H.mul_mem (T.H.mul_mem (T.H.inv_mem hg01_mem) hgH)
          (T.H.inv_mem (hg1_col_mem j))) hg10_mem, ?_⟩
    calc C j = W * (↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
          (T.rowMat i0 * T.colMat (idx j)) *
          (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
          simp only [C, R0, colNorm, Matrix.mul_assoc]
      _ = W * ((↑g01⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (g : Matrix (Fin r) (Fin r) 𝕜) *
            (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
          rw [hg_eq]; simp only [Matrix.mul_assoc]
      _ = W * ((g01⁻¹ * g * (g1_col j)⁻¹ * g10 : GL (Fin r) 𝕜) :
            Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
          simp only [Units.val_mul, Matrix.mul_assoc]
  have hprod_expand : ∀ i j : Fin p, rowNorm i * colNorm j = D i + C j + t i * h j := by
    intro i j
    calc rowNorm i * colNorm j
        = rowNorm i * (C0 * R1 + C1 * R0 + C_ker * R_ker) * colNorm j := by
            rw [hCR_completeness, Matrix.mul_one]
      _ = (rowNorm i * C0) * (R1 * colNorm j) +
            (rowNorm i * C1) * (R0 * colNorm j) +
            (rowNorm i * C_ker) * (R_ker * colNorm j) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D i * 1 + 1 * C j + t i * h j := by
            rw [hR1_colNorm j, hrowNorm_C1 i]
      _ = D i + C j + t i * h j := by rw [Matrix.mul_one, Matrix.one_mul]
  have hdiag_rel : ∀ j : Fin p, D j + C j = -(t j * h j) := by
    intro j
    have h0 : rowNorm j * colNorm j = 0 := by
      calc rowNorm j * colNorm j
          = W * (↑(g1_row j)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
              (T.rowMat (idx j) * T.colMat (idx j)) *
              (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
              simp only [rowNorm, colNorm, Matrix.mul_assoc]
        _ = 0 := by simp only [T.diag_zero (idx j), Matrix.mul_zero, Matrix.zero_mul]
    rw [hprod_expand j j] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hoff_diag_mem_H : ∀ {i j : Fin p}, i ≠ j →
      ∃ g ∈ T.H, D i - D j + (t i - t j) * h j = W * (g : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
    intro i j hij
    have hne : idx i ≠ idx j := fun e => hij (hidx_inj e)
    obtain ⟨g, hgH, hg_eq⟩ := T.off_diag_mem hne
    have hdiff_eq : D i - D j + (t i - t j) * h j = rowNorm i * colNorm j := by
      have hCj : C j = -D j - t j * h j := by
        calc C j = (D j + C j) - D j := by abel
          _ = -(t j * h j) - D j := by rw [hdiag_rel j]
          _ = -D j - t j * h j := by abel
      rw [hprod_expand i j, hCj, Matrix.sub_mul]
      abel
    refine ⟨(g1_row i)⁻¹ * g * (g1_col j)⁻¹ * g10,
        T.H.mul_mem (T.H.mul_mem (T.H.mul_mem (T.H.inv_mem (hg1_row_mem i)) hgH)
          (T.H.inv_mem (hg1_col_mem j))) hg10_mem, ?_⟩
    rw [hdiff_eq]
    calc rowNorm i * colNorm j
        = W * (↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) *
            (T.rowMat (idx i) * T.colMat (idx j)) *
            (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
            simp only [rowNorm, colNorm, Matrix.mul_assoc]
      _ = W * ((↑(g1_row i)⁻¹ : Matrix (Fin r) (Fin r) 𝕜) * (g : Matrix (Fin r) (Fin r) 𝕜) *
            (↑((g1_col j)⁻¹ * g10) : Matrix (Fin r) (Fin r) 𝕜)) * W⁻¹ := by
            rw [hg_eq]; simp only [Matrix.mul_assoc]
      _ = W * (((g1_row i)⁻¹ * g * (g1_col j)⁻¹ * g10 : GL (Fin r) 𝕜) :
            Matrix (Fin r) (Fin r) 𝕜) * W⁻¹ := by
            simp only [Units.val_mul, Matrix.mul_assoc]
  exact ⟨{
    D := D
    C := C
    h := h
    t := t
    D_iso := fun i => by
      obtain ⟨g, hgH, hg_eq⟩ := hD_mem_H i
      rw [hg_eq]
      exact hW_iso g hgH
    C_iso := fun j => by
      obtain ⟨g, hgH, hg_eq⟩ := hC_mem_H j
      rw [hg_eq]
      exact hW_iso g hgH
    diag_rel := hdiag_rel
    off_diag_iso := fun {i j} hij => by
      obtain ⟨g, hgH, hg_eq⟩ := hoff_diag_mem_H hij
      rw [hg_eq]
      exact hW_iso g hgH
  }⟩

/-- For `δ = 0`, `(t_i - t_j) * h_j = 0`, so `D_i - D_j` is an isometry for `i ≠ j`. -/
lemma anchorForm_zero_delta_diff_iso {𝕜 : Type*} [RCLike 𝕜] {r p : ℕ}
    (A : AnchorForm 𝕜 r 0 p) {i j : Fin p} (hij : i ≠ j) :
    (A.D i - A.D j)ᴴ * (A.D i - A.D j) = 1 := by
  have hth : (A.t i - A.t j) * A.h j = 0 := by
    ext a b
    simp [Matrix.mul_apply]
  have h := A.off_diag_iso hij
  rwa [hth, add_zero] at h

end AnchorCoordinates

section Theorem1UpperBounds

/-- **Theorem 1 (Real upper bound)**: In dimension `d = 2 * r` (`r ≥ 1`), any finite mortal
real matrix monoid with least positive rank `r` satisfies `ℓ₀ ≤ hurwitzRadon r + 3`. -/
theorem theorem_1_upper_bound_real {d r : ℕ} (hr : 0 < r) (hd : d = 2 * r)
    {G : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hmort : IsMortalMonoid G) (hrank : leastPosRank G = r) :
    shortestZeroLen G ≤ hurwitzRadon r + 3 := by
  have hlo : 2 * leastPosRank G ≤ d := by omega
  have hhi : d < 3 * leastPosRank G := by omega
  have hHR : 1 ≤ hurwitzRadon r := hurwitzRadon_pos r
  rcases lemma_4_matched_profiles hmort hlo hhi with hle3 | hT
  · omega
  obtain ⟨T0⟩ := hT
  have hT_cast : Nonempty (MatchedProfileTable (r := r) G) := by
    rw [← hrank]
    exact ⟨T0⟩
  obtain ⟨T⟩ := hT_cast
  by_cases hq : 2 ≤ T.q
  · obtain ⟨A⟩ := anchor_coordinates_of_matched_table hr (by omega : d = 2 * r + 0) T hq
    have hp : T.q - 2 ≤ hurwitzRadon r :=
      lemma_5_isometry_diff_bound_real hr A.D A.D_iso (fun hij => anchorForm_zero_delta_diff_iso A hij)
    have hlen := T.len_le
    omega
  · have hlen := T.len_le
    omega

/-- **Theorem 1 (Complex upper bound)**: In dimension `d = 2 * r` (`r ≥ 1`), any finite mortal
complex matrix monoid with least positive rank `r` satisfies `ℓ₀ ≤ 2 * v2 r + 5`. -/
theorem theorem_1_upper_bound_complex {d r : ℕ} (hr : 0 < r) (hd : d = 2 * r)
    {G : Set (Matrix (Fin d) (Fin d) ℂ)}
    (hmort : IsMortalMonoid G) (hrank : leastPosRank G = r) :
    shortestZeroLen G ≤ 2 * v2 r + 5 := by
  have hlo : 2 * leastPosRank G ≤ d := by omega
  have hhi : d < 3 * leastPosRank G := by omega
  rcases lemma_4_matched_profiles hmort hlo hhi with hle3 | hT
  · omega
  obtain ⟨T0⟩ := hT
  have hT_cast : Nonempty (MatchedProfileTable (r := r) G) := by
    rw [← hrank]
    exact ⟨T0⟩
  obtain ⟨T⟩ := hT_cast
  by_cases hq : 2 ≤ T.q
  · obtain ⟨A⟩ := anchor_coordinates_of_matched_table hr (by omega : d = 2 * r + 0) T hq
    have hp : T.q - 2 ≤ complexCliffordBound r :=
      lemma_5_isometry_diff_bound_complex hr A.D A.D_iso
        (fun hij => anchorForm_zero_delta_diff_iso A hij)
    have hcb : complexCliffordBound r = 2 * v2 r + 2 := rfl
    have hlen := T.len_le
    omega
  · have hlen := T.len_le
    omega

end Theorem1UpperBounds

section Theorem2Helpers

private lemma real_isometry_mul_self_eq_one {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  mul_eq_one_comm.mp hU

private lemma real_isometry_det_eq_pm_one {r : ℕ} {U : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᴴ * U = 1) : U.det = 1 ∨ U.det = -1 := by
  have hsq : U.det * U.det = 1 := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_one] at h1
    exact h1
  exact mul_self_eq_one_iff.mp hsq

private lemma real_ker_codim_le_one {r : ℕ} (h : Matrix (Fin 1) (Fin r) ℝ) :
    r - 1 ≤ Module.finrank ℝ (LinearMap.ker h.mulVecLin) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker h.mulVecLin
  have hrange_le : Module.finrank ℝ (LinearMap.range h.mulVecLin) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range h.mulVecLin)
        ≤ Module.finrank ℝ (Fin 1 → ℝ) := Submodule.finrank_le _
      _ = 1 := by simp
  have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
  omega

private lemma real_dot_mulVec_self {r m : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (v : Fin r → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
  have h : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) :=
    (Matrix.dotProduct_transpose_mulVec M v (M *ᵥ v)).symm
  rw [h, Matrix.mulVec_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma real_dot_mulVec_mulVec {r m : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (x y : Fin r → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = x ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
  rw [dotProduct_comm (M *ᵥ x) (M *ᵥ y), ← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]

private lemma orthonormalBasis_coe_ne_zero {r : ℕ}
    (b : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r))) (k : Fin r) :
    (⇑(b k) : Fin r → ℝ) ≠ 0 := by
  intro h0
  have h0' : (b k).ofLp = 0 := by ext i; exact congrFun h0 i
  have hnorm : inner ℝ (b k) (b k) = (1 : ℝ) := by
    have h := (orthonormal_iff_ite.mp b.orthonormal) k k
    simp only [ite_true] at h
    exact h
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, h0', dotProduct_zero] at hnorm
  linarith

private lemma form_of_anchor_off_diag {r : ℕ}
    {U V : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h1 : Matrix (Fin 1) (Fin r) ℝ)
    (tdiff : Matrix (Fin r) (Fin 1) ℝ)
    (hoff : (U - V + tdiff * h1)ᴴ * (U - V + tdiff * h1) = 1) :
    ∀ v ∈ LinearMap.ker h1.mulVecLin,
      v ⬝ᵥ ((1 - Uᵀ * V - Vᵀ * U) *ᵥ v) = 0 := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have hdiff_v : (U - V + tdiff * h1) *ᵥ v = (U - V) *ᵥ v := by
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, add_zero]
  have hnorm_lhs : ((U - V) *ᵥ v) ⬝ᵥ ((U - V) *ᵥ v) = v ⬝ᵥ v := by
    calc ((U - V) *ᵥ v) ⬝ᵥ ((U - V) *ᵥ v)
        = ((U - V + tdiff * h1) *ᵥ v) ⬝ᵥ ((U - V + tdiff * h1) *ᵥ v) := by rw [hdiff_v]
      _ = v ⬝ᵥ (((U - V + tdiff * h1)ᴴ * (U - V + tdiff * h1)) *ᵥ v) :=
            real_dot_mulVec_self _ v
      _ = v ⬝ᵥ v := by rw [hoff, Matrix.one_mulVec]
  have hnorm_expand : ((U - V) *ᵥ v) ⬝ᵥ ((U - V) *ᵥ v) =
      v ⬝ᵥ ((2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U) *ᵥ v) := by
    have hUV : (U - V)ᴴ * (U - V) = 2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hU, hV, two_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      abel
    calc ((U - V) *ᵥ v) ⬝ᵥ ((U - V) *ᵥ v)
        = v ⬝ᵥ (((U - V)ᴴ * (U - V)) *ᵥ v) := real_dot_mulVec_self _ v
      _ = v ⬝ᵥ ((2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U) *ᵥ v) := by rw [hUV]
  have heq : v ⬝ᵥ ((2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U) *ᵥ v) = v ⬝ᵥ v :=
    hnorm_expand.symm.trans hnorm_lhs
  have hsplit : v ⬝ᵥ ((2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U) *ᵥ v) =
      v ⬝ᵥ v + v ⬝ᵥ ((1 - Uᵀ * V - Vᵀ * U) *ᵥ v) := by
    have hmat : 2 • (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - Vᵀ * U =
        1 + (1 - Uᵀ * V - Vᵀ * U) := by
      rw [two_smul]; abel
    rw [hmat, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  linarith

private lemma anchor_dual_off_diag_iso {r δ p : ℕ}
    (A : AnchorForm ℝ r δ p) {i j : Fin p} (hij : i ≠ j) :
    ((A.C i)ᵀ - (A.C j)ᵀ + ((A.h i)ᵀ - (A.h j)ᵀ) * (A.t j)ᵀ)ᴴ *
      ((A.C i)ᵀ - (A.C j)ᵀ + ((A.h i)ᵀ - (A.h j)ᵀ) * (A.t j)ᵀ) = 1 := by
  have heq : (A.C i)ᵀ - (A.C j)ᵀ + ((A.h i)ᵀ - (A.h j)ᵀ) * (A.t j)ᵀ =
      (A.D j - A.D i + (A.t j - A.t i) * A.h i)ᵀ := by
    have hCi : A.C i = -A.D i - A.t i * A.h i := by
      calc A.C i = (A.D i + A.C i) - A.D i := by abel
        _ = -(A.t i * A.h i) - A.D i := by rw [A.diag_rel i]
        _ = -A.D i - A.t i * A.h i := by abel
    have hCj : A.C j = -A.D j - A.t j * A.h j := by
      calc A.C j = (A.D j + A.C j) - A.D j := by abel
        _ = -(A.t j * A.h j) - A.D j := by rw [A.diag_rel j]
        _ = -A.D j - A.t j * A.h j := by abel
    rw [hCi, hCj]
    simp only [Matrix.sub_mul, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_neg,
      Matrix.transpose_mul]
    abel
  rw [heq]
  have hoff := A.off_diag_iso hij.symm
  have hoff_mul := real_isometry_mul_self_eq_one hoff
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hoff_mul ⊢
  rw [← Matrix.transpose_mul, hoff_mul, Matrix.transpose_one]

private lemma form_of_anchor_off_diag_dual {r p : ℕ}
    (A : AnchorForm ℝ r 1 p) {i j : Fin p} (hij : i ≠ j) :
    ∀ v ∈ LinearMap.ker (A.t j)ᵀ.mulVecLin,
      v ⬝ᵥ ((1 - A.C i * (A.C j)ᵀ - A.C j * (A.C i)ᵀ) *ᵥ v) = 0 := by
  have hCi : ((A.C i)ᵀ)ᴴ * (A.C i)ᵀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hi := real_isometry_mul_self_eq_one (A.C_iso i)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hi
  have hCj : ((A.C j)ᵀ)ᴴ * (A.C j)ᵀ = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    have hj := real_isometry_mul_self_eq_one (A.C_iso j)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hj
  have hform := form_of_anchor_off_diag hCi hCj (A.t j)ᵀ ((A.h i)ᵀ - (A.h j)ᵀ)
    (anchor_dual_off_diag_iso A hij)
  simpa [Matrix.transpose_transpose] using hform

private lemma orthogonal_symm_part_eig {r : ℕ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    let H := (2 : ℝ)⁻¹ • (Q + Qᵀ)
    Hᵀ = H ∧ H * Q = Q * H ∧
    (∀ v : Fin r → ℝ, ∀ μ : ℝ, H *ᵥ v = μ • v →
      (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v ∧
      H *ᵥ (Q *ᵥ v) = μ • (Q *ᵥ v) ∧
      ((Q *ᵥ v - μ • v) ⬝ᵥ (Q *ᵥ v - μ • v) = (1 - μ * μ) * (v ⬝ᵥ v))) := by
  intro H
  have hQ_mul_t : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hH_symm : Hᵀ = H := by
    dsimp only [H]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hH_comm : H * Q = Q * H := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hQ_mul_t, hQ]
  refine ⟨hH_symm, hH_comm, fun v μ hv => ?_⟩
  have hnorm : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
    rw [real_dot_mulVec_mulVec Q v v, hQ, Matrix.one_mulVec]
  have hHQv : H *ᵥ (Q *ᵥ v) = μ • (Q *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hH_comm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have hdot_Qv_v : v ⬝ᵥ (Q *ᵥ v) = μ * (v ⬝ᵥ v) := by
    have h1 : v ⬝ᵥ (H *ᵥ v) = μ * (v ⬝ᵥ v) := by
      rw [hv, dotProduct_smul, smul_eq_mul]
    have h2 : v ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) := by
      dsimp only [H]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
      have hQt : v ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ (Q *ᵥ v) := Matrix.dotProduct_transpose_mulVec Q v v
      rw [hQt, ← two_smul ℝ, smul_eq_mul, smul_eq_mul]
      ring
    linarith
  have hsq : (Q *ᵥ v - μ • v) ⬝ᵥ (Q *ᵥ v - μ • v) = (1 - μ * μ) * (v ⬝ᵥ v) := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [hnorm, show (Q *ᵥ v) ⬝ᵥ v = v ⬝ᵥ (Q *ᵥ v) from dotProduct_comm _ _, hdot_Qv_v]
    ring
  exact ⟨hnorm, hHQv, hsq⟩

private lemma orthogonal_eigenspace_even_or_real_eig {r : ℕ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (μ : ℝ)
    (hμ_ne_1 : μ ≠ 1) (hμ_ne_neg1 : μ ≠ -1) :
    let Eμ := LinearMap.ker ((2 : ℝ)⁻¹ • (Q + Qᵀ) - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
    Even (Module.finrank ℝ Eμ) := by
  intro Eμ
  let H := (2 : ℝ)⁻¹ • (Q + Qᵀ)
  have ⟨hH_symm, hH_comm, hprop⟩ := orthogonal_symm_part_eig hQ
  have hEμ_mem : ∀ v : Fin r → ℝ, v ∈ Eμ ↔ H *ᵥ v = μ • v := by
    intro v
    simp only [Eμ, H, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hQ_pres : ∀ v ∈ Eμ, Q *ᵥ v ∈ Eμ := by
    intro v hv
    rw [hEμ_mem] at hv ⊢
    exact (hprop v μ hv).2.1
  -- On `Eμ`, `J := (Q - μ I)|_{Eμ}` satisfies `Jᵀ = -J` and `J² = -(1 - μ²) I`!
  -- Wait: if `1 - μ² < 0`, `‖(Q - μ I) v‖² = (1 - μ²) ‖v‖²` forces `v = 0`, so `Eμ = ⊥` (dim 0, even!).
  -- If `1 - μ² > 0`, `K := (Real.sqrt (1 - μ²))⁻¹ • (Q - μ I)|_{Eμ}` is skew-adjoint with `K² = -I`,
  -- so `(det K)² = (-1)^(dim Eμ)` forces `Even (dim Eμ)`!
  by_cases hμ_sq : 1 - μ * μ ≤ 0
  · have hbot : Eμ = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_bot]
      have hv_eig : H *ᵥ v = μ • v := (hEμ_mem v).mp hv
      have hsq := (hprop v μ hv_eig).2.2
      have hnonneg : 0 ≤ (Q *ᵥ v - μ • v) ⬝ᵥ (Q *ᵥ v - μ • v) := by
        simpa using dotProduct_star_self_nonneg (Q *ᵥ v - μ • v)
      have hv_nonneg : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
      rcases eq_or_lt_of_le hμ_sq with h0 | hlt
      · have : μ * μ = 1 := by linarith
        rcases mul_self_eq_one_iff.mp this with rfl | rfl <;> contradiction
      · have hle0 : (1 - μ * μ) * (v ⬝ᵥ v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hμ_sq hv_nonneg
        have hv0 : v ⬝ᵥ v = 0 := by nlinarith
        exact dotProduct_self_eq_zero.mp hv0
    rw [hbot, finrank_bot]
    exact ⟨0, rfl⟩
  · have hpos : 0 < 1 - μ * μ := lt_of_not_ge hμ_sq
    let s := Real.sqrt (1 - μ * μ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s * s = 1 - μ * μ := Real.mul_self_sqrt hpos.le
    have hQ_lin : ∀ v ∈ Eμ, Q.mulVecLin v ∈ Eμ := fun v hv => hQ_pres v hv
    let Q_E : Eμ →ₗ[ℝ] Eμ := Q.mulVecLin.restrict hQ_lin
    let K_E : Eμ →ₗ[ℝ] Eμ := s⁻¹ • (Q_E - μ • LinearMap.id)
    have hK_sq : K_E * K_E = -1 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change s⁻¹ • (Q *ᵥ (s⁻¹ • (Q *ᵥ v.1 - μ • v.1)) - μ • (s⁻¹ • (Q *ᵥ v.1 - μ • v.1))) = -v.1
      have hQ_t_v : Qᵀ *ᵥ v.1 = (2 * μ) • v.1 - Q *ᵥ v.1 := by
        have hv_eig : H *ᵥ v.1 = μ • v.1 := (hEμ_mem v.1).mp v.2
        have hsum : Q *ᵥ v.1 + Qᵀ *ᵥ v.1 = (2 * μ) • v.1 := by
          dsimp only [H] at hv_eig
          rw [Matrix.smul_mulVec, Matrix.add_mulVec] at hv_eig
          have h2 := congrArg (fun x => (2 : ℝ) • x) hv_eig
          rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul, smul_smul] at h2
          exact h2
        rw [← hsum]
        abel
      have hQ2_v : Q *ᵥ (Q *ᵥ v.1) = (2 * μ) • (Q *ᵥ v.1) - v.1 := by
        have h1 := congrArg (fun w => Q *ᵥ w) hQ_t_v
        rw [Matrix.mulVec_mulVec, show Q * Qᵀ = 1 from mul_eq_one_comm.mp hQ,
          Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul] at h1
        have h2 := congrArg (fun w => (2 * μ) • (Q *ᵥ v.1) - w) h1
        calc Q *ᵥ (Q *ᵥ v.1) = (2 * μ) • (Q *ᵥ v.1) - ((2 * μ) • (Q *ᵥ v.1) - Q *ᵥ (Q *ᵥ v.1)) := by abel
          _ = (2 * μ) • (Q *ᵥ v.1) - v.1 := h2.symm
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hQ2_v]
      have hcoeff : s⁻¹ * s⁻¹ * (1 - μ * μ) = 1 := by
        rw [← hs_sq]
        field_simp [hs_pos.ne']
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      linear_combination (-(v.1 i)) * hcoeff
    let bE := Module.finBasis ℝ Eμ
    let M_K := LinearMap.toMatrix bE bE K_E
    have hM_sq : M_K * M_K = -1 := by
      rw [← LinearMap.toMatrix_mul, hK_sq]
      change LinearMap.toMatrix bE bE (-LinearMap.id) = -1
      have hneg : (-LinearMap.id : Eμ →ₗ[ℝ] Eμ) = (-1 : ℝ) • LinearMap.id := by
        apply LinearMap.ext; intro x; simp
      rw [hneg, map_smul, LinearMap.toMatrix_id, neg_one_smul]
    have hdet := congrArg Matrix.det hM_sq
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at hdet
    have hnonneg : 0 ≤ M_K.det * M_K.det := mul_self_nonneg _
    by_contra hnot_even
    have hodd : Odd (Module.finrank ℝ Eμ) := Nat.not_even_iff_odd.mp hnot_even
    rw [hodd.neg_one_pow] at hdet
    linarith

private lemma orthogonal_no_real_eig_of_symm_zero_ker {r : ℕ}
    (U V : Matrix (Fin r) (Fin r) ℝ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h1 : Matrix (Fin 1) (Fin r) ℝ)
    (tdiff : Matrix (Fin r) (Fin 1) ℝ)
    (hoff : (U - V + tdiff * h1)ᴴ * (U - V + tdiff * h1) = 1)
    (hno_pos1 : ∀ v : Fin r → ℝ, (Uᵀ * V) *ᵥ v = v → v = 0)
    (hno_neg1 : ∀ v : Fin r → ℝ, (Uᵀ * V) *ᵥ v = -v → v = 0) :
    (U - V)ᴴ * (U - V) = 1 := by
  classical
  let Q := Uᵀ * V
  have hQ : Qᵀ * Q = 1 := by
    calc (Uᵀ * V)ᵀ * (Uᵀ * V)
        = Vᵀ * (U * Uᵀ) * V := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by
            have hUU : U * Uᵀ = 1 := by
              have h := real_isometry_mul_self_eq_one hU
              rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            rw [hUU, Matrix.mul_one]
      _ = 1 := by
            have hv := hV
            rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hv
  let H := (2 : ℝ)⁻¹ • (Q + Qᵀ)
  have ⟨hH_symm, _, hprop⟩ := orthogonal_symm_part_eig hQ
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  let S : Matrix (Fin r) (Fin r) ℝ := 1 - Q - Qᵀ
  let b := hH_herm.eigenvectorBasis
  let ev := hH_herm.eigenvalues
  have heig_mem : ∀ k : Fin r, H *ᵥ (⇑(b k)) = (ev k) • (⇑(b k)) :=
    fun k => hH_herm.mulVec_eigenvectorBasis k
  have hS_eq : S = 1 - (2 : ℝ) • H := by
    dsimp only [S, H]
    rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    abel
  have hS_zero_ker := form_of_anchor_off_diag hU hV h1 tdiff hoff
  have hW_dim := real_ker_codim_le_one h1
  have hev_half : ∀ k : Fin r, ev k = (2 : ℝ)⁻¹ := by
    intro k
    let μ := ev k
    by_contra hne
    have hμ1 : μ ≠ 1 := by
      intro h1_eq
      have hv_ne : (⇑(b k) : Fin r → ℝ) ≠ 0 := orthonormalBasis_coe_ne_zero b k
      have hv_eig : H *ᵥ (⇑(b k)) = (1 : ℝ) • (⇑(b k)) := by
        simpa [μ, h1_eq] using heig_mem k
      have hsq := (hprop (⇑(b k)) 1 hv_eig).2.2
      rw [mul_one, sub_self, zero_mul, dotProduct_self_eq_zero] at hsq
      have hQv : Q *ᵥ (⇑(b k)) = ⇑(b k) := by
        rw [one_smul] at hsq
        exact sub_eq_zero.mp hsq
      exact hv_ne (hno_pos1 _ hQv)
    have hμ_neg1 : μ ≠ -1 := by
      intro hneg1_eq
      have hv_ne : (⇑(b k) : Fin r → ℝ) ≠ 0 := orthonormalBasis_coe_ne_zero b k
      have hv_eig : H *ᵥ (⇑(b k)) = (-1 : ℝ) • (⇑(b k)) := by
        simpa [μ, hneg1_eq] using heig_mem k
      have hsq := (hprop (⇑(b k)) (-1) hv_eig).2.2
      rw [show 1 - (-1 : ℝ) * (-1 : ℝ) = 0 by norm_num, zero_mul, dotProduct_self_eq_zero] at hsq
      have hQv : Q *ᵥ (⇑(b k)) = -(⇑(b k)) := by
        rw [neg_one_smul] at hsq
        exact sub_eq_zero.mp hsq
      exact hv_ne (hno_neg1 _ hQv)
    let Eμ := LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
    have heven_dim : Even (Module.finrank ℝ Eμ) :=
      orthogonal_eigenspace_even_or_real_eig hQ μ hμ1 hμ_neg1
    have hbk_mem : (⇑(b k) : Fin r → ℝ) ∈ Eμ := by
      simp only [Eμ, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
      exact heig_mem k
    have hbk_ne : (⇑(b k) : Fin r → ℝ) ≠ 0 := orthonormalBasis_coe_ne_zero b k
    have hpos_dim : 0 < Module.finrank ℝ Eμ := by
      by_contra h0
      have hbot : Eμ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [hbot, Submodule.mem_bot] at hbk_mem
      exact hbk_ne hbk_mem
    have htwo_le : 2 ≤ Module.finrank ℝ Eμ := by
      rcases heven_dim with ⟨m, hm⟩
      omega
    have hVW_ne : ∃ v ∈ Eμ ⊓ LinearMap.ker h1.mulVecLin, v ≠ 0 := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      have hsup_le : Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
        calc Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin)
            ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
          _ = r := hfin
      have hsub := Submodule.finrank_sup_add_finrank_inf_eq Eμ (LinearMap.ker h1.mulVecLin)
      have hinf_pos : 0 < Module.finrank ℝ ↥(Eμ ⊓ LinearMap.ker h1.mulVecLin) := by omega
      have hne_bot : Eμ ⊓ LinearMap.ker h1.mulVecLin ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        omega
      exact Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨v, ⟨hvE, hvW⟩, hv_ne⟩ := hVW_ne
    have hv_eig : H *ᵥ v = μ • v := by
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hvE
      simpa [Eμ, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] using hvE
    have hSv : S *ᵥ v = (1 - 2 * μ) • v := by
      rw [hS_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv_eig, smul_smul,
        sub_smul, one_smul]
    have hdot_zero : v ⬝ᵥ (S *ᵥ v) = 0 := by
      have h0 := hS_zero_ker v hvW
      simpa [S, Q] using h0
    rw [hSv, dotProduct_smul, smul_eq_mul] at hdot_zero
    have hvv_pos : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := by simpa using dotProduct_star_self_nonneg v
      have hne0 : v ⬝ᵥ v ≠ 0 := fun h0 => hv_ne (dotProduct_self_eq_zero.mp h0)
      exact lt_of_le_of_ne hnn (Ne.symm hne0)
    rcases mul_eq_zero.mp hdot_zero with hcoeff | hdot0
    · apply hne; linarith
    · linarith
  have hH_zero_S : S = 0 := by
    have hev_S : ∀ k : Fin r, S *ᵥ (⇑(b k)) = 0 := by
      intro k
      rw [hS_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig_mem k,
        hev_half k, smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul, sub_self]
    have hS_lin_zero : S.mulVecLin = 0 := by
      have heq_lp : Matrix.toLpLin 2 2 S = 0 := by
        apply b.toBasis.ext
        intro k
        ext i
        change (S *ᵥ ⇑(b k)) i = 0
        rw [hev_S k]
        rfl
      apply LinearMap.ext
      intro v
      ext i
      have hv_lp : Matrix.toLpLin 2 2 S (WithLp.toLp 2 v) = 0 := by
        rw [heq_lp, LinearMap.zero_apply]
      have hcomp := congrArg (fun x : EuclideanSpace ℝ (Fin r) => x.ofLp i) hv_lp
      change (S *ᵥ v) i = 0 at hcomp
      exact hcomp
    ext i j
    have hcol := congrArg (fun f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) => f (Pi.single j 1) i) hS_lin_zero
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hcol
  have hUV_cross : Uᵀ * V + Vᵀ * U = 1 := by
    have h0 : S = 0 := hH_zero_S
    dsimp only [S, Q] at h0
    have hQt : (Uᵀ * V)ᵀ = Vᵀ * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hQt] at h0
    calc Uᵀ * V + Vᵀ * U
        = 1 - (1 - Uᵀ * V - Vᵀ * U) := by abel
      _ = 1 - 0 := by rw [h0]
      _ = 1 := sub_zero 1
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU, hV,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsub : (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - (Vᵀ * U - 1) =
      (1 + 1) - (Uᵀ * V + Vᵀ * U) := by abel
  rw [hsub, hUV_cross]
  abel

private lemma det_skew_sq_neg_one_pos {m : ℕ} (K : Matrix (Fin m) (Fin m) ℝ)
    (hK_sq : K * K = -1) :
    0 < (1 : Matrix (Fin m) (Fin m) ℝ).det →
      ∀ (α β : ℝ), α * α + β * β = 1 →
        0 < (α • (1 : Matrix (Fin m) (Fin m) ℝ) + β • K).det := by
  intro _ α β hnorm
  by_cases hβ : β = 0
  · subst hβ
    have hα : α * α = 1 := by linarith
    rcases mul_self_eq_one_iff.mp hα with rfl | rfl
    · simp
    · have hm_even : Even m := by
        by_contra hodd
        have hodd' : Odd m := Nat.not_even_iff_odd.mp hodd
        have hdet := congrArg Matrix.det hK_sq
        rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, hodd'.neg_one_pow] at hdet
        have hnn : 0 ≤ K.det * K.det := mul_self_nonneg _
        linarith
      rw [zero_smul, add_zero, show (-1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) = -1 by simp,
        Matrix.det_neg, Matrix.det_one, Fintype.card_fin, hm_even.neg_one_pow, mul_one]
      norm_num
  · let f : ℝ → ℝ := fun t => (((1 - t) + t * α) • (1 : Matrix (Fin m) (Fin m) ℝ) + (t * β) • K).det
    have hf_cont : Continuous f := by
      refine Continuous.matrix_det ?_
      refine Continuous.add ?_ ?_
      · exact Continuous.smul
          ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))
          continuous_const
      · exact Continuous.smul (continuous_id.mul continuous_const) continuous_const
    have hf_ne_zero : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≠ 0 := by
      intro t ht0 ht1 hft0
      let a := (1 - t) + t * α
      let c := t * β
      have hsq_pos : 0 < a * a + c * c := by
        by_cases ht_zero : t = 0
        · subst ht_zero; simp [a, c]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          have hc_ne : c ≠ 0 := mul_ne_zero ht_pos.ne' hβ
          have hc_pos : 0 < c * c := mul_self_pos.mpr hc_ne
          have ha_nn : 0 ≤ a * a := mul_self_nonneg a
          linarith
      have hprod : (a • (1 : Matrix (Fin m) (Fin m) ℝ) + c • K) *
          (a • (1 : Matrix (Fin m) (Fin m) ℝ) - c • K) =
          (a * a + c * c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        calc (a • (1 : Matrix (Fin m) (Fin m) ℝ) + c • K) *
              (a • (1 : Matrix (Fin m) (Fin m) ℝ) - c • K)
            = (a * a) • (1 : Matrix (Fin m) (Fin m) ℝ) - (a * c) • K +
                ((c * a) • K - (c * c) • (K * K)) := by
              rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, smul_smul,
                smul_smul, smul_smul]
          _ = (a * a + c * c) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
              rw [hK_sq, smul_neg, sub_neg_eq_add, add_smul]
              ext i j
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
              ring
      have hdet_mul := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet_mul
      have hf_eq : (a • (1 : Matrix (Fin m) (Fin m) ℝ) + c • K).det = f t := rfl
      rw [hf_eq, hft0, zero_mul] at hdet_mul
      have hpow_pos : 0 < (a * a + c * c) ^ Fintype.card (Fin m) := pow_pos hsq_pos _
      linarith
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = (α • (1 : Matrix (Fin m) (Fin m) ℝ) + β • K).det := by simp [f]
    by_contra hle0
    have hf1_le : f 1 ≤ 0 := by rw [hf1]; exact not_lt.mp hle0
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1_le, by linarith⟩
    obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      hf_cont.continuousOn h0_mem
    exact hf_ne_zero t₀ ht₀_mem.1 ht₀_mem.2 ht₀_zero

private lemma even_orth_eq_det_no_real_eig {r : ℕ} (heven : Even r)
    {U V : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hdet : U.det = V.det)
    (h1 : Matrix (Fin 1) (Fin r) ℝ)
    (tdiff : Matrix (Fin r) (Fin 1) ℝ)
    (hoff : (U - V + tdiff * h1)ᴴ * (U - V + tdiff * h1) = 1) :
    (U - V)ᴴ * (U - V) = 1 := by
  classical
  let Q := Uᵀ * V
  have hQ : Qᵀ * Q = 1 := by
    calc (Uᵀ * V)ᵀ * (Uᵀ * V)
        = Vᵀ * (U * Uᵀ) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by
            have hUU : U * Uᵀ = 1 := by
              have h := real_isometry_mul_self_eq_one hU
              rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            rw [hUU, Matrix.mul_one]
      _ = 1 := by
            have hv := hV
            rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hv
  have hQ_det : Q.det = 1 := by
    dsimp only [Q]
    rw [Matrix.det_mul, Matrix.det_transpose, hdet]
    rcases real_isometry_det_eq_pm_one hV with hv | hv <;> simp [hv]
  let H := (2 : ℝ)⁻¹ • (Q + Qᵀ)
  have ⟨hH_symm, hH_comm, hprop⟩ := orthogonal_symm_part_eig hQ
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  let S : Matrix (Fin r) (Fin r) ℝ := 1 - Q - Qᵀ
  have hS_eq : S = 1 - (2 : ℝ) • H := by
    dsimp only [S, H]
    rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    abel
  have hS_zero_ker := form_of_anchor_off_diag hU hV h1 tdiff hoff
  have hW_dim := real_ker_codim_le_one h1
  let hLin : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) := H.mulVecLin
  have hLin_symm : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH_herm
  let E1 : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  let Em1 : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (-1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  let Ehalf : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (2 : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  have hE_mem : ∀ μ : ℝ, ∀ v : Fin r → ℝ,
      v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin ↔ H *ᵥ v = μ • v := by
    intro μ v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hS_eig : ∀ μ : ℝ, ∀ v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin,
      S *ᵥ v = (1 - 2 * μ) • v := by
    intro μ v hv
    have hv' := (hE_mem μ v).mp hv
    rw [hS_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv', smul_smul,
      sub_smul, one_smul]
  have hE_disj_ker : ∀ μ : ℝ, μ ≠ (2 : ℝ)⁻¹ →
      LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin ⊓ LinearMap.ker h1.mulVecLin = ⊥ := by
    intro μ hμ
    rw [eq_bot_iff]
    intro v ⟨hvE, hvW⟩
    rw [Submodule.mem_bot]
    have hSv := hS_eig μ v hvE
    have h0 : v ⬝ᵥ (S *ᵥ v) = 0 := by
      have h' := hS_zero_ker v hvW
      simpa [S, Q] using h'
    rw [hSv, dotProduct_smul, smul_eq_mul] at h0
    have hcoeff : 1 - 2 * μ ≠ 0 := fun h => hμ (by linarith)
    rcases mul_eq_zero.mp h0 with hc | hvv
    · exact absurd hc hcoeff
    · exact dotProduct_self_eq_zero.mp hvv
  have hE1_le1 : Module.finrank ℝ E1 ≤ 1 := by
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq E1 (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker 1 (by norm_num), finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(E1 ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(E1 ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  have hEm1_le1 : Module.finrank ℝ Em1 ≤ 1 := by
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq Em1 (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker (-1) (by norm_num), finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(Em1 ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(Em1 ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  let b := hH_herm.eigenvectorBasis
  let ev := hH_herm.eigenvalues
  have heig_mem : ∀ k : Fin r, H *ᵥ (⇑(b k)) = (ev k) • (⇑(b k)) :=
    fun k => hH_herm.mulVec_eigenvectorBasis k
  have hev_vals : ∀ k : Fin r, ev k = 1 ∨ ev k = -1 ∨ ev k = (2 : ℝ)⁻¹ := by
    intro k
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1_ne, hm1_ne, hhalf_ne⟩
    let Eμ := LinearMap.ker (H - (ev k) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
    have heven_dim : Even (Module.finrank ℝ Eμ) :=
      orthogonal_eigenspace_even_or_real_eig hQ (ev k) h1_ne hm1_ne
    have hbk_mem : (⇑(b k) : Fin r → ℝ) ∈ Eμ := (hE_mem (ev k) _).mpr (heig_mem k)
    have hbk_ne : (⇑(b k) : Fin r → ℝ) ≠ 0 := orthonormalBasis_coe_ne_zero b k
    have hpos_dim : 0 < Module.finrank ℝ Eμ := by
      by_contra h0
      have hbot : Eμ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [hbot, Submodule.mem_bot] at hbk_mem
      exact hbk_ne hbk_mem
    have htwo_le : 2 ≤ Module.finrank ℝ Eμ := by
      rcases heven_dim with ⟨m, hm⟩
      omega
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq Eμ (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker (ev k) hhalf_ne, finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  have hQ_pres : ∀ μ : ℝ, ∀ v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin,
      Q *ᵥ v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin := by
    intro μ v hv
    rw [hE_mem] at hv ⊢
    exact (hprop v μ hv).2.1
  have hQ_E1 : ∀ v ∈ E1, Q *ᵥ v = v := by
    intro v hv
    have hv' := (hE_mem 1 v).mp hv
    have hsq := (hprop v 1 hv').2.2
    rw [mul_one, sub_self, zero_mul, dotProduct_self_eq_zero] at hsq
    rw [one_smul] at hsq
    exact sub_eq_zero.mp hsq
  have hQ_Em1 : ∀ v ∈ Em1, Q *ᵥ v = -v := by
    intro v hv
    have hv' := (hE_mem (-1) v).mp hv
    have hsq := (hprop v (-1) hv').2.2
    rw [show 1 - (-1 : ℝ) * (-1 : ℝ) = 0 by norm_num, zero_mul, dotProduct_self_eq_zero] at hsq
    rw [neg_one_smul] at hsq
    exact sub_eq_zero.mp hsq
  have hE1_Em1_disj : Disjoint E1 Em1 := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨h1v, hm1v⟩
      have hQ1 := hQ_E1 v h1v
      have hQm1 := hQ_Em1 v hm1v
      have h2 : (2 : ℝ) • v = 0 := by
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = v + (-v) := by conv_rhs => rw [← hQm1, hQ1]
          _ = 0 := add_neg_cancel v
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro hv; subst hv; exact ⟨zero_mem _, zero_mem _⟩
  have hE12_Ehalf_disj : Disjoint (E1 ⊔ Em1) Ehalf := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨hv12, hv_half⟩
      rw [Submodule.mem_sup] at hv12
      rcases hv12 with ⟨v1, hv1, vm1, hvm1, rfl⟩
      have hv_sum : H *ᵥ (v1 + vm1) = (2 : ℝ)⁻¹ • (v1 + vm1) := (hE_mem _ _).mp hv_half
      have hv1_H : H *ᵥ v1 = v1 := by simpa using (hE_mem 1 v1).mp hv1
      have hvm1_H : H *ᵥ vm1 = -vm1 := by simpa using (hE_mem (-1) vm1).mp hvm1
      rw [Matrix.mulVec_add, hv1_H, hvm1_H, ← sub_eq_add_neg] at hv_sum
      have hv_sum2 := congrArg (fun w => H *ᵥ w) hv_sum
      rw [Matrix.mulVec_sub, hv1_H, hvm1_H, sub_neg_eq_add, Matrix.mulVec_smul,
        Matrix.mulVec_add, hv1_H, hvm1_H, ← sub_eq_add_neg, hv_sum, smul_smul] at hv_sum2
      have h34 : ((3 : ℝ) / 4) • (v1 + vm1) = 0 := by
        calc ((3 : ℝ) / 4) • (v1 + vm1)
            = (v1 + vm1) - ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (v1 + vm1) := by module
          _ = (v1 + vm1) - (v1 + vm1) := by conv_lhs => rhs; rw [← hv_sum2]
          _ = 0 := sub_self _
      exact (smul_eq_zero.mp h34).resolve_left (by norm_num)
    · intro hv; subst hv; exact ⟨zero_mem _, zero_mem _⟩
  have hsup_top : (E1 ⊔ Em1) ⊔ Ehalf = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_sum : (∑ k : Fin r, (b.repr (WithLp.toLp 2 v) k) • ⇑(b k)) = v := by
      have hs := b.sum_repr' (WithLp.toLp 2 v)
      have hs' := congrArg WithLp.ofLp hs
      simpa [b.repr_apply_apply] using hs'
    rw [← hv_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rcases hev_vals k with hk | hk | hk
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left ((hE_mem 1 _).mpr (by simpa [hk] using heig_mem k)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ((hE_mem (-1) _).mpr (by simpa [hk] using heig_mem k)))
    · exact Submodule.mem_sup_right ((hE_mem (2 : ℝ)⁻¹ _).mpr (by simpa [hk] using heig_mem k))
  have hcompl_12 : IsCompl (E1 ⊔ Em1) Ehalf := ⟨hE12_Ehalf_disj, codisjoint_iff.mpr hsup_top⟩
  have hdim_half_even : Even (Module.finrank ℝ Ehalf) :=
    orthogonal_eigenspace_even_or_real_eig hQ (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
  have hdim_sum : Module.finrank ℝ E1 + Module.finrank ℝ Em1 + Module.finrank ℝ Ehalf = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl_12
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq E1 Em1
    rw [hE1_Em1_disj.eq_bot, finrank_bot, add_zero] at h2
    have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
    omega
  have hdim12_even : Even (Module.finrank ℝ E1 + Module.finrank ℝ Em1) := by
    rcases heven with ⟨a, ha⟩
    rcases hdim_half_even with ⟨c, hc⟩
    refine ⟨a - c, ?_⟩
    omega
  have hr_ge : Module.finrank ℝ E1 = 0 ∨ Module.finrank ℝ E1 = 1 := by omega
  have hm_ge : Module.finrank ℝ Em1 = 0 ∨ Module.finrank ℝ Em1 = 1 := by omega
  have hcases12 : (Module.finrank ℝ E1 = 0 ∧ Module.finrank ℝ Em1 = 0) ∨
      (Module.finrank ℝ E1 = 1 ∧ Module.finrank ℝ Em1 = 1) := by
    rcases hdim12_even with ⟨d, hd⟩
    rcases hr_ge with h0 | h1' <;> rcases hm_ge with hm0 | hm1 <;> omega
  rcases hcases12 with ⟨h01, h0m1⟩ | ⟨h11, h1m1⟩
  · have hE1_bot : E1 = ⊥ := Submodule.finrank_eq_zero.mp h01
    have hEm1_bot : Em1 = ⊥ := Submodule.finrank_eq_zero.mp h0m1
    refine orthogonal_no_real_eig_of_symm_zero_ker U V hU hV h1 tdiff hoff ?_ ?_
    · intro v hv
      have hvE1 : v ∈ E1 := by
        rw [hE_mem]
        dsimp only [H]
        have hQt_v : Qᵀ *ᵥ v = v := by
          calc Qᵀ *ᵥ v = Qᵀ *ᵥ (Q *ᵥ v) := by rw [hv]
            _ = (Qᵀ * Q) *ᵥ v := Matrix.mulVec_mulVec _ _ _
            _ = v := by rw [hQ, Matrix.one_mulVec]
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv, hQt_v, ← two_smul ℝ v, smul_smul]
        norm_num
      rw [hE1_bot, Submodule.mem_bot] at hvE1
      exact hvE1
    · intro v hv
      have hvEm1 : v ∈ Em1 := by
        rw [hE_mem]
        dsimp only [H]
        have hQt_v : Qᵀ *ᵥ v = -v := by
          calc Qᵀ *ᵥ v = Qᵀ *ᵥ (-(Q *ᵥ v)) := by rw [hv, neg_neg]
            _ = -((Qᵀ * Q) *ᵥ v) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
            _ = -v := by rw [hQ, Matrix.one_mulVec]
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, hv, hQt_v, ← two_smul ℝ (-v), smul_smul]
        norm_num
      rw [hEm1_bot, Submodule.mem_bot] at hvEm1
      exact hvEm1
  · exfalso
    have hQ_det_neg : Q.det = -1 := by
      let b1 := Module.finBasis ℝ E1
      let bm1 := Module.finBasis ℝ Em1
      let bhalf := Module.finBasis ℝ Ehalf
      have hQ_lin_E1 : ∀ v ∈ E1, Q.mulVecLin v ∈ E1 := fun v hv => hQ_pres 1 v hv
      have hQ_lin_Em1 : ∀ v ∈ Em1, Q.mulVecLin v ∈ Em1 := fun v hv => hQ_pres (-1) v hv
      have hQ_lin_Ehalf : ∀ v ∈ Ehalf, Q.mulVecLin v ∈ Ehalf := fun v hv => hQ_pres (2 : ℝ)⁻¹ v hv
      let Q1 : E1 →ₗ[ℝ] E1 := Q.mulVecLin.restrict hQ_lin_E1
      let Qm1 : Em1 →ₗ[ℝ] Em1 := Q.mulVecLin.restrict hQ_lin_Em1
      let Qhalf : Ehalf →ₗ[ℝ] Ehalf := Q.mulVecLin.restrict hQ_lin_Ehalf
      have hQ1_id : Q1 = LinearMap.id := by
        apply LinearMap.ext; intro v; apply Subtype.ext; exact hQ_E1 v.1 v.2
      have hQm1_neg : Qm1 = -LinearMap.id := by
        apply LinearMap.ext; intro v; apply Subtype.ext; exact hQ_Em1 v.1 v.2
      have hQhalf_det_pos : 0 < LinearMap.det Qhalf := by
        let s : ℝ := Real.sqrt (1 - (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
        have hs_sq : s * s = 1 - (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := Real.mul_self_sqrt (by norm_num)
        let K_half : Ehalf →ₗ[ℝ] Ehalf := s⁻¹ • (Qhalf - (2 : ℝ)⁻¹ • LinearMap.id)
        have hK_sq : K_half * K_half = -1 := by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change s⁻¹ • (Q *ᵥ (s⁻¹ • (Q *ᵥ v.1 - (2 : ℝ)⁻¹ • v.1)) -
            (2 : ℝ)⁻¹ • (s⁻¹ • (Q *ᵥ v.1 - (2 : ℝ)⁻¹ • v.1))) = -v.1
          have hv_eig : H *ᵥ v.1 = (2 : ℝ)⁻¹ • v.1 := (hE_mem (2 : ℝ)⁻¹ v.1).mp v.2
          have hQt_v : Qᵀ *ᵥ v.1 = v.1 - Q *ᵥ v.1 := by
            dsimp only [H] at hv_eig
            rw [Matrix.smul_mulVec, Matrix.add_mulVec] at hv_eig
            have h2 := congrArg (fun x => (2 : ℝ) • x) hv_eig
            rw [smul_smul, smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul, one_smul] at h2
            calc Qᵀ *ᵥ v.1 = (Q *ᵥ v.1 + Qᵀ *ᵥ v.1) - Q *ᵥ v.1 := by abel
              _ = v.1 - Q *ᵥ v.1 := by rw [h2]
          have hQ2_v : Q *ᵥ (Q *ᵥ v.1) = Q *ᵥ v.1 - v.1 := by
            have h1 := congrArg (fun w => Q *ᵥ w) hQt_v
            rw [Matrix.mulVec_mulVec, show Q * Qᵀ = 1 from mul_eq_one_comm.mp hQ,
              Matrix.one_mulVec, Matrix.mulVec_sub] at h1
            have h2 := congrArg (fun w => Q *ᵥ v.1 - w) h1
            calc Q *ᵥ (Q *ᵥ v.1) = Q *ᵥ v.1 - (Q *ᵥ v.1 - Q *ᵥ (Q *ᵥ v.1)) := by abel
              _ = Q *ᵥ v.1 - v.1 := h2.symm
          rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hQ2_v]
          have hcoeff : s⁻¹ * s⁻¹ * (1 - (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) = 1 := by
            rw [← hs_sq]; field_simp [hs_pos.ne']
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          linear_combination (-(v.1 i)) * hcoeff
        let M_K := LinearMap.toMatrix bhalf bhalf K_half
        have hM_sq : M_K * M_K = -1 := by
          rw [← LinearMap.toMatrix_mul, hK_sq]
          change LinearMap.toMatrix bhalf bhalf (-LinearMap.id) = -1
          have hneg : (-LinearMap.id : Ehalf →ₗ[ℝ] Ehalf) = (-1 : ℝ) • LinearMap.id := by
            apply LinearMap.ext; intro x; simp
          rw [hneg, map_smul, LinearMap.toMatrix_id, neg_one_smul]
        have hM_Q : LinearMap.toMatrix bhalf bhalf Qhalf =
            (2 : ℝ)⁻¹ • (1 : Matrix (Fin (Module.finrank ℝ Ehalf)) (Fin (Module.finrank ℝ Ehalf)) ℝ) +
              s • M_K := by
          have hlin : Qhalf = (2 : ℝ)⁻¹ • LinearMap.id + s • K_half := by
            apply LinearMap.ext; intro v
            simp only [K_half, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
              LinearMap.sub_apply, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
            abel
          rw [hlin, map_add, map_smul, map_smul, LinearMap.toMatrix_id]
        rw [← LinearMap.det_toMatrix bhalf Qhalf, hM_Q]
        exact det_skew_sq_neg_one_pos M_K hM_sq (by simp) (2 : ℝ)⁻¹ s (by rw [hs_sq]; norm_num)
      let proj1 : ↥(E1 ⊔ Em1) →ₗ[ℝ] E1 :=
        { toFun := fun x => ⟨(2 : ℝ)⁻¹ • (x.1 + Q *ᵥ x.1), by
            rcases Submodule.mem_sup.mp x.2 with ⟨v1, hv1, vm1, hvm1, hvx⟩
            have h2 : (2 : ℝ)⁻¹ • (x.1 + Q *ᵥ x.1) = v1 := by
              rw [← hvx, Matrix.mulVec_add, hQ_E1 v1 hv1, hQ_Em1 vm1 hvm1]; module
            rwa [h2]⟩
          map_add' := fun x y => Subtype.ext (by
            simp only [Submodule.coe_add, Matrix.mulVec_add, smul_add]; module)
          map_smul' := fun c x => Subtype.ext (by
            simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mulVec_smul]; module) }
      let projm1 : ↥(E1 ⊔ Em1) →ₗ[ℝ] Em1 :=
        { toFun := fun x => ⟨(2 : ℝ)⁻¹ • (x.1 - Q *ᵥ x.1), by
            rcases Submodule.mem_sup.mp x.2 with ⟨v1, hv1, vm1, hvm1, hvx⟩
            have h2 : (2 : ℝ)⁻¹ • (x.1 - Q *ᵥ x.1) = vm1 := by
              rw [← hvx, Matrix.mulVec_add, hQ_E1 v1 hv1, hQ_Em1 vm1 hvm1]; module
            rwa [h2]⟩
          map_add' := fun x y => Subtype.ext (by
            simp only [Submodule.coe_add, Matrix.mulVec_add, smul_sub]; module)
          map_smul' := fun c x => Subtype.ext (by
            simp only [SetLike.val_smul, RingHom.id_apply, Matrix.mulVec_smul]; module) }
      let e12 : (E1 × Em1) ≃ₗ[ℝ] ↥(E1 ⊔ Em1) :=
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          invFun := fun x => (proj1 x, projm1 x)
          left_inv := fun ⟨v1, vm1⟩ => by
            ext1
            · apply Subtype.ext
              change (2 : ℝ)⁻¹ • ((v1.1 + vm1.1) + Q *ᵥ (v1.1 + vm1.1)) = v1.1
              rw [Matrix.mulVec_add, hQ_E1 v1.1 v1.2, hQ_Em1 vm1.1 vm1.2]
              module
            · apply Subtype.ext
              change (2 : ℝ)⁻¹ • ((v1.1 + vm1.1) - Q *ᵥ (v1.1 + vm1.1)) = vm1.1
              rw [Matrix.mulVec_add, hQ_E1 v1.1 v1.2, hQ_Em1 vm1.1 vm1.2]
              module
          right_inv := fun x => by
            apply Subtype.ext
            change (2 : ℝ)⁻¹ • (x.1 + Q *ᵥ x.1) + (2 : ℝ)⁻¹ • (x.1 - Q *ᵥ x.1) = x.1
            module
          map_add' := fun p q => Subtype.ext (by simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]; abel)
          map_smul' := fun c p => Subtype.ext (by simp) }
      let e12h : ((E1 × Em1) × Ehalf) ≃ₗ[ℝ] (Fin r → ℝ) :=
        (e12.prodCongr (LinearEquiv.refl ℝ Ehalf)).trans
          (Submodule.prodEquivOfIsCompl (E1 ⊔ Em1) Ehalf hcompl_12)
      have hconj_Q : e12h.symm.toLinearMap ∘ₗ Q.mulVecLin ∘ₗ e12h.toLinearMap =
          (Q1.prodMap Qm1).prodMap Qhalf := by
        apply LinearMap.ext
        rintro ⟨⟨v1, vm1⟩, vhalf⟩
        change e12h.symm (Q *ᵥ ((v1.1 + vm1.1) + vhalf.1)) = ((Q1 v1, Qm1 vm1), Qhalf vhalf)
        have hsum : Q *ᵥ ((v1.1 + vm1.1) + vhalf.1) = e12h ((Q1 v1, Qm1 vm1), Qhalf vhalf) := by
          change Q *ᵥ ((v1.1 + vm1.1) + vhalf.1) = ((Q1 v1).1 + (Qm1 vm1).1) + (Qhalf vhalf).1
          rw [Matrix.mulVec_add, Matrix.mulVec_add]; rfl
        rw [hsum, e12h.symm_apply_apply]
      have hdet_eq : Q.det = LinearMap.det Q1 * LinearMap.det Qm1 * LinearMap.det Qhalf := by
        have h1 : LinearMap.det Q.mulVecLin = Q.det := Matrix.det_mulVecLin Q
        rw [← h1]
        have h2 : LinearMap.det ((Q1.prodMap Qm1).prodMap Qhalf) =
            LinearMap.det Q1 * LinearMap.det Qm1 * LinearMap.det Qhalf := by
          rw [LinearMap.det_prodMap, LinearMap.det_prodMap]
        have hconj_det : LinearMap.det (e12h.symm.toLinearMap ∘ₗ Q.mulVecLin ∘ₗ e12h.toLinearMap) =
            LinearMap.det Q.mulVecLin := by
          simpa using LinearMap.det_conj Q.mulVecLin e12h.symm
        rw [← h2, ← hconj_Q, hconj_det]
      have hdet_Q1 : LinearMap.det Q1 = 1 := by
        rw [hQ1_id, LinearMap.det_id]
      have hdet_Qm1 : LinearMap.det Qm1 = -1 := by
        have hneg_id : (-LinearMap.id : Em1 →ₗ[ℝ] Em1) = (-1 : ℝ) • LinearMap.id := by
          apply LinearMap.ext; intro x; simp
        rw [hQm1_neg, hneg_id, LinearMap.det_smul, LinearMap.det_id, h1m1, pow_one, mul_one]
      have hdet_neg_val : Q.det = -LinearMap.det Qhalf := by
        rw [hdet_eq, hdet_Q1, hdet_Qm1, one_mul, neg_one_mul]
      linarith
    linarith

private lemma reflection_replacement_real {r p : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (A : AnchorForm ℝ r 1 p) :
    p ≤ hurwitzRadon r := by
  classical
  have heq_det_of_diff_iso : ∀ U V : Matrix (Fin r) (Fin r) ℝ,
      Uᴴ * U = 1 → Vᴴ * V = 1 → (U - V)ᴴ * (U - V) = 1 → U.det = V.det := by
    intro U V hU hV hUV
    let Q := Uᵀ * V
    have hQ : Qᵀ * Q = 1 := by
      calc (Uᵀ * V)ᵀ * (Uᵀ * V)
          = Vᵀ * (U * Uᵀ) * V := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Vᵀ * V := by
              have hUU : U * Uᵀ = 1 := by
                have h := real_isometry_mul_self_eq_one hU
                rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
              rw [hUU, Matrix.mul_one]
        _ = 1 := by
              have hv := hV
              rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hv
    have hcross : Q + Qᵀ = 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hU, hV,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial] at hUV
      have hQt : (Uᵀ * V)ᵀ = Vᵀ * U := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      dsimp only [Q]
      rw [hQt]
      have h1 : (1 : Matrix (Fin r) (Fin r) ℝ) - Uᵀ * V - (Vᵀ * U - 1) = 1 := hUV
      calc Uᵀ * V + Vᵀ * U
          = (1 + 1) - ((1 - Uᵀ * V) - (Vᵀ * U - 1)) := by abel
        _ = (1 + 1) - 1 := by rw [h1]
        _ = 1 := by abel
    have hQ_sq : Q * Q = Q - 1 := by
      have h1 := congrArg (fun M => Q * M) hcross
      rw [Matrix.mul_add, Matrix.mul_one, show Q * Qᵀ = 1 from mul_eq_one_comm.mp hQ] at h1
      calc Q * Q = Q * Q + 1 - 1 := by abel
        _ = Q - 1 := by rw [h1]
    have hQ_det_pos : 0 < Q.det := by
      let K : Matrix (Fin r) (Fin r) ℝ := (Real.sqrt (3 / 4))⁻¹ • (Q - (2 : ℝ)⁻¹ • 1)
      have hs_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
      have hs_sq : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = 3 / 4 := Real.mul_self_sqrt (by norm_num)
      have hK_sq : K * K = -1 := by
        dsimp only [K]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, hQ_sq]
        have hcoeff : (Real.sqrt (3 / 4))⁻¹ * (Real.sqrt (3 / 4))⁻¹ * (3 / 4) = 1 := by
          calc (Real.sqrt (3 / 4))⁻¹ * (Real.sqrt (3 / 4))⁻¹ * (3 / 4)
              = (Real.sqrt (3 / 4) * Real.sqrt (3 / 4))⁻¹ * (3 / 4) := by rw [mul_inv]
            _ = (3 / 4)⁻¹ * (3 / 4) := by rw [hs_sq]
            _ = 1 := by norm_num
        have hmid : (Q - 1) - (2 : ℝ)⁻¹ • Q - ((2 : ℝ)⁻¹ • Q - ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ)) =
            -(3 / 4 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
          ext a b
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          ring
        rw [hmid]
        ext a b
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> nlinarith [hcoeff]
      have hQ_eq : Q = (2 : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) + Real.sqrt (3 / 4) • K := by
        dsimp only [K]
        rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        abel
      rw [hQ_eq]
      exact det_skew_sq_neg_one_pos K hK_sq (by simp) (2 : ℝ)⁻¹ (Real.sqrt (3 / 4))
        (by rw [hs_sq]; norm_num)
    have hQ_det_one : Q.det = 1 := by
      have hsq : Q.det * Q.det = 1 := by
        have hd := congrArg Matrix.det hQ
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
        exact hd
      rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
      · exact h1
      · linarith
    dsimp only [Q] at hQ_det_one
    rw [Matrix.det_mul, Matrix.det_transpose] at hQ_det_one
    rcases real_isometry_det_eq_pm_one hU with hu | hu <;>
      rcases real_isometry_det_eq_pm_one hV with hv | hv
    · rw [hu, hv]
    · rw [hu, hv, mul_neg_one] at hQ_det_one; norm_num at hQ_det_one
    · rw [hu, hv, neg_one_mul] at hQ_det_one; norm_num at hQ_det_one
    · rw [hu, hv]
  by_cases hD_const : ∀ i j : Fin p, (A.D i).det = (A.D j).det
  · refine lemma_5_isometry_diff_bound_real (by omega : 0 < r) A.D A.D_iso fun {i j} hij => ?_
    exact even_orth_eq_det_no_real_eig heven (A.D_iso i) (A.D_iso j) (hD_const i j)
      (A.h j) (A.t i - A.t j) (A.off_diag_iso hij)
  by_cases hC_const : ∀ i j : Fin p, (A.C i).det = (A.C j).det
  · let C_t : Fin p → Matrix (Fin r) (Fin r) ℝ := fun i => (A.C i)ᵀ
    have hC_t_iso : ∀ i : Fin p, (C_t i)ᴴ * C_t i = 1 := fun i => by
      dsimp only [C_t]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hci := real_isometry_mul_self_eq_one (A.C_iso i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hci
    refine lemma_5_isometry_diff_bound_real (by omega : 0 < r) C_t hC_t_iso fun {i j} hij => ?_
    refine even_orth_eq_det_no_real_eig heven (hC_t_iso i) (hC_t_iso j) ?_
      (A.t j)ᵀ ((A.h i)ᵀ - (A.h j)ᵀ) (anchor_dual_off_diag_iso A hij)
    simp only [C_t, Matrix.det_transpose, hC_const i j]
  push Not at hD_const hC_const
  obtain ⟨iD1, iD2, hD_opp⟩ := hD_const
  obtain ⟨iC1, iC2, hC_opp⟩ := hC_const
  have hh_ne_zero : ∀ j : Fin p, A.h j ≠ 0 := by
    intro j hj0
    have hex_i : ∃ i : Fin p, i ≠ j ∧ (A.D i).det ≠ (A.D j).det := by
      by_cases hij1 : (A.D iD1).det = (A.D j).det
      · exact ⟨iD2, fun e => hD_opp (by rw [hij1, e]), fun e => hD_opp (by rw [hij1, e])⟩
      · exact ⟨iD1, fun e => hij1 (by rw [e]), hij1⟩
    obtain ⟨i, hij, hdet_ne⟩ := hex_i
    have hoff := A.off_diag_iso hij
    rw [hj0, Matrix.mul_zero, add_zero] at hoff
    exact hdet_ne (heq_det_of_diff_iso (A.D i) (A.D j) (A.D_iso i) (A.D_iso j) hoff)
  have ht_ne_zero : ∀ j : Fin p, A.t j ≠ 0 := by
    intro j hj0
    have hex_i : ∃ i : Fin p, i ≠ j ∧ (A.C i).det ≠ (A.C j).det := by
      by_cases hij1 : (A.C iC1).det = (A.C j).det
      · exact ⟨iC2, fun e => hC_opp (by rw [hij1, e]), fun e => hC_opp (by rw [hij1, e])⟩
      · exact ⟨iC1, fun e => hij1 (by rw [e]), hij1⟩
    obtain ⟨i, hij, hdet_ne⟩ := hex_i
    have hoff := anchor_dual_off_diag_iso A hij
    rw [hj0, Matrix.transpose_zero, Matrix.mul_zero, add_zero] at hoff
    have hCi_iso : ((A.C i)ᵀ)ᴴ * (A.C i)ᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hci := real_isometry_mul_self_eq_one (A.C_iso i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hci
    have hCj_iso : ((A.C j)ᵀ)ᴴ * (A.C j)ᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hcj := real_isometry_mul_self_eq_one (A.C_iso j)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcj
    have hdet_eq := heq_det_of_diff_iso (A.C i)ᵀ (A.C j)ᵀ hCi_iso hCj_iso hoff
    simp only [Matrix.det_transpose] at hdet_eq
    exact hdet_ne hdet_eq
  have hnegC_opp_det : ∀ j : Fin p, (-A.C j).det = -(A.D j).det := by
    intro j
    let R := -(A.D j)ᵀ * A.C j
    have hR_orth : Rᵀ * R = 1 := by
      dsimp only [R]
      calc (-(A.D j)ᵀ * A.C j)ᵀ * (-(A.D j)ᵀ * A.C j)
          = (A.C j)ᵀ * ((A.D j) * (A.D j)ᵀ) * A.C j := by
              simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
                Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = (A.C j)ᵀ * A.C j := by
              have hdd := real_isometry_mul_self_eq_one (A.D_iso j)
              rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hdd
              rw [hdd, Matrix.mul_one]
        _ = 1 := by
              have hcc := A.C_iso j
              rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcc
    have hR_ker : ∀ v ∈ LinearMap.ker (A.h j).mulVecLin, R *ᵥ v = v := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hCj_v : A.C j *ᵥ v = -(A.D j *ᵥ v) := by
        have hdiag := congrArg (fun M => M *ᵥ v) (A.diag_rel j)
        rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv,
          Matrix.mulVec_zero, neg_zero] at hdiag
        exact eq_neg_of_add_eq_zero_right hdiag
      dsimp only [R]
      rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hCj_v, Matrix.mulVec_neg,
        neg_neg, Matrix.mulVec_mulVec]
      have hdd : (A.D j)ᵀ * A.D j = 1 := by
        have h0 := A.D_iso j
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h0
      rw [hdd, Matrix.one_mulVec]
    have hth_ne : A.t j * A.h j ≠ 0 := by
      intro h0
      have hh0 : ∃ c : Fin r, A.h j 0 c ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hh_ne_zero j
        ext a c
        fin_cases a
        exact hall c
      have ht0 : ∃ a : Fin r, A.t j a 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply ht_ne_zero j
        ext a b
        fin_cases b
        exact hall a
      obtain ⟨c, hc⟩ := hh0
      obtain ⟨a, ha⟩ := ht0
      have h_entry := congrArg (fun M => M a c) h0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.zero_apply] at h_entry
      exact absurd h_entry (mul_ne_zero ha hc)
    have hR_ne_one : R ≠ 1 := by
      intro h1
      have hC_eq : A.C j = -A.D j := by
        have h2 := congrArg (fun M => A.D j * M) h1
        dsimp only [R] at h2
        have hdd : A.D j * (A.D j)ᵀ = 1 := by
          have h0 := real_isometry_mul_self_eq_one (A.D_iso j)
          rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h0
        rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hdd,
          Matrix.one_mul, Matrix.mul_one] at h2
        calc A.C j = -(-A.C j) := (neg_neg _).symm
          _ = -A.D j := by rw [h2]
      have h0 : A.t j * A.h j = 0 := by
        have hd := A.diag_rel j
        rw [hC_eq, add_neg_cancel] at hd
        exact neg_eq_zero.mp hd.symm
      exact hth_ne h0
    let w : Fin r → ℝ := (A.h j) 0
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hh_ne_zero j
      ext a c
      fin_cases a
      exact congrFun h0 c
    have hcompl_w : IsCompl (Submodule.span ℝ {w}) (LinearMap.ker (A.h j).mulVecLin) := by
      rw [isCompl_iff]
      constructor
      · rw [disjoint_iff]
        ext v
        simp only [Submodule.mem_inf, Submodule.mem_span_singleton, LinearMap.mem_ker,
          Matrix.mulVecLin_apply, Submodule.mem_bot]
        constructor
        · rintro ⟨⟨c, rfl⟩, hc⟩
          have h00 := congrFun hc 0
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h00
          have hww : ((A.h j) *ᵥ w) 0 = w ⬝ᵥ w := rfl
          rw [hww] at h00
          have hww_ne : w ⬝ᵥ w ≠ 0 := fun h0 => hw_ne (dotProduct_self_eq_zero.mp h0)
          rcases mul_eq_zero.mp h00 with hc0 | hww0
          · rw [hc0, zero_smul]
          · exact absurd hww0 hww_ne
        · intro hv; subst hv; exact ⟨⟨0, by simp⟩, by simp⟩
      · rw [codisjoint_iff, eq_top_iff]
        intro v _
        let c : ℝ := (w ⬝ᵥ v) / (w ⬝ᵥ w)
        have hww_pos : 0 < w ⬝ᵥ w := by
          have hnn : 0 ≤ w ⬝ᵥ w := by simpa using dotProduct_star_self_nonneg w
          have hne0 : w ⬝ᵥ w ≠ 0 := fun h0 => hw_ne (dotProduct_self_eq_zero.mp h0)
          exact lt_of_le_of_ne hnn (Ne.symm hne0)
        have hv_ker : v - c • w ∈ LinearMap.ker (A.h j).mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext a
          fin_cases a
          simp only [Matrix.mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.zero_apply]
          change w ⬝ᵥ v - c * (w ⬝ᵥ w) = 0
          dsimp only [c]
          field_simp [hww_pos.ne']
          ring
        have hsum : c • w + (v - c • w) = v := by abel
        rw [← hsum]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) hv_ker
    have hRw_orth : ∀ u ∈ LinearMap.ker (A.h j).mulVecLin, (R *ᵥ w) ⬝ᵥ u = 0 := by
      intro u hu
      have hRu : R *ᵥ u = u := hR_ker u hu
      calc (R *ᵥ w) ⬝ᵥ u = (R *ᵥ w) ⬝ᵥ (R *ᵥ u) := by rw [hRu]
        _ = w ⬝ᵥ ((Rᵀ * R) *ᵥ u) := real_dot_mulVec_mulVec R w u
        _ = w ⬝ᵥ u := by rw [hR_orth, Matrix.one_mulVec]
        _ = 0 := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
              exact congrFun hu 0
    have hRw_span : ∃ α : ℝ, R *ᵥ w = α • w := by
      have hmem : R *ᵥ w ∈ Submodule.span ℝ {w} ⊔ LinearMap.ker (A.h j).mulVecLin := by
        rw [hcompl_w.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hmem with ⟨x, hx, u, hu, hsum⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨α, rfl⟩
      have hu0 : u ⬝ᵥ u = 0 := by
        have hdot1 : (R *ᵥ w) ⬝ᵥ u = 0 := hRw_orth u hu
        rw [← hsum, add_dotProduct, smul_dotProduct, smul_eq_mul] at hdot1
        have hwu : w ⬝ᵥ u = 0 := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
          exact congrFun hu 0
        rw [hwu, mul_zero, zero_add] at hdot1
        exact hdot1
      have hu_eq0 : u = 0 := dotProduct_self_eq_zero.mp hu0
      subst hu_eq0
      rw [add_zero] at hsum
      exact ⟨α, hsum.symm⟩
    obtain ⟨α, hR_w⟩ := hRw_span
    have hα_sq : α * α = 1 := by
      have hnorm : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ w := by
        rw [real_dot_mulVec_mulVec R w w, hR_orth, Matrix.one_mulVec]
      rw [hR_w, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hnorm
      have hww_ne : w ⬝ᵥ w ≠ 0 := fun h0 => hw_ne (dotProduct_self_eq_zero.mp h0)
      exact mul_left_cancel₀ hww_ne (by linarith)
    have hα_neg1 : α = -1 := by
      rcases mul_self_eq_one_iff.mp hα_sq with rfl | rfl
      · exfalso
        apply hR_ne_one
        have hR_id : R.mulVecLin = LinearMap.id := by
          apply LinearMap.ext
          intro v
          have hv_mem : v ∈ Submodule.span ℝ {w} ⊔ LinearMap.ker (A.h j).mulVecLin := by
            rw [hcompl_w.sup_eq_top]; exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hv_mem with ⟨x, hx, u, hu, rfl⟩
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          simp only [LinearMap.id_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add,
            Matrix.mulVec_smul, hR_w, one_smul]
          rw [hR_ker u hu]
        ext a b
        have hcol := congrArg (fun f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) => f (Pi.single b 1) a) hR_id
        have hb : R.mulVecLin (Pi.single b 1) a = R a b := by
          simp [Matrix.mulVec_single]
        have hid : (LinearMap.id : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Pi.single b 1) a = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
          simp [Matrix.one_apply, Pi.single_apply]
        rw [← hb, ← hid, hcol]
      · rfl
    have hR_w_neg : R *ᵥ w = -w := by rw [hR_w, hα_neg1, neg_one_smul]
    have hR_det : R.det = -1 := by
      have hR_pres_span : ∀ v ∈ Submodule.span ℝ {w}, R.mulVecLin v ∈ Submodule.span ℝ {w} := by
        intro v hv
        rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hR_w_neg, smul_neg]
        exact Submodule.mem_span_singleton.mpr ⟨-c, by module⟩
      have hR_pres_ker : ∀ v ∈ LinearMap.ker (A.h j).mulVecLin,
          R.mulVecLin v ∈ LinearMap.ker (A.h j).mulVecLin := fun v hv => by
        rw [Matrix.mulVecLin_apply, hR_ker v hv]
        exact hv
      let R_span : Submodule.span ℝ {w} →ₗ[ℝ] Submodule.span ℝ {w} :=
        R.mulVecLin.restrict hR_pres_span
      let R_k : LinearMap.ker (A.h j).mulVecLin →ₗ[ℝ] LinearMap.ker (A.h j).mulVecLin :=
        R.mulVecLin.restrict hR_pres_ker
      have hR_span_eq : R_span = (-1 : ℝ) • LinearMap.id := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext
        rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
        change R *ᵥ (c • w) = ((-1 : ℝ) • (c • w))
        rw [Matrix.mulVec_smul, hR_w_neg, smul_neg, neg_one_smul]
      have hR_k_eq : R_k = LinearMap.id := by
        apply LinearMap.ext; rintro ⟨v, hv⟩; apply Subtype.ext; exact hR_ker v hv
      let eW := Submodule.prodEquivOfIsCompl (Submodule.span ℝ {w}) (LinearMap.ker (A.h j).mulVecLin) hcompl_w
      have hconj2 : eW.symm.toLinearMap ∘ₗ R.mulVecLin ∘ₗ eW.toLinearMap = R_span.prodMap R_k := by
        apply LinearMap.ext; rintro ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩
        change eW.symm (R *ᵥ (v1 + v2)) = (R_span ⟨v1, hv1⟩, R_k ⟨v2, hv2⟩)
        have hsum : R *ᵥ (v1 + v2) = eW (R_span ⟨v1, hv1⟩, R_k ⟨v2, hv2⟩) := by
          change R *ᵥ (v1 + v2) = (R_span ⟨v1, hv1⟩).1 + (R_k ⟨v2, hv2⟩).1
          rw [Matrix.mulVec_add]; rfl
        rw [hsum, eW.symm_apply_apply]
      have hdet_lin : R.det = LinearMap.det R.mulVecLin := (Matrix.det_mulVecLin R).symm
      have hdet_conj : LinearMap.det (eW.symm.toLinearMap ∘ₗ R.mulVecLin ∘ₗ eW.toLinearMap) =
          LinearMap.det R.mulVecLin := by
        simpa using LinearMap.det_conj R.mulVecLin eW.symm
      rw [hdet_lin, ← hdet_conj, hconj2, LinearMap.det_prodMap,
        hR_span_eq, hR_k_eq]
      simp [finrank_span_singleton hw_ne]
    have hC_eq : -A.C j = A.D j * R := by
      dsimp only [R]
      have hdd : A.D j * (A.D j)ᵀ = 1 := by
        have h0 := real_isometry_mul_self_eq_one (A.D_iso j)
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h0
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hdd, Matrix.one_mul]
    rw [hC_eq, Matrix.det_mul, hR_det, mul_neg_one]
  let E : Fin p → Matrix (Fin r) (Fin r) ℝ := fun j =>
    if (A.D j).det = 1 then A.D j else -A.C j
  have hE_iso : ∀ j : Fin p, (E j)ᴴ * E j = 1 := by
    intro j
    dsimp only [E]
    split_ifs
    · exact A.D_iso j
    · rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, A.C_iso j]
  refine lemma_5_isometry_diff_bound_real (by omega : 0 < r) E hE_iso fun {i j} hij => ?_
  dsimp only [E]
  by_cases hi : (A.D i).det = 1 <;> by_cases hj : (A.D j).det = 1
  · rw [ite_eq_left hi, ite_eq_left hj]
    exact even_orth_eq_det_no_real_eig heven (A.D_iso i) (A.D_iso j) (hi.trans hj.symm)
      (A.h j) (A.t i - A.t j) (A.off_diag_iso hij)
  · rw [ite_eq_left hi, ite_eq_right hj]
    have hCj_det : (-A.C j).det = 1 := by
      rcases real_isometry_det_eq_pm_one (A.D_iso j) with hp | hm
      · exact absurd hp hj
      · rw [hnegC_opp_det j, hm, neg_neg]
    have hCj_iso : (-A.C j)ᴴ * (-A.C j) = 1 := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, A.C_iso j]
    have hoff_mix : (A.D i - (-A.C j) + A.t i * A.h j)ᴴ *
        (A.D i - (-A.C j) + A.t i * A.h j) = 1 := by
      have heq : A.D i - (-A.C j) + A.t i * A.h j =
          A.D i - A.D j + (A.t i - A.t j) * A.h j := by
        have hCj : A.C j = -A.D j - A.t j * A.h j := by
          calc A.C j = (A.D j + A.C j) - A.D j := by abel
            _ = -(A.t j * A.h j) - A.D j := by rw [A.diag_rel j]
            _ = -A.D j - A.t j * A.h j := by abel
        rw [sub_neg_eq_add, hCj, Matrix.sub_mul]
        abel
      rw [heq]
      exact A.off_diag_iso hij
    exact even_orth_eq_det_no_real_eig heven (A.D_iso i) hCj_iso (hi.trans hCj_det.symm)
      (A.h j) (A.t i) hoff_mix
  · rw [ite_eq_right hi, ite_eq_left hj]
    have hCi_det : (-A.C i).det = 1 := by
      rcases real_isometry_det_eq_pm_one (A.D_iso i) with hp | hm
      · exact absurd hp hi
      · rw [hnegC_opp_det i, hm, neg_neg]
    have hCi_iso : (-A.C i)ᴴ * (-A.C i) = 1 := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, A.C_iso i]
    have hoff_mix : (A.D j - (-A.C i) + A.t j * A.h i)ᴴ *
        (A.D j - (-A.C i) + A.t j * A.h i) = 1 := by
      have heq : A.D j - (-A.C i) + A.t j * A.h i =
          A.D j - A.D i + (A.t j - A.t i) * A.h i := by
        have hCi : A.C i = -A.D i - A.t i * A.h i := by
          calc A.C i = (A.D i + A.C i) - A.D i := by abel
            _ = -(A.t i * A.h i) - A.D i := by rw [A.diag_rel i]
            _ = -A.D i - A.t i * A.h i := by abel
        rw [sub_neg_eq_add, hCi, Matrix.sub_mul]
        abel
      rw [heq]
      exact A.off_diag_iso hij.symm
    have hsym := even_orth_eq_det_no_real_eig heven (A.D_iso j) hCi_iso (hj.trans hCi_det.symm)
      (A.h i) (A.t j) hoff_mix
    have hneg_eq : (-A.C i - A.D j)ᴴ * (-A.C i - A.D j) =
        (A.D j - (-A.C i))ᴴ * (A.D j - (-A.C i)) := by
      have h1 : -A.C i - A.D j = -(A.D j - (-A.C i)) := by abel
      rw [h1, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rwa [hneg_eq]
  · rw [ite_eq_right hi, ite_eq_right hj]
    have hCi_t_iso : ((A.C i)ᵀ)ᴴ * (A.C i)ᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hci := real_isometry_mul_self_eq_one (A.C_iso i)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hci
    have hCj_t_iso : ((A.C j)ᵀ)ᴴ * (A.C j)ᵀ = 1 := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      have hcj := real_isometry_mul_self_eq_one (A.C_iso j)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hcj
    have hCi_det : (A.C i).det = 1 := by
      have hd1 := hnegC_opp_det i
      rcases real_isometry_det_eq_pm_one (A.D_iso i) with hp | hm
      · exact absurd hp hi
      · rw [hm, neg_neg, Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul] at hd1
        exact hd1
    have hCj_det : (A.C j).det = 1 := by
      have hd1 := hnegC_opp_det j
      rcases real_isometry_det_eq_pm_one (A.D_iso j) with hp | hm
      · exact absurd hp hj
      · rw [hm, neg_neg, Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul] at hd1
        exact hd1
    have h_t := even_orth_eq_det_no_real_eig heven hCi_t_iso hCj_t_iso
      (by simp [Matrix.det_transpose, hCi_det, hCj_det]) (A.t j)ᵀ ((A.h i)ᵀ - (A.h j)ᵀ)
      (anchor_dual_off_diag_iso A hij)
    have h_t_mul := real_isometry_mul_self_eq_one h_t
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h_t_mul
    have hdiff_eq : (-A.C i - -A.C j)ᴴ * (-A.C i - -A.C j) =
        ((A.C i)ᵀ - (A.C j)ᵀ) * ((A.C i)ᵀ - (A.C j)ᵀ)ᵀ := by
      have h1 : -A.C i - -A.C j = -(A.C i - A.C j) := by abel
      rw [h1, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_sub,
        Matrix.transpose_transpose]
    rw [hdiff_eq]
    exact h_t_mul

private lemma odd_orth_unique_real_eigenline {r : ℕ} (hodd : Odd r)
    {U V : Matrix (Fin r) (Fin r) ℝ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (h1 : Matrix (Fin 1) (Fin r) ℝ)
    (tdiff : Matrix (Fin r) (Fin 1) ℝ)
    (hoff : (U - V + tdiff * h1)ᴴ * (U - V + tdiff * h1) = 1) :
    ∃ (e : Fin r → ℝ) (σ : ℤ) (Ehalf : Submodule ℝ (Fin r → ℝ)),
      e ⬝ᵥ e = 1 ∧
      (σ = 1 ∨ σ = -1) ∧
      (Uᵀ * V) *ᵥ e = (σ : ℝ) • e ∧
      Module.finrank ℝ Ehalf = r - 1 ∧
      (∀ w : Fin r → ℝ, w ∈ Ehalf ↔ e ⬝ᵥ w = 0) ∧
      (∀ v : Fin r → ℝ, v ⬝ᵥ ((1 - Uᵀ * V - Vᵀ * U) *ᵥ v) = 0 → e ⬝ᵥ v = 0) := by
  classical
  let Q := Uᵀ * V
  have hQ : Qᵀ * Q = 1 := by
    calc (Uᵀ * V)ᵀ * (Uᵀ * V)
        = Vᵀ * (U * Uᵀ) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by
            have hUU : U * Uᵀ = 1 := by
              have h := real_isometry_mul_self_eq_one hU
              rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            rw [hUU, Matrix.mul_one]
      _ = 1 := by
            have hv := hV
            rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hv
  let H := (2 : ℝ)⁻¹ • (Q + Qᵀ)
  have ⟨hH_symm, _, hprop⟩ := orthogonal_symm_part_eig hQ
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  let S : Matrix (Fin r) (Fin r) ℝ := 1 - Q - Qᵀ
  have hS_eq : S = 1 - (2 : ℝ) • H := by
    dsimp only [S, H]
    rw [smul_smul, show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    abel
  have hS_zero_ker := form_of_anchor_off_diag hU hV h1 tdiff hoff
  have hW_dim := real_ker_codim_le_one h1
  let E1 : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  let Em1 : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (-1 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  let Ehalf : Submodule ℝ (Fin r → ℝ) := LinearMap.ker (H - (2 : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
  have hE_mem : ∀ μ : ℝ, ∀ v : Fin r → ℝ,
      v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin ↔ H *ᵥ v = μ • v := by
    intro μ v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hS_eig : ∀ μ : ℝ, ∀ v ∈ LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin,
      S *ᵥ v = (1 - 2 * μ) • v := by
    intro μ v hv
    have hv' := (hE_mem μ v).mp hv
    rw [hS_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv', smul_smul,
      sub_smul, one_smul]
  have hE_disj_ker : ∀ μ : ℝ, μ ≠ (2 : ℝ)⁻¹ →
      LinearMap.ker (H - μ • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin ⊓ LinearMap.ker h1.mulVecLin = ⊥ := by
    intro μ hμ
    rw [eq_bot_iff]
    intro v ⟨hvE, hvW⟩
    rw [Submodule.mem_bot]
    have hSv := hS_eig μ v hvE
    have h0 : v ⬝ᵥ (S *ᵥ v) = 0 := by
      have h' := hS_zero_ker v hvW
      simpa [S, Q] using h'
    rw [hSv, dotProduct_smul, smul_eq_mul] at h0
    have hcoeff : 1 - 2 * μ ≠ 0 := fun h => hμ (by linarith)
    rcases mul_eq_zero.mp h0 with hc | hvv
    · exact absurd hc hcoeff
    · exact dotProduct_self_eq_zero.mp hvv
  have hE1_le1 : Module.finrank ℝ E1 ≤ 1 := by
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq E1 (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker 1 (by norm_num), finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(E1 ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(E1 ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  have hEm1_le1 : Module.finrank ℝ Em1 ≤ 1 := by
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq Em1 (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker (-1) (by norm_num), finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(Em1 ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(Em1 ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  let b := hH_herm.eigenvectorBasis
  let ev := hH_herm.eigenvalues
  have heig_mem : ∀ k : Fin r, H *ᵥ (⇑(b k)) = (ev k) • (⇑(b k)) :=
    fun k => hH_herm.mulVec_eigenvectorBasis k
  have hev_vals : ∀ k : Fin r, ev k = 1 ∨ ev k = -1 ∨ ev k = (2 : ℝ)⁻¹ := by
    intro k
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1_ne, hm1_ne, hhalf_ne⟩
    let Eμ := LinearMap.ker (H - (ev k) • (1 : Matrix (Fin r) (Fin r) ℝ)).mulVecLin
    have heven_dim : Even (Module.finrank ℝ Eμ) :=
      orthogonal_eigenspace_even_or_real_eig hQ (ev k) h1_ne hm1_ne
    have hbk_mem : (⇑(b k) : Fin r → ℝ) ∈ Eμ := (hE_mem (ev k) _).mpr (heig_mem k)
    have hbk_ne : (⇑(b k) : Fin r → ℝ) ≠ 0 := orthonormalBasis_coe_ne_zero b k
    have hpos_dim : 0 < Module.finrank ℝ Eμ := by
      by_contra h0
      have hbot : Eμ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [hbot, Submodule.mem_bot] at hbk_mem
      exact hbk_ne hbk_mem
    have htwo_le : 2 ≤ Module.finrank ℝ Eμ := by
      rcases heven_dim with ⟨m, hm⟩
      omega
    have hsub := Submodule.finrank_sup_add_finrank_inf_eq Eμ (LinearMap.ker h1.mulVecLin)
    rw [hE_disj_ker (ev k) hhalf_ne, finrank_bot, add_zero] at hsub
    have hsup_le : Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin) ≤ r := by
      have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
      calc Module.finrank ℝ ↥(Eμ ⊔ LinearMap.ker h1.mulVecLin)
          ≤ Module.finrank ℝ (Fin r → ℝ) := Submodule.finrank_le _
        _ = r := hfin
    omega
  have hQ_E1 : ∀ v ∈ E1, Q *ᵥ v = v := by
    intro v hv
    have hv' := (hE_mem 1 v).mp hv
    have hsq := (hprop v 1 hv').2.2
    rw [mul_one, sub_self, zero_mul, dotProduct_self_eq_zero] at hsq
    rw [one_smul] at hsq
    exact sub_eq_zero.mp hsq
  have hQ_Em1 : ∀ v ∈ Em1, Q *ᵥ v = -v := by
    intro v hv
    have hv' := (hE_mem (-1) v).mp hv
    have hsq := (hprop v (-1) hv').2.2
    rw [show 1 - (-1 : ℝ) * (-1 : ℝ) = 0 by norm_num, zero_mul, dotProduct_self_eq_zero] at hsq
    rw [neg_one_smul] at hsq
    exact sub_eq_zero.mp hsq
  have hE1_Em1_disj : Disjoint E1 Em1 := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨h1v, hm1v⟩
      have hQ1 := hQ_E1 v h1v
      have hQm1 := hQ_Em1 v hm1v
      have h2 : (2 : ℝ) • v = 0 := by
        calc (2 : ℝ) • v = v + v := two_smul ℝ v
          _ = v + (-v) := by conv_rhs => rw [← hQm1, hQ1]
          _ = 0 := add_neg_cancel v
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · intro hv; subst hv; exact ⟨zero_mem _, zero_mem _⟩
  have hE12_Ehalf_disj : Disjoint (E1 ⊔ Em1) Ehalf := by
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · intro ⟨hv12, hv_half⟩
      rw [Submodule.mem_sup] at hv12
      rcases hv12 with ⟨v1, hv1, vm1, hvm1, rfl⟩
      have hv_sum : H *ᵥ (v1 + vm1) = (2 : ℝ)⁻¹ • (v1 + vm1) := (hE_mem _ _).mp hv_half
      have hv1_H : H *ᵥ v1 = v1 := by simpa using (hE_mem 1 v1).mp hv1
      have hvm1_H : H *ᵥ vm1 = -vm1 := by simpa using (hE_mem (-1) vm1).mp hvm1
      rw [Matrix.mulVec_add, hv1_H, hvm1_H, ← sub_eq_add_neg] at hv_sum
      have hv_sum2 := congrArg (fun w => H *ᵥ w) hv_sum
      rw [Matrix.mulVec_sub, hv1_H, hvm1_H, sub_neg_eq_add, Matrix.mulVec_smul,
        Matrix.mulVec_add, hv1_H, hvm1_H, ← sub_eq_add_neg, hv_sum, smul_smul] at hv_sum2
      have h34 : ((3 : ℝ) / 4) • (v1 + vm1) = 0 := by
        calc ((3 : ℝ) / 4) • (v1 + vm1)
            = (v1 + vm1) - ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (v1 + vm1) := by module
          _ = (v1 + vm1) - (v1 + vm1) := by conv_lhs => rhs; rw [← hv_sum2]
          _ = 0 := sub_self _
      exact (smul_eq_zero.mp h34).resolve_left (by norm_num)
    · intro hv; subst hv; exact ⟨zero_mem _, zero_mem _⟩
  have hsup_top : (E1 ⊔ Em1) ⊔ Ehalf = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_sum : (∑ k : Fin r, (b.repr (WithLp.toLp 2 v) k) • ⇑(b k)) = v := by
      have hs := b.sum_repr' (WithLp.toLp 2 v)
      have hs' := congrArg WithLp.ofLp hs
      simpa [b.repr_apply_apply] using hs'
    rw [← hv_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    rcases hev_vals k with hk | hk | hk
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left ((hE_mem 1 _).mpr (by simpa [hk] using heig_mem k)))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right ((hE_mem (-1) _).mpr (by simpa [hk] using heig_mem k)))
    · exact Submodule.mem_sup_right ((hE_mem (2 : ℝ)⁻¹ _).mpr (by simpa [hk] using heig_mem k))
  have hcompl_12 : IsCompl (E1 ⊔ Em1) Ehalf := ⟨hE12_Ehalf_disj, codisjoint_iff.mpr hsup_top⟩
  have hdim_half_even : Even (Module.finrank ℝ Ehalf) :=
    orthogonal_eigenspace_even_or_real_eig hQ (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
  have hdim_sum : Module.finrank ℝ E1 + Module.finrank ℝ Em1 + Module.finrank ℝ Ehalf = r := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl_12
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq E1 Em1
    rw [hE1_Em1_disj.eq_bot, finrank_bot, add_zero] at h2
    have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
    omega
  have hcases :
      ∃ (σ : ℤ) (Ereal : Submodule ℝ (Fin r → ℝ)),
        (σ = 1 ∨ σ = -1) ∧
        Module.finrank ℝ Ereal = 1 ∧
        Module.finrank ℝ Ehalf = r - 1 ∧
        Ereal ⊔ Ehalf = ⊤ ∧
        (∀ v ∈ Ereal, Q *ᵥ v = (σ : ℝ) • v) ∧
        (∀ v ∈ Ereal, H *ᵥ v = (σ : ℝ) • v) := by
    rcases hodd with ⟨m, hm⟩
    rcases hdim_half_even with ⟨c, hc⟩
    have h1_cases : Module.finrank ℝ E1 = 0 ∨ Module.finrank ℝ E1 = 1 := by omega
    have hm1_cases : Module.finrank ℝ Em1 = 0 ∨ Module.finrank ℝ Em1 = 1 := by omega
    rcases h1_cases with h10 | h11 <;> rcases hm1_cases with hm0 | hm1
    · exfalso; omega
    · refine ⟨-1, Em1, Or.inr rfl, hm1, by omega, ?_, ?_, ?_⟩
      · have hE1_bot : E1 = ⊥ := Submodule.finrank_eq_zero.mp h10
        simpa [hE1_bot] using hsup_top
      · intro v hv; simpa using hQ_Em1 v hv
      · intro v hv; simpa using (hE_mem (-1) v).mp hv
    · refine ⟨1, E1, Or.inl rfl, h11, by omega, ?_, ?_, ?_⟩
      · have hEm1_bot : Em1 = ⊥ := Submodule.finrank_eq_zero.mp hm0
        simpa [hEm1_bot] using hsup_top
      · intro v hv; simpa using hQ_E1 v hv
      · intro v hv; simpa using (hE_mem 1 v).mp hv
    · exfalso; omega
  rcases hcases with ⟨σ, Ereal, hσ, hEreal_dim, hEhalf_dim, htop_real, hEreal_Q, hEreal_H⟩
  let b1 : Module.Basis (Fin 1) ℝ Ereal := Module.finBasisOfFinrankEq ℝ Ereal hEreal_dim
  let v0 : Fin r → ℝ := (b1 0).1
  have hv0_mem : v0 ∈ Ereal := (b1 0).2
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    apply b1.ne_zero 0
    exact Subtype.ext h0
  have hv0_sq_nonneg : 0 ≤ v0 ⬝ᵥ v0 := Finset.sum_nonneg fun i _ => mul_self_nonneg (v0 i)
  have hv0_sq_pos : 0 < v0 ⬝ᵥ v0 :=
    lt_of_le_of_ne hv0_sq_nonneg (Ne.symm fun h => hv0_ne (dotProduct_self_eq_zero.mp h))
  let nrm : ℝ := Real.sqrt (v0 ⬝ᵥ v0)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hv0_sq_pos
  have hnrm_sq : nrm * nrm = v0 ⬝ᵥ v0 := Real.mul_self_sqrt hv0_sq_nonneg
  let e : Fin r → ℝ := nrm⁻¹ • v0
  have he_mem : e ∈ Ereal := Ereal.smul_mem nrm⁻¹ hv0_mem
  have he_dot : e ⬝ᵥ e = 1 := by
    simp only [e, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, mul_assoc nrm⁻¹ nrm⁻¹ _, ← hnrm_sq]
    field_simp [hnrm_pos.ne']
  have he_ne : e ≠ 0 := fun h0 => by
    rw [h0, dotProduct_zero] at he_dot
    norm_num at he_dot
  have hEreal_span : ∀ x ∈ Ereal, ∃ c : ℝ, x = c • e := by
    intro x hx
    have hx_b1 : (⟨x, hx⟩ : Ereal) = (b1.repr ⟨x, hx⟩ 0) • b1 0 := by
      have hs := b1.sum_repr ⟨x, hx⟩
      rw [Fin.sum_univ_one] at hs
      exact hs.symm
    have he_b1 : (⟨e, he_mem⟩ : Ereal) = (b1.repr ⟨e, he_mem⟩ 0) • b1 0 := by
      have hs := b1.sum_repr ⟨e, he_mem⟩
      rw [Fin.sum_univ_one] at hs
      exact hs.symm
    have hcoeff_ne : b1.repr ⟨e, he_mem⟩ 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at he_b1
      exact he_ne (congrArg Subtype.val he_b1)
    let c : ℝ := b1.repr ⟨x, hx⟩ 0 / b1.repr ⟨e, he_mem⟩ 0
    refine ⟨c, ?_⟩
    have hx_sub : (⟨x, hx⟩ : Ereal) = c • (⟨e, he_mem⟩ : Ereal) := by
      rw [he_b1, smul_smul]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hcoeff_ne]
      exact hx_b1
    exact congrArg Subtype.val hx_sub
  have he_orth_half : ∀ w ∈ Ehalf, e ⬝ᵥ w = 0 := by
    intro w hw
    have hw_eig : H *ᵥ w = (2 : ℝ)⁻¹ • w := (hE_mem (2 : ℝ)⁻¹ w).mp hw
    have he_eig : H *ᵥ e = (σ : ℝ) • e := hEreal_H e he_mem
    have hsym : (σ : ℝ) * (e ⬝ᵥ w) = (2 : ℝ)⁻¹ * (e ⬝ᵥ w) := by
      have h1_eq : (H *ᵥ e) ⬝ᵥ w = (σ : ℝ) * (e ⬝ᵥ w) := by
        rw [he_eig, smul_dotProduct (σ : ℝ) e w, smul_eq_mul]
      have h2_eq : (H *ᵥ e) ⬝ᵥ w = e ⬝ᵥ (H *ᵥ w) := by
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec H w e, hH_symm]
      have h3_eq : e ⬝ᵥ (H *ᵥ w) = (2 : ℝ)⁻¹ * (e ⬝ᵥ w) := by
        rw [hw_eig, dotProduct_smul (2 : ℝ)⁻¹ e w, smul_eq_mul]
      exact h1_eq.symm.trans (h2_eq.trans h3_eq)
    have hneq : (σ : ℝ) - (2 : ℝ)⁻¹ ≠ 0 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hmul0 : ((σ : ℝ) - (2 : ℝ)⁻¹) * (e ⬝ᵥ w) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hneq
  have hEhalf_iff : ∀ w : Fin r → ℝ, w ∈ Ehalf ↔ e ⬝ᵥ w = 0 := by
    intro w
    constructor
    · exact he_orth_half w
    · intro hdot
      have hw_top : w ∈ Ereal ⊔ Ehalf := by rw [htop_real]; trivial
      rw [Submodule.mem_sup] at hw_top
      rcases hw_top with ⟨wr, hwr, wh, hwh, rfl⟩
      rcases hEreal_span wr hwr with ⟨c, rfl⟩
      have hwh_dot : e ⬝ᵥ wh = 0 := he_orth_half wh hwh
      rw [dotProduct_add, dotProduct_smul c e e, smul_eq_mul, he_dot, mul_one, hwh_dot, add_zero] at hdot
      subst hdot
      simpa using hwh
  have hform_vanish : ∀ v : Fin r → ℝ, v ⬝ᵥ (S *ᵥ v) = 0 → e ⬝ᵥ v = 0 := by
    intro v hv_form
    have hv_top : v ∈ Ereal ⊔ Ehalf := by rw [htop_real]; trivial
    rw [Submodule.mem_sup] at hv_top
    rcases hv_top with ⟨vr, hvr, vh, hvh, rfl⟩
    rcases hEreal_span vr hvr with ⟨c, rfl⟩
    have hS_vh : S *ᵥ vh = 0 := by
      have h := hS_eig (2 : ℝ)⁻¹ vh hvh
      rw [show (1 - 2 * (2 : ℝ)⁻¹ : ℝ) = 0 by norm_num, zero_smul] at h
      exact h
    have hS_e : S *ᵥ e = (1 - 2 * (σ : ℝ)) • e := by
      rw [hS_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hEreal_H e he_mem,
        smul_smul, sub_smul, one_smul]
    have he_vh : e ⬝ᵥ vh = 0 := he_orth_half vh hvh
    have hvh_e : vh ⬝ᵥ e = 0 := by rw [dotProduct_comm, he_vh]
    have hquad1 : (c • e) ⬝ᵥ ((c * (1 - 2 * (σ : ℝ))) • e) = c * c * (1 - 2 * (σ : ℝ)) := by
      rw [smul_dotProduct c e ((c * (1 - 2 * (σ : ℝ))) • e),
        dotProduct_smul (c * (1 - 2 * (σ : ℝ))) e e, smul_eq_mul, smul_eq_mul, he_dot]
      ring
    have hquad2 : vh ⬝ᵥ ((c * (1 - 2 * (σ : ℝ))) • e) = 0 := by
      rw [dotProduct_smul (c * (1 - 2 * (σ : ℝ))) vh e, smul_eq_mul, hvh_e, mul_zero]
    have hS_add : S *ᵥ (c • e + vh) = (c * (1 - 2 * (σ : ℝ))) • e := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hS_e, hS_vh, add_zero, smul_smul]
    have hquad : (c • e + vh) ⬝ᵥ (S *ᵥ (c • e + vh)) =
        c * c * (1 - 2 * (σ : ℝ)) := by
      rw [hS_add, add_dotProduct, hquad1, hquad2, add_zero]
    rw [hquad] at hv_form
    have hcoeff_ne : 1 - 2 * (σ : ℝ) ≠ 0 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hcc : c * c = 0 := (mul_eq_zero.mp hv_form).resolve_right hcoeff_ne
    have hc : c = 0 := mul_self_eq_zero.mp hcc
    subst hc
    simpa [zero_smul] using he_vh
  refine ⟨e, σ, Ehalf, he_dot, hσ, hEreal_Q e he_mem, hEhalf_dim, hEhalf_iff, ?_⟩
  intro v hv
  exact hform_vanish v (by simpa [S, Q] using hv)

private lemma real_unit_orth_to_hyperplane_eq_smul {r : ℕ}
    {e u : Fin r → ℝ} (he : e ⬝ᵥ e = 1) (hu : u ⬝ᵥ u = 1)
    (horth : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → u ⬝ᵥ w = 0) :
    ∃ α : ℤ, (α = 1 ∨ α = -1) ∧ u = (α : ℝ) • e := by
  let c : ℝ := e ⬝ᵥ u
  let w : Fin r → ℝ := u - c • e
  have hew : e ⬝ᵥ w = 0 := by
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, he, mul_one, c, sub_self]
  have huw : u ⬝ᵥ w = 0 := horth w hew
  have hww : w ⬝ᵥ w = 0 := by
    have hew' : (c • e) ⬝ᵥ w = 0 := by
      simp only [smul_dotProduct, smul_eq_mul, hew, mul_zero]
    calc w ⬝ᵥ w = (u - c • e) ⬝ᵥ w := rfl
      _ = u ⬝ᵥ w - (c • e) ⬝ᵥ w := sub_dotProduct u (c • e) w
      _ = 0 := by rw [huw, hew', sub_zero]
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
  have hu_eq : u = c • e := sub_eq_zero.mp hw0
  have hc_sq : c * c = 1 := by
    calc c * c = c * c * (e ⬝ᵥ e) := by rw [he, mul_one]
      _ = (c • e) ⬝ᵥ (c • e) := by simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      _ = u ⬝ᵥ u := by rw [← hu_eq]
      _ = 1 := hu
  have hfact : (c - 1) * (c + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfact with h1 | hm1
  · have hc1 : c = 1 := sub_eq_zero.mp h1
    exact ⟨1, Or.inl rfl, by simpa [hc1] using hu_eq⟩
  · have hcm1 : c = -1 := eq_neg_of_add_eq_zero_left hm1
    exact ⟨-1, Or.inr rfl, by simpa [hcm1] using hu_eq⟩

private lemma det_four_zero_diag_unit_offdiag_ne_zero
    {τ0 τ1 α23 α32 σ : ℤ}
    (hτ0 : τ0 = 1 ∨ τ0 = -1) (hτ1 : τ1 = 1 ∨ τ1 = -1)
    (hα23 : α23 = 1 ∨ α23 = -1) (hα32 : α32 = 1 ∨ α32 = -1)
    (hσ : σ = 1 ∨ σ = -1) :
    (!![(0 : ℝ), 1, (τ0 : ℝ), (τ1 : ℝ);
        1, 0, 1, 1;
        1, 1, 0, (α23 : ℝ);
        (σ : ℝ), 1, (α32 : ℝ), 0]).det ≠ 0 := by
  let L_int : Matrix (Fin 4) (Fin 4) ℤ :=
    !![0, 1, τ0, τ1; 1, 0, 1, 1; 1, 1, 0, α23; σ, 1, α32, 0]
  let M2 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]
  have hcast_pm : ∀ x : ℤ, (x = 1 ∨ x = -1) → ((x : ℤ) : ZMod 2) = 1 := by
    intro x hx
    rcases hx with rfl | rfl <;> decide
  have hmap2 : (Int.castRingHom (ZMod 2)).mapMatrix L_int = M2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L_int, M2, hcast_pm τ0 hτ0, hcast_pm τ1 hτ1, hcast_pm α23 hα23,
        hcast_pm α32 hα32, hcast_pm σ hσ]
  have hM2_det : M2.det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [M2, Matrix.submatrix_apply, Matrix.det_fin_three]
    decide
  have hL_int_det_ne : L_int.det ≠ 0 := by
    intro h0
    have hmod := congrArg Matrix.det hmap2
    rw [← RingHom.map_det, hM2_det, h0, map_zero] at hmod
    exact absurd hmod (by decide)
  have hmapR : (Int.castRingHom ℝ).mapMatrix L_int =
      !![(0 : ℝ), 1, (τ0 : ℝ), (τ1 : ℝ);
          1, 0, 1, 1;
          1, 1, 0, (α23 : ℝ);
          (σ : ℝ), 1, (α32 : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L_int]
  rw [← hmapR, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hL_int_det_ne

private lemma sum_elim_dotProduct {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (u1 u2 : α → ℝ) (v1 v2 : β → ℝ) (x1 x2 : γ → ℝ) :
    (Sum.elim (Sum.elim u1 v1) x1) ⬝ᵥ (Sum.elim (Sum.elim u2 v2) x2) =
      u1 ⬝ᵥ u2 + v1 ⬝ᵥ v2 + x1 ⬝ᵥ x2 := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end Theorem2Helpers

section Theorem2UpperBound

/-- **Theorem 2 helper (Even `r` case)**: If `r ≥ 2` is even and `A : AnchorForm ℝ r 1 p`,
then `p ≤ hurwitzRadon r`. (Equivalently, `q ≤ hurwitzRadon r + 2` in dimension `2 * r + 1`.) -/
lemma theorem_2_upper_bound_real_2r_add_1_even_r {r p : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (A : AnchorForm ℝ r 1 p) :
    p ≤ hurwitzRadon r :=
  reflection_replacement_real hr heven A

/-- **Theorem 2 helper (Odd `r` case)**: If `r ≥ 3` is odd, there is NO `MatchedProfileTable`
with `4 ≤ q` in dimension `2 * r + 1` (i.e., `AnchorForm ℝ r 1 2` is impossible, or more precisely
a `MatchedProfileTable` of size `q ≥ 4` in dimension `2 * r + 1` contradicts `rank ≤ 2 * r + 1`).
We state this directly on `MatchedProfileTable` since the line-table rank argument uses the full
`(q × q)` table rather than only the `(q - 2)` off-anchor subtable. -/
lemma theorem_2_upper_bound_real_2r_add_1_odd_r {d r : ℕ} (hr : 3 ≤ r) (hodd : Odd r)
    (hd : d = 2 * r + 1) {G : Set (Matrix (Fin d) (Fin d) ℝ)}
    (T : MatchedProfileTable (r := r) G) :
    T.q ≤ 3 := by
  classical
  by_contra hgt
  have h4 : 4 ≤ T.q := by omega
  obtain ⟨A⟩ := anchor_coordinates_of_matched_table (by omega : 0 < r) hd T (by omega : 2 ≤ T.q)
  let i0 : Fin (T.q - 2) := ⟨0, by omega⟩
  let i1 : Fin (T.q - 2) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let D0 : Matrix (Fin r) (Fin r) ℝ := A.D i0
  let D1 : Matrix (Fin r) (Fin r) ℝ := A.D i1
  let C0 : Matrix (Fin r) (Fin r) ℝ := A.C i0
  let C1 : Matrix (Fin r) (Fin r) ℝ := A.C i1
  let h0 : Matrix (Fin 1) (Fin r) ℝ := A.h i0
  let h1 : Matrix (Fin 1) (Fin r) ℝ := A.h i1
  let t0 : Matrix (Fin r) (Fin 1) ℝ := A.t i0
  let t1 : Matrix (Fin r) (Fin 1) ℝ := A.t i1
  have hD0_iso : D0ᴴ * D0 = 1 := A.D_iso i0
  have hD1_iso : D1ᴴ * D1 = 1 := A.D_iso i1
  have hC0_iso : C0ᴴ * C0 = 1 := A.C_iso i0
  have hC1_iso : C1ᴴ * C1 = 1 := A.C_iso i1
  have hD0tD0 : D0ᵀ * D0 = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD0_iso
  have hD1tD1 : D1ᵀ * D1 = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD1_iso
  have hC0C0t : C0 * C0ᵀ = 1 := by
    have h := real_isometry_mul_self_eq_one hC0_iso
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hC1C1t : C1 * C1ᵀ = 1 := by
    have h := real_isometry_mul_self_eq_one hC1_iso
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨e, σ, Ehalf, he_dot, hσ, hQe, hEhalf_dim, hEhalf_iff, hform_vanish⟩ :=
    odd_orth_unique_real_eigenline hodd hD0_iso hD1_iso h1 (t0 - t1) (A.off_diag_iso hi01)
  have hker_h1_le : LinearMap.ker h1.mulVecLin ≤ Ehalf := by
    intro v hv
    rw [hEhalf_iff]
    exact hform_vanish v (form_of_anchor_off_diag hD0_iso hD1_iso h1 (t0 - t1) (A.off_diag_iso hi01) v hv)
  have hker_h0_le : LinearMap.ker h0.mulVecLin ≤ Ehalf := by
    intro v hv
    rw [hEhalf_iff]
    have hv' := form_of_anchor_off_diag hD1_iso hD0_iso h0 (t1 - t0) (A.off_diag_iso hi01.symm) v hv
    have hS_symm : 1 - D1ᵀ * D0 - D0ᵀ * D1 = 1 - D0ᵀ * D1 - D1ᵀ * D0 := by abel
    rw [hS_symm] at hv'
    exact hform_vanish v hv'
  have hker_h1_eq : LinearMap.ker h1.mulVecLin = Ehalf := by
    have h1_ge := real_ker_codim_le_one h1
    have hdim_le := Submodule.finrank_mono hker_h1_le
    have hdim_eq : Module.finrank ℝ ↥(LinearMap.ker h1.mulVecLin) = Module.finrank ℝ Ehalf := by omega
    exact Submodule.eq_of_le_of_finrank_eq hker_h1_le hdim_eq
  have hker_h0_eq : LinearMap.ker h0.mulVecLin = Ehalf := by
    have h0_ge := real_ker_codim_le_one h0
    have hdim_le := Submodule.finrank_mono hker_h0_le
    have hdim_eq : Module.finrank ℝ ↥(LinearMap.ker h0.mulVecLin) = Module.finrank ℝ Ehalf := by omega
    exact Submodule.eq_of_le_of_finrank_eq hker_h0_le hdim_eq
  have h_orth_ker : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → h0 *ᵥ w = 0 ∧ h1 *ᵥ w = 0 := by
    intro w hw
    have hw_half : w ∈ Ehalf := (hEhalf_iff w).mpr hw
    have hw0 : w ∈ LinearMap.ker h0.mulVecLin := hker_h0_eq ▸ hw_half
    have hw1 : w ∈ LinearMap.ker h1.mulVecLin := hker_h1_eq ▸ hw_half
    exact ⟨by simpa [LinearMap.mem_ker] using hw0, by simpa [LinearMap.mem_ker] using hw1⟩
  let f : Fin r → ℝ := D0 *ᵥ e
  have hf_dot : f ⬝ᵥ f = 1 := by
    dsimp only [f]
    rw [real_dot_mulVec_self _ _, hD0_iso, Matrix.one_mulVec, he_dot]
  have hD1e : D1 *ᵥ e = (σ : ℝ) • f := by
    have hD0D0t : D0 * D0ᵀ = 1 := by
      have h := real_isometry_mul_self_eq_one hD0_iso
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    calc D1 *ᵥ e = (D0 * D0ᵀ) *ᵥ (D1 *ᵥ e) := by rw [hD0D0t, Matrix.one_mulVec]
      _ = D0 *ᵥ ((D0ᵀ * D1) *ᵥ e) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D0 *ᵥ ((σ : ℝ) • e) := by rw [hQe]
      _ = (σ : ℝ) • f := by rw [Matrix.mulVec_smul]
  have hdiag0 : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → C0 *ᵥ w = -(D0 *ᵥ w) := by
    intro w hw
    have h0w := (h_orth_ker w hw).1
    have hrel := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M *ᵥ w) (A.diag_rel i0)
    change (D0 + C0) *ᵥ w = -(t0 * h0) *ᵥ w at hrel
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h0w, Matrix.mulVec_zero, neg_zero] at hrel
    exact eq_neg_of_add_eq_zero_right hrel
  have hdiag1 : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → C1 *ᵥ w = -(D1 *ᵥ w) := by
    intro w hw
    have h1w := (h_orth_ker w hw).2
    have hrel := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M *ᵥ w) (A.diag_rel i1)
    change (D1 + C1) *ᵥ w = -(t1 * h1) *ᵥ w at hrel
    rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h1w, Matrix.mulVec_zero, neg_zero] at hrel
    exact eq_neg_of_add_eq_zero_right hrel
  have hC0tf_unit : (C0ᵀ *ᵥ f) ⬝ᵥ (C0ᵀ *ᵥ f) = 1 := by
    rw [real_dot_mulVec_mulVec, Matrix.transpose_transpose, hC0C0t, Matrix.one_mulVec, hf_dot]
  have hC0tf_orth : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → (C0ᵀ *ᵥ f) ⬝ᵥ w = 0 := by
    intro w hw
    rw [dotProduct_comm (C0ᵀ *ᵥ f) w, Matrix.dotProduct_transpose_mulVec C0 w f,
      dotProduct_comm f (C0 *ᵥ w), hdiag0 w hw, neg_dotProduct,
      show (D0 *ᵥ w) ⬝ᵥ f = e ⬝ᵥ w by
        dsimp only [f]; rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec, dotProduct_comm],
      hw, neg_zero]
  obtain ⟨τ0, hτ0, hC0tf_eq⟩ := real_unit_orth_to_hyperplane_eq_smul he_dot hC0tf_unit hC0tf_orth
  have hC0e : C0 *ᵥ e = (τ0 : ℝ) • f := by
    calc C0 *ᵥ e = (τ0 : ℝ) • (C0 *ᵥ ((τ0 : ℝ) • e)) := by
          rw [Matrix.mulVec_smul, smul_smul]
          rcases hτ0 with rfl | rfl <;> simp
      _ = (τ0 : ℝ) • (C0 *ᵥ (C0ᵀ *ᵥ f)) := by rw [← hC0tf_eq]
      _ = (τ0 : ℝ) • f := by rw [Matrix.mulVec_mulVec, hC0C0t, Matrix.one_mulVec]
  have hC1tf_unit : (C1ᵀ *ᵥ f) ⬝ᵥ (C1ᵀ *ᵥ f) = 1 := by
    rw [real_dot_mulVec_mulVec, Matrix.transpose_transpose, hC1C1t, Matrix.one_mulVec, hf_dot]
  have hC1tf_orth : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → (C1ᵀ *ᵥ f) ⬝ᵥ w = 0 := by
    intro w hw
    have hD1e_w : (D1 *ᵥ e) ⬝ᵥ (D1 *ᵥ w) = 0 := by
      rw [real_dot_mulVec_mulVec, hD1tD1, Matrix.one_mulVec, hw]
    rw [hD1e, smul_dotProduct, smul_eq_mul] at hD1e_w
    have hf_D1w : f ⬝ᵥ (D1 *ᵥ w) = 0 := by
      have hσ_ne : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp hD1e_w).resolve_left hσ_ne
    rw [dotProduct_comm (C1ᵀ *ᵥ f) w, Matrix.dotProduct_transpose_mulVec C1 w f,
      dotProduct_comm f (C1 *ᵥ w), hdiag1 w hw, neg_dotProduct, dotProduct_comm (D1 *ᵥ w) f,
      hf_D1w, neg_zero]
  obtain ⟨τ1, hτ1, hC1tf_eq⟩ := real_unit_orth_to_hyperplane_eq_smul he_dot hC1tf_unit hC1tf_orth
  have hC1e : C1 *ᵥ e = (τ1 : ℝ) • f := by
    calc C1 *ᵥ e = (τ1 : ℝ) • (C1 *ᵥ ((τ1 : ℝ) • e)) := by
          rw [Matrix.mulVec_smul, smul_smul]
          rcases hτ1 with rfl | rfl <;> simp
      _ = (τ1 : ℝ) • (C1 *ᵥ (C1ᵀ *ᵥ f)) := by rw [← hC1tf_eq]
      _ = (τ1 : ℝ) • f := by rw [Matrix.mulVec_mulVec, hC1C1t, Matrix.one_mulVec]
  let M23 : Matrix (Fin r) (Fin r) ℝ := D0 - D1 + (t0 - t1) * h1
  have hM23_iso : M23ᴴ * M23 = 1 := A.off_diag_iso hi01
  have hM23_mul : M23 * M23ᵀ = 1 := by
    have h := real_isometry_mul_self_eq_one hM23_iso
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hM23tf_unit : (M23ᵀ *ᵥ f) ⬝ᵥ (M23ᵀ *ᵥ f) = 1 := by
    rw [real_dot_mulVec_mulVec, Matrix.transpose_transpose, hM23_mul, Matrix.one_mulVec, hf_dot]
  have hM23tf_orth : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → (M23ᵀ *ᵥ f) ⬝ᵥ w = 0 := by
    intro w hw
    have h1w := (h_orth_ker w hw).2
    have hM23w : M23 *ᵥ w = D0 *ᵥ w - D1 *ᵥ w := by
      dsimp only [M23]
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h1w, Matrix.mulVec_zero, add_zero]
    have hf_D0w : f ⬝ᵥ (D0 *ᵥ w) = 0 := by
      dsimp only [f]
      rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec, hw]
    have hf_D1w : f ⬝ᵥ (D1 *ᵥ w) = 0 := by
      have hD1e_w : (D1 *ᵥ e) ⬝ᵥ (D1 *ᵥ w) = 0 := by
        rw [real_dot_mulVec_mulVec, hD1tD1, Matrix.one_mulVec, hw]
      rw [hD1e, smul_dotProduct, smul_eq_mul] at hD1e_w
      have hσ_ne : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp hD1e_w).resolve_left hσ_ne
    rw [dotProduct_comm (M23ᵀ *ᵥ f) w, Matrix.dotProduct_transpose_mulVec M23 w f,
      dotProduct_comm f (M23 *ᵥ w), hM23w, sub_dotProduct, dotProduct_comm (D0 *ᵥ w) f,
      dotProduct_comm (D1 *ᵥ w) f, hf_D0w, hf_D1w, sub_zero]
  obtain ⟨α23, hα23, hM23tf_eq⟩ := real_unit_orth_to_hyperplane_eq_smul he_dot hM23tf_unit hM23tf_orth
  have hM23_form_eq : D0 + C1 + t0 * h1 = M23 := by
    have hC1_eq : C1 = -D1 - t1 * h1 := by
      calc C1 = (D1 + C1) - D1 := by abel
        _ = -(t1 * h1) - D1 := by rw [A.diag_rel i1]
        _ = -D1 - t1 * h1 := by abel
    dsimp only [M23]
    rw [hC1_eq, Matrix.sub_mul]
    abel
  have h_pair23 : f ⬝ᵥ ((D0 + C1 + t0 * h1) *ᵥ e) = (α23 : ℝ) := by
    rw [hM23_form_eq, ← Matrix.dotProduct_transpose_mulVec M23 e f,
      hM23tf_eq, dotProduct_smul, smul_eq_mul, he_dot, mul_one]
  let M32 : Matrix (Fin r) (Fin r) ℝ := D1 - D0 + (t1 - t0) * h0
  have hM32_iso : M32ᴴ * M32 = 1 := A.off_diag_iso hi01.symm
  have hM32_mul : M32 * M32ᵀ = 1 := by
    have h := real_isometry_mul_self_eq_one hM32_iso
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hM32tf_unit : (M32ᵀ *ᵥ f) ⬝ᵥ (M32ᵀ *ᵥ f) = 1 := by
    rw [real_dot_mulVec_mulVec, Matrix.transpose_transpose, hM32_mul, Matrix.one_mulVec, hf_dot]
  have hM32tf_orth : ∀ w : Fin r → ℝ, e ⬝ᵥ w = 0 → (M32ᵀ *ᵥ f) ⬝ᵥ w = 0 := by
    intro w hw
    have h0w := (h_orth_ker w hw).1
    have hM32w : M32 *ᵥ w = D1 *ᵥ w - D0 *ᵥ w := by
      dsimp only [M32]
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, h0w, Matrix.mulVec_zero, add_zero]
    have hf_D0w : f ⬝ᵥ (D0 *ᵥ w) = 0 := by
      dsimp only [f]
      rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec, hw]
    have hf_D1w : f ⬝ᵥ (D1 *ᵥ w) = 0 := by
      have hD1e_w : (D1 *ᵥ e) ⬝ᵥ (D1 *ᵥ w) = 0 := by
        rw [real_dot_mulVec_mulVec, hD1tD1, Matrix.one_mulVec, hw]
      rw [hD1e, smul_dotProduct, smul_eq_mul] at hD1e_w
      have hσ_ne : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact (mul_eq_zero.mp hD1e_w).resolve_left hσ_ne
    rw [dotProduct_comm (M32ᵀ *ᵥ f) w, Matrix.dotProduct_transpose_mulVec M32 w f,
      dotProduct_comm f (M32 *ᵥ w), hM32w, sub_dotProduct, dotProduct_comm (D1 *ᵥ w) f,
      dotProduct_comm (D0 *ᵥ w) f, hf_D1w, hf_D0w, sub_zero]
  obtain ⟨α32, hα32, hM32tf_eq⟩ := real_unit_orth_to_hyperplane_eq_smul he_dot hM32tf_unit hM32tf_orth
  have hM32_form_eq : D1 + C0 + t1 * h0 = M32 := by
    have hC0_eq : C0 = -D0 - t0 * h0 := by
      calc C0 = (D0 + C0) - D0 := by abel
        _ = -(t0 * h0) - D0 := by rw [A.diag_rel i0]
        _ = -D0 - t0 * h0 := by abel
    dsimp only [M32]
    rw [hC0_eq, Matrix.sub_mul]
    abel
  have h_pair32 : f ⬝ᵥ ((D1 + C0 + t1 * h0) *ᵥ e) = (α32 : ℝ) := by
    rw [hM32_form_eq, ← Matrix.dotProduct_transpose_mulVec M32 e f,
      hM32tf_eq, dotProduct_smul, smul_eq_mul, he_dot, mul_one]
  let bHalf : Module.Basis (Fin (r - 1)) ℝ Ehalf := Module.finBasisOfFinrankEq ℝ Ehalf hEhalf_dim
  let bE : Fin (r - 1) → (Fin r → ℝ) := fun k => (bHalf k).1
  let bF : Fin (r - 1) → (Fin r → ℝ) := fun k => D0 *ᵥ bE k
  have hbE_orth : ∀ k : Fin (r - 1), e ⬝ᵥ bE k = 0 := fun k => (hEhalf_iff (bE k)).mp (bHalf k).2
  have hbF_orth : ∀ k : Fin (r - 1), f ⬝ᵥ bF k = 0 := by
    intro k
    dsimp only [f, bF]
    rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec]
    exact hbE_orth k
  have hbF_dot_bF : ∀ j k : Fin (r - 1), bF j ⬝ᵥ bF k = bE j ⬝ᵥ bE k := by
    intro j k
    dsimp only [bF]
    rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec]
  let Ggram : Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ := fun j k => bE j ⬝ᵥ bE k
  have hGgram_det_ne : Ggram.det ≠ 0 := by
    intro h0
    rcases (Matrix.exists_mulVec_eq_zero_iff).mpr h0 with ⟨c, hc_ne, hc_mul⟩
    let svec : Ehalf := ∑ k : Fin (r - 1), c k • bHalf k
    have hsvec_val : svec.1 = ∑ k : Fin (r - 1), c k • bE k := by
      simp [svec, bE]
    have hsvec_dot : svec.1 ⬝ᵥ svec.1 = 0 := by
      calc svec.1 ⬝ᵥ svec.1
          = ∑ j : Fin (r - 1), c j * (∑ k : Fin (r - 1), Ggram j k * c k) := by
              rw [hsvec_val, sum_dotProduct]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [smul_dotProduct, smul_eq_mul, dotProduct_sum]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [dotProduct_smul, smul_eq_mul, mul_comm (c k)]
        _ = ∑ j : Fin (r - 1), c j * (Ggram *ᵥ c) j := by
              refine Finset.sum_congr rfl fun j _ => rfl
        _ = ∑ j : Fin (r - 1), c j * 0 := by rw [hc_mul]; simp
        _ = 0 := by simp
    have hsvec_0 : svec.1 = 0 := dotProduct_self_eq_zero.mp hsvec_dot
    have hsvec_sub0 : svec = 0 := Subtype.ext hsvec_0
    have hcoeff0 : ∀ k : Fin (r - 1), c k = 0 :=
      Fintype.linearIndependent_iff.mp bHalf.linearIndependent c hsvec_sub0
    exact hc_ne (funext hcoeff0)
  let rLine : Fin 4 → ((Fin r ⊕ Fin r) ⊕ Fin 1 → ℝ) :=
    ![Sum.elim (Sum.elim 0 f) 0,
      Sum.elim (Sum.elim e 0) 0,
      Sum.elim (Sum.elim (f ᵥ* D0) f) (f ᵥ* t0),
      Sum.elim (Sum.elim (f ᵥ* D1) f) (f ᵥ* t1)]
  let rComp : (Fin (r - 1) ⊕ Fin (r - 1)) → ((Fin r ⊕ Fin r) ⊕ Fin 1 → ℝ) :=
    Sum.elim (fun j => Sum.elim (Sum.elim 0 (bF j)) 0)
             (fun j => Sum.elim (Sum.elim (bE j) 0) 0)
  let cLine : Fin 4 → ((Fin r ⊕ Fin r) ⊕ Fin 1 → ℝ) :=
    ![Sum.elim (Sum.elim e 0) 0,
      Sum.elim (Sum.elim 0 f) 0,
      Sum.elim (Sum.elim e (C0 *ᵥ e)) (h0 *ᵥ e),
      Sum.elim (Sum.elim e (C1 *ᵥ e)) (h1 *ᵥ e)]
  let cComp : (Fin (r - 1) ⊕ Fin (r - 1)) → ((Fin r ⊕ Fin r) ⊕ Fin 1 → ℝ) :=
    Sum.elim (fun k => Sum.elim (Sum.elim 0 (bF k)) 0)
             (fun k => Sum.elim (Sum.elim (bE k) 0) 0)
  let R_all : Matrix (Fin 4 ⊕ (Fin (r - 1) ⊕ Fin (r - 1))) ((Fin r ⊕ Fin r) ⊕ Fin 1) ℝ :=
    fun row col => Sum.elim rLine rComp row col
  let C_all : Matrix ((Fin r ⊕ Fin r) ⊕ Fin 1) (Fin 4 ⊕ (Fin (r - 1) ⊕ Fin (r - 1))) ℝ :=
    fun row col => Sum.elim cLine cComp col row
  let L4 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(0 : ℝ), 1, (τ0 : ℝ), (τ1 : ℝ);
        1, 0, 1, 1;
        1, 1, 0, (α23 : ℝ);
        (σ : ℝ), 1, (α32 : ℝ), 0]
  have hR2_eq : ∀ u1 u2 : Fin r → ℝ, ∀ u3 : Fin 1 → ℝ,
      rLine 2 ⬝ᵥ Sum.elim (Sum.elim u1 u2) u3 =
        f ⬝ᵥ (D0 *ᵥ u1 + u2 + t0 *ᵥ u3) := by
    intro u1 u2 u3
    change Sum.elim (Sum.elim (f ᵥ* D0) f) (f ᵥ* t0) ⬝ᵥ Sum.elim (Sum.elim u1 u2) u3 = _
    rw [sum_elim_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
      dotProduct_add, dotProduct_add]
  have hR3_eq : ∀ u1 u2 : Fin r → ℝ, ∀ u3 : Fin 1 → ℝ,
      rLine 3 ⬝ᵥ Sum.elim (Sum.elim u1 u2) u3 =
        f ⬝ᵥ (D1 *ᵥ u1 + u2 + t1 *ᵥ u3) := by
    intro u1 u2 u3
    change Sum.elim (Sum.elim (f ᵥ* D1) f) (f ᵥ* t1) ⬝ᵥ Sum.elim (Sum.elim u1 u2) u3 = _
    rw [sum_elim_dotProduct, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
      dotProduct_add, dotProduct_add]
  have hProd_UL : ∀ i j : Fin 4, rLine i ⬝ᵥ cLine j = L4 i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [rLine, cLine, L4]
    · simp [rLine, cLine, L4, hf_dot]
    · simp [rLine, cLine, L4, hC0e, dotProduct_smul, hf_dot]
    · simp [rLine, cLine, L4, hC1e, dotProduct_smul, hf_dot]
    · simp [rLine, cLine, L4, he_dot]
    · simp [rLine, cLine, L4]
    · simp [rLine, cLine, L4, he_dot]
    · simp [rLine, cLine, L4, he_dot]
    · dsimp only [cLine]
      erw [hR2_eq e 0 0]
      simp [L4, f, hf_dot]
    · dsimp only [cLine]
      erw [hR2_eq 0 f 0]
      simp [L4, hf_dot]
    · dsimp only [cLine]
      erw [hR2_eq e (C0 *ᵥ e) (h0 *ᵥ e)]
      have hrel := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M *ᵥ e) (A.diag_rel i0)
      change (D0 + C0) *ᵥ e = -(t0 * h0) *ᵥ e at hrel
      have hsum0 : D0 *ᵥ e + C0 *ᵥ e + t0 *ᵥ (h0 *ᵥ e) = 0 := by
        rw [← Matrix.add_mulVec, hrel, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
      rw [hsum0, dotProduct_zero]
      simp [L4]
    · dsimp only [cLine]
      erw [hR2_eq e (C1 *ᵥ e) (h1 *ᵥ e)]
      have hvec : D0 *ᵥ e + C1 *ᵥ e + t0 *ᵥ (h1 *ᵥ e) = (D0 + C1 + t0 * h1) *ᵥ e := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [hvec, h_pair23]
      simp [L4]
    · dsimp only [cLine]
      erw [hR3_eq e 0 0]
      have hfD1 : f ⬝ᵥ (D1 *ᵥ e + 0 + t1 *ᵥ 0) = (σ : ℝ) := by
        rw [Matrix.mulVec_zero, add_zero, add_zero, hD1e, dotProduct_smul, smul_eq_mul, hf_dot, mul_one]
      rw [hfD1]
      simp [L4]
    · dsimp only [cLine]
      erw [hR3_eq 0 f 0]
      simp [L4, hf_dot]
    · dsimp only [cLine]
      erw [hR3_eq e (C0 *ᵥ e) (h0 *ᵥ e)]
      have hvec : D1 *ᵥ e + C0 *ᵥ e + t1 *ᵥ (h0 *ᵥ e) = (D1 + C0 + t1 * h0) *ᵥ e := by
        rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec]
      rw [hvec, h_pair32]
      simp [L4]
    · dsimp only [cLine]
      erw [hR3_eq e (C1 *ᵥ e) (h1 *ᵥ e)]
      have hrel := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M *ᵥ e) (A.diag_rel i1)
      change (D1 + C1) *ᵥ e = -(t1 * h1) *ᵥ e at hrel
      have hsum0 : D1 *ᵥ e + C1 *ᵥ e + t1 *ᵥ (h1 *ᵥ e) = 0 := by
        rw [← Matrix.add_mulVec, hrel, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
      rw [hsum0, dotProduct_zero]
      simp [L4]
  have hProd_UR : ∀ i : Fin 4, ∀ k : Fin (r - 1) ⊕ Fin (r - 1), rLine i ⬝ᵥ cComp k = 0 := by
    intro i k
    fin_cases i <;> rcases k with k | k
    · simp [rLine, cComp, hbF_orth k]
    · simp [rLine, cComp]
    · simp [rLine, cComp]
    · simp [rLine, cComp, hbE_orth k]
    · dsimp only [cComp]
      erw [hR2_eq 0 (bF k) 0]
      simp [hbF_orth k]
    · dsimp only [cComp]
      erw [hR2_eq (bE k) 0 0]
      have hfD0 : f ⬝ᵥ (D0 *ᵥ bE k) = 0 := by
        dsimp only [f]
        rw [real_dot_mulVec_mulVec, hD0tD0, Matrix.one_mulVec, hbE_orth k]
      simp [hfD0]
    · dsimp only [cComp]
      erw [hR3_eq 0 (bF k) 0]
      simp [hbF_orth k]
    · dsimp only [cComp]
      erw [hR3_eq (bE k) 0 0]
      have hfD1 : f ⬝ᵥ (D1 *ᵥ bE k) = 0 := by
        have hD1e_w : (D1 *ᵥ e) ⬝ᵥ (D1 *ᵥ bE k) = 0 := by
          rw [real_dot_mulVec_mulVec, hD1tD1, Matrix.one_mulVec, hbE_orth k]
        rw [hD1e, smul_dotProduct, smul_eq_mul] at hD1e_w
        have hσ_ne : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
        exact (mul_eq_zero.mp hD1e_w).resolve_left hσ_ne
      simp [hfD1]
  have hProd_LL : ∀ j : Fin (r - 1) ⊕ Fin (r - 1), ∀ l : Fin 4, rComp j ⬝ᵥ cLine l = 0 := by
    intro j l
    rcases j with j | j <;> fin_cases l
    · simp [rComp, cLine]
    · simp [rComp, cLine, dotProduct_comm (bF j) f, hbF_orth j]
    · simp [rComp, cLine, hC0e, dotProduct_smul, dotProduct_comm (bF j) f, hbF_orth j]
    · simp [rComp, cLine, hC1e, dotProduct_smul, dotProduct_comm (bF j) f, hbF_orth j]
    · simp [rComp, cLine, dotProduct_comm (bE j) e, hbE_orth j]
    · simp [rComp, cLine]
    · simp [rComp, cLine, dotProduct_comm (bE j) e, hbE_orth j]
    · simp [rComp, cLine, dotProduct_comm (bE j) e, hbE_orth j]
  have hProd_LR : ∀ j k : Fin (r - 1) ⊕ Fin (r - 1),
      rComp j ⬝ᵥ cComp k = Matrix.fromBlocks Ggram 0 0 Ggram j k := by
    intro j k
    rcases j with j | j <;> rcases k with k | k
    · rw [Matrix.fromBlocks_apply₁₁]
      simp [rComp, cComp, hbF_dot_bF j k, Ggram]
    · rw [Matrix.fromBlocks_apply₁₂]
      simp [rComp, cComp]
    · rw [Matrix.fromBlocks_apply₂₁]
      simp [rComp, cComp]
    · rw [Matrix.fromBlocks_apply₂₂]
      simp [rComp, cComp, Ggram]
  have hProd_eq : R_all * C_all = Matrix.fromBlocks L4 0 0 (Matrix.fromBlocks Ggram 0 0 Ggram) := by
    ext row col
    change (fun x => R_all row x) ⬝ᵥ (fun x => C_all x col) = _
    rcases row with i | j <;> rcases col with l | k
    · rw [Matrix.fromBlocks_apply₁₁]
      simpa [R_all, C_all] using hProd_UL i l
    · rw [Matrix.fromBlocks_apply₁₂]
      simpa [R_all, C_all] using hProd_UR i k
    · rw [Matrix.fromBlocks_apply₂₁]
      simpa [R_all, C_all] using hProd_LL j l
    · rw [Matrix.fromBlocks_apply₂₂]
      simpa [R_all, C_all] using hProd_LR j k
  have hL4_det_ne : L4.det ≠ 0 :=
    det_four_zero_diag_unit_offdiag_ne_zero hτ0 hτ1 hα23 hα32 hσ
  have hProd_det_ne : (R_all * C_all).det ≠ 0 := by
    rw [hProd_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hL4_det_ne (mul_ne_zero hGgram_det_ne hGgram_det_ne)
  have hrank_full : (R_all * C_all).rank = 4 + (r - 1 + (r - 1)) := by
    rw [Matrix.rank_of_det_ne_zero hProd_det_ne]
    simp [Fintype.card_sum]
  have hrank_le : (R_all * C_all).rank ≤ 2 * r + 1 := by
    calc (R_all * C_all).rank ≤ R_all.rank := Matrix.rank_mul_le_left R_all C_all
      _ ≤ Fintype.card ((Fin r ⊕ Fin r) ⊕ Fin 1) := Matrix.rank_le_card_width R_all
      _ = 2 * r + 1 := by simp [Fintype.card_sum]; omega
  omega

/-- **Theorem 2 (Real `2 * r + 1` upper bound)**: Over `ℝ`, in dimension `d = 2 * r + 1`
with `r ≥ 2`, any finite mortal monoid with least positive rank `r` satisfies
`ℓ₀ ≤ hurwitzRadon r + 3`. -/
theorem theorem_2_upper_bound_real_2r_add_1 {d r : ℕ} (hr : 2 ≤ r) (hd : d = 2 * r + 1)
    {G : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hmort : IsMortalMonoid G) (hrank : leastPosRank G = r) :
    shortestZeroLen G ≤ hurwitzRadon r + 3 := by
  have hlo : 2 * leastPosRank G ≤ d := by omega
  have hhi : d < 3 * leastPosRank G := by omega
  have hHR : 1 ≤ hurwitzRadon r := hurwitzRadon_pos r
  rcases lemma_4_matched_profiles hmort hlo hhi with hle3 | hT
  · omega
  obtain ⟨T0⟩ := hT
  have hT_cast : Nonempty (MatchedProfileTable (r := r) G) := by
    rw [← hrank]
    exact ⟨T0⟩
  obtain ⟨T⟩ := hT_cast
  by_cases hq : 2 ≤ T.q
  · rcases Nat.even_or_odd r with heven | hodd
    · obtain ⟨A⟩ := anchor_coordinates_of_matched_table (by omega : 0 < r) hd T hq
      have hp : T.q - 2 ≤ hurwitzRadon r :=
        theorem_2_upper_bound_real_2r_add_1_even_r hr heven A
      have hlen := T.len_le
      omega
    · have hr3 : 3 ≤ r := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hq3 : T.q ≤ 3 := theorem_2_upper_bound_real_2r_add_1_odd_r hr3 hodd hd T
      have hHR1 : hurwitzRadon r = 1 := hurwitzRadon_odd hodd
      have hlen := T.len_le
      omega
  · have hlen := T.len_le
    omega

end Theorem2UpperBound

end ExactHalfRankMortality

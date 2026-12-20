module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import RystsovSubexponentialMortality.JohnEllipsoid
public import ShorterSubexpMortality.DifferenceBound

@[expose] public section

/-!
# Squarefree Trace-Volume Estimate (Appendix A, Lemma 12) and Supporting Tools

This module proves:
1. Elementary Cauchy–Binet (`det_mul_eq_sum_powersetCard`) and Hadamard's inequality
   (`re_det_posSemidef_le_prod_diag`) for complex matrices.
2. **Lemma 12 (`squarefree_trace_volume`, `lem:volume`)**: for linear forms `y₁, ..., yₜ` of
   norm at most `B > 0` on `ℂ^m`, `1 ≤ q ≤ t / 4`, `N = t.choose q`, and vectors `x₁, ..., x_N`,
   ```
   |det [∏_{i ∈ I} yᵢ(x_J)]_{|I|=q, J}| ≤ ((e² B)^q / √(q!))^N · ∏_J ‖x_J‖^q.
   ```
3. Complex John position (`exists_john_conjugation_frobenius_le_complex`), deduced from
   `RystsovSubexponentialMortality.johnHermitianMetric`.
4. Algebraic-integer conjugate & finitely generated subfield embedding into `ℂ`
   (`exists_ringHom_norm_ge_one_of_isIntegral`).
5. Graded-lex monomial support bound & squarefree trace determinant extraction
   (`exists_sqfree_trace_det_ne_zero`).
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped Matrix ComplexOrder BigOperators
open RystsovSubexponentialMortality

/-! ## Section 1: Cauchy–Binet and Hadamard Inequalities -/

/-- Canonical submatrix extracting columns indexed by a `Finset` `S` of cardinality `N`. -/
def colSubmatrix {N M : ℕ} {R : Type*} (P : Matrix (Fin N) (Fin M) R)
    (S : Finset (Fin M)) (hS : S.card = N) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => P i (S.orderEmbOfFin hS j)

/-- Canonical submatrix extracting rows indexed by a `Finset` `S` of cardinality `N`. -/
def rowSubmatrix {N M : ℕ} {R : Type*} (Q : Matrix (Fin M) (Fin N) R)
    (S : Finset (Fin M)) (hS : S.card = N) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => Q (S.orderEmbOfFin hS i) j

lemma rowSubmatrix_conjTranspose {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℂ)
    (S : Finset (Fin M)) (hS : S.card = N) :
    rowSubmatrix Pᴴ S hS = (colSubmatrix P S hS)ᴴ := by
  ext i j
  simp [rowSubmatrix, colSubmatrix, Matrix.conjTranspose_apply]

/-- Subtype-indexed **Cauchy–Binet formula** for `P : M_{N × M}(R)` and `Q : M_{M × N}(R)`. -/
theorem det_mul_eq_sum_subtype {N M : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin N) (Fin M) R) (Q : Matrix (Fin M) (Fin N) R) :
    (P * Q).det =
      ∑ S : {S : Finset (Fin M) // S.card = N},
        (colSubmatrix P S.1 S.2).det * (rowSubmatrix Q S.1 S.2).det := by
  classical
  rw [Matrix.det_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin N),
      ∏ i : Fin N, (P * Q) (σ i) i =
        ∑ f : Fin N → Fin M, (∏ i : Fin N, P (σ i) (f i)) * (∏ i : Fin N, Q (f i) i) := by
    intro σ
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_mul_distrib]
  simp_rw [hexpand, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin N → Fin M,
      (∑ σ : Equiv.Perm (Fin N),
          Equiv.Perm.sign σ • ((∏ i, P (σ i) (f i)) * (∏ i, Q (f i) i))) =
        (Matrix.of fun i j => P i (f j)).det * (∏ i, Q (f i) i) := by
    intro f
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.of_apply]
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun f _ => hinner f]
  -- Restrict to injective `f : Fin N → Fin M`
  rw [← Finset.sum_filter_of_ne (p := fun f : Fin N → Fin M => Function.Injective f)]
  · -- Group injective `f` by its image `S = Finset.univ.image f` of cardinality `N`
    let Φ : (Σ S : {S : Finset (Fin M) // S.card = N}, Equiv.Perm (Fin N)) → (Fin N → Fin M) :=
      fun ⟨S, τ⟩ i => S.1.orderEmbOfFin S.2 (τ i)
    have hΦ_mem : ∀ p, Φ p ∈ Finset.univ.filter (fun f : Fin N → Fin M => Function.Injective f) := by
      rintro ⟨S, τ⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (S.1.orderEmbOfFin S.2).injective.comp τ.injective⟩
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨⟨S₁, hS₁⟩, τ₁⟩ ⟨⟨S₂, hS₂⟩, τ₂⟩ hEq
      have himg : S₁ = S₂ := by
        have h1 : Finset.univ.image (Φ ⟨⟨S₁, hS₁⟩, τ₁⟩) = S₁ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Φ]
          constructor
          · rintro ⟨i, rfl⟩; exact S₁.orderEmbOfFin_mem hS₁ (τ₁ i)
          · intro hx
            have hmem : x ∈ Set.range (S₁.orderEmbOfFin hS₁) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hmem with ⟨j, rfl⟩
            exact ⟨τ₁.symm j, by simp⟩
        have h2 : Finset.univ.image (Φ ⟨⟨S₂, hS₂⟩, τ₂⟩) = S₂ := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Φ]
          constructor
          · rintro ⟨i, rfl⟩; exact S₂.orderEmbOfFin_mem hS₂ (τ₂ i)
          · intro hx
            have hmem : x ∈ Set.range (S₂.orderEmbOfFin hS₂) := by
              rw [Finset.range_orderEmbOfFin]; exact hx
            rcases hmem with ⟨j, rfl⟩
            exact ⟨τ₂.symm j, by simp⟩
        rw [← h1, hEq, h2]
      subst himg
      have hτ : τ₁ = τ₂ :=
        Equiv.ext fun i => (S₁.orderEmbOfFin hS₁).injective (congrFun hEq i)
      subst hτ; rfl
    have hΦ_surj : ∀ f ∈ Finset.univ.filter (fun f : Fin N → Fin M => Function.Injective f),
        ∃ p, Φ p = f := by
      intro f hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
      let S : Finset (Fin M) := Finset.univ.image f
      have hS : S.card = N := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let e : Fin N ≃ S := (Equiv.ofInjective f hinj).trans
        (Equiv.subtypeEquivRight (by intro x; simp [S]))
      let e' : Fin N ≃ S := Equiv.ofBijective (fun j => ⟨S.orderEmbOfFin hS j, S.orderEmbOfFin_mem hS j⟩)
        ⟨fun a b hab => (S.orderEmbOfFin hS).injective (congrArg Subtype.val hab),
         fun ⟨x, hx⟩ => by
           have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
             rw [Finset.range_orderEmbOfFin]; exact hx
           rcases hmem with ⟨j, rfl⟩
           exact ⟨j, rfl⟩⟩
      let τ : Equiv.Perm (Fin N) := e.trans e'.symm
      refine ⟨⟨⟨S, hS⟩, τ⟩, ?_⟩
      funext i
      have h1 : e' (τ i) = e i := by simp [τ]
      exact congrArg Subtype.val h1
    rw [← Finset.sum_nbij (fun p => Φ p) (fun p _ => hΦ_mem p)
      (fun p₁ _ p₂ _ h => hΦ_inj h) (fun f hf => by
        obtain ⟨p, hp⟩ := hΦ_surj f hf
        exact ⟨p, Finset.mem_univ p, hp⟩) (fun _ _ => rfl)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hterm : ∀ τ : Equiv.Perm (Fin N),
        (Matrix.of fun i j => P i (Φ ⟨S, τ⟩ j)).det * (∏ i, Q (Φ ⟨S, τ⟩ i) i) =
          (colSubmatrix P S.1 S.2).det *
            ((Equiv.Perm.sign τ : ℤ) • ∏ i, Q (S.1.orderEmbOfFin S.2 (τ i)) i) := by
      intro τ
      have hsub : (Matrix.of fun i j => P i (Φ ⟨S, τ⟩ j)) =
          (colSubmatrix P S.1 S.2).submatrix id τ := by
        ext i j; rfl
      rw [hsub, Matrix.det_permute']
      simp [Φ, zsmul_eq_mul, mul_assoc, mul_left_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rfl
  · intro f _ hne
    by_contra hnotinj
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨j₁, j₂, hfeq, hjne⟩
    have hdet0 : (Matrix.of fun i j => P i (f j)).det = 0 :=
      Matrix.det_zero_of_column_eq hjne fun i => by simp [hfeq]
    exact hne (by simp [hdet0])

/-- **Cauchy–Binet formula** over `powersetCard.attach`. -/
theorem det_mul_eq_sum_powersetCard {N M : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin N) (Fin M) R) (Q : Matrix (Fin M) (Fin N) R) :
    (P * Q).det =
      ∑ S ∈ ((Finset.univ : Finset (Fin M)).powersetCard N).attach,
        (colSubmatrix P S.1 (Finset.mem_powersetCard.mp S.2).2).det *
        (rowSubmatrix Q S.1 (Finset.mem_powersetCard.mp S.2).2).det := by
  classical
  rw [det_mul_eq_sum_subtype]
  refine Finset.sum_nbij (fun S : {S : Finset (Fin M) // S.card = N} =>
      (⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩ :
        ((Finset.univ : Finset (Fin M)).powersetCard N)))
    (fun _ _ => Finset.mem_attach _ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ((Finset.univ : Finset (Fin M)).powersetCard N) => x.1) h))
    (fun S _ => ⟨⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ => rfl)

/-- Cauchy–Binet for `P * Pᴴ`: `(P * Pᴴ).det.re = ∑_{|S|=N} ‖(colSubmatrix P S).det‖^2`. -/
theorem re_det_mul_conjTranspose {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℂ) :
    (P * Pᴴ).det.re =
      ∑ S : {S : Finset (Fin M) // S.card = N}, ‖(colSubmatrix P S.1 S.2).det‖ ^ 2 := by
  have h := det_mul_eq_sum_subtype P Pᴴ
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [rowSubmatrix_conjTranspose, Matrix.det_conjTranspose]
  have hz : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hz _

/-- Cauchy–Binet + Cauchy–Schwarz: `‖(P * Q).det‖^2 ≤ (P * Pᴴ).det.re * (Qᴴ * Q).det.re`. -/
theorem norm_det_mul_sq_le {N M : ℕ}
    (P : Matrix (Fin N) (Fin M) ℂ) (Q : Matrix (Fin M) (Fin N) ℂ) :
    ‖(P * Q).det‖ ^ 2 ≤ (P * Pᴴ).det.re * (Qᴴ * Q).det.re := by
  rw [det_mul_eq_sum_subtype P Q, re_det_mul_conjTranspose P]
  have hQ : (Qᴴ * Q).det.re =
      ∑ S : {S : Finset (Fin M) // S.card = N}, ‖(rowSubmatrix Q S.1 S.2).det‖ ^ 2 := by
    have h1 := re_det_mul_conjTranspose Qᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h2 : colSubmatrix Qᴴ S.1 S.2 = (rowSubmatrix Q S.1 S.2)ᴴ := by
      ext i j; simp [colSubmatrix, rowSubmatrix, Matrix.conjTranspose_apply]
    rw [h2, Matrix.det_conjTranspose, RCLike.star_def, Complex.norm_conj]
  rw [hQ]
  let a : {S : Finset (Fin M) // S.card = N} → ℂ := fun S => (colSubmatrix P S.1 S.2).det
  let b : {S : Finset (Fin M) // S.card = N} → ℂ := fun S => (rowSubmatrix Q S.1 S.2).det
  change ‖∑ S, a S * b S‖ ^ 2 ≤ (∑ S, ‖a S‖ ^ 2) * (∑ S, ‖b S‖ ^ 2)
  calc ‖∑ S, a S * b S‖ ^ 2
    _ ≤ (∑ S, ‖a S‖ * ‖b S‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖∑ S, a S * b S‖
          _ ≤ ∑ S, ‖a S * b S‖ := norm_sum_le Finset.univ (fun S => a S * b S)
          _ = ∑ S, ‖a S‖ * ‖b S‖ := by simp_rw [norm_mul]
    _ ≤ (∑ S, ‖a S‖ ^ 2) * (∑ S, ‖b S‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun S => ‖a S‖) (fun S => ‖b S‖)

/-- **Hadamard's inequality** for positive semidefinite complex matrices:
`H.det.re ≤ ∏ i, (H i i).re`. -/
theorem re_det_posSemidef_le_prod_diag {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.PosSemidef) :
    H.det.re ≤ ∏ i : Fin N, (H i i).re := by
  have hdiag_nn : ∀ i : Fin N, 0 ≤ (H i i).re := by
    intro i
    have hv := hH.2 (Finsupp.single i 1)
    simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at hv
    exact (RCLike.nonneg_iff.mp hv).1
  have hdet_nn : 0 ≤ H.det.re := by
    rw [hH.isHermitian.det_eq_prod_eigenvalues]
    have hprod : (∏ i : Fin N, (RCLike.ofReal (hH.isHermitian.eigenvalues i) : ℂ)) =
        ((∏ i : Fin N, hH.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      simp
    rw [hprod, Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ => hH.eigenvalues_nonneg i
  by_cases hzero : ∃ i : Fin N, (H i i).re = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    -- If `H i₀ i₀ = 0` for PSD `H`, then row `i₀` is zero (by Cauchy–Schwarz on `H`), so `H.det = 0`!
    have hrow0 : ∀ j : Fin N, H i₀ j = 0 := by
      intro j
      let U : Matrix (Fin N) (Fin N) ℂ := hH.isHermitian.eigenvectorUnitary
      let lam : Fin N → ℝ := hH.isHermitian.eigenvalues
      have hspec : H = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hH.isHermitian.spectral_theorem
      have hHii : (H i₀ i₀).re = ∑ k : Fin N, lam k * ‖U i₀ k‖ ^ 2 := by
        rw [hspec]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : U i₀ k * (lam k : ℂ) * star (U i₀ k) = (lam k : ℂ) * (U i₀ k * star (U i₀ k)) := by ring
        rw [h1, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hHii] at hi₀
      have hterm0 : ∀ k : Fin N, lam k * ‖U i₀ k‖ ^ 2 = 0 := by
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          mul_nonneg (hH.eigenvalues_nonneg r) (sq_nonneg _))).mp hi₀ k (Finset.mem_univ k)
      rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases mul_eq_zero.mp (hterm0 k) with hl | hu
      · simp [hl]
      · have hu0 : U i₀ k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
        simp [hu0]
    have hdet0 : H.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0
    rw [hdet0, Complex.zero_re]
    exact Finset.prod_nonneg fun i _ => hdiag_nn i
  · push Not at hzero
    have hdiag_pos : ∀ i : Fin N, 0 < (H i i).re := fun i =>
      lt_of_le_of_ne (hdiag_nn i) (Ne.symm (hzero i))
    -- Normalize `G := D⁻¹ * H * D⁻¹` where `D = diag(√(H i i).re)`: `G` is PSD with `G i i = 1`!
    let d_inv : Fin N → ℂ := fun i => ((Real.sqrt (H i i).re)⁻¹ : ℝ)
    let Dinv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal d_inv
    let G : Matrix (Fin N) (Fin N) ℂ := Dinv * H * Dinv
    have hDinv_H : Dinvᴴ = Dinv := by
      ext i j
      by_cases hij : i = j <;> simp [Dinv, d_inv, Matrix.conjTranspose_apply, hij, Ne.symm]
    have hG_psd : G.PosSemidef := by
      have h1 : G = Dinvᴴ * H * Dinv := by rw [hDinv_H]
      rw [h1]
      exact hH.conjTranspose_mul_mul_same Dinv
    have hG_diag : ∀ i : Fin N, (G i i).re = 1 := by
      intro i
      have h1 : G i i = ((Real.sqrt (H i i).re)⁻¹ : ℂ) * H i i * ((Real.sqrt (H i i).re)⁻¹ : ℂ) := by
        simp [G, Dinv, d_inv, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [h1]
      have hre : (((Real.sqrt (H i i).re)⁻¹ : ℂ) * H i i * ((Real.sqrt (H i i).re)⁻¹ : ℂ)).re =
          (Real.sqrt (H i i).re)⁻¹ * (H i i).re * (Real.sqrt (H i i).re)⁻¹ := by
        have : ((Real.sqrt (H i i).re)⁻¹ : ℂ) * H i i * ((Real.sqrt (H i i).re)⁻¹ : ℂ) =
            (((Real.sqrt (H i i).re)⁻¹ * (Real.sqrt (H i i).re)⁻¹ : ℝ) : ℂ) * H i i := by
          push_cast; ring
        rw [this, Complex.re_ofReal_mul]; ring
      rw [hre]
      have hsq : Real.sqrt (H i i).re ≠ 0 := (Real.sqrt_pos.mpr (hdiag_pos i)).ne'
      have : (Real.sqrt (H i i).re)⁻¹ * (H i i).re * (Real.sqrt (H i i).re)⁻¹ =
          (H i i).re / (Real.sqrt (H i i).re) ^ 2 := by field_simp [hsq]
      rw [this, Real.sq_sqrt (hdiag_nn i), div_self (hdiag_pos i).ne']
    -- AM–GM via `x ≤ exp(x - 1)` on eigenvalues of `G`: `G.det.re ≤ 1`!
    have hG_det_le : G.det.re ≤ 1 := by
      let lam := hG_psd.isHermitian.eigenvalues
      have hdet : G.det.re = ∏ i : Fin N, lam i := by
        rw [hG_psd.isHermitian.det_eq_prod_eigenvalues]
        have hprod : (∏ i : Fin N, (RCLike.ofReal (hG_psd.isHermitian.eigenvalues i) : ℂ)) =
            ((∏ i : Fin N, lam i : ℝ) : ℂ) := by
          simp [lam]
        rw [hprod, Complex.ofReal_re]
      have htr : ∑ i : Fin N, lam i = (N : ℝ) := by
        have h1 := hG_psd.isHermitian.trace_eq_sum_eigenvalues
        have hre := congrArg Complex.re h1
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum, hG_diag, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hre
        exact hre.symm
      rw [hdet]
      calc ∏ i : Fin N, lam i
        _ ≤ ∏ i : Fin N, Real.exp (lam i - 1) := by
            refine Finset.prod_le_prod₀ (fun i _ => hG_psd.eigenvalues_nonneg i) fun i _ => ?_
            linarith [Real.add_one_le_exp (lam i - 1)]
        _ = Real.exp (∑ i : Fin N, (lam i - 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp 0 := by
            congr 1
            rw [Finset.sum_sub_distrib, htr]
            simp
        _ = 1 := Real.exp_zero
    -- Convert `G.det.re ≤ 1` back to `H.det.re ≤ ∏ i, (H i i).re`!
    have hG_det_eq : G.det.re = H.det.re / ∏ i : Fin N, (H i i).re := by
      have h1 : G.det = Dinv.det * H.det * Dinv.det := by
        simp [G, Matrix.det_mul]
      have hDdet : Dinv.det = ((∏ i : Fin N, (Real.sqrt (H i i).re)⁻¹ : ℝ) : ℂ) := by
        simp [Dinv, d_inv, Matrix.det_diagonal]
      rw [h1, hDdet]
      have h2 : ((∏ i : Fin N, (Real.sqrt (H i i).re)⁻¹ : ℝ) : ℂ) * H.det *
          ((∏ i : Fin N, (Real.sqrt (H i i).re)⁻¹ : ℝ) : ℂ) =
          ((((∏ i : Fin N, (Real.sqrt (H i i).re)⁻¹) ^ 2 : ℝ)) : ℂ) * H.det := by
        push_cast; ring
      rw [h2, Complex.re_ofReal_mul]
      have hsq_prod : (∏ i : Fin N, (Real.sqrt (H i i).re)⁻¹) ^ 2 = (∏ i : Fin N, (H i i).re)⁻¹ := by
        rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [inv_pow, Real.sq_sqrt (hdiag_nn i)]
      rw [hsq_prod, inv_mul_eq_div]
    rw [hG_det_eq, div_le_one (Finset.prod_pos fun i _ => hdiag_pos i)] at hG_det_le
    exact hG_det_le

/-! ## Section 2: Monomial / Squarefree Indexing, `R_norm`, and Combinatorial Weight Bound -/

/-- Degree-`q` monomial exponents in `t` variables. -/
abbrev MonIdx (t q : ℕ) := {α : Fin t → ℕ // ∑ i : Fin t, α i = q}

/-- Degree-`q` squarefree subsets of `Fin t`. -/
abbrev SqFreeIdx (t q : ℕ) := {I : Finset (Fin t) // I.card = q}

noncomputable instance instFintypeMonIdx (t q : ℕ) : Fintype (MonIdx t q) := by
  classical
  let box : Finset (Fin t → ℕ) := Fintype.piFinset fun _ : Fin t => Finset.range (q + 1)
  refine Fintype.subtype (box.filter fun α => ∑ i : Fin t, α i = q) ?_
  intro α
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, box]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : α i ≤ ∑ j : Fin t, α j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hsum] at hle
    omega

/-- Fiber-count vector of a function `f : I → Fin t`. -/
def fiberCounts {t q : ℕ} {I : SqFreeIdx t q} (f : I.1 → Fin t) : MonIdx t q :=
  ⟨fun k => (Finset.univ.filter fun i : I.1 => f i = k).card, by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset I.1))
      (t := (Finset.univ : Finset (Fin t))) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_coe, I.2] using hpart.symm⟩

/-- Factorial product `∏_k (α k)!`. -/
def monFact {t q : ℕ} (α : MonIdx t q) : ℕ :=
  ∏ k : Fin t, (α.1 k).factorial

lemma monFact_pos {t q : ℕ} (α : MonIdx t q) : 0 < monFact α :=
  Finset.prod_pos fun k _ => Nat.factorial_pos (α.1 k)

lemma monFact_dvd_factorial {t q : ℕ} (α : MonIdx t q) : monFact α ∣ q.factorial := by
  have hgen : ∀ (s : Finset (Fin t)), (∏ k ∈ s, (α.1 k).factorial) ∣ (∑ k ∈ s, α.1 k).factorial := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (mul_dvd_mul_left _ ih).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add (α.1 a) (∑ k ∈ s, α.1 k))
  simpa [monFact, α.2] using hgen Finset.univ

/-- Unnormalized expansion coefficient `R_coeff U I α = ∑_{f : I → Fin t, counts f = α} ∏_{i ∈ I} U i (f i)`. -/
def R_coeff {t q : ℕ} (U : Matrix (Fin t) (Fin t) ℂ) (I : SqFreeIdx t q) (α : MonIdx t q) : ℂ :=
  ∑ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
    ∏ i : I.1, U i.1 (f i)

/-- Normalized expansion matrix `R_norm U I α = √(∏_k (α k)!) · R_coeff U I α`. -/
noncomputable def R_norm {t q : ℕ} (U : Matrix (Fin t) (Fin t) ℂ)
    (I : SqFreeIdx t q) (α : MonIdx t q) : ℂ :=
  ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) * R_coeff U I α

/-- For any two functions `f : I → Fin t` and `g : J → Fin t` with identical fiber counts `α`,
the number of bijections `π : I ≃ J` satisfying `g ∘ π = f` equals `∏_k (α k)!`. -/
private lemma card_bijections_preserving_fibers {t q : ℕ} {I J : SqFreeIdx t q}
    (f : I.1 → Fin t) (g : J.1 → Fin t) (α : MonIdx t q)
    (hf : fiberCounts f = α) (hg : fiberCounts g = α) :
    (Finset.univ.filter fun π : I.1 ≃ J.1 => ∀ i : I.1, g (π i) = f i).card = monFact α := by
  classical
  -- Map `π` to its family of fiber bijections `k ↦ (f⁻¹(k) ≃ g⁻¹(k))`!
  let Ff : Fin t → Type := fun k => {i : I.1 // f i = k}
  let Fg : Fin t → Type := fun k => {j : J.1 // g j = k}
  let S_bij := {π : I.1 ≃ J.1 // ∀ i : I.1, g (π i) = f i}
  let toFib : S_bij → (∀ k : Fin t, Ff k ≃ Fg k) := fun π k =>
    { toFun := fun i => ⟨π.1 i.1, by rw [π.2 i.1, i.2]⟩
      invFun := fun j => ⟨π.1.symm j.1, by
        have h := π.2 (π.1.symm j.1)
        simp only [Equiv.apply_symm_apply] at h
        rw [← h, j.2]⟩
      left_inv := fun i => Subtype.ext (π.1.symm_apply_apply i.1)
      right_inv := fun j => Subtype.ext (π.1.apply_symm_apply j.1) }
  let fromFib : (∀ k : Fin t, Ff k ≃ Fg k) → S_bij := fun ψ =>
    ⟨{ toFun := fun i => (ψ (f i) ⟨i, rfl⟩).1
       invFun := fun j => ((ψ (g j)).symm ⟨j, rfl⟩).1
       left_inv := fun i => by
         have hg1 : g (ψ (f i) ⟨i, rfl⟩).1 = f i := (ψ (f i) ⟨i, rfl⟩).2
         have h2 : ∀ (k : Fin t) (y : Fg k),
             y.1 = (ψ (f i) ⟨i, rfl⟩).1 → k = f i → ((ψ k).symm y).1 = i := by
           rintro _ y hy rfl
           have hy' : y = ψ (f i) ⟨i, rfl⟩ := Subtype.ext hy
           rw [hy', Equiv.symm_apply_apply]
         exact h2 (g (ψ (f i) ⟨i, rfl⟩).1) ⟨_, rfl⟩ rfl hg1
       right_inv := fun j => by
         have hf1 : f ((ψ (g j)).symm ⟨j, rfl⟩).1 = g j := ((ψ (g j)).symm ⟨j, rfl⟩).2
         have h2 : ∀ (k : Fin t) (x : Ff k),
             x.1 = ((ψ (g j)).symm ⟨j, rfl⟩).1 → k = g j → (ψ k x).1 = j := by
           rintro _ x hx rfl
           have hx' : x = (ψ (g j)).symm ⟨j, rfl⟩ := Subtype.ext hx
           rw [hx', Equiv.apply_symm_apply]
         exact h2 (f ((ψ (g j)).symm ⟨j, rfl⟩).1) ⟨_, rfl⟩ rfl hf1 },
     fun i => (ψ (f i) ⟨i, rfl⟩).2⟩
  have hbij : S_bij ≃ (∀ k : Fin t, Ff k ≃ Fg k) :=
    { toFun := toFib
      invFun := fromFib
      left_inv := fun π => by
        apply Subtype.ext; ext i; rfl
      right_inv := fun ψ => by
        funext k; ext ⟨i, hi⟩
        dsimp only [toFib, fromFib, Equiv.coe_fn_mk]
        subst hi; rfl }
  have hcard_eq : (Finset.univ.filter fun π : I.1 ≃ J.1 => ∀ i : I.1, g (π i) = f i).card =
      Fintype.card S_bij := by
    rw [Fintype.card_subtype]
  rw [hcard_eq, Fintype.card_congr hbij, Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcf : Fintype.card (Ff k) = α.1 k := by
    rw [Fintype.card_subtype]
    have := congrFun (congrArg Subtype.val hf) k
    simpa [fiberCounts] using this
  have hcg : Fintype.card (Fg k) = α.1 k := by
    rw [Fintype.card_subtype]
    have := congrFun (congrArg Subtype.val hg) k
    simpa [fiberCounts] using this
  have heq : Ff k ≃ Fg k := Fintype.equivOfCardEq (hcf.trans hcg.symm)
  have hcongr : (Ff k ≃ Fg k) ≃ Equiv.Perm (Ff k) :=
    { toFun := fun e => e.trans heq.symm
      invFun := fun p => p.trans heq
      left_inv := fun e => by ext x; simp
      right_inv := fun p => by ext x; simp }
  rw [Fintype.card_congr hcongr, Fintype.card_perm, hcf]

/-- **Isometry identity**: when `U` is unitary (`U * Uᴴ = 1`), `R_norm U * (R_norm U)ᴴ = 1`. -/
theorem R_norm_mul_conjTranspose_eq_one {t q : ℕ} (U : Matrix (Fin t) (Fin t) ℂ)
    (hU : U * Uᴴ = 1) :
    Matrix.of (R_norm (q := q) U) * (Matrix.of (R_norm (q := q) U))ᴴ = 1 := by
  classical
  ext I J
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have hstep1 : ∀ α : MonIdx t q,
      R_norm U I α * star (R_norm U J α) =
        ((monFact α : ℕ) : ℂ) * (R_coeff U I α * star (R_coeff U J α)) := by
    intro α
    unfold R_norm
    have hsq : ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) * star ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) =
        ((monFact α : ℕ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [star_mul]
    calc ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) * R_coeff U I α *
            (star (R_coeff U J α) * star ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ))
      _ = (((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) * star ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ)) *
            (R_coeff U I α * star (R_coeff U J α)) := by ring
      _ = ((monFact α : ℕ) : ℂ) * (R_coeff U I α * star (R_coeff U J α)) := by rw [hsq]
  simp_rw [hstep1]
  have hstep2 : ∀ α : MonIdx t q,
      ((monFact α : ℕ) : ℂ) * (R_coeff U I α * star (R_coeff U J α)) =
        ∑ π : I.1 ≃ J.1,
          ∑ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
            ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) := by
    intro α
    unfold R_coeff
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    have hinner : ∀ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
        ((monFact α : ℕ) : ℂ) *
          ∑ g ∈ Finset.univ.filter (fun g : J.1 → Fin t => fiberCounts g = α),
            (∏ i : I.1, U i.1 (f i)) * star (∏ j : J.1, U j.1 (g j)) =
          ∑ π : I.1 ≃ J.1,
            ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) := by
      intro f hf
      have hfα : fiberCounts f = α := (Finset.mem_filter.mp hf).2
      rw [Finset.mul_sum]
      have hterm : ∀ g ∈ Finset.univ.filter (fun g : J.1 → Fin t => fiberCounts g = α),
          ((monFact α : ℕ) : ℂ) * ((∏ i : I.1, U i.1 (f i)) * star (∏ j : J.1, U j.1 (g j))) =
            ∑ π ∈ Finset.univ.filter (fun π : I.1 ≃ J.1 => ∀ i : I.1, g (π i) = f i),
              ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) := by
        intro g hg
        have hgα : fiberCounts g = α := (Finset.mem_filter.mp hg).2
        have hconst : ∀ π ∈ Finset.univ.filter (fun π : I.1 ≃ J.1 => ∀ i : I.1, g (π i) = f i),
            ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) =
              (∏ i : I.1, U i.1 (f i)) * star (∏ j : J.1, U j.1 (g j)) := by
          intro π hπ
          have hπeq := (Finset.mem_filter.mp hπ).2
          rw [Finset.prod_mul_distrib, star_prod]
          congr 1
          rw [← Equiv.prod_comp π (fun j : J.1 => star (U j.1 (g j)))]
          refine Finset.prod_congr rfl fun i _ => by rw [hπeq i]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
          card_bijections_preserving_fibers f g α hfα hgα]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [Finset.sum_filter]
      have hite : ∀ g : J.1 → Fin t,
          (if fiberCounts g = α then ∑ π : I.1 ≃ J.1,
              if ∀ i : I.1, g (π i) = f i then ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) else 0
            else 0) =
          ∑ π : I.1 ≃ J.1,
            if fiberCounts g = α ∧ ∀ i : I.1, g (π i) = f i then
              ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) else 0 := fun g => by
        by_cases h1 : fiberCounts g = α <;> simp [h1]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hg0_fc : fiberCounts (fun j : J.1 => f (π.symm j)) = α := by
        apply Subtype.ext; funext k
        rw [← hfα]
        change (Finset.univ.filter fun j : J.1 => f (π.symm j) = k).card =
          (Finset.univ.filter fun i : I.1 => f i = k).card
        refine Finset.card_nbij (fun j => π.symm j)
          (fun j hj => by simpa using hj)
          (fun a _ b _ h => π.symm.injective h)
          (fun i hi => ⟨π i, by simpa using hi, by simp⟩)
      rw [Finset.sum_eq_single (fun j : J.1 => f (π.symm j))]
      · simp [hg0_fc]
      · intro g _ hne
        split_ifs with h1
        · exfalso; apply hne; funext j; simpa using h1.2 (π.symm j)
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  have hsum_alpha : ∀ π : I.1 ≃ J.1,
      ∑ α : MonIdx t q,
        ∑ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
          ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) =
        ∑ f : I.1 → Fin t, ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i))) := by
    intro π
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  simp_rw [hsum_alpha]
  have hprod_sum : ∀ π : I.1 ≃ J.1,
      (∑ f : I.1 → Fin t, ∏ i : I.1, (U i.1 (f i) * star (U (π i).1 (f i)))) =
        if ∀ i : I.1, i.1 = (π i).1 then 1 else 0 := by
    intro π
    let g : I.1 → Fin t → ℂ := fun i k => U i.1 k * star (U (π i).1 k)
    change (∑ f : I.1 → Fin t, ∏ i : I.1, g i (f i)) = _
    rw [← Fintype.prod_sum]
    have hrow : ∀ i : I.1, (∑ k : Fin t, g i k) =
        if i.1 = (π i).1 then 1 else 0 := by
      intro i
      have h := congrFun (congrFun hU i.1) (π i).1
      simpa [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    simp_rw [hrow]
    by_cases hall : ∀ i : I.1, i.1 = (π i).1
    · simp [hall]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hprod_sum]
  by_cases hIJ : I = J
  · subst hIJ
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single (Equiv.refl I.1)]
    · simp
    · intro π _ hne
      rw [ite_eq_right]
      intro hall
      exact hne (Equiv.ext fun i => Subtype.ext (hall i).symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hIJ]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [ite_eq_right]
    intro hall
    apply hIJ
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have h := hall ⟨x, hx⟩
      dsimp only at h
      rw [h]
      exact (π ⟨x, hx⟩).2
    · intro hx
      have h := hall (π.symm ⟨x, hx⟩)
      have hx' : (π (π.symm ⟨x, hx⟩)).1 = x := by simp
      rw [hx'] at h
      rw [← h]
      exact (π.symm ⟨x, hx⟩).2

/-- **Combinatorial directional-derivative factorization** for `R_coeff`:
for `i₀ : Fin t`, `j ≤ q`, and `α : MonIdx t q` with `j ≤ α.1 i₀`,
`((α.1 i₀).choose j) * R_coeff U I α = ∑_{K : |K| = q - j} M_{i₀, j}(I, K) * R_coeff U K (α - j e_{i₀})`. -/
private lemma choose_mul_R_coeff_eq {t q : ℕ} (U : Matrix (Fin t) (Fin t) ℂ)
    (i₀ : Fin t) (j : ℕ) (hj : j ≤ q) (I : SqFreeIdx t q) (α : MonIdx t q)
    (hαj : j ≤ α.1 i₀) :
    (((α.1 i₀).choose j : ℕ) : ℂ) * R_coeff U I α =
      ∑ K : SqFreeIdx t (q - j),
        (if K.1 ⊆ I.1 then ∏ r ∈ I.1 \ K.1, U r i₀ else 0) *
          R_coeff U K ⟨Function.update α.1 i₀ (α.1 i₀ - j), by
            have := α.2
            have hupd : ∑ k : Fin t, Function.update α.1 i₀ (α.1 i₀ - j) k + j = ∑ k : Fin t, α.1 k := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                  ← Finset.add_sum_erase _ α.1 (Finset.mem_univ i₀)]
              simp only [Function.update_self]
              have her : ∑ k ∈ Finset.univ.erase i₀, Function.update α.1 i₀ (α.1 i₀ - j) k =
                  ∑ k ∈ Finset.univ.erase i₀, α.1 k :=
                Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
              rw [her]; omega
            omega⟩ := by
  classical
  let β : MonIdx t (q - j) := ⟨Function.update α.1 i₀ (α.1 i₀ - j), by
    have := α.2
    have hupd : ∑ k : Fin t, Function.update α.1 i₀ (α.1 i₀ - j) k + j = ∑ k : Fin t, α.1 k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ α.1 (Finset.mem_univ i₀)]
      simp only [Function.update_self]
      have her : ∑ k ∈ Finset.univ.erase i₀, Function.update α.1 i₀ (α.1 i₀ - j) k =
          ∑ k ∈ Finset.univ.erase i₀, α.1 k :=
        Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [her]; omega
    omega⟩
  change (((α.1 i₀).choose j : ℕ) : ℂ) * R_coeff U I α =
    ∑ K : SqFreeIdx t (q - j), (if K.1 ⊆ I.1 then ∏ r ∈ I.1 \ K.1, U r i₀ else 0) * R_coeff U K β
  -- Both sides equal the sum over pairs `(K ⊆ I with |K| = q - j, f : I → Fin t with counts f = α and f = i₀ on I \ K)`!
  unfold R_coeff
  rw [Finset.mul_sum]
  -- Expand LHS: for each `f` with `fiberCounts f = α`, `choose (α i₀) j` counts subsets `K ⊆ I` of size `q - j` such that `∀ r ∈ I \ K, f r = i₀`!
  have hlhs : ∀ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
      (((α.1 i₀).choose j : ℕ) : ℂ) * (∏ i : I.1, U i.1 (f i)) =
        ∑ K ∈ Finset.univ.filter (fun K : SqFreeIdx t (q - j) =>
            K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀),
          ∏ i : I.1, U i.1 (f i) := by
    intro f hf
    have hfα : fiberCounts f = α := (Finset.mem_filter.mp hf).2
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Biject `{K : SqFreeIdx t (q - j) | K ⊆ I ∧ I \ K ⊆ f⁻¹(i₀)}` with `(f⁻¹(i₀)).powersetCard j`!
    let fib : Finset (Fin t) := (Finset.univ.filter fun r : I.1 => f r = i₀).map ⟨Subtype.val, Subtype.val_injective⟩
    have hfib_card : fib.card = α.1 i₀ := by
      rw [Finset.card_map]
      have := congrFun (congrArg Subtype.val hfα) i₀
      simpa [fiberCounts] using this
    have hcard_eq : (Finset.univ.filter (fun K : SqFreeIdx t (q - j) =>
        K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀)).card = (fib.powersetCard j).card := by
      refine Finset.card_nbij (fun K => I.1 \ K.1) ?_ ?_ ?_
      · intro K hK
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hK)).2 with ⟨hKI, hfi⟩
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxK⟩
          simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨⟨x, hxI⟩, hfi ⟨x, hxI⟩ hxK, rfl⟩
        · rw [Finset.card_sdiff_of_subset hKI, I.2, K.2]; omega
      · intro K₁ hK₁ K₂ hK₂ hEq
        have h1 : K₁.1 ⊆ I.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hK₁)).2.1
        have h2 : K₂.1 ⊆ I.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hK₂)).2.1
        apply Subtype.ext
        have : I.1 \ (I.1 \ K₁.1) = I.1 \ (I.1 \ K₂.1) := congrArg (I.1 \ ·) hEq
        rwa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] at this
      · intro S hS
        rcases Finset.mem_powersetCard.mp (Finset.mem_coe.mp hS) with ⟨hSfib, hScard⟩
        have hSI : S ⊆ I.1 := fun x hx => by
          have := hSfib hx
          simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk] at this
          rcases this with ⟨r, _, rfl⟩
          exact r.2
        have hcardK : (I.1 \ S).card = q - j := by
          rw [Finset.card_sdiff_of_subset hSI, I.2, hScard]
        refine ⟨⟨I.1 \ S, hcardK⟩, ?_, Finset.sdiff_sdiff_eq_self hSI⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.sdiff_subset, fun r hr => ?_⟩
        have hrS : r.1 ∈ S := by
          by_contra hnot
          exact hr (Finset.mem_sdiff.mpr ⟨r.2, hnot⟩)
        have hmem := hSfib hrS
        simp only [fib, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hmem
        rcases hmem with ⟨r', hr', heq⟩
        have : r' = r := Subtype.ext heq
        subst this; exact hr'
    rw [hcard_eq, Finset.card_powersetCard, hfib_card]
  rw [Finset.sum_congr rfl hlhs]
  -- Swap sums between `f` and `K`!
  have hswap :
      (∑ f ∈ Finset.univ.filter (fun f : I.1 → Fin t => fiberCounts f = α),
        ∑ K ∈ Finset.univ.filter (fun K : SqFreeIdx t (q - j) =>
          K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀),
          ∏ i : I.1, U i.1 (f i)) =
      ∑ K : SqFreeIdx t (q - j),
        ∑ f ∈ Finset.univ.filter (fun f : I.1 → Fin t =>
          fiberCounts f = α ∧ K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀),
          ∏ i : I.1, U i.1 (f i) := by
    simp_rw [Finset.sum_filter]
    have hite : ∀ f : I.1 → Fin t,
        (if fiberCounts f = α then ∑ K : SqFreeIdx t (q - j),
            if K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀ then ∏ i : I.1, U i.1 (f i) else 0
          else 0) =
        ∑ K : SqFreeIdx t (q - j),
          if fiberCounts f = α ∧ K.1 ⊆ I.1 ∧ ∀ r : I.1, r.1 ∉ K.1 → f r = i₀ then
            ∏ i : I.1, U i.1 (f i) else 0 := fun f => by
      by_cases h1 : fiberCounts f = α <;> simp [h1]
    simp_rw [hite]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hKI : K.1 ⊆ I.1
  · rw [ite_eq_left hKI, Finset.mul_sum]
    -- Biject `f : I → Fin t` (with `f = i₀` on `I \ K` and `counts f = α`) with `g : K → Fin t` (`counts g = β`)!
    refine Finset.sum_nbij (fun f => fun x : K.1 => f ⟨x.1, hKI x.2⟩) ?_ ?_ ?_ ?_
    · intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hfα, _, hfi⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Subtype.ext; funext k
      have hpart : (Finset.univ.filter fun r : I.1 => f r = k).card =
          (Finset.univ.filter fun x : K.1 => f ⟨x.1, hKI x.2⟩ = k).card +
          (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k).card := by
        have h1 : (Finset.univ.filter fun r : I.1 => f r = k) =
            (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1 ∧ f r = k) ∪
            (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hdisj : Disjoint (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1 ∧ f r = k)
            (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h2.1 h1.1
        rw [h1, Finset.card_union_of_disjoint hdisj]
        congr 1
        symm
        refine Finset.card_nbij (fun x : K.1 => (⟨x.1, hKI x.2⟩ : I.1)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, x.2, hx.2⟩
        · intro a _ b _ h; exact Subtype.ext (congrArg (fun x : I.1 => x.1) h)
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter] at hr
          exact ⟨⟨r.1, hr.2.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2⟩), rfl⟩
      have hαk : (Finset.univ.filter fun r : I.1 => f r = k).card = α.1 k := by
        have := congrFun (congrArg Subtype.val hfα) k
        simpa [fiberCounts] using this
      have hrest : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k).card =
          if k = i₀ then j else 0 := by
        by_cases hk : k = i₀
        · subst hk; rw [ite_eq_left rfl]
          have hset : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) =
              (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, hfi r h⟩⟩
          rw [hset]
          have hcard_sdiff : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1).card = (I.1 \ K.1).card := by
            refine Finset.card_nbij (fun r : I.1 => r.1) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨r.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩)
            · intro a _ b _ h; exact Subtype.ext h
            · intro x hx
              rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hx) with ⟨hxI, hxK⟩
              exact ⟨⟨x, hxI⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩), rfl⟩
          rw [hcard_sdiff, Finset.card_sdiff_of_subset hKI, I.2, K.2]; omega
        · rw [ite_eq_right hk]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ h => ?_)
          exact hk (h.2.symm.trans (hfi r h.1))
      change (Finset.univ.filter fun x : K.1 => f ⟨x.1, hKI x.2⟩ = k).card =
        Function.update α.1 i₀ (α.1 i₀ - j) k
      rw [hαk, hrest] at hpart
      by_cases hk : k = i₀
      · subst hk; simp only [↓reduceIte, Function.update_self] at hpart ⊢; omega
      · simp only [hk, ↓reduceIte, add_zero, Function.update_of_ne hk] at hpart ⊢; omega
    · intro f₁ hf₁ f₂ hf₂ hEq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2.2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2.2.2
      funext r
      by_cases hr : r.1 ∈ K.1
      · exact congrFun hEq ⟨r.1, hr⟩
      · rw [h1 r hr, h2 r hr]
    · intro g hg
      have hgβ : fiberCounts g = β := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      let f : I.1 → Fin t := fun r => if hr : r.1 ∈ K.1 then g ⟨r.1, hr⟩ else i₀
      refine ⟨f, ?_, by funext x; simp [f, x.2]⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hKI, fun r hr => by simp [f, hr]⟩
      apply Subtype.ext; funext k
      have hpart : (Finset.univ.filter fun r : I.1 => f r = k).card =
          (Finset.univ.filter fun x : K.1 => g x = k).card +
          (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k).card := by
        have h1 : (Finset.univ.filter fun r : I.1 => f r = k) =
            (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1 ∧ f r = k) ∪
            (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) := by
          ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        have hdisj : Disjoint (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1 ∧ f r = k)
            (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h2.1 h1.1
        rw [h1, Finset.card_union_of_disjoint hdisj]
        congr 1
        symm
        refine Finset.card_nbij (fun x : K.1 => (⟨x.1, hKI x.2⟩ : I.1)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, x.2, by simpa [f, x.2] using hx.2⟩
        · intro a _ b _ h; exact Subtype.ext (congrArg (fun x : I.1 => x.1) h)
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter] at hr
          refine ⟨⟨r.1, hr.2.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
          simpa [f, hr.2.1] using hr.2.2
      have hβk : (Finset.univ.filter fun x : K.1 => g x = k).card = β.1 k := by
        have := congrFun (congrArg Subtype.val hgβ) k
        simpa [fiberCounts] using this
      have hrest : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k).card =
          if k = i₀ then j else 0 := by
        by_cases hk : k = i₀
        · subst hk; rw [ite_eq_left rfl]
          have hset : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1 ∧ f r = k) =
              (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.1, fun h => ⟨h, by simp [f, h]⟩⟩
          rw [hset]
          have hcard_sdiff : (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1).card = (I.1 \ K.1).card := by
            refine Finset.card_nbij (fun r : I.1 => r.1) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨r.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩)
            · intro a _ b _ h; exact Subtype.ext h
            · intro x hx
              rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hx) with ⟨hxI, hxK⟩
              exact ⟨⟨x, hxI⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩), rfl⟩
          rw [hcard_sdiff, Finset.card_sdiff_of_subset hKI, I.2, K.2]; omega
        · rw [ite_eq_right hk]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun r _ h => ?_)
          have : f r = i₀ := by simp [f, h.1]
          exact hk (h.2.symm.trans this)
      change (Finset.univ.filter fun r : I.1 => f r = k).card = α.1 k
      rw [hpart, hβk, hrest]
      by_cases hk : k = i₀
      · subst hk; simp only [β, Function.update_self, ↓reduceIte]; omega
      · simp only [β, Function.update_of_ne hk, hk, ↓reduceIte, add_zero]
    · intro f hf
      have hfi := (Finset.mem_filter.mp hf).2.2.2
      have hsplit : (Finset.univ : Finset I.1) =
          (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1) ∪
          (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1) := by
        ext r; simp; tauto
      have hdisj : Disjoint (Finset.univ.filter fun r : I.1 => r.1 ∉ K.1)
          (Finset.univ.filter fun r : I.1 => r.1 ∈ K.1) := by
        rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h1 h2
      rw [hsplit, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_nbij (fun r : I.1 => r.1) ?_ ?_ ?_ ?_
        · intro r hr; exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨r.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩)
        · intro a _ b _ h; exact Subtype.ext h
        · intro x hx
          rcases Finset.mem_sdiff.mp (Finset.mem_coe.mp hx) with ⟨hxI, hxK⟩
          exact ⟨⟨x, hxI⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩), rfl⟩
        · intro r hr; rw [hfi r (Finset.mem_filter.mp hr).2]
      · symm
        refine Finset.prod_nbij (fun x : K.1 => (⟨x.1, hKI x.2⟩ : I.1)) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        · intro a _ b _ h; exact Subtype.ext (congrArg (fun x : I.1 => x.1) h)
        · intro r hr; exact ⟨⟨r.1, (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro x _; rfl
  · rw [ite_eq_right hKI, zero_mul]
    refine Finset.sum_eq_zero fun f hf => ?_
    exact absurd (Finset.mem_filter.mp hf).2.2.1 hKI

/-- **Weight bound for independent columns of `R_norm`**:
if `S : Finset (MonIdx t q)` indexes linearly independent columns of `R_norm U` (in particular,
if `|S| = t.choose q` and the square submatrix `(R_norm U)_S` has nonzero determinant), then
for every `i₀ : Fin t` and `j ≤ q`, at most `t.choose (q - j)` elements `α ∈ S` have `α i₀ ≥ j`. -/
private lemma card_filter_coord_ge_le_choose {t q : ℕ} (U : Matrix (Fin t) (Fin t) ℂ)
    (S : Finset (MonIdx t q))
    (hlin : LinearIndependent ℂ (fun α : S => fun I : SqFreeIdx t q => R_norm U I α.1))
    (i₀ : Fin t) (j : ℕ) (hj : j ≤ q) :
    (S.filter fun α => j ≤ α.1 i₀).card ≤ t.choose (q - j) := by
  classical
  let Sj : Finset (MonIdx t q) := S.filter fun α => j ≤ α.1 i₀
  -- Define `M : SqFreeIdx t (q - j) → (SqFreeIdx t q → ℂ)` by columns `I ↦ if K ⊆ I then ∏_{r ∈ I \ K} U r i₀ else 0`
  let colM : SqFreeIdx t (q - j) → (SqFreeIdx t q → ℂ) :=
    fun K I => if K.1 ⊆ I.1 then ∏ r ∈ I.1 \ K.1, U r i₀ else 0
  let W : Submodule ℂ (SqFreeIdx t q → ℂ) := Submodule.span ℂ (Set.range colM)
  -- Show every column `R_norm U · α` for `α ∈ Sj` lies in `W`!
  have hmemW : ∀ α : Sj, (fun I : SqFreeIdx t q => R_norm U I α.1) ∈ W := by
    intro α
    have hαj : j ≤ α.1.1 i₀ := (Finset.mem_filter.mp α.2).2
    have hch_pos : 0 < (α.1.1 i₀).choose j := Nat.choose_pos hαj
    have hch_ne : ((((α.1.1 i₀).choose j : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
    let β : MonIdx t (q - j) := ⟨Function.update α.1.1 i₀ (α.1.1 i₀ - j), by
      have hsum := α.1.2
      have hupd : ∑ k : Fin t, Function.update α.1.1 i₀ (α.1.1 i₀ - j) k + j = ∑ k : Fin t, α.1.1 k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ α.1.1 (Finset.mem_univ i₀)]
        simp only [Function.update_self]
        have her : ∑ k ∈ Finset.univ.erase i₀, Function.update α.1.1 i₀ (α.1.1 i₀ - j) k =
            ∑ k ∈ Finset.univ.erase i₀, α.1.1 k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [her]; omega
      omega⟩
    have hcol_eq : (fun I : SqFreeIdx t q => R_norm U I α.1) =
        (((Real.sqrt (monFact α.1 : ℝ) : ℝ) : ℂ) * ((((α.1.1 i₀).choose j : ℕ) : ℂ))⁻¹) •
          ∑ K : SqFreeIdx t (q - j), R_coeff U K β • colM K := by
      funext I
      simp only [R_norm, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, colM]
      have hfac := choose_mul_R_coeff_eq U i₀ j hj I α.1 hαj
      have hsum_eq : (∑ K : SqFreeIdx t (q - j), R_coeff U K β *
          (if K.1 ⊆ I.1 then ∏ r ∈ I.1 \ K.1, U r i₀ else 0)) =
          (((α.1.1 i₀).choose j : ℕ) : ℂ) * R_coeff U I α.1 := by
        rw [hfac]
        refine Finset.sum_congr rfl fun K _ => mul_comm _ _
      rw [hsum_eq]
      field_simp [hch_ne]
    rw [hcol_eq]
    refine W.smul_mem _ (W.sum_mem fun K _ => W.smul_mem _ (Submodule.subset_span ⟨K, rfl⟩))
  -- Linear independence of `Sj` columns inside `W` gives `Sj.card ≤ finrank ℂ W ≤ Fintype.card (SqFreeIdx t (q - j)) = t.choose (q - j)`!
  have hlin_Sj : LinearIndependent ℂ (fun α : Sj =>
      (⟨fun I : SqFreeIdx t q => R_norm U I α.1, hmemW α⟩ : W)) := by
    have hcomp : (W.subtype ∘ fun α : Sj => (⟨fun I => R_norm U I α.1, hmemW α⟩ : W)) =
        (fun α : S => fun I => R_norm U I α.1) ∘
          (fun α : Sj => ⟨α.1, (Finset.mem_filter.mp α.2).1⟩) := rfl
    have hinj_emb : Function.Injective (fun α : Sj => (⟨α.1, (Finset.mem_filter.mp α.2).1⟩ : S)) :=
      fun a b h => Subtype.ext (congrArg (fun x : S => x.1) h)
    exact LinearIndependent.of_comp W.subtype (by rw [hcomp]; exact hlin.comp _ hinj_emb)
  have hle_finrank : Sj.card ≤ Module.finrank ℂ W := by
    simpa [Fintype.card_coe] using hlin_Sj.fintype_card_le_finrank
  have hfinrank_le : Module.finrank ℂ W ≤ t.choose (q - j) := by
    have hle1 : Module.finrank ℂ W ≤ Fintype.card (SqFreeIdx t (q - j)) :=
      finrank_span_le_card (Set.range colM) |>.trans (by
        have hsub : (Set.range colM).toFinset ⊆ Finset.univ.image colM := by
          intro x hx
          simp only [Set.mem_toFinset, Set.mem_range, Finset.mem_image, Finset.mem_univ,
            true_and] at hx ⊢
          exact hx
        exact (Finset.card_le_card hsub).trans Finset.card_image_le)
    have hcard_sq : Fintype.card (SqFreeIdx t (q - j)) = t.choose (q - j) := by
      have heq : Fintype.card (SqFreeIdx t (q - j)) =
          ((Finset.univ : Finset (Fin t)).powersetCard (q - j)).card := by
        rw [Fintype.card_subtype]
        congr 1; ext I; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    omega
  exact hle_finrank.trans hfinrank_le

/-- Geometric tail sum of binomial coefficients: when `1 ≤ q` and `4 * q ≤ t`,
`∑ j ∈ Finset.Icc 1 q, t.choose (q - j) ≤ (2 * q * t.choose q) / t` (as reals). -/
private lemma sum_choose_sub_le {t q : ℕ} (hq1 : 1 ≤ q) (hq : 4 * q ≤ t) :
    ((∑ j ∈ Finset.Icc 1 q, t.choose (q - j) : ℕ) : ℝ) ≤
      2 * (q : ℝ) * (t.choose q : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  -- First prove by reverse induction that `3 * t.choose (k) ≤ t.choose (k + 1)` for `k + 1 ≤ q`?
  -- Actually `t.choose k * (t - k) = (k + 1) * t.choose (k + 1)`, so for `k + 1 ≤ q` (`4 * q ≤ t`):
  -- `3 * (k + 1) ≤ 3 * q ≤ t - q ≤ t - k`, hence `3 * t.choose k ≤ t.choose (k + 1)`!
  have hstep : ∀ k : ℕ, k + 1 ≤ q → 3 * t.choose k ≤ t.choose (k + 1) := by
    intro k hk
    have hbi := Nat.choose_succ_right_eq t k
    -- `t.choose (k + 1) * (k + 1) = t.choose k * (t - k)`
    have h3 : 3 * (k + 1) ≤ t - k := by omega
    have hmul : (3 * t.choose k) * (k + 1) ≤ t.choose (k + 1) * (k + 1) := by
      rw [hbi]
      calc (3 * t.choose k) * (k + 1) = t.choose k * (3 * (k + 1)) := by ring
        _ ≤ t.choose k * (t - k) := Nat.mul_le_mul_left _ h3
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  -- Therefore `2 * ∑_{r=0}^{m} t.choose r ≤ 3 * t.choose m` for all `m ≤ q - 1`!
  have hgeom : ∀ m : ℕ, m + 1 ≤ q → 2 * (∑ r ∈ Finset.range (m + 1), t.choose r) ≤ 3 * t.choose m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h1 := ih (by omega)
      have h2 := hstep m (by omega)
      omega
  have hsum_eq : ∑ j ∈ Finset.Icc 1 q, t.choose (q - j) = ∑ r ∈ Finset.range q, t.choose r := by
    refine Finset.sum_nbij (fun j => q - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb h
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp only at h; omega
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨q - r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsum_eq]
  have hgeom_q : 2 * (∑ r ∈ Finset.range q, t.choose r) ≤ 3 * t.choose (q - 1) := by
    have h := hgeom (q - 1) (by omega)
    simpa [Nat.sub_add_cancel hq1] using h
  -- Also `t.choose (q - 1) * (t - (q - 1)) = t.choose q * q`, and `4 * (t - (q - 1)) ≥ 3 * t`!
  have hbi_q : t.choose q * q = t.choose (q - 1) * (t - (q - 1)) := by
    have h := Nat.choose_succ_right_eq t (q - 1)
    simpa [Nat.sub_add_cancel hq1] using h
  have h3t : 3 * t ≤ 4 * (t - (q - 1)) := by omega
  have hnat : (∑ r ∈ Finset.range q, t.choose r) * t ≤ 2 * q * t.choose q := by
    have h1 : 2 * ((∑ r ∈ Finset.range q, t.choose r) * t) ≤ 3 * t.choose (q - 1) * t := by
      calc 2 * ((∑ r ∈ Finset.range q, t.choose r) * t)
        _ = (2 * (∑ r ∈ Finset.range q, t.choose r)) * t := by ring
        _ ≤ (3 * t.choose (q - 1)) * t := Nat.mul_le_mul_right t hgeom_q
    have h2 : 3 * t.choose (q - 1) * t ≤ 4 * (t.choose (q - 1) * (t - (q - 1))) := by
      calc 3 * t.choose (q - 1) * t = t.choose (q - 1) * (3 * t) := by ring
        _ ≤ t.choose (q - 1) * (4 * (t - (q - 1))) := Nat.mul_le_mul_left _ h3t
        _ = 4 * (t.choose (q - 1) * (t - (q - 1))) := by ring
    rw [← hbi_q] at h2
    have hcomm : 4 * (t.choose q * q) = 2 * (2 * q * t.choose q) := by ring
    omega
  rw [le_div_iff₀ ht_pos]
  have hcast : ((∑ r ∈ Finset.range q, t.choose r : ℕ) : ℝ) * (t : ℝ) ≤
      (2 * q * t.choose q : ℕ) := by exact_mod_cast hnat
  simpa [Nat.cast_mul] using hcast

/-- Elementary bound `x ≤ exp(x^2)` for all `x ≥ 0` (actually `x ≤ 1 + x^2 ≤ exp(x^2)`? Wait:
for `x ∈ [0, 1]`, `x ≤ 1 ≤ exp(x^2)`; for `x ≥ 1`, `x ≤ x^2 ≤ 1 + x^2 ≤ exp(x^2)`!). -/
private lemma le_exp_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (x ^ 2) := by
  have h1 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
  by_cases hx1 : x ≤ 1
  · nlinarith [sq_nonneg x]
  · nlinarith

/-! ## Section 3: Lemma 12 (`squarefree_trace_volume`, Appendix A `lem:volume`) -/

/-- Bessel's inequality for rows `w : Fin t → Fin m → ℂ` that are orthonormal on `{k | σ k ≠ 0}`
and zero when `σ k = 0`. -/
private lemma bessel_of_suborthonormal_rows {m t : ℕ} (σ : Fin t → ℝ) (w : Fin t → Fin m → ℂ)
    (hw0 : ∀ k r, σ k = 0 → w k r = 0)
    (hww : ∀ k₁ k₂ : Fin t, ∑ r : Fin m, w k₁ r * star (w k₂ r) =
      if k₁ = k₂ ∧ σ k₁ ≠ 0 then 1 else 0)
    (v : Fin m → ℂ) :
    ∑ k : Fin t, ‖∑ r : Fin m, w k r * v r‖ ^ 2 ≤ ∑ r : Fin m, ‖v r‖ ^ 2 := by
  let c : Fin t → ℂ := fun k => ∑ r : Fin m, w k r * v r
  have hnonneg : (0 : ℝ) ≤ ∑ r : Fin m, ‖v r - ∑ k : Fin t, c k * star (w k r)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : (∑ r : Fin m, ‖v r - ∑ k : Fin t, c k * star (w k r)‖ ^ 2) =
      (∑ r : Fin m, ‖v r‖ ^ 2) - ∑ k : Fin t, ‖c k‖ ^ 2 := by
    have hnorm : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := fun z => by
      rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hnorm, ← Complex.re_sum]
    rw [← Complex.sub_re]
    congr 1
    have hterm : ∀ r : Fin m,
        (v r - ∑ k : Fin t, c k * star (w k r)) * star (v r - ∑ k : Fin t, c k * star (w k r)) =
          v r * star (v r)
          - (∑ k : Fin t, c k * star (w k r)) * star (v r)
          - v r * (∑ k : Fin t, star (c k) * w k r)
          + (∑ k₁ : Fin t, ∑ k₂ : Fin t, c k₁ * star (c k₂) * (w k₂ r * star (w k₁ r))) := by
      intro r
      rw [star_sub, star_sum]
      simp_rw [star_mul', star_star]
      rw [sub_mul, mul_sub, mul_sub, Finset.sum_mul_sum]
      have h1 : (∑ k₁ : Fin t, ∑ k₂ : Fin t, c k₁ * star (w k₁ r) * (star (c k₂) * w k₂ r)) =
          ∑ k₁ : Fin t, ∑ k₂ : Fin t, c k₁ * star (c k₂) * (w k₂ r * star (w k₁ r)) := by
        refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
      rw [h1]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : (∑ r : Fin m, (∑ k : Fin t, c k * star (w k r)) * star (v r)) =
        ∑ k : Fin t, c k * star (c k) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (∑ r : Fin m, c k * star (w k r) * star (v r)) =
          c k * star (∑ r : Fin m, w k r * v r) := by
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [star_mul']; ring
      exact this
    have hsum2 : (∑ r : Fin m, v r * (∑ k : Fin t, star (c k) * w k r)) =
        ∑ k : Fin t, c k * star (c k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : (∑ r : Fin m, v r * (star (c k) * w k r)) =
          (∑ r : Fin m, w k r * v r) * star (c k) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      exact this
    have hsum3 : (∑ r : Fin m, ∑ k₁ : Fin t, ∑ k₂ : Fin t, c k₁ * star (c k₂) * (w k₂ r * star (w k₁ r))) =
        ∑ k : Fin t, c k * star (c k) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      have hinner : ∀ k₁ : Fin t,
          (∑ k₂ : Fin t, ∑ r : Fin m, c k₁ * star (c k₂) * (w k₂ r * star (w k₁ r))) =
            c k₁ * star (c k₁) := by
        intro k₁
        have hpull : ∀ k₂ : Fin t,
            (∑ r : Fin m, c k₁ * star (c k₂) * (w k₂ r * star (w k₁ r))) =
              c k₁ * star (c k₂) * (∑ r : Fin m, w k₂ r * star (w k₁ r)) := fun k₂ => by
          rw [← Finset.mul_sum]
        simp_rw [hpull, hww]
        by_cases h0 : σ k₁ = 0
        · have hc0 : c k₁ = 0 := by simp [c, hw0 k₁ _ h0]
          simp [hc0]
        · rw [Finset.sum_eq_single k₁]
          · simp [h0]
          · intro k₂ _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ k₁) h
      simp_rw [hinner]
    rw [hsum1, hsum2, hsum3]; ring
  linarith

/-- **Lemma 12 (`lem:volume`, Appendix A)**:
Let `y₁, ..., yₜ` be linear forms of `ℓ₂`-norm at most `B > 0` on `ℂ^m`. For `1 ≤ q ≤ t / 4`,
`N = t.choose q`, and vectors `x₁, ..., x_N ∈ ℂ^m`,
```
|det [∏_{i ∈ I} ⟨y_i, x_J⟩]_{|I|=q, J}| ≤ ((e² B)^q / √(q!))^N · ∏_J ‖x_J‖₂^q.
```
Here `y i` represents the row vector of the linear form `x ↦ ∑ r, y i r * x r`. -/
theorem squarefree_trace_volume {m t q : ℕ} (hq1 : 1 ≤ q) (hq : 4 * q ≤ t)
    {B : ℝ} (hB : 0 < B)
    (y : Fin t → (Fin m → ℂ))
    (hy : ∀ i : Fin t, ∑ r : Fin m, ‖y i r‖ ^ 2 ≤ B ^ 2)
    (x : SqFreeIdx t q → (Fin m → ℂ)) :
    ‖(Matrix.of fun (I J : SqFreeIdx t q) =>
        ∏ i ∈ I.1, ∑ r : Fin m, y i r * x J r).det‖ ≤
      (((Real.exp 2 * B) ^ q / Real.sqrt (q.factorial : ℝ)) ^ (t.choose q)) *
        ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q := by
  classical
  -- Step 1: Diagonalize `Y * Yᴴ = U * diag(lam) * Uᴴ` (`lam_k ≥ 0`), set `σ_k = √(lam_k)`, `Z = Uᴴ * Y`!
  let Y : Matrix (Fin t) (Fin m) ℂ := Matrix.of fun i r => y i r
  let H : Matrix (Fin t) (Fin t) ℂ := Y * Yᴴ
  have hH_psd : H.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Y
  let U : Matrix (Fin t) (Fin t) ℂ := hH_psd.isHermitian.eigenvectorUnitary
  let lam : Fin t → ℝ := hH_psd.isHermitian.eigenvalues
  have hlam_nn : ∀ k : Fin t, 0 ≤ lam k := fun k => hH_psd.eigenvalues_nonneg k
  let σ : Fin t → ℝ := fun k => Real.sqrt (lam k)
  have hσ_nn : ∀ k : Fin t, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k : Fin t, σ k ^ 2 = lam k := fun k => Real.sq_sqrt (hlam_nn k)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH_psd.isHermitian.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH_psd.isHermitian.eigenvectorUnitary
  have hspec : Y * Yᴴ = U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa [H, U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH_psd.isHermitian.spectral_theorem
  let Z : Matrix (Fin t) (Fin m) ℂ := Uᴴ * Y
  have hYZ : U * Z = Y := by
    dsimp only [Z]; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hZZ : Z * Zᴴ = Matrix.diagonal (fun k => (lam k : ℂ)) := by
    dsimp only [Z]
    calc (Uᴴ * Y) * (Uᴴ * Y)ᴴ = Uᴴ * (Y * Yᴴ) * U := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp [Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun k => (lam k : ℂ)) := by rw [hUHU, Matrix.one_mul, Matrix.mul_one]
  -- Trace bound: `∑ k, σ k ^ 2 = ∑ i, ∑ r, ‖y i r‖^2 ≤ t * B^2`!
  have hsum_σ2 : ∑ k : Fin t, σ k ^ 2 ≤ (t : ℝ) * B ^ 2 := by
    have htr1 : (Y * Yᴴ).trace.re = ∑ k : Fin t, lam k := by
      have h := hH_psd.isHermitian.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re h
      simpa [H, lam, Complex.re_sum, Complex.ofReal_re] using hre
    have htr2 : (Y * Yᴴ).trace.re = ∑ i : Fin t, ∑ r : Fin m, ‖y i r‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Y, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hσ_sq]
    rw [← htr1, htr2]
    calc ∑ i : Fin t, ∑ r : Fin m, ‖y i r‖ ^ 2
      _ ≤ ∑ _i : Fin t, B ^ 2 := Finset.sum_le_sum fun i _ => hy i
      _ = (t : ℝ) * B ^ 2 := by simp
  -- Normalized rows `w_k : Fin m → ℂ` (`w_k = z_k / σ_k` if `σ_k ≠ 0`, else `0`) are orthonormal on `{k | σ k ≠ 0}`!
  let w : Fin t → Fin m → ℂ := fun k r => if σ k = 0 then 0 else ((σ k)⁻¹ : ℂ) * Z k r
  have hZ_eq_σw : ∀ k r, Z k r = (σ k : ℂ) * w k r := by
    intro k r
    by_cases h0 : σ k = 0
    · simp only [w, ite_eq_left h0, h0, Complex.ofReal_zero, zero_mul]
      have hlam0 : lam k = 0 := by rw [← hσ_sq k, h0]; ring
      have hrow_sum : ∑ s : Fin m, ‖Z k s‖ ^ 2 = 0 := by
        have h := congrArg Complex.re (congrFun (congrFun hZZ k) k)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          Complex.ofReal_re, Complex.re_sum, hlam0] at h
        convert h using 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg ‖Z k s‖)).mp hrow_sum r (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
    · simp only [w, ite_eq_right h0]
      have hσc : (σ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      field_simp [hσc]
  -- Bessel's inequality for `w`: `∑ k, ‖∑ r, w k r * v r‖^2 ≤ ∑ r, ‖v r‖^2`!
  have hww : ∀ k₁ k₂ : Fin t, ∑ r : Fin m, w k₁ r * star (w k₂ r) =
      if k₁ = k₂ ∧ σ k₁ ≠ 0 then 1 else 0 := by
    intro k₁ k₂
    have hzz := congrFun (congrFun hZZ k₁) k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at hzz
    by_cases h1 : σ k₁ = 0
    · simp [w, h1]
    · by_cases h2 : σ k₂ = 0
      · simp only [w, ite_eq_right h1, ite_eq_left h2, star_zero, mul_zero, Finset.sum_const_zero]
        rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact h1 h2
      · simp only [w, ite_eq_right h1, ite_eq_right h2, star_mul, star_inv₀, RCLike.star_def]
        have hconj_inv : ∀ r : ℝ, (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
        simp_rw [hconj_inv]
        have hpull : (∑ r : Fin m, (σ k₁ : ℂ)⁻¹ * Z k₁ r * ((starRingEnd ℂ) (Z k₂ r) * (σ k₂ : ℂ)⁻¹)) =
            (σ k₁ : ℂ)⁻¹ * (σ k₂ : ℂ)⁻¹ * (∑ r : Fin m, Z k₁ r * star (Z k₂ r)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [RCLike.star_def]; ring
        rw [hpull, hzz]
        by_cases hk : k₁ = k₂
        · subst hk
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, h1⟩, ← hσ_sq k₁, Complex.ofReal_pow]
          have hσc : (σ k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
          field_simp [hσc]
        · simp [hk]
  have hbessel : ∀ v : Fin m → ℂ,
      ∑ k : Fin t, ‖∑ r : Fin m, w k r * v r‖ ^ 2 ≤ ∑ r : Fin m, ‖v r‖ ^ 2 :=
    bessel_of_suborthonormal_rows σ w (fun k r h => by simp [w, h]) hww
  -- Step 2: Reindex `SqFreeIdx t q` by `Fin N` and `MonIdx t q` by `Fin M` to apply Cauchy–Binet!
  let N : ℕ := t.choose q
  have hcardN : Fintype.card (SqFreeIdx t q) = N := by
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun I : Finset (Fin t) => I.card = q) =
        (Finset.univ : Finset (Fin t)).powersetCard q := by
      ext I; simp [Finset.mem_powersetCard]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let eN : Fin N ≃ SqFreeIdx t q := (Fintype.equivFinOfCardEq hcardN).symm
  let M : ℕ := Fintype.card (MonIdx t q)
  let eM : Fin M ≃ MonIdx t q := (Fintype.equivFin (MonIdx t q)).symm
  let A_orig : Matrix (SqFreeIdx t q) (SqFreeIdx t q) ℂ :=
    Matrix.of fun I J => ∏ i ∈ I.1, ∑ r : Fin m, y i r * x J r
  let A : Matrix (Fin N) (Fin N) ℂ := A_orig.submatrix eN eN
  have hdetA : A.det = A_orig.det := Matrix.det_reindex_self eN.symm A_orig
  -- Define `Rmat`, `Pmat = Rmat * diag(D_σ)`, and `Wmat`!
  let D_σ : MonIdx t q → ℝ := fun α => ∏ k : Fin t, (σ k) ^ (α.1 k)
  let Rmat : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j => R_norm U (eN i) (eM j)
  let Pmat : Matrix (Fin N) (Fin M) ℂ := Matrix.of fun i j => Rmat i j * (D_σ (eM j) : ℂ)
  let Wmat : Matrix (Fin M) (Fin N) ℂ := Matrix.of fun j l =>
    ((Real.sqrt ((q.factorial : ℝ) / (monFact (eM j) : ℝ)) : ℝ) : ℂ) *
      ∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ ((eM j).1 k)
  -- Step 3: Verify `Pmat * Wmat = √(q!) • A`!
  have hPW : Pmat * Wmat = ((Real.sqrt (q.factorial : ℝ) : ℝ) : ℂ) • A := by
    ext i l
    simp only [Matrix.mul_apply, Pmat, Rmat, Wmat, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, A, A_orig, Matrix.submatrix_apply]
    rw [Equiv.sum_comp eM (fun α : MonIdx t q =>
      R_norm U (eN i) α * (D_σ α : ℂ) *
        (((Real.sqrt ((q.factorial : ℝ) / (monFact α : ℝ)) : ℝ) : ℂ) *
          ∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ (α.1 k)))]
    have hterm : ∀ α : MonIdx t q,
        R_norm U (eN i) α * (D_σ α : ℂ) *
          (((Real.sqrt ((q.factorial : ℝ) / (monFact α : ℝ)) : ℝ) : ℂ) *
            ∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ (α.1 k)) =
        ((Real.sqrt (q.factorial : ℝ) : ℝ) : ℂ) *
          (R_coeff U (eN i) α * ∏ k : Fin t, (∑ r : Fin m, Z k r * x (eN l) r) ^ (α.1 k)) := by
      intro α
      unfold R_norm
      have hsqrt_mul : Real.sqrt (monFact α : ℝ) * Real.sqrt ((q.factorial : ℝ) / (monFact α : ℝ)) =
          Real.sqrt (q.factorial : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (monFact_pos α).ne')]
      have hprod_Z : (D_σ α : ℂ) * (∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ (α.1 k)) =
          ∏ k : Fin t, (∑ r : Fin m, Z k r * x (eN l) r) ^ (α.1 k) := by
        dsimp only [D_σ]
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← mul_pow, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        rw [hZ_eq_σw k r, mul_assoc]
      calc ((Real.sqrt (monFact α : ℝ) : ℝ) : ℂ) * R_coeff U (eN i) α * (D_σ α : ℂ) *
              (((Real.sqrt ((q.factorial : ℝ) / (monFact α : ℝ)) : ℝ) : ℂ) *
                ∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ (α.1 k))
        _ = (((Real.sqrt (monFact α : ℝ) * Real.sqrt ((q.factorial : ℝ) / (monFact α : ℝ)) : ℝ)) : ℂ) *
              (R_coeff U (eN i) α * ((D_σ α : ℂ) *
                ∏ k : Fin t, (∑ r : Fin m, w k r * x (eN l) r) ^ (α.1 k))) := by
              push_cast; ring
        _ = ((Real.sqrt (q.factorial : ℝ) : ℝ) : ℂ) *
              (R_coeff U (eN i) α * ∏ k : Fin t, (∑ r : Fin m, Z k r * x (eN l) r) ^ (α.1 k)) := by
              rw [hsqrt_mul, hprod_Z]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    -- Expand `∏_{s ∈ (eN i).1} (∑_r y s r * x (eN l) r)` using `Y = U * Z`!
    have hy_exp : ∀ s : Fin t,
        (∑ r : Fin m, y s r * x (eN l) r) =
          ∑ k : Fin t, U s k * (∑ r : Fin m, Z k r * x (eN l) r) := by
      intro s
      have hs : ∀ r, y s r = ∑ k : Fin t, U s k * Z k r := fun r => by
        have h := congrFun (congrFun hYZ s) r
        simpa [Y, Matrix.mul_apply] using h.symm
      simp_rw [hs, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    have hprod_I : (∏ s ∈ (eN i).1, ∑ r : Fin m, y s r * x (eN l) r) =
        ∑ f : (eN i).1 → Fin t, ∏ s : (eN i).1, (U s.1 (f s) * ∑ r : Fin m, Z (f s) r * x (eN l) r) := by
      rw [← Finset.prod_coe_sort (eN i).1]
      simp_rw [hy_exp]
      rw [Fintype.prod_sum]
    rw [hprod_I]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : (eN i).1 → Fin t => fiberCounts f)
      (t := (Finset.univ : Finset (MonIdx t q))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold R_coeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfα : fiberCounts f = α := (Finset.mem_filter.mp hf).2
    rw [Finset.prod_mul_distrib]
    congr 1
    -- `∏_{s : (eN i).1} c (f s) = ∏_{k : Fin t} (c k)^(α k)`!
    let cZ : Fin t → ℂ := fun k => ∑ r : Fin m, Z k r * x (eN l) r
    have hfib_prod : (∏ s : (eN i).1, cZ (f s)) = ∏ k : Fin t, (cZ k) ^ (α.1 k) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset (Fin t)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hconst : ∀ s ∈ Finset.univ.filter (fun s : (eN i).1 => f s = k), cZ (f s) = cZ k :=
        fun s hs => congrArg cZ (Finset.mem_filter.mp hs).2
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun s : (eN i).1 => f s = k)).card = α.1 k := by
        have := congrFun (congrArg Subtype.val hfα) k
        simpa [fiberCounts] using this
      rw [hcard]
    exact hfib_prod.symm
  -- Step 4: Bound `(Wmatᴴ * Wmat).det.re ≤ ∏ J, (∑ r, ‖x J r‖^2)^q` by Hadamard + multinomial + Bessel!
  have hW_det : (Wmatᴴ * Wmat).det.re ≤
      ∏ l : Fin N, (∑ r : Fin m, ‖x (eN l) r‖ ^ 2) ^ q := by
    have hpsd : (Wmatᴴ * Wmat).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Wmat
    have hhad := re_det_posSemidef_le_prod_diag (Wmatᴴ * Wmat) hpsd
    have hdiag : ∀ l : Fin N, ((Wmatᴴ * Wmat) l l).re ≤ (∑ r : Fin m, ‖x (eN l) r‖ ^ 2) ^ q := by
      intro l
      have hre : ((Wmatᴴ * Wmat) l l).re = ∑ j : Fin M, ‖Wmat j l‖ ^ 2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]
      have hsum_eq : (∑ j : Fin M, ‖Wmat j l‖ ^ 2) = ∑ α : MonIdx t q, ‖Wmat (eM.symm α) l‖ ^ 2 :=
        (Equiv.sum_comp eM.symm (fun j : Fin M => ‖Wmat j l‖ ^ 2)).symm
      rw [hsum_eq]
      let a : Fin t → ℝ := fun k => ‖∑ r : Fin m, w k r * x (eN l) r‖ ^ 2
      have hsum_mult : (∑ α : MonIdx t q, ‖Wmat (eM.symm α) l‖ ^ 2) = (∑ k : Fin t, a k) ^ q := by
        have hterm_norm : ∀ α : MonIdx t q,
            ‖Wmat (eM.symm α) l‖ ^ 2 =
              ((Nat.multinomial Finset.univ α.1 : ℕ) : ℝ) * ∏ k : Fin t, (a k) ^ (α.1 k) := by
          intro α
          simp only [Wmat, Matrix.of_apply, Equiv.apply_symm_apply, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
            norm_prod, norm_pow]
          congr 1
          · have hspec_m := Nat.multinomial_spec (Finset.univ : Finset (Fin t)) α.1
            rw [α.2] at hspec_m
            have hcast : ((monFact α : ℝ)) * ((Nat.multinomial Finset.univ α.1 : ℕ) : ℝ) = (q.factorial : ℝ) := by
              exact_mod_cast hspec_m
            have hpos : (monFact α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (monFact_pos α).ne'
            field_simp [hpos]; linarith
          · rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun k _ => ?_
            dsimp only [a]; rw [← pow_mul, mul_comm, pow_mul]
        simp_rw [hterm_norm]
        -- Multinomial theorem on `∑_{α : MonIdx t q} multinomial(α) * ∏ a_k^(α k) = (∑ a_k)^q`!
        rw [Finset.sum_pow_eq_sum_piAntidiag]
        refine Finset.sum_nbij (fun α : MonIdx t q => α.1) ?_ ?_ ?_ ?_
        · intro α _; exact Finset.mem_coe.mpr (Finset.mem_piAntidiag.mpr ⟨α.2, fun _ _ => Finset.mem_univ _⟩)
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro f hf
          have hsum := (Finset.mem_piAntidiag.mp (Finset.mem_coe.mp hf)).1
          exact ⟨⟨f, hsum⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro _ _; rfl
      rw [hsum_mult]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _) (hbessel (x (eN l))) q
    exact hhad.trans (Finset.prod_le_prod₀ (fun l _ => by
      have hv := hpsd.2 (Finsupp.single l 1)
      simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul, mul_one] at hv
      exact (RCLike.nonneg_iff.mp hv).1) (fun l _ => hdiag l))
  -- Step 5: Bound `(Pmat * Pmatᴴ).det.re ≤ (Real.exp 2 * B) ^ (2 * q * N)`!
  have hP_det : (Pmat * Pmatᴴ).det.re ≤ ((Real.exp 2 * B) ^ q) ^ (2 * N) := by
    rw [re_det_mul_conjTranspose Pmat]
    have hR_unit : Rmat * Rmatᴴ = 1 := by
      ext i₁ i₂
      have h1 := congrFun (congrFun (R_norm_mul_conjTranspose_eq_one (q := q) U hUU) (eN i₁)) (eN i₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Rmat] at h1 ⊢
      rw [Equiv.sum_comp eM (fun α : MonIdx t q => R_norm U (eN i₁) α * star (R_norm U (eN i₂) α)), h1]
      simp [eN.injective.eq_iff]
    have hR_det1 : (Rmat * Rmatᴴ).det.re = 1 := by rw [hR_unit, Matrix.det_one, Complex.one_re]
    rw [re_det_mul_conjTranspose Rmat] at hR_det1
    -- For each `S` with `|S| = N`: `colSubmatrix Pmat S = colSubmatrix Rmat S * diag(D_σ)`, so
    -- `‖det(Pmat_S)‖^2 = ‖det(Rmat_S)‖^2 * (∏_{j ∈ S} D_σ(eM j))^2`!
    have hterm_le : ∀ S : {S : Finset (Fin M) // S.card = N},
        ‖(colSubmatrix Pmat S.1 S.2).det‖ ^ 2 ≤
          ((Real.exp 2 * B) ^ q) ^ (2 * N) * ‖(colSubmatrix Rmat S.1 S.2).det‖ ^ 2 := by
      intro S
      have hdetP : (colSubmatrix Pmat S.1 S.2).det =
          (colSubmatrix Rmat S.1 S.2).det * ∏ l : Fin N, (D_σ (eM (S.1.orderEmbOfFin S.2 l)) : ℂ) := by
        have hfac : colSubmatrix Pmat S.1 S.2 =
            colSubmatrix Rmat S.1 S.2 * Matrix.diagonal (fun l : Fin N => (D_σ (eM (S.1.orderEmbOfFin S.2 l)) : ℂ)) := by
          ext i l; simp [colSubmatrix, Pmat, Matrix.mul_diagonal]
        rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
      rw [hdetP, norm_mul, mul_pow]
      by_cases hdet0 : (colSubmatrix Rmat S.1 S.2).det = 0
      · simp [hdet0]
      · -- Columns of `R_norm` indexed by `S_mon := S.1.image eM` are linearly independent!
        let S_mon : Finset (MonIdx t q) := S.1.image eM
        have hSmon_card : S_mon.card = N := by
          rw [Finset.card_image_of_injective _ eM.injective, S.2]
        have hlin_R : LinearIndependent ℂ (fun α : S_mon => fun I : SqFreeIdx t q => R_norm U I α.1) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg α_sub
          -- Pull back `g` to `Fin N` via `l ↦ eM (S.1.orderEmbOfFin S.2 l)`!
          let v : Fin N → ℂ := fun l =>
            g ⟨eM (S.1.orderEmbOfFin S.2 l), Finset.mem_image_of_mem eM (S.1.orderEmbOfFin_mem S.2 l)⟩
          have hv0 : (colSubmatrix Rmat S.1 S.2) *ᵥ v = 0 := by
            ext i
            have hi := congrFun hg (eN i)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
            change ∑ l : Fin N, R_norm U (eN i) (eM (S.1.orderEmbOfFin S.2 l)) * v l = 0
            rw [← hi]
            refine Finset.sum_nbij (fun l : Fin N =>
                (⟨eM (S.1.orderEmbOfFin S.2 l),
                  Finset.mem_image_of_mem eM (S.1.orderEmbOfFin_mem S.2 l)⟩ : S_mon)) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
            · intro a _ b _ h
              exact (S.1.orderEmbOfFin S.2).injective (eM.injective (congrArg Subtype.val h))
            · intro x _
              rcases Finset.mem_image.mp x.2 with ⟨j, hjS, hjEq⟩
              have hjrng : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
                rw [Finset.range_orderEmbOfFin]; exact hjS
              rcases hjrng with ⟨l, rfl⟩
              exact ⟨l, Finset.mem_coe.mpr (Finset.mem_univ _), Subtype.ext hjEq⟩
            · intro l _; ring
          have hv_zero : v = 0 := by
            have hunit : IsUnit (colSubmatrix Rmat S.1 S.2).det := isUnit_iff_ne_zero.mpr hdet0
            have := congrArg (colSubmatrix Rmat S.1 S.2)⁻¹.mulVec hv0
            rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
              Matrix.mulVec_zero] at this
          rcases Finset.mem_image.mp α_sub.2 with ⟨j, hjS, hjEq⟩
          have hjrng : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
            rw [Finset.range_orderEmbOfFin]; exact hjS
          rcases hjrng with ⟨l, rfl⟩
          have hl0 := congrFun hv_zero l
          have hsub_eq : (⟨eM (S.1.orderEmbOfFin S.2 l),
              Finset.mem_image_of_mem eM (S.1.orderEmbOfFin_mem S.2 l)⟩ : S_mon) = α_sub :=
            Subtype.ext hjEq
          simpa [v, hsub_eq] using hl0
        -- Total weight `w_k = ∑_{α ∈ S_mon} α.1 k ≤ 2 * q * N / t`!
        let wt : Fin t → ℕ := fun k => ∑ α ∈ S_mon, α.1 k
        have hwt_sum : ∑ k : Fin t, wt k = q * N := by
          dsimp only [wt]
          rw [Finset.sum_comm]
          have h1 : ∀ α ∈ S_mon, ∑ k : Fin t, α.1 k = q := fun α _ => α.2
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hSmon_card, mul_comm]
        have hwt_le : ∀ k : Fin t, (wt k : ℝ) ≤ 2 * (q : ℝ) * (N : ℝ) / (t : ℝ) := by
          intro k
          -- Layer-cake identity: `∑_{α ∈ S_mon} α.1 k = ∑_{j=1}^q |{α ∈ S_mon | j ≤ α.1 k}|`!
          have hlayer : wt k = ∑ j ∈ Finset.Icc 1 q, (S_mon.filter fun α => j ≤ α.1 k).card := by
            dsimp only [wt]
            have h1 : ∀ α ∈ S_mon, α.1 k = ∑ j ∈ Finset.Icc 1 q, if j ≤ α.1 k then 1 else 0 := by
              intro α _
              have hle : α.1 k ≤ q :=
                (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans_eq α.2
              rw [Finset.sum_boole, Nat.cast_id]
              have hflt : (Finset.Icc 1 q).filter (fun j => j ≤ α.1 k) = Finset.Icc 1 (α.1 k) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
              rw [hflt, Nat.card_Icc]; omega
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_boole, Nat.cast_id]
          rw [hlayer]
          have hcard_le : ∑ j ∈ Finset.Icc 1 q, (S_mon.filter fun α => j ≤ α.1 k).card ≤
              ∑ j ∈ Finset.Icc 1 q, t.choose (q - j) :=
            Finset.sum_le_sum fun j hj =>
              card_filter_coord_ge_le_choose U S_mon hlin_R k j (Finset.mem_Icc.mp hj).2
          calc ((∑ j ∈ Finset.Icc 1 q, (S_mon.filter fun α => j ≤ α.1 k).card : ℕ) : ℝ)
            _ ≤ ((∑ j ∈ Finset.Icc 1 q, t.choose (q - j) : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ ≤ 2 * (q : ℝ) * (N : ℝ) / (t : ℝ) := sum_choose_sub_le hq1 hq
        -- Bound `∏_{l : Fin N} D_σ(eM (S_l)) = ∏_k σ_k^(wt k) ≤ (e^2 * B)^(q * N)`!
        have hD_prod_eq : ‖∏ l : Fin N, (D_σ (eM (S.1.orderEmbOfFin S.2 l)) : ℂ)‖ =
            ∏ k : Fin t, (σ k) ^ (wt k) := by
          rw [norm_prod]
          have hnn : ∀ l : Fin N, 0 ≤ D_σ (eM (S.1.orderEmbOfFin S.2 l)) := fun l =>
            Finset.prod_nonneg fun k _ => pow_nonneg (hσ_nn k) _
          have h1 : (∏ l : Fin N, ‖(D_σ (eM (S.1.orderEmbOfFin S.2 l)) : ℂ)‖) =
              ∏ α ∈ S_mon, D_σ α := by
            simp_rw [Complex.norm_real]
            rw [Finset.prod_congr rfl fun l _ => Real.norm_of_nonneg (hnn l)]
            refine Finset.prod_nbij (fun l : Fin N => eM (S.1.orderEmbOfFin S.2 l)) ?_ ?_ ?_ ?_
            · intro l _; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem eM (S.1.orderEmbOfFin_mem S.2 l))
            · intro a _ b _ h; exact (S.1.orderEmbOfFin S.2).injective (eM.injective h)
            · intro α hα
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hα) with ⟨j, hjS, rfl⟩
              have hjrng : j ∈ Set.range (S.1.orderEmbOfFin S.2) := by
                rw [Finset.range_orderEmbOfFin]; exact hjS
              rcases hjrng with ⟨l, rfl⟩
              exact ⟨l, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
            · intro _ _; rfl
          rw [h1]
          dsimp only [D_σ, wt]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun k _ => by rw [Finset.prod_pow_eq_pow_sum]
        have hD_le : ∏ k : Fin t, (σ k) ^ (wt k) ≤ (Real.exp 2 * B) ^ (q * N) := by
          have hsplit : ∏ k : Fin t, (σ k) ^ (wt k) = B ^ (q * N) * ∏ k : Fin t, (σ k / B) ^ (wt k) := by
            rw [← hwt_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => by
              rw [← mul_pow, mul_div_cancel₀ _ hB.ne']
          rw [hsplit, mul_pow, mul_comm (Real.exp 2 ^ (q * N))]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB.le _)
          calc ∏ k : Fin t, (σ k / B) ^ (wt k)
            _ ≤ ∏ k : Fin t, (Real.exp ((σ k / B) ^ 2)) ^ (wt k) :=
                Finset.prod_le_prod₀ (fun k _ => pow_nonneg (div_nonneg (hσ_nn k) hB.le) _)
                  fun k _ => pow_le_pow_left₀ (div_nonneg (hσ_nn k) hB.le)
                    (le_exp_sq_of_nonneg (div_nonneg (hσ_nn k) hB.le)) _
            _ = ∏ k : Fin t, Real.exp ((wt k : ℝ) * (σ k / B) ^ 2) := by
                refine Finset.prod_congr rfl fun k _ => (Real.exp_natCast_mul _ _).symm
            _ = Real.exp (∑ k : Fin t, (wt k : ℝ) * (σ k / B) ^ 2) := (Real.exp_sum _ _).symm
            _ ≤ Real.exp (2 * (q * N : ℕ)) := by
                apply Real.exp_le_exp.mpr
                have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
                calc ∑ k : Fin t, (wt k : ℝ) * (σ k / B) ^ 2
                  _ ≤ ∑ k : Fin t, (2 * (q : ℝ) * (N : ℝ) / (t : ℝ)) * (σ k / B) ^ 2 :=
                      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hwt_le k) (sq_nonneg _)
                  _ = (2 * (q : ℝ) * (N : ℝ) / (t : ℝ)) * ((∑ k : Fin t, σ k ^ 2) / B ^ 2) := by
                      rw [← Finset.mul_sum, Finset.sum_div]
                      congr 1; refine Finset.sum_congr rfl fun k _ => div_pow (σ k) B 2
                  _ ≤ (2 * (q : ℝ) * (N : ℝ) / (t : ℝ)) * (((t : ℝ) * B ^ 2) / B ^ 2) :=
                      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_σ2 (sq_nonneg B))
                        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) (Nat.cast_nonneg N))
                          (Nat.cast_nonneg t))
                  _ = 2 * ((q * N : ℕ) : ℝ) := by
                      push_cast; field_simp [ht_pos.ne', hB.ne']
            _ = (Real.exp 2) ^ (q * N) := by
                rw [← Real.exp_natCast_mul, mul_comm]
        rw [hD_prod_eq]
        have hsq : (∏ k : Fin t, σ k ^ wt k) ^ 2 ≤ ((Real.exp 2 * B) ^ q) ^ (2 * N) := by
          calc (∏ k : Fin t, σ k ^ wt k) ^ 2
            _ ≤ ((Real.exp 2 * B) ^ (q * N)) ^ 2 :=
                pow_le_pow_left₀ (Finset.prod_nonneg fun k _ => pow_nonneg (hσ_nn k) _) hD_le 2
            _ = ((Real.exp 2 * B) ^ q) ^ (2 * N) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc ∑ S : {S : Finset (Fin M) // S.card = N}, ‖(colSubmatrix Pmat S.1 S.2).det‖ ^ 2
      _ ≤ ∑ S : {S : Finset (Fin M) // S.card = N},
            ((Real.exp 2 * B) ^ q) ^ (2 * N) * ‖(colSubmatrix Rmat S.1 S.2).det‖ ^ 2 :=
          Finset.sum_le_sum fun S _ => hterm_le S
      _ = ((Real.exp 2 * B) ^ q) ^ (2 * N) *
            ∑ S : {S : Finset (Fin M) // S.card = N}, ‖(colSubmatrix Rmat S.1 S.2).det‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = ((Real.exp 2 * B) ^ q) ^ (2 * N) := by rw [hR_det1, mul_one]
  -- Step 6: Combine `norm_det_mul_sq_le`, `hP_det`, `hW_det`, and take square roots!
  have hcb_sq := norm_det_mul_sq_le Pmat Wmat
  rw [hPW, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, hdetA] at hcb_sq
  have hP_nn : 0 ≤ (Pmat * Pmatᴴ).det.re := by
    rw [re_det_mul_conjTranspose]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_nn : 0 ≤ (Wmatᴴ * Wmat).det.re := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self Wmat
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
    have hprod : (∏ i : Fin N, (RCLike.ofReal (hpsd.isHermitian.eigenvalues i) : ℂ)) =
        ((∏ i : Fin N, hpsd.isHermitian.eigenvalues i : ℝ) : ℂ) := by
      simp
    rw [hprod, Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ => hpsd.eigenvalues_nonneg i
  have hRHS_sq : (Real.sqrt (q.factorial : ℝ) ^ N * ‖A_orig.det‖) ^ 2 ≤
      (((Real.exp 2 * B) ^ q) ^ N *
        ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q) ^ 2 := by
    have hprod_eq : (∏ l : Fin N, (∑ r : Fin m, ‖x (eN l) r‖ ^ 2) ^ q) =
        (∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q) ^ 2 := by
      rw [Equiv.prod_comp eN (fun J : SqFreeIdx t q => (∑ r : Fin m, ‖x J r‖ ^ 2) ^ q),
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun J _ => ?_
      rw [← pow_mul, mul_comm q 2, pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc (Real.sqrt (q.factorial : ℝ) ^ N * ‖A_orig.det‖) ^ 2
      _ = Real.sqrt (q.factorial : ℝ) ^ (N * 2) * ‖A_orig.det‖ ^ 2 := by rw [mul_pow, ← pow_mul]
      _ ≤ (Pmat * Pmatᴴ).det.re * (Wmatᴴ * Wmat).det.re := hcb_sq
      _ ≤ ((Real.exp 2 * B) ^ q) ^ (2 * N) * ∏ l : Fin N, (∑ r : Fin m, ‖x (eN l) r‖ ^ 2) ^ q :=
          mul_le_mul hP_det hW_det hW_nn (by positivity)
      _ = (((Real.exp 2 * B) ^ q) ^ N *
            ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q) ^ 2 := by
          rw [hprod_eq, mul_pow (((Real.exp 2 * B) ^ q) ^ N)]
          congr 1
          rw [← pow_mul, ← pow_mul, ← pow_mul]
          congr 1; ring
  have hsqrt_le : Real.sqrt (q.factorial : ℝ) ^ N * ‖A_orig.det‖ ≤
      ((Real.exp 2 * B) ^ q) ^ N *
        ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q := by
    have h1 := Real.sqrt_le_sqrt hRHS_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hfact_pos : 0 < Real.sqrt (q.factorial : ℝ) ^ N :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q))) N
  calc ‖A_orig.det‖
    _ ≤ (((Real.exp 2 * B) ^ q) ^ N *
          ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q) /
          Real.sqrt (q.factorial : ℝ) ^ N := (le_div_iff₀' hfact_pos).mpr hsqrt_le
    _ = (((Real.exp 2 * B) ^ q / Real.sqrt (q.factorial : ℝ)) ^ N) *
          ∏ J : SqFreeIdx t q, (Real.sqrt (∑ r : Fin m, ‖x J r‖ ^ 2)) ^ q := by
        rw [div_pow, mul_div_right_comm]

/-! ## Section 4: Complex John Position for Finite Complex Matrix Monoids -/

/-- **Complex John conjugation**: for any finite monoid `S ⊆ M_k(ℂ)` (`1 ≤ k`), there is an
invertible complex matrix `J` such that `complexMatFrobSq (J * A * J⁻¹) ≤ k` for all `A ∈ S`. -/
theorem exists_john_conjugation_frobenius_le_complex {k : ℕ} (hk : 1 ≤ k)
    (S : Set (Matrix (Fin k) (Fin k) ℂ)) (hS_fin : S.Finite)
    (hS_one : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ S)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    ∃ J : Matrix (Fin k) (Fin k) ℂ, IsUnit J ∧
      ∀ A ∈ S, complexMatFrobSq (J * A * J⁻¹) ≤ (k : ℝ) := by
  classical
  -- Build balanced compact convex hull `K := convexHull ℝ (⋃ A ∈ S, A.mulVec '' closedBall 0 1)`!
  -- Using the `ℓ∞` closed unit ball on `Fin k → ℂ` (compact, convex, balanced, contains `0` in interior)!
  let B0 : Set (Fin k → ℂ) := Metric.closedBall 0 1
  have hB0_comp : IsCompact B0 := isCompact_closedBall 0 1
  have hB0_conv : Convex ℝ B0 := convex_closedBall 0 1
  have hB0_bal : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ x ∈ B0, ζ • x ∈ B0 := by
    intro ζ hζ x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, hζ, one_mul]; exact hx
  -- `K := convexHull ℝ (⋃ A ∈ S, A.mulVec '' B0)` is compact because `S` is finite and `B0` is compact & convex!
  let Uset : Set (Fin k → ℂ) := ⋃ A ∈ S, A.mulVec '' B0
  let K : Set (Fin k → ℂ) := convexHull ℝ Uset
  have hK_conv : Convex ℝ K := convex_convexHull ℝ Uset
  have hU_sub_K : Uset ⊆ K := subset_convexHull ℝ Uset
  have hK_comp : IsCompact K := by
    let Sfin : Finset (Matrix (Fin k) (Fin k) ℂ) := hS_fin.toFinset
    let Simp : Set (Sfin → ℝ) := {w | (∀ A, 0 ≤ w A) ∧ ∑ A : Sfin, w A = 1}
    have hSimp : IsCompact Simp := by
      have hEq : Simp = (⋂ A : Sfin, {w : Sfin → ℝ | 0 ≤ w A}) ∩ {w | ∑ A : Sfin, w A = 1} := by
        ext w; simp [Simp]
      have hcl : IsClosed Simp := by
        rw [hEq]
        exact (isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)).inter
          (isClosed_eq (continuous_finsetSum _ fun A _ => continuous_apply A) continuous_const)
      have hsub : Simp ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
        intro w ⟨hw0, hw1⟩ A _
        refine ⟨hw0 A, ?_⟩
        have hA : w A ≤ ∑ B : Sfin, w B :=
          Finset.single_le_sum (fun B _ => hw0 B) (Finset.mem_univ A)
        linarith
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
    let Kdom : Set ((Sfin → ℝ) × (Sfin → (Fin k → ℂ))) :=
      Simp ×ˢ Set.pi Set.univ (fun _ => B0)
    have hKdom : IsCompact Kdom :=
      hSimp.prod (isCompact_univ_pi fun _ => hB0_comp)
    let f : (Sfin → ℝ) × (Sfin → (Fin k → ℂ)) → (Fin k → ℂ) :=
      fun p => ∑ A : Sfin, p.1 A • (A.1 *ᵥ p.2 A)
    have hf_cont : Continuous f :=
      continuous_finsetSum _ fun A _ =>
        ((continuous_apply A).comp continuous_fst).smul
          ((Matrix.mulVecLin A.1).continuous_of_finiteDimensional.comp
            ((continuous_apply A).comp continuous_snd))
    have hK_eq : K = f '' Kdom := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨A, hA, y, hyB0, rfl⟩
          let A' : Sfin := ⟨A, hS_fin.mem_toFinset.mpr hA⟩
          refine ⟨(Pi.single A' 1, fun _ => y), ⟨?_, fun _ _ => hyB0⟩, ?_⟩
          · refine ⟨fun B => by by_cases h : B = A' <;> simp [h], ?_⟩
            simp
          · dsimp only [f]
            rw [Finset.sum_eq_single A']
            · simp [A']
            · intro B _ hBA; simp [Pi.single_eq_of_ne hBA]
            · intro h; exact absurd (Finset.mem_univ A') h
        · rintro _ ⟨⟨w₁, v₁⟩, ⟨hw₁, hv₁⟩, rfl⟩ _ ⟨⟨w₂, v₂⟩, ⟨hw₂, hv₂⟩, rfl⟩ a b ha hb hab
          let w : Sfin → ℝ := fun A => a * w₁ A + b * w₂ A
          let v : Sfin → (Fin k → ℂ) := fun A =>
            if h : w A = 0 then 0 else ((a * w₁ A) / w A) • v₁ A + ((b * w₂ A) / w A) • v₂ A
          have hw_nn : ∀ A : Sfin, 0 ≤ w A := fun A =>
            add_nonneg (mul_nonneg ha (hw₁.1 A)) (mul_nonneg hb (hw₂.1 A))
          refine ⟨(w, v), ⟨⟨hw_nn, ?_⟩, fun A _ => ?_⟩, ?_⟩
          · dsimp only [w]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁.2, hw₂.2]
            linarith
          · dsimp only [v]
            split_ifs with h0
            · exact Metric.mem_closedBall_self zero_le_one
            · have hw_pos : 0 < w A := lt_of_le_of_ne (hw_nn A) (Ne.symm h0)
              refine hB0_conv (hv₁ A (Set.mem_univ _)) (hv₂ A (Set.mem_univ _))
                (div_nonneg (mul_nonneg ha (hw₁.1 A)) hw_pos.le)
                (div_nonneg (mul_nonneg hb (hw₂.1 A)) hw_pos.le) ?_
              rw [← add_div, div_self h0]
          · dsimp only [f]
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun A _ => ?_
            dsimp only [v]
            split_ifs with h0
            · have h1 : a * w₁ A = 0 := by nlinarith [hw₁.1 A, hw₂.1 A]
              have h2 : b * w₂ A = 0 := by nlinarith [hw₁.1 A, hw₂.1 A]
              rw [h0, zero_smul, smul_smul, smul_smul, h1, h2, zero_smul, zero_smul, add_zero]
            · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
                smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0,
                smul_smul, smul_smul]
      · rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩
        exact hK_conv.sum_mem (fun A _ => hw.1 A) hw.2 fun A _ =>
          hU_sub_K (Set.mem_biUnion (hS_fin.mem_toFinset.mp A.2) ⟨v A, hv A (Set.mem_univ _), rfl⟩)
    rw [hK_eq]
    exact hKdom.image hf_cont
  have hB0_sub_K : B0 ⊆ K := fun x hx =>
    hU_sub_K (Set.mem_biUnion hS_one ⟨x, hx, Matrix.one_mulVec x⟩)
  have hK_zero : (0 : Fin k → ℂ) ∈ interior K :=
    interior_mono hB0_sub_K (mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩)
  have hK_bal : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ x ∈ K, ζ • x ∈ K := by
    intro ζ hζ x hx
    let φ : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := (ζ • (LinearMap.id : (Fin k → ℂ) →ₗ[ℂ] (Fin k → ℂ))).restrictScalars ℝ
    have hmem : φ x ∈ φ '' K := ⟨x, hx, rfl⟩
    rw [LinearMap.image_convexHull] at hmem
    refine convexHull_min ?_ hK_conv hmem
    rintro _ ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨A, hA, z, hz, rfl⟩
    refine hU_sub_K (Set.mem_biUnion hA ⟨ζ • z, hB0_bal ζ hζ z hz, ?_⟩)
    simp [φ, Matrix.mulVec_smul]
  have hK_inv : ∀ A ∈ S, ∀ x ∈ K, A *ᵥ x ∈ K := by
    intro A hA x hx
    let φ : (Fin k → ℂ) →ₗ[ℝ] (Fin k → ℂ) := A.mulVecLin.restrictScalars ℝ
    have hmem : φ x ∈ φ '' K := ⟨x, hx, rfl⟩
    rw [LinearMap.image_convexHull] at hmem
    refine convexHull_min ?_ hK_conv hmem
    rintro _ ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨B, hB, z, hz, rfl⟩
    refine hU_sub_K (Set.mem_biUnion (hS_mul A hA B hB) ⟨z, hz, ?_⟩)
    simp [φ, Matrix.mulVec_mulVec]
  -- Apply `johnHermitianMetric` from `RystsovSubexponentialMortality.JohnEllipsoid`!
  obtain ⟨M_H, hM_pd, _, hM_frob, _, _⟩ := johnHermitianMetric hk K hK_comp hK_conv hK_bal hK_zero
  -- Factor `M_H = Jᴴ * J` via spectral theorem: `M_H = U * diag(lam) * Uᴴ`, `J = diag(√lam) * Uᴴ`!
  let U : Matrix (Fin k) (Fin k) ℂ := hM_pd.isHermitian.eigenvectorUnitary
  let lam : Fin k → ℝ := hM_pd.isHermitian.eigenvalues
  have hlam_pos : ∀ i : Fin k, 0 < lam i := fun i => hM_pd.eigenvalues_pos i
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hM_pd.isHermitian.eigenvectorUnitary
  have hUHU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM_pd.isHermitian.eigenvectorUnitary
  have hspec : M_H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hM_pd.isHermitian.spectral_theorem
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))
  let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => ((Real.sqrt (lam i))⁻¹ : ℂ))
  let J : Matrix (Fin k) (Fin k) ℂ := D * Uᴴ
  let Jinv : Matrix (Fin k) (Fin k) ℂ := U * Dinv
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hlam_pos i)).ne']
    · simp [hij]
  have hJJinv : J * Jinv = 1 := by
    dsimp only [J, Jinv]
    calc D * Uᴴ * (U * Dinv) = D * (Uᴴ * U) * Dinv := by simp [Matrix.mul_assoc]
      _ = D * Dinv := by rw [hUHU, Matrix.mul_one]
      _ = 1 := hDDinv
  have hJinvJ : Jinv * J = 1 := by
    dsimp only [J, Jinv]
    calc U * Dinv * (D * Uᴴ) = U * (Dinv * D) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hDinvD, Matrix.mul_one]
      _ = 1 := hUU
  have hJ_unit : IsUnit J := isUnit_iff_exists_inv.mpr ⟨Jinv, hJJinv⟩
  have hJ_inv_eq : J⁻¹ = Jinv := Matrix.inv_eq_right_inv hJJinv
  have hM_eq_JHJ : M_H = Jᴴ * J := by
    have hDH : Dᴴ = D := by
      ext i j; by_cases hij : i = j <;> simp [D, Matrix.conjTranspose_apply, hij, Ne.symm]
    have hDD : D * D = Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_pos i).le]
    calc M_H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := hspec
      _ = U * (D * D) * Uᴴ := by rw [hDD]
      _ = (U * D) * (D * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = Jᴴ * J := by
          dsimp only [J]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDH]
  refine ⟨J, hJ_unit, fun A hA => ?_⟩
  -- Show `complexMatFrobSq (J * A * J⁻¹) = complexFrobeniusNormSq M_H M_H A.mulVecLin ≤ k`!
  have hfrob_eq : complexMatFrobSq (J * A * J⁻¹) = complexFrobeniusNormSq M_H M_H A.mulVecLin := by
    -- Columns of `Jinv` form an `M_H`-orthonormal basis of `Fin k → ℂ`!
    let b : Fin k → (Fin k → ℂ) := fun j => Jinv *ᵥ Pi.single j 1
    have hstar_mulVec : ∀ v : Fin k → ℂ, star (J *ᵥ v) = star v ᵥ* Jᴴ := fun v => by
      ext r; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        star_sum, star_mul', mul_comm]
    have hb_on : ∀ i j : Fin k, hermitianInner M_H (b i) (b j) = if i = j then 1 else 0 := by
      intro i j
      unfold hermitianInner
      rw [hM_eq_JHJ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have h2 : J *ᵥ b i = Pi.single i 1 := by
        dsimp only [b]; rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
      have h3 : J *ᵥ b j = Pi.single j 1 := by
        dsimp only [b]; rw [Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec]
      rw [← hstar_mulVec (b i), h2, h3]
      simp [dotProduct_single, Pi.single_apply, eq_comm]
    rw [complexFrobeniusNormSq_eq_sum_orthonormal hM_pd M_H A.mulVecLin b hb_on]
    rw [hJ_inv_eq]
    unfold complexMatFrobSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hermitianNormSq hermitianInner
    have hvec : J *ᵥ (A.mulVecLin (b j)) = (J * A * Jinv) *ᵥ Pi.single j 1 := by
      dsimp only [b]
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hM_eq_JHJ, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← hstar_mulVec (A.mulVecLin (b j)), hvec]
    simp only [Matrix.mulVec_single, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [hfrob_eq]
  exact hM_frob A.mulVecLin (hK_inv A hA)

/-! ## Section 5: Algebraic-Integer Conjugate & Subfield Embedding into `ℂ` -/

/-- Every element of a purely transcendental extension `F(t)` that is algebraic over `F` lies in `F`. -/
private lemma mem_of_isAlgebraic_adjoin_transcendental {F : Subfield ℂ} {t : ℂ}
    (ht : Transcendental F t) {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin F ({t} : Set ℂ))
    (halg : IsAlgebraic F x) :
    x ∈ F := by
  classical
  -- Express `x` as `p(t) / q(t)` with `p, q ∈ F[X]`, `q ≠ 0`!
  let ratField : IntermediateField F ℂ :=
    { carrier := {z : ℂ | ∃ p q : Polynomial F,
        Polynomial.aeval t q ≠ 0 ∧ z = Polynomial.aeval t p / Polynomial.aeval t q}
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]; ring
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval t p = 0
        · exact ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun a => ⟨Polynomial.C a, 1, by simp, by simp⟩ }
  have hsub : IntermediateField.adjoin F ({t} : Set ℂ) ≤ ratField := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  rcases hsub hx with ⟨p, q, hq_ne, hpq⟩
  have hq0 : q ≠ 0 := fun h => hq_ne (by simp [h])
  -- Divide `p, q` by `EuclideanDomain.gcd p q` to obtain coprime `p₁, q₁`!
  let g := EuclideanDomain.gcd p q
  have hg0 : g ≠ 0 := fun h => hq0 (by simpa [g, h] using EuclideanDomain.gcd_dvd_right p q)
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hq₁0 : q₁ ≠ 0 := fun h => hq0 (by rw [hq₁, h, mul_zero])
  have hcop : IsCoprime p₁ q₁ := by
    have hbez := EuclideanDomain.gcd_eq_gcd_ab p q
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hmul : g * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁) = g * 1 := by
      calc g * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
        _ = (g * p₁) * EuclideanDomain.gcdA p q + (g * q₁) * EuclideanDomain.gcdB p q := by ring
        _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg0 hmul
  have haeval_inj : Function.Injective (Polynomial.aeval (R := F) t) := by
    intro a b hab
    by_contra hne
    have h0 : Polynomial.aeval t (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact ht ⟨a - b, sub_ne_zero.mpr hne, h0⟩
  have hq₁_ne : Polynomial.aeval t q₁ ≠ 0 := fun h => hq₁0 (haeval_inj (by simpa using h))
  have hg_ne : Polynomial.aeval t g ≠ 0 := fun h => hg0 (haeval_inj (by simpa using h))
  have hx_eq : x = Polynomial.aeval t p₁ / Polynomial.aeval t q₁ := by
    have hp' : p = g * p₁ := hp₁
    have hq' : q = g * q₁ := hq₁
    calc x = Polynomial.aeval t p / Polynomial.aeval t q := hpq
      _ = Polynomial.aeval t (g * p₁) / Polynomial.aeval t (g * q₁) := by rw [← hp', ← hq']
      _ = Polynomial.aeval t p₁ / Polynomial.aeval t q₁ := by
          rw [map_mul, map_mul, mul_div_mul_left _ _ hg_ne]
  -- Let `R ∈ F[X]` be a nonzero polynomial annihilating `x`, of degree `n := R.natDegree ≥ 1`!
  rcases halg with ⟨R, hR0, hRx⟩
  -- Clear denominators: `∑_{i=0}^n R_i * p₁^i * q₁^(n - i) = 0` in `F[X]`!
  let n : ℕ := R.natDegree
  have hR_eval : ∑ i ∈ Finset.range (n + 1),
      (R.coeff i : ℂ) * (Polynomial.aeval t p₁) ^ i * (Polynomial.aeval t q₁) ^ (n - i) = 0 := by
    have h1 : Polynomial.aeval x R =
        ∑ i ∈ Finset.range (n + 1), (R.coeff i : ℂ) * x ^ i := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [h1] at hRx
    have hmul := congrArg (· * (Polynomial.aeval t q₁) ^ n) hRx
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (Polynomial.aeval t q₁) ^ n = (Polynomial.aeval t q₁) ^ i * (Polynomial.aeval t q₁) ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    rw [hx_eq, div_pow, hpow]
    field_simp [hq₁_ne]
  have hpoly0 : ∑ i ∈ Finset.range (n + 1), Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i) = 0 := by
    apply haeval_inj
    rw [map_zero, map_sum]
    have hcoe : ∀ a : F, (algebraMap F ℂ) a = (a : ℂ) := fun _ => rfl
    simpa only [map_mul, map_pow, Polynomial.aeval_C, hcoe] using hR_eval
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Finset.sum_range_one] at hpoly0
    simp only [pow_zero, mul_one, Nat.sub_zero] at hpoly0
    have hlc : R.coeff 0 = 0 := Polynomial.C_eq_zero.mp hpoly0
    have : R = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn0, hlc, map_zero]
    exact hR0 this
  have hRn_ne : R.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
  -- First `q₁ ∣ C (R.coeff n) * p₁ ^ n`!
  have hq_dvd : q₁ ∣ Polynomial.C (R.coeff n) * p₁ ^ n := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hpoly0
    have hrest : q₁ ∣ ∑ i ∈ Finset.range n, Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hpow : q₁ ∣ q₁ ^ (n - i) := dvd_pow_self q₁ (by omega)
      exact dvd_mul_of_dvd_right hpow _
    have heq : Polynomial.C (R.coeff n) * p₁ ^ n =
        -(∑ i ∈ Finset.range n, Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i)) :=
      eq_neg_of_add_eq_zero_right hpoly0
    rw [heq]; exact dvd_neg.mpr hrest
  -- Since `IsCoprime p₁ q₁`, `q₁` is a unit (`q₁.natDegree = 0`)!
  have hq_unit : IsUnit q₁ := by
    have hcop_pow : IsCoprime (p₁ ^ n) q₁ := hcop.pow_left
    have hq_dvd_C : q₁ ∣ Polynomial.C (R.coeff n) := hcop_pow.symm.dvd_of_dvd_mul_right hq_dvd
    exact isUnit_of_dvd_unit hq_dvd_C (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hRn_ne))
  have hq_deg0 : q₁.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  -- Next `p₁.natDegree = 0`! Otherwise `C (R.coeff n) * p₁ ^ n` has strictly larger degree than all `i < n` terms!
  have hp_deg0 : p₁.natDegree = 0 := by
    by_contra hp_pos
    have hdp : 1 ≤ p₁.natDegree := Nat.pos_of_ne_zero hp_pos
    have hdeg_top : (Polynomial.C (R.coeff n) * p₁ ^ n).natDegree = n * p₁.natDegree := by
      rw [Polynomial.natDegree_C_mul hRn_ne, Polynomial.natDegree_pow]
    have hdeg_rest : (∑ i ∈ Finset.range n, Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i)).natDegree <
        n * p₁.natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change (Finset.range n).sup (fun i => (Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i)).natDegree) <
        n * p₁.natDegree
      rw [Finset.sup_lt_iff (Nat.mul_pos hn_pos hdp)]
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      calc (Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i)).natDegree
        _ ≤ (Polynomial.C (R.coeff i) * p₁ ^ i).natDegree + (q₁ ^ (n - i)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (R.coeff i)).natDegree + (p₁ ^ i).natDegree + (n - i) * q₁.natDegree := by
            gcongr
            · exact Polynomial.natDegree_mul_le
            · exact Polynomial.natDegree_pow_le
        _ ≤ 0 + i * p₁.natDegree + 0 := by
            simp only [Polynomial.natDegree_C, hq_deg0, mul_zero, add_zero, zero_add]
            exact Polynomial.natDegree_pow_le
        _ = i * p₁.natDegree := by omega
        _ < n * p₁.natDegree := Nat.mul_lt_mul_of_pos_right hi_lt hdp
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hpoly0
    have heq : Polynomial.C (R.coeff n) * p₁ ^ n =
        -(∑ i ∈ Finset.range n, Polynomial.C (R.coeff i) * p₁ ^ i * q₁ ^ (n - i)) :=
      eq_neg_of_add_eq_zero_right hpoly0
    have hdeg_eq := congrArg Polynomial.natDegree heq
    rw [hdeg_top, Polynomial.natDegree_neg] at hdeg_eq
    omega
  rw [hx_eq, Polynomial.eq_C_of_natDegree_eq_zero hp_deg0, Polynomial.eq_C_of_natDegree_eq_zero hq_deg0,
    Polynomial.aeval_C, Polynomial.aeval_C]
  exact F.div_mem (p₁.coeff 0).2 (q₁.coeff 0).2

/-- Every element of a purely transcendental extension `ℚ(T)` (for finite algebraically independent `T ⊂ ℂ`)
that is algebraic over `ℚ` lies in `ℚ`. -/
private lemma mem_rat_of_isAlgebraic_adjoin_algIndep (T : Finset ℂ)
    (hT : AlgebraicIndependent ℚ (fun x : T => (x : ℂ)))
    {x : ℂ} (hx : x ∈ IntermediateField.adjoin ℚ (T : Set ℂ))
    (halg : IsAlgebraic ℚ x) :
    ∃ q : ℚ, (q : ℂ) = x := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.coe_empty, IntermediateField.adjoin_empty] at hx
    rcases hx with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  | @insert t S htS ih =>
    -- Let `F := IntermediateField.adjoin ℚ (S : Set ℂ)` as a `Subfield ℂ`!
    have hS : AlgebraicIndependent ℚ (fun y : S => (y : ℂ)) :=
      hT.comp (fun y : S => ⟨y.1, Finset.mem_insert_of_mem y.2⟩)
        (fun a b h => Subtype.ext (congrArg (fun z : (insert t S : Finset ℂ) => z.1) h))
    let F : Subfield ℂ := (IntermediateField.adjoin ℚ (S : Set ℂ)).toSubfield
    -- Show `t` is transcendental over `F`!
    have ht_trans : Transcendental F t := by
      intro ⟨P, hP0, hPt⟩
      let ratFieldS : IntermediateField ℚ ℂ :=
        { carrier := {z : ℂ | ∃ num den : MvPolynomial S ℚ,
            MvPolynomial.aeval (fun y : S => (y : ℂ)) den ≠ 0 ∧
            z = MvPolynomial.aeval (fun y : S => (y : ℂ)) num /
              MvPolynomial.aeval (fun y : S => (y : ℂ)) den}
          add_mem' := by
            rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
            refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
            rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hd₁ hd₂]; ring
          mul_mem' := by
            rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
            refine ⟨n₁ * n₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
            rw [map_mul, map_mul, div_mul_div_comm]
          inv_mem' := by
            rintro _ ⟨n, d, hd, rfl⟩
            by_cases hn : MvPolynomial.aeval (fun y : S => (y : ℂ)) n = 0
            · exact ⟨0, 1, by simp, by simp [hn]⟩
            · exact ⟨d, n, hn, by rw [inv_div]⟩
          algebraMap_mem' := fun q => ⟨MvPolynomial.C q, 1, by simp, by simp⟩ }
      have hsub_S : IntermediateField.adjoin ℚ (S : Set ℂ) ≤ ratFieldS := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact ⟨MvPolynomial.X ⟨y, hy⟩, 1, by simp, by simp⟩
      have hcoeff_frac : ∀ i ∈ P.support, ∃ num den : MvPolynomial S ℚ,
          MvPolynomial.aeval (fun y : S => (y : ℂ)) den ≠ 0 ∧
          ((P.coeff i : F) : ℂ) * MvPolynomial.aeval (fun y : S => (y : ℂ)) den =
            MvPolynomial.aeval (fun y : S => (y : ℂ)) num := by
        intro i _
        have hmem : ((P.coeff i : F) : ℂ) ∈ IntermediateField.adjoin ℚ (S : Set ℂ) := (P.coeff i).2
        rcases hsub_S hmem with ⟨num, den, hden_ne, heq⟩
        exact ⟨num, den, hden_ne, by rw [heq, div_mul_cancel₀ _ hden_ne]⟩
      choose num den hden_ne hnum_eq using hcoeff_frac
      -- Build `Q : MvPolynomial (insert t S : Finset ℂ) ℚ` by lifting each `S`-var and `t`!
      let liftS : MvPolynomial S ℚ →ₐ[ℚ] MvPolynomial (insert t S : Finset ℂ) ℚ :=
        MvPolynomial.rename fun y : S => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
      let Xt : MvPolynomial (insert t S : Finset ℂ) ℚ := MvPolynomial.X ⟨t, Finset.mem_insert_self t S⟩
      let D_prod : MvPolynomial S ℚ := P.support.attach.prod fun i => den i.1 i.2
      let D_other : ∀ i : P.support, MvPolynomial S ℚ := fun i =>
        (P.support.attach.erase i).prod fun j => den j.1 j.2
      let Q : MvPolynomial (insert t S : Finset ℂ) ℚ :=
        ∑ i ∈ P.support.attach, liftS (num i.1 i.2 * D_other i) * Xt ^ i.1
      have hQ_eval : MvPolynomial.aeval (fun y : (insert t S : Finset ℂ) => (y : ℂ)) Q = 0 := by
        have hlift_eval : ∀ f : MvPolynomial S ℚ,
            MvPolynomial.aeval (fun y : (insert t S : Finset ℂ) => (y : ℂ)) (liftS f) =
              MvPolynomial.aeval (fun y : S => (y : ℂ)) f := fun f => by
          dsimp only [liftS]; rw [MvPolynomial.aeval_rename]; rfl
        have hD_eval : ∀ i : P.support,
            MvPolynomial.aeval (fun y : S => (y : ℂ)) (num i.1 i.2 * D_other i) =
              ((P.coeff i.1 : F) : ℂ) * MvPolynomial.aeval (fun y : S => (y : ℂ)) D_prod := by
          intro i
          rw [map_mul, ← hnum_eq i.1 i.2, mul_assoc, ← map_mul]
          congr 2
          dsimp only [D_prod, D_other]
          exact Finset.mul_prod_erase P.support.attach (fun j => den j.1 j.2) (Finset.mem_attach _ i)
        dsimp only [Q]
        rw [map_sum]
        have hterm : ∀ i ∈ P.support.attach,
            MvPolynomial.aeval (fun y : (insert t S : Finset ℂ) => (y : ℂ))
              (liftS (num i.1 i.2 * D_other i) * Xt ^ i.1) =
            ((P.coeff i.1 : F) : ℂ) * t ^ i.1 *
              MvPolynomial.aeval (fun y : S => (y : ℂ)) D_prod := by
          intro i _
          rw [map_mul, map_pow, hlift_eval, hD_eval i]
          simp only [Xt, MvPolynomial.aeval_X]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        have hsum_P : (∑ i ∈ P.support.attach, ((P.coeff i.1 : F) : ℂ) * t ^ i.1) = 0 := by
          rw [Finset.sum_attach P.support (fun i => ((P.coeff i : F) : ℂ) * t ^ i)]
          have hcoe : ∀ a : F, (algebraMap F ℂ) a = (a : ℂ) := fun _ => rfl
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, hcoe] using hPt
        rw [hsum_P, zero_mul]
      have hQ0 : Q = 0 := hT (by rw [map_zero]; exact hQ_eval)
      -- Pick any `i₀ ∈ P.support` (exists since `P ≠ 0`), extract degree-`i₀` coefficient in `Xt` of `Q = 0`!
      obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hP0
      -- Evaluate `Q` at the map sending `Xt ↦ Polynomial.X` and `y ∈ S ↦ Polynomial.C (y : ℂ)` in `Polynomial ℂ`!
      let evalT : MvPolynomial (insert t S : Finset ℂ) ℚ →ₐ[ℚ] Polynomial ℂ :=
        MvPolynomial.aeval fun y : (insert t S : Finset ℂ) =>
          if y.1 = t then Polynomial.X else Polynomial.C (y : ℂ)
      have heval_Q0 : evalT Q = 0 := by rw [hQ0, map_zero]
      have heval_lift : ∀ f : MvPolynomial S ℚ,
          evalT (liftS f) = Polynomial.C (MvPolynomial.aeval (fun y : S => (y : ℂ)) f) := by
        have hhom : (evalT.comp liftS).toRingHom =
            Polynomial.C.comp (MvPolynomial.aeval (R := ℚ) (fun y : S => (y : ℂ))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro q; simp [evalT, liftS]
          · intro y
            have hyt : y.1 ≠ t := fun h => htS (h ▸ y.2)
            simp [evalT, liftS, hyt]
        intro f
        exact congrArg (fun φ : MvPolynomial S ℚ →+* Polynomial ℂ => φ f) hhom
      have heval_Xt : evalT Xt = Polynomial.X := by simp [evalT, Xt]
      have hcoeff_eq : (evalT Q).coeff i₀ =
          ((P.coeff i₀ : F) : ℂ) * MvPolynomial.aeval (fun y : S => (y : ℂ)) D_prod := by
        dsimp only [Q]
        rw [map_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single (⟨i₀, hi₀⟩ : P.support)]
        · rw [map_mul, map_pow, heval_lift, heval_Xt, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
          rw [map_mul, ← hnum_eq i₀ hi₀, mul_assoc, ← map_mul]
          congr 2
          exact Finset.mul_prod_erase P.support.attach (fun j => den j.1 j.2)
            (Finset.mem_attach _ ⟨i₀, hi₀⟩)
        · intro j _ hjne
          rw [map_mul, map_pow, heval_lift, heval_Xt, Polynomial.coeff_C_mul_X_pow,
            ite_eq_right (fun h => hjne (Subtype.ext h.symm))]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      rw [heval_Q0, Polynomial.coeff_zero] at hcoeff_eq
      have hD_ne : MvPolynomial.aeval (fun y : S => (y : ℂ)) D_prod ≠ 0 := by
        dsimp only [D_prod]
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i.1 i.2
      have hPi0_ne : ((P.coeff i₀ : F) : ℂ) ≠ 0 := by
        intro h0
        have : P.coeff i₀ = 0 := Subtype.ext h0
        exact Polynomial.mem_support_iff.mp hi₀ this
      exact mul_ne_zero hPi0_ne hD_ne hcoeff_eq.symm
    -- Now `x ∈ F(t)` and `x` is algebraic over `ℚ` hence over `F`, so `x ∈ F = ℚ(S)`!
    have hx_Ft : x ∈ IntermediateField.adjoin F ({t} : Set ℂ) := by
      have hle : IntermediateField.adjoin ℚ ((insert t S : Finset ℂ) : Set ℂ) ≤
          (IntermediateField.adjoin F ({t} : Set ℂ)).restrictScalars ℚ := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hy
        rcases hy with hyt | hyS
        · rw [hyt]
          exact IntermediateField.subset_adjoin F ({t} : Set ℂ) rfl
        · exact (IntermediateField.adjoin F ({t} : Set ℂ)).algebraMap_mem
            ⟨y, IntermediateField.subset_adjoin ℚ (S : Set ℂ) hyS⟩
      exact hle hx
    have halg_F : IsAlgebraic F x := by
      rcases halg with ⟨R, hR0, hRx⟩
      refine ⟨R.map (algebraMap ℚ F), ?_, ?_⟩
      · exact Polynomial.map_ne_zero hR0
      · simpa [Polynomial.aeval_map_algebraMap] using hRx
    have hx_S : x ∈ IntermediateField.adjoin ℚ (S : Set ℂ) :=
      mem_of_isAlgebraic_adjoin_transcendental ht_trans hx_Ft halg_F
    exact ih hS hx_S halg

/-- Every nonzero algebraic integer `β : ℂ` has a conjugate `α : ℂ` (root of `minpoly ℚ β`) with `1 ≤ ‖α‖`. -/
lemma exists_conjugate_norm_ge_one {β : ℂ} (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0) :
    ∃ α : ℂ, Polynomial.aeval α (minpoly ℚ β) = 0 ∧ 1 ≤ ‖α‖ := by
  -- `minpoly ℤ β` is monic in `ℤ[X]`, and `(minpoly ℤ β).map (Int.castRingHom ℚ) = minpoly ℚ β`!
  let fℤ : Polynomial ℤ := minpoly ℤ β
  have hf_monic : fℤ.Monic := minpoly.monic hβ_int
  have hf_map : fℤ.map (algebraMap ℤ ℚ) = minpoly ℚ β :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int).symm
  have hf_mapℂ : fℤ.map (algebraMap ℤ ℂ) = (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
    rw [← hf_map, Polynomial.map_map]; rfl
  have hf_const_ne : fℤ.coeff 0 ≠ 0 := by
    intro h0
    have hq0 : (minpoly ℚ β).coeff 0 = 0 := by
      rw [← hf_map, Polynomial.coeff_map, h0, map_zero]
    have hX_dvd : Polynomial.X ∣ minpoly ℚ β := Polynomial.X_dvd_iff.mpr hq0
    have hirr : Irreducible (minpoly ℚ β) := minpoly.irreducible (hβ_int.tower_top (R := ℤ) (A := ℚ))
    have hX_irr : Irreducible (Polynomial.X : Polynomial ℚ) := Polynomial.irreducible_X
    rcases hX_dvd with ⟨g, hg⟩
    rcases hirr.isUnit_or_isUnit hg with hXu | hgu
    · exact hX_irr.not_isUnit hXu
    · have hev : Polynomial.aeval β (minpoly ℚ β) = 0 := minpoly.aeval ℚ β
      rw [hg, map_mul, Polynomial.aeval_X] at hev
      have hg_ne : Polynomial.aeval β g ≠ 0 := by
        obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hgu
        simpa using hc.ne_zero
      exact mul_ne_zero hβ_ne hg_ne hev
  -- Over `ℂ`, `fℂ := fℤ.map (algebraMap ℤ ℂ)` splits into linear factors!
  let fℂ : Polynomial ℂ := fℤ.map (algebraMap ℤ ℂ)
  have hfℂ_monic : fℂ.Monic := hf_monic.map _
  have hsplits : fℂ.Splits := IsAlgClosed.splits fℂ
  have hprod_roots : (fℂ.roots.map fun α : ℂ => -α).prod = fℂ.coeff 0 := by
    have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfℂ_monic
      (Polynomial.splits_iff_card_roots.mp hsplits)
    have h2 := congrArg (Polynomial.eval 0) h1
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub] using h2
  have hnorm_mprod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
  have hnorm_prod : (fℂ.roots.map fun α : ℂ => ‖α‖).prod = |(fℤ.coeff 0 : ℝ)| := by
    have h1 := congrArg norm hprod_roots
    rw [hnorm_mprod, Multiset.map_map] at h1
    have h2 : (fℂ.roots.map (norm ∘ fun α : ℂ => -α)) = fℂ.roots.map norm := by
      congr 1; funext α; simp
    rw [h2] at h1
    have h3 : ‖fℂ.coeff 0‖ = |(fℤ.coeff 0 : ℝ)| := by
      simp [fℂ, Polynomial.coeff_map]
    exact h1.trans h3
  have hprod_ge1 : (1 : ℝ) ≤ (fℂ.roots.map fun α : ℂ => ‖α‖).prod := by
    rw [hnorm_prod]
    have h1 : (1 : ℤ) ≤ |fℤ.coeff 0| := Int.one_le_abs hf_const_ne
    exact_mod_cast h1
  -- Therefore some root `α ∈ fℂ.roots` has `1 ≤ ‖α‖`!
  by_contra hall
  push Not at hall
  have hlt1 : (fℂ.roots.map fun α : ℂ => ‖α‖).prod < 1 := by
    have hne : fℂ.roots ≠ 0 := by
      intro h0
      have hcard := Polynomial.splits_iff_card_roots.mp hsplits
      rw [h0, Multiset.card_zero] at hcard
      have hdeg_pos : 0 < (minpoly ℚ β).natDegree :=
        minpoly.natDegree_pos (hβ_int.tower_top (R := ℤ) (A := ℚ))
      have hdeg_eq : fℂ.natDegree = (minpoly ℚ β).natDegree := by
        dsimp only [fℂ]
        rw [hf_mapℂ, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      omega
    obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero hne
    have hmem_le : ∀ α ∈ fℂ.roots, ‖α‖ < 1 := by
      intro α hα
      have hroot : Polynomial.IsRoot fℂ α := Polynomial.isRoot_of_mem_roots hα
      have haev : Polynomial.aeval α (minpoly ℚ β) = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← hf_mapℂ]; exact hroot
      exact hall α haev
    have hsplit : fℂ.roots = α₀ ::ₘ fℂ.roots.erase α₀ := (Multiset.cons_erase hα₀).symm
    have hmult_le1 : ∀ m : Multiset ℂ, (∀ α ∈ m, ‖α‖ ≤ 1) → (m.map fun α : ℂ => ‖α‖).prod ≤ 1 := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simp
      | @cons a s ih =>
        intro hm
        rw [Multiset.map_cons, Multiset.prod_cons]
        have ha : ‖a‖ ≤ 1 := hm a (Multiset.mem_cons_self a s)
        have hs : (s.map fun α : ℂ => ‖α‖).prod ≤ 1 :=
          ih fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        have hs_nn : 0 ≤ (s.map fun α : ℂ => ‖α‖).prod :=
          Multiset.prod_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩; exact norm_nonneg y
        nlinarith [norm_nonneg a]
    have hrest_le1 : ((fℂ.roots.erase α₀).map fun α : ℂ => ‖α‖).prod ≤ 1 :=
      hmult_le1 (fℂ.roots.erase α₀) fun α hα => (hmem_le α (Multiset.mem_of_mem_erase hα)).le
    have hrest_nn : 0 ≤ ((fℂ.roots.erase α₀).map fun α : ℂ => ‖α‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩; exact norm_nonneg y
    have hα0_lt : ‖α₀‖ < 1 := hmem_le α₀ hα₀
    rw [hsplit, Multiset.map_cons, Multiset.prod_cons]
    nlinarith [norm_nonneg α₀]
  linarith

/-- **Subfield conjugate embedding**: given a finite set `E : Finset ℂ` and a nonzero algebraic
integer `β ∈ IntermediateField.adjoin ℚ (E : Set ℂ)`, there exists a `ℚ`-algebra embedding
`φ : IntermediateField.adjoin ℚ (E : Set ℂ) →ₐ[ℚ] ℂ` with `1 ≤ ‖φ ⟨β, hβ_mem⟩‖`. -/
theorem exists_algHom_norm_ge_one_of_isIntegral (E : Finset ℂ)
    {β : ℂ} (hβ_mem : β ∈ IntermediateField.adjoin ℚ (E : Set ℂ))
    (hβ_int : IsIntegral ℤ β) (hβ_ne : β ≠ 0) :
    ∃ φ : IntermediateField.adjoin ℚ (E : Set ℂ) →ₐ[ℚ] ℂ, 1 ≤ ‖φ ⟨β, hβ_mem⟩‖ := by
  classical
  -- Step 1: Pick a conjugate `α : ℂ` of `β` over `ℚ` with `1 ≤ ‖α‖`.
  obtain ⟨α, hα_root, hα_norm⟩ := exists_conjugate_norm_ge_one hβ_int hβ_ne
  -- Step 2: Choose a maximal algebraically independent subset `T ⊆ E` over `ℚ`!
  let valid : Finset (Finset ℂ) :=
    E.powerset.filter fun T => AlgebraicIndependent ℚ (fun x : T => (x : ℂ))
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset E, ?_⟩⟩
    rw [algebraicIndependent_iff]
    intro p hp
    have hconst : p = MvPolynomial.C (p.coeff 0) := by
      ext d
      have hd : d = 0 := Finsupp.ext fun x => False.elim (Finset.notMem_empty x.1 x.2)
      subst hd
      rw [MvPolynomial.coeff_C, ite_eq_left rfl]
    rw [hconst, MvPolynomial.aeval_C] at hp
    have hc0 : p.coeff 0 = 0 := (algebraMap ℚ ℂ).injective (by simpa using hp)
    rw [hconst, hc0, map_zero]
  obtain ⟨T, hT_mem, hT_max⟩ := valid.exists_max_image Finset.card hvalid_ne
  have hT_sub : T ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_indep : AlgebraicIndependent ℚ (fun x : T => (x : ℂ)) := (Finset.mem_filter.mp hT_mem).2
  -- Define `K_T := IntermediateField.adjoin ℚ (T : Set ℂ)` and `L := IntermediateField.adjoin ℚ (E : Set ℂ)`.
  let K_T : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (T : Set ℂ)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (E : Set ℂ)
  have hKT_le_L : K_T ≤ L := IntermediateField.adjoin_le_iff.mpr fun y hy =>
    IntermediateField.subset_adjoin ℚ (E : Set ℂ) (hT_sub hy)
  -- Step 3: Every `x ∈ E` is algebraic over `K_T`, hence `L` is algebraic over `K_T`!
  have hx_alg_KT : ∀ x ∈ E, IsAlgebraic K_T x := by
    intro x hxE
    by_cases hxT : x ∈ T
    · exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin ℚ (T : Set ℂ) hxT⟩ : K_T)
    · -- Since `insert x T ⊆ E` has strictly larger cardinality than `T`, it is NOT algebraically independent over `ℚ`!
      have hnot_indep : ¬ AlgebraicIndependent ℚ (fun y : (insert x T : Finset ℂ) => (y : ℂ)) := by
        intro hind
        have hmem_v : insert x T ∈ valid :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxE hT_sub), hind⟩
        have hle := hT_max (insert x T) hmem_v
        rw [Finset.card_insert_of_notMem hxT] at hle
        omega
      -- Convert a nontrivial `MvPolynomial (insert x T) ℚ` relation into a nonzero `Polynomial K_T` annihilating `x`!
      rw [algebraicIndependent_iff] at hnot_indep
      push Not at hnot_indep
      rcases hnot_indep with ⟨P, hP_eval, hP0⟩
      let toPoly : MvPolynomial (insert x T : Finset ℂ) ℚ →ₐ[ℚ] Polynomial K_T :=
        MvPolynomial.aeval fun y : (insert x T : Finset ℂ) =>
          if hy : y.1 = x then Polynomial.X
          else Polynomial.C ⟨y.1, IntermediateField.subset_adjoin ℚ (T : Set ℂ)
            ((Finset.mem_insert.mp y.2).resolve_left hy)⟩
      refine ⟨toPoly P, ?_, ?_⟩
      · intro h0
        let evalPolyℂ : Polynomial K_T →ₐ[ℚ] Polynomial ℂ :=
          Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℚ K_T ℂ)
        have hcomp_eq : evalPolyℂ (toPoly P) = 0 := by rw [h0, map_zero]
        have hsupp_ne : P.support.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty, MvPolynomial.support_eq_empty] at hne
          exact hP0 hne
        obtain ⟨d₀, hd₀⟩ := hsupp_ne
        let k₀ : ℕ := d₀ ⟨x, Finset.mem_insert_self x T⟩
        let splitMon : ((insert x T : Finset ℂ) →₀ ℕ) → (T →₀ ℕ) :=
          fun d => Finsupp.equivFunOnFinite.symm fun y : T => d ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        let Qk : MvPolynomial T ℚ :=
          ∑ d ∈ P.support.filter (fun d => d ⟨x, Finset.mem_insert_self x T⟩ = k₀),
            MvPolynomial.monomial (splitMon d) (P.coeff d)
        have hQk_ne : Qk ≠ 0 := by
          intro hQ0
          have hcoeff := congrArg (fun q : MvPolynomial T ℚ => q.coeff (splitMon d₀)) hQ0
          dsimp only [Qk] at hcoeff
          rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_sum] at hcoeff
          rw [Finset.sum_eq_single d₀] at hcoeff
          · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
            exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeff
          · intro d hd hdne
            have hdk : d ⟨x, Finset.mem_insert_self x T⟩ = k₀ := (Finset.mem_filter.mp hd).2
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            apply hdne
            ext ⟨y, hy⟩
            rcases Finset.mem_insert.mp hy with rfl | hyT
            · exact hdk
            · have := congrArg (fun f : T →₀ ℕ => f ⟨y, hyT⟩) heq
              simpa [splitMon] using this.symm
          · intro h; exact (h (Finset.mem_filter.mpr ⟨hd₀, rfl⟩)).elim
        have hQk_eval : MvPolynomial.aeval (fun y : T => (y : ℂ)) Qk = (evalPolyℂ (toPoly P)).coeff k₀ := by
          have hP_sum : P = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) :=
            P.as_sum
          conv_rhs => rw [hP_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
          have hterm_P : ∀ d ∈ P.support,
              (evalPolyℂ (toPoly (MvPolynomial.monomial d (P.coeff d)))).coeff k₀ =
                if d ⟨x, Finset.mem_insert_self x T⟩ = k₀ then
                  MvPolynomial.aeval (fun y : T => (y : ℂ)) (MvPolynomial.monomial (splitMon d) (P.coeff d))
                else 0 := by
            intro d _
            rw [MvPolynomial.monomial_eq, map_mul, map_mul]
            have hC : evalPolyℂ (toPoly (MvPolynomial.C (P.coeff d))) =
                Polynomial.C ((P.coeff d : ℚ) : ℂ) := by
              simp [evalPolyℂ, toPoly]
            rw [hC]
            let x_elt : (insert x T : Finset ℂ) := ⟨x, Finset.mem_insert_self x T⟩
            have hprod_split :
                evalPolyℂ (toPoly (d.prod fun i n => MvPolynomial.X i ^ n)) =
                  (Polynomial.X : Polynomial ℂ) ^ (d x_elt) *
                  Polynomial.C (∏ y : T, (y.1 : ℂ) ^ (d ⟨y.1, Finset.mem_insert_of_mem y.2⟩)) := by
              rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => by simp)]
              rw [map_prod, map_prod]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x_elt)]
              congr 1
              · simp [toPoly, evalPolyℂ, x_elt]
              · rw [map_prod]
                symm
                refine Finset.prod_nbij (fun y : T => (⟨y.1, Finset.mem_insert_of_mem y.2⟩ : (insert x T : Finset ℂ)))
                  ?_ ?_ ?_ ?_
                · intro y _
                  exact Finset.mem_erase.mpr
                    ⟨fun h => hxT (by
                      have h' : y.1 = x := congrArg (fun z : (insert x T : Finset ℂ) => z.1) h
                      exact h' ▸ y.2), Finset.mem_univ _⟩
                · intro a _ b _ h
                  exact Subtype.ext (congrArg (fun z : (insert x T : Finset ℂ) => z.1) h)
                · intro z hz
                  rw [Finset.mem_coe] at hz
                  have hzne : z ≠ x_elt := (Finset.mem_erase.mp hz).1
                  have hzT : z.1 ∈ T := (Finset.mem_insert.mp z.2).resolve_left (fun h => hzne (Subtype.ext h))
                  exact ⟨⟨z.1, hzT⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
                · intro y _
                  have hyx : y.1 ≠ x := fun h => hxT (h ▸ y.2)
                  simp [toPoly, evalPolyℂ, hyx]
            rw [hprod_split, ← mul_assoc, mul_comm (Polynomial.C ((P.coeff d : ℚ) : ℂ)),
              mul_assoc, ← map_mul, mul_comm ((Polynomial.X : Polynomial ℂ) ^ (d x_elt)),
              Polynomial.coeff_C_mul_X_pow]
            by_cases hdk : d x_elt = k₀
            · rw [ite_eq_left hdk.symm, ite_eq_left hdk]
              rw [MvPolynomial.monomial_eq, map_mul]
              rw [Finsupp.prod_of_support_subset (splitMon d) (Finset.subset_univ _) _ (fun _ _ => by simp)]
              rw [map_prod]
              simp only [MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow]
              congr 1
            · rw [ite_eq_right (Ne.symm hdk), ite_eq_right hdk]
          rw [Finset.sum_congr rfl hterm_P, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          dsimp only [Qk]
          rw [map_sum]
        rw [hcomp_eq, Polynomial.coeff_zero] at hQk_eval
        exact hQk_ne (hT_indep (by rw [map_zero]; exact hQk_eval))
      · have hcomp : (Polynomial.aeval (R := K_T) x).toRingHom.comp toPoly.toRingHom =
            (MvPolynomial.aeval (R := ℚ) (fun y : (insert x T : Finset ℂ) => (y : ℂ))).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro q; simp [toPoly]
          · intro y
            by_cases hy : y.1 = x
            · simp [toPoly, hy]
            · simp [toPoly, hy]
        have := congrArg (fun f : MvPolynomial (insert x T : Finset ℂ) ℚ →+* ℂ => f P) hcomp
        simpa [hP_eval] using this
  -- Step 4: `minpoly ℚ β` remains irreducible over `K_T`, hence `minpoly K_T β = (minpoly ℚ β).map (algebraMap ℚ K_T)`!
  have hβ_intℚ : IsIntegral ℚ β := hβ_int.tower_top (R := ℤ) (A := ℚ)
  have hmin_KT : minpoly K_T β = (minpoly ℚ β).map (algebraMap ℚ K_T) := by
    have hmonic_q : ((minpoly ℚ β).map (algebraMap ℚ K_T)).Monic := (minpoly.monic hβ_intℚ).map _
    have haev_KT : Polynomial.aeval β ((minpoly ℚ β).map (algebraMap ℚ K_T)) = 0 := by
      simp [Polynomial.aeval_map_algebraMap]
    have hdvd : minpoly K_T β ∣ (minpoly ℚ β).map (algebraMap ℚ K_T) :=
      minpoly.dvd K_T β haev_KT
    have hβ_intKT : IsIntegral K_T β := hβ_intℚ.tower_top (R := ℚ) (A := K_T)
    let pKT := minpoly K_T β
    have hpKT_monic : pKT.Monic := minpoly.monic hβ_intKT
    have hpKT_coeff_rat : ∀ i : ℕ, ∃ q : ℚ, (q : ℂ) = (pKT.coeff i : ℂ) := by
      let pℂ : Polynomial ℂ := pKT.map (algebraMap K_T ℂ)
      let fℂ : Polynomial ℂ := (minpoly ℚ β).map (algebraMap ℚ ℂ)
      have hpℂ_monic : pℂ.Monic := hpKT_monic.map _
      have hpℂ_dvd : pℂ ∣ fℂ := by
        have h1 := Polynomial.map_dvd (algebraMap K_T ℂ) hdvd
        rw [Polynomial.map_map] at h1
        have hcomp : (algebraMap K_T ℂ).comp (algebraMap ℚ K_T) = algebraMap ℚ ℂ := rfl
        rw [hcomp] at h1
        exact h1
      have hfℂ_ne : fℂ ≠ 0 := (minpoly.monic hβ_intℚ).map (algebraMap ℚ ℂ) |>.ne_zero
      have hroot_alg : ∀ r ∈ pℂ.roots, IsAlgebraic ℚ r := by
        intro r hr
        have hr_f : r ∈ fℂ.roots := Multiset.mem_of_le (Polynomial.roots.le_of_dvd hfℂ_ne hpℂ_dvd) hr
        have hroot_f : Polynomial.IsRoot fℂ r := Polynomial.isRoot_of_mem_roots hr_f
        exact ⟨minpoly ℚ β, (minpoly.monic hβ_intℚ).ne_zero, by
          rwa [Polynomial.aeval_def, ← Polynomial.eval_map]⟩
      have hsplits_p : pℂ.Splits := IsAlgClosed.splits pℂ
      have hpℂ_eq : pℂ = (pℂ.roots.map fun r : ℂ => Polynomial.X - Polynomial.C r).prod :=
        (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpℂ_monic
          (Polynomial.splits_iff_card_roots.mp hsplits_p)).symm
      have hcoeff_alg : ∀ m : Multiset ℂ, (∀ r ∈ m, IsIntegral ℚ r) →
          ∀ j : ℕ, IsIntegral ℚ ((m.map fun r : ℂ => Polynomial.X - Polynomial.C r).prod.coeff j) := by
        intro m
        induction m using Multiset.induction_on with
        | empty =>
          intro _ j
          simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
          split_ifs
          · exact isIntegral_one
          · exact isIntegral_zero
        | @cons a s ih =>
          intro hm j
          rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul]
          have ha : IsIntegral ℚ a := hm a (Multiset.mem_cons_self a s)
          have hs : ∀ j, IsIntegral ℚ ((s.map fun r : ℂ => Polynomial.X - Polynomial.C r).prod.coeff j) :=
            ih fun r hr => hm r (Multiset.mem_cons_of_mem hr)
          refine IsIntegral.sub ?_ (ha.mul (hs j))
          cases j with
          | zero => rw [Polynomial.coeff_X_mul_zero]; exact isIntegral_zero
          | succ j => rw [Polynomial.coeff_X_mul]; exact hs j
      intro i
      have hi_int : IsIntegral ℚ (pℂ.coeff i) := by
        rw [hpℂ_eq]
        exact hcoeff_alg pℂ.roots (fun r hr => (hroot_alg r hr).isIntegral) i
      have hpi_eq : pℂ.coeff i = (pKT.coeff i : ℂ) := by simp [pℂ]
      rw [hpi_eq] at hi_int
      exact mem_rat_of_isAlgebraic_adjoin_algIndep T hT_indep (pKT.coeff i).2 hi_int.isAlgebraic
    -- Lift `pKT` to `pℚ : Polynomial ℚ` with `pℚ.map (algebraMap ℚ K_T) = pKT`!
    choose q_coeff hq_coeff using hpKT_coeff_rat
    let pℚ : Polynomial ℚ := ∑ i ∈ Finset.range (pKT.natDegree + 1), Polynomial.monomial i (q_coeff i)
    have hpℚ_map : pℚ.map (algebraMap ℚ K_T) = pKT := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
      rw [Polynomial.coeff_map]
      by_cases hi : i < pKT.natDegree + 1
      · have hc : pℚ.coeff i = q_coeff i := by
          dsimp only [pℚ]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Polynomial.coeff_monomial, hji]
          · intro h; exact absurd (Finset.mem_range.mpr hi) h
        rw [hc]
        apply Subtype.ext
        exact hq_coeff i
      · have hgt : pKT.natDegree < i := by omega
        have hc0 : pKT.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        have hcℚ : pℚ.coeff i = 0 := by
          dsimp only [pℚ]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj_lt : j < pKT.natDegree + 1 := Finset.mem_range.mp hj
          simp [Polynomial.coeff_monomial, show j ≠ i by omega]
        rw [hcℚ, map_zero, hc0]
    have hpℚ_aev : Polynomial.aeval β pℚ = 0 := by
      have h1 : Polynomial.aeval β pKT = 0 := minpoly.aeval K_T β
      rw [← hpℚ_map, Polynomial.aeval_map_algebraMap] at h1
      exact h1
    have hdvd_q : minpoly ℚ β ∣ pℚ := minpoly.dvd ℚ β hpℚ_aev
    have hdvd_back : (minpoly ℚ β).map (algebraMap ℚ K_T) ∣ pKT := by
      rw [← hpℚ_map]; exact Polynomial.map_dvd (algebraMap ℚ K_T) hdvd_q
    exact Polynomial.eq_of_monic_of_associated hpKT_monic hmonic_q
      (associated_of_dvd_dvd hdvd hdvd_back)
  -- Step 5: Build `ψ₁ : K_T⟮β⟯ →ₐ[K_T] ℂ` sending `β ↦ α`, then lift to `L` via `IsAlgClosed.lift`!
  let K_Tβ : IntermediateField K_T ℂ := IntermediateField.adjoin K_T ({β} : Set ℂ)
  have hβ_intKT : IsIntegral K_T β := hβ_intℚ.tower_top (R := ℚ) (A := K_T)
  have hα_root_KT : Polynomial.aeval α (minpoly K_T β) = 0 := by
    rw [hmin_KT, Polynomial.aeval_map_algebraMap]; exact hα_root
  let e_adjoin : AdjoinRoot (minpoly K_T β) ≃ₐ[K_T] K_Tβ :=
    IntermediateField.adjoinRootEquivAdjoin K_T hβ_intKT
  let lift_root : AdjoinRoot (minpoly K_T β) →ₐ[K_T] ℂ :=
    AdjoinRoot.liftAlgHom (minpoly K_T β) (IsScalarTower.toAlgHom K_T K_T ℂ) α
      (by simpa [Polynomial.aeval_def] using hα_root_KT)
  let ψ₁ : K_Tβ →ₐ[K_T] ℂ := lift_root.comp e_adjoin.symm.toAlgHom
  have hψ₁_β : ψ₁ ⟨β, IntermediateField.mem_adjoin_simple_self K_T β⟩ = α := by
    have hgen : e_adjoin (AdjoinRoot.root (minpoly K_T β)) =
        ⟨β, IntermediateField.mem_adjoin_simple_self K_T β⟩ :=
      IntermediateField.adjoinRootEquivAdjoin_apply_root K_T hβ_intKT
    dsimp only [ψ₁]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hgen, AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  -- View `L` as an intermediate field over `K_Tβ` (since `K_T ≤ L` and `β ∈ L`), algebraic over `K_Tβ`!
  let L_KT : IntermediateField K_T ℂ := IntermediateField.adjoin K_T (E : Set ℂ)
  have hL_eq : (L_KT : Set ℂ) = (L : Set ℂ) := by
    have h1 : L_KT.restrictScalars ℚ = L := by
      apply le_antisymm
      · intro x hx
        have hsub : L_KT ≤ IntermediateField.extendScalars hKT_le_L := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          exact IntermediateField.subset_adjoin ℚ (E : Set ℂ) hy
        exact hsub hx
      · rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin K_T (E : Set ℂ) hy
    exact congrArg SetLike.coe h1
  have hmem_LKT : ∀ {z : ℂ}, z ∈ L → z ∈ L_KT := fun {z} hz => (Set.ext_iff.mp hL_eq z).mpr hz
  have hKTβ_le_LKT : K_Tβ ≤ L_KT := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact hmem_LKT hβ_mem
  let L_over : IntermediateField K_Tβ ℂ := IntermediateField.extendScalars hKTβ_le_LKT
  have hL_alg : Algebra.IsAlgebraic K_T L_KT :=
    IntermediateField.isAlgebraic_adjoin (fun x hx => (hx_alg_KT x hx).isIntegral)
  have hLover_alg : Algebra.IsAlgebraic K_Tβ L_over := by
    constructor
    intro x
    have hx_KT : IsAlgebraic K_T (⟨x.1, x.2⟩ : L_KT) := hL_alg.isAlgebraic ⟨x.1, x.2⟩
    rcases hx_KT with ⟨P, hP0, hPx⟩
    refine ⟨P.map (algebraMap K_T K_Tβ), Polynomial.map_ne_zero hP0, ?_⟩
    apply Subtype.ext
    have hval1 : Polynomial.aeval x.1 P = 0 := by
      have h1 := Polynomial.aeval_algHom_apply L_KT.val (⟨x.1, x.2⟩ : L_KT) P
      have h2 : L_KT.val (Polynomial.aeval (⟨x.1, x.2⟩ : L_KT) P) = 0 := by
        rw [hPx, map_zero]
      exact h1.trans h2
    have hval2 := Polynomial.aeval_algHom_apply L_over.val x (P.map (algebraMap K_T K_Tβ))
    change L_over.val (Polynomial.aeval x (P.map (algebraMap K_T K_Tβ))) = 0
    rw [← hval2, Polynomial.aeval_map_algebraMap]
    exact hval1
  -- Equip `ℂ` with `Algebra K_Tβ ℂ` via `ψ₁`, and apply `IsAlgClosed.lift`!
  let _ : Algebra K_Tβ ℂ := ψ₁.toRingHom.toAlgebra
  have _ : Algebra.IsAlgebraic K_Tβ L_over := hLover_alg
  let ψ_lift : L_over →ₐ[K_Tβ] ℂ := IsAlgClosed.lift
  -- Compose with `L ≃ₐ[ℚ] L_over` to get `φ : L →ₐ[ℚ] ℂ`!
  let φ : L →ₐ[ℚ] ℂ :=
    { toFun := fun x => ψ_lift ⟨x.1, hmem_LKT x.2⟩
      map_one' := by exact map_one ψ_lift
      map_mul' := fun x y => by exact map_mul ψ_lift ⟨x.1, hmem_LKT x.2⟩ ⟨y.1, hmem_LKT y.2⟩
      map_zero' := by exact map_zero ψ_lift
      map_add' := fun x y => by exact map_add ψ_lift ⟨x.1, hmem_LKT x.2⟩ ⟨y.1, hmem_LKT y.2⟩
      commutes' := fun q => by
        have hq_KTβ : (⟨((algebraMap ℚ L q : L) : ℂ), hmem_LKT (algebraMap ℚ L q).2⟩ : L_over) =
            algebraMap K_Tβ L_over ⟨(q : ℂ), K_Tβ.algebraMap_mem ⟨(q : ℂ), K_T.algebraMap_mem q⟩⟩ := rfl
        rw [hq_KTβ, ψ_lift.commutes]
        change ψ₁ ⟨(q : ℂ), K_Tβ.algebraMap_mem ⟨(q : ℂ), K_T.algebraMap_mem q⟩⟩ = (q : ℂ)
        have hq_K : (⟨(q : ℂ), K_Tβ.algebraMap_mem ⟨(q : ℂ), K_T.algebraMap_mem q⟩⟩ : K_Tβ) =
            algebraMap K_T K_Tβ ⟨(q : ℂ), K_T.algebraMap_mem q⟩ := rfl
        rw [hq_K, ψ₁.commutes]
        rfl }
  refine ⟨φ, ?_⟩
  have hφβ : φ ⟨β, hβ_mem⟩ = α := by
    have hβ_eq : (⟨β, hmem_LKT hβ_mem⟩ : L_over) =
        algebraMap K_Tβ L_over ⟨β, IntermediateField.mem_adjoin_simple_self K_T β⟩ := rfl
    change ψ_lift ⟨β, hmem_LKT hβ_mem⟩ = α
    rw [hβ_eq, ψ_lift.commutes]
    exact hψ₁_β
  rw [hφβ]
  exact hα_norm

/-! ## Section 6: Graded-Lex Monomial Support Bound & Squarefree Trace Determinant Extraction -/

/-- Monomials of total degree at most `D` in `M` variables. -/
abbrev MonLe (M D : ℕ) := {α : Fin M → ℕ // ∑ s : Fin M, α s ≤ D}

noncomputable instance instFintypeMonLe (M D : ℕ) : Fintype (MonLe M D) := by
  classical
  let box : Finset (Fin M → ℕ) := Fintype.piFinset fun _ : Fin M => Finset.range (D + 1)
  refine Fintype.subtype (box.filter fun α => ∑ s : Fin M, α s ≤ D) ?_
  intro α
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, box]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun s => ?_, hsum⟩
    have hle : α s ≤ ∑ r : Fin M, α r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    exact Nat.lt_succ_of_le (hle.trans hsum)

/-- Graded lexicographic strict order on `Fin M → ℕ`: compare total degree first,
then the first coordinate where they differ. -/
def grLex (M : ℕ) (α β : Fin M → ℕ) : Prop :=
  (∑ s : Fin M, α s < ∑ s : Fin M, β s) ∨
    ((∑ s : Fin M, α s = ∑ s : Fin M, β s) ∧
      ∃ i : Fin M, (∀ j : Fin M, j < i → α j = β j) ∧ α i < β i)

lemma grLex_irrefl {M : ℕ} (α : Fin M → ℕ) : ¬ grLex M α α := by
  rintro (h | ⟨_, i, _, hi⟩) <;> omega

lemma grLex_trans {M : ℕ} {α β γ : Fin M → ℕ}
    (h1 : grLex M α β) (h2 : grLex M β γ) : grLex M α γ := by
  rcases h1 with hlt1 | ⟨heq1, i1, hpre1, hi1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h2 with hlt2 | ⟨heq2, i2, hpre2, hi2⟩
    · exact Or.inl (heq1.symm ▸ hlt2)
    · refine Or.inr ⟨heq1.trans heq2, ?_⟩
      rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
      · refine ⟨i1, fun j hj => (hpre1 j hj).trans (hpre2 j (lt_trans hj hlt)), ?_⟩
        rw [← hpre2 i1 hlt]; exact hi1
      · refine ⟨i1, fun j hj => (hpre1 j hj).trans (hpre2 j hj), lt_trans hi1 hi2⟩
      · refine ⟨i2, fun j hj => (hpre1 j (lt_trans hj hgt)).trans (hpre2 j hj), ?_⟩
        rw [hpre1 i2 hgt]; exact hi2

lemma grLex_total {M : ℕ} (α β : Fin M → ℕ) (hne : α ≠ β) :
    grLex M α β ∨ grLex M β α := by
  classical
  rcases lt_trichotomy (∑ s : Fin M, α s) (∑ s : Fin M, β s) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hdiff : (Finset.univ.filter fun i : Fin M => α i ≠ β i).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; funext i
      by_contra hne_i
      have : i ∈ Finset.univ.filter (fun i : Fin M => α i ≠ β i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩
      rw [hempty] at this; exact Finset.notMem_empty i this
    let i₀ := (Finset.univ.filter fun i : Fin M => α i ≠ β i).min' hdiff
    have hi₀_ne : α i₀ ≠ β i₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff)).2
    have hpre : ∀ j : Fin M, j < i₀ → α j = β j := by
      intro j hj
      by_contra hne_j
      have hj_mem : j ∈ Finset.univ.filter (fun i : Fin M => α i ≠ β i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
      have hle := Finset.min'_le _ j hj_mem
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
    · exact Or.inl (Or.inr ⟨heq, i₀, hpre, hlt⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, i₀, fun j hj => (hpre j hj).symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

lemma grLex_add_right {M : ℕ} {α β δ : Fin M → ℕ} (h : grLex M α β) :
    grLex M (fun s => α s + δ s) (fun s => β s + δ s) := by
  rcases h with hlt | ⟨heq, i, hpre, hi⟩
  · left
    simp only [Finset.sum_add_distrib]
    omega
  · right
    refine ⟨by simp only [Finset.sum_add_distrib]; omega, i,
      fun j hj => by dsimp only; rw [hpre j hj], by dsimp only; omega⟩

/-- Stars-and-bars count: the number of tuples `α : Fin j → ℕ` with `∀ r, 1 ≤ α r` and `∑ r, α r ≤ D`
equals `D.choose j`. -/
private lemma card_pos_tuples_sum_le (j D : ℕ) :
    (Finset.univ.filter (fun α : MonLe j D => ∀ r : Fin j, 1 ≤ α.1 r)).card = D.choose j := by
  classical
  -- Biject with `D.powersetCard j` via prefix sums `r ↦ (∑_{s ≤ r} α s) - 1 ∈ Fin D`!
  let S := Finset.univ.filter (fun α : MonLe j D => ∀ r : Fin j, 1 ≤ α.1 r)
  let T := (Finset.univ : Finset (Fin D)).powersetCard j
  have hT_card : T.card = D.choose j := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hT_card]
  -- Map `α ∈ S` to the set of `j` strictly increasing prefix sums `{∑_{s ≤ r} α s - 1 | r : Fin j} ⊆ Fin D`!
  let psum : (Fin j → ℕ) → Fin j → ℕ := fun f r =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin j => s ≤ r), f s
  have hpsum_mono : ∀ (f : Fin j → ℕ), (∀ r, 1 ≤ f r) → StrictMono (psum f) := by
    intro f hf a b hab
    dsimp only [psum]
    have hsub : Finset.univ.filter (fun s : Fin j => s ≤ a) ⊂
        Finset.univ.filter (fun s : Fin j => s ≤ b) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
          fun h => not_le_of_gt hab (Finset.mem_filter.mp h).2⟩
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hs).2 hab.le⟩
    have h1 := Finset.sum_lt_sum_of_subset (s := Finset.univ.filter fun s : Fin j => s ≤ a)
      (t := Finset.univ.filter fun s : Fin j => s ≤ b) (f := f) hsub.1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      (fun h => not_le_of_gt hab (Finset.mem_filter.mp h).2)
      (by have := hf b; omega)
      (fun _ _ _ => Nat.zero_le _)
    exact h1
  have hpsum_pos : ∀ (f : Fin j → ℕ), (∀ r, 1 ≤ f r) → ∀ r : Fin j, 1 ≤ psum f r := by
    intro f hf r
    have hle : f r ≤ psum f r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    have := hf r; omega
  have hpsum_le : ∀ (α : MonLe j D) (r : Fin j), psum α.1 r ≤ D := by
    intro α r
    calc psum α.1 r ≤ ∑ s : Fin j, α.1 s :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ D := α.2
  let toSet : S → Finset (Fin D) := fun α =>
    Finset.univ.image fun r : Fin j =>
      ⟨psum α.1.1 r - 1, by
        have h1 := hpsum_pos α.1.1 (Finset.mem_filter.mp α.2).2 r
        have h2 := hpsum_le α.1 r
        omega⟩
  have hcard_S : S.card = Fintype.card S := (Fintype.card_coe S).symm
  rw [hcard_S]
  have hcard_T : T.card = Fintype.card T := (Fintype.card_coe T).symm
  rw [hcard_T]
  -- Build bijection `S ≃ T`!
  have htoSet_mem : ∀ α : S, toSet α ∈ T := by
    intro α
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin j
    · intro a b hab
      have hval : psum α.1.1 a - 1 = psum α.1.1 b - 1 := congrArg Fin.val hab
      have ha1 := hpsum_pos α.1.1 (Finset.mem_filter.mp α.2).2 a
      have hb1 := hpsum_pos α.1.1 (Finset.mem_filter.mp α.2).2 b
      exact (hpsum_mono α.1.1 (Finset.mem_filter.mp α.2).2).injective (by omega)
  have htoSet_inj : Function.Injective (fun α : S => (⟨toSet α, htoSet_mem α⟩ : T)) := by
    intro α₁ α₂ hEq
    have hset : toSet α₁ = toSet α₂ := congrArg Subtype.val hEq
    -- Since both are images of strictly monotone maps `Fin j → Fin D` with the same image, the maps are equal!
    let f₁ : Fin j → Fin D := fun r => ⟨psum α₁.1.1 r - 1, by
      have h1 := hpsum_pos α₁.1.1 (Finset.mem_filter.mp α₁.2).2 r
      have h2 := hpsum_le α₁.1 r; omega⟩
    let f₂ : Fin j → Fin D := fun r => ⟨psum α₂.1.1 r - 1, by
      have h1 := hpsum_pos α₂.1.1 (Finset.mem_filter.mp α₂.2).2 r
      have h2 := hpsum_le α₂.1 r; omega⟩
    have hf₁_sm : StrictMono f₁ := fun a b hab => by
      change psum α₁.1.1 a - 1 < psum α₁.1.1 b - 1
      have h1 := hpsum_pos α₁.1.1 (Finset.mem_filter.mp α₁.2).2 a
      have hlt := hpsum_mono α₁.1.1 (Finset.mem_filter.mp α₁.2).2 hab
      omega
    have hf₂_sm : StrictMono f₂ := fun a b hab => by
      change psum α₂.1.1 a - 1 < psum α₂.1.1 b - 1
      have h1 := hpsum_pos α₂.1.1 (Finset.mem_filter.mp α₂.2).2 a
      have hlt := hpsum_mono α₂.1.1 (Finset.mem_filter.mp α₂.2).2 hab
      omega
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext x
      have h1 : x ∈ Set.range f₁ ↔ x ∈ toSet α₁ := by simp [toSet, f₁]
      have h2 : x ∈ Set.range f₂ ↔ x ∈ toSet α₂ := by simp [toSet, f₂]
      rw [h1, h2, hset]
    have hf_eq : f₁ = f₂ := hf₁_sm.range_inj_of_wellFoundedLT hf₂_sm |>.mp hrange
    -- Recover `α r` from `psum α r` by strong induction on `r.1`!
    have hpsum_eq : ∀ r : Fin j, psum α₁.1.1 r = psum α₂.1.1 r := by
      intro r
      have hval := congrArg Fin.val (congrFun hf_eq r)
      have h1 := hpsum_pos α₁.1.1 (Finset.mem_filter.mp α₁.2).2 r
      have h2 := hpsum_pos α₂.1.1 (Finset.mem_filter.mp α₂.2).2 r
      dsimp only [f₁, f₂] at hval; omega
    apply Subtype.ext; apply Subtype.ext; funext r
    have hsplit : ∀ (r' : Fin j) (f : Fin j → ℕ), psum f r' =
        f r' + ∑ s ∈ Finset.univ.filter (fun s : Fin j => s < r'), f s := by
      intro r' f
      dsimp only [psum]
      have hflt : Finset.univ.filter (fun s : Fin j => s ≤ r') =
          insert r' (Finset.univ.filter fun s : Fin j => s < r') := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt.trans (by tauto)
      rw [hflt, Finset.sum_insert (by simp)]
    have hind : ∀ n (hn : n < j), α₁.1.1 ⟨n, hn⟩ = α₂.1.1 ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have h1 := hpsum_eq ⟨n, hn⟩
        rw [hsplit, hsplit] at h1
        have hsum_eq : (∑ s ∈ Finset.univ.filter (fun s : Fin j => s < ⟨n, hn⟩), α₁.1.1 s) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin j => s < ⟨n, hn⟩), α₂.1.1 s :=
          Finset.sum_congr rfl fun s hs => ih s.1 (Finset.mem_filter.mp hs).2 s.2
        omega
    exact hind r.1 r.2
  have htoSet_surj : Function.Surjective (fun α : S => (⟨toSet α, htoSet_mem α⟩ : T)) := by
    intro ⟨A, hA⟩
    have hA_card : A.card = j := (Finset.mem_powersetCard.mp hA).2
    let e := A.orderEmbOfFin hA_card
    let f : Fin j → ℕ := fun r =>
      if h : r.1 = 0 then (e r).1 + 1 else (e r).1 - (e ⟨r.1 - 1, by omega⟩).1
    have hf_pos : ∀ r : Fin j, 1 ≤ f r := by
      intro r
      by_cases h0 : r.1 = 0
      · simp [f, h0]
      · simp only [f, dite_eq_right h0]
        have hlt : (⟨r.1 - 1, by omega⟩ : Fin j) < r := by
          change r.1 - 1 < r.1; omega
        have he_lt : (e ⟨r.1 - 1, by omega⟩).1 < (e r).1 := e.strictMono hlt
        omega
    have hpsum_f : ∀ r : Fin j, psum f r = (e r).1 + 1 := by
      have hind : ∀ n (hn : n < j), psum f ⟨n, hn⟩ = (e ⟨n, hn⟩).1 + 1 := by
        intro n
        induction n with
        | zero =>
          intro hn
          have hflt : Finset.univ.filter (fun s : Fin j => s ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_def, Fin.ext_iff]; omega
          simp [psum, hflt, f]
        | succ n ih =>
          intro hn
          have hflt : Finset.univ.filter (fun s : Fin j => s ≤ ⟨n + 1, hn⟩) =
              insert ⟨n + 1, hn⟩ (Finset.univ.filter fun s : Fin j => s ≤ ⟨n, by omega⟩) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def, Fin.ext_iff]; omega
          have hnot : (⟨n + 1, hn⟩ : Fin j) ∉ Finset.univ.filter (fun s : Fin j => s ≤ ⟨n, by omega⟩) := by
            simp [Fin.le_def]
          dsimp only [psum]
          rw [hflt, Finset.sum_insert hnot]
          have hprev := ih (by omega)
          dsimp only [psum] at hprev
          rw [hprev]
          have hf_s : f ⟨n + 1, hn⟩ = (e ⟨n + 1, hn⟩).1 - (e ⟨n, by omega⟩).1 := by
            simp [f]
          rw [hf_s]
          have hlt : (e ⟨n, by omega⟩).1 < (e ⟨n + 1, hn⟩).1 :=
            e.strictMono (show (⟨n, by omega⟩ : Fin j) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
          omega
      intro r; exact hind r.1 r.2
    have hf_sum : ∑ r : Fin j, f r ≤ D := by
      cases j with
      | zero => simp
      | succ j' =>
        have htop : (Finset.univ : Finset (Fin (j' + 1))) =
            Finset.univ.filter (fun s : Fin (j' + 1) => s ≤ ⟨j', Nat.lt_succ_self j'⟩) := by
          ext s; simp [Fin.le_def]; omega
        rw [htop]
        have hp := hpsum_f ⟨j', Nat.lt_succ_self j'⟩
        dsimp only [psum] at hp
        rw [hp]
        exact (e ⟨j', Nat.lt_succ_self j'⟩).2
    let α : S := ⟨⟨f, hf_sum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_pos⟩⟩
    refine ⟨α, Subtype.ext ?_⟩
    ext x
    simp only [toSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      have heq : (⟨psum f r - 1, by have h1 := hpsum_f r; have h2 := (e r).2; omega⟩ : Fin D) = e r := by
        apply Fin.ext; dsimp only; rw [hpsum_f r]; omega
      rw [heq]
      exact A.orderEmbOfFin_mem hA_card r
    · intro hxA
      have hrng : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxA
      rcases hrng with ⟨r, rfl⟩
      refine ⟨r, Fin.ext ?_⟩
      dsimp only; rw [hpsum_f r]; omega
  exact Fintype.card_of_bijective ⟨htoSet_inj, htoSet_surj⟩

/-- Total number of monomials `α : MonLe M D` with support size at most `v` is at most
`∑ j ∈ Finset.range (v + 1), M.choose j * D.choose j`. -/
private lemma card_monLe_support_le (M D v : ℕ) :
    (Finset.univ.filter (fun α : MonLe M D => (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0).card ≤ v)).card ≤
      ∑ j ∈ Finset.range (v + 1), M.choose j * D.choose j := by
  classical
  -- Partition by `j = |supp α| ∈ range (v + 1)`!
  have hpart : (Finset.univ.filter (fun α : MonLe M D =>
      (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0).card ≤ v)).card =
      ∑ j ∈ Finset.range (v + 1),
        (Finset.univ.filter (fun α : MonLe M D =>
          (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0).card = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨_, Nat.lt_succ_of_le h, rfl⟩, fun ⟨j, hj, hEq⟩ => by omega⟩
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro α _ h1 h2; exact hne (h1.symm.trans h2)
  rw [hpart]
  refine Finset.sum_le_sum fun j _ => ?_
  -- Partition by the support set `I ∈ powersetCard j (Fin M)`!
  have hpartI : (Finset.univ.filter (fun α : MonLe M D =>
      (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0).card = j)).card =
      ∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
        (Finset.univ.filter (fun α : MonLe M D =>
          (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0) = I)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_powersetCard]
      constructor
      · intro h; exact ⟨_, ⟨Finset.subset_univ _, h⟩, rfl⟩
      · rintro ⟨I, ⟨_, hI⟩, hEq⟩; rw [hEq, hI]
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro α _ h1 h2; exact hne (h1.symm.trans h2)
  rw [hpartI]
  have heach : ∀ I ∈ (Finset.univ : Finset (Fin M)).powersetCard j,
      (Finset.univ.filter (fun α : MonLe M D =>
        (Finset.univ.filter fun s : Fin M => α.1 s ≠ 0) = I)).card = D.choose j := by
    intro I hI
    have hIc : I.card = j := (Finset.mem_powersetCard.mp hI).2
    let e := I.orderEmbOfFin hIc
    rw [← card_pos_tuples_sum_le j D]
    refine Finset.card_nbij (fun α : MonLe M D =>
        (⟨fun r : Fin j => α.1 (e r), by
          calc ∑ r : Fin j, α.1 (e r)
            _ = ∑ s ∈ I, α.1 s := by
                refine Finset.sum_nbij (fun r => e r)
                  (fun r _ => Finset.mem_coe.mpr (I.orderEmbOfFin_mem hIc r))
                  (fun _ _ _ _ h => e.injective h)
                  (fun s hs => by
                    rw [Finset.mem_coe] at hs
                    have : s ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hs
                    rcases this with ⟨r, rfl⟩; exact ⟨r, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
                  (fun _ _ => rfl)
            _ ≤ ∑ s : Fin M, α.1 s := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ ≤ D := α.2⟩ : MonLe j D)) ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_coe] at hα ⊢
      have hsupp : Finset.univ.filter (fun s : Fin M => α.1 s ≠ 0) = I := (Finset.mem_filter.mp hα).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun r => ?_⟩
      have hmem : e r ∈ Finset.univ.filter (fun s : Fin M => α.1 s ≠ 0) := by
        rw [hsupp]; exact I.orderEmbOfFin_mem hIc r
      have hne0 := (Finset.mem_filter.mp hmem).2
      dsimp only; omega
    · intro α₁ hα₁ α₂ hα₂ hEq
      rw [Finset.mem_coe] at hα₁ hα₂
      have hsupp₁ := (Finset.mem_filter.mp hα₁).2
      have hsupp₂ := (Finset.mem_filter.mp hα₂).2
      apply Subtype.ext; funext s
      by_cases hsI : s ∈ I
      · have hrng : s ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hsI
        rcases hrng with ⟨r, rfl⟩
        exact congrFun (congrArg Subtype.val hEq) r
      · have h1 : α₁.1 s = 0 := by
          by_contra hne
          exact hsI (hsupp₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have h2 : α₂.1 s = 0 := by
          by_contra hne
          exact hsI (hsupp₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [h1, h2]
    · intro β hβ
      rw [Finset.mem_coe] at hβ
      have hβpos : ∀ r : Fin j, 1 ≤ β.1 r := (Finset.mem_filter.mp hβ).2
      have hmem_rng : ∀ {s : Fin M}, s ∈ I → s ∈ Set.range e := fun hs => by
        rw [Finset.range_orderEmbOfFin]; exact hs
      let f : Fin M → ℕ := fun s =>
        if hs : s ∈ I then β.1 (hmem_rng hs).choose else 0
      have hf_on : ∀ r : Fin j, f (e r) = β.1 r := by
        intro r
        have hmem : e r ∈ I := I.orderEmbOfFin_mem hIc r
        simp only [f, dite_eq_left hmem]
        have heq : (hmem_rng hmem).choose = r :=
          e.injective (hmem_rng hmem).choose_spec
        rw [heq]
      have hf_sum : ∑ s : Fin M, f s ≤ D := by
        have h1 : ∑ s : Fin M, f s = ∑ s ∈ I, f s := by
          symm
          refine Finset.sum_subset (Finset.subset_univ I) fun s _ hsI => by simp [f, hsI]
        rw [h1]
        have h2 : ∑ s ∈ I, f s = ∑ r : Fin j, β.1 r := by
          symm
          refine Finset.sum_nbij (fun r => e r)
            (fun r _ => Finset.mem_coe.mpr (I.orderEmbOfFin_mem hIc r))
            (fun _ _ _ _ h => e.injective h)
            (fun s hs => by
              rw [Finset.mem_coe] at hs
              have : s ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hs
              rcases this with ⟨r, rfl⟩; exact ⟨r, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
            (fun r _ => (hf_on r).symm)
        rw [h2]; exact β.2
      refine ⟨⟨f, hf_sum⟩, ?_, Subtype.ext (funext hf_on)⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hsI : s ∈ I
      · simp only [hsI, iff_true]
        have hrng : s ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hsI
        rcases hrng with ⟨r, rfl⟩
        rw [hf_on r]; have := hβpos r; omega
      · simp [f, hsI]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Graded-lex squarefree trace extraction** (Appendix A, `.tex:852–875`):
Given `X` of cardinality `2^t` (`1 ≤ t`), `m` complex coordinate functions `z : Fin m → X → ℂ`
such that every function `X → ℂ` lies in the `ℂ`-span of degree-`≤ 2t` monomials in the `2m`
functions `{z_r, conj(z_r)}`, there exists `v : ℕ` with:
1. `2^t ≤ ∑ j ∈ range (v + 1), (2 * m).choose j * (2 * t).choose j`, and
2. a subset of `p ≥ (v + 1) / 2` coordinates `ι : Fin p ↪ Fin m` such that for every `q ≤ p`,
   the `p.choose q` squarefree degree-`q` products `x ↦ ∏ i ∈ I, z (ι i) x` are linearly
   independent in `X → ℂ` — hence there exist `p.choose q` points `x_J ∈ X` whose `N × N`
   evaluation determinant is **nonzero**! -/
theorem exists_sqfree_trace_det_ne_zero {X : Type*} [Fintype X] [DecidableEq X]
    {t m : ℕ} (_ht : 1 ≤ t) (hcardX : Fintype.card X = 2 ^ t)
    (z : Fin m → X → ℂ)
    (hspan : Submodule.span ℂ (Set.range fun α : MonLe (2 * m) (2 * t) =>
        fun x : X => ∏ s : Fin (2 * m),
          (if h : s.1 < m then z ⟨s.1, h⟩ x else star (z ⟨s.1 - m, by omega⟩ x)) ^ (α.1 s)) = ⊤) :
    ∃ (v p : ℕ) (ι : Fin p ↪ Fin m),
      2 ^ t ≤ ∑ j ∈ Finset.range (v + 1), (2 * m).choose j * (2 * t).choose j ∧
      v ≤ 2 * p ∧
      ∀ q : ℕ, q ≤ p →
        ∃ pts : SqFreeIdx p q → X,
          (Matrix.of fun (I J : SqFreeIdx p q) => ∏ i ∈ I.1, z (ι i) (pts J)).det ≠ 0 := by
  classical
  let u : Fin (2 * m) → X → ℂ := fun s x =>
    if h : s.1 < m then z ⟨s.1, h⟩ x else star (z ⟨s.1 - m, by omega⟩ x)
  let ev : MonLe (2 * m) (2 * t) → (X → ℂ) := fun α x => ∏ s : Fin (2 * m), (u s x) ^ (α.1 s)
  -- Greedy graded-lex basis `B`: select `α` iff `ev α ∉ span {ev β | grLex β.1 α.1}`!
  let B : Finset (MonLe (2 * m) (2 * t)) :=
    Finset.univ.filter fun α =>
      ev α ∉ Submodule.span ℂ (ev '' {β : MonLe (2 * m) (2 * t) | grLex (2 * m) β.1 α.1})
  -- Step 1: `ev '' B` spans `⊤` (by well-founded induction along `grLex`)!
  have hspan_ev : Submodule.span ℂ (Set.range ev) = ⊤ := hspan
  have hB_span : Submodule.span ℂ (ev '' (B : Set (MonLe (2 * m) (2 * t)))) = ⊤ := by
    rw [← hspan_ev]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    -- Strong induction on the number of `β` strictly below `α` in `grLex`!
    have hind : ∀ n (α : MonLe (2 * m) (2 * t)),
        (Finset.univ.filter fun β : MonLe (2 * m) (2 * t) => grLex (2 * m) β.1 α.1).card ≤ n →
        ev α ∈ Submodule.span ℂ (ev '' (B : Set (MonLe (2 * m) (2 * t)))) := by
      intro n
      induction n with
      | zero =>
        intro α hcard0
        by_cases hαB : α ∈ B
        · exact Submodule.subset_span ⟨α, hαB, rfl⟩
        · have hmem : ev α ∈ Submodule.span ℂ (ev '' {β | grLex (2 * m) β.1 α.1}) := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hαB
            exact hαB
          have hempty : {β : MonLe (2 * m) (2 * t) | grLex (2 * m) β.1 α.1} = ∅ := by
            ext β; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hlt
            have hmem_f : β ∈ Finset.univ.filter (fun β : MonLe (2 * m) (2 * t) => grLex (2 * m) β.1 α.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            have hpos := Finset.card_pos.mpr ⟨β, hmem_f⟩
            omega
          rw [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
          rw [hmem]; exact Submodule.zero_mem _
      | succ n ih =>
        intro α hcard
        by_cases hαB : α ∈ B
        · exact Submodule.subset_span ⟨α, hαB, rfl⟩
        · have hmem : ev α ∈ Submodule.span ℂ (ev '' {β | grLex (2 * m) β.1 α.1}) := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hαB
            exact hαB
          refine Submodule.span_le.mpr ?_ hmem
          rintro _ ⟨β, hβα, rfl⟩
          apply ih β
          have hsub : Finset.univ.filter (fun γ : MonLe (2 * m) (2 * t) => grLex (2 * m) γ.1 β.1) ⊂
              Finset.univ.filter (fun γ : MonLe (2 * m) (2 * t) => grLex (2 * m) γ.1 α.1) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβα⟩,
                fun h => grLex_irrefl β.1 (Finset.mem_filter.mp h).2⟩
            · intro γ hγ
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, grLex_trans (Finset.mem_filter.mp hγ).2 hβα⟩
          have hlt := Finset.card_lt_card hsub
          omega
    exact hind (Fintype.card (MonLe (2 * m) (2 * t))) α (Finset.card_le_univ _)
  -- Step 2: `ev` restricted to `B` is linearly independent!
  have hB_lin : LinearIndependent ℂ (fun α : B => ev α.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    -- Pick the `grLex`-largest `α* ∈ B` with `c α* ≠ 0`!
    let supp := Finset.univ.filter fun α : B => c α ≠ 0
    have hsupp_ne : supp.Nonempty := by
      rcases hne with ⟨α, hα⟩
      exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
    have hex_max_all : ∀ s : Finset B, s.Nonempty →
        ∃ α₀ ∈ s, ∀ β ∈ s, β ≠ α₀ → grLex (2 * m) β.1.1 α₀.1.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a s has ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨b, hb, hmax⟩ := ih hs
          have hne_ab : a.1.1 ≠ b.1.1 := fun h => has (by
            have : a = b := Subtype.ext (Subtype.ext h)
            rwa [this])
          rcases grLex_total a.1.1 b.1.1 hne_ab with hab | hba
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun γ hγ hγb => ?_⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγs
            · exact hab
            · exact hmax γ hγs hγb
          · refine ⟨a, Finset.mem_insert_self a s, fun γ hγ hγa => ?_⟩
            rcases Finset.mem_insert.mp hγ with rfl | hγs
            · exact absurd rfl hγa
            · by_cases hγb : γ = b
              · subst hγb; exact hba
              · exact grLex_trans (hmax γ hγs hγb) hba
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun γ hγ hne => absurd (Finset.mem_singleton.mp hγ) hne⟩
    obtain ⟨α₀, hα₀_mem, hα₀_max⟩ := hex_max_all supp hsupp_ne
    have hcα₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
    have hα₀_B : ev α₀.1 ∉ Submodule.span ℂ (ev '' {β | grLex (2 * m) β.1 α₀.1.1}) :=
      (Finset.mem_filter.mp α₀.2).2
    apply hα₀_B
    -- Express `ev α₀` as `- (c α₀)⁻¹ • ∑_{β ∈ supp.erase α₀} c β • ev β`!
    have hsum_supp : ∑ β ∈ supp, c β • ev β.1 = 0 := by
      rw [← hc]
      refine Finset.sum_subset (Finset.subset_univ supp) fun β _ hβ => ?_
      have hc0 : c β = 0 := by
        by_contra hne0; exact hβ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
      simp [hc0]
    rw [← Finset.add_sum_erase _ _ hα₀_mem] at hsum_supp
    have hev_eq : ev α₀.1 = -(c α₀)⁻¹ • ∑ β ∈ supp.erase α₀, c β • ev β.1 := by
      have h1 : c α₀ • ev α₀.1 = -(∑ β ∈ supp.erase α₀, c β • ev β.1) :=
        eq_neg_of_add_eq_zero_left hsum_supp
      have h2 := congrArg ((c α₀)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hcα₀, one_smul, smul_neg, ← neg_smul] at h2
      exact h2
    rw [hev_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ ?_)
    have hβ_lt : grLex (2 * m) β.1.1 α₀.1.1 :=
      hα₀_max β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)
    exact Submodule.subset_span ⟨β.1, hβ_lt, rfl⟩
  -- Therefore `B.card = Fintype.card X = 2 ^ t`!
  have hB_card : B.card = 2 ^ t := by
    have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun α : B => ev α.1) := by
      rw [show (Set.range fun α : B => ev α.1) = ev '' (B : Set (MonLe (2 * m) (2 * t))) by
        ext f; simp, hB_span]
    let basB := Module.Basis.mk hB_lin hsp
    have h1 := Module.finrank_eq_card_basis basB
    rw [Module.finrank_pi, hcardX, Fintype.card_coe] at h1
    exact h1.symm
  -- Step 3: Downward closure of `B`: if `α ∈ B` and `β ≤ α` coordinatewise, then `β ∈ B`!
  have hB_down : ∀ {α β : MonLe (2 * m) (2 * t)}, α ∈ B → (∀ s, β.1 s ≤ α.1 s) → β ∈ B := by
    intro α β hαB hle
    by_contra hβnot
    have hβ_mem : ev β ∈ Submodule.span ℂ (ev '' {γ | grLex (2 * m) γ.1 β.1}) := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hβnot
      exact hβnot
    let δ : Fin (2 * m) → ℕ := fun s => α.1 s - β.1 s
    have hα_add : ∀ s, β.1 s + δ s = α.1 s := fun s => Nat.add_sub_cancel' (hle s)
    -- Multiply the linear relation for `ev β` pointwise by `x ↦ ∏ s, (u s x)^(δ s)`!
    let mulδ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
      { toFun := fun f x => f x * ∏ s : Fin (2 * m), (u s x) ^ (δ s)
        map_add' := fun f g => by funext x; dsimp only [Pi.add_apply]; ring
        map_smul' := fun c f => by funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hmul_ev : ∀ (γ : MonLe (2 * m) (2 * t)) (h : ∑ s, (γ.1 s + δ s) ≤ 2 * t),
        mulδ (ev γ) = ev ⟨fun s => γ.1 s + δ s, h⟩ := by
      intro γ _
      funext x
      simp only [mulδ, ev, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => (pow_add _ _ _).symm
    have hα_in : ev α ∈ Submodule.span ℂ (ev '' {γ | grLex (2 * m) γ.1 α.1}) := by
      have h1 : mulδ (ev β) ∈ Submodule.map mulδ (Submodule.span ℂ (ev '' {γ | grLex (2 * m) γ.1 β.1})) :=
        Submodule.mem_map_of_mem hβ_mem
      have h2 : mulδ (ev β) = ev α := by
        funext x; simp only [mulδ, ev, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => by rw [← pow_add, hα_add s]
      rw [h2, Submodule.map_span] at h1
      refine Submodule.span_le.mpr ?_ h1
      rintro _ ⟨_, ⟨γ, hγβ, rfl⟩, rfl⟩
      have hdeg_γδ : ∑ s : Fin (2 * m), (γ.1 s + δ s) ≤ 2 * t := by
        have hγ_le_β : ∑ s : Fin (2 * m), γ.1 s ≤ ∑ s : Fin (2 * m), β.1 s := by
          rcases hγβ with hlt | ⟨heq, _⟩ <;> omega
        calc ∑ s : Fin (2 * m), (γ.1 s + δ s)
          _ = ∑ s : Fin (2 * m), γ.1 s + ∑ s : Fin (2 * m), δ s := Finset.sum_add_distrib
          _ ≤ ∑ s : Fin (2 * m), β.1 s + ∑ s : Fin (2 * m), δ s := by omega
          _ = ∑ s : Fin (2 * m), (β.1 s + δ s) := Finset.sum_add_distrib.symm
          _ = ∑ s : Fin (2 * m), α.1 s := Finset.sum_congr rfl fun s _ => hα_add s
          _ ≤ 2 * t := α.2
      have hγδ_lt : grLex (2 * m) (fun s => γ.1 s + δ s) α.1 := by
        have hlt := grLex_add_right (δ := δ) hγβ
        have hβδ : (fun s => β.1 s + δ s) = α.1 := funext hα_add
        rwa [hβδ] at hlt
      rw [hmul_ev γ hdeg_γδ]
      exact Submodule.subset_span ⟨⟨fun s => γ.1 s + δ s, hdeg_γδ⟩, hγδ_lt, rfl⟩
    exact (Finset.mem_filter.mp hαB).2 hα_in
  -- Step 4: Pick `α* ∈ B` maximizing support size `v := |supp α*|`!
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  let suppSize : MonLe (2 * m) (2 * t) → ℕ := fun α => (Finset.univ.filter fun s : Fin (2 * m) => α.1 s ≠ 0).card
  obtain ⟨α_max, hαmax_B, hαmax_ge⟩ := B.exists_max_image suppSize hB_ne
  let v : ℕ := suppSize α_max
  have h2t_le : 2 ^ t ≤ ∑ j ∈ Finset.range (v + 1), (2 * m).choose j * (2 * t).choose j := by
    rw [← hB_card]
    have hsub : B ⊆ Finset.univ.filter (fun α : MonLe (2 * m) (2 * t) => suppSize α ≤ v) :=
      fun α hα => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαmax_ge α hα⟩
    exact (Finset.card_le_card hsub).trans (card_monLe_support_le (2 * m) (2 * t) v)
  -- Split `S_max := supp α_max` into first half (`< m`, traces) and second half (`≥ m`, conjugates)!
  let S_max : Finset (Fin (2 * m)) := Finset.univ.filter fun s => α_max.1 s ≠ 0
  let S_pos : Finset (Fin m) := Finset.univ.filter fun r : Fin m =>
    (⟨r.1, by omega⟩ : Fin (2 * m)) ∈ S_max
  let S_neg : Finset (Fin m) := Finset.univ.filter fun r : Fin m =>
    (⟨m + r.1, by omega⟩ : Fin (2 * m)) ∈ S_max
  have hcard_split : S_pos.card + S_neg.card = v := by
    have h1 : S_pos.card = (S_max.filter fun s : Fin (2 * m) => s.1 < m).card := by
      refine Finset.card_nbij (fun r : Fin m => (⟨r.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_coe] at hr ⊢
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, r.2⟩
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin (2 * m) => x.1) h)
      · intro s hs
        rw [Finset.mem_coe] at hs
        rcases Finset.mem_filter.mp hs with ⟨hsM, hsm⟩
        exact ⟨⟨s.1, hsm⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsM⟩), Fin.ext rfl⟩
    have h2 : S_neg.card = (S_max.filter fun s : Fin (2 * m) => ¬ s.1 < m).card := by
      refine Finset.card_nbij (fun r : Fin m => (⟨m + r.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_coe] at hr ⊢
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, by dsimp only; omega⟩
      · intro a _ b _ h
        have := congrArg (fun x : Fin (2 * m) => x.1) h; dsimp only at this; exact Fin.ext (by omega)
      · intro s hs
        rw [Finset.mem_coe] at hs
        rcases Finset.mem_filter.mp hs with ⟨hsM, hsnm⟩
        refine ⟨⟨s.1 - m, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          Fin.ext (by dsimp only; omega)⟩
        have : (⟨m + (s.1 - m), by omega⟩ : Fin (2 * m)) = s := Fin.ext (by dsimp only; omega)
        rwa [this]
    have hdisj : Disjoint (S_max.filter fun s : Fin (2 * m) => s.1 < m)
        (S_max.filter fun s : Fin (2 * m) => ¬ s.1 < m) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion : (S_max.filter fun s : Fin (2 * m) => s.1 < m) ∪
        (S_max.filter fun s : Fin (2 * m) => ¬ s.1 < m) = S_max := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, hunion]
  -- Pick the larger half `S_half ∈ {S_pos, S_neg}` (`p = S_half.card`, `v ≤ 2 * p`)!
  let S_half : Finset (Fin m) := if S_neg.card ≤ S_pos.card then S_pos else S_neg
  let p : ℕ := S_half.card
  have hv_le_2p : v ≤ 2 * p := by
    dsimp only [p, S_half]; split_ifs <;> omega
  let ι : Fin p ↪ Fin m := (S_half.orderEmbOfFin rfl).toEmbedding
  -- Show for any `q ≤ p`, the `SqFreeIdx p q` squarefree products `x ↦ ∏ i ∈ I, z (ι i) x` are linearly independent!
  have hlin_sqfree : ∀ q : ℕ, q ≤ p →
      LinearIndependent ℂ (fun I : SqFreeIdx p q => fun x : X => ∏ i ∈ I.1, z (ι i) x) := by
    intro q _
    -- Map each `I : SqFreeIdx p q` to an indicator monomial `ind I : MonLe (2 * m) (2 * t)` below `α_max`!
    let embed : Fin m → Fin (2 * m) :=
      if S_neg.card ≤ S_pos.card then fun r => ⟨r.1, by omega⟩
      else fun r => ⟨m + r.1, by omega⟩
    have hembed_inj : Function.Injective embed := by
      intro a b hab
      dsimp only [embed] at hab
      split_ifs at hab
      · exact Fin.ext (congrArg (fun x : Fin (2 * m) => x.1) hab)
      · have := congrArg (fun x : Fin (2 * m) => x.1) hab; dsimp only at this; exact Fin.ext (by omega)
    have hembed_mem : ∀ i : Fin p, embed (ι i) ∈ S_max := by
      intro i
      have hi : ι i ∈ S_half := S_half.orderEmbOfFin_mem rfl i
      dsimp only [embed, S_half] at hi ⊢
      split_ifs at hi ⊢
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hi).2
    let ind : SqFreeIdx p q → MonLe (2 * m) (2 * t) := fun I =>
      ⟨fun s => if ∃ i ∈ I.1, embed (ι i) = s then 1 else 0, by
        calc ∑ s : Fin (2 * m), (if ∃ i ∈ I.1, embed (ι i) = s then 1 else 0)
          _ ≤ ∑ s : Fin (2 * m), α_max.1 s := by
              refine Finset.sum_le_sum fun s _ => ?_
              split_ifs with h
              · rcases h with ⟨i, _, rfl⟩
                have hne := (Finset.mem_filter.mp (hembed_mem i)).2
                omega
              · exact Nat.zero_le _
          _ ≤ 2 * t := α_max.2⟩
    have hind_B : ∀ I : SqFreeIdx p q, ind I ∈ B := fun I =>
      hB_down hαmax_B fun s => by
        dsimp only [ind]
        split_ifs with h
        · rcases h with ⟨i, _, rfl⟩
          have hne := (Finset.mem_filter.mp (hembed_mem i)).2; omega
        · exact Nat.zero_le _
    have hind_inj : Function.Injective ind := by
      intro I₁ I₂ hEq
      apply Subtype.ext; ext i
      have h := congrFun (congrArg Subtype.val hEq) (embed (ι i))
      dsimp only [ind] at h
      have hiff : (∃ j ∈ I₁.1, embed (ι j) = embed (ι i)) ↔ (∃ j ∈ I₂.1, embed (ι j) = embed (ι i)) := by
        by_cases h1 : ∃ j ∈ I₁.1, embed (ι j) = embed (ι i) <;>
        by_cases h2 : ∃ j ∈ I₂.1, embed (ι j) = embed (ι i) <;> simp [h1, h2] at h ⊢
      have hlhs : (∃ j ∈ I₁.1, embed (ι j) = embed (ι i)) ↔ i ∈ I₁.1 :=
        ⟨fun ⟨j, hj, heq⟩ => (ι.injective (hembed_inj heq)) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      have hrhs : (∃ j ∈ I₂.1, embed (ι j) = embed (ι i)) ↔ i ∈ I₂.1 :=
        ⟨fun ⟨j, hj, heq⟩ => (ι.injective (hembed_inj heq)) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      exact hlhs.symm.trans (hiff.trans hrhs)
    have hlin_ind : LinearIndependent ℂ (fun I : SqFreeIdx p q => ev (ind I)) :=
      hB_lin.comp (fun I => ⟨ind I, hind_B I⟩) (fun _ _ h => hind_inj (congrArg Subtype.val h))
    -- Compute `ev (ind I) x`: equals `∏ i ∈ I, z (ι i) x` (if `S_neg ≤ S_pos`) or its `star` (otherwise)!
    have hev_ind : ∀ (I : SqFreeIdx p q) (x : X),
        ev (ind I) x =
          if S_neg.card ≤ S_pos.card then ∏ i ∈ I.1, z (ι i) x
          else star (∏ i ∈ I.1, z (ι i) x) := by
      intro I x
      dsimp only [ev, ind]
      have hprod_filt : (∏ s : Fin (2 * m), (u s x) ^ (if ∃ i ∈ I.1, embed (ι i) = s then 1 else 0)) =
          ∏ i ∈ I.1, u (embed (ι i)) x := by
        rw [← Finset.prod_filter_ne_one]
        have hsub : Finset.univ.filter (fun s : Fin (2 * m) =>
            (u s x) ^ (if ∃ i ∈ I.1, embed (ι i) = s then 1 else 0) ≠ 1) ⊆
            I.1.image (fun i => embed (ι i)) := by
          intro s hs
          have hne := (Finset.mem_filter.mp hs).2
          by_contra hnot
          have hno : ¬ ∃ i ∈ I.1, embed (ι i) = s := fun ⟨i, hi, hEq⟩ =>
            hnot (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
          simp [hno] at hne
        rw [Finset.prod_subset hsub (fun s _ hs => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs; exact hs)]
        rw [Finset.prod_image (fun a _ b _ h => ι.injective (hembed_inj h))]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hex : ∃ j ∈ I.1, embed (ι j) = embed (ι i) := ⟨i, hi, rfl⟩
        simp [hex]
      rw [hprod_filt]
      split_ifs with hle
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [u, embed, hle, (ι i).2]
      · rw [star_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hlt : ¬ (m + (ι i).1 < m) := by omega
        simp only [u, embed, hle, ↓reduceIte, hlt, dite_false]
        have hsub : m + (ι i).1 - m = (ι i).1 := by omega
        congr 2; exact Fin.ext hsub
    rw [Fintype.linearIndependent_iff] at hlin_ind ⊢
    intro c hc
    by_cases hle : S_neg.card ≤ S_pos.card
    · apply hlin_ind c
      funext x
      have hx := congrFun hc x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      simpa only [hev_ind, hle, ↓reduceIte] using hx
    · -- Conjugate the linear relation `∑ c I * ∏ z = 0` to get `∑ star (c I) * star (∏ z) = 0`!
      have hconj := hlin_ind (fun I => star (c I)) (by
        funext x
        have hx := congrArg star (congrFun hc x)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, star_sum,
          star_mul', star_zero] at hx ⊢
        rw [← hx]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [hev_ind I x, ite_eq_right hle, mul_comm])
      intro I
      exact star_eq_zero.mp (hconj I)
  -- Step 5: Deduce existence of `pts : SqFreeIdx p q → X` with nonzero `det` via row-rank = column-rank!
  refine ⟨v, p, ι, h2t_le, hv_le_2p, fun q hqp => ?_⟩
  have hlin_q := hlin_sqfree q hqp
  -- Consider the transpose map `evalPt : X → (SqFreeIdx p q → ℂ)` given by `x ↦ (I ↦ ∏ i ∈ I, z (ι i) x)`!
  let evalPt : X → (SqFreeIdx p q → ℂ) := fun x I => ∏ i ∈ I.1, z (ι i) x
  have hspan_top : Submodule.span ℂ (Set.range evalPt) = ⊤ := by
    -- If `span (range evalPt) ≠ ⊤`, there is a nonzero linear functional `c : SqFreeIdx p q → ℂ`
    -- vanishing on every `evalPt x`, contradicting `hlin_q`!
    by_contra hne_top
    obtain ⟨f, hf0, hf_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (Submodule.span ℂ (Set.range evalPt)) (lt_top_iff_ne_top.mpr hne_top)
    let c : SqFreeIdx p q → ℂ := fun I => f (Pi.single I 1)
    have hc_sum : ∑ I : SqFreeIdx p q, c I • (fun x : X => ∏ i ∈ I.1, z (ι i) x) = 0 := by
      funext x
      have hx_mem : evalPt x ∈ LinearMap.ker f := hf_ker (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.mem_ker] at hx_mem
      have hexp : evalPt x = ∑ I : SqFreeIdx p q, (∏ i ∈ I.1, z (ι i) x) • Pi.single I (1 : ℂ) := by
        ext I; simp [evalPt, Pi.single_apply]
      rw [hexp, map_sum] at hx_mem
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hx_mem]
      refine Finset.sum_congr rfl fun I _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hc_zero := Fintype.linearIndependent_iff.mp hlin_q c hc_sum
    apply hf0
    apply LinearMap.ext; intro w
    have hw : w = ∑ I : SqFreeIdx p q, w I • Pi.single I (1 : ℂ) := by
      ext I; simp [Pi.single_apply]
    rw [hw, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun I _ => by rw [map_smul, show f (Pi.single I 1) = c I from rfl, hc_zero I, smul_zero]
  -- Extract a basis of `SqFreeIdx p q → ℂ` from `Set.range evalPt`!
  obtain ⟨S_bas, hS_sub, hS_span, hS_lin⟩ := exists_linearIndependent ℂ (Set.range evalPt)
  rw [hspan_top] at hS_span
  have hS_fin : Finite S_bas := by
    have : S_bas.Finite := (Set.finite_range evalPt).subset hS_sub
    exact this.to_subtype
  let _ : Fintype S_bas := Fintype.ofFinite S_bas
  let bas := Module.Basis.mk hS_lin (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hS_span])
  have hcard_bas : Fintype.card S_bas = Fintype.card (SqFreeIdx p q) := by
    have h1 := Module.finrank_eq_card_basis bas
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e_bas : SqFreeIdx p q ≃ S_bas := Fintype.equivOfCardEq hcard_bas.symm
  choose pt_of hpt_eq using fun s : S_bas => hS_sub s.2
  let pts : SqFreeIdx p q → X := fun J => pt_of (e_bas J)
  refine ⟨pts, ?_⟩
  -- Columns of `M_ev` are the basis vectors `evalPt (pts J) = (e_bas J).1`, hence `det ≠ 0`!
  intro hdet0
  let M_ev : Matrix (SqFreeIdx p q) (SqFreeIdx p q) ℂ :=
    Matrix.of fun I J => ∏ i ∈ I.1, z (ι i) (pts J)
  have hker : ∃ v : SqFreeIdx p q → ℂ, v ≠ 0 ∧ M_ev *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rcases hker with ⟨v, hv_ne, hMv⟩
  have hlin_cols : LinearIndependent ℂ (fun J : SqFreeIdx p q => evalPt (pts J)) := by
    have hEq : (fun J : SqFreeIdx p q => evalPt (pts J)) = (fun s : S_bas => (s : SqFreeIdx p q → ℂ)) ∘ e_bas := by
      funext J; exact hpt_eq (e_bas J)
    rw [hEq]
    exact hS_lin.comp e_bas e_bas.injective
  have hv_sum : ∑ J : SqFreeIdx p q, v J • evalPt (pts J) = 0 := by
    funext I
    have hI := congrFun hMv I
    simp only [Matrix.mulVec, dotProduct, M_ev, Matrix.of_apply, Pi.zero_apply] at hI
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, evalPt]
    rw [← hI]; refine Finset.sum_congr rfl fun J _ => mul_comm _ _
  have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.mp hlin_cols v hv_sum)
  exact hv_ne hv0

end ShorterSubexpMortality




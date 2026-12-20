module

public import RystsovSubexponentialMortality.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

set_option autoImplicit false

/-!
# John's Ellipsoid, Contact Decomposition, and Complex Frobenius Bounds

Formalizes Section 4.3 (*Norms on the lattice*, `.tex:405-458`) of
`rystsov_subexponential_mortality.tex`:

1. **Real John Ellipsoid (`exists_unique_johnEllipsoid`, `exists_johnEllipsoid`, `johnEllipsoid`)**:
   Existence and uniqueness of the maximum-determinant origin-centered ellipsoid
   `A : Matrix (Fin m) (Fin m) ℝ` (`A.PosDef`) mapping the closed Euclidean unit ball into
   a compact convex body `K ⊆ EuclideanSpace ℝ (Fin m)` with `0 ∈ interior K`.
2. **Symmetry Invariance (`johnEllipsoid_invariant`, `johnEllipsoid_invariant_isometry`)**:
   Any orthogonal transformation preserving `K` commutes with `A`.
3. **Contact Decomposition (`john_contact_decomposition`, `john_contact_decomposition_symm`)**:
   When the unit ball `1` is the John ellipsoid of `K`, there exist positive weights
   `c j > 0` and unit vectors `u j ∈ K° ∩ S^{m-1}` with `∑ j, c j = m` and
   `∑ j, c j • (inner ℝ (u j) v • u j) = v` for all `v`.
4. **Real Frobenius & Operator Norm Bounds (`rectFrobeniusNormSq`, `john_frobenius_bounds`)**:
   Bounds `frobeniusNormSq P ≤ m`, `rectFrobeniusNormSq C ≤ m`, and
   `rectFrobeniusNormSq R ≤ dim E'` for maps satisfying `P(K) ⊆ K`, `C(B) ⊆ K`, `R(K) ⊆ B'`.
5. **Complex / Hermitian John Ellipsoid & `G`-invariant Antiunitary Metric
   (`exists_G_invariant_metric`, `exists_G_invariant_antiunitary_metric`,
   `johnHermitianMetric`, `johnHermitianMetric_with_conj`)**:
   Specializes to balanced compact convex bodies `K ⊆ (Fin t → ℂ)` with optional
   antilinear involution `J₀` (`J₀² = ±I`), producing a Hermitian positive definite matrix
   `M_H` making `J₀` antiunitary and yielding complex Frobenius bounds `≤ t` and `≤ r`.
-/

set_option autoImplicit false

open scoped Matrix ComplexConjugate ComplexOrder

namespace RystsovSubexponentialMortality

/-! ## Section 1: Compactness of Convex Hull and Matrix Square Roots -/

private lemma sum_fin_prefix {α : Type*} [AddCommMonoid α] {k D : ℕ} (hk : k ≤ D)
    {ι : Type*} [Fintype ι] (e : ι ≃ Fin k) (g : ι → α) (zero_val : α) :
    (∑ j : Fin D, if h : j.1 < k then g (e.symm ⟨j.1, h⟩) else zero_val) =
      (∑ i : ι, g i) + (D - k) • zero_val := by
  classical
  let s : Finset (Fin D) := Finset.univ.image (Fin.castLE hk)
  have hs_mem : ∀ j : Fin D, j ∈ s ↔ j.1 < k := by
    intro j
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact a.isLt
    · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
  rw [← Finset.sum_add_sum_compl s]
  have h1 : (∑ j ∈ s, if h : j.1 < k then g (e.symm ⟨j.1, h⟩) else zero_val) = ∑ i : ι, g i := by
    rw [Finset.sum_image (f := fun j => if h : j.1 < k then g (e.symm ⟨j.1, h⟩) else zero_val)
      (fun a _ b _ hab => Fin.castLE_injective hk hab)]
    have hcomp : (∑ x : Fin k, if h : (Fin.castLE hk x).1 < k then
        g (e.symm ⟨(Fin.castLE hk x).1, h⟩) else zero_val) = ∑ x : Fin k, g (e.symm x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : (Fin.castLE hk x).1 < k := x.isLt
      simp only [hx, ↓reduceDIte]
      rfl
    rw [hcomp]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have h2 : (∑ j ∈ sᶜ, if h : j.1 < k then g (e.symm ⟨j.1, h⟩) else zero_val) =
      (D - k) • zero_val := by
    have hconst : (∑ j ∈ sᶜ, if h : j.1 < k then g (e.symm ⟨j.1, h⟩) else zero_val) =
        ∑ _j ∈ sᶜ, zero_val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hnot : ¬ j.1 < k := by
        intro hlt
        exact (Finset.mem_compl.mp hj) ((hs_mem j).mpr hlt)
      simp [hnot]
    rw [hconst, Finset.sum_const, Finset.card_compl, Fintype.card_fin]
    have hscard : s.card = k := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
    rw [hscard]
  rw [h1, h2]

private lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let D : ℕ := Module.finrank ℝ E + 1
  let S : Set (Fin D → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin D, w i = 1}
  have hS : IsCompact S := by
    have hS_eq : S = (⋂ i : Fin D, {w : Fin D → ℝ | 0 ≤ w i}) ∩ {w | ∑ i : Fin D, w i = 1} := by
      ext w; simp [S]
    have hclosed : IsClosed S := by
      rw [hS_eq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    have hsub : S ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
      intro w ⟨hw0, hw1⟩ i _
      refine ⟨hw0 i, ?_⟩
      have hi : w i ≤ ∑ j : Fin D, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let Kdom : Set ((Fin D → E) × (Fin D → ℝ)) :=
    (Set.pi Set.univ fun _ => s) ×ˢ S
  have hKdom : IsCompact Kdom :=
    (isCompact_univ_pi fun _ => hs).prod hS
  let f : (Fin D → E) × (Fin D → ℝ) → E := fun p => ∑ i : Fin D, p.2 i • p.1 i
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  have himg : convexHull ℝ s = f '' Kdom := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_z⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let _ := hfin
      have hcard : Fintype.card ι ≤ D :=
        (AffineIndependent.card_le_finrank_succ hz_aff).trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let z' : Fin D → E := fun j =>
        if h : j.1 < Fintype.card ι then z (e.symm ⟨j.1, h⟩) else x₀
      let w' : Fin D → ℝ := fun j =>
        if h : j.1 < Fintype.card ι then w (e.symm ⟨j.1, h⟩) else 0
      refine ⟨(z', w'), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j _
        dsimp [z']
        split_ifs with h
        · exact hz_range ⟨e.symm ⟨j.1, h⟩, rfl⟩
        · exact hx₀
      · intro j
        dsimp [w']
        split_ifs with h
        · exact le_of_lt (hw_pos _)
        · exact le_rfl
      · have hsum_w := sum_fin_prefix hcard e w (0 : ℝ)
        rw [nsmul_zero, add_zero] at hsum_w
        have hw_sum' : ∑ i : ι, w i = 1 := by convert hw_sum
        rw [hw_sum'] at hsum_w
        exact hsum_w
      · have hsum_wz := sum_fin_prefix hcard e (fun i => w i • z i) (0 : E)
        rw [nsmul_zero, add_zero] at hsum_wz
        have hf_eq : f (z', w') = ∑ j : Fin D,
            if h : j.1 < Fintype.card ι then w (e.symm ⟨j.1, h⟩) • z (e.symm ⟨j.1, h⟩) else 0 := by
          dsimp [f]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [w', z']
          split_ifs <;> simp
        have hw_z' : ∑ i : ι, w i • z i = x := by convert hw_z
        rw [hf_eq, hsum_wz, hw_z']
    · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i))
  rw [himg]
  exact hKdom.image hf_cont

/-! ### Hermitian Square Root and Inverse Square Root for `PosDef` Matrices -/

private lemma star_vecMul_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (x : Fin n → 𝕜) :
    star x ᵥ* Aᴴ = star (A *ᵥ x) := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, mul_comm]

private lemma dotProduct_conjTranspose_mulVec {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (x : Fin n → 𝕜) (y : Fin m → 𝕜) :
    star x ⬝ᵥ (Aᴴ *ᵥ y) = star (A *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, star_vecMul_conjTranspose]

private noncomputable def posDefSqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) : Matrix (Fin n) (Fin n) 𝕜 :=
  let U : Matrix (Fin n) (Fin n) 𝕜 := hH.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hH.isHermitian.eigenvalues
  U * Matrix.diagonal (fun i => ((Real.sqrt (d i) : ℝ) : 𝕜)) * star U

private noncomputable def posDefInvSqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) : Matrix (Fin n) (Fin n) 𝕜 :=
  let U : Matrix (Fin n) (Fin n) 𝕜 := hH.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hH.isHermitian.eigenvalues
  U * Matrix.diagonal (fun i => (((Real.sqrt (d i))⁻¹ : ℝ) : 𝕜)) * star U

private lemma posDefSqrt_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    (posDefSqrt H hH).IsHermitian := by
  dsimp [posDefSqrt]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose]
  simp only [Pi.star_def, RCLike.star_def, RCLike.conj_ofReal, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma posDefInvSqrt_isHermitian {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    (posDefInvSqrt H hH).IsHermitian := by
  dsimp [posDefInvSqrt]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose]
  simp only [Pi.star_def, RCLike.star_def, RCLike.conj_ofReal, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma posDefSqrt_mul_self {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    posDefSqrt H hH * posDefSqrt H hH = H := by
  dsimp [posDefSqrt]
  let U := (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  calc (U * Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)) * star U) *
      (U * Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)) * star U)
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)) *
          ((star U * U) *
            Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)) *
          Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜))) * star U := by
        rw [hUU, Matrix.one_mul]
    _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues) * star U := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        have hpos : 0 ≤ hH.isHermitian.eigenvalues i := le_of_lt (hH.eigenvalues_pos i)
        change RCLike.ofReal (Real.sqrt (hH.isHermitian.eigenvalues i)) *
          RCLike.ofReal (Real.sqrt (hH.isHermitian.eigenvalues i)) =
          RCLike.ofReal (hH.isHermitian.eigenvalues i)
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hpos]
    _ = H := by
        have hspec := hH.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        exact hspec.symm

private lemma posDefInvSqrt_mul_posDefSqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    posDefInvSqrt H hH * posDefSqrt H hH = 1 := by
  dsimp [posDefInvSqrt, posDefSqrt]
  let U := (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hUU' : U * star U = 1 := by
    rw [← Unitary.coe_star]
    exact Unitary.coe_mul_star_self hH.isHermitian.eigenvectorUnitary
  calc (U * Matrix.diagonal (fun i => (((Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹ : ℝ) : 𝕜)) * star U) *
      (U * Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)) * star U)
    _ = U * (Matrix.diagonal (fun i => (((Real.sqrt (hH.isHermitian.eigenvalues i))⁻¹ : ℝ) : 𝕜)) *
          ((star U * U) *
            Matrix.diagonal (fun i => ((Real.sqrt (hH.isHermitian.eigenvalues i) : ℝ) : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * 1 * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        congr 2
        rw [← Matrix.diagonal_one]
        congr 1
        ext i
        have hpos : 0 < Real.sqrt (hH.isHermitian.eigenvalues i) :=
          Real.sqrt_pos.mpr (hH.eigenvalues_pos i)
        exact_mod_cast inv_mul_cancel₀ (ne_of_gt hpos)
    _ = 1 := by simpa [Matrix.mul_one] using hUU'

private lemma posDefSqrt_mul_posDefInvSqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    posDefSqrt H hH * posDefInvSqrt H hH = 1 :=
  mul_eq_one_comm.mp (posDefInvSqrt_mul_posDefSqrt H hH)

private lemma posDefSqrt_isUnit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    IsUnit (posDefSqrt H hH) :=
  ⟨⟨posDefSqrt H hH, posDefInvSqrt H hH,
    posDefSqrt_mul_posDefInvSqrt H hH, posDefInvSqrt_mul_posDefSqrt H hH⟩, rfl⟩

private lemma posDefInvSqrt_isUnit {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) 𝕜) (hH : H.PosDef) :
    IsUnit (posDefInvSqrt H hH) :=
  ⟨⟨posDefInvSqrt H hH, posDefSqrt H hH,
    posDefInvSqrt_mul_posDefSqrt H hH, posDefSqrt_mul_posDefInvSqrt H hH⟩, rfl⟩

private lemma posDef_conj_of_isUnit {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {A S : Matrix (Fin n) (Fin n) 𝕜} (hA : A.PosDef) (hS_herm : S.IsHermitian)
    (hS_unit : IsUnit S) : (S * A * S).PosDef := by
  have hM_herm : (S * A * S).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hS_herm.eq, hA.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun x hx => ?_⟩
  have hSx : S *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    obtain ⟨u, hu⟩ := hS_unit
    have := congrArg (fun v => u.inv *ᵥ v) hzero
    simpa [Matrix.mulVec_mulVec, ← hu] using this
  have heq : star x ⬝ᵥ ((S * A * S) *ᵥ x) = star (S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hS_mulVec : Sᴴ *ᵥ (A *ᵥ (S *ᵥ x)) = S *ᵥ (A *ᵥ (S *ᵥ x)) := by rw [hS_herm.eq]
    rw [← hS_mulVec, dotProduct_conjTranspose_mulVec]
  rw [heq]
  exact hA.dotProduct_mulVec_pos hSx

private lemma posDef_conjTranspose_mul_self_of_isUnit {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} {B : Matrix (Fin n) (Fin n) 𝕜} (hB : IsUnit B) :
    (Bᴴ * B).PosDef := by
  have h_herm : (Bᴴ * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨h_herm, fun x hx => ?_⟩
  have hBx : B *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    obtain ⟨u, hu⟩ := hB
    have := congrArg (fun v => u.inv *ᵥ v) hzero
    simpa [Matrix.mulVec_mulVec, ← hu] using this
  have heq : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
  rw [heq]
  simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hBx

private lemma posDef_posSemidef_of_det_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hdet : 0 < A.det) : A.PosDef := by
  rw [hA.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  by_contra hle
  push Not at hle
  have h0 : hA.isHermitian.eigenvalues i = 0 := le_antisymm hle (hA.eigenvalues_nonneg i)
  have hdet0 : A.det = 0 := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
  linarith

/-! ## Section 2: Real John Ellipsoid — Existence, Uniqueness, and Symmetry Invariance -/

/-- An `m × m` real matrix `B` is admissible for `K ⊆ EuclideanSpace ℝ (Fin m)` when
`B` is symmetric positive semidefinite and maps the closed unit ball into `K`. -/
def IsAdmissibleEllipsoid {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  B.PosSemidef ∧ ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K

private lemma isClosed_posSemidef (m : ℕ) :
    IsClosed {B : Matrix (Fin m) (Fin m) ℝ | B.PosSemidef} := by
  have heq : {B : Matrix (Fin m) (Fin m) ℝ | B.PosSemidef} =
      (⋂ p : Fin m × Fin m, {B | B p.2 p.1 = B p.1 p.2}) ∩
      (⋂ x : Fin m → ℝ, {B | 0 ≤ x ⬝ᵥ (B *ᵥ x)}) := by
    ext B
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Prod.forall]
    constructor
    · intro hB
      refine ⟨fun i j => ?_, fun x => hB.dotProduct_mulVec_nonneg x⟩
      have := congrFun (congrFun hB.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    · rintro ⟨hsymm, hquad⟩
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ hquad
      ext i j
      simpa [Matrix.conjTranspose_apply] using hsymm i j
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun p => ?_) (isClosed_iInter fun x => ?_)
  · exact isClosed_eq ((continuous_apply p.1).comp (continuous_apply p.2))
      ((continuous_apply p.2).comp (continuous_apply p.1))
  · have hcont : Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => x ⬝ᵥ (B *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      refine continuous_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j : Continuous (fun r : Fin m → ℝ => r j)).comp
        (continuous_apply i : Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => B i))).mul
        continuous_const
    exact isClosed_Ici.preimage hcont

private lemma continuous_toEuclideanLin_eval {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => Matrix.toEuclideanLin B x) := by
  change Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => WithLp.toLp 2 (B *ᵥ x.ofLp))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j : Continuous (fun r : Fin m → ℝ => r j)).comp
      (continuous_apply i : Continuous (fun B : Matrix (Fin m) (Fin m) ℝ => B i))).mul
      continuous_const

/-- **Existence and uniqueness of John's maximum-volume origin-centered ellipsoid**
(`.tex:414-416`): For a compact convex body `K ⊆ EuclideanSpace ℝ (Fin m)` (`1 ≤ m`)
with `0 ∈ interior K`, there exists a unique symmetric positive definite matrix `A`
maximizing `A.det` among all symmetric positive semidefinite matrices mapping the closed
unit ball into `K`. -/
theorem exists_unique_johnEllipsoid {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K) :
    ∃! A : Matrix (Fin m) (Fin m) ℝ,
      A.PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin A x ∈ K) ∧
      (∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
        (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
        B.det ≤ A.det) := by
  have _ := hm
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK_zero)
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := by positivity
  have hr_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub
  obtain ⟨R₀, hR₀_sub⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  let R : ℝ := max R₀ 1
  have hR_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let 𝒮 : Set (Matrix (Fin m) (Fin m) ℝ) := {B | IsAdmissibleEllipsoid K B}
  have hr_mem : r • (1 : Matrix (Fin m) (Fin m) ℝ) ∈ 𝒮 := by
    refine ⟨Matrix.PosSemidef.one.smul (le_of_lt hr_pos), fun x hx => ?_⟩
    apply hr_sub
    rw [Metric.mem_closedBall, dist_zero_right]
    have heq : Matrix.toEuclideanLin (r • (1 : Matrix (Fin m) (Fin m) ℝ)) x = r • x := by
      simp [map_smul]
    rw [heq, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
    nlinarith
  have h𝒮_ne : 𝒮.Nonempty := ⟨_, hr_mem⟩
  have h𝒮_closed : IsClosed 𝒮 := by
    have heq : 𝒮 = {B : Matrix (Fin m) (Fin m) ℝ | B.PosSemidef} ∩
        ⋂ x : {x : EuclideanSpace ℝ (Fin m) // ‖x‖ ≤ 1},
          {B : Matrix (Fin m) (Fin m) ℝ | Matrix.toEuclideanLin B x.1 ∈ K} := by
      ext B; simp [𝒮, IsAdmissibleEllipsoid]
    rw [heq]
    refine (isClosed_posSemidef m).inter (isClosed_iInter fun x => ?_)
    exact hK_comp.isClosed.preimage (continuous_toEuclideanLin_eval x.1)
  let Box : Set (Matrix (Fin m) (Fin m) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-R) R
  have hBox_comp : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h𝒮_sub_Box : 𝒮 ⊆ Box := by
    intro B hB i _ j _
    let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hej_norm : ‖ej‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg ej), EuclideanSpace.norm_sq_eq]
      simp [ej, Pi.single_apply]
    have hmemK : Matrix.toEuclideanLin B ej ∈ K := hB.2 ej hej_norm
    have hmemR := hR_sub hmemK
    rw [Metric.mem_closedBall, dist_zero_right] at hmemR
    have hcoord : |B i j| ≤ ‖Matrix.toEuclideanLin B ej‖ := by
      have hval : (Matrix.toEuclideanLin B ej) i = B i j := by
        simp [ej, Matrix.toLpLin_apply, Matrix.mulVec_single]
      rw [← hval]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Matrix.toEuclideanLin B ej) i
    exact abs_le.mp (hcoord.trans hmemR)
  have h𝒮_comp : IsCompact 𝒮 := IsCompact.of_isClosed_subset hBox_comp h𝒮_closed h𝒮_sub_Box
  obtain ⟨A, hA_mem, hA_max⟩ := h𝒮_comp.exists_isMaxOn h𝒮_ne (continuous_id.matrix_det.continuousOn)
  have hA_det_pos : 0 < A.det := by
    have hle : (r • (1 : Matrix (Fin m) (Fin m) ℝ)).det ≤ A.det := hA_max hr_mem
    have hrdet : (r • (1 : Matrix (Fin m) (Fin m) ℝ)).det = r ^ m := by
      simp
    rw [hrdet] at hle
    exact lt_of_lt_of_le (pow_pos hr_pos m) hle
  have hA_pd : A.PosDef := posDef_posSemidef_of_det_pos hA_mem.1 hA_det_pos
  refine ⟨A, ⟨hA_pd, hA_mem.2, fun B hB1 hB2 => hA_max ⟨hB1, hB2⟩⟩, ?_⟩
  rintro A' ⟨hA'_pd, hA'_adm, hA'_max⟩
  by_contra hne
  have hdet_eq : A'.det = A.det := le_antisymm (hA_max ⟨hA'_pd.posSemidef, hA'_adm⟩)
    (hA'_max A hA_mem.1 hA_mem.2)
  let A_mid : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (A' + A)
  have hmid_adm : IsAdmissibleEllipsoid K A_mid := by
    refine ⟨(hA'_pd.posSemidef.add hA_mem.1).smul (by norm_num), fun x hx => ?_⟩
    have hlin : Matrix.toEuclideanLin A_mid x =
        (1 / 2 : ℝ) • Matrix.toEuclideanLin A' x + (1 / 2 : ℝ) • Matrix.toEuclideanLin A x := by
      simp [A_mid, map_smul, map_add]
    rw [hlin]
    exact hK_conv (hA'_adm x hx) (hA_mem.2 x hx) (by norm_num) (by norm_num) (by norm_num)
  let S : Matrix (Fin m) (Fin m) ℝ := posDefInvSqrt A' hA'_pd
  let S_half : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A' hA'_pd
  have hS_herm : S.IsHermitian := posDefInvSqrt_isHermitian A' hA'_pd
  have hS_unit : IsUnit S := posDefInvSqrt_isUnit A' hA'_pd
  let M : Matrix (Fin m) (Fin m) ℝ := S * A * S
  have hM_pd : M.PosDef := posDef_conj_of_isUnit hA_pd hS_herm hS_unit
  have hM_herm : M.IsHermitian := hM_pd.isHermitian
  have hSAS : S * A' * S = 1 := by
    calc S * A' * S = S * (S_half * S_half) * S := by rw [posDefSqrt_mul_self]
      _ = (S * S_half) * (S_half * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [posDefInvSqrt_mul_posDefSqrt, posDefSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hS_det_sq : S.det * S.det * A'.det = 1 := by
    have := congrArg Matrix.det hSAS
    simpa [Matrix.det_mul, mul_assoc, mul_left_comm, mul_comm] using this
  have hM_det : M.det = 1 := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul, ← hdet_eq]
    linarith [show S.det * A'.det * S.det = S.det * S.det * A'.det by ring]
  have hM_ne_one : M ≠ 1 := by
    intro hM1
    apply hne
    calc A' = 1 * A' * 1 := by simp
      _ = (S_half * S) * A' * (S * S_half) := by
          rw [posDefSqrt_mul_posDefInvSqrt, posDefInvSqrt_mul_posDefSqrt]
      _ = S_half * (S * A' * S) * S_half := by simp only [Matrix.mul_assoc]
      _ = S_half * M * S_half := by rw [hSAS, hM1]
      _ = (S_half * S) * A * (S * S_half) := by simp only [M, Matrix.mul_assoc]
      _ = A := by rw [posDefSqrt_mul_posDefInvSqrt, posDefInvSqrt_mul_posDefSqrt, Matrix.one_mul,
          Matrix.mul_one]
  let μ : Fin m → ℝ := hM_herm.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := fun i => hM_pd.eigenvalues_pos i
  have hμ_ne : ∃ i₀ : Fin m, μ i₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hM_ne_one
    have hspec := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ μ) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext i
      simpa using hall i
    rw [hspec, hdiag, Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
  let U_M := (hM_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU_M_mul : U_M * star U_M = 1 := by
    change (hM_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      star (hM_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1
    rw [← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  have hU_M_det : U_M.det * (star U_M).det = 1 := by
    rw [← Matrix.det_mul, hU_M_mul, Matrix.det_one]
  have hmid_conj : S * A_mid * S = (1 / 2 : ℝ) • (1 + M) := by
    dsimp [A_mid, M]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hSAS]
  have hmid_diag : (1 / 2 : ℝ) • (1 + M) =
      U_M * Matrix.diagonal (fun i => (1 + μ i) / 2) * star U_M := by
    have hspec := hM_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = U_M * 1 * star U_M := by
      rw [Matrix.mul_one, hU_M_mul]
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, μ, div_eq_inv_mul]
  have hprod_gt : 1 < ∏ i : Fin m, (1 + μ i) / 2 := by
    have hprod_sqrt : ∏ i : Fin m, Real.sqrt (μ i) = 1 := by
      have hsq : (∏ i : Fin m, Real.sqrt (μ i)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]
        have heq : (∏ i : Fin m, Real.sqrt (μ i) ^ 2) = ∏ i : Fin m, μ i :=
          Finset.prod_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hμ_pos i))
        rw [heq]
        have hdet_eq' := hM_herm.det_eq_prod_eigenvalues
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_eq'
        linarith [hM_det]
      have hnonneg : 0 ≤ ∏ i : Fin m, Real.sqrt (μ i) :=
        Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      nlinarith
    conv_lhs => rw [← hprod_sqrt]
    rcases hμ_ne with ⟨i₀, hi₀⟩
    have hle_all : ∀ i : Fin m, Real.sqrt (μ i) ≤ (1 + μ i) / 2 := fun i => by
      have hsq : 0 ≤ (1 - Real.sqrt (μ i)) ^ 2 := sq_nonneg _
      have hsq2 : Real.sqrt (μ i) ^ 2 = μ i := Real.sq_sqrt (le_of_lt (hμ_pos i))
      linarith
    have hlt_i₀ : Real.sqrt (μ i₀) < (1 + μ i₀) / 2 := by
      have hsne : Real.sqrt (μ i₀) ≠ 1 := by
        intro h1
        apply hi₀
        have := congrArg (· ^ 2) h1
        rwa [Real.sq_sqrt (le_of_lt (hμ_pos i₀)), one_pow] at this
      have hsq : 0 < (1 - Real.sqrt (μ i₀)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsne.symm)
      have hsq2 : Real.sqrt (μ i₀) ^ 2 = μ i₀ := Real.sq_sqrt (le_of_lt (hμ_pos i₀))
      linarith
    conv_lhs => rw [← Finset.mul_prod_erase Finset.univ (fun i => Real.sqrt (μ i)) (Finset.mem_univ i₀)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ (fun i => (1 + μ i) / 2) (Finset.mem_univ i₀)]
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, Real.sqrt (μ j) :=
      Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hμ_pos j)
    have hprod_le : ∏ j ∈ Finset.univ.erase i₀, Real.sqrt (μ j) ≤
        ∏ j ∈ Finset.univ.erase i₀, (1 + μ j) / 2 :=
      Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hle_all j)
    exact mul_lt_mul_of_nonneg_of_pos hlt_i₀ hprod_le (Real.sqrt_nonneg _)
      (lt_of_lt_of_le hprod_pos hprod_le)
  have hconj_det : 1 < (S * A_mid * S).det := by
    rw [hmid_conj, hmid_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc 1 < ∏ i : Fin m, (1 + μ i) / 2 := hprod_gt
      _ = U_M.det * (∏ i : Fin m, (1 + μ i) / 2) * (star U_M).det := by
          calc ∏ i : Fin m, (1 + μ i) / 2
            _ = (U_M.det * (star U_M).det) * ∏ i : Fin m, (1 + μ i) / 2 := by
                rw [hU_M_det, one_mul]
            _ = U_M.det * (∏ i : Fin m, (1 + μ i) / 2) * (star U_M).det := by ring
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hS_det_sq
    norm_num at hS_det_sq
  have hS_det_sq_pos : 0 < S.det * S.det := mul_self_pos.mpr hS_det_ne
  have hA_mid_gt : A'.det < A_mid.det := by
    have hmul : S.det * S.det * A'.det < S.det * S.det * A_mid.det := by
      rw [hS_det_sq]
      calc 1 < (S * A_mid * S).det := hconj_det
        _ = S.det * S.det * A_mid.det := by
            rw [Matrix.det_mul, Matrix.det_mul]; ring
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hS_det_sq_pos)
  rw [hdet_eq] at hA_mid_gt
  exact absurd (hA_max hmid_adm) (not_le_of_gt hA_mid_gt)

/-- Existence of John's ellipsoid (alias of `exists_unique_johnEllipsoid`). -/
theorem exists_johnEllipsoid {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K) :
    ∃ A : Matrix (Fin m) (Fin m) ℝ,
      A.PosDef ∧
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin A x ∈ K) ∧
      (∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
        (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
        B.det ≤ A.det) :=
  (exists_unique_johnEllipsoid hm K hK_comp hK_conv hK_zero).exists

/-- The canonical John ellipsoid matrix of `K`. -/
noncomputable def johnEllipsoid {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K) :
    Matrix (Fin m) (Fin m) ℝ :=
  (exists_johnEllipsoid hm K hK_comp hK_conv hK_zero).choose

lemma johnEllipsoid_posDef {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K) :
    (johnEllipsoid hm K hK_comp hK_conv hK_zero).PosDef :=
  (exists_johnEllipsoid hm K hK_comp hK_conv hK_zero).choose_spec.1

lemma johnEllipsoid_mem {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ ≤ 1) :
    Matrix.toEuclideanLin (johnEllipsoid hm K hK_comp hK_conv hK_zero) x ∈ K :=
  (exists_johnEllipsoid hm K hK_comp hK_conv hK_zero).choose_spec.2.1 x hx

lemma johnEllipsoid_max_det {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    {B : Matrix (Fin m) (Fin m) ℝ} (hB_psd : B.PosSemidef)
    (hB_adm : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) :
    B.det ≤ (johnEllipsoid hm K hK_comp hK_conv hK_zero).det :=
  (exists_johnEllipsoid hm K hK_comp hK_conv hK_zero).choose_spec.2.2 B hB_psd hB_adm

/-- **Symmetry invariance (linear isometry form)**: Any linear isometry `Q` preserving `K`
commutes with the John ellipsoid `A`. -/
theorem johnEllipsoid_invariant_isometry {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    {A : Matrix (Fin m) (Fin m) ℝ}
    (hA_pd : A.PosDef)
    (hA_adm : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin A x ∈ K)
    (hA_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ A.det)
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (hQK : ∀ x : EuclideanSpace ℝ (Fin m), Q x ∈ K ↔ x ∈ K) :
    Q.toLinearMap ∘ₗ Matrix.toEuclideanLin A = Matrix.toEuclideanLin A ∘ₗ Q.toLinearMap := by
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm Q.toLinearMap
  have hQ_adj : Q.toLinearMap.adjoint = Q.symm.toLinearMap := by
    refine LinearMap.ext fun x => ext_inner_left ℝ fun y => ?_
    rw [LinearMap.adjoint_inner_right]
    calc inner ℝ (Q y) x = inner ℝ (Q y) (Q (Q.symm x)) := by simp
      _ = inner ℝ y (Q.symm x) := Q.inner_map_map y (Q.symm x)
  have hUt : Uᵀ = Matrix.toEuclideanLin.symm Q.symm.toLinearMap := by
    apply Matrix.toEuclideanLin.injective
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    rw [hadj]
    simp [U, hQ_adj]
  have hUU : U * Uᵀ = 1 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
    simp [U, hUt]
  let B : Matrix (Fin m) (Fin m) ℝ := U * A * Uᵀ
  have hB_lin : Matrix.toEuclideanLin B = Q.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ Q.symm.toLinearMap := by
    change Matrix.toLpLin 2 2 (U * A * Uᵀ) = _
    simp [Matrix.toLpLin_mul_same, U, hUt, LinearMap.comp_assoc]
  have hB_pd : B.PosDef := by
    have hM_herm : B.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hAt : Aᵀ = A := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_pd.isHermitian.eq
      simp [B, Matrix.transpose_mul, Matrix.mul_assoc, hAt]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun x hx => ?_⟩
    have hUtx : Uᵀ *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have := congrArg (fun v => U *ᵥ v) hzero
      simpa [Matrix.mulVec_mulVec, hUU] using this
    have heq : x ⬝ᵥ (B *ᵥ x) = (Uᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Uᵀ *ᵥ x)) := by
      dsimp [B]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdot : ∀ v : Fin m → ℝ, x ⬝ᵥ (U *ᵥ v) = (Uᵀ *ᵥ x) ⬝ᵥ v := fun v => by
        have := dotProduct_conjTranspose_mulVec Uᵀ x v
        simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          star_trivial] at this
        exact this
      exact hdot (A *ᵥ (Uᵀ *ᵥ x))
    simpa only [star_trivial] using heq ▸ hA_pd.dotProduct_mulVec_pos hUtx
  have hB_adm : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K := by
    intro x hx
    rw [hB_lin]
    change Q (Matrix.toEuclideanLin A (Q.symm x)) ∈ K
    rw [hQK]
    exact hA_adm (Q.symm x) (by simpa using hx)
  have hB_det : B.det = A.det := by
    dsimp [B]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hU_det_sq : U.det * U.det = 1 := by
      have := congrArg Matrix.det hUU
      simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using this
    calc U.det * A.det * U.det = (U.det * U.det) * A.det := by ring
      _ = A.det := by rw [hU_det_sq, one_mul]
  have hB_max : ∀ C : Matrix (Fin m) (Fin m) ℝ, C.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin C x ∈ K) →
      C.det ≤ B.det := fun C hC1 hC2 => hB_det.symm ▸ hA_max C hC1 hC2
  have hBA : B = A :=
    (exists_unique_johnEllipsoid hm K hK_comp hK_conv hK_zero).unique
      ⟨hB_pd, hB_adm, hB_max⟩ ⟨hA_pd, hA_adm, hA_max⟩
  have hlin_eq : Q.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ Q.symm.toLinearMap =
      Matrix.toEuclideanLin A := by
    rw [← hB_lin, hBA]
  ext x i
  have hcomp := congrArg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) => f (Q x)) hlin_eq
  simpa using congrFun (congrArg WithLp.ofLp hcomp) i

/-- **Symmetry invariance (orthogonal matrix form)**: Any orthogonal matrix `U` preserving `K`
satisfies `U * A * Uᵀ = A`. -/
theorem johnEllipsoid_invariant {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    {A : Matrix (Fin m) (Fin m) ℝ}
    (hA_pd : A.PosDef)
    (hA_adm : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin A x ∈ K)
    (hA_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ A.det)
    (U : Matrix (Fin m) (Fin m) ℝ) (hU : Uᵀ * U = 1)
    (hUK : ∀ x : EuclideanSpace ℝ (Fin m), Matrix.toEuclideanLin U x ∈ K ↔ x ∈ K) :
    U * A * Uᵀ = A := by
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearEquiv :=
        { toFun := Matrix.toEuclideanLin U
          invFun := Matrix.toEuclideanLin Uᵀ
          left_inv := fun x => by
            rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hU,
              Matrix.toLpLin_one, LinearMap.id_apply]
          right_inv := fun x => by
            rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hUU,
              Matrix.toLpLin_one, LinearMap.id_apply]
          map_add' := map_add _
          map_smul' := map_smul _ }
      norm_map' := fun x => by
        change ‖Matrix.toEuclideanLin U x‖ = ‖x‖
        have hinner : inner ℝ (Matrix.toEuclideanLin U x) (Matrix.toEuclideanLin U x) = inner ℝ x x := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            Matrix.toLpLin_apply]
          change (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
          have hdot : (U *ᵥ x.ofLp) ⬝ᵥ (U *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ x.ofLp)) := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial] using
              (dotProduct_conjTranspose_mulVec U x.ofLp (U *ᵥ x.ofLp)).symm
          rw [hdot, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hinner] }
  have hcomm := johnEllipsoid_invariant_isometry hm K hK_comp hK_conv hK_zero hA_pd hA_adm hA_max Q hUK
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  change Q.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ Q.symm.toLinearMap = Matrix.toEuclideanLin A
  ext x i
  have hcomp := congrArg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) =>
    f (Q.symm x)) hcomm
  simpa using congrFun (congrArg WithLp.ofLp hcomp) i

/-! ## Section 3: John Contact Decomposition -/

private lemma matrix_strongDual_repr {m : ℕ}
    (f : StrongDual ℝ (Matrix (Fin m) (Fin m) ℝ)) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, ∀ M : Matrix (Fin m) (Fin m) ℝ, f M = (S * M).trace := by
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => f (Matrix.single j i 1)
  refine ⟨S, fun M => ?_⟩
  have hM : M = ∑ i : Fin m, ∑ j : Fin m, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_lhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp [S]
  ring

private lemma trace_transpose_mul_symm {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ)
    (hM : Mᵀ = M) : (Sᵀ * M).trace = (S * M).trace := by
  calc (Sᵀ * M).trace = (Sᵀ * M)ᵀ.trace := (Matrix.trace_transpose _).symm
    _ = (Mᵀ * S).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (M * S).trace := by rw [hM]
    _ = (S * M).trace := Matrix.trace_mul_comm M S

private lemma trace_mul_vecMulVec {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : Sᵀ = S) (v : Fin m → ℝ) :
    (S * Matrix.vecMulVec v v).trace = v ⬝ᵥ (S *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hSij := congrFun (congrFun hS j) i
  dsimp at hSij
  rw [hSij]
  ring

private lemma john_contact_det_gt {m : ℕ} (S₁ : Matrix (Fin m) (Fin m) ℝ)
    (hS₁_symm : S₁ᵀ = S₁) (hS₁_trace : 0 < S₁.trace) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      (1 + ε • S₁).PosDef ∧ 1 < (1 + ε • S₁).det := by
  have hS₁_herm : S₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS₁_symm
  let B : ℝ → Matrix (Fin m) (Fin m) ℝ := fun ε => 1 + ε • S₁
  let μ : Fin m → ℝ := hS₁_herm.eigenvalues
  let U := (hS₁_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU_mul : U * star U = 1 := by
    change (hS₁_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      star (hS₁_herm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) = 1
    rw [← Unitary.coe_star]
    exact Unitary.coe_mul_star_self _
  have hB_diag : ∀ ε : ℝ, B ε = U * Matrix.diagonal (fun i => 1 + ε * μ i) * star U := by
    intro ε
    have hspec := hS₁_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = U * 1 * star U := by
      rw [Matrix.mul_one, hU_mul]
    dsimp [B]
    have h_smul : ε • (U * Matrix.diagonal (RCLike.ofReal ∘ hS₁_herm.eigenvalues) * star U) =
        U * (ε • Matrix.diagonal (RCLike.ofReal ∘ hS₁_herm.eigenvalues)) * star U := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    conv_lhs => rw [h1, hspec, h_smul]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, μ]
  have hB_det : ∀ ε : ℝ, (B ε).det = ∏ i : Fin m, (1 + ε * μ i) := by
    intro ε
    rw [hB_diag ε, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUU : U.det * (star U).det = 1 := by
      rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    calc U.det * (∏ i : Fin m, (1 + ε * μ i)) * (star U).det
      _ = (U.det * (star U).det) * ∏ i : Fin m, (1 + ε * μ i) := by ring
      _ = ∏ i : Fin m, (1 + ε * μ i) := by rw [hUU, one_mul]
  have hsum_μ : ∑ i : Fin m, μ i = S₁.trace := by
    have := hS₁_herm.trace_eq_sum_eigenvalues
    simpa [μ] using this.symm
  let p : ℝ → ℝ := fun ε => ∏ i : Fin m, (1 + ε * μ i)
  have hp_deriv : HasDerivAt p S₁.trace 0 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun ε : ℝ => 1 + ε * μ i) (μ i) 0 := fun i _ =>
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).mul_const (μ i))).congr_deriv
        (by simp)
    have hprod := HasDerivAt.fun_finsetProd hterm
    have hsum_eq : (∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, (1 + (0 : ℝ) * μ j)) • μ i) =
        S₁.trace := by
      simp [hsum_μ]
    exact hprod.congr_deriv hsum_eq
  have htend : Filter.Tendsto (fun ε : ℝ => (p ε - p 0) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds S₁.trace) := by
    simpa [zero_add, div_eq_inv_mul] using hp_deriv.tendsto_slope_zero_right
  have hev_gt : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (p ε - p 0) / ε :=
    htend (Ioi_mem_nhds hS₁_trace)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev_gt
  let boundμ : ℝ := 1 + ∑ i : Fin m, |μ i|
  have hboundμ_pos : 0 < boundμ := by positivity
  refine ⟨min δ₁ (boundμ⁻¹), lt_min hδ₁_pos (inv_pos.mpr hboundμ_pos), fun ε hε_pos hε_lt => ?_⟩
  have hε_δ₁ : ε ∈ Metric.ball (0 : ℝ) δ₁ ∩ Set.Ioi 0 := by
    refine ⟨?_, hε_pos⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (le_of_lt hε_pos)]
    exact lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hslope : 0 < (p ε - p 0) / ε := hδ₁_prop hε_δ₁
  have hp1 : 1 < p ε := by
    have hp0 : p 0 = 1 := by simp [p]
    rw [hp0] at hslope
    linarith [mul_pos hslope hε_pos, show (p ε - 1) / ε * ε = p ε - 1 by field_simp]
  have hdet_gt : 1 < (B ε).det := by simpa [p, hB_det ε] using hp1
  have hB_psd : (B ε).PosSemidef := by
    rw [hB_diag ε]
    refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hε_bd : ε < boundμ⁻¹ := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hmul_le : ε * |μ i| ≤ ε * boundμ := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)
      have hi : |μ i| ≤ ∑ j : Fin m, |μ j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (μ j)) (Finset.mem_univ i)
      linarith
    have hlt1 : ε * |μ i| < 1 := by
      have : ε * boundμ < 1 := by
        simpa [mul_comm, ne_of_gt hboundμ_pos] using
          mul_lt_mul_of_pos_right hε_bd hboundμ_pos
      linarith
    linarith [neg_abs_le (μ i), show -(ε * |μ i|) ≤ ε * μ i by
      nlinarith [neg_abs_le (μ i), hε_pos]]
  exact ⟨posDef_posSemidef_of_det_pos hB_psd (by linarith), hdet_gt⟩

private lemma john_contact_sep_seq {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (S₁ : Matrix (Fin m) (Fin m) ℝ)
    (hno : ¬ ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 → Matrix.toEuclideanLin (1 + ε • S₁) v ∈ K) :
    ∃ (ε : ℕ → ℝ) (v w : ℕ → EuclideanSpace ℝ (Fin m)),
      (∀ n, 0 < ε n) ∧
      (∀ n, ε n < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, ‖v n‖ ≤ 1) ∧
      (∀ n, ‖w n‖ = 1) ∧
      (∀ n, ∀ x ∈ K, inner ℝ (w n) x < inner ℝ (w n) (Matrix.toEuclideanLin (1 + ε n • S₁) (v n))) := by
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / ((n : ℝ) + 1) ∧
      ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 ∧ Matrix.toEuclideanLin (1 + ε • S₁) v ∉ K :=
    fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose ε hε_pos hε_lt v hv_norm hv_out using hseq
  have hsep : ∀ n : ℕ, ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 ∧
      (∀ x ∈ K, inner ℝ w x < inner ℝ w (Matrix.toEuclideanLin (1 + ε n • S₁) (v n))) := by
    intro n
    obtain ⟨g, α₀, hg_lt, hα₀_lt⟩ :=
      geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed (hv_out n)
    let y : EuclideanSpace ℝ (Fin m) := (InnerProductSpace.toDual ℝ _).symm g
    have hy_apply : ∀ z, g z = inner ℝ y z := fun z => by
      simp [y]
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ K := interior_subset hK_zero
      have hg0 : g 0 < g (Matrix.toEuclideanLin (1 + ε n • S₁) (v n)) :=
        (hg_lt 0 h0_mem).trans hα₀_lt
      rw [hy_apply, hy_apply, hy0, inner_zero_left, inner_zero_left] at hg0
      exact lt_irrefl 0 hg0
    let w : EuclideanSpace ℝ (Fin m) := ‖y‖⁻¹ • y
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hy_ne
    refine ⟨w, hw_norm, fun x hx => ?_⟩
    have hlt : g x < g (Matrix.toEuclideanLin (1 + ε n • S₁) (v n)) := (hg_lt x hx).trans hα₀_lt
    rw [hy_apply, hy_apply] at hlt
    simp only [w, inner_smul_left, RCLike.conj_to_real]
    exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr (norm_pos_iff.mpr hy_ne))
  choose w hw_norm hw_sep using hsep
  exact ⟨ε, v, w, hε_pos, hε_lt, hv_norm, hw_norm, hw_sep⟩

private lemma john_contact_subseq_extract {m : ℕ}
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < 1 / ((n : ℝ) + 1))
    (v w : ℕ → EuclideanSpace ℝ (Fin m))
    (hv_norm : ∀ n, ‖v n‖ ≤ 1) (hw_norm : ∀ n, ‖w n‖ = 1) :
    ∃ (w₀ v₀ : EuclideanSpace ℝ (Fin m)) (sub : ℕ → ℕ),
      ‖w₀‖ = 1 ∧ ‖v₀‖ ≤ 1 ∧
      Filter.Tendsto (fun n => ε (sub n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => w (sub n)) Filter.atTop (nhds w₀) ∧
      Filter.Tendsto (fun n => v (sub n)) Filter.atTop (nhds v₀) := by
  let P_comp : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  have hP_comp : IsCompact P_comp :=
    (isCompact_sphere 0 1).prod (isCompact_closedBall 0 1)
  have hpair_mem : ∀ n : ℕ, (w n, v n) ∈ P_comp := fun n =>
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hw_norm n,
     by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm n⟩
  obtain ⟨⟨w₀, v₀⟩, hwv₀_mem, sub, hsub_mono, hsub_tend⟩ := hP_comp.tendsto_subseq hpair_mem
  refine ⟨w₀, v₀, sub, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [P_comp, Metric.mem_sphere, dist_zero_right] using hwv₀_mem.1
  · simpa [P_comp, Metric.mem_closedBall, dist_zero_right] using hwv₀_mem.2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_mono.tendsto_atTop)
      (fun n => le_of_lt (hε_pos (sub n)))
      (fun n => le_of_lt (hε_lt (sub n)))
  · exact continuous_fst.continuousAt.tendsto.comp hsub_tend
  · exact continuous_snd.continuousAt.tendsto.comp hsub_tend

private lemma john_contact_adm_contradiction {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < 1 / ((n : ℝ) + 1))
    (v w : ℕ → EuclideanSpace ℝ (Fin m))
    (hv_norm : ∀ n, ‖v n‖ ≤ 1) (hw_norm : ∀ n, ‖w n‖ = 1)
    (hw_sep' : ∀ n : ℕ, ∀ x ∈ K, inner ℝ (w n) x < inner ℝ (w n) (v n + ε n • T (v n)))
    (hT_neg : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      (∀ x ∈ K, inner ℝ u x ≤ 1) → inner ℝ u (T u) < 0) : False := by
  obtain ⟨w₀, v₀, sub, hw₀_norm, hv₀_norm, hε_tend, hw_tend, hv_tend⟩ :=
    john_contact_subseq_extract ε hε_pos hε_lt v w hv_norm hw_norm
  have hT_tend : Filter.Tendsto (fun n => T (v (sub n))) Filter.atTop (nhds (T v₀)) :=
    (LinearMap.continuous_of_finiteDimensional T).continuousAt.tendsto.comp hv_tend
  have hB_eval_tend : Filter.Tendsto
      (fun n => v (sub n) + ε (sub n) • T (v (sub n))) Filter.atTop (nhds v₀) := by
    have h0 : Filter.Tendsto (fun n => ε (sub n) • T (v (sub n))) Filter.atTop (nhds 0) := by
      simpa using hε_tend.smul hT_tend
    simpa using hv_tend.add h0
  have h1_le_inner : 1 ≤ inner ℝ w₀ v₀ := by
    have hlt1 : ∀ n : ℕ, 1 < inner ℝ (w (sub n)) (v (sub n) + ε (sub n) • T (v (sub n))) := by
      intro n
      have hw_memK : w (sub n) ∈ K := hK_unit (w (sub n)) (le_of_eq (hw_norm (sub n)))
      have heq1 : inner ℝ (w (sub n)) (w (sub n)) = 1 := by
        rw [real_inner_self_eq_norm_sq, hw_norm (sub n), one_pow]
      linarith only [hw_sep' (sub n) (w (sub n)) hw_memK, heq1]
    exact ge_of_tendsto (hw_tend.inner hB_eval_tend)
      (Filter.Eventually.of_forall fun n => le_of_lt (hlt1 n))
  have hinner_le1 : inner ℝ w₀ v₀ ≤ 1 := by
    calc inner ℝ w₀ v₀ ≤ ‖w₀‖ * ‖v₀‖ := real_inner_le_norm w₀ v₀
      _ ≤ 1 * 1 := by rw [hw₀_norm]; exact mul_le_mul_of_nonneg_left hv₀_norm zero_le_one
      _ = 1 := one_mul 1
  have hinner_eq1 : inner ℝ w₀ v₀ = 1 := le_antisymm hinner_le1 h1_le_inner
  have hv₀_eq_w₀ : v₀ = w₀ := by
    have hv₀_sq : ‖v₀‖ ^ 2 ≤ 1 := by nlinarith only [hv₀_norm, norm_nonneg v₀]
    have hsq0 : ‖w₀ - v₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hw₀_norm, hinner_eq1]
      linarith only [hv₀_sq]
    have h0 : ‖w₀ - v₀‖ = 0 := by nlinarith only [sq_nonneg ‖w₀ - v₀‖, hsq0]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hw₀_pol : ∀ x ∈ K, inner ℝ w₀ x ≤ 1 := by
    intro x hx
    have hle := le_of_tendsto_of_tendsto (hw_tend.inner tendsto_const_nhds)
      (hw_tend.inner hB_eval_tend)
      (Filter.Eventually.of_forall fun n => le_of_lt (hw_sep' (sub n) x hx))
    linarith only [hinner_eq1, hle]
  have hS₁_pos_term : ∀ n : ℕ, 0 < inner ℝ (w (sub n)) (T (v (sub n))) := by
    intro n
    have hw_memK : w (sub n) ∈ K := hK_unit (w (sub n)) (le_of_eq (hw_norm (sub n)))
    have heq1 : inner ℝ (w (sub n)) (w (sub n)) = 1 := by
      rw [real_inner_self_eq_norm_sq, hw_norm (sub n), one_pow]
    have hlt := hw_sep' (sub n) (w (sub n)) hw_memK
    have hB_exp : inner ℝ (w (sub n)) (v (sub n) + ε (sub n) • T (v (sub n))) =
        inner ℝ (w (sub n)) (v (sub n)) +
          ε (sub n) * inner ℝ (w (sub n)) (T (v (sub n))) := by
      rw [inner_add_right, inner_smul_right]
    have hwv_le : inner ℝ (w (sub n)) (v (sub n)) ≤ 1 := by
      calc inner ℝ (w (sub n)) (v (sub n)) ≤ ‖w (sub n)‖ * ‖v (sub n)‖ :=
            real_inner_le_norm _ _
        _ ≤ 1 * 1 := by
            rw [hw_norm (sub n)]
            exact mul_le_mul_of_nonneg_left (hv_norm (sub n)) zero_le_one
        _ = 1 := one_mul 1
    have hmul_pos : 0 < ε (sub n) * inner ℝ (w (sub n)) (T (v (sub n))) := by
      linarith only [heq1, hlt, hB_exp, hwv_le]
    exact pos_of_mul_pos_right hmul_pos (le_of_lt (hε_pos (sub n)))
  have hS₁_lim_nonneg : 0 ≤ inner ℝ w₀ (T w₀) := by
    have ht : Filter.Tendsto (fun n => inner ℝ (w (sub n)) (T (v (sub n))))
        Filter.atTop (nhds (inner ℝ w₀ (T v₀))) := hw_tend.inner hT_tend
    rw [hv₀_eq_w₀] at ht
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => le_of_lt (hS₁_pos_term n))
  exact absurd (hT_neg w₀ hw₀_norm hw₀_pol) (not_lt.mpr hS₁_lim_nonneg)

private lemma john_contact_adm_exists {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (S₁ : Matrix (Fin m) (Fin m) ℝ)
    (hS₁_neg : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      (∀ x ∈ K, inner ℝ u x ≤ 1) → u.ofLp ⬝ᵥ (S₁ *ᵥ u.ofLp) < 0) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 → Matrix.toEuclideanLin (1 + ε • S₁) v ∈ K := by
  by_contra hno
  obtain ⟨ε, v, w, hε_pos, hε_lt, hv_norm, hw_norm, hw_sep⟩ :=
    john_contact_sep_seq K hK_comp hK_conv hK_zero S₁ hno
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin S₁
  have hw_sep' : ∀ n : ℕ, ∀ x ∈ K,
      inner ℝ (w n) x < inner ℝ (w n) (v n + ε n • T (v n)) := by
    intro n x hx
    have hlin : Matrix.toEuclideanLin (1 + ε n • S₁) (v n) = v n + ε n • T (v n) := by
      simp [T, map_add, map_smul]
    simpa only [hlin] using hw_sep n x hx
  have hT_neg : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      (∀ x ∈ K, inner ℝ u x ≤ 1) → inner ℝ u (T u) < 0 := by
    intro u hu1 hu2
    have hinner_dot : inner ℝ u (T u) = u.ofLp ⬝ᵥ (S₁ *ᵥ u.ofLp) := by
      simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
      rw [dotProduct_comm]
    rw [hinner_dot]
    exact hS₁_neg u hu1 hu2
  exact john_contact_adm_contradiction K hK_unit T ε hε_pos hε_lt v w hv_norm hw_norm hw_sep' hT_neg

private lemma john_contact_separating {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hnot : ((1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∉
      convexHull ℝ ((fun u : EuclideanSpace ℝ (Fin m) => Matrix.vecMulVec u.ofLp u.ofLp) ''
        {u | ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ u x ≤ 1})) :
    ∃ S₁ : Matrix (Fin m) (Fin m) ℝ, S₁ᵀ = S₁ ∧ 0 < S₁.trace ∧
      ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → (∀ x ∈ K, inner ℝ u x ≤ 1) →
        u.ofLp ⬝ᵥ (S₁ *ᵥ u.ofLp) < 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  let S_contact : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ u x ≤ 1}
  have hS_closed : IsClosed S_contact := by
    have heq : S_contact = Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ∩
        ⋂ x : {x : EuclideanSpace ℝ (Fin m) // x ∈ K}, {u | inner ℝ u x.1 ≤ 1} := by
      ext u; simp [S_contact]
    rw [heq]
    refine Metric.isClosed_sphere.inter (isClosed_iInter fun x => ?_)
    exact isClosed_Iic.preimage (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
  have hS_comp : IsCompact S_contact :=
    IsCompact.of_isClosed_subset (isCompact_sphere 0 1) hS_closed fun u hu => by
      simpa [Metric.mem_sphere, dist_zero_right] using hu.1
  let e : Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ] (Fin m → Fin m → ℝ) :=
    { toFun := fun A i j => A i j
      invFun := fun A => Matrix.of A
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ) := fun u i j => u.ofLp i * u.ofLp j
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
  let M₀ : Set (Fin m → Fin m → ℝ) := φ '' S_contact
  let C₀ : Set (Fin m → Fin m → ℝ) := convexHull ℝ M₀
  have hC₀_comp : IsCompact C₀ := isCompact_convexHull_of_isCompact (hS_comp.image hφ_cont)
  have hC₀_conv : Convex ℝ C₀ := convex_convexHull ℝ M₀
  have hnot' : e ((1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∉ C₀ := by
    intro hmem
    apply hnot
    have himg : C₀ = e '' convexHull ℝ
        ((fun u : EuclideanSpace ℝ (Fin m) => Matrix.vecMulVec u.ofLp u.ofLp) '' S_contact) := by
      dsimp [C₀, M₀]
      rw [show (⇑e : Matrix (Fin m) (Fin m) ℝ → (Fin m → Fin m → ℝ)) = e.toLinearMap from rfl,
        LinearMap.image_convexHull e.toLinearMap, Set.image_image]
      congr 1
    rw [himg] at hmem
    rcases hmem with ⟨A, hA, hAe⟩
    exact (e.injective hAe) ▸ hA
  obtain ⟨f, α, hf_lt, hα_lt⟩ :=
    geometric_hahn_banach_closed_point hC₀_conv hC₀_comp.isClosed hnot'
  let fM : StrongDual ℝ (Matrix (Fin m) (Fin m) ℝ) :=
    { toLinearMap := f.toLinearMap ∘ₗ e.toLinearMap
      cont := f.continuous.comp (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i)) }
  obtain ⟨S, hf_eq⟩ := matrix_strongDual_repr fM
  let S₁ : Matrix (Fin m) (Fin m) ℝ :=
    (1 / 2 : ℝ) • (S + Sᵀ) - α • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hS₁_symm : S₁ᵀ = S₁ := by
    dsimp [S₁]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_one, add_comm]
  have hS₁_trace : 0 < S₁.trace := by
    have hα' : α < (1 / (m : ℝ)) * S.trace := by
      have h1 : α < fM ((1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := hα_lt
      rw [hf_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h1
      exact h1
    have htr : S₁.trace = S.trace - (m : ℝ) * α := by
      dsimp [S₁]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp only [smul_eq_mul]
      ring
    rw [htr]
    have hmα : (m : ℝ) * α < S.trace := by
      have := mul_lt_mul_of_pos_left hα' hm_pos
      simpa [mul_assoc, ne_of_gt hm_pos] using this
    exact sub_pos.mpr hmα
  refine ⟨S₁, hS₁_symm, hS₁_trace, ?_⟩
  intro u hu1 hu2
  let P_u : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec u.ofLp u.ofLp
  have hP_symm : P_uᵀ = P_u := by
    ext i j; simp [P_u, Matrix.vecMulVec_apply, mul_comm]
  have hP_tr : P_u.trace = 1 := by
    have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [P_u, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq] using hnorm
  have he_P : e P_u = φ u := by
    ext i j; rfl
  have hf_u : fM P_u < α := by
    have h1 : f (φ u) < α := hf_lt (φ u) (subset_convexHull ℝ M₀ ⟨u, ⟨hu1, hu2⟩, rfl⟩)
    change f (e P_u) < α
    rw [he_P]
    exact h1
  have heq : u.ofLp ⬝ᵥ (S₁ *ᵥ u.ofLp) = fM P_u - α := by
    rw [← trace_mul_vecMulVec S₁ hS₁_symm u.ofLp]
    change (S₁ * P_u).trace = fM P_u - α
    dsimp [S₁]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
      trace_transpose_mul_symm S P_u hP_symm, Matrix.trace_smul, hP_tr, hf_eq]
    simp only [smul_eq_mul]
    ring
  rw [heq]
  exact sub_neg.mpr hf_u

private lemma john_contact_half_step {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1) :
    ((1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∈
      convexHull ℝ ((fun u : EuclideanSpace ℝ (Fin m) => Matrix.vecMulVec u.ofLp u.ofLp) ''
        {u | ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ u x ≤ 1}) := by
  by_contra hnot
  obtain ⟨S₁, hS₁_symm, hS₁_trace, hS₁_neg⟩ := john_contact_separating hm K hnot
  obtain ⟨ε₁, hε₁_pos, hB_pd_det⟩ := john_contact_det_gt S₁ hS₁_symm hS₁_trace
  obtain ⟨ε₂, hε₂_pos, hε₂_adm⟩ :=
    john_contact_adm_exists K hK_comp hK_conv hK_zero hK_unit S₁ hS₁_neg
  let ε : ℝ := min ε₁ ε₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hm_lt : ε < min ε₁ ε₂ := half_lt_self (lt_min hε₁_pos hε₂_pos)
  have hε_lt₁ : ε < ε₁ := lt_of_lt_of_le hm_lt (min_le_left _ _)
  have hε_lt₂ : ε < ε₂ := lt_of_lt_of_le hm_lt (min_le_right _ _)
  obtain ⟨hB_pd, hB_det_gt⟩ := hB_pd_det ε hε_pos hε_lt₁
  have hB_le : (1 + ε • S₁).det ≤ 1 := hK_max (1 + ε • S₁) hB_pd.posSemidef (hε₂_adm ε hε_pos hε_lt₂)
  exact absurd hB_le (not_le_of_gt hB_det_gt)

/-- **John Contact Decomposition (`.tex:416-421`)**:
When `K ⊆ EuclideanSpace ℝ (Fin m)` (`1 ≤ m`) is a compact convex body with `0 ∈ interior K`
whose John ellipsoid is the closed unit ball (`1` is admissible and maximizes `det`),
there exist `k : ℕ`, positive weights `c : Fin k → ℝ`, and unit contact vectors
`u : Fin k → EuclideanSpace ℝ (Fin m)` in the polar `K°` (`∀ x ∈ K, inner ℝ (u j) x ≤ 1`)
such that `∑ j, c j = m` and `∑ j, c j • (inner ℝ (u j) v • u j) = v` for all `v`. -/
theorem john_contact_decomposition {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (u : Fin k → EuclideanSpace ℝ (Fin m)),
      (∀ j, 0 < c j) ∧
      (∀ j, ‖u j‖ = 1) ∧
      (∀ j, ∀ x ∈ K, inner ℝ (u j) x ≤ 1) ∧
      (∑ j, c j = (m : ℝ)) ∧
      (∀ v : EuclideanSpace ℝ (Fin m), ∑ j : Fin k, c j • (inner ℝ (u j) v • u j) = v) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  let S_contact : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | ‖u‖ = 1 ∧ ∀ x ∈ K, inner ℝ u x ≤ 1}
  let φ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ :=
    fun u => Matrix.vecMulVec u.ofLp u.ofLp
  have hC₀_mem := john_contact_half_step hm K hK_comp hK_conv hK_zero hK_unit hK_max
  -- Apply Carathéodory to `(1 / m) • 1 ∈ C₀`.
  obtain ⟨ι, hfin, z, w, hz_range, _, hw_pos, hw_sum, hw_z⟩ :=
    eq_pos_convex_span_of_mem_convexHull hC₀_mem
  let _ := hfin
  let k : ℕ := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  have hu_ex : ∀ j : Fin k, ∃ u_j ∈ S_contact, φ u_j = z (e.symm j) := fun j =>
    hz_range ⟨e.symm j, rfl⟩
  choose u hu_mem hu_eq using hu_ex
  let c : Fin k → ℝ := fun j => (m : ℝ) * w (e.symm j)
  have hc_pos : ∀ j, 0 < c j := fun j => mul_pos hm_pos (hw_pos (e.symm j))
  have hc_mat : ∑ j : Fin k, c j • φ (u j) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    calc ∑ j : Fin k, c j • φ (u j)
      _ = ∑ j : Fin k, ((m : ℝ) * w (e.symm j)) • z (e.symm j) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hu_eq j]
      _ = (m : ℝ) • ∑ j : Fin k, w (e.symm j) • z (e.symm j) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
      _ = (m : ℝ) • ∑ i : ι, w i • z i := by
          congr 1
          exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = (m : ℝ) • ((1 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) := by rw [hw_z]
      _ = 1 := by rw [smul_smul, mul_one_div_cancel (ne_of_gt hm_pos), one_smul]
  have hc_sum : ∑ j : Fin k, c j = (m : ℝ) := by
    calc ∑ j : Fin k, c j
      _ = (m : ℝ) * ∑ j : Fin k, w (e.symm j) := by
          rw [Finset.mul_sum]
      _ = (m : ℝ) * ∑ i : ι, w i := by
          congr 1
          exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = (m : ℝ) := by rw [hw_sum, mul_one]
  refine ⟨k, c, u, hc_pos, fun j => (hu_mem j).1, fun j => (hu_mem j).2, hc_sum, fun v => ?_⟩
  have hrank1 : ∀ j : Fin k, Matrix.toEuclideanLin (φ (u j)) v = inner ℝ (u j) v • u j := by
    intro j
    apply WithLp.ofLp_injective
    ext i
    simp only [φ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  calc ∑ j : Fin k, c j • (inner ℝ (u j) v • u j)
    _ = ∑ j : Fin k, c j • Matrix.toEuclideanLin (φ (u j)) v := by
        refine Finset.sum_congr rfl fun j _ => by rw [hrank1 j]
    _ = (Matrix.toEuclideanLin (∑ j : Fin k, c j • φ (u j))) v := by
        simp [map_sum, map_smul]
    _ = v := by rw [hc_mat, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Symmetric-body corollary of `john_contact_decomposition`: additionally yields
`‖inner ℝ (u j) x‖ ≤ 1` (`|inner ℝ (u j) x| ≤ 1`) for all `x ∈ K`. -/
theorem john_contact_decomposition_symm {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (u : Fin k → EuclideanSpace ℝ (Fin m)),
      (∀ j, 0 < c j) ∧
      (∀ j, ‖u j‖ = 1) ∧
      (∀ j, ∀ x ∈ K, |inner ℝ (u j) x| ≤ 1) ∧
      (∑ j, c j = (m : ℝ)) ∧
      (∀ v : EuclideanSpace ℝ (Fin m), ∑ j : Fin k, c j • (inner ℝ (u j) v • u j) = v) := by
  obtain ⟨k, c, u, hc, hu_norm, hu_pol, hc_sum, hdecomp⟩ :=
    john_contact_decomposition hm K hK_comp hK_conv hK_zero hK_unit hK_max
  refine ⟨k, c, u, hc, hu_norm, fun j x hx => ?_, hc_sum, hdecomp⟩
  have h1 := hu_pol j (-x) (hK_symm x hx)
  rw [inner_neg_right] at h1
  exact abs_le.mpr ⟨by linarith, hu_pol j x hx⟩

/-! ## Section 4: Real Frobenius & Operator Norm Bounds -/

/-- Squared Frobenius norm of a real linear map `T : E₁ →ₗ[ℝ] E₂` between finite-dimensional
real inner product spaces, defined as `trace (T† ∘ T)`. Agrees with `frobeniusNormSq`
when `E₁ = E₂`. -/
noncomputable def rectFrobeniusNormSq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (T : E₁ →ₗ[ℝ] E₂) : ℝ :=
  LinearMap.trace ℝ E₁ (LinearMap.adjoint T ∘ₗ T)

@[simp]
lemma rectFrobeniusNormSq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    rectFrobeniusNormSq T = frobeniusNormSq T := rfl

private lemma trace_eq_sum_orthonormalBasis {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E) (L : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E L = ∑ i : ι, inner ℝ (b i) (L (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis L]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

lemma rectFrobeniusNormSq_eq_sum_orthonormalBasis {E₁ E₂ ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (b₁ : OrthonormalBasis ι₁ ℝ E₁) (T : E₁ →ₗ[ℝ] E₂) :
    rectFrobeniusNormSq T = ∑ i : ι₁, ‖T (b₁ i)‖ ^ 2 := by
  rw [rectFrobeniusNormSq, trace_eq_sum_orthonormalBasis b₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [LinearMap.adjoint_inner_right]

lemma rectFrobeniusNormSq_eq_sum_adjoint_orthonormalBasis {E₁ E₂ ι₂ : Type*}
    [Fintype ι₂] [DecidableEq ι₂]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (b₂ : OrthonormalBasis ι₂ ℝ E₂) (T : E₁ →ₗ[ℝ] E₂) :
    rectFrobeniusNormSq T = ∑ j : ι₂, ‖LinearMap.adjoint T (b₂ j)‖ ^ 2 := by
  classical
  let b₁ := stdOrthonormalBasis ℝ E₁
  rw [rectFrobeniusNormSq_eq_sum_orthonormalBasis b₁]
  calc ∑ i, ‖T (b₁ i)‖ ^ 2
    _ = ∑ i, ∑ j, (inner ℝ (b₂ j) (T (b₁ i))) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simpa [Real.norm_eq_abs, sq_abs] using (b₂.sum_sq_norm_inner_right (T (b₁ i))).symm
    _ = ∑ j, ∑ i, (inner ℝ (b₁ i) (LinearMap.adjoint T (b₂ j))) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.adjoint_inner_right, real_inner_comm]
    _ = ∑ j, ‖LinearMap.adjoint T (b₂ j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simpa [Real.norm_eq_abs, sq_abs] using b₁.sum_sq_norm_inner_right (LinearMap.adjoint T (b₂ j))

lemma rectFrobeniusNormSq_eq_sum_contact {E₁ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {m k : ℕ} (c : Fin k → ℝ) (u : Fin k → EuclideanSpace ℝ (Fin m))
    (hdecomp : ∀ v : EuclideanSpace ℝ (Fin m), ∑ j : Fin k, c j • (inner ℝ (u j) v • u j) = v)
    (C : E₁ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    rectFrobeniusNormSq C = ∑ j : Fin k, c j * ‖LinearMap.adjoint C (u j)‖ ^ 2 := by
  classical
  let b₁ := stdOrthonormalBasis ℝ E₁
  rw [rectFrobeniusNormSq_eq_sum_orthonormalBasis b₁]
  calc ∑ i, ‖C (b₁ i)‖ ^ 2
    _ = ∑ i, inner ℝ (C (b₁ i)) (C (b₁ i)) := by
        refine Finset.sum_congr rfl fun i _ => (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i, inner ℝ (C (b₁ i)) (∑ j : Fin k, c j • (inner ℝ (u j) (C (b₁ i)) • u j)) := by
        refine Finset.sum_congr rfl fun i _ => by rw [hdecomp (C (b₁ i))]
    _ = ∑ i, ∑ j : Fin k, c j * (inner ℝ (b₁ i) (LinearMap.adjoint C (u j))) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.adjoint_inner_right, real_inner_comm (C (b₁ i)) (u j)]
        ring
    _ = ∑ j : Fin k, c j * ∑ i, (inner ℝ (b₁ i) (LinearMap.adjoint C (u j))) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = ∑ j : Fin k, c j * ‖LinearMap.adjoint C (u j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simpa [Real.norm_eq_abs, sq_abs] using
          b₁.sum_sq_norm_inner_right (LinearMap.adjoint C (u j))

private lemma norm_le_one_of_forall_inner_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : E}
    (hw : ∀ x : E, ‖x‖ ≤ 1 → inner ℝ w x ≤ 1) : ‖w‖ ≤ 1 := by
  by_cases hw0 : w = 0
  · simp [hw0]
  have h1 : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have h := hw (‖w‖⁻¹ • w) h1
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have heq : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp
  linarith

/-- Column Frobenius norm bound from John's ellipsoid `1`. -/
theorem john_frobenius_col_le {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1)
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (C : E' →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hCK : ∀ x : E', ‖x‖ ≤ 1 → C x ∈ K) :
    rectFrobeniusNormSq C ≤ (m : ℝ) := by
  obtain ⟨k, c, u, hc_pos, _, hu_pol, hc_sum, hdecomp⟩ :=
    john_contact_decomposition hm K hK_comp hK_conv hK_zero hK_unit hK_max
  rw [rectFrobeniusNormSq_eq_sum_contact c u hdecomp C]
  calc ∑ j : Fin k, c j * ‖LinearMap.adjoint C (u j)‖ ^ 2
    _ ≤ ∑ j : Fin k, c j * 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hc_pos j))
        have hnorm : ‖LinearMap.adjoint C (u j)‖ ≤ 1 := by
          refine norm_le_one_of_forall_inner_le_one fun x hx => ?_
          rw [LinearMap.adjoint_inner_left]
          exact hu_pol j (C x) (hCK x hx)
        nlinarith [norm_nonneg (LinearMap.adjoint C (u j))]
    _ = (m : ℝ) := by simpa [mul_one] using hc_sum

/-- Endomorphism Frobenius norm bound from John's ellipsoid `1`. -/
theorem john_frobenius_endo_le {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1)
    (P : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hPK : ∀ x ∈ K, P x ∈ K) :
    frobeniusNormSq P ≤ (m : ℝ) := by
  rw [← rectFrobeniusNormSq_self]
  exact john_frobenius_col_le hm K hK_comp hK_conv hK_zero hK_unit hK_max P
    fun x hx => hPK x (hK_unit x hx)

/-- Row operator and Frobenius norm bound from John's ellipsoid `1`. -/
theorem john_frobenius_row_le {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (R : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E')
    (hRK : ∀ y ∈ K, ‖R y‖ ≤ 1) :
    (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ‖R x‖ ≤ 1) ∧
      rectFrobeniusNormSq R ≤ (Module.finrank ℝ E' : ℝ) := by
  refine ⟨fun x hx => hRK x (hK_unit x hx), ?_⟩
  classical
  let b' := stdOrthonormalBasis ℝ E'
  rw [rectFrobeniusNormSq_eq_sum_adjoint_orthonormalBasis b' R]
  calc ∑ j, ‖LinearMap.adjoint R (b' j)‖ ^ 2
    _ ≤ ∑ _j : Fin (Module.finrank ℝ E'), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hnorm : ‖LinearMap.adjoint R (b' j)‖ ≤ 1 := by
          refine norm_le_one_of_forall_inner_le_one fun x hx => ?_
          rw [LinearMap.adjoint_inner_left]
          calc inner ℝ (b' j) (R x) ≤ ‖b' j‖ * ‖R x‖ := real_inner_le_norm _ _
            _ ≤ 1 * 1 := by
                rw [b'.orthonormal.1 j]
                exact mul_le_mul_of_nonneg_left (hRK x (hK_unit x hx)) zero_le_one
            _ = 1 := one_mul 1
        nlinarith [norm_nonneg (LinearMap.adjoint R (b' j))]
    _ = (Module.finrank ℝ E' : ℝ) := by simp

/-- **Frobenius / operator norm bounds from John's contact decomposition (`.tex:422-429`)**
(universe-polymorphic in `E'`). -/
theorem john_frobenius_bounds {m : ℕ} (hm : 1 ≤ m)
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K)
    (hK_unit : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → x ∈ K)
    (hK_max : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ 1)
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] :
    (∀ P : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ x ∈ K, P x ∈ K) → frobeniusNormSq P ≤ (m : ℝ)) ∧
    (∀ C : E' →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ x : E', ‖x‖ ≤ 1 → C x ∈ K) → rectFrobeniusNormSq C ≤ (m : ℝ)) ∧
    (∀ R : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E',
      (∀ y ∈ K, ‖R y‖ ≤ 1) →
      (∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ‖R x‖ ≤ 1) ∧
        rectFrobeniusNormSq R ≤ (Module.finrank ℝ E' : ℝ)) :=
  ⟨john_frobenius_endo_le hm K hK_comp hK_conv hK_zero hK_unit hK_max,
   john_frobenius_col_le hm K hK_comp hK_conv hK_zero hK_unit hK_max,
   john_frobenius_row_le K hK_unit⟩

/-! ## Section 5: Complex / Hermitian John Ellipsoid & `G`-invariant Antiunitary Metric -/

/-- Hermitian inner product `⟨x, y⟩_M = star x ⬝ᵥ (M *ᵥ y)` on `Fin t → ℂ` induced by `M`. -/
def hermitianInner {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (x y : Fin t → ℂ) : ℂ :=
  star x ⬝ᵥ (M *ᵥ y)

/-- Squared Hermitian norm `Re ⟨x, x⟩_M`. -/
noncomputable def hermitianNormSq {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (x : Fin t → ℂ) : ℝ :=
  (hermitianInner M x x).re

lemma hermitianInner_add_right {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (x y z : Fin t → ℂ) :
    hermitianInner M x (y + z) = hermitianInner M x y + hermitianInner M x z := by
  simp [hermitianInner, Matrix.mulVec_add, dotProduct_add]

lemma hermitianInner_smul_right {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (c : ℂ)
    (x y : Fin t → ℂ) :
    hermitianInner M x (c • y) = c * hermitianInner M x y := by
  simp [hermitianInner, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma hermitianInner_smul_left {t : ℕ} (M : Matrix (Fin t) (Fin t) ℂ) (c : ℂ)
    (x y : Fin t → ℂ) :
    hermitianInner M (c • x) y = star c * hermitianInner M x y := by
  simp [hermitianInner, star_smul, smul_dotProduct, smul_eq_mul]

lemma hermitianInner_conj_symm {t : ℕ} {M : Matrix (Fin t) (Fin t) ℂ}
    (hM : M.IsHermitian) (x y : Fin t → ℂ) :
    star (hermitianInner M x y) = hermitianInner M y x := by
  dsimp [hermitianInner]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
    starRingEnd_self_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij := congrFun (congrFun hM.eq j) i
  rw [Matrix.conjTranspose_apply, RCLike.star_def] at hij
  rw [hij]
  ring

lemma hermitianNormSq_nonneg {t : ℕ} {M : Matrix (Fin t) (Fin t) ℂ}
    (hM : M.PosSemidef) (x : Fin t → ℂ) :
    0 ≤ hermitianNormSq M x :=
  hM.re_dotProduct_nonneg x

lemma hermitianNormSq_pos {t : ℕ} {M : Matrix (Fin t) (Fin t) ℂ}
    (hM : M.PosDef) {x : Fin t → ℂ} (hx : x ≠ 0) :
    0 < hermitianNormSq M x :=
  hM.re_dotProduct_pos hx

/-- Squared complex Frobenius norm of a `ℂ`-linear map `T : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ)`
with respect to Hermitian positive definite metrics `H₁` on `ℂ^r` and `H₂` on `ℂ^t`,
given basis-independently by `Re tr(H₁⁻¹ Tᴴ H₂ T)`. -/
noncomputable def complexFrobeniusNormSq {r t : ℕ}
    (H₁ : Matrix (Fin r) (Fin r) ℂ) (H₂ : Matrix (Fin t) (Fin t) ℂ)
    (T : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ)) : ℝ :=
  ((H₁⁻¹ * (LinearMap.toMatrix' T)ᴴ * H₂ * LinearMap.toMatrix' T).trace).re

lemma complexFrobeniusNormSq_eq_sum_orthonormal {r t : ℕ}
    {H₁ : Matrix (Fin r) (Fin r) ℂ} (_hH₁ : H₁.PosDef)
    (H₂ : Matrix (Fin t) (Fin t) ℂ)
    (T : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ))
    (b : Fin r → (Fin r → ℂ))
    (hb : ∀ i j, hermitianInner H₁ (b i) (b j) = if i = j then 1 else 0) :
    complexFrobeniusNormSq H₁ H₂ T = ∑ j : Fin r, hermitianNormSq H₂ (T (b j)) := by
  let B : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => b j i
  have hBH₁B : Bᴴ * H₁ * B = 1 := by
    ext i j
    rw [Matrix.one_apply, Matrix.mul_apply]
    have hbij : (∑ k : Fin r, (Bᴴ * H₁) i k * B k j) = hermitianInner H₁ (b i) (b j) := by
      dsimp [hermitianInner, B]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Pi.star_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hbij, hb i j]
  have hBBH : B * Bᴴ = H₁⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have h2 : Bᴴ * (H₁ * B) = 1 := by simpa [Matrix.mul_assoc] using hBH₁B
    have h3 : (H₁ * B) * Bᴴ = 1 := mul_eq_one_comm.mp h2
    simpa [Matrix.mul_assoc] using h3
  let A := LinearMap.toMatrix' T
  have hTb : ∀ j, T (b j) = A *ᵥ b j := fun j => by
    simp [A, LinearMap.toMatrix'_mulVec]
  have hsum : (∑ j : Fin r, hermitianInner H₂ (T (b j)) (T (b j))) =
      (H₁⁻¹ * Aᴴ * H₂ * A).trace := by
    have htr : (∑ j : Fin r, hermitianInner H₂ (T (b j)) (T (b j))) =
        ((A * B)ᴴ * H₂ * (A * B)).trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hB_col : B *ᵥ Pi.single j (1 : ℂ) = b j := by
        ext k; simp [B, Matrix.mulVec_single]
      have hC_col : (A * B) *ᵥ Pi.single j (1 : ℂ) = T (b j) := by
        rw [← Matrix.mulVec_mulVec, hB_col, hTb j]
      have hdiag : ∀ (C : Matrix (Fin t) (Fin r) ℂ) (k : Fin r), (Cᴴ * H₂ * C) k k =
          star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Cᴴ * H₂ * C) *ᵥ Pi.single k (1 : ℂ)) := by
        intro C k
        have hs_k : star (Pi.single k (1 : ℂ) : Fin r → ℂ) = Pi.single k (1 : ℂ) := by
          ext a; by_cases ha : a = k <;> simp [ha]
        rw [hs_k]
        simp [Matrix.mulVec_single, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
      rw [hdiag (A * B) j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec,
        hC_col]
      rfl
    rw [htr, Matrix.conjTranspose_mul]
    calc (Bᴴ * Aᴴ * H₂ * (A * B)).trace
      _ = ((Bᴴ * Aᴴ * H₂ * A) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Bᴴ * Aᴴ * H₂ * A)).trace := Matrix.trace_mul_comm _ B
      _ = ((B * Bᴴ) * Aᴴ * H₂ * A).trace := by simp only [Matrix.mul_assoc]
      _ = (H₁⁻¹ * Aᴴ * H₂ * A).trace := by rw [hBBH]
  dsimp [complexFrobeniusNormSq, hermitianNormSq]
  rw [← hsum, Complex.re_sum]

/-! ### `G`-Invariant and Antiunitary Local Metrics -/

/-- **Existence of a `G`-invariant Hermitian metric** on `Fin r → ℂ`. -/
theorem exists_G_invariant_metric {r : ℕ} {G : Type*} [Group G] [Finite G]
    (ρ : G →* Matrix (Fin r) (Fin r) ℂ) :
    ∃ M : Matrix (Fin r) (Fin r) ℂ,
      M.PosDef ∧
      ∀ g : G, (ρ g)ᴴ * M * (ρ g) = M := by
  let _ := Fintype.ofFinite G
  let M : Matrix (Fin r) (Fin r) ℂ := ∑ g : G, (ρ g)ᴴ * (ρ g)
  have hM_pd : M.PosDef := by
    have hterm : ∀ g : G, ((ρ g)ᴴ * (ρ g)).PosDef := fun g =>
      posDef_conjTranspose_mul_self_of_isUnit ⟨⟨ρ g, ρ g⁻¹,
        by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩
    exact Matrix.posDef_sum Finset.univ_nonempty (fun g _ => hterm g)
  refine ⟨M, hM_pd, fun h => ?_⟩
  dsimp [M]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have heq : (∑ g : G, (ρ h)ᴴ * ((ρ g)ᴴ * ρ g) * ρ h) =
      ∑ g : G, (ρ (g * h))ᴴ * ρ (g * h) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

/-- **Existence of a `G`-invariant `J₀`-antiunitary Hermitian metric** (`.tex:407-408`, `.tex:440-442`):
Given a finite group `G` acting on `Fin r → ℂ` via `ρ` and an antilinear map `J₀` with
`J₀² = ±I` commuting with `G`, averaging `‖·‖² + ‖J₀ ·‖²` over `G` yields a Hermitian positive
definite metric `M` that is both `G`-invariant and makes `J₀` antiunitary. -/
theorem exists_G_invariant_antiunitary_metric {r : ℕ} {G : Type*} [Group G] [Finite G]
    (ρ : G →* Matrix (Fin r) (Fin r) ℂ)
    (J₀ : (Fin r → ℂ) → (Fin r → ℂ))
    (hJ₀_add : ∀ x y, J₀ (x + y) = J₀ x + J₀ y)
    (hJ₀_smul : ∀ (c : ℂ) x, J₀ (c • x) = star c • J₀ x)
    (hJ₀_sq : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, J₀ (J₀ x) = (ε : ℂ) • x)
    (hJ₀_comm : ∀ (g : G) x, J₀ (ρ g *ᵥ x) = ρ g *ᵥ J₀ x) :
    ∃ M : Matrix (Fin r) (Fin r) ℂ,
      M.PosDef ∧
      (∀ g : G, (ρ g)ᴴ * M * (ρ g) = M) ∧
      (∀ x y, hermitianInner M (J₀ x) (J₀ y) = star (hermitianInner M x y)) := by
  let _ := Fintype.ofFinite G
  rcases hJ₀_sq with ⟨ε, hε, hJ₀_sq⟩
  have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by
    rcases hε with rfl | rfl <;> simp
  let U : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => J₀ (Pi.single j (1 : ℂ)) i
  have hJ₀_eq : ∀ x : Fin r → ℂ, J₀ x = U *ᵥ star x := by
    intro x
    have hx : x = ∑ j : Fin r, x j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    have hsum_J : ∀ s : Finset (Fin r), ∀ f : Fin r → (Fin r → ℂ),
        J₀ (∑ j ∈ s, f j) = ∑ j ∈ s, J₀ (f j) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : J₀ 0 = 0 := by
          have := hJ₀_smul 0 0
          simpa using this
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hJ₀_add, ih, Finset.sum_insert ha]
    conv_lhs => rw [hx]
    rw [hsum_J]
    ext i
    simp only [Finset.sum_apply, hJ₀_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, U,
      Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hstar_mulVec : ∀ (A : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
      star (A *ᵥ v) = A.map star *ᵥ star v := fun A v => by
    ext i
    simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
  have hUU : U * U.map star = (ε : ℂ) • 1 := by
    ext i j
    have h1 := congrFun (hJ₀_sq (Pi.single j (1 : ℂ))) i
    rw [hJ₀_eq, hJ₀_eq, hstar_mulVec, star_star, Matrix.mulVec_mulVec] at h1
    have hLHS : (U * U.map star) i j = ((U * U.map star) *ᵥ Pi.single j (1 : ℂ)) i := by
      simp [Matrix.mulVec_single]
    rw [hLHS]
    have hRHS : ((ε : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)) i j =
        ((ε : ℂ) • Pi.single j (1 : ℂ)) i := by
      simp [Matrix.one_apply, Pi.single_apply]
    rw [hRHS]
    exact h1
  have hUU_comm : U.map star * U = (ε : ℂ) • 1 := by
    have h1 : U * ((ε : ℂ) • U.map star) = 1 := by
      rw [Matrix.mul_smul, hUU, smul_smul, hε2, one_smul]
    have h2 : ((ε : ℂ) • U.map star) * U = 1 := mul_eq_one_comm.mp h1
    calc U.map star * U = ((ε : ℂ) * (ε : ℂ)) • (U.map star * U) := by rw [hε2, one_smul]
      _ = (ε : ℂ) • (((ε : ℂ) • U.map star) * U) := by
          rw [← smul_smul, ← Matrix.smul_mul]
      _ = (ε : ℂ) • 1 := by rw [h2]
  let M₀ : Matrix (Fin r) (Fin r) ℂ := (U.map star)ᴴ * U.map star
  let H₀ : Matrix (Fin r) (Fin r) ℂ := 1 + M₀
  have hH₀_pd : H₀.PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)
  have hH₀_anti : ∀ x y, hermitianInner H₀ (J₀ x) (J₀ y) = star (hermitianInner H₀ x y) := by
    intro x y
    have hUt_eq : Uᵀ = (U.map star)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    have hstar_dot : ∀ u v : Fin r → ℂ, star (star u ⬝ᵥ v) = u ⬝ᵥ star v := fun u v => by
      simp [dotProduct, star_sum, star_mul']
    have h1 : star (U *ᵥ star x) ⬝ᵥ (U *ᵥ star y) =
        star (star x ⬝ᵥ (M₀ *ᵥ y)) := by
      calc star (U *ᵥ star x) ⬝ᵥ (U *ᵥ star y)
        _ = star ((U *ᵥ star x) ⬝ᵥ star (U *ᵥ star y)) := by
            rw [← star_star (star (U *ᵥ star x) ⬝ᵥ (U *ᵥ star y)),
              hstar_dot (U *ᵥ star x) (U *ᵥ star y)]
        _ = star ((U *ᵥ star x) ⬝ᵥ (U.map star *ᵥ y)) := by
            rw [hstar_mulVec, star_star]
        _ = star ((star x ᵥ* Uᵀ) ⬝ᵥ (U.map star *ᵥ y)) := by
            rw [← Matrix.vecMul_transpose]
        _ = star (star x ⬝ᵥ (Uᵀ *ᵥ (U.map star *ᵥ y))) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = star (star x ⬝ᵥ (M₀ *ᵥ y)) := by
            dsimp [M₀]
            rw [Matrix.mulVec_mulVec, hUt_eq]
            rfl
    have h2 : star (U.map star *ᵥ (U *ᵥ star x)) ⬝ᵥ (U.map star *ᵥ (U *ᵥ star y)) =
        star (star x ⬝ᵥ y) := by
      simp_rw [Matrix.mulVec_mulVec, hUU_comm, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, RCLike.star_def]
      have hε_conj : conj (ε : ℂ) * (ε : ℂ) = 1 := by
        simpa [Complex.conj_ofReal] using hε2
      calc conj (ε : ℂ) * ((ε : ℂ) * (star (star x) ⬝ᵥ star y))
        _ = (conj (ε : ℂ) * (ε : ℂ)) * (x ⬝ᵥ star y) := by rw [star_star]; ring
        _ = x ⬝ᵥ star y := by rw [hε_conj, one_mul]
        _ = star (star x ⬝ᵥ y) := (hstar_dot x y).symm
    dsimp [hermitianInner, H₀]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hJ₀_eq x, hJ₀_eq y,
      Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have h_lhs2 : star (U *ᵥ star x) ⬝ᵥ (M₀ *ᵥ (U *ᵥ star y)) =
        star (U.map star *ᵥ (U *ᵥ star x)) ⬝ᵥ (U.map star *ᵥ (U *ᵥ star y)) := by
      dsimp [M₀]
      rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
    change star (U *ᵥ star x) ⬝ᵥ (U *ᵥ star y) + star (U *ᵥ star x) ⬝ᵥ (M₀ *ᵥ (U *ᵥ star y)) =
      star (star x ⬝ᵥ y + star x ⬝ᵥ (M₀ *ᵥ y))
    rw [h_lhs2, h1, h2, star_add, add_comm]
  let M : Matrix (Fin r) (Fin r) ℂ := ∑ g : G, (ρ g)ᴴ * H₀ * (ρ g)
  have hM_pd : M.PosDef := by
    have hterm : ∀ g : G, ((ρ g)ᴴ * H₀ * (ρ g)).PosDef := by
      intro g
      have hM_herm : ((ρ g)ᴴ * H₀ * (ρ g)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hH₀_pd.isHermitian.eq, Matrix.mul_assoc]
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM_herm, fun x hx => ?_⟩
      have hgx : ρ g *ᵥ x ≠ 0 := by
        intro hzero
        apply hx
        have := congrArg (fun v => ρ g⁻¹ *ᵥ v) hzero
        simpa [Matrix.mulVec_mulVec, ← map_mul] using this
      have heq : star x ⬝ᵥ (((ρ g)ᴴ * H₀ * (ρ g)) *ᵥ x) =
          star (ρ g *ᵥ x) ⬝ᵥ (H₀ *ᵥ (ρ g *ᵥ x)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
      rw [heq]
      exact hH₀_pd.dotProduct_mulVec_pos hgx
    exact Matrix.posDef_sum Finset.univ_nonempty (fun g _ => hterm g)
  refine ⟨M, hM_pd, ?_, ?_⟩
  · intro h
    dsimp [M]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    have heq : (∑ g : G, (ρ h)ᴴ * ((ρ g)ᴴ * H₀ * ρ g) * ρ h) =
        ∑ g : G, (ρ (g * h))ᴴ * H₀ * ρ (g * h) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl
  · intro x y
    have hM_inner : ∀ u v, hermitianInner M u v = ∑ g : G, hermitianInner H₀ (ρ g *ᵥ u) (ρ g *ᵥ v) := by
      intro u v
      dsimp [hermitianInner, M]
      simp only [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
    rw [hM_inner (J₀ x) (J₀ y), hM_inner x y, star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hJ₀_comm g x, ← hJ₀_comm g y, hH₀_anti]

/-! ### Complex-to-Real Identification and Hermitian John Ellipsoid -/

private noncomputable def idxEquiv (t : ℕ) : Fin t ⊕ Fin t ≃ Fin (2 * t) :=
  finSumFinEquiv.trans (finCongr (two_mul t).symm)

private noncomputable def complexToEuclidean (t : ℕ) :
    (Fin t → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) where
  toFun x := WithLp.toLp 2 (fun k => Sum.elim (fun i => (x i).re) (fun i => (x i).im) ((idxEquiv t).symm k))
  invFun v := fun i => ⟨v (idxEquiv t (Sum.inl i)), v (idxEquiv t (Sum.inr i))⟩
  left_inv x := by
    funext i
    apply Complex.ext <;> simp
  right_inv v := by
    apply WithLp.ofLp_injective
    ext k
    obtain ⟨s, rfl⟩ := (idxEquiv t).surjective k
    rcases s with i | i <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext k
    obtain ⟨s, rfl⟩ := (idxEquiv t).surjective k
    rcases s with i | i <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext k
    obtain ⟨s, rfl⟩ := (idxEquiv t).surjective k
    rcases s with i | i <;> simp [Complex.real_smul]

private lemma complexToEuclidean_inner (t : ℕ) (x y : Fin t → ℂ) :
    inner ℝ (complexToEuclidean t x) (complexToEuclidean t y) = (star x ⬝ᵥ y).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rw [Fintype.sum_equiv (idxEquiv t).symm _ (fun s =>
    Sum.elim (fun i => (y i).re) (fun i => (y i).im) s *
      Sum.elim (fun i => (x i).re) (fun i => (x i).im) s) (fun k => by simp [complexToEuclidean])]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]
  ring

private lemma complexToEuclidean_norm_sq (t : ℕ) (x : Fin t → ℂ) :
    ‖complexToEuclidean t x‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [← real_inner_self_eq_norm_sq, complexToEuclidean_inner]

private lemma complexToEuclidean_smul_I_norm (t : ℕ) (x : Fin t → ℂ) :
    ‖complexToEuclidean t (Complex.I • x)‖ = ‖complexToEuclidean t x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), complexToEuclidean_norm_sq,
    complexToEuclidean_norm_sq]
  simp [star_smul, smul_dotProduct, dotProduct_smul]

private lemma complexFrobeniusNormSq_eq_half_rect {r t : ℕ}
    {B₁ : Matrix (Fin r) (Fin r) ℂ} (hB₁ : IsUnit B₁)
    {B₂ : Matrix (Fin t) (Fin t) ℂ}
    (T : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ)) :
    let Φ₁ : (Fin r → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r)) :=
      { toLinearMap := (complexToEuclidean r).toLinearMap ∘ₗ
          (Matrix.toLin' B₁).restrictScalars ℝ
        invFun := fun v => B₁⁻¹ *ᵥ (complexToEuclidean r).symm v
        left_inv := fun x => by
          have hinv : B₁⁻¹ * B₁ = 1 :=
            Matrix.nonsing_inv_mul B₁ ((Matrix.isUnit_iff_isUnit_det _).mp hB₁)
          simp [Matrix.mulVec_mulVec, hinv]
        right_inv := fun v => by
          have hinv : B₁ * B₁⁻¹ = 1 :=
            Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det _).mp hB₁)
          simp [Matrix.mulVec_mulVec, hinv] }
    let Φ₂ : (Fin t → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
      (complexToEuclidean t).toLinearMap ∘ₗ (Matrix.toLin' B₂).restrictScalars ℝ
    rectFrobeniusNormSq (Φ₂ ∘ₗ T.restrictScalars ℝ ∘ₗ Φ₁.symm.toLinearMap) =
      2 * complexFrobeniusNormSq (B₁ᴴ * B₁) (B₂ᴴ * B₂) T := by
  intro Φ₁ Φ₂
  let b_std := EuclideanSpace.basisFun (Fin (2 * r)) ℝ
  rw [rectFrobeniusNormSq_eq_sum_orthonormalBasis b_std]
  let T_ℝ := Φ₂ ∘ₗ T.restrictScalars ℝ ∘ₗ Φ₁.symm.toLinearMap
  have hequiv := Fintype.sum_equiv (idxEquiv r).symm
    (fun k => ‖T_ℝ (b_std k)‖ ^ 2)
    (fun s => ‖T_ℝ (b_std (idxEquiv r s))‖ ^ 2)
    (fun k => by simp)
  rw [hequiv, Fintype.sum_sum_type]
  have h1 : ∀ j : Fin r, b_std (idxEquiv r (Sum.inl j)) =
      complexToEuclidean r (Pi.single j (1 : ℂ)) := fun j => by
    apply WithLp.ofLp_injective
    ext k
    obtain ⟨s, rfl⟩ := (idxEquiv r).surjective k
    rcases s with i | i <;> by_cases hij : j = i <;>
      simp [b_std, complexToEuclidean, Pi.single_apply, hij, eq_comm]
  have h2 : ∀ j : Fin r, b_std (idxEquiv r (Sum.inr j)) =
      complexToEuclidean r (Complex.I • Pi.single j (1 : ℂ)) := fun j => by
    apply WithLp.ofLp_injective
    ext k
    obtain ⟨s, rfl⟩ := (idxEquiv r).surjective k
    rcases s with i | i <;> by_cases hij : j = i <;>
      simp [b_std, complexToEuclidean, Pi.single_apply, hij, eq_comm]
  let b_on : Fin r → (Fin r → ℂ) := fun j => B₁⁻¹ *ᵥ Pi.single j (1 : ℂ)
  have hb_on : ∀ i j, hermitianInner (B₁ᴴ * B₁) (b_on i) (b_on j) = if i = j then 1 else 0 := by
    intro i j
    dsimp [hermitianInner]
    have hmul : B₁ * B₁⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B₁ ((Matrix.isUnit_iff_isUnit_det _).mp hB₁)
    have hBi : ∀ k, B₁ *ᵥ b_on k = Pi.single k (1 : ℂ) := fun k => by
      dsimp [b_on]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec, hBi i, hBi j]
    simp [Pi.single_apply, eq_comm]
  have hnorm_on : ∀ j : Fin r,
      ‖T_ℝ (complexToEuclidean r (Pi.single j (1 : ℂ)))‖ ^ 2 =
        hermitianNormSq (B₂ᴴ * B₂) (T (b_on j)) := by
    intro j
    have hT_eq : T_ℝ (complexToEuclidean r (Pi.single j (1 : ℂ))) =
        complexToEuclidean t (B₂ *ᵥ T (b_on j)) := by
      simp [T_ℝ, Φ₂, Φ₁, b_on]
    rw [hT_eq, complexToEuclidean_norm_sq]
    dsimp [hermitianNormSq, hermitianInner]
    rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
  have hnorm_I : ∀ j : Fin r,
      ‖T_ℝ (complexToEuclidean r (Complex.I • Pi.single j (1 : ℂ)))‖ ^ 2 =
        ‖T_ℝ (complexToEuclidean r (Pi.single j (1 : ℂ)))‖ ^ 2 := by
    intro j
    have hT_eq : T_ℝ (complexToEuclidean r (Complex.I • Pi.single j (1 : ℂ))) =
        complexToEuclidean t (Complex.I • (B₂ *ᵥ T (b_on j))) := by
      have hΦ₁ : Φ₁.symm (complexToEuclidean r (Complex.I • Pi.single j (1 : ℂ))) =
          Complex.I • b_on j := by
        simp [Φ₁, b_on, Matrix.mulVec_smul]
      simp only [T_ℝ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΦ₁]
      change Φ₂ (T (Complex.I • b_on j)) = _
      simp [Φ₂, map_smul]
    have hT_eq' : T_ℝ (complexToEuclidean r (Pi.single j (1 : ℂ))) =
        complexToEuclidean t (B₂ *ᵥ T (b_on j)) := by
      simp [T_ℝ, Φ₂, Φ₁, b_on]
    rw [hT_eq, hT_eq', complexToEuclidean_smul_I_norm]
  have hsum_on : ∑ j : Fin r, hermitianNormSq (B₂ᴴ * B₂) (T (b_on j)) =
      complexFrobeniusNormSq (B₁ᴴ * B₁) (B₂ᴴ * B₂) T :=
    (complexFrobeniusNormSq_eq_sum_orthonormal (posDef_conjTranspose_mul_self_of_isUnit hB₁)
      (B₂ᴴ * B₂) T b_on hb_on).symm
  have hsum1 : (∑ j : Fin r, ‖T_ℝ (b_std (idxEquiv r (Sum.inl j)))‖ ^ 2) =
      complexFrobeniusNormSq (B₁ᴴ * B₁) (B₂ᴴ * B₂) T := by
    rw [← hsum_on]
    refine Finset.sum_congr rfl fun j _ => by rw [h1 j, hnorm_on j]
  have hsum2 : (∑ j : Fin r, ‖T_ℝ (b_std (idxEquiv r (Sum.inr j)))‖ ^ 2) =
      complexFrobeniusNormSq (B₁ᴴ * B₁) (B₂ᴴ * B₂) T := by
    rw [← hsum1]
    refine Finset.sum_congr rfl fun j _ => by rw [h1 j, h2 j, hnorm_I j]
  rw [hsum1, hsum2, two_mul]

private lemma complexToEuclidean_hermitian_inner {t : ℕ}
    (B : Matrix (Fin t) (Fin t) ℂ) (u v : Fin t → ℂ) :
    inner ℝ (complexToEuclidean t (B *ᵥ u)) (complexToEuclidean t (B *ᵥ v)) =
      (hermitianInner (Bᴴ * B) u v).re := by
  dsimp [hermitianInner]
  rw [complexToEuclidean_inner, ← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]

private theorem johnHermitianMetric_aux {t : ℕ} (ht : 1 ≤ t)
    (K : Set (Fin t → ℂ))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_bal : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ x ∈ K, ζ • x ∈ K)
    (hK_zero : (0 : Fin t → ℂ) ∈ interior K)
    (H₀ : Matrix (Fin t) (Fin t) ℂ) (hH₀ : H₀.PosDef) :
    ∃ M_H : Matrix (Fin t) (Fin t) ℂ,
      M_H.PosDef ∧
      (∀ x : Fin t → ℂ, hermitianNormSq M_H x ≤ 1 → x ∈ K) ∧
      (∀ P : (Fin t → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ x ∈ K, P x ∈ K) → complexFrobeniusNormSq M_H M_H P ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ C : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ y : Fin r → ℂ, hermitianNormSq H_loc y ≤ 1 → C y ∈ K) →
        complexFrobeniusNormSq H_loc M_H C ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ R : (Fin t → ℂ) →ₗ[ℂ] (Fin r → ℂ),
        (∀ x ∈ K, hermitianNormSq H_loc (R x) ≤ 1) →
        complexFrobeniusNormSq M_H H_loc R ≤ (r : ℝ)) ∧
      (∀ (J₀ : (Fin t → ℂ) → (Fin t → ℂ)),
        (∀ x y, J₀ (x + y) = J₀ x + J₀ y) →
        (∀ (c : ℂ) x, J₀ (c • x) = star c • J₀ x) →
        (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, J₀ (J₀ x) = (ε : ℂ) • x) →
        (∀ x ∈ K, J₀ x ∈ K) →
        (∀ x y, hermitianInner H₀ (J₀ x) (J₀ y) = star (hermitianInner H₀ x y)) →
        (∀ x y, hermitianInner M_H (J₀ x) (J₀ y) = star (hermitianInner M_H x y))) := by
  let S₀ : Matrix (Fin t) (Fin t) ℂ := posDefSqrt H₀ hH₀
  let S₀_inv : Matrix (Fin t) (Fin t) ℂ := posDefInvSqrt H₀ hH₀
  have hS₀_herm : S₀.IsHermitian := posDefSqrt_isHermitian H₀ hH₀
  have hS₀_unit : IsUnit S₀ := posDefSqrt_isUnit H₀ hH₀
  have hS₀_sq : S₀ * S₀ = H₀ := posDefSqrt_mul_self H₀ hH₀
  have hS₀_H₀ : S₀ᴴ * S₀ = H₀ := by rw [hS₀_herm.eq, hS₀_sq]
  let Φ : (Fin t → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
    { toLinearMap := (complexToEuclidean t).toLinearMap ∘ₗ (Matrix.toLin' S₀).restrictScalars ℝ
      invFun := fun v => S₀_inv *ᵥ (complexToEuclidean t).symm v
      left_inv := fun x => by
        simp [S₀, S₀_inv, Matrix.mulVec_mulVec, posDefInvSqrt_mul_posDefSqrt]
      right_inv := fun v => by
        simp [S₀, S₀_inv, Matrix.mulVec_mulVec, posDefSqrt_mul_posDefInvSqrt] }
  let K' : Set (EuclideanSpace ℝ (Fin (2 * t))) := Φ '' K
  have hΦ_cont : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  let hΦ_homeo : Homeomorph (Fin t → ℂ) (EuclideanSpace ℝ (Fin (2 * t))) :=
    Φ.toContinuousLinearEquiv.toHomeomorph
  have hK'_comp : IsCompact K' := hK_comp.image hΦ_cont
  have hK'_conv : Convex ℝ K' := hK_conv.linear_image Φ.toLinearMap
  have hK'_zero : (0 : EuclideanSpace ℝ (Fin (2 * t))) ∈ interior K' := by
    have hΦ_coe : ∀ x, hΦ_homeo x = Φ x := fun _ => rfl
    have hK'_eq : hΦ_homeo '' K = K' := Set.image_congr fun x _ => hΦ_coe x
    have hint_eq : hΦ_homeo '' interior K = Φ '' interior K := Set.image_congr fun x _ => hΦ_coe x
    rw [← hK'_eq, ← hΦ_homeo.image_interior K, hint_eq]
    exact ⟨0, hK_zero, map_zero Φ⟩
  have hm2t : 1 ≤ 2 * t := by omega
  let A : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ :=
    johnEllipsoid hm2t K' hK'_comp hK'_conv hK'_zero
  have hA_pd : A.PosDef := johnEllipsoid_posDef hm2t K' hK'_comp hK'_conv hK'_zero
  have hA_adm : ∀ v : EuclideanSpace ℝ (Fin (2 * t)), ‖v‖ ≤ 1 → Matrix.toEuclideanLin A v ∈ K' :=
    fun _ hv => johnEllipsoid_mem hm2t K' hK'_comp hK'_conv hK'_zero hv
  have hA_max : ∀ B : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ, B.PosSemidef →
      (∀ v : EuclideanSpace ℝ (Fin (2 * t)), ‖v‖ ≤ 1 → Matrix.toEuclideanLin B v ∈ K') →
      B.det ≤ A.det :=
    fun _ hB1 hB2 => johnEllipsoid_max_det hm2t K' hK'_comp hK'_conv hK'_zero hB1 hB2
  -- Multiplication by `I` on `Fin t → ℂ` induces a linear isometry `Q_I` preserving `K'`.
  let Q_I : EuclideanSpace ℝ (Fin (2 * t)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
    { toLinearEquiv :=
        { toFun := fun v => complexToEuclidean t (Complex.I • (complexToEuclidean t).symm v)
          invFun := fun v => complexToEuclidean t ((-Complex.I) • (complexToEuclidean t).symm v)
          left_inv := fun v => by simp [smul_smul]
          right_inv := fun v => by simp [smul_smul]
          map_add' := fun u v => by simp [map_add, smul_add]
          map_smul' := fun r v => by
            simp only [map_smul, RingHom.id_apply]
            have hsm : Complex.I • (r • (complexToEuclidean t).symm v) =
                r • (Complex.I • (complexToEuclidean t).symm v) := by
              ext i
              simp [Complex.real_smul]
              ring
            rw [hsm, map_smul] }
      norm_map' := fun v => by
        simpa using complexToEuclidean_smul_I_norm t ((complexToEuclidean t).symm v) }
  have hQ_I_Φ : ∀ x : Fin t → ℂ, Q_I (Φ x) = Φ (Complex.I • x) := fun x => by
    simp [Q_I, Φ]
  have hQ_I_K' : ∀ v : EuclideanSpace ℝ (Fin (2 * t)), Q_I v ∈ K' ↔ v ∈ K' := by
    intro v
    obtain ⟨x, rfl⟩ := Φ.surjective v
    rw [hQ_I_Φ]
    constructor
    · rintro ⟨y, hyK, hy⟩
      have hxy : Complex.I • x = y := Φ.injective hy.symm
      have hx : x = (-Complex.I) • y := by rw [← hxy, smul_smul]; simp
      rw [hx]
      exact ⟨(-Complex.I) • y, hK_bal (-Complex.I) (by simp) y hyK, rfl⟩
    · rintro ⟨y, hyK, hy⟩
      have hxy : x = y := Φ.injective hy.symm
      rw [hxy]
      exact ⟨Complex.I • y, hK_bal Complex.I (by simp) y hyK, rfl⟩
  have hA_comm_I := johnEllipsoid_invariant_isometry hm2t K' hK'_comp hK'_conv hK'_zero
    hA_pd hA_adm hA_max Q_I hQ_I_K'
  let T_lin : (Fin t → ℂ) →ₗ[ℂ] (Fin t → ℂ) :=
    { toFun := fun z => (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t z))
      map_add' := fun z₁ z₂ => by simp [map_add]
      map_smul' := fun c z => by
        have hre_im : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have hI : ∀ w : Fin t → ℂ,
            (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t (Complex.I • w))) =
              Complex.I • (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t w)) := by
          intro w
          have hq : complexToEuclidean t (Complex.I • w) = Q_I (complexToEuclidean t w) := by
            simp [Q_I]
          have hcomm_apply := congrArg (fun f : EuclideanSpace ℝ (Fin (2 * t)) →ₗ[ℝ]
              EuclideanSpace ℝ (Fin (2 * t)) => f (complexToEuclidean t w)) hA_comm_I
          simp only [LinearMap.comp_apply] at hcomm_apply
          change Q_I (Matrix.toEuclideanLin A (complexToEuclidean t w)) =
            Matrix.toEuclideanLin A (Q_I (complexToEuclidean t w)) at hcomm_apply
          rw [hq, ← hcomm_apply]
          simp [Q_I]
        have hreal : ∀ (r : ℝ) (w : Fin t → ℂ), (r : ℂ) • w = r • w := fun r w => by
          ext i
          simp [Complex.real_smul]
        have h_add_smul : (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t (c • z))) =
            (c.re : ℂ) • (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t z)) +
            ((c.im : ℂ) * Complex.I) • (complexToEuclidean t).symm (Matrix.toEuclideanLin A (complexToEuclidean t z)) := by
          conv_lhs => rw [hre_im, add_smul, map_add, map_add, map_add]
          rw [hreal c.re z, map_smul, map_smul, map_smul, ← hreal c.re]
          congr 1
          rw [mul_smul, hreal c.im (Complex.I • z), map_smul, map_smul, map_smul, hI z,
            ← hreal c.im, ← mul_smul]
        rw [h_add_smul, ← add_smul, ← hre_im]
        rfl }
  let T_ℂ : Matrix (Fin t) (Fin t) ℂ := LinearMap.toMatrix' T_lin
  have hT_ℂ_eq : ∀ z : Fin t → ℂ,
      Matrix.toEuclideanLin A (complexToEuclidean t z) = complexToEuclidean t (T_ℂ *ᵥ z) := by
    intro z
    have h1 : T_ℂ *ᵥ z = T_lin z := LinearMap.toMatrix'_mulVec T_lin z
    rw [h1]
    simp [T_lin]
  have hA_symm_inner : ∀ u v : EuclideanSpace ℝ (Fin (2 * t)),
      inner ℝ u (Matrix.toEuclideanLin A v) = inner ℝ (Matrix.toEuclideanLin A u) v := by
    intro u v
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_pd.isHermitian
    exact (hsym u v).symm
  have hT_ℂ_herm : T_ℂ.IsHermitian := by
    have hre : ∀ z₁ z₂ : Fin t → ℂ,
        (star z₁ ⬝ᵥ (T_ℂ *ᵥ z₂)).re = (star z₁ ⬝ᵥ (T_ℂᴴ *ᵥ z₂)).re := by
      intro z₁ z₂
      calc (star z₁ ⬝ᵥ (T_ℂ *ᵥ z₂)).re
        _ = inner ℝ (complexToEuclidean t z₁) (complexToEuclidean t (T_ℂ *ᵥ z₂)) :=
            (complexToEuclidean_inner t z₁ (T_ℂ *ᵥ z₂)).symm
        _ = inner ℝ (complexToEuclidean t z₁) (Matrix.toEuclideanLin A (complexToEuclidean t z₂)) := by
            rw [hT_ℂ_eq]
        _ = inner ℝ (Matrix.toEuclideanLin A (complexToEuclidean t z₁)) (complexToEuclidean t z₂) :=
            hA_symm_inner _ _
        _ = inner ℝ (complexToEuclidean t (T_ℂ *ᵥ z₁)) (complexToEuclidean t z₂) := by
            rw [hT_ℂ_eq]
        _ = (star (T_ℂ *ᵥ z₁) ⬝ᵥ z₂).re := complexToEuclidean_inner t (T_ℂ *ᵥ z₁) z₂
        _ = (star z₁ ⬝ᵥ (T_ℂᴴ *ᵥ z₂)).re := by
            rw [dotProduct_conjTranspose_mulVec]
    ext i j
    have h1 := hre (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
    have h2 := hre (Complex.I • Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ))
    have him1 : (star (Complex.I • Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂ *ᵥ Pi.single j (1 : ℂ))).re =
        (star (Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂ *ᵥ Pi.single j (1 : ℂ))).im := by
      simp [star_smul, smul_dotProduct]
    have him2 : (star (Complex.I • Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂᴴ *ᵥ Pi.single j (1 : ℂ))).re =
        (star (Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂᴴ *ᵥ Pi.single j (1 : ℂ))).im := by
      simp [star_smul, smul_dotProduct]
    rw [him1, him2] at h2
    have hs_i : star (Pi.single i (1 : ℂ) : Fin t → ℂ) = Pi.single i (1 : ℂ) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    have h_entry : star (Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂ *ᵥ Pi.single j (1 : ℂ)) = T_ℂ i j := by
      rw [hs_i]
      simp [Matrix.mulVec_single, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
    have h_entry' : star (Pi.single i (1 : ℂ)) ⬝ᵥ (T_ℂᴴ *ᵥ Pi.single j (1 : ℂ)) = T_ℂᴴ i j := by
      rw [hs_i]
      simp [Matrix.mulVec_single, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
    rw [h_entry, h_entry'] at h1 h2
    exact (Complex.ext h1 h2).symm
  have hT_ℂ_pd : T_ℂ.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hT_ℂ_herm, fun z hz => ?_⟩
    have hz_ne : (complexToEuclidean t z).ofLp ≠ 0 := by
      intro h0
      apply hz
      apply (complexToEuclidean t).injective
      rw [map_zero]
      exact WithLp.ofLp_injective 2 h0
    have hre_pos : 0 < (star z ⬝ᵥ (T_ℂ *ᵥ z)).re := by
      rw [← complexToEuclidean_inner, ← hT_ℂ_eq, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
      simpa [Matrix.toLpLin_apply, RCLike.re_to_real] using hA_pd.re_dotProduct_pos hz_ne
    have him0 : (star z ⬝ᵥ (T_ℂ *ᵥ z)).im = 0 := by
      have hconj := hermitianInner_conj_symm hT_ℂ_herm z z
      change star (star z ⬝ᵥ (T_ℂ *ᵥ z)) = star z ⬝ᵥ (T_ℂ *ᵥ z) at hconj
      have := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    exact RCLike.pos_iff.mpr ⟨hre_pos, him0⟩
  let B : Matrix (Fin t) (Fin t) ℂ := T_ℂ⁻¹ * S₀
  have hT_ℂ_unit : IsUnit T_ℂ := Matrix.PosDef.isUnit hT_ℂ_pd
  have hB_unit : IsUnit B := (Matrix.isUnit_nonsing_inv_iff.mpr hT_ℂ_unit).mul hS₀_unit
  let M_H : Matrix (Fin t) (Fin t) ℂ := Bᴴ * B
  have hM_H_pd : M_H.PosDef := posDef_conjTranspose_mul_self_of_isUnit hB_unit
  let Φ_H : (Fin t → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
    { toLinearMap := (complexToEuclidean t).toLinearMap ∘ₗ (Matrix.toLin' B).restrictScalars ℝ
      invFun := fun v => B⁻¹ *ᵥ (complexToEuclidean t).symm v
      left_inv := fun x => by
        have hinv : B⁻¹ * B = 1 :=
          Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp hB_unit)
        simp [Matrix.mulVec_mulVec, hinv]
      right_inv := fun v => by
        have hinv : B * B⁻¹ = 1 :=
          Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB_unit)
        simp [Matrix.mulVec_mulVec, hinv] }
  have hA_Φ_H : ∀ x : Fin t → ℂ, Matrix.toEuclideanLin A (Φ_H x) = Φ x := by
    intro x
    have hmul : T_ℂ * B = S₀ := by
      dsimp [B]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv T_ℂ ((Matrix.isUnit_iff_isUnit_det _).mp hT_ℂ_unit),
        Matrix.one_mul]
    calc Matrix.toEuclideanLin A (Φ_H x)
      _ = Matrix.toEuclideanLin A (complexToEuclidean t (B *ᵥ x)) := rfl
      _ = complexToEuclidean t (T_ℂ *ᵥ (B *ᵥ x)) := hT_ℂ_eq (B *ᵥ x)
      _ = complexToEuclidean t ((T_ℂ * B) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = complexToEuclidean t (S₀ *ᵥ x) := by rw [hmul]
      _ = Φ x := rfl
  have hnorm_Φ_H : ∀ x : Fin t → ℂ, ‖Φ_H x‖ ^ 2 = hermitianNormSq M_H x := by
    intro x
    change ‖complexToEuclidean t (B *ᵥ x)‖ ^ 2 = (star x ⬝ᵥ ((Bᴴ * B) *ᵥ x)).re
    rw [complexToEuclidean_norm_sq]
    congr 1
    conv_rhs => rw [← Matrix.mulVec_mulVec, dotProduct_conjTranspose_mulVec]
  let K'' : Set (EuclideanSpace ℝ (Fin (2 * t))) := Φ_H '' K
  have hΦ_H_cont : Continuous Φ_H := LinearMap.continuous_of_finiteDimensional Φ_H.toLinearMap
  let hΦ_H_homeo : Homeomorph (Fin t → ℂ) (EuclideanSpace ℝ (Fin (2 * t))) :=
    Φ_H.toContinuousLinearEquiv.toHomeomorph
  have hK''_comp : IsCompact K'' := hK_comp.image hΦ_H_cont
  have hK''_conv : Convex ℝ K'' := hK_conv.linear_image Φ_H.toLinearMap
  have hK''_zero : (0 : EuclideanSpace ℝ (Fin (2 * t))) ∈ interior K'' := by
    have hΦ_H_coe : ∀ x, hΦ_H_homeo x = Φ_H x := fun _ => rfl
    have hK''_eq : hΦ_H_homeo '' K = K'' := Set.image_congr fun x _ => hΦ_H_coe x
    have hint_eq : hΦ_H_homeo '' interior K = Φ_H '' interior K :=
      Set.image_congr fun x _ => hΦ_H_coe x
    rw [← hK''_eq, ← hΦ_H_homeo.image_interior K, hint_eq]
    exact ⟨0, hK_zero, map_zero Φ_H⟩
  have hK''_unit : ∀ v : EuclideanSpace ℝ (Fin (2 * t)), ‖v‖ ≤ 1 → v ∈ K'' := by
    intro v hv
    have hmemK' : Matrix.toEuclideanLin A v ∈ K' := hA_adm v hv
    rcases hmemK' with ⟨x, hxK, hxeq⟩
    have hv_eq : v = Φ_H x := by
      have hA_inj : Function.Injective (Matrix.toEuclideanLin A) := by
        intro u₁ u₂ hu
        have hinv : A⁻¹ * A = 1 :=
          Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hA_pd.isUnit)
        have h2 := congrArg (Matrix.toEuclideanLin A⁻¹) hu
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv,
          Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.id_apply] at h2
        exact h2
      apply hA_inj
      rw [hA_Φ_H x]
      exact hxeq.symm
    exact ⟨x, hxK, hv_eq.symm⟩
  have hK''_max : ∀ C : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ, C.PosSemidef →
      (∀ v : EuclideanSpace ℝ (Fin (2 * t)), ‖v‖ ≤ 1 → Matrix.toEuclideanLin C v ∈ K'') →
      C.det ≤ 1 := by
    intro C hC_psd hC_adm
    by_contra hC_gt
    push Not at hC_gt
    have hC_pd : C.PosDef := posDef_posSemidef_of_det_pos hC_psd (by linarith)
    have hAC_unit : IsUnit (A * C) := hA_pd.isUnit.mul hC_pd.isUnit
    have hAC_unit_t : IsUnit (A * C)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hAC_unit
    let W : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ := (A * C) * (A * C)ᵀ
    have hW_pd : W.PosDef := by
      have hW_eq : W = ((A * C)ᵀ)ᴴ * (A * C)ᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      rw [hW_eq]
      exact posDef_conjTranspose_mul_self_of_isUnit hAC_unit_t
    let D : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ := posDefSqrt W hW_pd
    have hD_pd : D.PosDef := by
      have hD_herm := posDefSqrt_isHermitian W hW_pd
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun x hx => ?_⟩
      let U_W := (hW_pd.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ)
      let diagSqrt := Matrix.diagonal (fun i => Real.sqrt (hW_pd.isHermitian.eigenvalues i))
      have hdiag_pd : diagSqrt.PosDef := by
        rw [Matrix.posDef_diagonal_iff]
        intro i
        exact Real.sqrt_pos.mpr (hW_pd.eigenvalues_pos i)
      have hUx : U_Wᴴ *ᵥ x ≠ 0 := by
        intro hzero
        apply hx
        have h1 := congrArg (fun v => U_W *ᵥ v) hzero
        have hUU' : U_W * U_Wᴴ = 1 := by
          rw [← Matrix.star_eq_conjTranspose]
          change (hW_pd.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ) *
            star (hW_pd.isHermitian.eigenvectorUnitary : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ) = 1
          rw [← Unitary.coe_star]
          exact Unitary.coe_mul_star_self _
        rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      have hD_eq : D = U_W * diagSqrt * U_Wᴴ := by
        dsimp [D, posDefSqrt, U_W, diagSqrt]
        simp only [Matrix.star_eq_conjTranspose]
      have heq : star x ⬝ᵥ (D *ᵥ x) = star (U_Wᴴ *ᵥ x) ⬝ᵥ (diagSqrt *ᵥ (U_Wᴴ *ᵥ x)) := by
        rw [hD_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hS : U_W *ᵥ (diagSqrt *ᵥ (U_Wᴴ *ᵥ x)) =
            (U_Wᴴ)ᴴ *ᵥ (diagSqrt *ᵥ (U_Wᴴ *ᵥ x)) := by
          rw [Matrix.conjTranspose_conjTranspose]
        rw [hS, dotProduct_conjTranspose_mulVec]
      rw [heq]
      exact hdiag_pd.dotProduct_mulVec_pos hUx
    have hDD : D * D = W := posDefSqrt_mul_self W hW_pd
    let Q : Matrix (Fin (2 * t)) (Fin (2 * t)) ℝ := (A * C)⁻¹ * D
    have hAC_mul_inv : (A * C) * (A * C)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (A * C) ((Matrix.isUnit_iff_isUnit_det _).mp hAC_unit)
    have hAC_inv_mul : (A * C)⁻¹ * (A * C) = 1 :=
      Matrix.nonsing_inv_mul (A * C) ((Matrix.isUnit_iff_isUnit_det _).mp hAC_unit)
    have hQ_orth : Qᵀ * Q = 1 := by
      have hD_t : Dᵀ = D := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (posDefSqrt_isHermitian W hW_pd).eq
      have hQ_sq : Q * Qᵀ = 1 := by
        dsimp [Q]
        rw [Matrix.transpose_mul, hD_t, Matrix.transpose_nonsing_inv]
        calc (A * C)⁻¹ * D * (D * ((A * C)ᵀ)⁻¹)
          _ = (A * C)⁻¹ * (D * D) * ((A * C)ᵀ)⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = (A * C)⁻¹ * W * ((A * C)ᵀ)⁻¹ := by rw [hDD]
          _ = (A * C)⁻¹ * ((A * C) * (A * C)ᵀ) * ((A * C)ᵀ)⁻¹ := rfl
          _ = ((A * C)⁻¹ * (A * C)) * ((A * C)ᵀ * ((A * C)ᵀ)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [hAC_inv_mul, Matrix.one_mul,
                Matrix.mul_nonsing_inv (A * C)ᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hAC_unit_t)]
      exact mul_eq_one_comm.mp hQ_sq
    have hD_adm : ∀ v : EuclideanSpace ℝ (Fin (2 * t)), ‖v‖ ≤ 1 →
        Matrix.toEuclideanLin D v ∈ K' := by
      intro v hv
      have hQv_norm : ‖Matrix.toEuclideanLin Q v‖ ≤ 1 := by
        have hinner : inner ℝ (Matrix.toEuclideanLin Q v) (Matrix.toEuclideanLin Q v) = inner ℝ v v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            Matrix.toLpLin_apply]
          change (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
          have hdot : (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v.ofLp)) := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial] using
              (dotProduct_conjTranspose_mulVec Q v.ofLp (Q *ᵥ v.ofLp)).symm
          rw [hdot, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
        rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner,
          real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
      have hCQ : Matrix.toEuclideanLin C (Matrix.toEuclideanLin Q v) ∈ K'' := hC_adm _ hQv_norm
      rcases hCQ with ⟨x, hxK, hx_eq⟩
      have hDx : Matrix.toEuclideanLin D v = Φ x := by
        have hACQ : A * C * Q = D := by
          dsimp [Q]
          rw [← Matrix.mul_assoc, hAC_mul_inv, Matrix.one_mul]
        calc Matrix.toEuclideanLin D v
          _ = Matrix.toEuclideanLin (A * C * Q) v := by rw [hACQ]
          _ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin C (Matrix.toEuclideanLin Q v)) := by
              simp [Matrix.toLpLin_mul_same]
          _ = Matrix.toEuclideanLin A (Φ_H x) := by rw [hx_eq]
          _ = Φ x := hA_Φ_H x
      rw [hDx]
      exact ⟨x, hxK, rfl⟩
    have hD_le : D.det ≤ A.det := hA_max D hD_pd.posSemidef hD_adm
    have hD_sq : D.det ^ 2 = (A.det * C.det) ^ 2 := by
      calc D.det ^ 2 = D.det * D.det := sq _
        _ = (D * D).det := (Matrix.det_mul D D).symm
        _ = W.det := by rw [hDD]
        _ = (A * C).det * ((A * C)ᵀ).det := Matrix.det_mul _ _
        _ = (A.det * C.det) ^ 2 := by rw [Matrix.det_transpose, Matrix.det_mul, sq]
    have hA_det_pos : 0 < A.det := hA_pd.det_pos
    have hD_det_pos : 0 < D.det := hD_pd.det_pos
    have hAC_pos : 0 < A.det * C.det := mul_pos hA_det_pos (by linarith)
    have hAC_le : A.det * C.det ≤ A.det := by
      have h1 : (A.det * C.det) ^ 2 ≤ A.det ^ 2 := by
        rw [← hD_sq]
        exact pow_le_pow_left₀ (le_of_lt hD_det_pos) hD_le 2
      nlinarith [hD_le, hA_det_pos, hAC_pos]
    have hC_le1 : C.det ≤ 1 := by
      have hmul : A.det * C.det ≤ A.det * 1 := by simpa [mul_one] using hAC_le
      exact le_of_mul_le_mul_left hmul hA_det_pos
    linarith
  refine ⟨M_H, hM_H_pd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hnorm : ‖Φ_H x‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), hnorm_Φ_H]
      exact hx
    rcases hK''_unit (Φ_H x) hnorm with ⟨y, hyK, hy_eq⟩
    rwa [← Φ_H.injective hy_eq]
  · intro P hPK
    have hP_ℝ : ∀ v ∈ K'', (Φ_H.toLinearMap ∘ₗ P.restrictScalars ℝ ∘ₗ Φ_H.symm.toLinearMap) v ∈ K'' := by
      rintro _ ⟨x, hxK, rfl⟩
      exact ⟨P x, hPK x hxK, by simp⟩
    have hle := john_frobenius_endo_le hm2t K'' hK''_comp hK''_conv hK''_zero hK''_unit hK''_max
      (Φ_H.toLinearMap ∘ₗ P.restrictScalars ℝ ∘ₗ Φ_H.symm.toLinearMap) hP_ℝ
    have hhalf := complexFrobeniusNormSq_eq_half_rect hB_unit (B₂ := B) P
    dsimp only at hhalf
    have heq_lin : (Φ_H.toLinearMap ∘ₗ P.restrictScalars ℝ ∘ₗ Φ_H.symm.toLinearMap) =
        ((complexToEuclidean t).toLinearMap ∘ₗ (Matrix.toLin' B).restrictScalars ℝ) ∘ₗ
          P.restrictScalars ℝ ∘ₗ
          ({ toLinearMap := (complexToEuclidean t).toLinearMap ∘ₗ (Matrix.toLin' B).restrictScalars ℝ,
             invFun := fun v => B⁻¹ *ᵥ (complexToEuclidean t).symm v,
             left_inv := Φ_H.left_inv,
             right_inv := Φ_H.right_inv } : (Fin t → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t))).symm.toLinearMap := by
      ext v
      rfl
    rw [← rectFrobeniusNormSq_self, heq_lin, hhalf] at hle
    have ht_eq : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
    linarith
  · intro r H_loc hH_loc C hCK
    let B_loc : Matrix (Fin r) (Fin r) ℂ := posDefSqrt H_loc hH_loc
    have hB_loc_unit : IsUnit B_loc := posDefSqrt_isUnit H_loc hH_loc
    have hB_loc_sq : B_locᴴ * B_loc = H_loc := by
      rw [(posDefSqrt_isHermitian H_loc hH_loc).eq]
      exact posDefSqrt_mul_self H_loc hH_loc
    let Φ_loc : (Fin r → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r)) :=
      { toLinearMap := (complexToEuclidean r).toLinearMap ∘ₗ (Matrix.toLin' B_loc).restrictScalars ℝ
        invFun := fun v => B_loc⁻¹ *ᵥ (complexToEuclidean r).symm v
        left_inv := fun y => by
          have hinv : B_loc⁻¹ * B_loc = 1 :=
            Matrix.nonsing_inv_mul B_loc ((Matrix.isUnit_iff_isUnit_det _).mp hB_loc_unit)
          simp [Matrix.mulVec_mulVec, hinv]
        right_inv := fun v => by
          have hinv : B_loc * B_loc⁻¹ = 1 :=
            Matrix.mul_nonsing_inv B_loc ((Matrix.isUnit_iff_isUnit_det _).mp hB_loc_unit)
          simp [Matrix.mulVec_mulVec, hinv] }
    have hC_adm : ∀ v : EuclideanSpace ℝ (Fin (2 * r)), ‖v‖ ≤ 1 →
        (Φ_H.toLinearMap ∘ₗ C.restrictScalars ℝ ∘ₗ Φ_loc.symm.toLinearMap) v ∈ K'' := by
      intro v hv
      let y : Fin r → ℂ := Φ_loc.symm v
      have hy_norm : hermitianNormSq H_loc y ≤ 1 := by
        have hv_eq : v = Φ_loc y := (Φ_loc.apply_symm_apply v).symm
        have hsq : ‖v‖ ^ 2 = hermitianNormSq H_loc y := by
          rw [hv_eq]
          change ‖complexToEuclidean r (B_loc *ᵥ y)‖ ^ 2 = (star y ⬝ᵥ (H_loc *ᵥ y)).re
          rw [complexToEuclidean_norm_sq, ← hB_loc_sq, ← Matrix.mulVec_mulVec,
            dotProduct_conjTranspose_mulVec]
        rw [← hsq]
        nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
      exact ⟨C y, hCK y hy_norm, rfl⟩
    have hle := john_frobenius_col_le hm2t K'' hK''_comp hK''_conv hK''_zero hK''_unit hK''_max
      (Φ_H.toLinearMap ∘ₗ C.restrictScalars ℝ ∘ₗ Φ_loc.symm.toLinearMap) hC_adm
    have hhalf := complexFrobeniusNormSq_eq_half_rect hB_loc_unit (B₂ := B) C
    rw [hB_loc_sq] at hhalf
    dsimp only at hhalf
    rw [hhalf] at hle
    have ht_eq : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
    linarith
  · intro r H_loc hH_loc R hRK
    let B_loc : Matrix (Fin r) (Fin r) ℂ := posDefSqrt H_loc hH_loc
    have hB_loc_unit : IsUnit B_loc := posDefSqrt_isUnit H_loc hH_loc
    have hB_loc_sq : B_locᴴ * B_loc = H_loc := by
      rw [(posDefSqrt_isHermitian H_loc hH_loc).eq]
      exact posDefSqrt_mul_self H_loc hH_loc
    let Φ_loc : (Fin r → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * r)) :=
      (complexToEuclidean r).toLinearMap ∘ₗ (Matrix.toLin' B_loc).restrictScalars ℝ
    have hR_adm : ∀ w ∈ K'', ‖(Φ_loc ∘ₗ R.restrictScalars ℝ ∘ₗ Φ_H.symm.toLinearMap) w‖ ≤ 1 := by
      rintro _ ⟨x, hxK, rfl⟩
      have hnorm : ‖Φ_loc (R x)‖ ^ 2 = hermitianNormSq H_loc (R x) := by
        change ‖complexToEuclidean r (B_loc *ᵥ R x)‖ ^ 2 = (star (R x) ⬝ᵥ (H_loc *ᵥ R x)).re
        rw [complexToEuclidean_norm_sq, ← hB_loc_sq, ← Matrix.mulVec_mulVec,
          dotProduct_conjTranspose_mulVec]
      rw [← sq_le_one_iff₀ (norm_nonneg _)]
      simpa [Φ_loc] using hnorm.trans_le (hRK x hxK)
    have hle := (john_frobenius_row_le K'' hK''_unit
      (Φ_loc ∘ₗ R.restrictScalars ℝ ∘ₗ Φ_H.symm.toLinearMap) hR_adm).2
    have hhalf := complexFrobeniusNormSq_eq_half_rect hB_unit (B₂ := B_loc) R
    rw [hB_loc_sq] at hhalf
    dsimp only at hhalf
    rw [hhalf] at hle
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) : ℝ) = 2 * (r : ℝ) := by
      simp
    linarith
  · intro J₀ hJ₀_add hJ₀_smul hJ₀_sq hJ₀_K hJ₀_H₀
    rcases hJ₀_sq with ⟨ε, hε, hJ₀_sq⟩
    let Q_J_lin : EuclideanSpace ℝ (Fin (2 * t)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
      { toFun := fun v => Φ (J₀ (Φ.symm v))
        map_add' := fun u v => by simp [map_add, hJ₀_add]
        map_smul' := fun r v => by
          dsimp
          rw [LinearEquiv.map_smul]
          have h1 : r • Φ.symm v = (r : ℂ) • Φ.symm v := by
            ext i; simp [Complex.real_smul]
          rw [h1, hJ₀_smul, Complex.star_def, Complex.conj_ofReal]
          have h2 : (r : ℂ) • J₀ (Φ.symm v) = r • J₀ (Φ.symm v) := by
            ext i; simp [Complex.real_smul]
          rw [h2, LinearEquiv.map_smul] }
    have hQ_J_inv : ∀ v, Q_J_lin ((ε : ℝ) • Q_J_lin v) = v := by
      intro v
      dsimp [Q_J_lin]
      have h1 : Φ.symm (ε • Φ (J₀ (Φ.symm v))) = (ε : ℂ) • J₀ (Φ.symm v) := by
        rw [LinearEquiv.map_smul, LinearEquiv.symm_apply_apply]
        ext i; simp [Complex.real_smul]
      rw [h1, hJ₀_smul, Complex.star_def, Complex.conj_ofReal, hJ₀_sq, smul_smul]
      have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> simp
      rw [hε2, one_smul, LinearEquiv.apply_symm_apply]
    let Q_J : EuclideanSpace ℝ (Fin (2 * t)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * t)) :=
      { toLinearEquiv :=
          { toFun := Q_J_lin
            invFun := fun v => (ε : ℝ) • Q_J_lin v
            left_inv := fun v => by
              dsimp
              rw [← map_smul]
              exact hQ_J_inv v
            right_inv := hQ_J_inv
            map_add' := Q_J_lin.map_add'
            map_smul' := Q_J_lin.map_smul' }
        norm_map' := fun v => by
          have hnorm : ∀ x : Fin t → ℂ, ‖Φ x‖ ^ 2 = hermitianNormSq H₀ x := by
            intro x
            change ‖complexToEuclidean t (S₀ *ᵥ x)‖ ^ 2 = (star x ⬝ᵥ (H₀ *ᵥ x)).re
            rw [complexToEuclidean_norm_sq, ← hS₀_H₀, ← Matrix.mulVec_mulVec,
              dotProduct_conjTranspose_mulVec]
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
          change ‖Φ (J₀ (Φ.symm v))‖ ^ 2 = ‖v‖ ^ 2
          rw [hnorm (J₀ (Φ.symm v))]
          have hanti := hJ₀_H₀ (Φ.symm v) (Φ.symm v)
          have hre : hermitianNormSq H₀ (J₀ (Φ.symm v)) = hermitianNormSq H₀ (Φ.symm v) := by
            dsimp [hermitianNormSq]
            rw [hanti, RCLike.star_def, Complex.conj_re]
          rw [hre, ← hnorm (Φ.symm v), LinearEquiv.apply_symm_apply] }
    have hQ_J_K' : ∀ v, Q_J v ∈ K' ↔ v ∈ K' := by
      intro v
      obtain ⟨x, rfl⟩ := Φ.surjective v
      have hQx : Q_J (Φ x) = Φ (J₀ x) := by simp [Q_J, Q_J_lin]
      rw [hQx]
      constructor
      · rintro ⟨y, hyK, hy_eq⟩
        have hxy : J₀ x = y := Φ.injective hy_eq.symm
        have hx : x = (ε : ℂ) • J₀ y := by
          rw [← hxy, hJ₀_sq, smul_smul]
          have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by rcases hε with rfl | rfl <;> simp
          rw [hε2, one_smul]
        rw [hx]
        exact ⟨(ε : ℂ) • J₀ y,
          hK_bal (ε : ℂ) (by rcases hε with rfl | rfl <;> simp) (J₀ y) (hJ₀_K y hyK), rfl⟩
      · rintro ⟨y, hyK, hy_eq⟩
        have hxy : x = y := Φ.injective hy_eq.symm
        rw [hxy]
        exact ⟨J₀ y, hJ₀_K y hyK, rfl⟩
    have hA_comm_J := johnEllipsoid_invariant_isometry hm2t K' hK'_comp hK'_conv hK'_zero
      hA_pd hA_adm hA_max Q_J hQ_J_K'
    have hΦ_H_J : ∀ x : Fin t → ℂ, Φ_H (J₀ x) = Q_J (Φ_H x) := by
      intro x
      have hA_inj : Function.Injective (Matrix.toEuclideanLin A) := by
        intro u₁ u₂ hu
        have hinv : A⁻¹ * A = 1 :=
          Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp hA_pd.isUnit)
        have h2 := congrArg (Matrix.toEuclideanLin A⁻¹) hu
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hinv,
          Matrix.toLpLin_one, LinearMap.id_apply, LinearMap.id_apply] at h2
        exact h2
      apply hA_inj
      rw [hA_Φ_H (J₀ x)]
      have hcomm_apply := congrArg (fun f : EuclideanSpace ℝ (Fin (2 * t)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (2 * t)) => f (Φ_H x)) hA_comm_J
      simp only [LinearMap.comp_apply] at hcomm_apply
      change Φ (J₀ x) = (Matrix.toEuclideanLin A) (Q_J.toLinearEquiv.toLinearMap (Φ_H x))
      rw [← hcomm_apply, hA_Φ_H x]
      simp [Q_J, Q_J_lin]
    have hinner_Φ_H : ∀ u v : Fin t → ℂ,
        inner ℝ (Φ_H u) (Φ_H v) = (hermitianInner M_H u v).re := by
      intro u v
      exact complexToEuclidean_hermitian_inner B u v
    have hre_eq : ∀ u v : Fin t → ℂ,
        (hermitianInner M_H (J₀ u) (J₀ v)).re = (hermitianInner M_H u v).re := by
      intro u v
      rw [← hinner_Φ_H (J₀ u) (J₀ v), ← hinner_Φ_H u v, hΦ_H_J u, hΦ_H_J v, Q_J.inner_map_map]
    intro x y
    have hre := hre_eq x y
    have him := hre_eq (Complex.I • x) y
    rw [hJ₀_smul, Complex.star_def, Complex.conj_I, hermitianInner_smul_left,
      hermitianInner_smul_left] at him
    simp only [RCLike.star_def, Complex.conj_I] at him
    have him' : -(hermitianInner M_H (J₀ x) (J₀ y)).im = (hermitianInner M_H x y).im := by
      simpa using him
    apply Complex.ext
    · simpa using hre
    · simp only [RCLike.star_def, Complex.conj_im]
      linarith

/-- **Complex / Hermitian John Ellipsoid without conjugation symmetry** (`.tex:414-429`):
For a balanced compact convex body `K ⊆ (Fin t → ℂ)` (`1 ≤ t`) with `0 ∈ interior K`,
constructs a Hermitian positive definite matrix `M_H` whose unit ball lies inside `K`
and satisfies the complex Frobenius bounds `≤ t` (for endomorphisms preserving `K` and
columns sending a local unit ball into `K`) and `≤ r` (for rows sending `K` into a
local unit ball). -/
theorem johnHermitianMetric {t : ℕ} (ht : 1 ≤ t)
    (K : Set (Fin t → ℂ))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_bal : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ x ∈ K, ζ • x ∈ K)
    (hK_zero : (0 : Fin t → ℂ) ∈ interior K) :
    ∃ M_H : Matrix (Fin t) (Fin t) ℂ,
      M_H.PosDef ∧
      (∀ x : Fin t → ℂ, hermitianNormSq M_H x ≤ 1 → x ∈ K) ∧
      (∀ P : (Fin t → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ x ∈ K, P x ∈ K) → complexFrobeniusNormSq M_H M_H P ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ C : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ y : Fin r → ℂ, hermitianNormSq H_loc y ≤ 1 → C y ∈ K) →
        complexFrobeniusNormSq H_loc M_H C ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ R : (Fin t → ℂ) →ₗ[ℂ] (Fin r → ℂ),
        (∀ x ∈ K, hermitianNormSq H_loc (R x) ≤ 1) →
        complexFrobeniusNormSq M_H H_loc R ≤ (r : ℝ)) := by
  obtain ⟨M_H, hM_pd, hunit, hP, hC, hR, _⟩ :=
    johnHermitianMetric_aux ht K hK_comp hK_conv hK_bal hK_zero 1 Matrix.PosDef.one
  exact ⟨M_H, hM_pd, hunit, hP, hC, hR⟩

/-- **Complex / Hermitian John Ellipsoid with antiunitary conjugation `J₀`** (`.tex:440-448`):
When an antilinear involution `J₀` (`J₀² = ±I`) preserves `K`, the John Hermitian metric `M_H`
additionally makes `J₀` antiunitary: `hermitianInner M_H (J₀ x) (J₀ y) = star (hermitianInner M_H x y)`. -/
theorem johnHermitianMetric_with_conj {t : ℕ} (ht : 1 ≤ t)
    (K : Set (Fin t → ℂ))
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_bal : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ x ∈ K, ζ • x ∈ K)
    (hK_zero : (0 : Fin t → ℂ) ∈ interior K)
    (J₀ : (Fin t → ℂ) → (Fin t → ℂ))
    (hJ₀_add : ∀ x y, J₀ (x + y) = J₀ x + J₀ y)
    (hJ₀_smul : ∀ (c : ℂ) x, J₀ (c • x) = star c • J₀ x)
    (hJ₀_sq : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x, J₀ (J₀ x) = (ε : ℂ) • x)
    (hJ₀_K : ∀ x ∈ K, J₀ x ∈ K) :
    ∃ M_H : Matrix (Fin t) (Fin t) ℂ,
      M_H.PosDef ∧
      (∀ x : Fin t → ℂ, hermitianNormSq M_H x ≤ 1 → x ∈ K) ∧
      (∀ x y, hermitianInner M_H (J₀ x) (J₀ y) = star (hermitianInner M_H x y)) ∧
      (∀ P : (Fin t → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ x ∈ K, P x ∈ K) → complexFrobeniusNormSq M_H M_H P ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ C : (Fin r → ℂ) →ₗ[ℂ] (Fin t → ℂ),
        (∀ y : Fin r → ℂ, hermitianNormSq H_loc y ≤ 1 → C y ∈ K) →
        complexFrobeniusNormSq H_loc M_H C ≤ (t : ℝ)) ∧
      (∀ {r : ℕ} (H_loc : Matrix (Fin r) (Fin r) ℂ), H_loc.PosDef →
        ∀ R : (Fin t → ℂ) →ₗ[ℂ] (Fin r → ℂ),
        (∀ x ∈ K, hermitianNormSq H_loc (R x) ≤ 1) →
        complexFrobeniusNormSq M_H H_loc R ≤ (r : ℝ)) := by
  let trivG : Unit →* Matrix (Fin t) (Fin t) ℂ :=
    { toFun := fun _ => (1 : Matrix (Fin t) (Fin t) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => (Matrix.one_mul (1 : Matrix (Fin t) (Fin t) ℂ)).symm }
  obtain ⟨H₀, hH₀_pd, _, hH₀_anti⟩ :=
    exists_G_invariant_antiunitary_metric trivG J₀ hJ₀_add hJ₀_smul hJ₀_sq
      (fun _ x => by simp [trivG])
  obtain ⟨M_H, hM_pd, hunit, hP, hC, hR, hJ_out⟩ :=
    johnHermitianMetric_aux ht K hK_comp hK_conv hK_bal hK_zero H₀ hH₀_pd
  exact ⟨M_H, hM_pd, hunit, hJ_out J₀ hJ₀_add hJ₀_smul hJ₀_sq hJ₀_K hH₀_anti, hP, hC, hR⟩

end RystsovSubexponentialMortality


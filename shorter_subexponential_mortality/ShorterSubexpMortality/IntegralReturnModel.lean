module

public import ShorterSubexpMortality.Defs
public import ShorterSubexpMortality.DifferenceBound
public import ShorterSubexpMortality.ModTwoDescent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Integral Return Models, Flag Stable-Rank Additivity, and Elementary Descent (§§4–5)

Provides three core ingredients for `FirstCutRankLoss.lean`:

1. **`exists_integral_return_model`**: Given a finite rational matrix monoid `M` and a word `h`
   of rank `k ≥ 1`, constructs an `S_ret`-invariant full lattice `Λ ≅ ℤ^k` and an `M`-invariant
   lattice `Γ ≅ ℤ^N` (`N ≤ d`) yielding integer matrices `Mℤ : A → M_N(ℤ)`, `Pℤ : M_{N×k}(ℤ)`,
   `Qℤ : M_{k×N}(ℤ)` and a rank factorization `M_h = P * Q` such that for every word `w`,
   `(Qℤ * matrixWord Mℤ w * Pℤ).map (Int.cast : ℤ → ℚ) = Q * matrixWord M w * P`.
2. **`stableRankEnd_flag_sum`**: Stable rank is additive across the composition factors of any
   invariant flag over a field `K`.
3. **`elementary_ordinary_minRank_bound`**: Elementary short-sandwich descent gives
   `Real.log (1 + shortestMinRankLen M) ≤ 3 * ((d - minRank M) + logDim d)`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators Matrix
open RystsovSubexponentialMortality

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Invariant Integer Lattices `Λ` and `Γ` -/

section IntegralReturnModel

/-- A `ℤ`-linearly independent family `v : Fin n → (Fin m → ℤ)` remains `ℚ`-linearly independent
after casting to `Fin m → ℚ`, hence `n ≤ m`. -/
private lemma linIndep_rat_of_int {n m : ℕ} (v : Fin n → (Fin m → ℤ))
    (hv : LinearIndependent ℤ v) :
    LinearIndependent ℚ (fun j i => (v j i : ℚ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  let D : ℕ := ∏ j : Fin n, (c j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (c j).pos
  have hc_int : ∀ j : Fin n, ∃ z : ℤ, (D : ℚ) * c j = (z : ℚ) := by
    intro j
    have hdvd : (c j).den ∣ D := Finset.dvd_prod_of_mem (fun t => (c t).den) (Finset.mem_univ j)
    rcases hdvd with ⟨q, hq⟩
    refine ⟨(c j).num * (q : ℤ), ?_⟩
    have hden_ne : ((c j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c j).pos.ne'
    calc (D : ℚ) * c j = (((c j).den : ℚ) * (q : ℚ)) * ((c j).num / (c j).den) := by
          rw [hq, Nat.cast_mul, Rat.num_div_den]
      _ = ((c j).num : ℚ) * (q : ℚ) := by field_simp [hden_ne]
      _ = (((c j).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose z hz using hc_int
  have hsumZ : ∑ j : Fin n, z j • v j = 0 := by
    funext i
    have hi : (∑ j : Fin n, c j * (v j i : ℚ)) = 0 := by
      have := congrFun hc i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    have hmul : (D : ℚ) * (∑ j : Fin n, c j * (v j i : ℚ)) = 0 := by rw [hi, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hcast : ((∑ j : Fin n, z j * v j i : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hz j]; ring
    have := Int.cast_eq_zero.mp hcast
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  have hz0 := hv z hsumZ
  intro j
  have h1 : (D : ℚ) * c j = 0 := by rw [hz j, hz0 j]; simp
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')

private lemma card_le_of_int_linIndep {n m : ℕ} (v : Fin n → (Fin m → ℤ))
    (hv : LinearIndependent ℤ v) : n ≤ m := by
  have hq := linIndep_rat_of_int v hv
  have hle := hq.fintype_card_le_finrank
  simpa [Fintype.card_fin, Module.finrank_fin_fun] using hle

/-- Common positive integer denominator for a finite set of rational matrices. -/
private lemma exists_common_den_matrices {m n : ℕ} (S : Set (Matrix (Fin m) (Fin n) ℚ))
    (hS : S.Finite) :
    ∃ D : ℕ, 0 < D ∧ ∀ M ∈ S, ∀ i j, ∃ z : ℤ, (D : ℚ) * M i j = (z : ℚ) := by
  classical
  let F := hS.toFinset
  let D : ℕ := ∏ M ∈ F, ∏ i : Fin m, ∏ j : Fin n, (M i j).den
  refine ⟨D, Finset.prod_pos fun M _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M i j).pos, ?_⟩
  intro M hM i j
  have hMF : M ∈ F := hS.mem_toFinset.mpr hM
  have hd1 : (M i j).den ∣ ∏ j' : Fin n, (M i j').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hd2 : (∏ j' : Fin n, (M i j').den) ∣ ∏ i' : Fin m, ∏ j' : Fin n, (M i' j').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd3 : (∏ i' : Fin m, ∏ j' : Fin n, (M i' j').den) ∣ D :=
    Finset.dvd_prod_of_mem _ hMF
  rcases (hd1.trans hd2).trans hd3 with ⟨q, hq⟩
  refine ⟨(M i j).num * (q : ℤ), ?_⟩
  have hden_ne : ((M i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M i j).pos.ne'
  calc (D : ℚ) * M i j = (((M i j).den : ℚ) * (q : ℚ)) * ((M i j).num / (M i j).den) := by
        rw [hq, Nat.cast_mul, Rat.num_div_den]
    _ = ((M i j).num : ℚ) * (q : ℚ) := by field_simp [hden_ne]
    _ = (((M i j).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; ring

/-- Convert a `ℤ`-valued vector inside `ℚ^m` to an element of `Fin m → ℤ`. -/
private lemma exists_int_vec_of_all_int {m : ℕ} (v : Fin m → ℚ)
    (hv : ∀ i, ∃ z : ℤ, v i = (z : ℚ)) :
    ∃ z : Fin m → ℤ, ∀ i, (z i : ℚ) = v i := by
  choose z hz using hv
  exact ⟨z, fun i => (hz i).symm⟩

/-- **Integral return model (§4)**:
For any finite rational matrix monoid `M : A → Matrix (Fin d) (Fin d) ℚ` and any word `h`
with `(matrixWord M h).rank = k` (`1 ≤ k`), there exist:
* `N ≤ d`,
* a rank factorization `matrixWord M h = P * Q` (`P : M_{d×k}(ℚ)`, `Q : M_{k×d}(ℚ)` with `P.rank = k`, `Q.rank = k`),
* integer matrices `Mℤ : A → M_N(ℤ)`, `Pℤ : M_{N×k}(ℤ)`, `Qℤ : M_{k×N}(ℤ)`
such that for EVERY word `w : List A`,
`(Qℤ * matrixWord Mℤ w * Pℤ).map (Int.castRingHom ℚ) = Q * matrixWord M w * P`. -/
theorem exists_integral_return_model {A : Type*} {d k : ℕ} (_hk : 1 ≤ k)
    (M : A → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range (matrixWord M)).Finite)
    (h : List A) (hrank : (matrixWord M h).rank = k) :
    ∃ (N : ℕ) (_ : N ≤ d)
      (P : Matrix (Fin d) (Fin k) ℚ) (Q : Matrix (Fin k) (Fin d) ℚ)
      (Mℤ : A → Matrix (Fin N) (Fin N) ℤ)
      (Pℤ : Matrix (Fin N) (Fin k) ℤ) (Qℤ : Matrix (Fin k) (Fin N) ℤ),
      matrixWord M h = P * Q ∧ P.rank = k ∧ Q.rank = k ∧
      ∀ w : List A,
        (Qℤ * matrixWord Mℤ w * Pℤ).map (Int.castRingHom ℚ) =
          Q * matrixWord M w * P := by
  classical
  -- Step 1: initial rank factorization `matrixWord M h = P₀ * Q₀`.
  obtain ⟨P₀', Q₀', hPQ₀'⟩ := exists_rank_factorization_rect (matrixWord M h)
  let eK : Fin (matrixWord M h).rank ≃ Fin k := (Fin.castOrderIso hrank).toEquiv
  let P₀ : Matrix (Fin d) (Fin k) ℚ := Matrix.of fun i j => P₀' i (eK.symm j)
  let Q₀ : Matrix (Fin k) (Fin d) ℚ := Matrix.of fun i j => Q₀' (eK.symm i) j
  have hPQ₀ : matrixWord M h = P₀ * Q₀ := by
    rw [hPQ₀']
    ext i j
    simp only [Matrix.mul_apply, P₀, Q₀, Matrix.of_apply]
    exact (Equiv.sum_comp eK.symm (fun t => P₀' i t * Q₀' t j)).symm
  obtain ⟨hP₀_rank, hQ₀_rank⟩ := rank_eq_of_factorization_rect hPQ₀ hrank
  -- Step 2: finite return monoid `S_ret₀ = {1} ∪ {Q₀ * M_w * P₀}`.
  let S_ret₀ : Set (Matrix (Fin k) (Fin k) ℚ) :=
    {1} ∪ Set.range (fun w : List A => Q₀ * matrixWord M w * P₀)
  have hS₀_fin : S_ret₀.Finite := by
    refine (Set.finite_singleton 1).union ?_
    have hsub : Set.range (fun w : List A => Q₀ * matrixWord M w * P₀) ⊆
        (fun X => Q₀ * X * P₀) '' Set.range (matrixWord M) := by
      rintro _ ⟨w, rfl⟩; exact ⟨matrixWord M w, ⟨w, rfl⟩, rfl⟩
    exact (hfin.image _).subset hsub
  have hS₀_mul : ∀ R₁ ∈ S_ret₀, ∀ R₂ ∈ S_ret₀, R₁ * R₂ ∈ S_ret₀ := by
    rintro R₁ (rfl | ⟨w₁, rfl⟩) R₂ (rfl | ⟨w₂, rfl⟩)
    · left; simp
    · right; exact ⟨w₂, by simp⟩
    · right; exact ⟨w₁, by simp⟩
    · right
      refine ⟨w₁ ++ h ++ w₂, ?_⟩
      simp only [matrixWord_append, hPQ₀, Matrix.mul_assoc]
  -- Step 3: invariant full lattice `Λ_int ≤ (Fin k → ℤ)` scaled by common denominator `D₀`.
  obtain ⟨D₀, hD₀_pos, hD₀⟩ := exists_common_den_matrices S_ret₀ hS₀_fin
  have hD₀_ne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
  let scaleVec₀ : ∀ (R : Matrix (Fin k) (Fin k) ℚ), R ∈ S_ret₀ → Fin k → (Fin k → ℤ) :=
    fun R hR j => fun i => (hD₀ R hR i j).choose
  have hscaleVec₀ : ∀ (R : Matrix (Fin k) (Fin k) ℚ) (hR : R ∈ S_ret₀) (j i : Fin k),
      (scaleVec₀ R hR j i : ℚ) = (D₀ : ℚ) * R i j :=
    fun R hR j i => (hD₀ R hR i j).choose_spec.symm
  let Λ_int : Submodule ℤ (Fin k → ℤ) :=
    Submodule.span ℤ {v : Fin k → ℤ | ∃ R, ∃ hR : R ∈ S_ret₀, ∃ j : Fin k, v = scaleVec₀ R hR j}
  -- `Λ_int` contains `D₀ • e_j` for all `j : Fin k`.
  have hD₀_e_mem : ∀ j : Fin k, (D₀ : ℤ) • Pi.single j (1 : ℤ) ∈ Λ_int := by
    intro j
    have h1 : (1 : Matrix (Fin k) (Fin k) ℚ) ∈ S_ret₀ := Or.inl rfl
    have heq : scaleVec₀ 1 h1 j = (D₀ : ℤ) • Pi.single j (1 : ℤ) := by
      funext i
      apply Int.cast_injective (α := ℚ)
      rw [hscaleVec₀ 1 h1 j i]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← heq]
    exact Submodule.subset_span ⟨1, h1, j, rfl⟩
  -- `Λ_int` is invariant under every `R ∈ S_ret₀` (viewed over `ℚ` after dividing by `D₀`).
  have hΛ_inv : ∀ R ∈ S_ret₀, ∀ v ∈ Λ_int, ∃ w ∈ Λ_int, ∀ i : Fin k,
      (w i : ℚ) = (R.mulVec (fun t => (v t : ℚ))) i := by
    intro R hR v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨R', hR', j, rfl⟩
      refine ⟨scaleVec₀ (R * R') (hS₀_mul R hR R' hR') j,
        Submodule.subset_span ⟨R * R', hS₀_mul R hR R' hR', j, rfl⟩, fun i => ?_⟩
      simp only [hscaleVec₀, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    | zero =>
      exact ⟨0, Λ_int.zero_mem, fun i => by simp [Matrix.mulVec]⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨wx, hwx, hwx_eq⟩
      rcases ihy with ⟨wy, hwy, hwy_eq⟩
      refine ⟨wx + wy, Λ_int.add_mem hwx hwy, fun i => ?_⟩
      simp only [Pi.add_apply, Int.cast_add, hwx_eq i, hwy_eq i]
      have : (fun t => ((x t : ℚ) + (y t : ℚ))) = (fun t => (x t : ℚ)) + (fun t => (y t : ℚ)) := rfl
      rw [this, Matrix.mulVec_add, Pi.add_apply]
    | smul c x _ ihx =>
      rcases ihx with ⟨wx, hwx, hwx_eq⟩
      refine ⟨c • wx, Λ_int.smul_mem c hwx, fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hwx_eq i]
      have : (fun t => (c : ℚ) * (x t : ℚ)) = (c : ℚ) • (fun t => (x t : ℚ)) := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  -- Extract a `ℤ`-basis of `Λ_int` via `Submodule.nonempty_basis_of_pid`.
  obtain ⟨rΛ, ⟨bΛ⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin k)) Λ_int
  have hbΛ_lin : LinearIndependent ℤ (fun j : Fin rΛ => (bΛ j : Fin k → ℤ)) :=
    bΛ.linearIndependent.map' Λ_int.subtype (Submodule.ker_subtype Λ_int)
  have hrΛ_le : rΛ ≤ k := card_le_of_int_linIndep _ hbΛ_lin
  have hk_le_rΛ : k ≤ rΛ := by
    have hspan_top : Submodule.span ℚ (Set.range fun j : Fin rΛ => fun i : Fin k => ((bΛ j : Fin k → ℤ) i : ℚ)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have he_mem : ∀ t : Fin k, (Pi.single t (1 : ℚ) : Fin k → ℚ) ∈
          Submodule.span ℚ (Set.range fun j : Fin rΛ => fun i : Fin k => ((bΛ j : Fin k → ℤ) i : ℚ)) := by
        intro t
        have hrepr := bΛ.sum_repr ⟨(D₀ : ℤ) • Pi.single t 1, hD₀_e_mem t⟩
        have hsum_q : (D₀ : ℚ) • (Pi.single t (1 : ℚ) : Fin k → ℚ) =
            ∑ j : Fin rΛ, (bΛ.repr ⟨(D₀ : ℤ) • Pi.single t 1, hD₀_e_mem t⟩ j : ℚ) •
              (fun i : Fin k => ((bΛ j : Fin k → ℤ) i : ℚ)) := by
          funext i
          have hi := congrFun (congrArg Subtype.val hrepr.symm) i
          have hcast : (((((D₀ : ℤ) • Pi.single t (1 : ℤ)) : Fin k → ℤ) i : ℤ) : ℚ) =
              ((∑ j : Fin rΛ, bΛ.repr ⟨(D₀ : ℤ) • Pi.single t 1, hD₀_e_mem t⟩ j * (bΛ j : Fin k → ℤ) i : ℤ) : ℚ) := by
            congr 1
            simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
              smul_eq_mul] using hi
          push_cast at hcast
          rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          have hsum_rhs : (∑ j : Fin rΛ, ((bΛ.repr ⟨(D₀ : ℤ) • Pi.single t 1, hD₀_e_mem t⟩ j : ℚ) •
              fun i : Fin k => ((bΛ j : Fin k → ℤ) i : ℚ)) i) =
              ∑ j : Fin rΛ, (bΛ.repr ⟨(D₀ : ℤ) • Pi.single t 1, hD₀_e_mem t⟩ j : ℚ) *
                ((bΛ j : Fin k → ℤ) i : ℚ) := rfl
          rw [hsum_rhs, ← hcast]
          by_cases hit : i = t
          · subst hit; simp
          · simp [hit]
        have hmem_D : (D₀ : ℚ) • (Pi.single t (1 : ℚ) : Fin k → ℚ) ∈
            Submodule.span ℚ (Set.range fun j : Fin rΛ => fun i : Fin k => ((bΛ j : Fin k → ℤ) i : ℚ)) := by
          rw [hsum_q]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hmul := Submodule.smul_mem _ (D₀ : ℚ)⁻¹ hmem_D
        rwa [inv_smul_smul₀ hD₀_ne] at hmul
      have hx_eq : x = ∑ t : Fin k, x t • Pi.single t (1 : ℚ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (he_mem t)
    let f : Fin rΛ → (Fin k → ℚ) := fun j i => ((bΛ j : Fin k → ℤ) i : ℚ)
    have hcard := finrank_span_le_card (R := ℚ) (Set.range f)
    rw [hspan_top, finrank_top, Module.finrank_fin_fun] at hcard
    have hcard_le : (Set.range f).toFinset.card ≤ rΛ := by
      rw [Set.toFinset_range]
      exact (Finset.card_image_le (f := f)).trans (by simp)
    exact hcard.trans hcard_le
  have hrΛ_eq : rΛ = k := le_antisymm hrΛ_le hk_le_rΛ
  let bΛ' : Module.Basis (Fin k) ℤ Λ_int := bΛ.reindex (Fin.castOrderIso hrΛ_eq).toEquiv
  let BΛ : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => ((bΛ' j : Fin k → ℤ) i : ℚ)
  have hBΛ_lin : LinearIndependent ℚ (fun j : Fin k => fun i : Fin k => BΛ i j) := by
    have h1 : LinearIndependent ℤ (fun j : Fin k => (bΛ' j : Fin k → ℤ)) :=
      bΛ'.linearIndependent.map' Λ_int.subtype (Submodule.ker_subtype Λ_int)
    exact linIndep_rat_of_int _ h1
  have hBΛ_inj : Function.Injective BΛ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ j : Fin k, c j • (fun i : Fin k => BΛ i j) = 0 := by
      funext i
      have hi := congrFun hc i
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using hi
    have h0 := (Fintype.linearIndependent_iff.mp hBΛ_lin) c hsum
    funext j; exact h0 j
  have hBΛ_det : IsUnit BΛ.det := by
    have hbij : Function.Bijective BΛ.mulVecLin :=
      ⟨hBΛ_inj, LinearMap.injective_iff_surjective.mp hBΛ_inj⟩
    rw [← Matrix.det_mulVecLin]
    exact LinearMap.isUnit_det BΛ.mulVecLin ((Module.End.isUnit_iff BΛ.mulVecLin).mpr hbij)
  have hBΛ_inv : BΛ⁻¹ * BΛ = 1 := Matrix.nonsing_inv_mul BΛ hBΛ_det
  have hBΛ_inv' : BΛ * BΛ⁻¹ = 1 := Matrix.mul_nonsing_inv BΛ hBΛ_det
  let P : Matrix (Fin d) (Fin k) ℚ := P₀ * BΛ
  let Q : Matrix (Fin k) (Fin d) ℚ := BΛ⁻¹ * Q₀
  have hPQ : matrixWord M h = P * Q := by
    calc matrixWord M h = P₀ * Q₀ := hPQ₀
      _ = P₀ * ((1 : Matrix (Fin k) (Fin k) ℚ) * Q₀) := by rw [Matrix.one_mul]
      _ = P₀ * ((BΛ * BΛ⁻¹) * Q₀) := by rw [hBΛ_inv']
      _ = (P₀ * BΛ) * (BΛ⁻¹ * Q₀) := by simp only [Matrix.mul_assoc]
  obtain ⟨hP_rank, hQ_rank⟩ := rank_eq_of_factorization_rect hPQ hrank
  have hRet_int : ∀ R ∈ S_ret₀, ∃ Rℤ : Matrix (Fin k) (Fin k) ℤ,
      Rℤ.map (Int.castRingHom ℚ) = BΛ⁻¹ * R * BΛ := by
    intro R hR
    have hcol : ∀ j : Fin k, ∃ c : Fin k → ℤ,
        ∀ i : Fin k, ((R * BΛ) i j : ℚ) = ∑ t : Fin k, BΛ i t * (c t : ℚ) := by
      intro j
      obtain ⟨w, hwΛ, hw_eq⟩ := hΛ_inv R hR (bΛ' j : Fin k → ℤ) (bΛ' j).2
      refine ⟨fun t => bΛ'.repr ⟨w, hwΛ⟩ t, fun i => ?_⟩
      have hrepr := bΛ'.sum_repr ⟨w, hwΛ⟩
      have hi : (w i : ℚ) = ∑ t : Fin k, BΛ i t * (bΛ'.repr ⟨w, hwΛ⟩ t : ℚ) := by
        have h1 := congrFun (congrArg Subtype.val hrepr.symm) i
        have hcast : ((w i : ℤ) : ℚ) =
            ((∑ t : Fin k, bΛ'.repr ⟨w, hwΛ⟩ t * (bΛ' t : Fin k → ℤ) i : ℤ) : ℚ) := by
          congr 1
          simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] using h1
        push_cast at hcast
        rw [hcast]
        refine Finset.sum_congr rfl fun t _ => by simp only [BΛ, Matrix.of_apply]; ring
      rw [← hi, hw_eq i, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun t _ => by simp only [BΛ, Matrix.of_apply]
    choose c hc using hcol
    refine ⟨Matrix.of fun t j => c j t, ?_⟩
    have hmul_eq : R * BΛ = BΛ * (Matrix.of fun t j => c j t).map (Int.castRingHom ℚ) := by
      ext i j
      rw [hc j i, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ => by simp
    calc (Matrix.of fun t j => c j t).map (Int.castRingHom ℚ)
      _ = 1 * (Matrix.of fun t j => c j t).map (Int.castRingHom ℚ) := by simp
      _ = (BΛ⁻¹ * BΛ) * (Matrix.of fun t j => c j t).map (Int.castRingHom ℚ) := by rw [hBΛ_inv]
      _ = BΛ⁻¹ * (BΛ * (Matrix.of fun t j => c j t).map (Int.castRingHom ℚ)) := by rw [Matrix.mul_assoc]
      _ = BΛ⁻¹ * (R * BΛ) := by rw [← hmul_eq]
      _ = BΛ⁻¹ * R * BΛ := by rw [Matrix.mul_assoc]
  -- Step 4: invariant lattice `Γ_int ≤ (Fin d → ℤ)` for `M` containing `P (ℤ^k)` and mapped into `ℤ^k` by `Q`.
  let S_XP : Set (Matrix (Fin d) (Fin k) ℚ) := (fun X => X * P) '' Set.range (matrixWord M)
  have hSXP_fin : S_XP.Finite := hfin.image _
  obtain ⟨D₁, hD₁_pos, hD₁⟩ := exists_common_den_matrices S_XP hSXP_fin
  have hD₁_ne : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁_pos.ne'
  let scaleVec₁ : ∀ (Y : Matrix (Fin d) (Fin k) ℚ), Y ∈ S_XP → Fin k → (Fin d → ℤ) :=
    fun Y hY j => fun i => (hD₁ Y hY i j).choose
  have hscaleVec₁ : ∀ (Y : Matrix (Fin d) (Fin k) ℚ) (hY : Y ∈ S_XP) (j : Fin k) (i : Fin d),
      (scaleVec₁ Y hY j i : ℚ) = (D₁ : ℚ) * Y i j :=
    fun Y hY j i => (hD₁ Y hY i j).choose_spec.symm
  let Γ_int : Submodule ℤ (Fin d → ℤ) :=
    Submodule.span ℤ {v : Fin d → ℤ | ∃ Y, ∃ hY : Y ∈ S_XP, ∃ j : Fin k, v = scaleVec₁ Y hY j}
  have hΓ_inv : ∀ (a : A), ∀ v ∈ Γ_int, ∃ w ∈ Γ_int, ∀ i : Fin d,
      (w i : ℚ) = ((M a).mulVec (fun t => (v t : ℚ))) i := by
    intro a v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨Y, hY, j, rfl⟩
      rcases hY with ⟨X, ⟨w₀, rfl⟩, rfl⟩
      have hY' : (M a * (matrixWord M w₀ * P)) ∈ S_XP := by
        refine ⟨matrixWord M (a :: w₀), ⟨a :: w₀, rfl⟩, ?_⟩
        simp only [matrixWord_cons, Matrix.mul_assoc]
      refine ⟨scaleVec₁ (M a * (matrixWord M w₀ * P)) hY' j,
        Submodule.subset_span ⟨_, hY', j, rfl⟩, fun i => ?_⟩
      rw [hscaleVec₁ _ hY' j i, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hscaleVec₁ _ ⟨matrixWord M w₀, ⟨w₀, rfl⟩, rfl⟩ j t]; ring
    | zero =>
      exact ⟨0, Γ_int.zero_mem, fun i => by simp [Matrix.mulVec]⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨wx, hwx, hwx_eq⟩
      rcases ihy with ⟨wy, hwy, hwy_eq⟩
      refine ⟨wx + wy, Γ_int.add_mem hwx hwy, fun i => ?_⟩
      simp only [Pi.add_apply, Int.cast_add, hwx_eq i, hwy_eq i]
      have : (fun t => ((x t : ℚ) + (y t : ℚ))) = (fun t => (x t : ℚ)) + (fun t => (y t : ℚ)) := rfl
      rw [this, Matrix.mulVec_add, Pi.add_apply]
    | smul c x _ ihx =>
      rcases ihx with ⟨wx, hwx, hwx_eq⟩
      refine ⟨c • wx, Γ_int.smul_mem c hwx, fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hwx_eq i]
      have : (fun t => (c : ℚ) * (x t : ℚ)) = (c : ℚ) • (fun t => (x t : ℚ)) := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  -- `Q` maps `(D₁⁻¹ • Γ_int)` into `ℤ^k`!
  have hQ_Γ_int : ∀ v ∈ Γ_int, ∀ i : Fin k, ∃ z : ℤ,
      (Q.mulVec (fun t => (v t : ℚ) / (D₁ : ℚ))) i = (z : ℚ) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨Y, ⟨X, ⟨w₀, rfl⟩, rfl⟩, j, rfl⟩
      intro i
      have hR_mem : Q₀ * matrixWord M w₀ * P₀ ∈ S_ret₀ := Or.inr ⟨w₀, rfl⟩
      obtain ⟨Rℤ, hRℤ⟩ := hRet_int _ hR_mem
      refine ⟨Rℤ i j, ?_⟩
      have hQXP : Q * (matrixWord M w₀ * P) = Rℤ.map (Int.castRingHom ℚ) := by
        rw [hRℤ]
        simp only [P, Q, Matrix.mul_assoc]
      have hvec : (fun t : Fin d => (scaleVec₁ (matrixWord M w₀ * P)
          ⟨matrixWord M w₀, ⟨w₀, rfl⟩, rfl⟩ j t : ℚ) / (D₁ : ℚ)) =
          fun t => (matrixWord M w₀ * P) t j := by
        funext t
        rw [hscaleVec₁ _ ⟨matrixWord M w₀, ⟨w₀, rfl⟩, rfl⟩ j t]
        field_simp [hD₁_ne]
      rw [hvec]
      change (Q * (matrixWord M w₀ * P)) i j = (Rℤ i j : ℚ)
      rw [hQXP]; simp
    | zero =>
      intro i; refine ⟨0, ?_⟩; simp [Matrix.mulVec]
    | add x y _ _ ihx ihy =>
      intro i
      rcases ihx i with ⟨zx, hzx⟩
      rcases ihy i with ⟨zy, hzy⟩
      refine ⟨zx + zy, ?_⟩
      have hsplit : (fun t => (((x + y) t : ℤ) : ℚ) / (D₁ : ℚ)) =
          (fun t => (x t : ℚ) / (D₁ : ℚ)) + (fun t => (y t : ℚ) / (D₁ : ℚ)) := by
        funext t; simp [add_div]
      rw [hsplit, Matrix.mulVec_add, Pi.add_apply, hzx, hzy, Int.cast_add]
    | smul c x _ ihx =>
      intro i
      rcases ihx i with ⟨zx, hzx⟩
      refine ⟨c * zx, ?_⟩
      have hsm : (fun t => (((c • x) t : ℤ) : ℚ) / (D₁ : ℚ)) =
          (c : ℚ) • (fun t => (x t : ℚ) / (D₁ : ℚ)) := by
        funext t; simp [mul_div_assoc]
      rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hzx, Int.cast_mul]
  -- Extract a `ℤ`-basis of `Γ_int` of size `N ≤ d`.
  obtain ⟨N, ⟨bΓ⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin d)) Γ_int
  have hN_le : N ≤ d :=
    card_le_of_int_linIndep _ (bΓ.linearIndependent.map' Γ_int.subtype (Submodule.ker_subtype Γ_int))
  -- Define the scaled basis matrix `BΓ : Matrix (Fin d) (Fin N) ℚ` with columns `D₁⁻¹ • bΓ j`.
  let BΓ : Matrix (Fin d) (Fin N) ℚ := Matrix.of fun i j => ((bΓ j : Fin d → ℤ) i : ℚ) / (D₁ : ℚ)
  -- Express `M a * BΓ = BΓ * Mℤ a`, `P = BΓ * Pℤ`, and `Q * BΓ = Qℤ`.
  have hMℤ_ex : ∀ a : A, ∃ Ma : Matrix (Fin N) (Fin N) ℤ,
      M a * BΓ = BΓ * Ma.map (Int.castRingHom ℚ) := by
    intro a
    have hcol : ∀ j : Fin N, ∃ c : Fin N → ℤ,
        ∀ i : Fin d, (M a * BΓ) i j = ∑ t : Fin N, BΓ i t * (c t : ℚ) := by
      intro j
      obtain ⟨w, hwΓ, hw_eq⟩ := hΓ_inv a (bΓ j : Fin d → ℤ) (bΓ j).2
      refine ⟨fun t => bΓ.repr ⟨w, hwΓ⟩ t, fun i => ?_⟩
      have hrepr := bΓ.sum_repr ⟨w, hwΓ⟩
      have hi : (w i : ℚ) = ∑ t : Fin N, ((bΓ t : Fin d → ℤ) i : ℚ) * (bΓ.repr ⟨w, hwΓ⟩ t : ℚ) := by
        have h1 := congrFun (congrArg Subtype.val hrepr.symm) i
        have hcast : ((w i : ℤ) : ℚ) =
            ((∑ t : Fin N, bΓ.repr ⟨w, hwΓ⟩ t * (bΓ t : Fin d → ℤ) i : ℤ) : ℚ) := by
          congr 1
          simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
            smul_eq_mul] using h1
        push_cast at hcast
        rw [hcast]
        refine Finset.sum_congr rfl fun t _ => by ring
      calc (M a * BΓ) i j = ∑ r : Fin d, M a i r * (((bΓ j : Fin d → ℤ) r : ℚ) / (D₁ : ℚ)) := by
            simp [Matrix.mul_apply, BΓ]
        _ = ((M a).mulVec (fun r => ((bΓ j : Fin d → ℤ) r : ℚ))) i / (D₁ : ℚ) := by
            rw [Matrix.mulVec, dotProduct, Finset.sum_div]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = (w i : ℚ) / (D₁ : ℚ) := by rw [← hw_eq i]
        _ = (∑ t : Fin N, ((bΓ t : Fin d → ℤ) i : ℚ) * (bΓ.repr ⟨w, hwΓ⟩ t : ℚ)) / (D₁ : ℚ) := by rw [hi]
        _ = ∑ t : Fin N, BΓ i t * (bΓ.repr ⟨w, hwΓ⟩ t : ℚ) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => by simp only [BΓ, Matrix.of_apply]; ring
    choose c hc using hcol
    refine ⟨Matrix.of fun t j => c j t, ?_⟩
    ext i j
    rw [hc j i, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => by simp
  choose Mℤ hMℤ using hMℤ_ex
  -- `P = BΓ * Pℤ` (since `1 * P ∈ S_XP`).
  have hP_mem : P ∈ S_XP := ⟨1, ⟨[], by simp [matrixWord]⟩, by simp⟩
  let Pℤ : Matrix (Fin N) (Fin k) ℤ :=
    Matrix.of fun t j => bΓ.repr ⟨scaleVec₁ P hP_mem j, Submodule.subset_span ⟨P, hP_mem, j, rfl⟩⟩ t
  have hPℤ_eq : P = BΓ * Pℤ.map (Int.castRingHom ℚ) := by
    ext i j
    have hrepr := bΓ.sum_repr ⟨scaleVec₁ P hP_mem j, Submodule.subset_span ⟨P, hP_mem, j, rfl⟩⟩
    have hi := congrFun (congrArg Subtype.val hrepr.symm) i
    have hcast : ((scaleVec₁ P hP_mem j i : ℤ) : ℚ) =
        ((∑ t : Fin N, Pℤ t j * (bΓ t : Fin d → ℤ) i : ℤ) : ℚ) := by
      congr 1
      simpa only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, Pℤ, Matrix.of_apply] using hi
    push_cast at hcast
    rw [hscaleVec₁ P hP_mem j i] at hcast
    rw [Matrix.mul_apply]
    have hdiv : P i j = (∑ t : Fin N, (Pℤ t j : ℚ) * ((bΓ t : Fin d → ℤ) i : ℚ)) / (D₁ : ℚ) := by
      rw [← hcast]; field_simp [hD₁_ne]
    rw [hdiv, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => by simp only [BΓ, Matrix.of_apply, Matrix.map_apply, eq_intCast]; ring
  -- `Q * BΓ = Qℤ`.
  let Qℤ : Matrix (Fin k) (Fin N) ℤ :=
    Matrix.of fun i j => (hQ_Γ_int (bΓ j : Fin d → ℤ) (bΓ j).2 i).choose
  have hQℤ_eq : Q * BΓ = Qℤ.map (Int.castRingHom ℚ) := by
    ext i j
    have hspec := (hQ_Γ_int (bΓ j : Fin d → ℤ) (bΓ j).2 i).choose_spec
    simpa only [Qℤ, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, BΓ, eq_intCast] using hspec
  -- Verify `(Qℤ * matrixWord Mℤ w * Pℤ).map (Int.castRingHom ℚ) = Q * matrixWord M w * P` for all `w`.
  have hword_comm : ∀ w : List A,
      matrixWord M w * BΓ = BΓ * (matrixWord Mℤ w).map (Int.castRingHom ℚ) := by
    intro w
    induction w with
    | nil =>
      simp only [matrixWord_nil, Matrix.one_mul]
      rw [Matrix.map_one (Int.castRingHom ℚ) (map_zero _) (map_one _), Matrix.mul_one]
    | cons a w ih =>
      rw [matrixWord_cons, matrixWord_cons, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hMℤ a,
        Matrix.mul_assoc, ← Matrix.map_mul]
  refine ⟨N, hN_le, P, Q, Mℤ, Pℤ, Qℤ, hPQ, hP_rank, hQ_rank, fun w => ?_⟩
  calc (Qℤ * matrixWord Mℤ w * Pℤ).map (Int.castRingHom ℚ)
    _ = Qℤ.map (Int.castRingHom ℚ) *
          ((matrixWord Mℤ w).map (Int.castRingHom ℚ) * Pℤ.map (Int.castRingHom ℚ)) := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    _ = (Q * BΓ) *
          ((matrixWord Mℤ w).map (Int.castRingHom ℚ) * Pℤ.map (Int.castRingHom ℚ)) := by
        rw [← hQℤ_eq]
    _ = Q * ((BΓ * (matrixWord Mℤ w).map (Int.castRingHom ℚ)) * Pℤ.map (Int.castRingHom ℚ)) := by
        simp only [Matrix.mul_assoc]
    _ = Q * ((matrixWord M w * BΓ) * Pℤ.map (Int.castRingHom ℚ)) := by rw [← hword_comm w]
    _ = Q * (matrixWord M w * (BΓ * Pℤ.map (Int.castRingHom ℚ))) := by simp only [Matrix.mul_assoc]
    _ = Q * matrixWord M w * P := by rw [← hPℤ_eq, ← Matrix.mul_assoc]

end IntegralReturnModel

/-! ## Section 2: Stable-Rank Additivity Across an Invariant Flag -/

section FlagStableRank

/-- Stable rank of an endomorphism `f : Module.End K V`: `finrank K (range (f ^ finrank K V))`. -/
noncomputable def stableRankEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) : ℕ :=
  Module.finrank K (LinearMap.range (f ^ Module.finrank K V))

lemma stableRankEnd_le_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    stableRankEnd f ≤ Module.finrank K V :=
  Submodule.finrank_le _

lemma stableRankEnd_le_rank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    stableRankEnd f ≤ Module.finrank K (LinearMap.range f) := by
  unfold stableRankEnd
  cases h : Module.finrank K V with
  | zero =>
    have : Module.finrank K (LinearMap.range (f ^ 0)) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range (f ^ 0))
      omega
    omega
  | succ m =>
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    rw [pow_succ']
    exact ⟨(f ^ m) x, rfl⟩

lemma stableRankEnd_mulVecLin {K : Type*} [Field K] {k : ℕ} (A : Matrix (Fin k) (Fin k) K) :
    stableRankEnd A.mulVecLin = stableRank A := by
  unfold stableRankEnd stableRank
  rw [Module.finrank_fin_fun]
  have hpow : ∀ m, A.mulVecLin ^ m = (A ^ m).mulVecLin := by
    intro m
    induction m with
    | zero => ext x i; simp
    | succ m ih => rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]; rfl
  rw [hpow k]; exact Matrix.finrank_range_mulVecLin (A ^ k)

/-- Characteristic polynomial lowest nonzero coefficient degree for any `f : Module.End K V`. -/
lemma charpoly_coeff_stableRankEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    (∀ j < Module.finrank K V - stableRankEnd f, f.charpoly.coeff j = 0) ∧
    f.charpoly.coeff (Module.finrank K V - stableRankEnd f) ≠ 0 := by
  let b := Module.finBasis K V
  let A : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K := LinearMap.toMatrix b b f
  have hcp : f.charpoly = A.charpoly := (f.charpoly_toMatrix b).symm
  have hsrank : stableRankEnd f = stableRank A := by
    rw [← stableRankEnd_mulVecLin A]
    unfold stableRankEnd
    rw [Module.finrank_fin_fun]
    have hconj : A.mulVecLin = b.equivFun.toLinearMap ∘ₗ f ∘ₗ b.equivFun.symm.toLinearMap := by
      apply LinearMap.ext; intro x; funext i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, A, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
      have hx : b.equivFun.symm x = ∑ j, x j • b j := b.equivFun_symm_apply x
      rw [hx, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => by
        rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hpow : ∀ m : ℕ, A.mulVecLin ^ m =
        b.equivFun.toLinearMap ∘ₗ (f ^ m) ∘ₗ b.equivFun.symm.toLinearMap := by
      intro m
      induction m with
      | zero =>
        apply LinearMap.ext; intro x
        simp only [pow_zero, one_apply_eq_self, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
      | succ m ih =>
        rw [pow_succ', pow_succ', ih, hconj]
        apply LinearMap.ext; intro x
        simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
    rw [hpow]
    let e : LinearMap.range (f ^ Module.finrank K V) ≃ₗ[K]
        LinearMap.range (b.equivFun.toLinearMap ∘ₗ (f ^ Module.finrank K V) ∘ₗ b.equivFun.symm.toLinearMap) :=
      { toFun := fun y => ⟨b.equivFun y.1, by
          rcases y.2 with ⟨z, hz⟩
          refine ⟨b.equivFun z, ?_⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, hz]⟩
        invFun := fun y => ⟨b.equivFun.symm y.1, by
          rcases y.2 with ⟨z, hz⟩
          refine ⟨b.equivFun.symm z, ?_⟩
          have h1 := congrArg b.equivFun.symm hz
          simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using h1⟩
        left_inv := fun y => Subtype.ext (LinearEquiv.symm_apply_apply b.equivFun y.1)
        right_inv := fun y => Subtype.ext (LinearEquiv.apply_symm_apply b.equivFun y.1)
        map_add' := fun a b' => Subtype.ext (map_add _ _ _)
        map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
    exact e.finrank_eq
  rw [hcp, hsrank]
  exact charpoly_coeff_stableRank A

/-- Order of vanishing at `0` of a product of polynomials over a field is the sum of orders. -/
private lemma poly_order_zero_mul {K : Type*} [Field K] {p q : Polynomial K} {a b : ℕ}
    (hp_lo : ∀ j < a, p.coeff j = 0) (hp_nz : p.coeff a ≠ 0)
    (hq_lo : ∀ j < b, q.coeff j = 0) (hq_nz : q.coeff b ≠ 0) :
    (∀ j < a + b, (p * q).coeff j = 0) ∧ (p * q).coeff (a + b) ≠ 0 := by
  constructor
  · intro j hj
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ hrs
    have hadd : r + s = j := Finset.mem_antidiagonal.mp hrs
    by_cases hr : r < a
    · rw [hp_lo r hr, zero_mul]
    · have hs : s < b := by omega
      rw [hq_lo s hs, mul_zero]
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero hp_nz hq_nz
    · rintro ⟨r, s⟩ hrs hne
      have hadd : r + s = a + b := Finset.mem_antidiagonal.mp hrs
      by_cases hr : r < a
      · rw [hp_lo r hr, zero_mul]
      · have hs : s < b := by
          have : r ≠ a := fun h => hne (Prod.ext h (by omega))
          omega
        rw [hq_lo s hs, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

private lemma poly_order_zero_prod {K ι : Type*} [Field K] (s : Finset ι)
    (p : ι → Polynomial K) (a : ι → ℕ)
    (hlo : ∀ i ∈ s, ∀ j < a i, (p i).coeff j = 0)
    (hnz : ∀ i ∈ s, (p i).coeff (a i) ≠ 0) :
    (∀ j < ∑ i ∈ s, a i, (∏ i ∈ s, p i).coeff j = 0) ∧
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, a i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    obtain ⟨h1, h2⟩ := ih (fun t ht => hlo t (Finset.mem_insert_of_mem ht))
      (fun t ht => hnz t (Finset.mem_insert_of_mem ht))
    exact poly_order_zero_mul (hlo i (Finset.mem_insert_self i s))
      (hnz i (Finset.mem_insert_self i s)) h1 h2

/-- Dimensions of the quotients of an `InvariantSimpleFlag` sum to `finrank K V`. -/
lemma finrank_flag_sum {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : ι → Module.End K V} (F : InvariantSimpleFlag T) :
    ∑ i : Fin F.len, Module.finrank K (F.sub i.succ ⧸ (F.sub i.castSucc).comap (F.sub i.succ).subtype) =
      Module.finrank K V := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ F.len),
      ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m),
        Module.finrank K (F.sub i.succ ⧸ (F.sub i.castSucc).comap (F.sub i.succ).subtype) =
      Module.finrank K (F.sub ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : F.sub ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ := F.bot_eq
      rw [h0, finrank_bot]
      apply Finset.sum_eq_zero
      intro i hi
      exact absurd (Finset.mem_filter.mp hi).2 (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      let idx : Fin F.len := ⟨m, hm⟩
      have hfilt : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m + 1) =
          insert idx ((Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m) := by simp [idx]
      rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hm)]
      let L : Submodule K (F.sub idx.succ) := (F.sub idx.castSucc).comap (F.sub idx.succ).subtype
      have hadd := Submodule.finrank_quotient_add_finrank L
      let eL : L ≃ₗ[K] F.sub idx.castSucc :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, (F.mono idx).le y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [eL.finrank_eq] at hadd
      exact hadd
  have htop := hprefix F.len le_rfl
  have hall : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < F.len) = Finset.univ := by
    ext i; simp
  rw [hall] at htop
  have htop_eq : F.sub ⟨F.len, Nat.lt_succ_self F.len⟩ = ⊤ := F.top_eq
  rw [htop_eq, finrank_top] at htop
  exact htop

/-- **Stable-rank additivity across an invariant flag (§5)**:
`stableRankEnd g = ∑ i, stableRankEnd (flagQuotEnd _ g _ _)`. -/
theorem stableRankEnd_flag_sum {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : ι → Module.End K V} (F : InvariantSimpleFlag T)
    (g : Module.End K V) (hg : ∀ i : Fin (F.len + 1), ∀ x ∈ F.sub i, g x ∈ F.sub i) :
    stableRankEnd g =
      ∑ i : Fin F.len, stableRankEnd (flagQuotEnd (F.mono i).le g (hg i.castSucc) (hg i.succ)) := by
  have hprod := charpoly_flag_prod F g hg
  obtain ⟨hg_lo, hg_nz⟩ := charpoly_coeff_stableRankEnd g
  let q := fun i : Fin F.len => flagQuotEnd (F.mono i).le g (hg i.castSucc) (hg i.succ)
  let m := fun i : Fin F.len =>
    Module.finrank K (F.sub i.succ ⧸ (F.sub i.castSucc).comap (F.sub i.succ).subtype)
  let a := fun i : Fin F.len => m i - stableRankEnd (q i)
  obtain ⟨hp_lo, hp_nz⟩ := poly_order_zero_prod Finset.univ (fun i => (q i).charpoly) a
    (fun i _ => (charpoly_coeff_stableRankEnd (q i)).1)
    (fun i _ => (charpoly_coeff_stableRankEnd (q i)).2)
  rw [← hprod] at hp_lo hp_nz
  have hord_eq : Module.finrank K V - stableRankEnd g = ∑ i : Fin F.len, a i := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hg_nz (hp_lo _ hlt)
    · exact hp_nz (hg_lo _ hgt)
  have hsum_m : ∑ i : Fin F.len, m i = Module.finrank K V := finrank_flag_sum F
  have hle_each : ∀ i : Fin F.len, stableRankEnd (q i) ≤ m i := fun i => stableRankEnd_le_finrank (q i)
  have hsum_split : (∑ i : Fin F.len, a i) + (∑ i : Fin F.len, stableRankEnd (q i)) =
      Module.finrank K V := by
    rw [← Finset.sum_add_distrib, ← hsum_m]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hle_each i; dsimp [a]; omega
  have hle_g : stableRankEnd g ≤ Module.finrank K V := stableRankEnd_le_finrank g
  change stableRankEnd g = ∑ i : Fin F.len, stableRankEnd (q i)
  omega

end FlagStableRank

/-! ## Section 3: Elementary Short-Sandwich Bound `O(b + L)` (§5) -/

section ElementaryBound

/-- **One-step elementary rank drop**:
If `h` has rank `k > minRank M`, there is a word `h'` with `(matrixWord M h').rank < k`
and `h'.length ≤ 2 * h.length + d ^ 2`. -/
lemma exists_one_step_rank_drop {A : Type*} {d k : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range (matrixWord M)).Finite)
    (h : List A) (hrank : (matrixWord M h).rank = k)
    (hgt : minRank M < k) :
    ∃ h' : List A, (matrixWord M h').rank < k ∧ h'.length ≤ 2 * h.length + d ^ 2 := by
  obtain ⟨P', Q', hPQ'⟩ := exists_rank_factorization_rect (matrixWord M h)
  let eK : Fin (matrixWord M h).rank ≃ Fin k := (Fin.castOrderIso hrank).toEquiv
  let P : Matrix (Fin d) (Fin k) ℚ := Matrix.of fun i j => P' i (eK.symm j)
  let Q : Matrix (Fin k) (Fin d) ℚ := Matrix.of fun i j => Q' (eK.symm i) j
  have hPQ : matrixWord M h = P * Q := by
    rw [hPQ']; ext i j
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply]
    exact (Equiv.sum_comp eK.symm (fun t => P' i t * Q' t j)).symm
  obtain ⟨hP_rank, hQ_rank⟩ := rank_eq_of_factorization_rect hPQ hrank
  obtain ⟨w₀, hw₀⟩ := minRank_mem M
  obtain ⟨ws, hws_rank⟩ := short_returns_attain_rank_le M hfin h P Q hPQ hrank w₀ hw₀.le
  have hex_sing : ∃ v ∈ ws, (returnMat M P Q v.1).rank < k := by
    by_contra hall
    push Not at hall
    have hunit : ∀ v ∈ ws, IsUnit (returnMat M P Q v.1) := by
      intro v hv
      have hge := hall v hv
      have hle : (returnMat M P Q v.1).rank ≤ k := by
        rw [← Matrix.finrank_range_mulVecLin]
        simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (returnMat M P Q v.1).mulVecLin
      have heq : (returnMat M P Q v.1).rank = k := le_antisymm hle hge
      have hsurj : LinearMap.range (returnMat M P Q v.1).mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin]; exact heq)
      have hbij : Function.Bijective (returnMat M P Q v.1).mulVecLin :=
        ⟨LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hsurj),
         LinearMap.range_eq_top.mp hsurj⟩
      have hdet : IsUnit (returnMat M P Q v.1).det := by
        rw [← Matrix.det_mulVecLin]
        exact LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).mpr hbij)
      exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    have hprod_unit_gen : ∀ l : List {v : List A // v.length ≤ d ^ 2},
        (∀ v ∈ l, IsUnit (returnMat M P Q v.1)) →
        IsUnit (l.map fun v => returnMat M P Q v.1).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons v vs ih =>
        intro hl
        rw [List.map_cons, List.prod_cons]
        exact (hl v (List.mem_cons_self ..)).mul
          (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have hprod_unit := hprod_unit_gen ws hunit
    have hprod_rank : (ws.map fun v => returnMat M P Q v.1).prod.rank = k := by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hprod_unit
      have hinj : Function.Injective (ws.map fun v => returnMat M P Q v.1).prod.mulVecLin := by
        intro x y hxy
        have h1 := congrArg (ws.map fun v => returnMat M P Q v.1).prod⁻¹.mulVec hxy
        change (ws.map fun v => returnMat M P Q v.1).prod⁻¹ *ᵥ
            ((ws.map fun v => returnMat M P Q v.1).prod *ᵥ x) =
            (ws.map fun v => returnMat M P Q v.1).prod⁻¹ *ᵥ
            ((ws.map fun v => returnMat M P Q v.1).prod *ᵥ y) at h1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
          Matrix.one_mulVec, Matrix.one_mulVec] at h1
        exact h1
      rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hws_rank' : (ws.map fun v => returnMat M P Q v.1).prod.rank ≤ minRank M := hws_rank
    omega
  rcases hex_sing with ⟨v, _, hv_lt⟩
  let h' : List A := h ++ v.1 ++ h
  refine ⟨h', ?_, ?_⟩
  · have hmat : matrixWord M h' = P * returnMat M P Q v.1 * Q := by
      simp only [h', matrixWord_append, hPQ, returnMat, Matrix.mul_assoc]
    rw [hmat, rank_sandwich_eq hP_rank hQ_rank]
    exact hv_lt
  · simp only [h', List.length_append]
    have := v.2; omega

/-- **Elementary ordinary-minimum bound (§5)**:
For every finite rational matrix action `M : A → M_d(ℚ)` (`d ≥ 1`) with `s = minRank M`
and `b = d - s ≥ 1`, `Real.log (1 + shortestMinRankLen M) ≤ 4 * (b + logDim d)`. -/
theorem elementary_ordinary_minRank_bound {A : Type*} {d : ℕ} (hd : 1 ≤ d)
    (M : A → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range (matrixWord M)).Finite)
    (hlt : minRank M < d) :
    Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
      4 * (((d - minRank M : ℕ) : ℝ) + logDim d) := by
  have hstep : ∀ t : ℕ, t ≤ d - minRank M →
      ∃ h : List A, (matrixWord M h).rank ≤ d - t ∧ h.length ≤ (2 ^ t - 1) * d ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[], ?_, by simp⟩
      simp [matrixWord_nil, Matrix.rank_one, Fintype.card_fin]
    | succ t ih =>
      intro ht
      obtain ⟨h, hrank_le, hlen_le⟩ := ih (by omega)
      by_cases halready : (matrixWord M h).rank ≤ d - (t + 1)
      · refine ⟨h, halready, hlen_le.trans ?_⟩
        apply Nat.mul_le_mul_right
        have : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)
        omega
      · have hgt : minRank M < (matrixWord M h).rank := by omega
        obtain ⟨h', hrank_lt, hlen'⟩ := exists_one_step_rank_drop M hfin h rfl hgt
        refine ⟨h', by omega, ?_⟩
        have hpow_ge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
        calc h'.length ≤ 2 * h.length + d ^ 2 := hlen'
          _ ≤ 2 * ((2 ^ t - 1) * d ^ 2) + d ^ 2 := by omega
          _ = (2 * (2 ^ t - 1) + 1) * d ^ 2 := by ring
          _ = (2 ^ (t + 1) - 1) * d ^ 2 := by
              congr 1; rw [pow_succ']; omega
  let b := d - minRank M
  obtain ⟨h, hrank_le, hlen_le⟩ := hstep b le_rfl
  have hrank_eq : (matrixWord M h).rank = minRank M :=
    le_antisymm (by omega) (minRank_le M h)
  have hℓ : shortestMinRankLen M ≤ h.length := shortestMinRankLen_le hrank_eq
  have hlen_bound : (1 : ℝ) + (shortestMinRankLen M : ℝ) ≤ (2 : ℝ) ^ b * ((2 * d : ℕ) : ℝ) ^ 2 := by
    have hnat : 1 + shortestMinRankLen M ≤ 2 ^ b * (2 * d) ^ 2 := by
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      have h2b : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
      calc 1 + shortestMinRankLen M ≤ 1 + (2 ^ b - 1) * d ^ 2 := by omega
        _ ≤ 2 ^ b * d ^ 2 := by
            have : (2 ^ b - 1) * d ^ 2 + d ^ 2 = 2 ^ b * d ^ 2 := by
              rw [← add_one_mul, Nat.sub_add_cancel h2b]
            omega
        _ ≤ 2 ^ b * (2 * d) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
    exact_mod_cast hnat
  have hlog : Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
      (b : ℝ) * Real.log 2 + 2 * logDim d := by
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) ^ 2 := by positivity
    calc Real.log (1 + (shortestMinRankLen M : ℝ))
      _ ≤ Real.log ((2 : ℝ) ^ b * ((2 * d : ℕ) : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hlen_bound
      _ = Real.log ((2 : ℝ) ^ b) + Real.log (((2 * d : ℕ) : ℝ) ^ 2) :=
          Real.log_mul h2b_pos.ne' h2d_pos.ne'
      _ = (b : ℝ) * Real.log 2 + 2 * Real.log ((2 * d : ℕ) : ℝ) := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
      _ = (b : ℝ) * Real.log 2 + 2 * logDim d := by
          unfold logDim; push_cast; ring
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hL_nn : (0 : ℝ) ≤ logDim d := (logDim_pos hd).le
  nlinarith

end ElementaryBound

end ShorterSubexpMortality

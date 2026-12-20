module

public import ShorterSubexpMortality.Defs
public import ShorterSubexpMortality.BinaryInterpolation
public import ShorterSubexpMortality.DifferenceBound
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
# Mod-2 Stable Rank, Binary Composition Series, and Squarefree Monomial Lift (§§4–5)

Algebraic engine shared by Theorem 1 (§4) and Theorem 3 (§5):

1. **Fitting's lemma and `stableRank` via `charpoly`**:
   For any `k × k` matrix `A` over a field `K`, `A.charpoly` is divisible by `X^(k - stableRank A)`
   and its `(k - stableRank A)`-th coefficient is nonzero (`= ± det (A|_{im A^k})`).
2. **Mod-2 preservation of `stableRank`**:
   For an integer matrix `A : Matrix (Fin k) (Fin k) ℤ` with finite power orbit (so nonzero
   complex eigenvalues are roots of unity), the `(k - stableRank A)`-th coefficient of
   `A.charpoly` is `± 1`, hence remains nonzero modulo `2`. Therefore
   `stableRank (A.map (Int.cast : ℤ → ZMod 2)) = stableRank (A.map (Int.cast : ℤ → ℚ))`.
3. **Binary composition series over `ZMod 2`**:
   Existence of an invariant flag `0 = W_0 < W_1 < ⋯ < W_t = ⊤` with simple quotients
   `V_i = W_{i+1} / W_i`, together with additivity of `stableRank` across the flag.
4. **Squarefree monomial linear representation over `ZMod 2`**:
   For `M̄ : A → Matrix (Fin N) (Fin N) (ZMod 2)` and degree bound `b`, any degree-`≤ b`
   squarefree polynomial test `p(L(M̄_w))` on a linear readout `L` of the ambient reduced matrix
   is a linear functional of the `(≤ (N² + 1)^b)`-dimensional squarefree monomial state, so by
   `orbit_span_stabilizes`, if any word passes `p`, some word of length `≤ (N² + 1)^b` passes `p`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators Matrix
open RystsovSubexponentialMortality

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Fitting Decomposition and `stableRank` via Characteristic Polynomial -/

section FittingCharpoly

/-- Rank stabilization: for `f : Module.End K V` on a `k`-dimensional space,
`range (f ^ (k + 1)) = range (f ^ k)` and `ker (f ^ (k + 1)) = ker (f ^ k)`. -/
lemma range_pow_stabilizes {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    LinearMap.range (f ^ (Module.finrank K V + 1)) = LinearMap.range (f ^ Module.finrank K V) := by
  let n := Module.finrank K V
  let R : ℕ → Submodule K V := fun m => LinearMap.range (f ^ m)
  have hanti : ∀ m, R (m + 1) ≤ R m := by
    rintro m _ ⟨x, rfl⟩
    exact ⟨f x, by rw [pow_succ]; rfl⟩
  have hstep : ∀ m, R (m + 1) = R m → R (m + 2) = R (m + 1) := by
    intro m hm
    apply le_antisymm (hanti (m + 1))
    rintro _ ⟨x, rfl⟩
    have hmap : ∀ j, R (j + 1) = Submodule.map f (R j) := by
      intro j
      ext y
      simp only [R, LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨(f ^ j) z, ⟨z, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
    rw [hmap (m + 1), hm, ← hmap m]
    exact ⟨x, rfl⟩
  have hprop : ∀ m, R (m + 1) = R m → ∀ k ≥ m, R (k + 1) = R k := by
    intro m hm k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero => simpa using hm
    | succ t ih =>
      have hih : R (m + t + 1) = R (m + t) := ih (Nat.le_add_right m t)
      have h1 : R (m + t + 2) = R (m + t + 1) := hstep (m + t) hih
      simpa only [Nat.add_assoc] using h1
  by_contra hne
  have hstrict : ∀ m ≤ n, R (m + 1) < R m := by
    intro m hm
    refine lt_of_le_of_ne (hanti m) fun heq => hne (hprop m heq n hm)
  have hdrop : ∀ m ≤ n + 1, Module.finrank K (R m) + m ≤ n := by
    intro m
    induction m with
    | zero =>
      intro _
      have hR0 : R 0 = ⊤ := by
        ext x
        exact ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
      rw [hR0, finrank_top, add_zero]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hlt : Module.finrank K (R (m + 1)) < Module.finrank K (R m) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict m (by omega))
      omega
  have := hdrop (n + 1) le_rfl
  omega

/-- Fitting decomposition: `range (f ^ n)` and `ker (f ^ n)` are complementary `f`-invariant
subspaces of `V` (`n = finrank K V`), with `f` bijective on `range (f ^ n)` and nilpotent on `ker (f ^ n)`. -/
theorem fitting_decomposition {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) :
    IsCompl (LinearMap.range (f ^ Module.finrank K V)) (LinearMap.ker (f ^ Module.finrank K V)) ∧
    (∀ x ∈ LinearMap.range (f ^ Module.finrank K V), f x ∈ LinearMap.range (f ^ Module.finrank K V)) ∧
    (∀ x ∈ LinearMap.ker (f ^ Module.finrank K V), f x ∈ LinearMap.ker (f ^ Module.finrank K V)) := by
  let n := Module.finrank K V
  let I := LinearMap.range (f ^ n)
  let N := LinearMap.ker (f ^ n)
  have hstab : LinearMap.range (f ^ (n + 1)) = I := range_pow_stabilizes f
  have hstab_all : ∀ t, LinearMap.range (f ^ (n + t)) = I := by
    intro t
    induction t with
    | zero => simp [I]
    | succ t ih =>
      have hmap : ∀ j, LinearMap.range (f ^ (j + 1)) = Submodule.map f (LinearMap.range (f ^ j)) := by
        intro j
        ext y
        simp only [LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
        constructor
        · rintro ⟨z, rfl⟩; exact ⟨(f ^ j) z, ⟨z, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩
      rw [show n + (t + 1) = (n + t) + 1 by omega, hmap, ih, ← hmap n, hstab]
  have hI_inv : ∀ x ∈ I, f x ∈ I := by
    rintro _ ⟨z, rfl⟩
    rw [← hstab]
    exact ⟨z, by rw [pow_succ']; rfl⟩
  have hN_inv : ∀ x ∈ N, f x ∈ N := by
    intro x hx
    change (f ^ n) (f x) = 0
    have hcomm : (f ^ n) (f x) = f ((f ^ n) x) := by
      have : f ^ n * f = f * f ^ n := by rw [← pow_succ, ← pow_succ']
      exact LinearMap.congr_fun this x
    rw [hcomm, hx, map_zero]
  have hdisj : Disjoint I N := by
    rw [Submodule.disjoint_def]
    intro x hxI hxN
    let g : I →ₗ[K] I :=
      { toFun := fun y => ⟨(f ^ n) y.1, by
          rcases y.2 with ⟨z, hz⟩
          rw [← hz, ← hstab_all n]
          exact ⟨z, by rw [pow_add]; rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
    have hsurj : Function.Surjective g := by
      intro ⟨y, hy⟩
      rw [← hstab_all n] at hy
      rcases hy with ⟨z, rfl⟩
      refine ⟨⟨(f ^ n) z, ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
      change (f ^ n) ((f ^ n) z) = (f ^ (n + n)) z
      rw [pow_add]; rfl
    have hinj : Function.Injective g := LinearMap.injective_iff_surjective.mpr hsurj
    have hg0 : g ⟨x, hxI⟩ = 0 := Subtype.ext hxN
    have hx0 : (⟨x, hxI⟩ : I) = 0 := hinj (by rw [hg0, map_zero])
    exact congrArg Subtype.val hx0
  have hcompl : IsCompl I N := by
    refine ⟨hdisj, ?_⟩
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq I N
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
    have h2 : Module.finrank K I + Module.finrank K N = Module.finrank K V :=
      LinearMap.finrank_range_add_finrank_ker (f ^ n)
    omega
  exact ⟨hcompl, hI_inv, hN_inv⟩

/-- Block-triangular characteristic polynomial factorization for ANY `g`-invariant subspace `L ≤ W`:
`g.charpoly = (g.restrict hL).charpoly * (Submodule.mapQ L L g hL').charpoly`. -/
theorem charpoly_eq_mul_quotient {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (g : Module.End K W) (L : Submodule K W)
    (hL : ∀ x ∈ L, g x ∈ L) :
    g.charpoly =
      (LinearMap.restrict g hL).charpoly *
      (Submodule.mapQ L L g (fun x hx => hL x hx)).charpoly := by
  classical
  let dL := Module.finrank K L
  let dQ := Module.finrank K (W ⧸ L)
  let gL : Module.End K L := LinearMap.restrict g hL
  let gQ : Module.End K (W ⧸ L) := Submodule.mapQ L L g (fun x hx => hL x hx)
  let bL : Module.Basis (Fin dL) K L := (Module.finBasis K L).reindex (Fin.castOrderIso rfl).toEquiv
  let bQ : Module.Basis (Fin dQ) K (W ⧸ L) :=
    (Module.finBasis K (W ⧸ L)).reindex (Fin.castOrderIso rfl).toEquiv
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  let eQ : M ≃ₗ[K] (W ⧸ L) := (Submodule.quotientEquivOfIsCompl L M hLM).symm
  let bM : Module.Basis (Fin dQ) K M := bQ.map eQ.symm
  let eW : (L × M) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl L M hLM
  let bW : Module.Basis (Fin dL ⊕ Fin dQ) K W := (bL.prod bM).map eW
  rw [← g.charpoly_toMatrix bW]
  let A := LinearMap.toMatrix bW bW g
  let blk : Fin dL ⊕ Fin dQ → Fin 2 := fun idx => match idx with | Sum.inl _ => 0 | Sum.inr _ => 1
  have htri : A.BlockTriangular blk := by
    intro i j hji
    cases i with
    | inl i' =>
      cases j with
      | inl j' => exact absurd hji (lt_irrefl _)
      | inr j' => simp [blk] at hji
    | inr i' =>
      cases j with
      | inl j' =>
        simp only [A, LinearMap.toMatrix_apply]
        have hb : bW (Sum.inl j') = (bL j' : W) := by simp [bW, eW]
        have hmem : g (bW (Sum.inl j')) ∈ L := by rw [hb]; exact hL _ (bL j').2
        have h1 : eW (⟨g (bW (Sum.inl j')), hmem⟩, (0 : M)) = g (bW (Sum.inl j')) := by simp [eW]
        rw [← h1]; simp [bW]
      | inr j' => exact absurd hji (lt_irrefl _)
  have hcp := htri.charpoly_eq
  have hblk0 : (A.toSquareBlock blk 0).charpoly = gL.charpoly := by
    rw [← gL.charpoly_toMatrix bL]
    let e0 : {x : Fin dL ⊕ Fin dQ // blk x = 0} ≃ Fin dL :=
      { toFun := fun x => match x with | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => absurd h (by simp [blk])
        invFun := fun i => ⟨Sum.inl i, rfl⟩
        left_inv := fun x => by
          rcases x with ⟨i | j, h⟩
          · rfl
          · exact absurd h (by simp [blk])
        right_inv := fun i => rfl }
    rw [← Matrix.charpoly_reindex e0]
    congr 1; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
      A, LinearMap.toMatrix_apply]
    change (bW.repr (g (bW (Sum.inl j)))) (Sum.inl i) = (bL.repr (gL (bL j))) i
    have h1 : eW (gL (bL j), (0 : M)) = g (bW (Sum.inl j)) := by simp [eW, bW, gL]
    rw [← h1]; simp [bW]
  have hblk1 : (A.toSquareBlock blk 1).charpoly = gQ.charpoly := by
    rw [← gQ.charpoly_toMatrix bQ]
    let e1 : {x : Fin dL ⊕ Fin dQ // blk x = 1} ≃ Fin dQ :=
      { toFun := fun x => match x with | ⟨Sum.inr i, _⟩ => i | ⟨Sum.inl _, h⟩ => absurd h (by simp [blk])
        invFun := fun i => ⟨Sum.inr i, rfl⟩
        left_inv := fun x => by
          rcases x with ⟨i | j, h⟩
          · exact absurd h (by simp [blk])
          · rfl
        right_inv := fun i => rfl }
    rw [← Matrix.charpoly_reindex e1]
    congr 1; ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
      A, LinearMap.toMatrix_apply]
    change (bW.repr (g (bW (Sum.inr j)))) (Sum.inr i) = (bQ.repr (gQ (bQ j))) i
    have hproj : L.mkQ (g (bM j : W)) = gQ (bQ j) := by
      have hbM : L.mkQ (bM j : W) = bQ j := by change eQ (bM j) = bQ j; simp [bM]
      rw [← hbM]; rfl
    have hdecomp := eW.apply_symm_apply (g (bM j : W))
    have hq : eQ (eW.symm (g (bM j : W))).2 = gQ (bQ j) := by
      rw [← hproj]
      conv_rhs => rw [← hdecomp]
      change L.mkQ ((eW.symm (g (bM j : W))).2 : W) =
        L.mkQ (((eW.symm (g (bM j : W))).1 : W) + ((eW.symm (g (bM j : W))).2 : W))
      rw [map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero L).mpr (eW.symm (g (bM j : W))).1.2, zero_add]
    have h2 : (eW.symm (g (bM j : W))).2 = eQ.symm (gQ (bQ j)) := by rw [← hq]; simp
    have h3 : (bW.repr (g (bW (Sum.inr j)))) (Sum.inr i) = (bM.repr (eW.symm (g (bM j : W))).2) i := by
      simp [bW, eW]
    rw [h3, h2]; simp [bM]
  by_cases hdL0 : dL = 0
  · have hL_cp : gL.charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic gL)
        (by rw [LinearMap.charpoly_natDegree]; exact hdL0)
    by_cases hdQ0 : dQ = 0
    · have hQ_cp : gQ.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic gQ)
          (by rw [LinearMap.charpoly_natDegree]; exact hdQ0)
      have hA_cp : A.charpoly = 1 := by
        have hW0 : Module.finrank K W = 0 := by
          have := Submodule.finrank_quotient_add_finrank L; omega
        rw [g.charpoly_toMatrix bW]
        exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic g)
          (by rw [LinearMap.charpoly_natDegree, hW0])
      rw [hA_cp, hL_cp, hQ_cp, one_mul]
    · have himg : Finset.image blk Finset.univ = {1} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i | j, rfl⟩
          · exact absurd i.2 (by omega)
          · rfl
        · rintro rfl; exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero hdQ0⟩, rfl⟩
      rw [hcp, himg, Finset.prod_singleton, hblk1, hL_cp, one_mul]
  · by_cases hdQ0 : dQ = 0
    · have hQ_cp : gQ.charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic gQ)
          (by rw [LinearMap.charpoly_natDegree]; exact hdQ0)
      have himg : Finset.image blk Finset.univ = {0} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i | j, rfl⟩
          · rfl
          · exact absurd j.2 (by omega)
        · rintro rfl; exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hdL0⟩, rfl⟩
      rw [hcp, himg, Finset.prod_singleton, hblk0, hQ_cp, mul_one]
    · have himg : Finset.image blk Finset.univ = {0, 1} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i | j, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero hdL0⟩, rfl⟩
          · exact ⟨Sum.inr ⟨0, Nat.pos_of_ne_zero hdQ0⟩, rfl⟩
      rw [hcp, himg, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), hblk0, hblk1]

/-- Characteristic polynomial of a nilpotent endomorphism `f` (`f ^ m = 0`) is `X ^ (finrank K V)`. -/
lemma charpoly_of_nilpotent.{u, v} {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V) {m : ℕ} (hm : f ^ m = 0) :
    f.charpoly = Polynomial.X ^ Module.finrank K V := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n → ∀ (g : Module.End K W), g ^ m = 0 → g.charpoly = Polynomial.X ^ n by
    exact h (Module.finrank K V) rfl f hm
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hn g _
    have hdeg : g.charpoly.natDegree = 0 := by rw [LinearMap.charpoly_natDegree, hn]
    have hmon : g.charpoly.Monic := LinearMap.charpoly_monic g
    rw [pow_zero]
    exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  | succ n ih =>
    intro W _ _ _ hn g hg
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hn]; omega)
    have hker_ne : LinearMap.ker g ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective g := LinearMap.ker_eq_bot.mp hbot
      have hinjm : ∀ k : ℕ, Function.Injective (g ^ k) := by
        intro k
        induction k with
        | zero => exact Function.injective_id
        | succ k ihk =>
          intro a b hab
          rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hab
          exact ihk (hinj hab)
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      have h0 : (g ^ m) x = (g ^ m) 0 := by rw [hg]; simp
      exact hx (hinjm m h0)
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let L : Submodule K W := Submodule.span K {v}
    have hL_inv : ∀ x ∈ L, g x ∈ L := by
      intro x hx
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, hv_ker, smul_zero]
      exact Submodule.zero_mem L
    let gL : Module.End K L := LinearMap.restrict g hL_inv
    let gQ : Module.End K (W ⧸ L) := Submodule.mapQ L L g (fun x hx => hL_inv x hx)
    have hgQ_nil : gQ ^ m = 0 := by
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        have hpow : ∀ k (y : W), (gQ ^ k) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((g ^ k) y) := by
          intro k
          induction k with
          | zero => intro y; rfl
          | succ k ihk =>
            intro y
            rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk y]
            rfl
        change (gQ ^ m) (Submodule.Quotient.mk x) = 0
        rw [hpow m x, hg]
        simp
    have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hv_ne
    have hQ_dim : Module.finrank K (W ⧸ L) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      omega
    have hL_char : gL.charpoly = Polynomial.X := by
      have hgL0 : gL = 0 := by
        ext ⟨x, hx⟩
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        change g (c • v) = 0
        rw [map_smul, hv_ker, smul_zero]
      rw [hgL0, LinearMap.charpoly_zero, hL_dim, pow_one]
    have hQ_char : gQ.charpoly = Polynomial.X ^ n := ih hQ_dim gQ hgQ_nil
    rw [charpoly_eq_mul_quotient g L hL_inv]
    change gL.charpoly * gQ.charpoly = Polynomial.X ^ (n + 1)
    rw [hL_char, hQ_char, pow_succ']

/-- **Characteristic polynomial characterization of `stableRank` over any field `K`**:
For `A : Matrix (Fin k) (Fin k) K`, let `z = k - stableRank A`. Then
1. `∀ j < z, A.charpoly.coeff j = 0`, and
2. `A.charpoly.coeff z ≠ 0`. -/
theorem charpoly_coeff_stableRank {K : Type*} [Field K] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) K) :
    (∀ j < k - stableRank A, A.charpoly.coeff j = 0) ∧
    A.charpoly.coeff (k - stableRank A) ≠ 0 := by
  let f : Module.End K (Fin k → K) := A.mulVecLin
  have hcp_eq : A.charpoly = f.charpoly := (Matrix.charpoly_mulVecLin A).symm
  rw [hcp_eq]
  have hdim : Module.finrank K (Fin k → K) = k := Module.finrank_fin_fun K
  obtain ⟨hcompl, hI_inv, hN_inv⟩ := fitting_decomposition f
  let I := LinearMap.range (f ^ Module.finrank K (Fin k → K))
  let N := LinearMap.ker (f ^ Module.finrank K (Fin k → K))
  have hdim_I : Module.finrank K I = stableRank A := by
    change Module.finrank K (LinearMap.range (f ^ Module.finrank K (Fin k → K))) = (A ^ k).rank
    rw [hdim]
    have hpow : ∀ m, f ^ m = (A ^ m).mulVecLin := by
      intro m
      induction m with
      | zero => ext x i; simp [f]
      | succ m ih =>
        rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]
        rfl
    rw [hpow k]; exact Matrix.finrank_range_mulVecLin (A ^ k)
  have hdim_N : Module.finrank K N = k - stableRank A := by
    have hadd : Module.finrank K I + Module.finrank K N = Module.finrank K (Fin k → K) :=
      LinearMap.finrank_range_add_finrank_ker (f ^ Module.finrank K (Fin k → K))
    rw [hdim, hdim_I] at hadd
    omega
  rw [charpoly_eq_mul_quotient f N hN_inv]
  let fN : Module.End K N := LinearMap.restrict f hN_inv
  let fQ : Module.End K ((Fin k → K) ⧸ N) := Submodule.mapQ N N f (fun x hx => hN_inv x hx)
  have hfN_nil : fN ^ Module.finrank K (Fin k → K) = 0 := by
    ext ⟨x, hx⟩
    have hpow : ∀ m (y : N), ((fN ^ m) y : Fin k → K) = (f ^ m) y.1 := by
      intro m
      induction m with
      | zero => intro y; rfl
      | succ m ihm =>
        intro y
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact congrArg f (ihm y)
    have h0 : ((fN ^ Module.finrank K (Fin k → K)) ⟨x, hx⟩ : Fin k → K) = 0 := by
      rw [hpow]; exact hx
    exact congrFun h0 _
  have hfN_cp : fN.charpoly = Polynomial.X ^ (k - stableRank A) := by
    rw [charpoly_of_nilpotent fN hfN_nil, hdim_N]
  have hfQ_inj : Function.Injective fQ := by
    let eI : I ≃ₗ[K] ((Fin k → K) ⧸ N) := (Submodule.quotientEquivOfIsCompl N I hcompl.symm).symm
    intro x y hxy
    have h0 : fQ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨⟨z, hzI⟩, hz_eq⟩ := eI.surjective (x - y)
    rw [← hz_eq] at h0
    have hfzN : f z ∈ N := by
      have : Submodule.Quotient.mk (f z) = (0 : (Fin k → K) ⧸ N) := h0
      exact (Submodule.Quotient.mk_eq_zero N).mp this
    have hfzI : f z ∈ I := hI_inv z hzI
    have hfz0 : f z = 0 := Submodule.disjoint_def.mp hcompl.disjoint (f z) hfzI hfzN
    have hzN : z ∈ N := by
      change (f ^ Module.finrank K (Fin k → K)) z = 0
      cases hnk : Module.finrank K (Fin k → K) with
      | zero =>
        have hsub : Subsingleton (Fin k → K) := Module.finrank_zero_iff.mp hnk
        exact Subsingleton.elim _ _
      | succ m =>
        rw [pow_succ, mul_apply_eq_comp, hfz0, map_zero]
    have hz0 : z = 0 := Submodule.disjoint_def.mp hcompl.disjoint z hzI hzN
    have hxy0 : x - y = 0 := by
      rw [← hz_eq]
      have h1 : (⟨z, hzI⟩ : I) = 0 := Subtype.ext hz0
      rw [h1, map_zero]
    exact sub_eq_zero.mp hxy0
  have hfQ_c0 : fQ.charpoly.coeff 0 ≠ 0 := by
    have hdet_ne : LinearMap.det fQ ≠ 0 := by
      have hbij : Function.Bijective fQ := ⟨hfQ_inj, LinearMap.injective_iff_surjective.mp hfQ_inj⟩
      exact (LinearMap.isUnit_det fQ ((Module.End.isUnit_iff fQ).mpr hbij)).ne_zero
    have hcoeff0 : fQ.charpoly.coeff 0 = (-1 : K) ^ Module.finrank K ((Fin k → K) ⧸ N) * LinearMap.det fQ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub,
        ← neg_one_smul K fQ, LinearMap.det_smul]
    rw [hcoeff0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet_ne
  change (∀ j < k - stableRank A, (fN.charpoly * fQ.charpoly).coeff j = 0) ∧
    (fN.charpoly * fQ.charpoly).coeff (k - stableRank A) ≠ 0
  rw [hfN_cp]
  constructor
  · intro j hj
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (not_le_of_gt hj)
  · rw [Polynomial.coeff_X_pow_mul']
    simp [hfQ_c0]

/-- **Mod-2 preservation of `stableRank` (§§4–5)**:
If `A : Matrix (Fin k) (Fin k) ℤ` has finite power orbit, then
`stableRank (A.map (Int.cast : ℤ → ZMod 2)) = stableRank (A.map (Int.cast : ℤ → ℚ))`. -/
theorem stableRank_mod_two_eq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ)
    (hfin : (Set.range fun n : ℕ => A ^ n).Finite) :
    stableRank (A.map (Int.castRingHom (ZMod 2))) =
      stableRank (A.map (Int.castRingHom ℚ)) := by
  let Aℚ := A.map (Int.castRingHom ℚ)
  let Aℂ := A.map (Int.castRingHom ℂ)
  let A₂ := A.map (Int.castRingHom (ZMod 2))
  have hsrank_C : stableRank Aℂ = stableRank Aℚ := by
    unfold stableRank
    have hpow : Aℂ ^ k = (Aℚ ^ k).map (algebraMap ℚ ℂ) := by
      have hgen : ∀ m, Aℂ ^ m = (Aℚ ^ m).map (algebraMap ℚ ℂ) := by
        intro m
        induction m with
        | zero => simp [Aℂ, Aℚ, Matrix.map_one]
        | succ m ih =>
          rw [pow_succ, pow_succ, ih, Matrix.map_mul]
          congr 1
      exact hgen k
    rw [hpow, rank_map_field]
  let z := k - stableRank Aℚ
  have hz_le : z ≤ k := Nat.sub_le k _
  obtain ⟨hQ_lo, hQ_nz⟩ := charpoly_coeff_stableRank Aℚ
  have hZ_lo : ∀ j < z, A.charpoly.coeff j = 0 := by
    intro j hj
    have h0 := hQ_lo j hj
    have hmap : Aℚ.charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
      Matrix.charpoly_map A (Int.castRingHom ℚ)
    rw [hmap, Polynomial.coeff_map] at h0
    exact Int.cast_eq_zero.mp h0
  have hZ_c_abs : |A.charpoly.coeff z| = 1 := by
    obtain ⟨U, T, hU, hU', hT_eq, hT_tri⟩ := exists_unitary_upperTriangular Aℂ
    have hAℂ_fin : (Set.range fun n : ℕ => Aℂ ^ n).Finite := by
      have hpow : ∀ n, Aℂ ^ n = (A ^ n).map (Int.castRingHom ℂ) := by
        intro n
        induction n with
        | zero => simp [Aℂ, Matrix.map_one]
        | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
      have hsub : (Set.range fun n : ℕ => Aℂ ^ n) ⊆
          (fun X => X.map (Int.castRingHom ℂ)) '' Set.range (fun n : ℕ => A ^ n) := by
        rintro _ ⟨n, rfl⟩; exact ⟨A ^ n, ⟨n, rfl⟩, (hpow n).symm⟩
      exact (hfin.image _).subset hsub
    have hT_cp : T.charpoly = Aℂ.charpoly := by
      rw [hT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    have hdiag_eig : ∀ i : Fin k, T i i = 0 ∨ ‖T i i‖ = 1 := by
      intro i
      apply eigenvalue_zero_or_norm_one_of_finite_powers Aℂ hAℂ_fin (T i i)
      rw [← hT_cp, Polynomial.IsRoot.def, Matrix.eval_charpoly]
      let M := Matrix.diagonal (fun _ : Fin k => T i i) - T
      have hM_tri : M.BlockTriangular id := by
        intro r c hcr
        have hne : r ≠ c := ne_of_gt hcr
        have hT0 : T r c = 0 := hT_tri hcr
        simp [M, hne, hT0]
      change M.det = 0
      rw [Matrix.det_of_isUpperTriangular hM_tri]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M])
    have hT_prod : T.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (T i i)) := by
      unfold Matrix.charpoly
      have hcm_tri : (Matrix.charmatrix T).BlockTriangular id := by
        intro r c hcr
        have hne : r ≠ c := ne_of_gt hcr
        have hT0 : T r c = 0 := hT_tri hcr
        simp [Matrix.charmatrix, hne, hT0]
      rw [Matrix.det_of_isUpperTriangular hcm_tri]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.charmatrix]
    let Zset : Finset (Fin k) := Finset.univ.filter fun i => T i i = 0
    let NZset : Finset (Fin k) := Finset.univ.filter fun i => T i i ≠ 0
    have hsplit_prod : T.charpoly =
        Polynomial.X ^ Zset.card * ∏ i ∈ NZset, (Polynomial.X - Polynomial.C (T i i)) := by
      rw [hT_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => T i i = 0)]
      congr 1
      trans ∏ _i ∈ Zset, (Polynomial.X : Polynomial ℂ)
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      · simp
    let Q := ∏ i ∈ NZset, (Polynomial.X - Polynomial.C (T i i))
    have hQ0 : Q.coeff 0 = ∏ i ∈ NZset, (-T i i) := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hQ0_norm : ‖Q.coeff 0‖ = 1 := by
      rw [hQ0, norm_prod]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [norm_neg]
      have hne : T i i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact (hdiag_eig i).resolve_left hne
    have hQ0_ne : Q.coeff 0 ≠ 0 := fun h => by rw [h, norm_zero] at hQ0_norm; norm_num at hQ0_norm
    obtain ⟨hC_lo, hC_nz⟩ := charpoly_coeff_stableRank Aℂ
    rw [hsrank_C] at hC_lo hC_nz
    have hZ_eq_z : Zset.card = z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := hC_lo Zset.card hlt
        rw [← hT_cp, hsplit_prod, Polynomial.coeff_X_pow_mul'] at h0
        simp [Q, hQ0_ne] at h0
      · rw [← hT_cp, hsplit_prod, Polynomial.coeff_X_pow_mul',
          ite_eq_right (not_le_of_gt hgt)] at hC_nz
        exact hC_nz rfl
    have hcz_eq : (A.charpoly.coeff z : ℂ) = Q.coeff 0 := by
      have h1 : Aℂ.charpoly.coeff z = (A.charpoly.coeff z : ℂ) := by
        have hmap : Aℂ.charpoly = A.charpoly.map (Int.castRingHom ℂ) :=
          Matrix.charpoly_map A (Int.castRingHom ℂ)
        rw [hmap, Polynomial.coeff_map]; rfl
      rw [← h1, ← hT_cp, hsplit_prod, hZ_eq_z, Polynomial.coeff_X_pow_mul']
      simp [Q]
    have hnorm1 : ‖(A.charpoly.coeff z : ℂ)‖ = 1 := by rw [hcz_eq, hQ0_norm]
    rw [Complex.norm_intCast] at hnorm1
    have hcast : ((|A.charpoly.coeff z| : ℤ) : ℝ) = (1 : ℝ) := by
      simpa [Int.cast_abs] using hnorm1
    exact_mod_cast hcast
  have h2_lo : ∀ j < z, A₂.charpoly.coeff j = 0 := by
    intro j hj
    have hmap : A₂.charpoly = A.charpoly.map (Int.castRingHom (ZMod 2)) :=
      Matrix.charpoly_map A (Int.castRingHom (ZMod 2))
    rw [hmap, Polynomial.coeff_map, hZ_lo j hj, map_zero]
  have h2_nz : A₂.charpoly.coeff z ≠ 0 := by
    have hmap : A₂.charpoly = A.charpoly.map (Int.castRingHom (ZMod 2)) :=
      Matrix.charpoly_map A (Int.castRingHom (ZMod 2))
    rw [hmap, Polynomial.coeff_map]
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hZ_c_abs with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  obtain ⟨hA2_lo, hA2_nz⟩ := charpoly_coeff_stableRank A₂
  have hz2_eq : k - stableRank A₂ = z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hA2_nz (h2_lo _ hlt)
    · exact h2_nz (hA2_lo _ hgt)
  have hle1 : stableRank Aℚ ≤ k := by
    unfold stableRank
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (Aℚ ^ k).mulVecLin
  have hle2 : stableRank A₂ ≤ k := by
    unfold stableRank
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le (A₂ ^ k).mulVecLin
  change stableRank A₂ = stableRank Aℚ
  omega

end FittingCharpoly

/-! ## Section 2: Binary Composition Series and Stable-Rank Additivity -/

section CompositionSeries

/-- A `T`-invariant flag `W : Fin (t + 1) → Submodule K V` with `W 0 = ⊥`, `W t = ⊤`,
strictly increasing, and each quotient `W (i + 1) / W i` simple under `T`. -/
structure InvariantSimpleFlag {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → Module.End K V) where
  len : ℕ
  sub : Fin (len + 1) → Submodule K V
  bot_eq : sub 0 = ⊥
  top_eq : sub (Fin.last len) = ⊤
  mono : ∀ i : Fin len, sub i.castSucc < sub i.succ
  inv : ∀ (i : Fin (len + 1)) (a : ι), ∀ x ∈ sub i, T a x ∈ sub i
  simple : ∀ (i : Fin len) (U : Submodule K V),
    sub i.castSucc ≤ U → U ≤ sub i.succ →
    (∀ a : ι, ∀ x ∈ U, T a x ∈ U) →
    U = sub i.castSucc ∨ U = sub i.succ

/-- Every finite-dimensional representation over a field has a composition series. -/
theorem exists_invariantSimpleFlag.{u, v, w} {K : Type u} {V : Type v} {ι : Type w}
    [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : ι → Module.End K V) :
    Nonempty (InvariantSimpleFlag T) := by
  classical
  suffices h : ∀ (n : ℕ) {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = n → ∀ (S : ι → Module.End K W), Nonempty (InvariantSimpleFlag S) by
    exact h (Module.finrank K V) rfl T
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn S
    by_cases hn0 : n = 0
    · have htop : (⊤ : Submodule K W) = ⊥ := by
        rw [← Submodule.finrank_eq_zero, finrank_top]; omega
      exact ⟨{
        len := 0
        sub := fun _ => ⊥
        bot_eq := rfl
        top_eq := htop.symm
        mono := fun i => Fin.elim0 i
        inv := fun _ _ _ hx => by
          rw [Submodule.mem_bot] at hx
          rw [hx, map_zero]
          exact Submodule.zero_mem _
        simple := fun i => Fin.elim0 i
      }⟩
    let Cand : Set ℕ := {d : ℕ | 0 < d ∧ ∃ U : Submodule K W,
      (∀ a : ι, ∀ x ∈ U, S a x ∈ U) ∧ Module.finrank K U = d}
    have hCand_ne : Cand.Nonempty := ⟨n, Nat.pos_of_ne_zero hn0, ⊤, fun _ _ _ => trivial, by
      rw [finrank_top]; exact hn⟩
    obtain ⟨hd0_pos, U₀, hU₀_inv, hU₀_dim⟩ := Nat.sInf_mem hCand_ne
    have hU₀_min : ∀ U : Submodule K W, U ≤ U₀ → (∀ a : ι, ∀ x ∈ U, S a x ∈ U) →
        U = ⊥ ∨ U = U₀ := by
      intro U hle hU_inv
      by_cases hbot : U = ⊥
      · exact Or.inl hbot
      · right
        have hpos : 0 < Module.finrank K U :=
          Nat.pos_of_ne_zero (fun h => hbot (Submodule.finrank_eq_zero.mp h))
        have hge : sInf Cand ≤ Module.finrank K U := Nat.sInf_le ⟨hpos, U, hU_inv, rfl⟩
        exact Submodule.eq_of_le_of_finrank_le hle (hU₀_dim ▸ hge)
    let SQ : ι → Module.End K (W ⧸ U₀) := fun a => Submodule.mapQ U₀ U₀ (S a) (fun x hx => hU₀_inv a x hx)
    have hQ_dim : Module.finrank K (W ⧸ U₀) < n := by
      have hadd := Submodule.finrank_quotient_add_finrank U₀
      omega
    obtain ⟨FQ⟩ := ih (Module.finrank K (W ⧸ U₀)) hQ_dim rfl SQ
    let sub' : Fin (FQ.len + 1 + 1) → Submodule K W :=
      Fin.cases ⊥ (fun i => Submodule.comap U₀.mkQ (FQ.sub i))
    refine ⟨{
      len := FQ.len + 1
      sub := sub'
      bot_eq := rfl
      top_eq := by
        change Submodule.comap U₀.mkQ (FQ.sub (Fin.last FQ.len)) = ⊤
        rw [FQ.top_eq, Submodule.comap_top]
      mono := fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · change (⊥ : Submodule K W) < Submodule.comap U₀.mkQ (FQ.sub 0)
          rw [FQ.bot_eq, Submodule.comap_bot, Submodule.ker_mkQ]
          exact bot_lt_iff_ne_bot.mpr fun h => by
            rw [h, finrank_bot] at hU₀_dim; omega
        · change Submodule.comap U₀.mkQ (FQ.sub j.castSucc) < Submodule.comap U₀.mkQ (FQ.sub j.succ)
          exact Submodule.comap_strictMono_of_surjective U₀.mkQ_surjective (FQ.mono j)
      inv := fun i a x hx => by
        revert hx
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hx
          change x ∈ (⊥ : Submodule K W) at hx
          change S a x ∈ (⊥ : Submodule K W)
          rw [Submodule.mem_bot] at hx
          rw [hx, map_zero]
          exact Submodule.zero_mem _
        · intro hx
          change U₀.mkQ (S a x) ∈ FQ.sub j
          exact FQ.inv j a (U₀.mkQ x) hx
      simple := fun i U hlo hhi hU_inv => by
        revert hlo hhi
        refine Fin.cases ?_ (fun j => ?_) i
        · intro _ hhi
          change U ≤ Submodule.comap U₀.mkQ (FQ.sub 0) at hhi
          rw [FQ.bot_eq, Submodule.comap_bot, Submodule.ker_mkQ] at hhi
          rcases hU₀_min U hhi hU_inv with hbot | heq
          · exact Or.inl hbot
          · right
            rw [heq]
            change U₀ = Submodule.comap U₀.mkQ (FQ.sub 0)
            rw [FQ.bot_eq, Submodule.comap_bot, Submodule.ker_mkQ]
        · intro hlo hhi
          change Submodule.comap U₀.mkQ (FQ.sub j.castSucc) ≤ U at hlo
          change U ≤ Submodule.comap U₀.mkQ (FQ.sub j.succ) at hhi
          let UQ := Submodule.map U₀.mkQ U
          have hU₀_le_U : U₀ ≤ U := by
            have h1 : U₀ ≤ Submodule.comap U₀.mkQ (FQ.sub j.castSucc) := fun x hx => by
              change U₀.mkQ x ∈ FQ.sub j.castSucc
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U₀).mpr hx]
              exact Submodule.zero_mem _
            exact h1.trans hlo
          have hUQ_lo : FQ.sub j.castSucc ≤ UQ := by
            intro y hy
            obtain ⟨x, rfl⟩ := U₀.mkQ_surjective y
            exact ⟨x, hlo hy, rfl⟩
          have hUQ_hi : UQ ≤ FQ.sub j.succ := by
            rintro _ ⟨x, hxU, rfl⟩
            exact hhi hxU
          have hUQ_inv : ∀ a : ι, ∀ y ∈ UQ, SQ a y ∈ UQ := by
            rintro a _ ⟨x, hxU, rfl⟩
            exact ⟨S a x, hU_inv a x hxU, rfl⟩
          have hcomap_map : Submodule.comap U₀.mkQ UQ = U := by
            rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hU₀_le_U]
          rcases FQ.simple j UQ hUQ_lo hUQ_hi hUQ_inv with h1 | h2
          · left; rw [← hcomap_map, h1]; rfl
          · right; rw [← hcomap_map, h2]; rfl
    }⟩

/-- Induced endomorphism on the `i`-th quotient `W (i + 1) / W i` of an invariant flag. -/
def flagQuotEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W₁ W₂ : Submodule K V} (_hle : W₁ ≤ W₂)
    (g : Module.End K V) (h1 : ∀ x ∈ W₁, g x ∈ W₁) (h2 : ∀ x ∈ W₂, g x ∈ W₂) :
    Module.End K (W₂ ⧸ W₁.comap W₂.subtype) :=
  Submodule.mapQ (W₁.comap W₂.subtype) (W₁.comap W₂.subtype) (LinearMap.restrict g h2)
    (fun x hx => h1 x.1 hx)

/-- Characteristic polynomial of `g` factors as the product of the characteristic polynomials
on the quotients of any `g`-invariant flag. -/
theorem charpoly_flag_prod {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : ι → Module.End K V} (F : InvariantSimpleFlag T)
    (g : Module.End K V) (hg : ∀ i : Fin (F.len + 1), ∀ x ∈ F.sub i, g x ∈ F.sub i) :
    g.charpoly = ∏ i : Fin F.len,
      (flagQuotEnd (F.mono i).le g (hg i.castSucc) (hg i.succ)).charpoly := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ F.len),
      (LinearMap.restrict g (hg ⟨m, Nat.lt_succ_of_le hm⟩)).charpoly =
        ∏ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m),
          (flagQuotEnd (F.mono i).le g (hg i.castSucc) (hg i.succ)).charpoly := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : F.sub ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ := F.bot_eq
      have hdim0 : Module.finrank K (F.sub ⟨0, Nat.lt_succ_of_le hm⟩) = 0 := by
        rw [h0, finrank_bot]
      have hcp1 : (LinearMap.restrict g (hg ⟨0, Nat.lt_succ_of_le hm⟩)).charpoly = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
          (by rw [LinearMap.charpoly_natDegree, hdim0])
      rw [hcp1]
      symm
      apply Finset.prod_eq_one
      intro i hi
      exact absurd (Finset.mem_filter.mp hi).2 (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      let idx : Fin F.len := ⟨m, hm⟩
      let W₁ := F.sub idx.castSucc
      let W₂ := F.sub idx.succ
      let L : Submodule K W₂ := W₁.comap W₂.subtype
      let g₂ : Module.End K W₂ := LinearMap.restrict g (hg idx.succ)
      have hL_inv : ∀ x ∈ L, g₂ x ∈ L := fun x hx => hg idx.castSucc x.1 hx
      have hfac := charpoly_eq_mul_quotient g₂ L hL_inv
      let eL : L ≃ₗ[K] W₁ :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, (F.mono idx).le y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hconj : LinearMap.restrict g₂ hL_inv =
          eL.symm.toLinearMap ∘ₗ LinearMap.restrict g (hg idx.castSucc) ∘ₗ eL.toLinearMap := by
        ext ⟨⟨x, hx2⟩, hx1⟩; rfl
      have hcpL : (LinearMap.restrict g₂ hL_inv).charpoly =
          (LinearMap.restrict g (hg idx.castSucc)).charpoly := by
        rw [hconj]
        exact eL.symm.charpoly_conj (LinearMap.restrict g (hg idx.castSucc))
      have hfilt : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m + 1) =
          insert idx ((Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < m) := by
        simp [idx]
      rw [hfilt, Finset.prod_insert hnotmem, mul_comm]
      change g₂.charpoly = _
      rw [hfac, hcpL, ih (Nat.le_of_lt hm)]
      rfl
  have htop := hprefix F.len le_rfl
  have hfilt_all : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < F.len) = Finset.univ := by
    ext i; simp
  rw [hfilt_all] at htop
  let eTop : F.sub (Fin.last F.len) ≃ₗ[K] V :=
    LinearEquiv.ofTop (F.sub (Fin.last F.len)) F.top_eq
  have hconj_top : LinearMap.restrict g (hg (Fin.last F.len)) =
      eTop.symm.toLinearMap ∘ₗ g ∘ₗ eTop.toLinearMap := by
    ext ⟨x, hx⟩; rfl
  have hcp_top : (LinearMap.restrict g (hg (Fin.last F.len))).charpoly = g.charpoly := by
    rw [hconj_top]
    exact eTop.symm.charpoly_conj g
  rw [← hcp_top]
  exact htop

end CompositionSeries

/-! ## Section 3: Squarefree Monomial Linear Representation over `ZMod 2` -/

section SquarefreeLinearRep

/-- Vector space of squarefree monomials of degree `≤ b` in `N²` binary matrix entries. -/
abbrev SqfreeIndex (N b : ℕ) :=
  {I : Finset (Fin N × Fin N) // I.card ≤ b}

/-- Evaluation map `Φ(X)(I) = ∏_{(r, c) ∈ I} X r c` on `Matrix (Fin N) (Fin N) (ZMod 2)`. -/
def sqfreeMatEval {N b : ℕ} (X : Matrix (Fin N) (Fin N) (ZMod 2)) : SqfreeIndex N b → ZMod 2 :=
  fun I => ∏ p ∈ I.1, X p.1 p.2

lemma finrank_sqfreeState_le (N b : ℕ) :
    Module.finrank (ZMod 2) (SqfreeIndex N b → ZMod 2) ≤ (N ^ 2 + 1) ^ b := by
  rw [Module.finrank_pi, Fintype.card_subtype]
  let e : Fin N × Fin N ≃ Fin (N ^ 2) :=
    finProdFinEquiv.trans (Fin.castOrderIso (by ring : N * N = N ^ 2)).toEquiv
  have hcard : ((Finset.univ : Finset (Finset (Fin N × Fin N))).filter fun I => I.card ≤ b).card =
      ((Finset.univ : Finset (Finset (Fin (N ^ 2)))).filter fun J => J.card ≤ b).card := by
    refine Finset.card_bij (fun I _ => I.map e.toEmbedding) ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hI ⊢
      exact hI
    · intro I₁ _ I₂ _ h
      exact Finset.map_injective e.toEmbedding h
    · intro J hJ
      refine ⟨J.map e.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hJ ⊢
        exact hJ
      · ext x; simp
  rw [hcard]
  exact card_powerset_le_deg (N ^ 2) b

/-- In `ZMod 2`, multiplying entries over any function `f : I → α` collapses duplicates onto `I.image f`. -/
private lemma prod_zmod2_eq_prod_image {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (f : ι → α) (g : α → ZMod 2) :
    ∏ p ∈ I, g (f p) = ∏ q ∈ I.image f, g q := by
  classical
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.image_insert]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]
      rw [← Finset.mul_prod_erase (s.image f) g hmem, ← mul_assoc, hsq (g (f a))]
    · rw [Finset.prod_insert hmem]

/-- Left multiplication by `A : Matrix (Fin N) (Fin N) (ZMod 2)` induces a `ZMod 2`-linear
endomorphism `sqfreeLeftAction b A` on `SqfreeIndex N b → ZMod 2` satisfying
`sqfreeLeftAction b A (sqfreeMatEval X) = sqfreeMatEval (A * X)`. -/
def sqfreeLeftAction {N : ℕ} (b : ℕ) (A : Matrix (Fin N) (Fin N) (ZMod 2)) :
    Module.End (ZMod 2) (SqfreeIndex N b → ZMod 2) where
  toFun v I :=
    ∑ f : {p // p ∈ I.1} → Fin N,
      (∏ p : {p // p ∈ I.1}, A p.1.1 (f p)) *
      v ⟨Finset.univ.image (fun p : {p // p ∈ I.1} => (f p, p.1.2)),
        (Finset.card_image_le).trans (by simpa [Fintype.card_coe] using I.2)⟩
  map_add' u v := by
    funext I
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext I
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring

theorem sqfreeLeftAction_eval {N b : ℕ} (A X : Matrix (Fin N) (Fin N) (ZMod 2)) :
    sqfreeLeftAction b A (sqfreeMatEval X) = sqfreeMatEval (A * X) := by
  funext I
  dsimp only [sqfreeLeftAction, LinearMap.coe_mk, AddHom.coe_mk, sqfreeMatEval]
  -- Expand `∏ p ∈ I.1, (A * X) p.1 p.2 = ∏ p : I.1, ∑ t : Fin N, A p.1 t * X t p.2`.
  have hprod_eq : (∏ p ∈ I.1, (A * X) p.1 p.2) =
      ∏ p : {p // p ∈ I.1}, ∑ t : Fin N, A p.1.1 t * X t p.1.2 := by
    rw [← Finset.prod_coe_sort I.1 (fun p => (A * X) p.1 p.2)]
    rfl
  rw [hprod_eq, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact (prod_zmod2_eq_prod_image Finset.univ (fun p : {p // p ∈ I.1} => (f p, p.1.2))
    (fun q => X q.1 q.2)).symm

/-- Every squarefree polynomial of degree `≤ b` applied to a `ZMod 2`-linear readout
`L : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)` is a linear functional of
`sqfreeMatEval X`. -/
theorem exists_linear_functional_of_sqfreePoly {N m b : ℕ}
    (L : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (c : Finset (Fin m) → ZMod 2) (hc : ∀ J, c J ≠ 0 → J.card ≤ b) :
    ∃ Λ : (SqfreeIndex N b → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ X : Matrix (Fin N) (Fin N) (ZMod 2),
        Λ (sqfreeMatEval X) = ∑ J : Finset (Fin m), c J * sqfreeEval J (L X) := by
  classical
  -- Express each coordinate `(L X) j` as `∑ q : Fin N × Fin N, α j q * X q.1 q.2`.
  let Emat (q : Fin N × Fin N) : Matrix (Fin N) (Fin N) (ZMod 2) :=
    Matrix.of fun r s => if (r, s) = q then 1 else 0
  let α (j : Fin m) (q : Fin N × Fin N) : ZMod 2 := L (Emat q) j
  have hL_expand : ∀ (X : Matrix (Fin N) (Fin N) (ZMod 2)) (j : Fin m),
      L X j = ∑ q : Fin N × Fin N, α j q * X q.1 q.2 := by
    intro X j
    have hX : X = ∑ q : Fin N × Fin N, X q.1 q.2 • Emat q := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Emat, Matrix.of_apply]
      rw [Finset.sum_eq_single (r, s)]
      · simp
      · intro q _ hq; simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ (r, s)) h
    conv_lhs => rw [hX]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- For each `J` with `J.card ≤ b`, define the linear functional for `sqfreeEval J (L X)`.
  let monomLin (J : Finset (Fin m)) (hJ : J.card ≤ b) : (SqfreeIndex N b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v =>
        ∑ g : {j // j ∈ J} → Fin N × Fin N,
          (∏ j : {j // j ∈ J}, α j.1 (g j)) *
          v ⟨Finset.univ.image g, (Finset.card_image_le).trans (by simpa [Fintype.card_coe] using hJ)⟩
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring }
  have hmonom_eval : ∀ (J : Finset (Fin m)) (hJ : J.card ≤ b) (X : Matrix (Fin N) (Fin N) (ZMod 2)),
      monomLin J hJ (sqfreeMatEval X) = sqfreeEval J (L X) := by
    intro J hJ X
    dsimp only [monomLin, LinearMap.coe_mk, AddHom.coe_mk, sqfreeEval, sqfreeMatEval]
    have hprod : (∏ j ∈ J, L X j) = ∏ j : {j // j ∈ J}, ∑ q : Fin N × Fin N, α j.1 q * X q.1 q.2 := by
      rw [← Finset.prod_coe_sort J (fun j => L X j)]
      refine Finset.prod_congr rfl fun j _ => hL_expand X j.1
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact (prod_zmod2_eq_prod_image Finset.univ g (fun q => X q.1 q.2)).symm
  let Λ : (SqfreeIndex N b → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ∑ J : Finset (Fin m), if hJ : J.card ≤ b then c J • monomLin J hJ else 0
  refine ⟨Λ, fun X => ?_⟩
  simp only [Λ, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J.card ≤ b
  · rw [dite_eq_left hJ, LinearMap.smul_apply, smul_eq_mul, hmonom_eval J hJ X]
  · rw [dite_eq_right hJ]
    have hc0 : c J = 0 := by
      by_contra hne; exact hJ (hc J hne)
    simp [hc0]

/-- **Short passing word for a binary polynomial test**:
If a degree-`≤ b` squarefree polynomial `p` on a `ZMod 2`-linear readout `L` of `matrixWord M̄`
evaluates to `1` on some word `w_min`, then it evaluates to `1` on some word `u` of length
`u.length ≤ (N ^ 2 + 1) ^ b`. -/
theorem exists_short_word_passing_sqfreePoly {A : Type*} {N m b : ℕ}
    (Mbar : A → Matrix (Fin N) (Fin N) (ZMod 2))
    (L : Matrix (Fin N) (Fin N) (ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (c : Finset (Fin m) → ZMod 2) (hc : ∀ J, c J ≠ 0 → J.card ≤ b)
    (w_min : List A)
    (hpass : (∑ J : Finset (Fin m), c J * sqfreeEval J (L (matrixWord Mbar w_min))) = 1) :
    ∃ u : List A, u.length ≤ (N ^ 2 + 1) ^ b ∧
      (∑ J : Finset (Fin m), c J * sqfreeEval J (L (matrixWord Mbar u))) = 1 := by
  obtain ⟨Λ, hΛ⟩ := exists_linear_functional_of_sqfreePoly L c hc
  let act : A → Module.End (ZMod 2) (SqfreeIndex N b → ZMod 2) := fun a => sqfreeLeftAction b (Mbar a)
  have hact_word : ∀ w : List A, (w.map act).prod (sqfreeMatEval 1) = sqfreeMatEval (matrixWord Mbar w) := by
    intro w
    induction w with
    | nil => simp [matrixWord]
    | cons a w ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, matrixWord_cons]
      exact sqfreeLeftAction_eval (Mbar a) (matrixWord Mbar w)
  have hspan := orbit_span_stabilizes act (sqfreeMatEval (b := b) (1 : Matrix (Fin N) (Fin N) (ZMod 2))) w_min
  by_contra hnone
  push Not at hnone
  have hzero_on_short : ∀ u : List A, u.length ≤ Module.finrank (ZMod 2) (SqfreeIndex N b → ZMod 2) →
      Λ ((u.map act).prod (sqfreeMatEval 1)) = 0 := by
    intro u hu
    rw [hact_word u, hΛ (matrixWord Mbar u)]
    have hne1 := hnone u (hu.trans (finrank_sqfreeState_le N b))
    have h2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
    exact h2 _ hne1
  have hzero_wmin : Λ ((w_min.map act).prod (sqfreeMatEval 1)) = 0 := by
    refine Submodule.span_induction (p := fun z _ => Λ z = 0) ?_ (map_zero Λ)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hspan
    rintro _ ⟨u, hu, rfl⟩
    exact hzero_on_short u hu
  rw [hact_word w_min, hΛ (matrixWord Mbar w_min), hpass] at hzero_wmin
  exact one_ne_zero hzero_wmin

end SquarefreeLinearRep

end ShorterSubexpMortality

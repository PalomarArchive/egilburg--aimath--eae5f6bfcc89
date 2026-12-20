module

public import ShorterSubexpMortality.Defs
public import ShorterSubexpMortality.BinaryInterpolation
public import RystsovSubexponentialMortality.JohnEllipsoid
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# Short Returns, John Position, and Small Differences (§2)

Formalizes Section 2 of *Shorter subexponential zero words for finite rational matrix monoids*:

1. Rank factorization `H = P * Q`, return matrices `T(w) = Q * M_w * P`, and the lifted word
   bound `(b + 1) * |H| + b * D` (equation (1)).
2. **Lemma 6 (`lem:short`)** and its §5 ordinary-minimum-rank generalization: returns with
   middle length `≤ d²` generate a monoid attaining the original minimum rank `s` (and in
   particular a mortal monoid when the original action is mortal).
3. Real John position conjugation for any finite return monoid (`‖A‖_F² ≤ k`).
4. Complex unitary Schur triangularization and **Lemma 7 (`lem:difference`)**:
   if `A, B` belong to a finite return monoid in John position, `stableRank A ≥ k - Δ`, and
   `rank (A - B) ≤ Δ`, then `‖A - B‖_F ≤ (2 + √5) * √Δ`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators Matrix ComplexOrder
open RystsovSubexponentialMortality

/-! ## Helpers -/

private lemma dotProduct_conjTranspose_mulVec_local {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (x : Fin n → 𝕜) (y : Fin m → 𝕜) :
    star (A.mulVec x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ.mulVec y) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma toEuclideanLin_mul_apply {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) 𝕜) (x : EuclideanSpace 𝕜 (Fin k)) :
    Matrix.toEuclideanLin (A * B) x = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (x : EuclideanSpace 𝕜 (Fin k)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin k) (Fin k) 𝕜) x = x := by
  ext i
  change ((1 : Matrix (Fin k) (Fin k) 𝕜) *ᵥ x.ofLp) i = x i
  simp

private lemma matrix_rank_eq_zero_iff {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) : M.rank = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by rwa [Matrix.finrank_range_mulVecLin])
    ext i j
    have hmem : M.mulVec (Pi.single j 1) ∈ (⊥ : Submodule K (Fin m → K)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    have h0 : M.mulVec (Pi.single j 1) = 0 := by simpa using hmem
    have hi := congrFun h0 i
    simpa [Matrix.mulVec_single] using hi
  · rintro rfl; simp

/-! ## Section 1: Rank Factorization and Return Monoid Lift (eq. (1)) -/

section ReturnMonoid

variable {K A : Type*} [Field K] {d k : ℕ}

/-- Every `m × n` matrix of rank `r` factors as `P * Q` with `P : m × r` and `Q : r × n`. -/
theorem exists_rank_factorization_rect {m n : ℕ} (H : Matrix (Fin m) (Fin n) K) :
    ∃ (P : Matrix (Fin m) (Fin H.rank) K) (Q : Matrix (Fin H.rank) (Fin n) K),
      H = P * Q := by
  classical
  let R := LinearMap.range H.mulVecLin
  have hdim : Module.finrank K R = H.rank := Matrix.finrank_range_mulVecLin H
  let b : Module.Basis (Fin H.rank) K R :=
    (Module.finBasis K R).reindex (Fin.castOrderIso hdim).toEquiv
  let P : Matrix (Fin m) (Fin H.rank) K := Matrix.of fun i j => (b j : Fin m → K) i
  let Q : Matrix (Fin H.rank) (Fin n) K := Matrix.of fun j l =>
    b.repr ⟨H.mulVec (Pi.single l 1), ⟨Pi.single l 1, rfl⟩⟩ j
  refine ⟨P, Q, ?_⟩
  ext i l
  rw [Matrix.mul_apply]
  have hcol : H.mulVec (Pi.single l 1) =
      ∑ j : Fin H.rank, Q j l • (b j : Fin m → K) := by
    have hsum := b.sum_repr ⟨H.mulVec (Pi.single l 1), ⟨Pi.single l 1, rfl⟩⟩
    have hval := congrArg Subtype.val hsum
    rw [Submodule.coe_sum] at hval
    exact hval.symm
  have hi := congrFun hcol i
  have hsingle : H.mulVec (Pi.single l 1) i = H i l := by
    simp [Matrix.mulVec_single]
  rw [hsingle] at hi
  rw [hi, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [P, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Square specialization of `exists_rank_factorization_rect`. -/
theorem exists_rank_factorization (H : Matrix (Fin d) (Fin d) K) :
    ∃ (P : Matrix (Fin d) (Fin H.rank) K) (Q : Matrix (Fin H.rank) (Fin d) K),
      H = P * Q :=
  exists_rank_factorization_rect H

/-- Left-invertibility of an injective `d × k` matrix (rank `k`). -/
lemma exists_left_inv_of_rank_eq (P : Matrix (Fin d) (Fin k) K) (hP : P.rank = k) :
    ∃ P' : Matrix (Fin k) (Fin d) K, P' * P = 1 := by
  have hker : LinearMap.ker P.mulVecLin = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hr : Module.finrank K (LinearMap.range P.mulVecLin) = k := (Matrix.finrank_range_mulVecLin P).trans hP
    have h0 : Module.finrank K (LinearMap.ker P.mulVecLin) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  obtain ⟨g, hg⟩ := P.mulVecLin.exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  change (LinearMap.toMatrix' g * P).mulVecLin = (1 : Matrix (Fin k) (Fin k) K).mulVecLin
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
  exact hg

/-- Right-invertibility of a surjective `k × d` matrix (rank `k`). -/
lemma exists_right_inv_of_rank_eq (Q : Matrix (Fin k) (Fin d) K) (hQ : Q.rank = k) :
    ∃ Q' : Matrix (Fin d) (Fin k) K, Q * Q' = 1 := by
  have hrange : LinearMap.range Q.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun]; exact hQ)
  obtain ⟨g, hg⟩ := Q.mulVecLin.exists_rightInverse_of_surjective hrange
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  change (Q * LinearMap.toMatrix' g).mulVecLin = (1 : Matrix (Fin k) (Fin k) K).mulVecLin
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, LinearMap.mulVecLin_toMatrix']
  exact hg

lemma rank_eq_of_factorization_rect {m n r : ℕ} {H : Matrix (Fin m) (Fin n) K}
    {P : Matrix (Fin m) (Fin r) K} {Q : Matrix (Fin r) (Fin n) K}
    (hPQ : H = P * Q) (hrank : H.rank = r) :
    P.rank = r ∧ Q.rank = r := by
  constructor
  · have h1 : r ≤ P.rank := by
      calc r = (P * Q).rank := by rw [← hPQ, hrank]
        _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    have h2 : P.rank ≤ r := by
      rw [← Matrix.finrank_range_mulVecLin]
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_le P.mulVecLin
    omega
  · have h1 : r ≤ Q.rank := by
      calc r = (P * Q).rank := by rw [← hPQ, hrank]
        _ ≤ Q.rank := Matrix.rank_mul_le_right P Q
    have h2 : Q.rank ≤ r := by
      rw [← Matrix.finrank_range_mulVecLin]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Q.mulVecLin)
    omega

lemma rank_eq_of_factorization {H : Matrix (Fin d) (Fin d) K}
    {P : Matrix (Fin d) (Fin k) K} {Q : Matrix (Fin k) (Fin d) K}
    (hPQ : H = P * Q) (hrank : H.rank = k) :
    P.rank = k ∧ Q.rank = k :=
  rank_eq_of_factorization_rect hPQ hrank

/-- Matrix rank is preserved by any ring homomorphism between fields. -/
theorem rank_map_field {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    (M.map f).rank = M.rank := by
  obtain ⟨P, Q, hPQ⟩ := exists_rank_factorization_rect M
  obtain ⟨hP, hQ⟩ := rank_eq_of_factorization_rect hPQ rfl
  obtain ⟨P', hP'⟩ := exists_left_inv_of_rank_eq P hP
  obtain ⟨Q', hQ'⟩ := exists_right_inv_of_rank_eq Q hQ
  have hPQ' : M.map f = P.map f * Q.map f := by
    have h1 : M.map f = (P * Q).map f := congrArg (Matrix.map · f) hPQ
    rwa [Matrix.map_mul] at h1
  apply le_antisymm
  · rw [hPQ']
    calc (P.map f * Q.map f).rank ≤ (P.map f).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := by
          have hle := LinearMap.finrank_range_le (P.map f).mulVecLin
          rw [Module.finrank_fin_fun, Matrix.finrank_range_mulVecLin] at hle
          exact hle
  · have h1 : (P'.map f) * (M.map f) * (Q'.map f) = (1 : Matrix (Fin M.rank) (Fin M.rank) L) := by
      calc (P'.map f) * (M.map f) * (Q'.map f)
        _ = (P'.map f) * (P.map f * Q.map f) * (Q'.map f) := by rw [hPQ']
        _ = ((P'.map f) * (P.map f)) * ((Q.map f) * (Q'.map f)) := by simp [Matrix.mul_assoc]
        _ = (P' * P).map f * (Q * Q').map f := by rw [Matrix.map_mul, Matrix.map_mul]
        _ = (1 : Matrix (Fin M.rank) (Fin M.rank) L) := by
            rw [hP', hQ', Matrix.map_one f (map_zero f) (map_one f), Matrix.mul_one]
    calc M.rank = (1 : Matrix (Fin M.rank) (Fin M.rank) L).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = (P'.map f * M.map f * Q'.map f).rank := by rw [h1]
      _ ≤ (P'.map f * M.map f).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (M.map f).rank := Matrix.rank_mul_le_right _ _

lemma rank_sandwich_eq {P : Matrix (Fin d) (Fin k) K} {Q : Matrix (Fin k) (Fin d) K}
    (hP : P.rank = k) (hQ : Q.rank = k) (X : Matrix (Fin k) (Fin k) K) :
    (P * X * Q).rank = X.rank := by
  obtain ⟨P', hP'⟩ := exists_left_inv_of_rank_eq P hP
  obtain ⟨Q', hQ'⟩ := exists_right_inv_of_rank_eq Q hQ
  apply le_antisymm
  · calc (P * X * Q).rank ≤ (P * X).rank := Matrix.rank_mul_le_left _ _
      _ ≤ X.rank := Matrix.rank_mul_le_right _ _
  · have hX : X = P' * (P * X * Q) * Q' := by
      calc X = 1 * X * 1 := by simp
        _ = (P' * P) * X * (Q * Q') := by rw [hP', hQ']
        _ = P' * (P * X * Q) * Q' := by simp [Matrix.mul_assoc]
    calc X.rank = (P' * (P * X * Q) * Q').rank := by rw [← hX]
      _ ≤ (P' * (P * X * Q)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (P * X * Q).rank := Matrix.rank_mul_le_right _ _

/-- Return matrix `T(w) = Q * M_w * P`. -/
def returnMat (M : A → Matrix (Fin d) (Fin d) K)
    (P : Matrix (Fin d) (Fin k) K) (Q : Matrix (Fin k) (Fin d) K) (w : List A) :
    Matrix (Fin k) (Fin k) K :=
  Q * matrixWord M w * P

/-- Lifted original-alphabet word for a sequence of return middle words:
`liftReturnWords h [w₁, …, w_b] = h ++ w₁ ++ h ++ ⋯ ++ w_b ++ h`. -/
def liftReturnWords (h : List A) : List (List A) → List A
  | [] => h
  | w :: ws => h ++ w ++ liftReturnWords h ws

/-- Evaluating `liftReturnWords h ws` produces `P * (∏ returnMat wᵢ) * Q`. -/
theorem matrixWord_liftReturnWords (M : A → Matrix (Fin d) (Fin d) K)
    (h : List A) (P : Matrix (Fin d) (Fin k) K) (Q : Matrix (Fin k) (Fin d) K)
    (hPQ : matrixWord M h = P * Q) (ws : List (List A)) :
    matrixWord M (liftReturnWords h ws) =
      P * (ws.map (returnMat M P Q)).prod * Q := by
  induction ws with
  | nil =>
    simp [liftReturnWords, hPQ]
  | cons w ws ih =>
    simp only [liftReturnWords, matrixWord_append, ih, List.map_cons, List.prod_cons,
      hPQ, returnMat, Matrix.mul_assoc]

/-- **Equation (1)**: A product of `b` returns with middle words of length `≤ D` lifts to
an original-alphabet word of length at most `(b + 1) * |h| + b * D`. -/
theorem length_liftReturnWords_le (h : List A) (ws : List (List A)) {D : ℕ}
    (hD : ∀ w ∈ ws, w.length ≤ D) :
    (liftReturnWords h ws).length ≤ (ws.length + 1) * h.length + ws.length * D := by
  induction ws with
  | nil => simp [liftReturnWords]
  | cons w ws ih =>
    have hw : w.length ≤ D := hD w List.mem_cons_self
    have hws : ∀ u ∈ ws, u.length ≤ D := fun u hu => hD u (List.mem_cons_of_mem w hu)
    have ih' := ih hws
    simp only [liftReturnWords, List.length_append, List.length_cons]
    nlinarith

/-- Rank preservation under lifting return products. -/
theorem rank_matrixWord_liftReturnWords (M : A → Matrix (Fin d) (Fin d) K)
    (h : List A) (P : Matrix (Fin d) (Fin k) K) (Q : Matrix (Fin k) (Fin d) K)
    (hPQ : matrixWord M h = P * Q) (hrank : (matrixWord M h).rank = k)
    (ws : List (List A)) :
    (matrixWord M (liftReturnWords h ws)).rank = ((ws.map (returnMat M P Q)).prod).rank := by
  obtain ⟨hP, hQ⟩ := rank_eq_of_factorization hPQ hrank
  rw [matrixWord_liftReturnWords M h P Q hPQ ws]
  exact rank_sandwich_eq hP hQ _

/-- The return monoid is finite whenever the original matrix monoid is finite. -/
theorem finite_return_monoid_of_finite (M : A → Matrix (Fin d) (Fin d) K)
    (hfin : (Set.range (matrixWord M)).Finite)
    (h : List A) (P : Matrix (Fin d) (Fin k) K) (Q : Matrix (Fin k) (Fin d) K)
    (hPQ : matrixWord M h = P * Q) (hrank : (matrixWord M h).rank = k) :
    (Set.range (matrixWord (returnMat M P Q))).Finite := by
  obtain ⟨hP, hQ⟩ := rank_eq_of_factorization hPQ hrank
  obtain ⟨P', hP'⟩ := exists_left_inv_of_rank_eq P hP
  obtain ⟨Q', hQ'⟩ := exists_right_inv_of_rank_eq Q hQ
  have hsub : Set.range (matrixWord (returnMat M P Q)) ⊆
      (fun X : Matrix (Fin d) (Fin d) K => P' * X * Q') '' Set.range (matrixWord M) := by
    rintro _ ⟨ws, rfl⟩
    refine ⟨matrixWord M (liftReturnWords h ws), ⟨liftReturnWords h ws, rfl⟩, ?_⟩
    rw [matrixWord_liftReturnWords M h P Q hPQ ws]
    calc P' * (P * (ws.map (returnMat M P Q)).prod * Q) * Q'
      _ = (P' * P) * (ws.map (returnMat M P Q)).prod * (Q * Q') := by simp [Matrix.mul_assoc]
      _ = (ws.map (returnMat M P Q)).prod := by rw [hP', hQ']; simp
      _ = matrixWord (returnMat M P Q) ws := rfl
  exact (hfin.image _).subset hsub

end ReturnMonoid

/-! ## Section 2: Short Returns Attain Minimum Rank (`lem:short` and §5 generalization) -/

section ShortReturns

theorem exists_idempotent_power_of_finite {K : Type*} [Field K] {k : ℕ}
    {S : Set (Matrix (Fin k) (Fin k) K)} (hS_fin : S.Finite)
    (hS_mul : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S) {Y : Matrix (Fin k) (Fin k) K} (hY : Y ∈ S) :
    ∃ n : ℕ, 0 < n ∧ Y ^ n ∈ S ∧ (Y ^ n) * (Y ^ n) = Y ^ n := by
  have hpow_mem : ∀ m : ℕ, 0 < m → Y ^ m ∈ S := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using hY
      | succ m =>
        rw [pow_succ]
        exact hS_mul _ (ih (Nat.succ_pos _)) _ hY
  have hnotinj : ¬ Function.Injective (fun m : ℕ => Y ^ (m + 1)) := by
    intro hinj
    have hinf : (Set.range (fun m : ℕ => Y ^ (m + 1))).Infinite :=
      Set.infinite_range_of_injective hinj
    have hsub : Set.range (fun m : ℕ => Y ^ (m + 1)) ⊆ S := by
      rintro _ ⟨m, rfl⟩
      exact hpow_mem (m + 1) (Nat.succ_pos m)
    exact hinf (hS_fin.subset hsub)
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  let p := b - a
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hshift : ∀ t : ℕ, Y ^ (a + 1 + t) = Y ^ (a + 1 + t + p) := by
    intro t
    have hba : a + 1 + p = b + 1 := by omega
    calc Y ^ (a + 1 + t) = Y ^ (a + 1) * Y ^ t := by rw [pow_add]
      _ = Y ^ (b + 1) * Y ^ t := by rw [hab]
      _ = Y ^ (a + 1 + p) * Y ^ t := by rw [hba]
      _ = Y ^ (a + 1 + t + p) := by rw [← pow_add]; congr 1; omega
  have hstep_p : ∀ r t : ℕ, Y ^ (a + 1 + t) = Y ^ (a + 1 + t + r * p) := by
    intro r
    induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      calc Y ^ (a + 1 + t) = Y ^ (a + 1 + t + r * p) := ih t
        _ = Y ^ (a + 1 + (t + r * p) + p) := by
            have := hshift (t + r * p)
            simpa [Nat.add_assoc] using this
        _ = Y ^ (a + 1 + t + (r + 1) * p) := by congr 1; ring
  let n := (a + 1) * p
  have hn_pos : 0 < n := Nat.mul_pos (Nat.succ_pos a) hp
  have hn_ge : a + 1 ≤ n := Nat.le_mul_of_pos_right (a + 1) hp
  refine ⟨n, hn_pos, hpow_mem n hn_pos, ?_⟩
  rw [← pow_add]
  have h1 := hstep_p (a + 1) (n - (a + 1))
  have hlhs : a + 1 + (n - (a + 1)) = n := by omega
  rw [hlhs] at h1
  have hrhs : n + (a + 1) * p = n + n := rfl
  rw [hrhs] at h1
  exact h1.symm

/-- Real subspace of Hermitian `d × d` complex matrices has real dimension at most `d ^ 2`. -/
private def hermSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {H | Hᴴ = H}
  add_mem' := fun {a b} ha hb => by change (a + b)ᴴ = a + b; rw [Matrix.conjTranspose_add, ha, hb]
  zero_mem' := by change (0 : Matrix (Fin d) (Fin d) ℂ)ᴴ = 0; simp
  smul_mem' := fun r {a} ha => by
    change (r • a)ᴴ = r • a
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have hij := congrFun (congrFun ha i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at hij
    rw [hij]

private lemma finrank_hermSubmodule_le (d : ℕ) :
    Module.finrank ℝ (hermSubmodule d) ≤ d ^ 2 := by
  let φ : hermSubmodule d →ₗ[ℝ] (Fin d × Fin d → ℝ) :=
    { toFun := fun H p =>
        if p.1 ≤ p.2 then (H.1 p.1 p.2).re else (H.1 p.2 p.1).im
      map_add' := fun H₁ H₂ => by
        ext ⟨i, j⟩
        by_cases h : i ≤ j <;> simp [h]
      map_smul' := fun c H => by
        ext ⟨i, j⟩
        by_cases h : i ≤ j <;> simp [h] }
  have hinj : Function.Injective φ := by
    intro H₁ H₂ hEq
    apply Subtype.ext
    ext i j
    have hH₁ : H₁.1ᴴ = H₁.1 := H₁.2
    have hH₂ : H₂.1ᴴ = H₂.1 := H₂.2
    apply Complex.ext
    · by_cases h : i ≤ j
      · have := congrFun hEq (i, j)
        simpa [φ, h] using this
      · have hji : j ≤ i := le_of_not_ge h
        have := congrFun hEq (j, i)
        have hre : (H₁.1 j i).re = (H₂.1 j i).re := by simpa [φ, hji] using this
        have h1 : (H₁.1 i j).re = (H₁.1 j i).re := by
          have := congrFun (congrFun hH₁ i) j
          simpa [Matrix.conjTranspose_apply] using congrArg Complex.re this.symm
        have h2 : (H₂.1 i j).re = (H₂.1 j i).re := by
          have := congrFun (congrFun hH₂ i) j
          simpa [Matrix.conjTranspose_apply] using congrArg Complex.re this.symm
        rw [h1, h2, hre]
    · by_cases hlt : i < j
      · have hnot : ¬ j ≤ i := not_le_of_gt hlt
        have := congrFun hEq (j, i)
        simpa [φ, hnot] using this
      · by_cases heq : i = j
        · subst heq
          have h1 : (H₁.1 i i).im = 0 := by
            have := congrFun (congrFun hH₁ i) i
            have him := congrArg Complex.im this
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
            linarith
          have h2 : (H₂.1 i i).im = 0 := by
            have := congrFun (congrFun hH₂ i) i
            have him := congrArg Complex.im this
            simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
            linarith
          rw [h1, h2]
        · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hnot : ¬ i ≤ j := not_le_of_gt hji
          have := congrFun hEq (i, j)
          have him_ji : (H₁.1 j i).im = (H₂.1 j i).im := by simpa [φ, hnot] using this
          have h1 : (H₁.1 i j).im = -(H₁.1 j i).im := by
            have := congrFun (congrFun hH₁ i) j
            simpa [Matrix.conjTranspose_apply] using congrArg Complex.im this.symm
          have h2 : (H₂.1 i j).im = -(H₂.1 j i).im := by
            have := congrFun (congrFun hH₂ i) j
            simpa [Matrix.conjTranspose_apply] using congrArg Complex.im this.symm
          rw [h1, h2, him_ji]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq] using hle

/-- **Lemma 6 (`lem:short`) and §5 minimum-rank generalization (complex version)**:
Let `M : A → Matrix (Fin d) (Fin d) ℂ` generate a finite monoid, let `matrixWord M h = P * Q`
have rank `k`, and suppose some word `w₀` achieves `(matrixWord M w₀).rank ≤ s`.
Then some product of returns `Q * M_v * P` with `|v| ≤ d²` has rank at most `s`. -/
theorem short_returns_attain_rank_le_complex {A : Type*} {d k s : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℂ)
    (hfin : (Set.range (matrixWord M)).Finite)
    (h : List A) (P : Matrix (Fin d) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin d) ℂ)
    (hPQ : matrixWord M h = P * Q) (hrank : (matrixWord M h).rank = k)
    (w₀ : List A) (hw₀ : (matrixWord M w₀).rank ≤ s) :
    ∃ ws : List {v : List A // v.length ≤ d ^ 2},
      (matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat M P Q v.1) ws).rank ≤ s := by
  classical
  let Short := {v : List A // v.length ≤ d ^ 2}
  let K : Short → Matrix (Fin k) (Fin k) ℂ := fun v => returnMat M P Q v.1
  let S_short : Set (Matrix (Fin k) (Fin k) ℂ) := Set.range (matrixWord K)
  let S_full : Set (Matrix (Fin k) (Fin k) ℂ) := Set.range (matrixWord (returnMat M P Q))
  have hS_full_fin : S_full.Finite := finite_return_monoid_of_finite M hfin h P Q hPQ hrank
  have hS_sub : S_short ⊆ S_full := by
    rintro _ ⟨ws, rfl⟩
    refine ⟨ws.map Subtype.val, ?_⟩
    simp only [matrixWord, List.map_map]
    rfl
  have hS_short_fin : S_short.Finite := hS_full_fin.subset hS_sub
  have hS_short_mul : ∀ X ∈ S_short, ∀ Y ∈ S_short, X * Y ∈ S_short := by
    rintro _ ⟨ws₁, rfl⟩ _ ⟨ws₂, rfl⟩
    exact ⟨ws₁ ++ ws₂, matrixWord_append K ws₁ ws₂⟩
  have hS_full_mul : ∀ X ∈ S_full, ∀ Y ∈ S_full, X * Y ∈ S_full := by
    rintro _ ⟨ws₁, rfl⟩ _ ⟨ws₂, rfl⟩
    exact ⟨ws₁ ++ ws₂, matrixWord_append (returnMat M P Q) ws₁ ws₂⟩
  let r := sInf {m : ℕ | ∃ ws : List Short, (matrixWord K ws).rank = m}
  have hr_mem : ∃ ws : List Short, (matrixWord K ws).rank = r :=
    Nat.sInf_mem (s := {m : ℕ | ∃ ws : List Short, (matrixWord K ws).rank = m})
      ⟨(matrixWord K []).rank, [], rfl⟩
  have hr_le : ∀ X ∈ S_short, r ≤ X.rank := by
    rintro _ ⟨ws, rfl⟩
    exact Nat.sInf_le ⟨ws, rfl⟩
  by_cases hrs : r ≤ s
  · rcases hr_mem with ⟨ws, hws⟩
    exact ⟨ws, hws.symm ▸ hrs⟩
  exfalso
  have hs_lt_r : s < r := Nat.lt_of_not_ge hrs
  rcases hr_mem with ⟨ws_min, hws_min⟩
  let Y := matrixWord K ws_min
  have hY_mem : Y ∈ S_short := ⟨ws_min, rfl⟩
  obtain ⟨m, hm_pos, hYm_mem, hYm_idem⟩ :=
    exists_idempotent_power_of_finite hS_short_fin hS_short_mul hY_mem
  let J := Y ^ m
  have hJ_mem : J ∈ S_short := hYm_mem
  have hJ_idem : J * J = J := hYm_idem
  have hJ_rank : J.rank = r := by
    apply le_antisymm
    · cases m with
      | zero => omega
      | succ m' =>
        calc (Y ^ (m' + 1)).rank = (Y * Y ^ m').rank := by rw [pow_succ']
          _ ≤ Y.rank := Matrix.rank_mul_le_left _ _
          _ = r := hws_min
    · exact hr_le J hJ_mem
  let W : Submodule ℂ (Fin k → ℂ) := LinearMap.range J.mulVecLin
  have hW_dim : Module.finrank ℂ W = r := (Matrix.finrank_range_mulVecLin J).trans hJ_rank
  have hJ_on_W : ∀ x ∈ W, J.mulVec x = x := by
    rintro _ ⟨z, rfl⟩
    change J.mulVec (J.mulVec z) = J.mulVec z
    rw [Matrix.mulVec_mulVec, hJ_idem]
  let restrictCorner (X : Matrix (Fin k) (Fin k) ℂ) : W →ₗ[ℂ] W :=
    { toFun := fun x => ⟨(J * X * J).mulVec x.1, by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        exact ⟨(X * J).mulVec x.1, rfl⟩⟩
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  have hcorner_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℂ,
      restrictCorner (X * J * Y) = (restrictCorner X).comp (restrictCorner Y) := by
    intro X Y
    ext ⟨x, hx⟩ i
    simp only [restrictCorner, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Matrix.mulVec_mulVec]
    have hmul : J * (X * J * Y) * J = J * X * J * (J * Y * J) := by
      calc J * (X * J * Y) * J = J * X * J * Y * J := by simp [Matrix.mul_assoc]
        _ = J * X * (J * J) * Y * J := by rw [hJ_idem]
        _ = J * X * J * (J * Y * J) := by simp [Matrix.mul_assoc]
    rw [hmul]
  have hcorner_bij : ∀ X : Matrix (Fin k) (Fin k) ℂ, (J * X * J).rank = r →
      Function.Bijective (restrictCorner X) := by
    intro X hXr
    have hrange : LinearMap.range (J * X * J).mulVecLin = W := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨z, rfl⟩
        change (J * X * J).mulVec z ∈ LinearMap.range J.mulVecLin
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        exact ⟨(X * J).mulVec z, rfl⟩
      · rw [Matrix.finrank_range_mulVecLin (J * X * J), hW_dim, hXr]
    have hsurj : Function.Surjective (restrictCorner X) := by
      intro ⟨y, hy⟩
      rw [← hrange] at hy
      rcases hy with ⟨z, hz⟩
      refine ⟨⟨J.mulVec z, ⟨z, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (J * X * J).mulVec (J.mulVec z) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hJ_idem, ← Matrix.mul_assoc]
      exact hz
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let G_maps : Set (W →ₗ[ℂ] W) :=
    restrictCorner '' {X ∈ S_full | (J * X * J).rank = r}
  have hG_fin : G_maps.Finite :=
    (hS_full_fin.subset (Set.sep_subset _ _)).image restrictCorner
  have hG_nonempty : G_maps.Nonempty := by
    refine ⟨restrictCorner J, J, ⟨hS_sub hJ_mem, ?_⟩, rfl⟩
    rw [hJ_idem, hJ_idem, hJ_rank]
  have hG_mul : ∀ f ∈ G_maps, ∀ g ∈ G_maps, f.comp g ∈ G_maps := by
    rintro _ ⟨X, ⟨hX_full, hXr⟩, rfl⟩ _ ⟨Y, ⟨hY_full, hYr⟩, rfl⟩
    refine ⟨X * J * Y, ⟨hS_full_mul _ (hS_full_mul _ hX_full _ (hS_sub hJ_mem)) _ hY_full, ?_⟩,
      hcorner_mul X Y⟩
    have hbij : Function.Bijective (restrictCorner (X * J * Y)) := by
      rw [hcorner_mul X Y]
      exact (hcorner_bij X hXr).comp (hcorner_bij Y hYr)
    have hle : (J * (X * J * Y) * J).rank ≤ r := by
      calc (J * (X * J * Y) * J).rank ≤ J.rank := by
            rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_left _ _
        _ = r := hJ_rank
    have hge : r ≤ (J * (X * J * Y) * J).rank := by
      rw [← hW_dim]
      have hsub : W ≤ LinearMap.range (J * (X * J * Y) * J).mulVecLin := by
        intro y hy
        obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
        exact ⟨x.1, congrArg Subtype.val hx⟩
      rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_mono hsub
    omega
  let G_finset : Finset (W →ₗ[ℂ] W) := hG_fin.toFinset
  have hG_bij_right : ∀ f ∈ G_maps,
      (∀ g ∈ G_finset, g.comp f ∈ G_finset) ∧
      (∀ g₁ ∈ G_finset, ∀ g₂ ∈ G_finset, g₁.comp f = g₂.comp f → g₁ = g₂) ∧
      (∀ g ∈ G_finset, ∃ g' ∈ G_finset, g'.comp f = g) := by
    intro f hf
    rcases hf with ⟨X, ⟨hX_full, hXr⟩, rfl⟩
    have hfsurj : Function.Surjective (restrictCorner X) := (hcorner_bij X hXr).2
    have hmaps : ∀ g ∈ G_finset, g.comp (restrictCorner X) ∈ G_finset := fun g hg =>
      hG_fin.mem_toFinset.mpr (hG_mul _ (hG_fin.mem_toFinset.mp hg) _ ⟨X, ⟨hX_full, hXr⟩, rfl⟩)
    have hinj : ∀ g₁ ∈ G_finset, ∀ g₂ ∈ G_finset,
        g₁.comp (restrictCorner X) = g₂.comp (restrictCorner X) → g₁ = g₂ := by
      intro g₁ _ g₂ _ heq
      ext y i
      obtain ⟨x, rfl⟩ := hfsurj y
      exact congrFun (congrArg Subtype.val (LinearMap.congr_fun heq x)) i
    have hsurj : ∀ g ∈ G_finset, ∃ g' ∈ G_finset, g'.comp (restrictCorner X) = g := by
      have himg_sub : G_finset.image (fun g => g.comp (restrictCorner X)) ⊆ G_finset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
        exact hmaps g hg
      have himg_card : (G_finset.image (fun g => g.comp (restrictCorner X))).card = G_finset.card :=
        Finset.card_image_of_injOn (fun g₁ hg₁ g₂ hg₂ h => hinj g₁ hg₁ g₂ hg₂ h)
      have himg_eq : G_finset.image (fun g => g.comp (restrictCorner X)) = G_finset :=
        Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
      intro g hg
      rw [← himg_eq] at hg
      exact Finset.mem_image.mp hg
    exact ⟨hmaps, hinj, hsurj⟩
  let repMat (g : W →ₗ[ℂ] W) : Matrix (Fin k) (Fin k) ℂ :=
    if hg : g ∈ G_maps then
      let X := hg.choose
      J * X * J
    else 0
  have hrep_apply : ∀ g ∈ G_finset, ∀ x : W, (repMat g).mulVec x.1 = (g x).1 := by
    intro g hg x
    have hg' : g ∈ G_maps := hG_fin.mem_toFinset.mp hg
    simp only [repMat, dite_eq_left hg']
    have hspec : restrictCorner hg'.choose = g := hg'.choose_spec.2
    have hx := congrArg (fun f : W →ₗ[ℂ] W => (f x).1) hspec
    exact hx
  let H_mat : Matrix (Fin k) (Fin k) ℂ := ∑ g ∈ G_finset, (repMat g)ᴴ * repMat g
  let invNormSq (x : W) : ℝ := (star x.1 ⬝ᵥ (H_mat.mulVec x.1)).re
  have hinvNormSq_eq : ∀ x : W,
      invNormSq x = ∑ g ∈ G_finset, (star (g x).1 ⬝ᵥ (g x).1).re := by
    intro x
    simp only [invNormSq, H_mat, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [← Matrix.mulVec_mulVec, ← dotProduct_conjTranspose_mulVec_local, hrep_apply g hg x]
  have hstd_nonneg : ∀ v : Fin k → ℂ, 0 ≤ (star v ⬝ᵥ v).re := by
    intro v
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    refine Finset.sum_nonneg fun i _ => ?_
    have : ((‖v i‖ : ℂ) ^ 2).re = ‖v i‖ ^ 2 := by norm_cast
    rw [this]; exact sq_nonneg _
  have hstd_pos : ∀ v : Fin k → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ v).re := by
    intro v hv
    have hex : ∃ i, v i ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    rcases hex with ⟨i₀, hi₀⟩
    have hre : (star v ⬝ᵥ v).re = ∑ i : Fin k, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
      refine Finset.sum_congr rfl fun i _ => by norm_cast
    rw [hre]
    have hpos : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    have hle : ‖v i₀‖ ^ 2 ≤ ∑ i : Fin k, ‖v i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (‖v i‖)) (Finset.mem_univ i₀)
    linarith
  have hinvNormSq_pos : ∀ x : W, x ≠ 0 → 0 < invNormSq x := by
    intro x hx
    rw [hinvNormSq_eq]
    rcases hG_nonempty with ⟨g₀, hg₀⟩
    have hg₀_fs : g₀ ∈ G_finset := hG_fin.mem_toFinset.mpr hg₀
    rcases hg₀ with ⟨X₀, ⟨_, hX₀r⟩, rfl⟩
    have hgx_ne : (restrictCorner X₀ x).1 ≠ 0 := by
      intro h0
      have hsub0 : restrictCorner X₀ x = 0 := Subtype.ext h0
      exact hx ((hcorner_bij X₀ hX₀r).1 (by rw [hsub0, map_zero]))
    have hpos := hstd_pos _ hgx_ne
    have hle : (star (restrictCorner X₀ x).1 ⬝ᵥ (restrictCorner X₀ x).1).re ≤
        ∑ g ∈ G_finset, (star (g x).1 ⬝ᵥ (g x).1).re :=
      Finset.single_le_sum (fun g _ => hstd_nonneg (g x).1) hg₀_fs
    linarith
  have hinvNormSq_inv : ∀ f ∈ G_maps, ∀ x : W, invNormSq (f x) = invNormSq x := by
    intro f hf x
    rw [hinvNormSq_eq, hinvNormSq_eq]
    obtain ⟨hmaps, hinj, hsurj⟩ := hG_bij_right f hf
    refine Finset.sum_bij (fun g _ => g.comp f) hmaps hinj
      (fun b hb => let ⟨a, ha, hab⟩ := hsurj b hb; ⟨a, ha, hab⟩) (fun _ _ => rfl)
  have hker_nontriv : LinearMap.ker (restrictCorner (returnMat M P Q w₀)) ≠ ⊥ := by
    intro hbot
    have hrn := LinearMap.finrank_range_add_finrank_ker (restrictCorner (returnMat M P Q w₀))
    rw [hbot, finrank_bot, add_zero, hW_dim] at hrn
    have hrange_le : Module.finrank ℂ (LinearMap.range (restrictCorner (returnMat M P Q w₀))) ≤ s := by
      have hfin1 : Module.finrank ℂ (LinearMap.range (restrictCorner (returnMat M P Q w₀))) ≤
          (J * returnMat M P Q w₀ * J).rank := by
        have hmap := Submodule.finrank_map_subtype_eq W (LinearMap.range (restrictCorner (returnMat M P Q w₀)))
        rw [← hmap, ← Matrix.finrank_range_mulVecLin]
        apply Submodule.finrank_mono
        rintro _ ⟨y, ⟨x, rfl⟩, rfl⟩
        exact ⟨x.1, rfl⟩
      have hfin2 : (J * returnMat M P Q w₀ * J).rank ≤ s := by
        calc (J * returnMat M P Q w₀ * J).rank
          _ ≤ (J * returnMat M P Q w₀).rank := Matrix.rank_mul_le_left _ _
          _ ≤ (returnMat M P Q w₀).rank := Matrix.rank_mul_le_right _ _
          _ = (Q * matrixWord M w₀ * P).rank := rfl
          _ ≤ (Q * matrixWord M w₀).rank := Matrix.rank_mul_le_left _ _
          _ ≤ (matrixWord M w₀).rank := Matrix.rank_mul_le_right _ _
          _ ≤ s := hw₀
      exact hfin1.trans hfin2
    omega
  obtain ⟨x_raw, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  have hx_norm_pos : 0 < invNormSq x_raw := hinvNormSq_pos x_raw hx_ne
  let c₀ : ℝ := invNormSq x_raw
  let V := ℝ × hermSubmodule d
  have hV_dim : Module.finrank ℝ V ≤ 1 + d ^ 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact Nat.add_le_add_left (finrank_hermSubmodule_le d) 1
  let act : A → Module.End ℝ V := fun a =>
    { toFun := fun p =>
        (p.1, ⟨M a * p.2.1 * (M a)ᴴ, by
          show (M a * p.2.1 * (M a)ᴴ)ᴴ = M a * p.2.1 * (M a)ᴴ
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            show p.2.1ᴴ = p.2.1 from p.2.2, Matrix.mul_assoc]⟩)
      map_add' := fun p q => by
        ext
        · rfl
        · change (M a * (p.2.1 + q.2.1) * (M a)ᴴ) _ _ =
            (M a * p.2.1 * (M a)ᴴ + M a * q.2.1 * (M a)ᴴ) _ _
          rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r p => by
        ext i j
        · rfl
        · change (M a * (r • p.2.1) * (M a)ᴴ) i j = (r • (M a * p.2.1 * (M a)ᴴ)) i j
          simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
          ring }
  let outerProd (v : Fin d → ℂ) : hermSubmodule d :=
    ⟨Matrix.of fun i j => v i * star (v j), by
      ext i j
      simp [Matrix.conjTranspose_apply, mul_comm]⟩
  have hact_word : ∀ w : List A, ∀ p : V,
      ((w.map act).prod p).1 = p.1 ∧
      ((w.map act).prod p).2.1 = matrixWord M w * p.2.1 * (matrixWord M w)ᴴ := by
    intro w
    induction w with
    | nil => intro p; simp
    | cons a w ih =>
      intro p
      obtain ⟨h1, h2⟩ := ih p
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, matrixWord_cons,
        Matrix.conjTranspose_mul]
      constructor
      · exact h1
      · change M a * ((w.map act).prod p).2.1 * (M a)ᴴ = _
        rw [h2]
        simp [Matrix.mul_assoc]
  have houter_mul : ∀ (B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
      B * (outerProd v).1 * Bᴴ = (outerProd (B.mulVec v)).1 := by
    intro B v
    ext i j
    simp only [outerProd, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  let v₀ : V := (1, outerProd (P.mulVec x_raw.1))
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have := congrArg Prod.fst h0
    norm_num [v₀] at this
  let C_mat : Matrix (Fin d) (Fin d) ℂ := (J * Q)ᴴ * H_mat * (J * Q)
  let φ : V →ₗ[ℝ] ℝ :=
    { toFun := fun p => c₀ * p.1 - (Matrix.trace (C_mat * p.2.1)).re
      map_add' := fun p q => by
        change c₀ * (p.1 + q.1) - (Matrix.trace (C_mat * (p.2.1 + q.2.1))).re =
          (c₀ * p.1 - (Matrix.trace (C_mat * p.2.1)).re) +
          (c₀ * q.1 - (Matrix.trace (C_mat * q.2.1)).re)
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        ring
      map_smul' := fun r p => by
        change c₀ * (r * p.1) - (Matrix.trace (C_mat * (r • p.2.1))).re =
          r * (c₀ * p.1 - (Matrix.trace (C_mat * p.2.1)).re)
        have hsmul : C_mat * (r • p.2.1) = (r : ℂ) • (C_mat * p.2.1) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
        rw [hsmul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring }
  have hφ_eval : ∀ w : List A,
      φ ((w.map act).prod v₀) = c₀ - invNormSq (restrictCorner (returnMat M P Q w) x_raw) := by
    intro w
    obtain ⟨h1, h2⟩ := hact_word w v₀
    have htr : (Matrix.trace (C_mat * ((w.map act).prod v₀).2.1)).re =
        invNormSq (restrictCorner (returnMat M P Q w) x_raw) := by
      rw [h2, houter_mul]
      let u := (matrixWord M w).mulVec (P.mulVec x_raw.1)
      have htr_u : Matrix.trace (C_mat * (outerProd u).1) = star u ⬝ᵥ (C_mat.mulVec u) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd, Matrix.of_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [htr_u]
      have hJQ_u : (J * Q).mulVec u = (restrictCorner (returnMat M P Q w) x_raw).1 := by
        change (J * Q).mulVec ((matrixWord M w).mulVec (P.mulVec x_raw.1)) =
          (J * (Q * matrixWord M w * P) * J).mulVec x_raw.1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have hJx : J.mulVec x_raw.1 = x_raw.1 := hJ_on_W x_raw.1 x_raw.2
        calc ((J * Q) * matrixWord M w * P).mulVec x_raw.1
          _ = ((J * Q) * matrixWord M w * P).mulVec (J.mulVec x_raw.1) := by rw [hJx]
          _ = (J * (Q * matrixWord M w * P) * J).mulVec x_raw.1 := by
              rw [Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
      have hdot : star u ⬝ᵥ (C_mat.mulVec u) =
          star ((J * Q).mulVec u) ⬝ᵥ (H_mat.mulVec ((J * Q).mulVec u)) := by
        dsimp only [C_mat]
        calc star u ⬝ᵥ (((J * Q)ᴴ * H_mat * (J * Q)).mulVec u)
          _ = star u ⬝ᵥ ((J * Q)ᴴ.mulVec (H_mat.mulVec ((J * Q).mulVec u))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = star ((J * Q).mulVec u) ⬝ᵥ (H_mat.mulVec ((J * Q).mulVec u)) :=
              (dotProduct_conjTranspose_mulVec_local (J * Q) u _).symm
      rw [hdot, hJQ_u]
    change c₀ * ((w.map act).prod v₀).1 - (Matrix.trace (C_mat * ((w.map act).prod v₀).2.1)).re = _
    rw [h1, htr]
    simp [v₀]
  have hφ_short : ∀ u : List A, u.length ≤ d ^ 2 → φ ((u.map act).prod v₀) = 0 := by
    intro u hu
    rw [hφ_eval u]
    have hK_mem : returnMat M P Q u ∈ S_short := ⟨[⟨u, hu⟩], by simp [K]⟩
    have hJKJ_mem : J * returnMat M P Q u * J ∈ S_short :=
      hS_short_mul _ (hS_short_mul _ hJ_mem _ hK_mem) _ hJ_mem
    have hJKJ_rank : (J * returnMat M P Q u * J).rank = r := by
      apply le_antisymm
      · calc (J * returnMat M P Q u * J).rank ≤ J.rank := by
              rw [Matrix.mul_assoc]; exact Matrix.rank_mul_le_left _ _
          _ = r := hJ_rank
      · exact hr_le _ hJKJ_mem
    have hf_mem : restrictCorner (returnMat M P Q u) ∈ G_maps :=
      ⟨returnMat M P Q u, ⟨hS_sub hK_mem, hJKJ_rank⟩, rfl⟩
    rw [hinvNormSq_inv _ hf_mem x_raw]
    exact sub_self c₀
  have hspan := orbit_span_stabilizes_pred act hv₀_ne w₀
  have hφ_zero : φ ((w₀.map act).prod v₀) = 0 := by
    refine Submodule.span_induction (p := fun z _ => φ z = 0) ?_ (map_zero φ)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hspan
    rintro _ ⟨u, hu, rfl⟩
    exact hφ_short u (hu.trans (by omega))
  rw [hφ_eval w₀] at hφ_zero
  have h0 : restrictCorner (returnMat M P Q w₀) x_raw = 0 := hx_ker
  have hinv0 : invNormSq (restrictCorner (returnMat M P Q w₀) x_raw) = 0 := by
    rw [h0]; simp [invNormSq]
  rw [hinv0, sub_zero] at hφ_zero
  linarith

/-- Rational version of `short_returns_attain_rank_le_complex`. -/
theorem short_returns_attain_rank_le {A : Type*} {d k s : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℚ)
    (hfin : (Set.range (matrixWord M)).Finite)
    (h : List A) (P : Matrix (Fin d) (Fin k) ℚ) (Q : Matrix (Fin k) (Fin d) ℚ)
    (hPQ : matrixWord M h = P * Q) (hrank : (matrixWord M h).rank = k)
    (w₀ : List A) (hw₀ : (matrixWord M w₀).rank ≤ s) :
    ∃ ws : List {v : List A // v.length ≤ d ^ 2},
      (matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat M P Q v.1) ws).rank ≤ s := by
  let f : ℚ →+* ℂ := algebraMap ℚ ℂ
  let Mℂ : A → Matrix (Fin d) (Fin d) ℂ := fun a => (M a).map f
  let Pℂ : Matrix (Fin d) (Fin k) ℂ := P.map f
  let Qℂ : Matrix (Fin k) (Fin d) ℂ := Q.map f
  have hword : ∀ w : List A, matrixWord Mℂ w = (matrixWord M w).map f := by
    intro w
    induction w with
    | nil => simp [matrixWord, Matrix.map_one]
    | cons a w ih => simp [matrixWord_cons, Mℂ, ih, Matrix.map_mul]
  have hfinℂ : (Set.range (matrixWord Mℂ)).Finite := by
    have hsub : Set.range (matrixWord Mℂ) ⊆ (fun X => X.map f) '' Set.range (matrixWord M) := by
      rintro _ ⟨w, rfl⟩
      exact ⟨matrixWord M w, ⟨w, rfl⟩, (hword w).symm⟩
    exact (hfin.image _).subset hsub
  have hPQℂ : matrixWord Mℂ h = Pℂ * Qℂ := by
    rw [hword h, hPQ, Matrix.map_mul]
  have hrankℂ : (matrixWord Mℂ h).rank = k := by
    rw [hword h, rank_map_field, hrank]
  have hw₀ℂ : (matrixWord Mℂ w₀).rank ≤ s := by
    rw [hword w₀, rank_map_field]; exact hw₀
  obtain ⟨ws, hws⟩ := short_returns_attain_rank_le_complex Mℂ hfinℂ h Pℂ Qℂ hPQℂ hrankℂ w₀ hw₀ℂ
  refine ⟨ws, ?_⟩
  have hret : ∀ ws' : List {v : List A // v.length ≤ d ^ 2},
      matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat Mℂ Pℂ Qℂ v.1) ws' =
      (matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat M P Q v.1) ws').map f := by
    intro ws'
    induction ws' with
    | nil => simp [matrixWord, Matrix.map_one]
    | cons v ws' ih =>
      rw [matrixWord_cons, matrixWord_cons, ih]
      simp only [returnMat, hword v.1, Pℂ, Qℂ, Matrix.map_mul]
  rw [hret ws, rank_map_field] at hws
  exact hws

/-- **Lemma 6 (`lem:short`)**: If a finite rational matrix action is mortal, the returns
with middle length `≤ d²` generate a mortal monoid. -/
theorem short_returns_mortal {A : Type*} {d k : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℚ) (hm : IsMortalMonoid M)
    (h : List A) (P : Matrix (Fin d) (Fin k) ℚ) (Q : Matrix (Fin k) (Fin d) ℚ)
    (hPQ : matrixWord M h = P * Q) (hrank : (matrixWord M h).rank = k) :
    ∃ ws : List {v : List A // v.length ≤ d ^ 2},
      matrixWord (fun v : {v : List A // v.length ≤ d ^ 2} => returnMat M P Q v.1) ws = 0 := by
  rcases hm.2 with ⟨w₀, hw₀⟩
  obtain ⟨ws, hws⟩ := short_returns_attain_rank_le M hm.1 h P Q hPQ hrank w₀
    (s := 0) (by rw [hw₀, Matrix.rank_zero])
  exact ⟨ws, (matrix_rank_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero hws)⟩

end ShortReturns

/-! ## Section 3: John Position for Finite Real Return Monoids -/

section JohnPosition

private noncomputable def realPosDefSqrt {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M.PosDef) : Matrix (Fin k) (Fin k) ℝ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hM.isHermitian.eigenvalues i)) *
    (star (hM.isHermitian.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ))

private lemma realPosDefSqrt_posDef {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    (realPosDefSqrt M hM).PosDef := by
  let U : Matrix (Fin k) (Fin k) ℝ := hM.isHermitian.eigenvectorUnitary
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => Real.sqrt (hM.isHermitian.eigenvalues i))
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  have hHerm : (realPosDefSqrt M hM).IsHermitian := by
    show (U * D * star U)ᴴ = U * D * star U
    have hD_herm : Dᴴ = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm]
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v hv => ?_⟩
  let w := (star U).mulVec v
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    calc v = (U * star U).mulVec v := by rw [hU_mul, Matrix.one_mulVec]
      _ = U.mulVec w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hdot : star v ⬝ᵥ ((U * D * star U).mulVec v) = star w ⬝ᵥ (D.mulVec w) := by
    have hU_eq : U = (star U)ᴴ := by simp [Matrix.star_eq_conjTranspose]
    calc star v ⬝ᵥ ((U * D * star U).mulVec v)
      _ = star v ⬝ᵥ (U.mulVec (D.mulVec w)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ ((star U)ᴴ.mulVec (D.mulVec w)) := by rw [← hU_eq]
      _ = star w ⬝ᵥ (D.mulVec w) :=
          (dotProduct_conjTranspose_mulVec_local (star U) v (D.mulVec w)).symm
  change 0 < star v ⬝ᵥ ((U * D * star U).mulVec v)
  rw [hdot]
  have hex : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  have hsum : star w ⬝ᵥ (D.mulVec w) = ∑ i : Fin k, Real.sqrt (hM.isHermitian.eigenvalues i) * (w i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, D, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hpos_i₀ : 0 < Real.sqrt (hM.isHermitian.eigenvalues i₀) * (w i₀) ^ 2 :=
    mul_pos (Real.sqrt_pos.mpr (hM.eigenvalues_pos i₀)) (sq_pos_of_ne_zero hi₀)
  have hle : Real.sqrt (hM.isHermitian.eigenvalues i₀) * (w i₀) ^ 2 ≤
      ∑ i : Fin k, Real.sqrt (hM.isHermitian.eigenvalues i) * (w i) ^ 2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀)
  linarith

private lemma realPosDefSqrt_sq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    realPosDefSqrt M hM * realPosDefSqrt M hM = M := by
  let U : Matrix (Fin k) (Fin k) ℝ := hM.isHermitian.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hM.isHermitian.eigenvectorUnitary.2
  let D := Matrix.diagonal (fun i => Real.sqrt (hM.isHermitian.eigenvalues i))
  have hDD : D * D = Matrix.diagonal hM.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
  have hsqrt_eq : realPosDefSqrt M hM = U * D * star U := rfl
  calc realPosDefSqrt M hM * realPosDefSqrt M hM
    _ = U * D * (star U * U) * D * star U := by rw [hsqrt_eq]; simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (hM.isHermitian.eigenvalues) * star U := by rw [hDD]
    _ = M := by
        have hspec := hM.isHermitian.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) :
            Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (hM.isHermitian.eigenvalues) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag] at hspec
        exact hspec.symm

/-- Put a finite real matrix monoid `S ⊆ Matrix (Fin k) (Fin k) ℝ` into John position:
there is a positive definite (hence invertible) real matrix `J` such that for every `A ∈ S`,
`frobeniusNormSq (Matrix.toEuclideanLin (J⁻¹ * A * J)) ≤ k`. -/
theorem exists_john_conjugation_frobenius_le {k : ℕ} (hk : 1 ≤ k)
    (S : Set (Matrix (Fin k) (Fin k) ℝ)) (hS_fin : S.Finite)
    (hS_one : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ S)
    (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) :
    ∃ J : Matrix (Fin k) (Fin k) ℝ, J.PosDef ∧ IsUnit J ∧
      ∀ A ∈ S, frobeniusNormSq (Matrix.toEuclideanLin (J⁻¹ * A * J)) ≤ (k : ℝ) := by
  classical
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun i => PiLp.single 2 i (1 : ℝ)
  let T : Set (EuclideanSpace ℝ (Fin k)) :=
    (fun p : Matrix (Fin k) (Fin k) ℝ × Fin k × Bool =>
      if p.2.2 then Matrix.toEuclideanLin p.1 (e p.2.1)
      else -Matrix.toEuclideanLin p.1 (e p.2.1)) ''
      (S ×ˢ (Set.univ ×ˢ Set.univ))
  have hT_fin : T.Finite :=
    (hS_fin.prod (Set.finite_univ.prod Set.finite_univ)).image _
  let K : Set (EuclideanSpace ℝ (Fin k)) := convexHull ℝ T
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hT_fin
  have hK_conv : Convex ℝ K := convex_convexHull ℝ T
  have hT_sub_K : T ⊆ K := subset_convexHull ℝ T
  have he_pos : ∀ i : Fin k, e i ∈ K := fun i =>
    hT_sub_K ⟨(1, i, true), ⟨hS_one, trivial, trivial⟩, by simp⟩
  have he_neg : ∀ i : Fin k, -e i ∈ K := fun i =>
    hT_sub_K ⟨(1, i, false), ⟨hS_one, trivial, trivial⟩, by simp⟩
  have hball_sub_K : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (1 / (k : ℝ)) ⊆ K := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hxi : ∀ i : Fin k, |x i| < 1 / (k : ℝ) := by
      intro i
      calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ < 1 / (k : ℝ) := hx
    have hseg : ∀ i : Fin k, ((k : ℝ) * x i) • e i ∈ K := by
      intro i
      have hlt : |(k : ℝ) * x i| < 1 := by
        rw [abs_mul, abs_of_pos hk_pos]
        have := mul_lt_mul_of_pos_left (hxi i) hk_pos
        rwa [mul_one_div_cancel hk_pos.ne'] at this
      have ht_lo : 0 ≤ (1 + (k : ℝ) * x i) / 2 := by linarith [(abs_lt.mp hlt).1]
      have ht_hi : 0 ≤ (1 - (k : ℝ) * x i) / 2 := by linarith [(abs_lt.mp hlt).2]
      have hcomb := hK_conv (he_pos i) (he_neg i) ht_lo ht_hi (by ring)
      convert hcomb using 1
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1; ring
    have hsum : x = ∑ i : Fin k, ((1 : ℝ) / (k : ℝ)) • (((k : ℝ) * x i) • e i) := by
      have hofLp_sum : ∀ (s : Finset (Fin k)) (g : Fin k → EuclideanSpace ℝ (Fin k)) (j : Fin k),
          (∑ i ∈ s, g i).ofLp j = ∑ i ∈ s, (g i).ofLp j := by
        intro s g j
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      ext j
      change x.ofLp j = (∑ i : Fin k, ((1 : ℝ) / (k : ℝ)) • (((k : ℝ) * x i) • e i)).ofLp j
      rw [hofLp_sum, Finset.sum_eq_single j]
      · simp only [PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, ↓reduceIte, mul_one]
        field_simp [hk_pos.ne']
      · intro i _ hij
        simp only [PiLp.smul_apply, smul_eq_mul, e, PiLp.single_apply, ite_eq_right (Ne.symm hij),
          mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    exact hK_conv.sum_mem (fun _ _ => by positivity)
      (by simp [hk_pos.ne']) (fun i _ => hseg i)
  have hK_zero : (0 : EuclideanSpace ℝ (Fin k)) ∈ interior K :=
    mem_interior.mpr ⟨Metric.ball 0 (1 / (k : ℝ)), hball_sub_K, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
  have hK_inv : ∀ A ∈ S, ∀ x ∈ K, Matrix.toEuclideanLin A x ∈ K := by
    intro A hA
    have hT_inv : ∀ y ∈ T, Matrix.toEuclideanLin A y ∈ K := by
      rintro _ ⟨⟨B, i, b⟩, ⟨hB, _, _⟩, rfl⟩
      apply hT_sub_K
      refine ⟨(A * B, i, b), ⟨hS_mul A hA B hB, trivial, trivial⟩, ?_⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_neg, toEuclideanLin_mul_apply]
      · simp only [↓reduceIte, toEuclideanLin_mul_apply]
    have hsub : Matrix.toEuclideanLin A '' K ⊆ K := by
      change Matrix.toEuclideanLin A '' convexHull ℝ T ⊆ K
      rw [LinearMap.image_convexHull]
      exact convexHull_min (fun _ ⟨y, hy, hyEq⟩ => hyEq ▸ hT_inv y hy) hK_conv
    intro x hx
    exact hsub ⟨x, hx, rfl⟩
  let J := johnEllipsoid hk K hK_comp hK_conv hK_zero
  have hJ_pd : J.PosDef := johnEllipsoid_posDef hk K hK_comp hK_conv hK_zero
  have hJ_adm : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → Matrix.toEuclideanLin J x ∈ K :=
    fun _ hx => johnEllipsoid_mem hk K hK_comp hK_conv hK_zero hx
  have hJ_max : ∀ B : Matrix (Fin k) (Fin k) ℝ, B.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → Matrix.toEuclideanLin B x ∈ K) →
      B.det ≤ J.det :=
    fun _ h1 h2 => johnEllipsoid_max_det hk K hK_comp hK_conv hK_zero h1 h2
  have hJ_unit : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne')
  have hJ_mul_inv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne')
  have hJ_inv_mul : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ_pd.det_pos.ne')
  let L_inv : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := Matrix.toEuclideanLin J⁻¹
  let K' : Set (EuclideanSpace ℝ (Fin k)) := L_inv '' K
  have hK'_comp : IsCompact K' := hK_comp.image L_inv.continuous_of_finiteDimensional
  have hK'_conv : Convex ℝ K' := hK_conv.linear_image L_inv
  have hK'_unit : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → x ∈ K' := by
    intro x hx
    refine ⟨Matrix.toEuclideanLin J x, hJ_adm x hx, ?_⟩
    change Matrix.toEuclideanLin J⁻¹ (Matrix.toEuclideanLin J x) = x
    rw [← toEuclideanLin_mul_apply, hJ_inv_mul, toEuclideanLin_one_apply]
  have hK'_zero : (0 : EuclideanSpace ℝ (Fin k)) ∈ interior K' :=
    mem_interior.mpr ⟨Metric.ball 0 1, fun x hx => hK'_unit x (by
      rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le),
      Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hK'_max : ∀ C : Matrix (Fin k) (Fin k) ℝ, C.PosSemidef →
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → Matrix.toEuclideanLin C x ∈ K') →
      C.det ≤ 1 := by
    intro C hC_psd hC_adm
    by_contra hC_gt
    push Not at hC_gt
    have hC_det_pos : 0 < C.det := by linarith
    have hJC_det_pos : 0 < (J * C).det := by
      rw [Matrix.det_mul]; exact mul_pos hJ_pd.det_pos hC_det_pos
    let W : Matrix (Fin k) (Fin k) ℝ := (J * C) * (J * C)ᵀ
    have hW_pd : W.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by show ((J * C) * (J * C)ᵀ)ᴴ = (J * C) * (J * C)ᵀ
                 simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul],
              fun v hv => ?_⟩
      let w := (J * C)ᵀ.mulVec v
      have hw_ne : w ≠ 0 := by
        intro h0
        apply hv
        have hdetT : ((J * C)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact hJC_det_pos.ne'
        have hinv := Matrix.nonsing_inv_mul (J * C)ᵀ (isUnit_iff_ne_zero.mpr hdetT)
        calc v = ((J * C)ᵀ⁻¹ * (J * C)ᵀ).mulVec v := by rw [hinv, Matrix.one_mulVec]
          _ = (J * C)ᵀ⁻¹.mulVec w := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hdot : star v ⬝ᵥ (W.mulVec v) = star w ⬝ᵥ w := by
        dsimp [W, w]
        rw [← Matrix.mulVec_mulVec]
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (dotProduct_conjTranspose_mulVec_local (J * C)ᵀ v ((J * C)ᵀ.mulVec v)).symm
      rw [hdot]
      have hex : ∃ i, w i ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
      rcases hex with ⟨i₀, hi₀⟩
      have hsum : star w ⬝ᵥ w = ∑ i : Fin k, (w i) ^ 2 := by
        simp only [dotProduct, Pi.star_apply, star_trivial, sq]
      rw [hsum]
      have hpos := sq_pos_of_ne_zero hi₀
      have hle : (w i₀) ^ 2 ≤ ∑ i : Fin k, (w i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ i₀)
      linarith
    let D := realPosDefSqrt W hW_pd
    have hD_pd : D.PosDef := realPosDefSqrt_posDef W hW_pd
    have hDD : D * D = W := realPosDefSqrt_sq W hW_pd
    let Q : Matrix (Fin k) (Fin k) ℝ := (J * C)⁻¹ * D
    have hJC_mul_inv : (J * C) * (J * C)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (J * C) (isUnit_iff_ne_zero.mpr hJC_det_pos.ne')
    have hQ_orth : Qᵀ * Q = 1 := by
      have hD_symm : Dᵀ = D := hD_pd.isHermitian
      have hQ_sq : Q * Qᵀ = 1 := by
        calc Q * Qᵀ = (J * C)⁻¹ * D * (Dᵀ * ((J * C)⁻¹)ᵀ) := by
              simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = (J * C)⁻¹ * (D * D) * ((J * C)ᵀ)⁻¹ := by
              rw [hD_symm, Matrix.transpose_nonsing_inv]; simp [Matrix.mul_assoc]
          _ = (J * C)⁻¹ * ((J * C) * (J * C)ᵀ) * ((J * C)ᵀ)⁻¹ := by rw [hDD]
          _ = ((J * C)⁻¹ * (J * C)) * ((J * C)ᵀ * ((J * C)ᵀ)⁻¹) := by simp [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.nonsing_inv_mul (J * C) (isUnit_iff_ne_zero.mpr hJC_det_pos.ne'),
                Matrix.mul_nonsing_inv (J * C)ᵀ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hJC_det_pos.ne')),
                Matrix.mul_one]
      exact mul_eq_one_comm.mp hQ_sq
    have hD_adm : ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ ≤ 1 → Matrix.toEuclideanLin D v ∈ K := by
      intro v hv
      have hQv : ‖Matrix.toEuclideanLin Q v‖ ≤ 1 := by
        have hinner : inner ℝ (Matrix.toEuclideanLin Q v) (Matrix.toEuclideanLin Q v) = inner ℝ v v := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
          change (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
          have hdot : (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ v.ofLp)) := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial] using
              (dotProduct_conjTranspose_mulVec_local Q v.ofLp (Q *ᵥ v.ofLp))
          rw [hdot, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
        rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner,
          real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
      rcases hC_adm _ hQv with ⟨y, hyK, hy_eq⟩
      have hDy : Matrix.toEuclideanLin D v = y := by
        have hJCQ : J * C * Q = D := by
          dsimp [Q]; rw [← Matrix.mul_assoc, hJC_mul_inv, Matrix.one_mul]
        calc Matrix.toEuclideanLin D v
          _ = Matrix.toEuclideanLin (J * C * Q) v := by rw [hJCQ]
          _ = Matrix.toEuclideanLin J (Matrix.toEuclideanLin C (Matrix.toEuclideanLin Q v)) := by
              rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
          _ = Matrix.toEuclideanLin J (Matrix.toEuclideanLin J⁻¹ y) := by rw [← hy_eq]
          _ = y := by rw [← toEuclideanLin_mul_apply, hJ_mul_inv, toEuclideanLin_one_apply]
      rwa [hDy]
    have hD_le : D.det ≤ J.det := hJ_max D hD_pd.posSemidef hD_adm
    have hD_sq : D.det ^ 2 = (J.det * C.det) ^ 2 := by
      calc D.det ^ 2 = D.det * D.det := sq _
        _ = (D * D).det := (Matrix.det_mul D D).symm
        _ = W.det := by rw [hDD]
        _ = (J * C).det * ((J * C)ᵀ).det := Matrix.det_mul _ _
        _ = (J.det * C.det) ^ 2 := by rw [Matrix.det_transpose, Matrix.det_mul, sq]
    have hJC_le : J.det * C.det ≤ J.det := by
      have hsq : (J.det * C.det) ^ 2 ≤ J.det ^ 2 := by
        rw [← hD_sq]; exact pow_le_pow_left₀ hD_pd.det_pos.le hD_le 2
      nlinarith [hJ_pd.det_pos, hC_det_pos]
    have hC_le : C.det ≤ 1 := by
      have hmul : J.det * C.det ≤ J.det * 1 := by simpa using hJC_le
      exact le_of_mul_le_mul_left hmul hJ_pd.det_pos
    linarith
  refine ⟨J, hJ_pd, hJ_unit, fun A hA => ?_⟩
  apply john_frobenius_endo_le hk K' hK'_comp hK'_conv hK'_zero hK'_unit hK'_max
  rintro _ ⟨x, hxK, rfl⟩
  refine ⟨Matrix.toEuclideanLin A x, hK_inv A hA x hxK, ?_⟩
  change Matrix.toEuclideanLin J⁻¹ (Matrix.toEuclideanLin A x) =
    Matrix.toEuclideanLin (J⁻¹ * A * J) (Matrix.toEuclideanLin J⁻¹ x)
  rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
    Matrix.mul_assoc, hJ_mul_inv, Matrix.mul_one]

end JohnPosition

/-! ## Section 4: Unitary Schur Form and Lemma 7 (`lem:difference`) -/

section DifferenceBound

/-- Complex Frobenius squared norm `∑ i, ∑ j, ‖A i j‖²`. -/
noncomputable def complexMatFrobSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, ‖A i j‖ ^ 2

lemma complexMatFrobSq_nonneg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    0 ≤ complexMatFrobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma complexMatFrobSq_eq_trace {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    (complexMatFrobSq A : ℂ) = (Aᴴ * A).trace := by
  simp only [complexMatFrobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma complexMatFrobSq_eq_sum_onb {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (b : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k))) :
    complexMatFrobSq A = ∑ j : Fin k, ‖Matrix.toEuclideanLin A (b j)‖ ^ 2 := by
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (b j) i
  have hU_orth : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℂ (b i) (b j) = if i = j then 1 else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    simpa [mul_comm] using hinner
  have hU_orth' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_orth
  have htr : ((A * U)ᴴ * (A * U)).trace = (Aᴴ * A).trace := by
    calc ((A * U)ᴴ * (A * U)).trace = (Uᴴ * (Aᴴ * A) * U).trace := by
          rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (U * (Uᴴ * (Aᴴ * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * (Aᴴ * A)).trace := by rw [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hU_orth', Matrix.one_mul]
  have hAU : complexMatFrobSq (A * U) = ∑ j : Fin k, ‖Matrix.toEuclideanLin A (b j)‖ ^ 2 := by
    simp only [complexMatFrobSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, U, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [← hAU]
  have h1 := complexMatFrobSq_eq_trace (A * U)
  have h2 := complexMatFrobSq_eq_trace A
  have h3 : (complexMatFrobSq A : ℂ) = (complexMatFrobSq (A * U) : ℂ) := by
    rw [h2, ← htr, ← h1]
  exact Complex.ofReal_injective h3

lemma complexMatFrobSq_conj_unitary {k : ℕ} (A U : Matrix (Fin k) (Fin k) ℂ)
    (hU : Uᴴ * U = 1) :
    complexMatFrobSq (Uᴴ * A * U) = complexMatFrobSq A := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have htr : ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace = (Aᴴ * A).trace := by
    calc ((Uᴴ * A * U)ᴴ * (Uᴴ * A * U)).trace
      _ = (Uᴴ * Aᴴ * (U * Uᴴ) * A * U).trace := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Uᴴ * (Aᴴ * A) * U).trace := by rw [hU', Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = (U * (Uᴴ * (Aᴴ * A))).trace := Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * (Aᴴ * A)).trace := by rw [Matrix.mul_assoc]
      _ = (Aᴴ * A).trace := by rw [hU', Matrix.one_mul]
  have h1 : (complexMatFrobSq (Uᴴ * A * U) : ℂ) = (complexMatFrobSq A : ℂ) := by
    rw [complexMatFrobSq_eq_trace, htr, ← complexMatFrobSq_eq_trace]
  exact Complex.ofReal_injective h1

/-- Real `frobeniusNormSq` of a real matrix agrees with `complexMatFrobSq` of its complexification. -/
lemma frobeniusNormSq_eq_complexMatFrobSq {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusNormSq (Matrix.toEuclideanLin A) =
      complexMatFrobSq (A.map (algebraMap ℝ ℂ)) := by
  rw [← rectFrobeniusNormSq_self,
    rectFrobeniusNormSq_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin k) ℝ)]
  simp only [complexMatFrobSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have happly : (Matrix.toEuclideanLin A (EuclideanSpace.basisFun (Fin k) ℝ j)) i = A i j := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply]
  rw [happly, Matrix.map_apply]
  change ‖A i j‖ ^ 2 = ‖(A i j : ℂ)‖ ^ 2
  rw [Complex.norm_real]

/-- **Complex unitary Schur triangularization**: every linear operator on a finite-dimensional
complex inner product space has an orthonormal basis in which its matrix is upper triangular. -/
theorem exists_orthonormalBasis_upperTriangular :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = n →
      ∀ f : E →ₗ[ℂ] E,
      ∃ b : OrthonormalBasis (Fin n) ℂ E,
        ∀ i j : Fin n, j < i → inner ℂ (b i) (f (b j)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ hn f
    exact ⟨(stdOrthonormalBasis ℂ E).reindex (Fin.castOrderIso hn).toEquiv,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro E _ _ _ hn f
    have : Nontrivial E := by
      apply Module.nontrivial_of_finrank_pos (R := ℂ)
      omega
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv_eig.2
    have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u₀ : E := ((‖v‖ : ℂ)⁻¹) • v
    have hu₀_norm : ‖u₀‖ = 1 := by
      dsimp only [u₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hvn_pos.ne']
    have hfu₀ : f u₀ = μ • u₀ := by
      dsimp only [u₀]
      rw [map_smul, hv_eig.apply_eq_smul, smul_comm]
    let L : Submodule ℂ E := Submodule.span ℂ {u₀}
    let W : Submodule ℂ E := Lᗮ
    have hL_dim : Module.finrank ℂ L = 1 := by
      have hu₀_ne : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
      exact finrank_span_singleton hu₀_ne
    have hW_dim : Module.finrank ℂ W = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      rw [hL_dim, hn] at hadd
      dsimp only [W]
      omega
    let g : W →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap ∘ₗ f ∘ₗ W.subtype
    obtain ⟨b', hb'⟩ := ih hW_dim g
    let bFun : Fin (n + 1) → E := Fin.cases u₀ (fun i => (b' i : E))
    have hb_orth : Orthonormal ℂ bFun := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [bFun, inner_self_eq_norm_sq_to_K, hu₀_norm]
        · simp only [bFun, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j').symm, ite_false]
          have hmem : (b' j' : E) ∈ Lᗮ := (b' j').2
          rw [Submodule.mem_orthogonal] at hmem
          exact hmem u₀ (Submodule.subset_span (Set.mem_singleton u₀))
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [bFun, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ite_false]
          have hmem : (b' i' : E) ∈ Lᗮ := (b' i').2
          rw [Submodule.mem_orthogonal'] at hmem
          exact hmem u₀ (Submodule.subset_span (Set.mem_singleton u₀))
        · simp only [bFun, Fin.cases_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp b'.orthonormal i' j'
    let b : OrthonormalBasis (Fin (n + 1)) ℂ E :=
      OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin, hn])
    have hb_apply : ∀ i, b i = bFun i := fun i => by simp [b]
    refine ⟨b, fun i j hji => ?_⟩
    rw [hb_apply i, hb_apply j]
    revert hji
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hji; exact absurd hji (Fin.not_lt_zero j)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        simp only [bFun, Fin.cases_succ, Fin.cases_zero, hfu₀, inner_smul_right]
        have hmem : (b' i' : E) ∈ Lᗮ := (b' i').2
        rw [Submodule.mem_orthogonal'] at hmem
        rw [hmem u₀ (Submodule.subset_span (Set.mem_singleton u₀)), mul_zero]
      · intro hji
        simp only [bFun, Fin.cases_succ]
        have hlt' : j' < i' := Fin.succ_lt_succ_iff.mp hji
        have hproj : inner ℂ (b' i' : E) (f (b' j' : E)) = inner ℂ (b' i') (g (b' j')) := by
          have hdecomp := (W.starProjection_add_starProjection_orthogonal (f (b' j' : E))).symm
          conv_lhs => rw [hdecomp]
          rw [inner_add_right]
          have horth : inner ℂ (b' i' : E) (Wᗮ.starProjection (f (b' j' : E))) = 0 :=
            (Submodule.mem_orthogonal W _).mp (Submodule.starProjection_apply_mem Wᗮ _) _ (b' i').2
          rw [horth, add_zero]
          rfl
        rw [hproj]
        exact hb' i' j' hlt'

/-- Matrix form of unitary Schur triangularization: `Uᴴ * A * U` is upper triangular. -/
theorem exists_unitary_upperTriangular {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∃ (U T : Matrix (Fin k) (Fin k) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T = Uᴴ * A * U ∧ T.BlockTriangular id := by
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k := finrank_euclideanSpace_fin
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_upperTriangular k hdim (Matrix.toEuclideanLin A)
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (b j) i
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    simpa [mul_comm] using hinner
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let T : Matrix (Fin k) (Fin k) ℂ := Uᴴ * A * U
  refine ⟨U, T, hU, hU', rfl, ?_⟩
  intro i j hji
  change (Uᴴ * A * U) i j = 0
  have hTij : (Uᴴ * A * U) i j = inner ℂ (b i) (Matrix.toEuclideanLin A (b j)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hTij]
  exact hb i j hji

/-- For an upper-triangular `k × k` matrix `T`, `stableRank T = (T ^ k).rank` is at most
the number of nonzero diagonal entries of `T`. -/
theorem stableRank_le_card_nonzero_diag_of_upperTriangular :
    ∀ {k : ℕ} (T : Matrix (Fin k) (Fin k) ℂ), T.BlockTriangular id →
      stableRank T ≤ (Finset.univ.filter fun i : Fin k => T i i ≠ 0).card := by
  intro k
  induction k with
  | zero =>
    intro T _
    simp [stableRank]
  | succ k ih =>
    intro T hT
    let T' : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => T i.succ j.succ
    have hT' : T'.BlockTriangular id := fun _ _ hji =>
      hT (Fin.succ_lt_succ_iff.mpr hji)
    have hT_col0 : ∀ i : Fin k, T i.succ 0 = 0 := fun i => hT (Fin.succ_pos i)
    have hpow_block : ∀ m : ℕ,
        (∀ i : Fin k, (T ^ m) i.succ 0 = 0) ∧
        (∀ i j : Fin k, (T ^ m) i.succ j.succ = (T' ^ m) i j) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun i => by simp, fun i j => by simp [Matrix.one_apply]⟩
      | succ m ihm =>
        obtain ⟨hcol, hbr⟩ := ihm
        rw [pow_succ, pow_succ]
        constructor
        · intro i
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hcol i, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun l _ => by rw [hT_col0 l, mul_zero]
        · intro i j
          rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, hcol i, zero_mul, zero_add]
          exact Finset.sum_congr rfl fun l _ => by rw [hbr i l]; rfl
    have hcard_split :
        (Finset.univ.filter fun i : Fin (k + 1) => T i i ≠ 0).card =
        (if T 0 0 ≠ 0 then 1 else 0) + (Finset.univ.filter fun i : Fin k => T' i i ≠ 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    have hih := ih T' hT'
    by_cases h0 : T 0 0 = 0
    · let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
        Matrix.of fun i j =>
          Fin.cases 0 (fun i' => Fin.cases 0 (fun j' => (T' ^ k) i' j') j) i
      have hfac : T ^ (k + 1) = T * E := by
        rw [pow_succ']
        ext i j
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · have hE0 : ∀ l : Fin (k + 1), E l 0 = 0 := fun l =>
            Fin.cases (by simp [E]) (fun l' => by simp [E]) l
          have hRHS : T i 0 * E 0 0 + ∑ l : Fin k, T i l.succ * E l.succ 0 = 0 := by
            simp [hE0]
          rw [hRHS]
          have hterm2 : ∑ l : Fin k, T i l.succ * (T ^ k) l.succ 0 = 0 :=
            Finset.sum_eq_zero fun l _ => by rw [(hpow_block k).1 l, mul_zero]
          rw [hterm2, add_zero]
          refine Fin.cases ?_ (fun i' => ?_) i
          · rw [h0, zero_mul]
          · rw [hT_col0 i', zero_mul]
        · have hTi0 : T i 0 = 0 := Fin.cases h0 hT_col0 i
          rw [hTi0, zero_mul, zero_mul, zero_add, zero_add]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [(hpow_block k).2 l j']
          simp [E]
      have hrank_E : E.rank ≤ (T' ^ k).rank := by
        let lift : (Fin k → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
          { toFun := fun v => Fin.cases 0 v
            map_add' := fun u v => by ext i; refine Fin.cases (by simp) (fun i' => by simp) i
            map_smul' := fun c v => by ext i; refine Fin.cases (by simp) (fun i' => by simp) i }
        have hsub : LinearMap.range E.mulVecLin ≤
            Submodule.map lift (LinearMap.range (T' ^ k).mulVecLin) := by
          rintro _ ⟨x, rfl⟩
          refine ⟨(T' ^ k).mulVec (fun j => x j.succ), ⟨fun j => x j.succ, rfl⟩, ?_⟩
          ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [lift, Matrix.mulVec, dotProduct, E]
          · simp [lift, Matrix.mulVec, dotProduct, E, Fin.sum_univ_succ]
        rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
        exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
      calc stableRank T = (T ^ (k + 1)).rank := rfl
        _ = (T * E).rank := by rw [hfac]
        _ ≤ E.rank := Matrix.rank_mul_le_right T E
        _ ≤ (T' ^ k).rank := hrank_E
        _ = stableRank T' := rfl
        _ ≤ (Finset.univ.filter fun i : Fin k => T' i i ≠ 0).card := hih
        _ = (Finset.univ.filter fun i : Fin (k + 1) => T i i ≠ 0).card := by
            rw [hcard_split, ite_eq_right (not_not.mpr h0), zero_add]
    · let lift : (Fin k → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
        { toFun := fun v => Fin.cases 0 v
          map_add' := fun u v => by ext i; refine Fin.cases (by simp) (fun i' => by simp) i
          map_smul' := fun c v => by ext i; refine Fin.cases (by simp) (fun i' => by simp) i }
      let e₀ : Fin (k + 1) → ℂ := Pi.single (M := fun _ => ℂ) (0 : Fin (k + 1)) (1 : ℂ)
      let S₁ : Submodule ℂ (Fin (k + 1) → ℂ) := Submodule.span ℂ {e₀}
      let S₂ : Submodule ℂ (Fin (k + 1) → ℂ) :=
        Submodule.map lift (LinearMap.range (T' ^ (k + 1)).mulVecLin)
      have hsub : LinearMap.range (T ^ (k + 1)).mulVecLin ≤ S₁ ⊔ S₂ := by
        rintro _ ⟨x, rfl⟩
        change (T ^ (k + 1)).mulVec x ∈ S₁ ⊔ S₂
        have hy_decomp : (T ^ (k + 1)).mulVec x =
            ((T ^ (k + 1)).mulVec x 0) • e₀ +
            lift ((T' ^ (k + 1)).mulVec (fun j => x j.succ)) := by
          ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [e₀, lift]
          · simp only [Pi.add_apply, Pi.smul_apply, e₀, Pi.single_apply, Fin.succ_ne_zero,
              ↓reduceIte, smul_zero, zero_add, lift]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
              (hpow_block (k + 1)).1 i', zero_mul, zero_add]
            exact Finset.sum_congr rfl fun j _ => by rw [(hpow_block (k + 1)).2 i' j]
        rw [hy_decomp]
        exact Submodule.add_mem_sup
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
          ⟨(T' ^ (k + 1)).mulVec (fun j => x j.succ), ⟨fun j => x j.succ, rfl⟩, rfl⟩
      have hS₁ : Module.finrank ℂ S₁ ≤ 1 := by
        have hne : e₀ ≠ 0 := by
          intro h; have := congrFun h 0; simp [e₀] at this
        exact (finrank_span_singleton hne).le
      have hS₂ : Module.finrank ℂ S₂ ≤ (T' ^ k).rank := by
        calc Module.finrank ℂ S₂ ≤ (T' ^ (k + 1)).rank := by rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_map_le _ _
          _ = (T' * T' ^ k).rank := by rw [pow_succ']
          _ ≤ (T' ^ k).rank := Matrix.rank_mul_le_right _ _
      have hsup : Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ (Fin (k + 1) → ℂ)) ≤
          Module.finrank ℂ S₁ + Module.finrank ℂ S₂ := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
        omega
      calc stableRank T = (T ^ (k + 1)).rank := rfl
        _ ≤ Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ (Fin (k + 1) → ℂ)) := by rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_mono hsub
        _ ≤ 1 + (T' ^ k).rank := by omega
        _ ≤ 1 + (Finset.univ.filter fun i : Fin k => T' i i ≠ 0).card :=
            Nat.add_le_add_left hih 1
        _ = (Finset.univ.filter fun i : Fin (k + 1) => T i i ≠ 0).card := by
            rw [hcard_split, ite_eq_left h0]

/-- Every complex eigenvalue of a matrix with finite power orbit is either `0` or has norm `1`. -/
lemma eigenvalue_zero_or_norm_one_of_finite_powers {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ)
    (hfin : (Set.range fun n : ℕ => A ^ n).Finite) :
    ∀ μ : ℂ, A.charpoly.IsRoot μ → μ = 0 ∨ ‖μ‖ = 1 := by
  intro μ hμ
  by_cases h0 : μ = 0
  · exact Or.inl h0
  right
  have hnotinj : ¬ Function.Injective (fun n : ℕ => A ^ n) := fun hinj =>
    Set.infinite_range_of_injective hinj hfin
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨m, n, hmn, hne⟩
  have hdet : (A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)).det = 0 := by
    have hev := Matrix.eval_charpoly A μ
    have hdiag : Matrix.diagonal (fun _ : Fin k => μ) = μ • (1 : Matrix (Fin k) (Fin k) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdet0 : (μ • (1 : Matrix (Fin k) (Fin k) ℂ) - A).det = 0 := by
      rw [← hdiag]
      simpa [Matrix.charmatrix, Polynomial.IsRoot.def] using hev.symm.trans hμ
    have hsub : A - μ • (1 : Matrix (Fin k) (Fin k) ℂ) = -(μ • (1 : Matrix (Fin k) (Fin k) ℂ) - A) := by
      abel
    rw [hsub, Matrix.det_neg, hdet0, mul_zero]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A.mulVec v = μ • v := by
    have : A.mulVec v - μ • v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv_eq
    exact sub_eq_zero.mp this
  have hpow : ∀ r : ℕ, (A ^ r).mulVec v = μ ^ r • v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ']
      rw [mul_comm]
  have heq_vec : μ ^ m • v = μ ^ n • v := by rw [← hpow m, ← hpow n, hmn]
  have heq_pow : μ ^ m = μ ^ n := smul_left_injective ℂ hv_ne heq_vec
  have hnorm_pow : ‖μ‖ ^ m = ‖μ‖ ^ n := by
    have := congrArg norm heq_pow
    simpa [norm_pow] using this
  have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr h0
  by_contra hne1
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · rcases lt_or_gt_of_ne hne with hmn_lt | hnm_lt
    · exact absurd hnorm_pow (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hnorm_pos hlt hmn_lt))
    · exact absurd hnorm_pow (ne_of_lt (pow_lt_pow_right_of_lt_one₀ hnorm_pos hlt hnm_lt))
  · rcases lt_or_gt_of_ne hne with hmn_lt | hnm_lt
    · exact absurd hnorm_pow (ne_of_lt (pow_lt_pow_right₀ hgt hmn_lt))
    · exact absurd hnorm_pow (ne_of_gt (pow_lt_pow_right₀ hgt hnm_lt))

/-- **Lemma 7 (`lem:difference`, complex form)**:
If `A, B : Matrix (Fin k) (Fin k) ℂ` satisfy `‖A‖_F² ≤ k`, `‖B‖_F² ≤ k`, every eigenvalue of `A`
is `0` or has modulus `1`, `k - Δ ≤ stableRank A`, and `(A - B).rank ≤ Δ`, then
`√(‖A - B‖_F²) ≤ (2 + √5) * √Δ`. -/
theorem difference_frobenius_le_complex {k Δ : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℂ)
    (hA_frob : complexMatFrobSq A ≤ (k : ℝ))
    (hB_frob : complexMatFrobSq B ≤ (k : ℝ))
    (hA_eig : ∀ μ : ℂ, A.charpoly.IsRoot μ → μ = 0 ∨ ‖μ‖ = 1)
    (hA_srank : k - Δ ≤ stableRank A)
    (hdiff_rank : (A - B).rank ≤ Δ) :
    Real.sqrt (complexMatFrobSq (A - B)) ≤ (2 + Real.sqrt 5) * Real.sqrt (Δ : ℝ) := by
  classical
  obtain ⟨U, T, hU, hU', hT_eq, hT_tri⟩ := exists_unitary_upperTriangular A
  let D₀ : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i => T i i
  let N : Matrix (Fin k) (Fin k) ℂ := T - D₀
  have hT_split : T = D₀ + N := by simp [N]
  have hT_frob : complexMatFrobSq T = complexMatFrobSq A := by
    rw [hT_eq]; exact complexMatFrobSq_conj_unitary A U hU
  have hT_charpoly : T.charpoly = A.charpoly := by
    rw [hT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hdiag_norm : ∀ i : Fin k, T i i = 0 ∨ ‖T i i‖ = 1 := by
    intro i
    apply hA_eig (T i i)
    rw [← hT_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    let M := Matrix.diagonal (fun _ : Fin k => T i i) - T
    have hM_tri : M.BlockTriangular id := by
      intro r c hcr
      have hne : r ≠ c := ne_of_gt hcr
      simp [M, Matrix.diagonal_apply_ne _ hne, hT_tri hcr]
    change M.det = 0
    rw [Matrix.det_of_isUpperTriangular hM_tri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M])
  have hT_srank : stableRank T = stableRank A := by
    have hpow : T ^ k = Uᴴ * A ^ k * U := by
      have hgen : ∀ m : ℕ, T ^ m = Uᴴ * A ^ m * U := by
        intro m
        induction m with
        | zero => simp [hU]
        | succ m ih =>
          rw [pow_succ, pow_succ, ih, hT_eq]
          calc Uᴴ * A ^ m * U * (Uᴴ * A * U)
            _ = Uᴴ * A ^ m * (U * Uᴴ) * A * U := by simp [Matrix.mul_assoc]
            _ = Uᴴ * (A ^ m * A) * U := by rw [hU', Matrix.mul_one]; simp [Matrix.mul_assoc]
      exact hgen k
    unfold stableRank
    rw [hpow]
    apply le_antisymm
    · calc (Uᴴ * A ^ k * U).rank ≤ (Uᴴ * A ^ k).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (A ^ k).rank := Matrix.rank_mul_le_right _ _
    · have hback : A ^ k = U * (Uᴴ * A ^ k * U) * Uᴴ := by
        calc A ^ k = (U * Uᴴ) * A ^ k * (U * Uᴴ) := by rw [hU']; simp
          _ = U * (Uᴴ * A ^ k * U) * Uᴴ := by simp [Matrix.mul_assoc]
      calc (A ^ k).rank = (U * (Uᴴ * A ^ k * U) * Uᴴ).rank := by rw [← hback]
        _ ≤ (U * (Uᴴ * A ^ k * U)).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (Uᴴ * A ^ k * U).rank := Matrix.rank_mul_le_right _ _
  have hD₀_frob : complexMatFrobSq D₀ = ((Finset.univ.filter fun i : Fin k => T i i ≠ 0).card : ℝ) := by
    simp only [complexMatFrobSq, D₀]
    trans ∑ i : Fin k, ‖T i i‖ ^ 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hdiag_norm i with h0 | h1
      · simp [h0]
      · have hne : T i i ≠ 0 := fun h => by rw [h, norm_zero] at h1; norm_num at h1
        simp [hne, h1]
  have hT_pyth : complexMatFrobSq T = complexMatFrobSq D₀ + complexMatFrobSq N := by
    simp only [complexMatFrobSq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [D₀, N]
    · simp [D₀, N, Matrix.diagonal_apply_ne _ hij]
  have hD₀_ge : (k : ℝ) - (Δ : ℝ) ≤ complexMatFrobSq D₀ := by
    rw [hD₀_frob]
    have h1 : k - Δ ≤ (Finset.univ.filter fun i : Fin k => T i i ≠ 0).card :=
      hA_srank.trans (hT_srank ▸ stableRank_le_card_nonzero_diag_of_upperTriangular T hT_tri)
    have h2 : ((k - Δ : ℕ) : ℝ) ≤ ((Finset.univ.filter fun i : Fin k => T i i ≠ 0).card : ℝ) := by
      exact_mod_cast h1
    by_cases hle : Δ ≤ k
    · rwa [Nat.cast_sub hle] at h2
    · push Not at hle
      have : (k : ℝ) - (Δ : ℝ) ≤ 0 := by
        have : (k : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hle.le
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun i : Fin k => T i i ≠ 0).card]
  have hN_frob : complexMatFrobSq N ≤ (Δ : ℝ) := by
    linarith [hT_frob, hA_frob, hT_pyth, hD₀_ge]
  have hA_frob_ge : (k : ℝ) - (Δ : ℝ) ≤ complexMatFrobSq A := by
    linarith [hT_frob, hT_pyth, hD₀_ge, complexMatFrobSq_nonneg N]
  let A_D : Matrix (Fin k) (Fin k) ℂ := U * D₀ * Uᴴ
  let A_N : Matrix (Fin k) (Fin k) ℂ := U * N * Uᴴ
  have hA_eq : A = A_D + A_N := by
    calc A = U * (Uᴴ * A * U) * Uᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul,
            Matrix.mul_assoc, hU', Matrix.mul_one]
      _ = U * (D₀ + N) * Uᴴ := by rw [← hT_eq, hT_split]
      _ = A_D + A_N := by simp [A_D, A_N, Matrix.mul_add, Matrix.add_mul]
  have hAD_op : ∀ x : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin A_D x‖ ≤ ‖x‖ := by
    intro x
    have hiso : ∀ (V : Matrix (Fin k) (Fin k) ℂ), Vᴴ * V = 1 →
        ∀ y : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin V y‖ = ‖y‖ := by
      intro V hV y
      have hsq : ‖Matrix.toEuclideanLin V y‖ ^ 2 = ‖y‖ ^ 2 := by
        have h1 : ((‖Matrix.toEuclideanLin V y‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (Matrix.toEuclideanLin V y) (Matrix.toEuclideanLin V y) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : ((‖y‖ ^ 2 : ℝ) : ℂ) = inner ℂ y y := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have heq : inner ℂ (Matrix.toEuclideanLin V y) (Matrix.toEuclideanLin V y) = inner ℂ y y := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
          rw [dotProduct_comm, dotProduct_comm (y.ofLp)]
          change star (V *ᵥ y.ofLp) ⬝ᵥ (V *ᵥ y.ofLp) = star y.ofLp ⬝ᵥ y.ofLp
          rw [dotProduct_conjTranspose_mulVec_local, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
        exact Complex.ofReal_injective (h1.trans (heq.trans h2.symm))
      nlinarith [norm_nonneg (Matrix.toEuclideanLin V y), norm_nonneg y]
    have hD_le : ∀ y : EuclideanSpace ℂ (Fin k), ‖Matrix.toEuclideanLin D₀ y‖ ≤ ‖y‖ := by
      intro y
      have hsq : ‖Matrix.toEuclideanLin D₀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun i _ => ?_
        have happ : (Matrix.toEuclideanLin D₀ y) i = T i i * y i := by
          simp [D₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        rw [happ, norm_mul, mul_pow]
        have hTi : ‖T i i‖ ^ 2 ≤ 1 := by
          rcases hdiag_norm i with h0 | h1
          · simp [h0]
          · simp [h1]
        nlinarith [sq_nonneg ‖y i‖]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin D₀ y), norm_nonneg y]
    calc ‖Matrix.toEuclideanLin A_D x‖
      _ = ‖Matrix.toEuclideanLin U (Matrix.toEuclideanLin D₀ (Matrix.toEuclideanLin Uᴴ x))‖ := by
          dsimp only [A_D]; rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      _ = ‖Matrix.toEuclideanLin D₀ (Matrix.toEuclideanLin Uᴴ x)‖ := hiso U hU _
      _ ≤ ‖Matrix.toEuclideanLin Uᴴ x‖ := hD_le _
      _ = ‖x‖ := hiso Uᴴ (by simpa using hU') x
  have hAN_frob : complexMatFrobSq A_N ≤ (Δ : ℝ) := by
    have h1 : complexMatFrobSq A_N = complexMatFrobSq N := by
      have := complexMatFrobSq_conj_unitary N Uᴴ (by simpa using hU')
      simpa [A_N] using this
    rw [h1]; exact hN_frob
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin k)) := LinearMap.ker (Matrix.toEuclideanLin (A - B))
  let dK := Module.finrank ℂ K
  let dKp := Module.finrank ℂ Kᗮ
  have hd_add : dK + dKp = k := by
    have := Submodule.finrank_add_finrank_orthogonal K
    simpa [dK, dKp, finrank_euclideanSpace_fin] using this
  have hdKp_le : dKp ≤ Δ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin (A - B))
    rw [finrank_euclideanSpace_fin] at hrn
    have hrange_eq : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (A - B))) = (A - B).rank := by
      let e := (EuclideanSpace.equiv (Fin k) ℂ).toLinearEquiv
      have hcomp : Matrix.toEuclideanLin (A - B) = e.symm.toLinearMap ∘ₗ (A - B).mulVecLin ∘ₗ e.toLinearMap := by
        ext x i; rfl
      rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
        LinearEquiv.range, Submodule.map_top, LinearEquiv.finrank_map_eq]
      exact Matrix.finrank_range_mulVecLin (A - B)
    have hdK_eq : dK = Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (A - B))) := rfl
    omega
  let bK : OrthonormalBasis (Fin dK) ℂ K := stdOrthonormalBasis ℂ K
  let bKp : OrthonormalBasis (Fin dKp) ℂ Kᗮ := stdOrthonormalBasis ℂ Kᗮ
  let eSum : Fin dK ⊕ Fin dKp ≃ Fin k :=
    finSumFinEquiv.trans (Fin.castOrderIso hd_add).toEquiv
  let bFun : Fin k → EuclideanSpace ℂ (Fin k) := fun idx =>
    match eSum.symm idx with
    | Sum.inl i => (bK i : EuclideanSpace ℂ (Fin k))
    | Sum.inr j => (bKp j : EuclideanSpace ℂ (Fin k))
  have hb_orth : Orthonormal ℂ bFun := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [bFun]
    cases hi : eSum.symm i with
    | inl i' =>
      cases hj : eSum.symm j with
      | inl j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; apply eSum.symm.injective; rw [hi, hj]
        simp only [hij]
        exact orthonormal_iff_ite.mp bK.orthonormal i' j'
      | inr j' =>
        have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        rw [ite_eq_right hne]
        exact (Submodule.mem_orthogonal K _).mp (bKp j').2 _ (bK i').2
    | inr i' =>
      cases hj : eSum.symm j with
      | inl j' =>
        have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        rw [ite_eq_right hne]
        exact (Submodule.mem_orthogonal' K _).mp (bKp i').2 _ (bK j').2
      | inr j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; apply eSum.symm.injective; rw [hi, hj]
        simp only [hij]
        exact orthonormal_iff_ite.mp bKp.orthonormal i' j'
  let b : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])
  have hb_apply : ∀ idx, b idx = bFun idx := fun idx => by simp [b]
  have hb_inl : ∀ i : Fin dK, b (eSum (Sum.inl i)) = (bK i : EuclideanSpace ℂ (Fin k)) := fun i => by
    rw [hb_apply]; dsimp only [bFun]; rw [Equiv.symm_apply_apply]
  have hb_inr : ∀ j : Fin dKp, b (eSum (Sum.inr j)) = (bKp j : EuclideanSpace ℂ (Fin k)) := fun j => by
    rw [hb_apply]; dsimp only [bFun]; rw [Equiv.symm_apply_apply]
  have hsum_split : ∀ M : Matrix (Fin k) (Fin k) ℂ,
      complexMatFrobSq M =
        (∑ i : Fin dK, ‖Matrix.toEuclideanLin M (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2) +
        (∑ j : Fin dKp, ‖Matrix.toEuclideanLin M (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2) := by
    intro M
    rw [complexMatFrobSq_eq_sum_onb M b, ← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    have h1 : (∑ i : Fin dK, ‖Matrix.toEuclideanLin M (b (eSum (Sum.inl i)))‖ ^ 2) =
        ∑ i : Fin dK, ‖Matrix.toEuclideanLin M (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hb_inl i]
    have h2 : (∑ j : Fin dKp, ‖Matrix.toEuclideanLin M (b (eSum (Sum.inr j)))‖ ^ 2) =
        ∑ j : Fin dKp, ‖Matrix.toEuclideanLin M (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hb_inr j]
    rw [h1, h2]
  let sA_Kp : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2
  let sAD_Kp : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2
  let sAN_Kp : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2
  have hsAD_le : sAD_Kp ≤ (Δ : ℝ) := by
    calc sAD_Kp ≤ ∑ _j : Fin dKp, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := hAD_op (bKp j : EuclideanSpace ℂ (Fin k))
          have hnorm : ‖(bKp j : EuclideanSpace ℂ (Fin k))‖ = 1 := bKp.orthonormal.1 j
          rw [hnorm] at h1
          nlinarith [norm_nonneg (Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k)))]
      _ = (dKp : ℝ) := by simp
      _ ≤ (Δ : ℝ) := by exact_mod_cast hdKp_le
  have hsAN_le : sAN_Kp ≤ (Δ : ℝ) := by
    have hsplit := hsum_split A_N
    have hnn : 0 ≤ ∑ i : Fin dK, ‖Matrix.toEuclideanLin A_N (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hAN_frob]
  have hsA_Kp_le : Real.sqrt sA_Kp ≤ 2 * Real.sqrt (Δ : ℝ) := by
    have hsq : sA_Kp ≤ (Real.sqrt sAD_Kp + Real.sqrt sAN_Kp) ^ 2 := by
      let cross : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k))‖ *
          ‖Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k))‖
      have hnn2 : 0 ≤ sAD_Kp := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn3 : 0 ≤ sAN_Kp := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hcs : cross ≤ Real.sqrt sAD_Kp * Real.sqrt sAN_Kp := by
        have hcs2 : cross ^ 2 ≤ sAD_Kp * sAN_Kp :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j : Fin dKp => ‖Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k))‖)
            (fun j : Fin dKp => ‖Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k))‖)
        have hsq_rhs : (Real.sqrt sAD_Kp * Real.sqrt sAN_Kp) ^ 2 = sAD_Kp * sAN_Kp := by
          rw [mul_pow, Real.sq_sqrt hnn2, Real.sq_sqrt hnn3]
        exact le_of_sq_le_sq (hsq_rhs.symm ▸ hcs2) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hterm : sA_Kp ≤ sAD_Kp + 2 * cross + sAN_Kp := by
        simp only [sA_Kp, sAD_Kp, sAN_Kp, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hadd : Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k)) =
            Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k)) +
            Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k)) := by
          rw [hA_eq, map_add]; rfl
        rw [hadd]
        have htri := norm_add_le
          (Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k)))
          (Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k)))
        nlinarith [norm_nonneg (Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k))),
          norm_nonneg (Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k))),
          norm_nonneg (Matrix.toEuclideanLin A_D (bKp j : EuclideanSpace ℂ (Fin k)) +
            Matrix.toEuclideanLin A_N (bKp j : EuclideanSpace ℂ (Fin k)))]
      have hsq_sum : sAD_Kp + 2 * (Real.sqrt sAD_Kp * Real.sqrt sAN_Kp) + sAN_Kp =
          (Real.sqrt sAD_Kp + Real.sqrt sAN_Kp) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hnn2, Real.sq_sqrt hnn3]; ring
      linarith
    calc Real.sqrt sA_Kp ≤ Real.sqrt ((Real.sqrt sAD_Kp + Real.sqrt sAN_Kp) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt sAD_Kp + Real.sqrt sAN_Kp :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt (Δ : ℝ) + Real.sqrt (Δ : ℝ) :=
          add_le_add (Real.sqrt_le_sqrt hsAD_le) (Real.sqrt_le_sqrt hsAN_le)
      _ = 2 * Real.sqrt (Δ : ℝ) := by ring
  have hsA_Kp_sq : sA_Kp ≤ 4 * (Δ : ℝ) := by
    have hnn : 0 ≤ sA_Kp := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsA_Kp_le 2
    rw [Real.sq_sqrt hnn, mul_pow, Real.sq_sqrt (Nat.cast_nonneg Δ)] at h1
    linarith
  have hAB_on_K : ∀ i : Fin dK,
      Matrix.toEuclideanLin B (bK i : EuclideanSpace ℂ (Fin k)) =
      Matrix.toEuclideanLin A (bK i : EuclideanSpace ℂ (Fin k)) := by
    intro i
    have hmem : (bK i : EuclideanSpace ℂ (Fin k)) ∈ K := (bK i).2
    have h0 : Matrix.toEuclideanLin (A - B) (bK i : EuclideanSpace ℂ (Fin k)) = 0 := hmem
    have hsub : Matrix.toEuclideanLin A (bK i : EuclideanSpace ℂ (Fin k)) -
        Matrix.toEuclideanLin B (bK i : EuclideanSpace ℂ (Fin k)) = 0 := by
      simpa [map_sub] using h0
    exact (sub_eq_zero.mp hsub).symm
  let sB_Kp : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2
  have hsB_Kp_sq : sB_Kp ≤ 5 * (Δ : ℝ) := by
    have hA_split := hsum_split A
    have hB_split := hsum_split B
    have hK_eq : (∑ i : Fin dK, ‖Matrix.toEuclideanLin B (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2) =
        (∑ i : Fin dK, ‖Matrix.toEuclideanLin A (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ => by rw [hAB_on_K i]
    linarith [hA_frob_ge, hB_frob, hsA_Kp_sq]
  have hsB_Kp_le : Real.sqrt sB_Kp ≤ Real.sqrt 5 * Real.sqrt (Δ : ℝ) := by
    calc Real.sqrt sB_Kp ≤ Real.sqrt (5 * (Δ : ℝ)) := Real.sqrt_le_sqrt hsB_Kp_sq
      _ = Real.sqrt 5 * Real.sqrt (Δ : ℝ) := Real.sqrt_mul (by norm_num) (Δ : ℝ)
  have hdiff_eq : complexMatFrobSq (A - B) =
      ∑ j : Fin dKp, ‖Matrix.toEuclideanLin (A - B) (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2 := by
    rw [hsum_split (A - B)]
    have hK0 : (∑ i : Fin dK, ‖Matrix.toEuclideanLin (A - B) (bK i : EuclideanSpace ℂ (Fin k))‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : Matrix.toEuclideanLin (A - B) (bK i : EuclideanSpace ℂ (Fin k)) = 0 := (bK i).2
      rw [h0, norm_zero, zero_pow (by norm_num)]
    rw [hK0, zero_add]
  have hdiff_sq : complexMatFrobSq (A - B) ≤ (Real.sqrt sA_Kp + Real.sqrt sB_Kp) ^ 2 := by
    rw [hdiff_eq]
    let cross : ℝ := ∑ j : Fin dKp, ‖Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k))‖ *
        ‖Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k))‖
    have hnn2 : 0 ≤ sA_Kp := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn3 : 0 ≤ sB_Kp := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : cross ≤ Real.sqrt sA_Kp * Real.sqrt sB_Kp := by
      have hcs2 : cross ^ 2 ≤ sA_Kp * sB_Kp :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j : Fin dKp => ‖Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k))‖)
          (fun j : Fin dKp => ‖Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k))‖)
      have hsq_rhs : (Real.sqrt sA_Kp * Real.sqrt sB_Kp) ^ 2 = sA_Kp * sB_Kp := by
        rw [mul_pow, Real.sq_sqrt hnn2, Real.sq_sqrt hnn3]
      exact le_of_sq_le_sq (hsq_rhs.symm ▸ hcs2) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hterm : (∑ j : Fin dKp, ‖Matrix.toEuclideanLin (A - B) (bKp j : EuclideanSpace ℂ (Fin k))‖ ^ 2) ≤
        sA_Kp + 2 * cross + sB_Kp := by
      simp only [sA_Kp, sB_Kp, cross, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsub : Matrix.toEuclideanLin (A - B) (bKp j : EuclideanSpace ℂ (Fin k)) =
          Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k)) -
          Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k)) := by
        rw [map_sub]; rfl
      rw [hsub]
      have htri := norm_sub_le
        (Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k)))
        (Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k)))
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k))),
        norm_nonneg (Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k))),
        norm_nonneg (Matrix.toEuclideanLin A (bKp j : EuclideanSpace ℂ (Fin k)) -
          Matrix.toEuclideanLin B (bKp j : EuclideanSpace ℂ (Fin k)))]
    have hsq_sum : sA_Kp + 2 * (Real.sqrt sA_Kp * Real.sqrt sB_Kp) + sB_Kp =
        (Real.sqrt sA_Kp + Real.sqrt sB_Kp) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hnn2, Real.sq_sqrt hnn3]; ring
    linarith
  calc Real.sqrt (complexMatFrobSq (A - B))
    _ ≤ Real.sqrt ((Real.sqrt sA_Kp + Real.sqrt sB_Kp) ^ 2) := Real.sqrt_le_sqrt hdiff_sq
    _ = Real.sqrt sA_Kp + Real.sqrt sB_Kp :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ ≤ 2 * Real.sqrt (Δ : ℝ) + Real.sqrt 5 * Real.sqrt (Δ : ℝ) :=
        add_le_add hsA_Kp_le hsB_Kp_le
    _ = (2 + Real.sqrt 5) * Real.sqrt (Δ : ℝ) := by ring

/-- **Lemma 7 (`lem:difference`, real form)** for matrices in a finite return monoid in John position. -/
theorem difference_frobenius_le_real {k Δ : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ)
    (hA_frob : frobeniusNormSq (Matrix.toEuclideanLin A) ≤ (k : ℝ))
    (hB_frob : frobeniusNormSq (Matrix.toEuclideanLin B) ≤ (k : ℝ))
    (hA_fin : (Set.range fun n : ℕ => A ^ n).Finite)
    (hA_srank : k - Δ ≤ stableRank A)
    (hdiff_rank : (A - B).rank ≤ Δ) :
    Real.sqrt (frobeniusNormSq (Matrix.toEuclideanLin (A - B))) ≤
      (2 + Real.sqrt 5) * Real.sqrt (Δ : ℝ) := by
  let f : ℝ →+* ℂ := algebraMap ℝ ℂ
  let Aℂ := A.map f
  let Bℂ := B.map f
  have hA_frobℂ : complexMatFrobSq Aℂ ≤ (k : ℝ) := by
    rwa [← frobeniusNormSq_eq_complexMatFrobSq A]
  have hB_frobℂ : complexMatFrobSq Bℂ ≤ (k : ℝ) := by
    rwa [← frobeniusNormSq_eq_complexMatFrobSq B]
  have hpow_map : ∀ n : ℕ, Aℂ ^ n = (A ^ n).map f := by
    intro n
    induction n with
    | zero => simp [Aℂ, Matrix.map_one]
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
  have hA_finℂ : (Set.range fun n : ℕ => Aℂ ^ n).Finite := by
    have hsub : (Set.range fun n : ℕ => Aℂ ^ n) ⊆
        (fun X => X.map f) '' Set.range (fun n : ℕ => A ^ n) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨A ^ n, ⟨n, rfl⟩, (hpow_map n).symm⟩
    exact (hA_fin.image _).subset hsub
  have hA_srankℂ : k - Δ ≤ stableRank Aℂ := by
    unfold stableRank
    rw [hpow_map k, rank_map_field]
    exact hA_srank
  have hdiff_rankℂ : (Aℂ - Bℂ).rank ≤ Δ := by
    have hsub : Aℂ - Bℂ = (A - B).map f := by
      ext i j; simp [Aℂ, Bℂ]
    rw [hsub, rank_map_field]
    exact hdiff_rank
  have hdiff_frob : frobeniusNormSq (Matrix.toEuclideanLin (A - B)) = complexMatFrobSq (Aℂ - Bℂ) := by
    rw [frobeniusNormSq_eq_complexMatFrobSq (A - B)]
    congr 1; ext i j; simp [Aℂ, Bℂ, f]
  rw [hdiff_frob]
  exact difference_frobenius_le_complex Aℂ Bℂ hA_frobℂ hB_frobℂ
    (eigenvalue_zero_or_norm_one_of_finite_powers Aℂ hA_finℂ) hA_srankℂ hdiff_rankℂ

end DifferenceBound

end ShorterSubexpMortality

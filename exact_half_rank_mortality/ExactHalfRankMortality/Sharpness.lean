module

public import ExactHalfRankMortality.Attainment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Sharpness Examples, Synchronization, and Two-Generator Failure at Complex Rank 1

This module formalizes Section 2's explicit real rank-1 example and Section 7 (*Sharpness of the scope*)
of *Exact mortality at half rank* (public revision r4):
- **Section 2 real rank-1 extremum (`example_real_rank_one_dim2`)**:
  On `ℝ²`, `U = !![1, -1; 1, 0]` (`U⁶ = 1`) and `H = !![1, 0; 0, 0]` generate a finite
  mortal monoid with `leastPosRank = 1` and `shortestZeroLen = 4` (attained by `H * U² * H`).
- **Section 7 direct-sum synchronization (`direct_sum_synchronization`)**:
  Given a line action on `𝕜^k` with unit letters permuting `n` labelled lines and a rank-1
  reset onto `start` killing `target`, if the permutations are even and `m_𝕜(s) + 2 ≥ n`,
  synchronizing with a balanced Section 5 construction at rank `s` gives a finite mortal
  monoid of dimension `k + 2 * s`, least positive rank `s + 1`, and the same `ℓ₀`.
- **Complex first excess at odd rank (`complex_excess_one_odd_rank`)**:
  For every odd `r ≥ 3`, in dimension `d = 2 * r + 1` over `ℂ`, there exists a finite mortal
  monoid with `leastPosRank = r` and `shortestZeroLen = 7` (exceeding the balanced value `5`
  of Theorem 1, using the 3D icosahedral/5-fold rotation + half-turn + rank-1 reset `H B A⁴ H`).
- **Real excess two at odd rank (`real_excess_two_odd_rank`)**:
  For every odd `r ≥ 3`, in dimension `d = 2 * r + 2` over `ℝ`, there exists a finite mortal
  monoid with `leastPosRank = r` and `shortestZeroLen = 5` (exceeding the value `4` of
  dimensions `2 * r` and `2 * r + 1`, using the 4D scalar permutations `(1 2 3)`, `(2 3 4)`
  and reset `e₁ (e₁* + e₂* + e₃*)`).
- **Three generators needed at complex rank 1 (`complex_rank_one_needs_three_generators`)**:
  In dimension `d = 2` over `ℂ`, any finite mortal alphabet `G` of size `G.card ≤ 2` with
  `leastPosRank G = 1` has `shortestZeroLen G ≤ 4` (so attaining `5 = 2 * v2 1 + 5` requires
  `3` supplied matrices).
-/

set_option autoImplicit false

namespace ExactHalfRankMortality

open Matrix Real

section Section2Example

/-- The Section 2 real `2 × 2` rotation/order-6 matrix `U = [[1, -1], [1, 0]]`. -/
def sec2U : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 0]

/-- The Section 2 real `2 × 2` rank-1 projection `H = [[1, 0], [0, 0]]`. -/
def sec2H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private lemma sec2U_pow_six : sec2U ^ 6 = 1 := by
  have h2 : sec2U * sec2U = !![0, -1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : sec2U ^ 3 = -1 := by
    rw [pow_succ, pow_two, h2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  calc sec2U ^ 6 = sec2U ^ (3 * 2) := rfl
    _ = (sec2U ^ 3) ^ 2 := pow_mul sec2U 3 2
    _ = (-1) ^ 2 := by rw [h3]
    _ = 1 := by norm_num

private lemma sec2H_rank : sec2H.rank = 1 := by
  have hne : sec2H ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num [sec2H] at h00
  have hle : sec2H.rank ≤ 1 := by
    let c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun i _ => if i = 0 then (1 : ℝ) else 0)
    let r : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of (fun _ j => if j = 0 then (1 : ℝ) else 0)
    have hcol : sec2H = c * r := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [sec2H, c, r, Matrix.mul_apply]
    rw [hcol]
    calc (c * r).rank ≤ c.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width _
      _ = 1 := by simp
  have hpos : 0 < sec2H.rank := by
    rw [← Matrix.finrank_range_mulVecLin]
    refine Nat.pos_of_ne_zero fun h => hne ?_
    ext i j
    have hbot : LinearMap.range sec2H.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    have hmem : sec2H.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := by
      rw [← hbot]; exact LinearMap.mem_range_self _ _
    simp only [Submodule.mem_bot, funext_iff] at hmem
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hmem i
  omega

private lemma sec2H_mul_sec2U_pow_mul_sec2H (k : Fin 6) :
    sec2H * sec2U ^ k.1 * sec2H = 0 ∨
      ∃ b : Bool, sec2H * sec2U ^ k.1 * sec2H = (if b then (1 : ℝ) else -1) • sec2H := by
  have hU0 : sec2U ^ 0 = 1 := pow_zero _
  have hU1 : sec2U ^ 1 = sec2U := pow_one _
  have hU2 : sec2U ^ 2 = !![0, -1; 1, -1] := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU3 : sec2U ^ 3 = -1 := by
    rw [pow_succ, hU2]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU4 : sec2U ^ 4 = -sec2U := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hU3]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2U]
  have hU5 : sec2U ^ 5 = -(sec2U ^ 2) := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hU3]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num
  fin_cases k
  · right; refine ⟨true, ?_⟩; rw [hU0]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, Matrix.mul_apply, Fin.sum_univ_two]
  · right; refine ⟨true, ?_⟩; rw [hU1]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  · left; rw [hU2]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, Matrix.mul_apply, Fin.sum_univ_two]
  · right; refine ⟨false, ?_⟩; rw [hU3]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, Matrix.mul_apply, Fin.sum_univ_two]
  · right; refine ⟨false, ?_⟩; rw [hU4]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, sec2U, Matrix.mul_apply, Fin.sum_univ_two]
  · left; rw [hU5, hU2]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [sec2H, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sec2U_pow_mod_six (n : ℕ) : sec2U ^ n = sec2U ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, sec2U_pow_six, one_pow, one_mul]

private def sec2Set : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  {0} ∪ Set.range (fun a : Fin 6 => sec2U ^ a.1) ∪
    Set.range (fun p : Bool × Fin 6 × Fin 6 =>
      (if p.1 then (1 : ℝ) else -1) • (sec2U ^ p.2.1.1 * sec2H * sec2U ^ p.2.2.1))

private lemma sec2Set_mul {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ sec2Set) (hB : B ∈ sec2Set) :
    A * B ∈ sec2Set := by
  have hpow : ∀ a b : Fin 6, ∃ c : Fin 6, sec2U ^ a.1 * sec2U ^ b.1 = sec2U ^ c.1 := fun a b =>
    ⟨⟨(a.1 + b.1) % 6, Nat.mod_lt _ (by decide)⟩, by rw [← pow_add, sec2U_pow_mod_six]⟩
  rcases hA with (rfl | ⟨a, rfl⟩) | ⟨⟨s1, a, b⟩, rfl⟩
  · simp only [zero_mul]; left; left; rfl
  · rcases hB with (rfl | ⟨c, rfl⟩) | ⟨⟨s2, c, d⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · obtain ⟨e, he⟩ := hpow a c
      left; right; exact ⟨e, he.symm⟩
    · obtain ⟨e, he⟩ := hpow a c
      right; refine ⟨(s2, e, d), ?_⟩
      dsimp only
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.mul_assoc]
  · rcases hB with (rfl | ⟨c, rfl⟩) | ⟨⟨s2, c, d⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · obtain ⟨e, he⟩ := hpow b c
      right; refine ⟨(s1, a, e), ?_⟩
      dsimp only
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, he, ← Matrix.mul_assoc]
    · obtain ⟨e, he⟩ := hpow b c
      have hmid : (sec2U ^ a.1 * sec2H * sec2U ^ b.1) * (sec2U ^ c.1 * sec2H * sec2U ^ d.1) =
          sec2U ^ a.1 * (sec2H * sec2U ^ e.1 * sec2H) * sec2U ^ d.1 := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (sec2U ^ b.1) (sec2U ^ c.1), he]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmid]
      rcases sec2H_mul_sec2U_pow_mul_sec2H e with h0 | ⟨s3, hs3⟩
      · rw [h0]; simp; left; left; rfl
      · rw [hs3, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        right
        refine ⟨((s1 == s2) == s3, a, d), ?_⟩
        cases s1 <;> cases s2 <;> cases s3 <;> norm_num

private lemma sec2_short_words_nonzero (l : List (Matrix (Fin 2) (Fin 2) ℝ))
    (hl : ∀ A ∈ l, A ∈ ({sec2U, sec2H} : Set (Matrix (Fin 2) (Fin 2) ℝ)))
    (hll : l.length ≤ 3) : evalMatWord l ≠ 0 := by
  intro hev
  have hentries : evalMatWord l 0 0 = 0 ∧ evalMatWord l 0 1 = 0 ∧
      evalMatWord l 1 0 = 0 ∧ evalMatWord l 1 1 = 0 := by
    rw [hev]; simp
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l'⟩⟩⟩⟩
  · simp at hentries
  · rcases hl a (by simp) with rfl | rfl <;>
      norm_num [sec2U, sec2H] at hentries
  · rcases hl a (by simp) with rfl | rfl <;>
      rcases hl b (by simp) with rfl | rfl <;>
      norm_num [sec2U, sec2H, Matrix.mul_apply, Fin.sum_univ_two] at hentries
  · rcases hl a (by simp) with rfl | rfl <;>
      rcases hl b (by simp) with rfl | rfl <;>
      rcases hl c (by simp) with rfl | rfl <;>
      norm_num [sec2U, sec2H, Matrix.mul_apply, Fin.sum_univ_two] at hentries
  · simp only [List.length_cons] at hll; omega

/-- **Section 2 real rank-1 extremum (`ℓ₀ = 4`)**:
`{sec2U, sec2H}` generates a finite mortal monoid on `ℝ²` with `leastPosRank = 1` and
`shortestZeroLen = 4` (shortest zero word `[sec2H, sec2U, sec2U, sec2H]` evaluating to `H * U² * H = 0`). -/
theorem example_real_rank_one_dim2 :
    let G : Set (Matrix (Fin 2) (Fin 2) ℝ) := {sec2U, sec2H}
    IsMortalMonoid G ∧ leastPosRank G = 1 ∧ shortestZeroLen G = 4 := by
  intro G
  have hS_fin : sec2Set.Finite :=
    ((Set.finite_singleton 0).union (Set.finite_range _)).union (Set.finite_range _)
  have hS_one : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ sec2Set := by
    left; right; exact ⟨0, by simp⟩
  have hG_sub_S : ∀ M ∈ G, M ∈ sec2Set := by
    intro M hM
    rcases hM with rfl | rfl
    · left; right; exact ⟨1, by simp⟩
    · right; refine ⟨(true, 0, 0), by simp⟩
  have hmon_sub_S : (MatGenMonoid G : Set (Matrix (Fin 2) (Fin 2) ℝ)) ⊆ sec2Set := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx => exact hG_sub_S x hx
    | one => exact hS_one
    | mul x y _ _ hx hy => exact sec2Set_mul hx hy
  have hfin : Set.Finite (MatGenMonoid G : Set (Matrix (Fin 2) (Fin 2) ℝ)) :=
    hS_fin.subset hmon_sub_S
  let w0 : List (Matrix (Fin 2) (Fin 2) ℝ) := [sec2H, sec2U, sec2U, sec2H]
  have hw0_mem : ∀ A ∈ w0, A ∈ G := by
    intro A hA
    simp only [w0, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl <;> simp [G]
  have hw0_eval : evalMatWord w0 = 0 := by
    simp only [w0, evalMatWord_cons, evalMatWord_nil, one_mul]
    have h2 := sec2H_mul_sec2U_pow_mul_sec2H 2
    rcases h2 with h | ⟨b, h⟩
    · simpa [pow_two, Matrix.mul_assoc] using h
    · exfalso; have h00 := congr_fun (congr_fun h 0) 0
      cases b <;> norm_num [sec2H, sec2U, pow_two, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ MatGenMonoid G := by
    rw [← hw0_eval]
    exact evalMatWord_mem_matGenMonoid hw0_mem
  have hmort : IsMortalMonoid G := ⟨hfin, hzero⟩
  have hH_mem : sec2H ∈ MatGenMonoid G := Submonoid.subset_closure (by simp [G])
  have hH_ne : sec2H ≠ 0 := by
    intro h; have h00 := congr_fun (congr_fun h 0) 0; norm_num [sec2H] at h00
  have hrank : leastPosRank G = 1 := by
    refine le_antisymm ((leastPosRank_le_rank hH_mem hH_ne).trans_eq sec2H_rank) ?_
    exact leastPosRank_pos (by decide) G
  have hlen_le : shortestZeroLen G ≤ 4 :=
    (shortestZeroLen_le_of_word hw0_mem hw0_eval).trans_eq (by simp [w0])
  have hlen_ge : 4 ≤ shortestZeroLen G := by
    obtain ⟨w, hw_mem, hw_len, hw_eval⟩ := exists_shortest_zero_word hzero
    rw [← hw_len]
    by_contra hlt
    exact sec2_short_words_nonzero w hw_mem (by omega) hw_eval
  exact ⟨hmort, hrank, le_antisymm hlen_le hlen_ge⟩

end Section2Example

section DirectSumSynchronization

/-- Data for a finite line action on `𝕜^k` with `n` labelled lines (`start ≠ target`)
and even permutations `P_a ∈ S_n` lifting to unit operators `U_a ∈ GL(k, 𝕜)` plus a rank-1
reset `H_line`, such that a word containing `H_line` is `0` iff some gap between successive
resets sends `start` to `target`. -/
structure LineActionData (𝕜 : Type*) [Field 𝕜] (k n : ℕ) where
  startLine : Fin n
  targetLine : Fin n
  start_ne_target : startLine ≠ targetLine
  numUnits : ℕ
  unitMat : Fin numUnits → Matrix (Fin k) (Fin k) 𝕜
  unitPerm : Fin numUnits → Equiv.Perm (Fin n)
  unitPerm_even : ∀ a, unitPerm a ∈ alternatingGroup (Fin n)
  resetMat : Matrix (Fin k) (Fin k) 𝕜
  reset_rank_one : resetMat.rank = 1
  monoid_finite : Set.Finite (MatGenMonoid (Set.insert resetMat (Set.range unitMat)) :
    Set (Matrix (Fin k) (Fin k) 𝕜))
  zero_mem : (0 : Matrix (Fin k) (Fin k) 𝕜) ∈
    MatGenMonoid (Set.insert resetMat (Set.range unitMat))
  /-- Exact characterization of zero words in the line action: a list of generator labels
  `Either (Fin numUnits) Unit` (`inl a` = `unitMat a`, `inr ()` = `resetMat`) evaluates to `0`
  iff it contains at least two resets with a unit-gap product sending `startLine` to `targetLine`. -/
  zero_word_iff : ∀ w : List (Fin numUnits ⊕ Unit),
    evalMatWord (w.map (Sum.elim unitMat (fun _ => resetMat))) = 0 ↔
      ∃ (pre : List (Fin numUnits ⊕ Unit)) (gap : List (Fin numUnits)) (_suf : List (Fin numUnits ⊕ Unit)),
        w = pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ _suf ∧
        (gap.foldl (fun p a => unitPerm a * p) 1) startLine = targetLine

private lemma rank_add_le_local {𝕜 : Type*} [Field 𝕜] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B : Matrix α β 𝕜) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ v)
  calc Module.finrank 𝕜 (LinearMap.range (A + B).mulVecLin)
      ≤ Module.finrank 𝕜 (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule 𝕜 (α → 𝕜)) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank 𝕜 (LinearMap.range A.mulVecLin) +
          Module.finrank 𝕜 (LinearMap.range B.mulVecLin) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _

private lemma rank_fromBlocks_diag_eq {𝕜 : Type*} [Field 𝕜] {k m : ℕ}
    (A : Matrix (Fin k) (Fin k) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) :
    (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
      (0 : Matrix (Fin m) (Fin k) 𝕜) B).rank = A.rank + B.rank := by
  have hA0 : (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
      (0 : Matrix (Fin m) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜)).rank = A.rank := by
    have h1 : Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜) =
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin k) 𝕜) * A *
          Matrix.fromCols (1 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr]
    have h2 : A = Matrix.fromCols (1 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜) *
        Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜) *
        Matrix.fromRows (1 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin k) 𝕜) := by
      ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    refine le_antisymm ?_ ?_
    · rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · conv_lhs => rw [h2]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h0B : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜)
      (0 : Matrix (Fin m) (Fin k) 𝕜) B).rank = B.rank := by
    have h1 : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) B =
        Matrix.fromRows (0 : Matrix (Fin k) (Fin m) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) * B *
          Matrix.fromCols (0 : Matrix (Fin m) (Fin k) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Matrix.fromRows_apply_inl,
          Matrix.fromRows_apply_inr]
    have h2 : B = Matrix.fromCols (0 : Matrix (Fin m) (Fin k) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) *
        Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin k) 𝕜) B *
        Matrix.fromRows (0 : Matrix (Fin k) (Fin m) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) := by
      ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
    refine le_antisymm ?_ ?_
    · rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · conv_lhs => rw [h2]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle : (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
      (0 : Matrix (Fin m) (Fin k) 𝕜) B).rank ≤ A.rank + B.rank := by
    have hsplit : Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) B =
        Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜) +
        Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin k) 𝕜) B := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
    rw [hsplit]
    exact (rank_add_le_local
      (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜))
      (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) 𝕜) (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) B)).trans_eq (by rw [hA0, h0B])
  have hge : A.rank + B.rank ≤ (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
      (0 : Matrix (Fin m) (Fin k) 𝕜) B).rank := by
    let ι₁ : (Fin k → 𝕜) →ₗ[𝕜] (Fin k ⊕ Fin m → 𝕜) :=
      { toFun := fun v => Sum.elim v 0
        map_add' := fun u v => by ext i; rcases i with i | i <;> simp
        map_smul' := fun c v => by ext i; rcases i with i | i <;> simp }
    let ι₂ : (Fin m → 𝕜) →ₗ[𝕜] (Fin k ⊕ Fin m → 𝕜) :=
      { toFun := fun w => Sum.elim 0 w
        map_add' := fun u v => by ext i; rcases i with i | i <;> simp
        map_smul' := fun c w => by ext i; rcases i with i | i <;> simp }
    have hι₁_inj : Function.Injective ι₁ := fun u v h => by
      ext i; exact congr_fun h (Sum.inl i)
    have hι₂_inj : Function.Injective ι₂ := fun u v h => by
      ext i; exact congr_fun h (Sum.inr i)
    let U₁ : Submodule 𝕜 (Fin k ⊕ Fin m → 𝕜) := Submodule.map ι₁ (LinearMap.range A.mulVecLin)
    let U₂ : Submodule 𝕜 (Fin k ⊕ Fin m → 𝕜) := Submodule.map ι₂ (LinearMap.range B.mulVecLin)
    have hU₁ : U₁ ≤ LinearMap.range (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) B).mulVecLin := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨Sum.elim v 0, ?_⟩
      ext i; rcases i with i | i <;>
        simp [ι₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hU₂ : U₂ ≤ LinearMap.range (Matrix.fromBlocks A (0 : Matrix (Fin k) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin k) 𝕜) B).mulVecLin := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 w, ?_⟩
      ext i; rcases i with i | i <;>
        simp [ι₂, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdisj : Disjoint U₁ U₂ := by
      rw [Submodule.disjoint_def]
      rintro x ⟨v, _, rfl⟩ ⟨w, _, hw⟩
      ext i; rcases i with i | i
      · exact congr_fun hw.symm (Sum.inl i)
      · simp [ι₁]
    have hfin1 : Module.finrank 𝕜 U₁ = Module.finrank 𝕜 (LinearMap.range A.mulVecLin) :=
      (Submodule.equivMapOfInjective ι₁ hι₁_inj (LinearMap.range A.mulVecLin)).symm.finrank_eq
    have hfin2 : Module.finrank 𝕜 U₂ = Module.finrank 𝕜 (LinearMap.range B.mulVecLin) :=
      (Submodule.equivMapOfInjective ι₂ hι₂_inj (LinearMap.range B.mulVecLin)).symm.finrank_eq
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, ← hfin1, ← hfin2,
      ← Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂,
      hdisj.eq_bot, finrank_bot, add_zero]
    exact Submodule.finrank_mono (sup_le hU₁ hU₂)
  exact le_antisymm hle hge

private lemma rank_pos_of_ne_zero {𝕜 : Type*} [Field 𝕜] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) 𝕜} (hM : M ≠ 0) : 0 < M.rank := by
  rw [← Matrix.finrank_range_mulVecLin]
  refine Nat.pos_of_ne_zero fun h => hM ?_
  ext i j
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  have hmem : M.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule 𝕜 (Fin d → 𝕜)) := by
    rw [← hbot]; exact LinearMap.mem_range_self _ _
  simp only [Submodule.mem_bot, funext_iff] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hmem i

private lemma list_map_inl_of_inr_not_mem_local {α : Type*} (w : List (α ⊕ Unit))
    (hw : Sum.inr () ∉ w) : ∃ l : List α, w = l.map Sum.inl := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    cases x with
    | inl a =>
      obtain ⟨l, rfl⟩ := ih (fun h => hw (List.mem_cons_of_mem _ h))
      exact ⟨a :: l, rfl⟩
    | inr u =>
      rcases u with ⟨⟩
      exact absurd List.mem_cons_self hw

private lemma evalMatWord_map_monoidHom_local {G : Type*} {𝕜 : Type*} [Semiring 𝕜] {d : ℕ}
    [Monoid G] (f : G →* Matrix (Fin d) (Fin d) 𝕜) (l : List G) :
    evalMatWord (l.map (fun x => f x)) = f (l.foldl (fun acc x => x * acc) 1) := by
  have hgen : ∀ (l : List G) (acc : G),
      evalMatWord (l.map (fun x => f x)) * f acc = f (l.foldl (fun a x => x * a) acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      simp only [List.map_cons, evalMatWord_cons, List.foldl_cons, mul_assoc, ← map_mul]
      exact ih (x * acc)
  simpa using hgen l 1

private lemma monoidHom_foldl_mul_local {G H : Type*} [Monoid G] [Monoid H]
    (f : G →* H) (l : List G) :
    f (l.foldl (fun acc x => x * acc) 1) = l.foldl (fun acc x => f x * acc) 1 := by
  have hgen : ∀ (l : List G) (acc : G),
      f (l.foldl (fun a x => x * a) acc) = l.foldl (fun a x => f x * a) (f acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x l ih =>
      intro acc
      simp only [List.foldl_cons, ← map_mul]
      exact ih (x * acc)
  simpa using hgen l 1

private lemma exists_list_map_of_mem_local {α β : Type*} {f : α → β} {l : List β}
    (hl : ∀ b ∈ l, ∃ a : α, f a = b) : ∃ l' : List α, l'.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    obtain ⟨a, rfl⟩ := hl b List.mem_cons_self
    obtain ⟨l', rfl⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: l', rfl⟩

private lemma list_map_append_pull {X Y : Type*} (g : X → Y) (l : List X) (a b : List Y)
    (h : l.map g = a ++ b) : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.map g = a ∧ l₂.map g = b := by
  refine ⟨l.take a.length, l.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · have ht := congrArg (List.take a.length) h
    rw [← List.map_take, List.take_left] at ht
    exact ht
  · have hd := congrArg (List.drop a.length) h
    rw [← List.map_drop, List.drop_left] at hd
    exact hd

private lemma list_map_sum_split {α β : Type*} (f : α → β)
    (w : List (α ⊕ Unit)) (preB : List (β ⊕ Unit)) (gapB : List β) (sufB : List (β ⊕ Unit))
    (hw : w.map (Sum.map f id) = preB ++ [Sum.inr ()] ++ gapB.map Sum.inl ++ [Sum.inr ()] ++ sufB) :
    ∃ (pre : List (α ⊕ Unit)) (gap : List α) (suf : List (α ⊕ Unit)),
      w = pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ suf ∧
      gap.map f = gapB := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hw
  obtain ⟨pre, r1, hw1, _, hr1⟩ := list_map_append_pull (Sum.map f id) w preB _ hw
  obtain ⟨u1, r2, hr1', hu1, hr2⟩ := list_map_append_pull (Sum.map f id) r1 [Sum.inr ()] _ hr1
  obtain ⟨gapS, r3, hr2', hgapS, hr3⟩ := list_map_append_pull (Sum.map f id) r2 (gapB.map Sum.inl) _ hr2
  obtain ⟨u2, suf, hr3', hu2, _⟩ := list_map_append_pull (Sum.map f id) r3 [Sum.inr ()] sufB hr3
  have hu1_eq : u1 = [Sum.inr ()] := by
    cases u1 with
    | nil => simp at hu1
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | inl _ => simp at hu1
        | inr u => cases u; rfl
      | cons _ _ => simp at hu1
  have hu2_eq : u2 = [Sum.inr ()] := by
    cases u2 with
    | nil => simp at hu2
    | cons x xs =>
      cases xs with
      | nil =>
        cases x with
        | inl _ => simp at hu2
        | inr u => cases u; rfl
      | cons _ _ => simp at hu2
  have hgap_pull : ∀ (l : List (α ⊕ Unit)) (gb : List β),
      l.map (Sum.map f id) = gb.map Sum.inl → ∃ gap : List α, l = gap.map Sum.inl ∧ gap.map f = gb := by
    intro l
    induction l with
    | nil =>
      intro gb h
      cases gb with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons _ _ => simp at h
    | cons x xs ih =>
      intro gb h
      cases gb with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        cases x with
        | inl a =>
          simp only [Sum.map_inl, Sum.inl.injEq] at h
          obtain ⟨gap', h1, h2⟩ := ih ys h.2
          exact ⟨a :: gap', by simp [h1], by simp [h.1, h2]⟩
        | inr _ => simp at h
  obtain ⟨gap, hgap1, hgap2⟩ := hgap_pull gapS gapB hgapS
  refine ⟨pre, gap, suf, ?_, hgap2⟩
  rw [hw1, hr1', hr2', hr3', hu1_eq, hu2_eq, hgap1]
  simp only [List.append_assoc]

/-- **Section 7 direct-sum synchronization lemma**:
Given `LineActionData 𝕜 k n`, an `s ≥ 1`, and `TypeACliffordData 𝕜 s m` with `m + 2 ≥ n`,
taking the direct sum of the line action on `𝕜^k` with lifts of `unitPerm a` on the `m + 2`
balanced planes on `𝕜^(2 * s)` (fixing unused labels) and the two resets produces a finite
mortal monoid on `𝕜^(k + 2 * s)` with `leastPosRank = s + 1` and the exact same
`shortestZeroLen` as the line action! -/
theorem direct_sum_synchronization {𝕜 : Type*} [RCLike 𝕜] {k n s m : ℕ}
    (hk : 0 < k) (hs : 0 < s) (hm : 0 < m) (hfit : n ≤ m + 2)
    (L : LineActionData 𝕜 k n)
    (C : TypeACliffordData 𝕜 s m) :
    ∃ G : Set (Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜),
      G.Finite ∧
      IsMortalMonoid G ∧
      leastPosRank G = s + 1 ∧
      shortestZeroLen G =
        shortestZeroLen (Set.insert L.resetMat (Set.range L.unitMat)) := by
  classical
  let _ := hk
  let B := balancedFrameLiftGroup hs hm C
  -- 1. Build embedding `ι : Fin n ↪ Fin (m + 2)` sending `L.startLine ↦ 0` and `L.targetLine ↦ Fin.last (m + 1)`.
  let ι0 : Fin n ↪ Fin (m + 2) := Fin.castLEEmb hfit
  let π1 : Equiv.Perm (Fin (m + 2)) := Equiv.swap (ι0 L.startLine) 0
  have hpi1_start : π1 (ι0 L.startLine) = 0 := Equiv.swap_apply_left _ _
  have hpi1_target_ne0 : π1 (ι0 L.targetLine) ≠ 0 := by
    rw [← hpi1_start]
    exact π1.injective.ne (ι0.injective.ne L.start_ne_target.symm)
  have hlast_ne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  let π2 : Equiv.Perm (Fin (m + 2)) := Equiv.swap (π1 (ι0 L.targetLine)) (Fin.last (m + 1))
  let ι : Fin n ↪ Fin (m + 2) := ι0.trans (π2 * π1).toEmbedding
  have hι_start : ι L.startLine = 0 := by
    simp only [ι, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply,
      hpi1_start, π2]
    exact Equiv.swap_apply_of_ne_of_ne hpi1_target_ne0.symm hlast_ne0.symm
  have hι_target : ι L.targetLine = Fin.last (m + 1) := by
    simp only [ι, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, π2]
    exact Equiv.swap_apply_left _ _
  -- 2. Lift each even `L.unitPerm a` via `ι` to `B.U`.
  let embEquiv : Fin n ≃ {x : Fin (m + 2) // x ∈ Set.range ι} := Equiv.ofInjective ι.1 ι.2
  let extHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + 2)) :=
    Equiv.Perm.extendDomainHom embEquiv
  have hι_emb : ∀ x : Fin n, ι x = (embEquiv x : Fin (m + 2)) := fun _ => rfl
  have hV_ex : ∀ a : Fin L.numUnits, ∃ u : B.U, B.perm u = extHom (L.unitPerm a) := by
    intro a
    refine B.exists_lift (extHom (L.unitPerm a)) ?_
    rw [Equiv.Perm.mem_alternatingGroup]
    change Equiv.Perm.sign ((L.unitPerm a).extendDomain embEquiv) = 1
    rw [Equiv.Perm.sign_extendDomain]
    exact Equiv.Perm.mem_alternatingGroup.mp (L.unitPerm_even a)
  choose V hV_perm using hV_ex
  have hfold_ext : ∀ gap : List (Fin L.numUnits),
      gap.foldl (fun p a => B.perm (V a) * p) 1 =
        extHom (gap.foldl (fun p a => L.unitPerm a * p) 1) := by
    intro gap
    have h1 : gap.foldl (fun p a => B.perm (V a) * p) 1 =
        (gap.map (fun a => extHom (L.unitPerm a))).foldl (fun p s => s * p) 1 := by
      rw [List.foldl_map]; congr 1; ext p a; rw [hV_perm a]
    have h2 : gap.map (fun a => extHom (L.unitPerm a)) = (gap.map L.unitPerm).map extHom := by
      simp [List.map_map]
    rw [h1, h2, List.foldl_map, ← monoidHom_foldl_mul_local extHom (gap.map L.unitPerm),
      List.foldl_map]
  -- 3. Direct sum block construction on `Fin (k + 2 * s)`.
  let syncBlock : Matrix (Fin k) (Fin k) 𝕜 → Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜 →
      Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜 :=
    fun X Y => (Matrix.fromBlocks X 0 0 Y).reindex finSumFinEquiv finSumFinEquiv
  have hsync_one : syncBlock 1 1 = 1 := by
    ext i j
    simp only [syncBlock, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one,
      Matrix.one_apply, Equiv.apply_eq_iff_eq]
  have hsync_mul : ∀ X1 X2 Y1 Y2,
      syncBlock (X1 * X2) (Y1 * Y2) = syncBlock X1 Y1 * syncBlock X2 Y2 := by
    intro X1 X2 Y1 Y2
    simp only [syncBlock, Matrix.reindex_apply]
    rw [Matrix.submatrix_mul_equiv (Matrix.fromBlocks X1 0 0 Y1) (Matrix.fromBlocks X2 0 0 Y2)
      finSumFinEquiv.symm finSumFinEquiv.symm finSumFinEquiv.symm, Matrix.fromBlocks_multiply]
    simp
  have hsync_zero_iff : ∀ X Y, syncBlock X Y = 0 ↔ X = 0 ∧ Y = 0 := by
    intro X Y
    constructor
    · intro h
      have h' : Matrix.fromBlocks X (0 : Matrix (Fin k) (Fin (2 * s)) 𝕜)
          (0 : Matrix (Fin (2 * s)) (Fin k) 𝕜) Y = 0 := by
        have h2 := congrArg (fun M : Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜 =>
          M.reindex finSumFinEquiv.symm finSumFinEquiv.symm) h
        simpa [syncBlock] using h2
      rw [← Matrix.fromBlocks_zero] at h'
      have hinj := Matrix.fromBlocks_inj.mp h'
      exact ⟨hinj.1, hinj.2.2.2⟩
    · rintro ⟨rfl, rfl⟩
      ext i j
      simp [syncBlock, Matrix.fromBlocks_zero]
  have hsync_rank : ∀ X Y, (syncBlock X Y).rank = X.rank + Y.rank := by
    intro X Y
    simp only [syncBlock, Matrix.rank_reindex]
    exact rank_fromBlocks_diag_eq X Y
  let genL : Fin L.numUnits ⊕ Unit → Matrix (Fin k) (Fin k) 𝕜 :=
    Sum.elim L.unitMat (fun _ => L.resetMat)
  let genB : Fin L.numUnits ⊕ Unit → Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜 :=
    Sum.elim (fun a => ((V a).1 : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜)) (fun _ => frameResetH s)
  let fB : B.U ⊕ Unit → Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜 :=
    Sum.elim (fun u => (u.1 : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜)) (fun _ => frameResetH s)
  let genG : Fin L.numUnits ⊕ Unit → Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜 :=
    fun x => syncBlock (genL x) (genB x)
  let G : Set (Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜) := Set.range genG
  let Lset : Set (Matrix (Fin k) (Fin k) 𝕜) := Set.insert L.resetMat (Set.range L.unitMat)
  let Bset : Set (Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜) :=
    Set.insert (frameResetH s) (Set.range (fun u : B.U => (u.1 : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜)))
  have hG_fin : G.Finite := Set.finite_range genG
  have hgenL_mem : ∀ x, genL x ∈ Lset := by
    intro x; cases x with
    | inl a => exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
    | inr _ => exact Set.mem_insert _ _
  have hgenB_mem : ∀ x, genB x ∈ Bset := by
    intro x; cases x with
    | inl a => exact Set.mem_insert_of_mem _ ⟨V a, rfl⟩
    | inr _ => exact Set.mem_insert _ _
  have hLset_eq : Lset = Set.range genL := by
    ext A; constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
    · rintro ⟨a | _, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
      · exact Set.mem_insert _ _
  have heval_sync : ∀ w : List (Fin L.numUnits ⊕ Unit),
      evalMatWord (w.map genG) = syncBlock (evalMatWord (w.map genL)) (evalMatWord (w.map genB)) := by
    intro w
    induction w with
    | nil => simp [hsync_one]
    | cons x w ih =>
      simp only [List.map_cons, evalMatWord_cons, ih, genG, ← hsync_mul]
  have hmon_sub : (MatGenMonoid G : Set (Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜)) ⊆
      Set.image2 syncBlock (MatGenMonoid Lset : Set (Matrix (Fin k) (Fin k) 𝕜))
        (MatGenMonoid Bset : Set (Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜)) := by
    intro M hM
    obtain ⟨w', hw', rfl⟩ := exists_word_of_mem_matGenMonoid hM
    have hw'_lift : ∀ A ∈ w', ∃ x : Fin L.numUnits ⊕ Unit, genG x = A := fun A hA => hw' A hA
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local hw'_lift
    rw [heval_sync]
    exact ⟨_, evalMatWord_mem_matGenMonoid (fun A hA => by
        rcases List.mem_map.mp hA with ⟨x, _, rfl⟩; exact hgenL_mem x),
      _, evalMatWord_mem_matGenMonoid (fun A hA => by
        rcases List.mem_map.mp hA with ⟨x, _, rfl⟩; exact hgenB_mem x), rfl⟩
  have hfin : Set.Finite (MatGenMonoid G : Set (Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜)) :=
    (L.monoid_finite.image2 syncBlock B.monoid_finite).subset hmon_sub
  -- 4. Synchronize zero words between `genL` and `genB`.
  have hsync_zero_word : ∀ w : List (Fin L.numUnits ⊕ Unit),
      evalMatWord (w.map genG) = 0 ↔ evalMatWord (w.map genL) = 0 := by
    intro w
    rw [heval_sync, hsync_zero_iff]
    by_cases hwin : Sum.inr () ∈ w
    · have hB_eq : w.map genB = (w.map (Sum.map V id)).map fB := by
        rw [List.map_map]; congr 1; ext x; cases x <;> rfl
      have hwinB : Sum.inr () ∈ w.map (Sum.map V id) := by
        rw [List.mem_map]; exact ⟨Sum.inr (), hwin, rfl⟩
      have hB_iff : evalMatWord (w.map genB) = 0 ↔ evalMatWord (w.map genL) = 0 := by
        rw [hB_eq, B.reset_word_zero_iff _ hwinB]
        change (∃ preB gapB sufB, _) ↔ evalMatWord (w.map (Sum.elim L.unitMat (fun _ => L.resetMat))) = 0
        rw [L.zero_word_iff w]
        constructor
        · rintro ⟨preB, gapB, sufB, hwB, hpermB⟩
          obtain ⟨pre, gap, suf, hw_eq, hgap_map⟩ := list_map_sum_split V w preB gapB sufB hwB
          refine ⟨pre, gap, suf, hw_eq, ?_⟩
          rw [← hgap_map, List.foldl_map, hfold_ext] at hpermB
          have h0 : extHom (gap.foldl (fun p a => L.unitPerm a * p) 1) (ι L.startLine) =
              ι L.targetLine := by
            simpa [hι_start, hι_target] using hpermB
          change (gap.foldl (fun p a => L.unitPerm a * p) 1).extendDomain embEquiv (ι L.startLine) =
            ι L.targetLine at h0
          rw [hι_emb L.startLine, Equiv.Perm.extendDomain_apply_image] at h0
          exact ι.injective (h0.trans (by rfl))
        · rintro ⟨pre, gap, suf, hw_eq, hpermL⟩
          refine ⟨pre.map (Sum.map V id), gap.map V, suf.map (Sum.map V id), ?_, ?_⟩
          · rw [hw_eq]
            simp [List.map_append, List.map_map, Function.comp_def]
          · rw [List.foldl_map, hfold_ext, ← hι_start, ← hι_target]
            change (gap.foldl (fun p a => L.unitPerm a * p) 1).extendDomain embEquiv (ι L.startLine) =
              ι L.targetLine
            rw [hι_emb L.startLine, Equiv.Perm.extendDomain_apply_image, ← hι_emb, hpermL]
      exact ⟨fun h => h.1, fun h => ⟨h, hB_iff.mpr h⟩⟩
    · have hL_ne : evalMatWord (w.map genL) ≠ 0 := by
        intro h0
        change evalMatWord (w.map (Sum.elim L.unitMat (fun _ => L.resetMat))) = 0 at h0
        rw [L.zero_word_iff w] at h0
        rcases h0 with ⟨pre, gap, suf, rfl, _⟩
        exact hwin (by simp)
      exact ⟨fun h => False.elim (hL_ne h.1), fun h => False.elim (hL_ne h)⟩
  -- 5. Mortality
  have hzero_mem : (0 : Matrix (Fin (k + 2 * s)) (Fin (k + 2 * s)) 𝕜) ∈ MatGenMonoid G := by
    obtain ⟨wL, hwL_mem, hwL_eval⟩ := exists_word_of_mem_matGenMonoid L.zero_mem
    have hwL_lift : ∀ A ∈ wL, ∃ x : Fin L.numUnits ⊕ Unit, genL x = A := by
      intro A hA; change A ∈ Set.range genL; rw [← hLset_eq]; exact hwL_mem A hA
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local hwL_lift
    have hw_eval : evalMatWord (w.map genG) = 0 := (hsync_zero_word w).mpr hwL_eval
    rw [← hw_eval]
    exact evalMatWord_mem_matGenMonoid fun A hA => by
      rcases List.mem_map.mp hA with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hmort : IsMortalMonoid G := ⟨hfin, hzero_mem⟩
  -- 6. `leastPosRank G = s + 1`
  have hframeH_rank : (frameResetH s : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜).rank = s := by
    rw [← B.frameCol_zero_mul_frameRow0]
    simpa [Matrix.mul_assoc] using B.frame_mid_rank 1
  have hreset_mem : genG (Sum.inr ()) ∈ MatGenMonoid G :=
    Submonoid.subset_closure ⟨Sum.inr (), rfl⟩
  have hreset_rank : (genG (Sum.inr ())).rank = s + 1 := by
    dsimp only [genG, genL, genB, Sum.elim_inr]
    rw [hsync_rank, L.reset_rank_one, hframeH_rank]
    omega
  have hreset_ne : genG (Sum.inr ()) ≠ 0 := by
    intro h
    rw [h, Matrix.rank_zero] at hreset_rank
    omega
  have hrank_le : leastPosRank G ≤ s + 1 :=
    (leastPosRank_le_rank hreset_mem hreset_ne).trans_eq hreset_rank
  have hrank_ge : s + 1 ≤ leastPosRank G := by
    have hne : {r : ℕ | 0 < r ∧ ∃ M ∈ MatGenMonoid G, M.rank = r}.Nonempty :=
      ⟨s + 1, by omega, genG (Sum.inr ()), hreset_mem, hreset_rank⟩
    obtain ⟨_, M, hM, hMr⟩ := Nat.sInf_mem hne
    have hlpr : leastPosRank G = M.rank := hMr.symm
    rw [hlpr]
    obtain ⟨w', hw', rfl⟩ := exists_word_of_mem_matGenMonoid hM
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local (fun A hA => hw' A hA)
    have hM_ne : evalMatWord (w.map genG) ≠ 0 := by
      intro h0
      rw [h0, Matrix.rank_zero] at hMr
      have := (Nat.sInf_mem hne).1
      omega
    rw [heval_sync, hsync_rank]
    by_cases hwin : Sum.inr () ∈ w
    · have hB_eq : w.map genB = (w.map (Sum.map V id)).map fB := by
        rw [List.map_map]; congr 1; ext x; cases x <;> rfl
      have hwinB : Sum.inr () ∈ w.map (Sum.map V id) := by
        rw [List.mem_map]; exact ⟨Sum.inr (), hwin, rfl⟩
      have hL_ne : evalMatWord (w.map genL) ≠ 0 := by
        intro hL0
        exact hM_ne ((hsync_zero_word w).mpr hL0)
      have hB_ne : evalMatWord (w.map genB) ≠ 0 := by
        intro hB0
        have hL0 : evalMatWord (w.map genL) = 0 := by
          rw [hB_eq, B.reset_word_zero_iff _ hwinB] at hB0
          obtain ⟨preB, gapB, sufB, hwB, hpermB⟩ := hB0
          obtain ⟨pre, gap, suf, hw_eq, hgap_map⟩ := list_map_sum_split V w preB gapB sufB hwB
          change evalMatWord (w.map (Sum.elim L.unitMat (fun _ => L.resetMat))) = 0
          rw [L.zero_word_iff w]
          refine ⟨pre, gap, suf, hw_eq, ?_⟩
          rw [← hgap_map, List.foldl_map, hfold_ext] at hpermB
          have h0 : extHom (gap.foldl (fun p a => L.unitPerm a * p) 1) (ι L.startLine) =
              ι L.targetLine := by
            simpa [hι_start, hι_target] using hpermB
          change (gap.foldl (fun p a => L.unitPerm a * p) 1).extendDomain embEquiv (ι L.startLine) =
            ι L.targetLine at h0
          rw [hι_emb L.startLine, Equiv.Perm.extendDomain_apply_image] at h0
          exact ι.injective (h0.trans (by rfl))
        exact hL_ne hL0
      have hBrank : (evalMatWord (w.map genB)).rank = s := by
        rw [hB_eq]
        exact B.reset_word_rank _ hwinB (by rw [← hB_eq]; exact hB_ne)
      have hLrank : 1 ≤ (evalMatWord (w.map genL)).rank := rank_pos_of_ne_zero hL_ne
      omega
    · obtain ⟨l, rfl⟩ := list_map_inl_of_inr_not_mem_local w hwin
      let uOf : B.U →* Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜 :=
        { toFun := fun u => (u.1 : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hevB : evalMatWord ((l.map Sum.inl).map genB) =
          uOf ((l.map V).foldl (fun acc u => u * acc) 1) := by
        rw [List.map_map, ← evalMatWord_map_monoidHom_local uOf (l.map V), List.map_map]
        rfl
      have hBrank : (evalMatWord ((l.map Sum.inl).map genB)).rank = 2 * s := by
        rw [hevB]
        let u := ((l.map V).foldl (fun acc u => u * acc) 1 : B.U).1
        change (u : Matrix (Fin (2 * s)) (Fin (2 * s)) 𝕜).rank = 2 * s
        rw [Matrix.rank_unit, Fintype.card_fin]
      omega
  have hrank : leastPosRank G = s + 1 := le_antisymm hrank_le hrank_ge
  -- 7. `shortestZeroLen G = shortestZeroLen Lset`
  have hlen_le : shortestZeroLen G ≤ shortestZeroLen Lset := by
    obtain ⟨wL, hwL_mem, hwL_len, hwL_eval⟩ := exists_shortest_zero_word L.zero_mem
    have hwL_lift : ∀ A ∈ wL, ∃ x : Fin L.numUnits ⊕ Unit, genL x = A := by
      intro A hA; change A ∈ Set.range genL; rw [← hLset_eq]; exact hwL_mem A hA
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local hwL_lift
    have hwG_mem : ∀ A ∈ w.map genG, A ∈ G := fun A hA => by
      rcases List.mem_map.mp hA with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
    have hwG_eval : evalMatWord (w.map genG) = 0 := (hsync_zero_word w).mpr hwL_eval
    calc shortestZeroLen G ≤ (w.map genG).length := shortestZeroLen_le_of_word hwG_mem hwG_eval
      _ = (w.map genL).length := by simp
      _ = shortestZeroLen Lset := hwL_len
  have hlen_ge : shortestZeroLen Lset ≤ shortestZeroLen G := by
    obtain ⟨wG, hwG_mem, hwG_len, hwG_eval⟩ := exists_shortest_zero_word hzero_mem
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local (fun A hA => hwG_mem A hA)
    have hwL_mem : ∀ A ∈ w.map genL, A ∈ Lset := fun A hA => by
      rcases List.mem_map.mp hA with ⟨x, _, rfl⟩; exact hgenL_mem x
    have hwL_eval : evalMatWord (w.map genL) = 0 := (hsync_zero_word w).mp hwG_eval
    calc shortestZeroLen Lset ≤ (w.map genL).length := shortestZeroLen_le_of_word hwL_mem hwL_eval
      _ = (w.map genG).length := by simp
      _ = shortestZeroLen G := hwG_len
  exact ⟨G, hG_fin, hmort, hrank, le_antisymm hlen_le hlen_ge⟩

end DirectSumSynchronization

private lemma exists_list_map_image_local {α β : Type*} {f : α → β} {S : Set α} {w : List β}
    (hw : ∀ b ∈ w, b ∈ f '' S) : ∃ w₁ : List α, (∀ a ∈ w₁, a ∈ S) ∧ w₁.map f = w := by
  induction w with
  | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
  | cons b w ih =>
    obtain ⟨a, haS, rfl⟩ := hw b List.mem_cons_self
    obtain ⟨w₁, hw₁S, hw₁map⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: w₁, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact haS
      · exact hw₁S x hx', by simp [hw₁map]⟩

private lemma reindex_monoid_invariants {𝕜 : Type*} [Field 𝕜] {d₁ d₂ : ℕ}
    (e : Fin d₁ ≃ Fin d₂) (G₁ : Set (Matrix (Fin d₁) (Fin d₁) 𝕜)) :
    let f : Matrix (Fin d₁) (Fin d₁) 𝕜 → Matrix (Fin d₂) (Fin d₂) 𝕜 :=
      fun M => M.reindex e e
    (G₁.Finite → (f '' G₁).Finite) ∧
    (IsMortalMonoid G₁ → IsMortalMonoid (f '' G₁)) ∧
    leastPosRank (f '' G₁) = leastPosRank G₁ ∧
    shortestZeroLen (f '' G₁) = shortestZeroLen G₁ := by
  intro f
  have hf_one : f 1 = 1 := by
    ext i j; simp [f, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hf_zero : f 0 = 0 := by
    ext i j; simp [f, Matrix.reindex_apply]
  have hf_mul : ∀ A B, f (A * B) = f A * f B := by
    intro A B
    simp only [f, Matrix.reindex_apply]
    exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
  have hf_inj : Function.Injective f := by
    intro A B h
    have h' := congrArg (fun M : Matrix (Fin d₂) (Fin d₂) 𝕜 => M.reindex e.symm e.symm) h
    simpa [f] using h'
  have hf_rank : ∀ A, (f A).rank = A.rank := fun A => Matrix.rank_reindex e e A
  have hf_eval : ∀ w : List (Matrix (Fin d₁) (Fin d₁) 𝕜),
      evalMatWord (w.map f) = f (evalMatWord w) := by
    intro w
    induction w with
    | nil => simp [hf_one]
    | cons A w ih => simp only [List.map_cons, evalMatWord_cons, ih, ← hf_mul]
  have hf_mon_eq : (MatGenMonoid (f '' G₁) : Set (Matrix (Fin d₂) (Fin d₂) 𝕜)) =
      f '' (MatGenMonoid G₁ : Set (Matrix (Fin d₁) (Fin d₁) 𝕜)) := by
    ext M
    constructor
    · intro hM
      obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_matGenMonoid hM
      obtain ⟨w₁, hw₁S, rfl⟩ := exists_list_map_image_local hw
      exact ⟨evalMatWord w₁, evalMatWord_mem_matGenMonoid hw₁S, (hf_eval w₁).symm⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_matGenMonoid hA
      rw [← hf_eval w]
      exact evalMatWord_mem_matGenMonoid fun B hB => by
        rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩; exact ⟨C, hw C hC, rfl⟩
  refine ⟨fun h => h.image f, ?_, ?_, ?_⟩
  · rintro ⟨hfin, hzero⟩
    refine ⟨?_, ?_⟩
    · rw [hf_mon_eq]; exact hfin.image f
    · change (0 : Matrix (Fin d₂) (Fin d₂) 𝕜) ∈ (MatGenMonoid (f '' G₁) : Set _)
      rw [hf_mon_eq]; exact ⟨0, hzero, hf_zero⟩
  · change sInf {r : ℕ | 0 < r ∧ ∃ M : Matrix (Fin d₂) (Fin d₂) 𝕜,
        M ∈ (MatGenMonoid (f '' G₁) : Set (Matrix (Fin d₂) (Fin d₂) 𝕜)) ∧ M.rank = r} =
      sInf {r : ℕ | 0 < r ∧ ∃ M : Matrix (Fin d₁) (Fin d₁) 𝕜,
        M ∈ (MatGenMonoid G₁ : Set (Matrix (Fin d₁) (Fin d₁) 𝕜)) ∧ M.rank = r}
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, M, hM, hMr⟩
      rw [hf_mon_eq] at hM
      rcases hM with ⟨A, hA, rfl⟩
      exact ⟨hr, A, hA, (hf_rank A).symm.trans hMr⟩
    · rintro ⟨hr, A, hA, hAr⟩
      refine ⟨hr, f A, ?_, (hf_rank A).trans hAr⟩
      rw [hf_mon_eq]; exact ⟨A, hA, rfl⟩
  · unfold shortestZeroLen
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl, hev⟩
      obtain ⟨w₁, hw₁S, rfl⟩ := exists_list_map_image_local hw
      refine ⟨w₁, hw₁S, (List.length_map _).symm, ?_⟩
      rw [hf_eval] at hev
      exact hf_inj (hev.trans hf_zero.symm)
    · rintro ⟨w₁, hw₁, rfl, hev⟩
      refine ⟨w₁.map f, fun A hA => ?_, List.length_map _, ?_⟩
      · rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩; exact ⟨B, hw₁ B hB, rfl⟩
      · rw [hf_eval, hev, hf_zero]

section RealExcessTwo

private def re4PermMat (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private def re4PermHom : Equiv.Perm (Fin 4) →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun := re4PermMat
  map_one' := by
    ext i j
    simp only [re4PermMat, Matrix.of_apply, Matrix.one_apply, Equiv.Perm.one_apply]
    split_ifs with h <;> simp [h]
  map_mul' σ τ := by
    ext i j
    simp only [re4PermMat, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (τ j)]
    · simp only [Equiv.Perm.mul_apply]
      split_ifs with h <;> simp [h]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ (τ j)) h

private lemma re4PermMat_isUnit (σ : Equiv.Perm (Fin 4)) : IsUnit (re4PermMat σ) := by
  refine ⟨⟨re4PermMat σ, re4PermMat σ⁻¹, ?_, ?_⟩, rfl⟩
  · change re4PermHom σ * re4PermHom σ⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  · change re4PermHom σ⁻¹ * re4PermHom σ = 1
    rw [← map_mul, inv_mul_cancel, map_one]

private def re4Perm0 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 0 1

private def re4Perm1 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3 * Equiv.swap 1 2

private lemma re4Perm0_mem_alt : re4Perm0 ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  unfold re4Perm0
  rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

private lemma re4Perm1_mem_alt : re4Perm1 ∈ alternatingGroup (Fin 4) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  unfold re4Perm1
  rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

private def re4UnitPerm : Fin 2 → Equiv.Perm (Fin 4) :=
  fun a => if a = 0 then re4Perm0 else re4Perm1

private def re4UnitMat : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun a => re4PermMat (re4UnitPerm a)

private def re4ResetMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j ≠ 3 then 1 else 0

private lemma re4ResetMat_ne_zero : re4ResetMat ≠ 0 := by
  intro h
  have h00 : re4ResetMat 0 0 = 0 := congr_fun (congr_fun h 0) 0
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  simp [re4ResetMat, h03] at h00

private lemma re4ResetMat_rank : re4ResetMat.rank = 1 := by
  let col : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 1 else 0
  let row : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j => if j ≠ 3 then 1 else 0
  have hfac : re4ResetMat = col * row := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [re4ResetMat, col, row, Matrix.mul_apply]
  have hle : re4ResetMat.rank ≤ 1 := by
    rw [hfac]
    calc (col * row).rank ≤ col.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width _
      _ = 1 := by simp
  have hpos : 0 < re4ResetMat.rank := rank_pos_of_ne_zero re4ResetMat_ne_zero
  omega

private lemma re4Reset_mul_perm_mul_reset (σ : Equiv.Perm (Fin 4)) :
    re4ResetMat * re4PermMat σ * re4ResetMat = if σ 0 = 3 then 0 else re4ResetMat := by
  have hleft : ∀ i l : Fin 4,
      (re4ResetMat * re4PermMat σ) i l = if i = 0 ∧ σ l ≠ 3 then 1 else 0 := by
    intro i l
    simp only [Matrix.mul_apply, re4ResetMat, re4PermMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ l)]
    · by_cases hi : i = 0 <;> by_cases hσ : σ l = 3 <;> simp [hi, hσ]
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ (σ l)) h
  ext i j
  rw [Matrix.mul_apply]
  have hsum : (∑ l : Fin 4, (re4ResetMat * re4PermMat σ) i l * re4ResetMat l j) =
      if i = 0 ∧ j ≠ 3 ∧ σ 0 ≠ 3 then 1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [hleft i 0]
      simp only [re4ResetMat, Matrix.of_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 3 <;> by_cases hσ : σ 0 = 3 <;> simp [hi, hj, hσ]
    · intro l _ hl
      simp [re4ResetMat, hl]
    · intro h
      exact absurd (Finset.mem_univ (0 : Fin 4)) h
  rw [hsum]
  by_cases hσ : σ 0 = 3
  · simp [hσ]
  · simp [hσ, re4ResetMat]

private def re4Set : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {0} ∪ Set.range re4PermMat ∪
    Set.range (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      re4PermMat p.1 * re4ResetMat * re4PermMat p.2)

private lemma re4Set_finite : re4Set.Finite :=
  ((Set.finite_singleton 0).union (Set.finite_range _)).union (Set.finite_range _)

private lemma re4Set_mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ re4Set) (hB : B ∈ re4Set) :
    A * B ∈ re4Set := by
  have hmul_perm : ∀ σ τ : Equiv.Perm (Fin 4), re4PermMat σ * re4PermMat τ = re4PermMat (σ * τ) :=
    fun σ τ => (re4PermHom.map_mul σ τ).symm
  rcases hA with (rfl | ⟨σ₁, rfl⟩) | ⟨⟨σ₁, τ₁⟩, rfl⟩
  · simp only [zero_mul]; left; left; rfl
  · rcases hB with (rfl | ⟨σ₂, rfl⟩) | ⟨⟨σ₂, τ₂⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · left; right; exact ⟨σ₁ * σ₂, (hmul_perm σ₁ σ₂).symm⟩
    · right; refine ⟨(σ₁ * σ₂, τ₂), ?_⟩
      dsimp only
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul_perm σ₁ σ₂, Matrix.mul_assoc]
  · rcases hB with (rfl | ⟨σ₂, rfl⟩) | ⟨⟨σ₂, τ₂⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · right; refine ⟨(σ₁, τ₁ * σ₂), ?_⟩
      dsimp only
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hmul_perm τ₁ σ₂, ← Matrix.mul_assoc]
    · have hmid : (re4PermMat σ₁ * re4ResetMat * re4PermMat τ₁) *
          (re4PermMat σ₂ * re4ResetMat * re4PermMat τ₂) =
          re4PermMat σ₁ * (re4ResetMat * re4PermMat (τ₁ * σ₂) * re4ResetMat) * re4PermMat τ₂ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (re4PermMat τ₁) (re4PermMat σ₂), hmul_perm τ₁ σ₂]
      rw [hmid, re4Reset_mul_perm_mul_reset (τ₁ * σ₂)]
      split_ifs
      · simp; left; left; rfl
      · right; exact ⟨(σ₁, τ₂), rfl⟩

private lemma re4Monoid_finite :
    Set.Finite (MatGenMonoid (Set.insert re4ResetMat (Set.range re4UnitMat)) :
      Set (Matrix (Fin 4) (Fin 4) ℝ)) := by
  have hsub : (MatGenMonoid (Set.insert re4ResetMat (Set.range re4UnitMat)) :
      Set (Matrix (Fin 4) (Fin 4) ℝ)) ⊆ re4Set := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨a, rfl⟩
      · right; refine ⟨(1, 1), ?_⟩
        have h1 : re4PermMat 1 = 1 := re4PermHom.map_one
        dsimp only; rw [h1, one_mul, mul_one]
      · left; right; exact ⟨re4UnitPerm a, rfl⟩
    | one =>
      left; right; exact ⟨1, re4PermHom.map_one⟩
    | mul _ _ _ _ hx hy => exact re4Set_mul hx hy
  exact re4Set_finite.subset hsub

private def re4GapPerm (g : List (Fin 2)) : Equiv.Perm (Fin 4) :=
  g.foldl (fun p a => re4UnitPerm a * p) 1

private def re4Gen : Fin 2 ⊕ Unit → Matrix (Fin 4) (Fin 4) ℝ :=
  Sum.elim re4UnitMat (fun _ => re4ResetMat)

private lemma re4_eval_unitWord (l : List (Fin 2)) :
    evalMatWord (l.map re4UnitMat) = re4PermMat (re4GapPerm l) := by
  have h1 : l.map re4UnitMat = (l.map re4UnitPerm).map (fun x => re4PermHom x) := by
    rw [List.map_map]; rfl
  rw [h1, evalMatWord_map_monoidHom_local re4PermHom, List.foldl_map]
  rfl

private lemma re4_eval_wordWithH_mid (gaps : List (List (Fin 2))) :
    evalMatWord ((wordWithH [] gaps []).map re4Gen) =
      if ∃ g ∈ gaps, re4GapPerm g 0 = 3 then 0 else re4ResetMat := by
  induction gaps with
  | nil =>
    simp [wordWithH, re4Gen]
  | cons g gs ih =>
    have hsplit : wordWithH ([] : List (Fin 2)) (g :: gs) [] =
        [Sum.inr ()] ++ g.map Sum.inl ++ wordWithH ([] : List (Fin 2)) gs [] := by
      rw [wordWithH, wordWithH_split_ends g gs []]
      simp
    have hmap : (wordWithH ([] : List (Fin 2)) (g :: gs) []).map re4Gen =
        [re4ResetMat] ++ g.map re4UnitMat ++ (wordWithH ([] : List (Fin 2)) gs []).map re4Gen := by
      rw [hsplit]
      simp [List.map_append, List.map_map, re4Gen, Function.comp_def]
    rw [hmap, evalMatWord_append, evalMatWord_append, evalMatWord_singleton, re4_eval_unitWord, ih]
    by_cases hgs : ∃ g' ∈ gs, re4GapPerm g' 0 = 3
    · have hex : ∃ g' ∈ g :: gs, re4GapPerm g' 0 = 3 := by
        rcases hgs with ⟨g', hg', h0⟩
        exact ⟨g', List.mem_cons_of_mem _ hg', h0⟩
      simp [hgs]
    · by_cases hg : re4GapPerm g 0 = 3
      · have hex : ∃ g' ∈ g :: gs, re4GapPerm g' 0 = 3 := ⟨g, List.mem_cons_self, hg⟩
        simp only [ite_eq_right hgs, ite_eq_left hex]
        rw [← Matrix.mul_assoc, re4Reset_mul_perm_mul_reset]
        simp [hg]
      · have hex : ¬ ∃ g' ∈ g :: gs, re4GapPerm g' 0 = 3 := by
          rintro ⟨g', hg', h0⟩
          rcases List.mem_cons.mp hg' with rfl | hg''
          · exact hg h0
          · exact hgs ⟨g', hg'', h0⟩
        simp only [ite_eq_right hgs, ite_eq_right hex]
        rw [← Matrix.mul_assoc, re4Reset_mul_perm_mul_reset]
        simp [hg]

private lemma re4_zero_word_iff (w : List (Fin 2 ⊕ Unit)) :
    evalMatWord (w.map re4Gen) = 0 ↔
      ∃ (pre : List (Fin 2 ⊕ Unit)) (gap : List (Fin 2)) (_suf : List (Fin 2 ⊕ Unit)),
        w = pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ _suf ∧
        re4GapPerm gap 0 = 3 := by
  by_cases hwin : Sum.inr () ∈ w
  · obtain ⟨pre, gaps, suf, rfl⟩ := exists_wordWithH_of_mem_inr w hwin
    have hsplit := wordWithH_split_ends pre gaps suf
    have hmap : (wordWithH pre gaps suf).map re4Gen =
        pre.map re4UnitMat ++ (wordWithH ([] : List (Fin 2)) gaps []).map re4Gen ++ suf.map re4UnitMat := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.map_map, re4Gen, Function.comp_def]
    rw [hmap, evalMatWord_append, evalMatWord_append, re4_eval_unitWord, re4_eval_unitWord,
      re4_eval_wordWithH_mid]
    have hunit_suf : IsUnit (re4PermMat (re4GapPerm suf)) := re4PermMat_isUnit _
    have hunit_pre : IsUnit (re4PermMat (re4GapPerm pre)) := re4PermMat_isUnit _
    have hzero_iff : (re4PermMat (re4GapPerm suf) *
        ((if ∃ g ∈ gaps, re4GapPerm g 0 = 3 then (0 : Matrix (Fin 4) (Fin 4) ℝ) else re4ResetMat) *
          re4PermMat (re4GapPerm pre))) = 0 ↔ ∃ g ∈ gaps, re4GapPerm g 0 = 3 := by
      rw [hunit_suf.mul_right_eq_zero, hunit_pre.mul_left_eq_zero]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false re4ResetMat_ne_zero h
    rw [hzero_iff]
    exact exists_gap_mem_wordWithH_iff (fun g => re4GapPerm g 0 = 3) pre gaps suf
  · obtain ⟨l, rfl⟩ := list_map_inl_of_inr_not_mem_local w hwin
    have hmap : (l.map Sum.inl).map re4Gen = l.map re4UnitMat := by
      rw [List.map_map]; rfl
    rw [hmap, re4_eval_unitWord]
    have hne : re4PermMat (re4GapPerm l) ≠ 0 := (re4PermMat_isUnit _).ne_zero
    refine iff_of_false hne ?_
    rintro ⟨pre, gap, suf, heq, _⟩
    have hmem : Sum.inr () ∈ pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ suf := by
      simp
    rw [← heq] at hmem
    exact hwin hmem

private lemma re4_gapPerm_val_le (g : List (Fin 2)) (p₀ : Equiv.Perm (Fin 4)) (x : Fin 4) :
    ((g.foldl (fun p a => re4UnitPerm a * p) p₀) x).1 ≤ (p₀ x).1 + g.length := by
  induction g generalizing p₀ with
  | nil => simp
  | cons a g ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : ∀ y : Fin 4, (re4UnitPerm a y).1 ≤ y.1 + 1 := by
      intro y
      fin_cases a <;> fin_cases y <;> decide
    have h1 := ih (re4UnitPerm a * p₀)
    have h2 := hstep (p₀ x)
    change ((g.foldl (fun p b => re4UnitPerm b * p) (re4UnitPerm a * p₀)) x).1 ≤
      (p₀ x).1 + (g.length + 1)
    have h3 : ((re4UnitPerm a * p₀) x).1 ≤ (p₀ x).1 + 1 := by
      simpa [Equiv.Perm.mul_apply] using h2
    omega

private lemma re4_witness_zero :
    re4GapPerm [0, 0, 1] 0 = 3 := by
  decide

private noncomputable def re4LineAction : LineActionData ℝ 4 4 where
  startLine := 0
  targetLine := 3
  start_ne_target := by decide
  numUnits := 2
  unitMat := re4UnitMat
  unitPerm := re4UnitPerm
  unitPerm_even a := by
    fin_cases a
    · simpa [re4UnitPerm] using re4Perm0_mem_alt
    · simpa [re4UnitPerm] using re4Perm1_mem_alt
  resetMat := re4ResetMat
  reset_rank_one := re4ResetMat_rank
  monoid_finite := re4Monoid_finite
  zero_mem := by
    let w : List (Fin 2 ⊕ Unit) := [Sum.inr (), Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inr ()]
    have hev : evalMatWord (w.map re4Gen) = 0 := by
      rw [re4_zero_word_iff w]
      exact ⟨[], [0, 0, 1], [], by simp [w], re4_witness_zero⟩
    rw [← hev]
    refine evalMatWord_mem_matGenMonoid fun A hA => ?_
    rcases List.mem_map.mp hA with ⟨x, _, rfl⟩
    cases x with
    | inl a => exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
    | inr _ => exact Set.mem_insert _ _
  zero_word_iff := re4_zero_word_iff

private lemma re4LineAction_shortestZeroLen :
    shortestZeroLen (Set.insert re4ResetMat (Set.range re4UnitMat)) = 5 := by
  let Lset : Set (Matrix (Fin 4) (Fin 4) ℝ) := Set.insert re4ResetMat (Set.range re4UnitMat)
  let w0 : List (Fin 2 ⊕ Unit) := [Sum.inr (), Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inr ()]
  have hLset_eq : Lset = Set.range re4Gen := by
    ext A; constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
    · rintro ⟨a | _, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
      · exact Set.mem_insert _ _
  have hw0_mem : ∀ A ∈ w0.map re4Gen, A ∈ Lset := fun A hA => by
    rcases List.mem_map.mp hA with ⟨x, _, rfl⟩
    rw [hLset_eq]
    exact ⟨x, rfl⟩
  have hw0_eval : evalMatWord (w0.map re4Gen) = 0 := by
    rw [re4_zero_word_iff w0]
    exact ⟨[], [0, 0, 1], [], by simp [w0], re4_witness_zero⟩
  have hle : shortestZeroLen Lset ≤ 5 :=
    (shortestZeroLen_le_of_word hw0_mem hw0_eval).trans_eq (by simp [w0])
  have hge : 5 ≤ shortestZeroLen Lset := by
    obtain ⟨w', hw'_mem, hw'_len, hw'_eval⟩ := exists_shortest_zero_word re4LineAction.zero_mem
    have hw'_lift : ∀ A ∈ w', ∃ x : Fin 2 ⊕ Unit, re4Gen x = A := by
      intro A hA
      change A ∈ Set.range re4Gen
      rw [← hLset_eq]
      exact hw'_mem A hA
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local hw'_lift
    obtain ⟨pre, gap, suf, hw_eq, hgap⟩ := (re4_zero_word_iff w).mp hw'_eval
    have hgap_len : 3 ≤ gap.length := by
      have hv := re4_gapPerm_val_le gap 1 0
      change (re4GapPerm gap 0).1 ≤ ((1 : Equiv.Perm (Fin 4)) 0).1 + gap.length at hv
      rw [hgap] at hv
      simp at hv
      omega
    have hw_len : 5 ≤ w.length := by
      rw [hw_eq]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    calc 5 ≤ w.length := hw_len
      _ = (w.map re4Gen).length := (List.length_map _).symm
      _ = shortestZeroLen Lset := hw'_len
  exact le_antisymm hle hge

end RealExcessTwo

section ComplexExcessOne

private noncomputable def ceR5 : ℝ := Real.sqrt 5
private noncomputable def ceC1 : ℝ := (ceR5 - 1) / 4
private noncomputable def ceC2 : ℝ := (-ceR5 - 1) / 4
private noncomputable def ceS1 : ℝ := Real.sqrt ((5 + ceR5) / 8)
private noncomputable def ceS2 : ℝ := 2 * ceC1 * ceS1

private lemma ceR5_pos : 0 < ceR5 := Real.sqrt_pos.mpr (by norm_num)
private lemma ceR5_sq : ceR5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma ceR5_cube : ceR5 ^ 3 = 5 * ceR5 := by rw [pow_succ, ceR5_sq]
private lemma ceS1_pos : 0 < ceS1 := Real.sqrt_pos.mpr (by have := ceR5_pos; positivity)
private lemma ceS1_sq : ceS1 ^ 2 = (5 + ceR5) / 8 :=
  Real.sq_sqrt (by have := ceR5_pos; positivity)

private lemma ceC1_sq : ceC1 ^ 2 = (3 - ceR5) / 8 := by
  unfold ceC1
  ring_nf
  rw [ceR5_sq]
  ring

private lemma ceC1_sq_add_ceS1_sq : ceC1 ^ 2 + ceS1 ^ 2 = 1 := by
  rw [ceC1_sq, ceS1_sq]
  ring

private lemma ceC1_sq_sub_ceS1_sq : ceC1 ^ 2 - ceS1 ^ 2 = ceC2 := by
  rw [ceC1_sq, ceS1_sq]
  unfold ceC2
  ring

private lemma ceC1_mul_ceC2_sub : ceC1 * ceC2 - ceS1 * ceS2 = ceC2 := by
  have h1 : ceC1 * ceC2 - ceS1 * ceS2 = ceC1 * ceC2 - 2 * ceC1 * ceS1 ^ 2 := by
    unfold ceS2; ring
  rw [h1, ceS1_sq]
  unfold ceC1 ceC2
  ring_nf
  rw [ceR5_sq]
  ring

private lemma ceC1_mul_ceS2_add : ceC1 * ceS2 + ceS1 * ceC2 = -ceS2 := by
  have h1 : ceC1 * ceS2 + ceS1 * ceC2 = (2 * ceC1 ^ 2 + ceC2) * ceS1 := by
    unfold ceS2; ring
  have h2 : 2 * ceC1 ^ 2 + ceC2 = -2 * ceC1 := by
    rw [ceC1_sq]
    unfold ceC1 ceC2
    ring
  rw [h1, h2]
  unfold ceS2
  ring

private lemma ceC1_mul_ceC2_add : ceC1 * ceC2 + ceS1 * ceS2 = ceC1 := by
  have h1 : ceC1 * ceC2 + ceS1 * ceS2 = ceC1 * ceC2 + 2 * ceC1 * ceS1 ^ 2 := by
    unfold ceS2; ring
  rw [h1, ceS1_sq]
  unfold ceC1 ceC2
  ring_nf

private lemma ceS1_mul_ceC2_sub : ceS1 * ceC2 - ceC1 * ceS2 = -ceS1 := by
  have h1 : ceS1 * ceC2 - ceC1 * ceS2 = (ceC2 - 2 * ceC1 ^ 2) * ceS1 := by
    unfold ceS2; ring
  have h2 : ceC2 - 2 * ceC1 ^ 2 = -1 := by
    rw [ceC1_sq]
    unfold ceC2
    ring
  rw [h1, h2]
  ring

private noncomputable def ceLineVecR : Fin 6 → Fin 3 → ℝ
  | 0 => ![2 * ceR5 / 5, 0, ceR5 / 5]
  | 1 => ![2 * ceC1 * ceR5 / 5, 2 * ceS1 * ceR5 / 5, ceR5 / 5]
  | 2 => ![2 * ceC2 * ceR5 / 5, 2 * ceS2 * ceR5 / 5, ceR5 / 5]
  | 3 => ![2 * ceC2 * ceR5 / 5, -2 * ceS2 * ceR5 / 5, ceR5 / 5]
  | 4 => ![2 * ceC1 * ceR5 / 5, -2 * ceS1 * ceR5 / 5, ceR5 / 5]
  | 5 => ![0, 0, 1]

private noncomputable def ceAR : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ceC1, -ceS1, 0; ceS1, ceC1, 0; 0, 0, 1]

private noncomputable def ceVR : Fin 3 → ℝ :=
  ![(ceR5 - 1) / 2, -2 * ceS1, 1 - ceR5]

private noncomputable def ceBR : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ((5 + ceR5) / 20) * ceVR i * ceVR j - if i = j then 1 else 0

private lemma ceBR_mulVec (x : Fin 3 → ℝ) :
    ceBR *ᵥ x = (((5 + ceR5) / 20) * dotProduct ceVR x) • ceVR - x := by
  ext i
  fin_cases i <;>
    simp [ceBR, ceVR, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private def cePerm0 : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 4 * Equiv.swap 0 3 * Equiv.swap 0 2 * Equiv.swap 0 1

private def cePerm1 : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 4 5

private lemma cePerm0_mem_alt : cePerm0 ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  unfold cePerm0
  rw [map_mul, map_mul, map_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

private lemma cePerm1_mem_alt : cePerm1 ∈ alternatingGroup (Fin 6) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  unfold cePerm1
  rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

private def ceUnitPerm : Fin 2 → Equiv.Perm (Fin 6) :=
  fun a => if a = 0 then cePerm0 else cePerm1

private lemma ceAR_mulVec_lineVec (i : Fin 6) :
    ceAR *ᵥ ceLineVecR i = ceLineVecR (cePerm0 i) := by
  fin_cases i
  · change ceAR *ᵥ ceLineVecR 0 = ceLineVecR 1
    ext k; fin_cases k <;>
      simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · change ceAR *ᵥ ceLineVecR 1 = ceLineVecR 2
    ext k; fin_cases k
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceC1 * (2 * ceC1 * ceR5 / 5) + (-ceS1) * (2 * ceS1 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceC1 ^ 2 - ceS1 ^ 2) * (2 * ceR5 / 5) := by ring
        _ = ceC2 * (2 * ceR5 / 5) := by rw [ceC1_sq_sub_ceS1_sq]
        _ = 2 * ceC2 * ceR5 / 5 := by ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceS2]; ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change ceAR *ᵥ ceLineVecR 2 = ceLineVecR 3
    ext k; fin_cases k
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceC1 * (2 * ceC2 * ceR5 / 5) + (-ceS1) * (2 * ceS2 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceC1 * ceC2 - ceS1 * ceS2) * (2 * ceR5 / 5) := by ring
        _ = ceC2 * (2 * ceR5 / 5) := by rw [ceC1_mul_ceC2_sub]
        _ = 2 * ceC2 * ceR5 / 5 := by ring
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceS1 * (2 * ceC2 * ceR5 / 5) + ceC1 * (2 * ceS2 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceC1 * ceS2 + ceS1 * ceC2) * (2 * ceR5 / 5) := by ring
        _ = (-ceS2) * (2 * ceR5 / 5) := by rw [ceC1_mul_ceS2_add]
        _ = -2 * ceS2 * ceR5 / 5 := by ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change ceAR *ᵥ ceLineVecR 3 = ceLineVecR 4
    ext k; fin_cases k
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceC1 * (2 * ceC2 * ceR5 / 5) + (-ceS1) * (-2 * ceS2 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceC1 * ceC2 + ceS1 * ceS2) * (2 * ceR5 / 5) := by ring
        _ = ceC1 * (2 * ceR5 / 5) := by rw [ceC1_mul_ceC2_add]
        _ = 2 * ceC1 * ceR5 / 5 := by ring
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceS1 * (2 * ceC2 * ceR5 / 5) + ceC1 * (-2 * ceS2 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceS1 * ceC2 - ceC1 * ceS2) * (2 * ceR5 / 5) := by ring
        _ = (-ceS1) * (2 * ceR5 / 5) := by rw [ceS1_mul_ceC2_sub]
        _ = -2 * ceS1 * ceR5 / 5 := by ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change ceAR *ᵥ ceLineVecR 4 = ceLineVecR 0
    ext k; fin_cases k
    · simp only [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc ceC1 * (2 * ceC1 * ceR5 / 5) + (-ceS1) * (-2 * ceS1 * ceR5 / 5) + 0 * (ceR5 / 5)
          = (ceC1 ^ 2 + ceS1 ^ 2) * (2 * ceR5 / 5) := by ring
        _ = 1 * (2 * ceR5 / 5) := by rw [ceC1_sq_add_ceS1_sq]
        _ = 2 * ceR5 / 5 := by ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change ceAR *ᵥ ceLineVecR 5 = ceLineVecR 5
    ext k; fin_cases k <;>
      simp [ceAR, ceLineVecR, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def ceBSgn (i : Fin 6) : Bool :=
  i = 1 ∨ i = 2

private lemma ceBR_mulVec_lineVec (i : Fin 6) :
    ceBR *ᵥ ceLineVecR i = (if ceBSgn i then (1 : ℝ) else -1) • ceLineVecR (cePerm1 i) := by
  fin_cases i
  · have hdot : dotProduct ceVR (ceLineVecR 0) = 0 := by
      simp [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring
    change ceBR *ᵥ ceLineVecR 0 = (-1 : ℝ) • ceLineVecR 0
    rw [ceBR_mulVec, hdot]
    simp
  · have hdot : dotProduct ceVR (ceLineVecR 1) = -2 := by
      simp only [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (ceR5 - 1) / 2 * (2 * ceC1 * ceR5 / 5) +
          (-2 * ceS1) * (2 * ceS1 * ceR5 / 5) + (1 - ceR5) * (ceR5 / 5) =
          (ceR5 - 1) ^ 2 * ceR5 / 20 - 4 * ceS1 ^ 2 * ceR5 / 5 + (1 - ceR5) * ceR5 / 5 := by
        unfold ceC1; ring
      rw [h1, ceS1_sq]
      ring_nf
      rw [ceR5_cube, ceR5_sq]
      ring
    change ceBR *ᵥ ceLineVecR 1 = (1 : ℝ) • ceLineVecR 2
    rw [ceBR_mulVec, hdot, one_smul]
    ext k; fin_cases k <;> simp [ceVR, ceLineVecR, ceC1, ceC2, ceS2] <;>
      ring_nf <;> simp only [ceR5_sq] <;> ring
  · have hdot : dotProduct ceVR (ceLineVecR 2) = -2 := by
      simp only [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (ceR5 - 1) / 2 * (2 * ceC2 * ceR5 / 5) +
          (-2 * ceS1) * (2 * ceS2 * ceR5 / 5) + (1 - ceR5) * (ceR5 / 5) =
          (ceR5 - 1) * (-ceR5 - 1) * ceR5 / 20 - (ceR5 - 1) * ceS1 ^ 2 * ceR5 * 2 / 5 +
            (1 - ceR5) * ceR5 / 5 := by
        unfold ceC2 ceS2 ceC1; ring
      rw [h1, ceS1_sq]
      ring_nf
      rw [ceR5_cube, ceR5_sq]
      ring
    change ceBR *ᵥ ceLineVecR 2 = (1 : ℝ) • ceLineVecR 1
    rw [ceBR_mulVec, hdot, one_smul]
    ext k; fin_cases k <;> simp [ceVR, ceLineVecR, ceC1, ceC2, ceS2] <;>
      ring_nf <;> simp only [ceR5_sq] <;> ring
  · have hdot : dotProduct ceVR (ceLineVecR 3) = 0 := by
      simp only [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (ceR5 - 1) / 2 * (2 * ceC2 * ceR5 / 5) +
          (-2 * ceS1) * (-2 * ceS2 * ceR5 / 5) + (1 - ceR5) * (ceR5 / 5) =
          (ceR5 - 1) * (-ceR5 - 1) * ceR5 / 20 + (ceR5 - 1) * ceS1 ^ 2 * ceR5 * 2 / 5 +
            (1 - ceR5) * ceR5 / 5 := by
        unfold ceC2 ceS2 ceC1; ring
      rw [h1, ceS1_sq]
      ring_nf
    change ceBR *ᵥ ceLineVecR 3 = (-1 : ℝ) • ceLineVecR 3
    rw [ceBR_mulVec, hdot]
    simp
  · have hdot : dotProduct ceVR (ceLineVecR 4) = ceR5 - 1 := by
      simp only [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : (ceR5 - 1) / 2 * (2 * ceC1 * ceR5 / 5) +
          (-2 * ceS1) * (-2 * ceS1 * ceR5 / 5) + (1 - ceR5) * (ceR5 / 5) =
          (ceR5 - 1) ^ 2 * ceR5 / 20 + 4 * ceS1 ^ 2 * ceR5 / 5 + (1 - ceR5) * ceR5 / 5 := by
        unfold ceC1; ring
      rw [h1, ceS1_sq]
      ring_nf
      rw [ceR5_cube, ceR5_sq]
      ring
    change ceBR *ᵥ ceLineVecR 4 = (-1 : ℝ) • ceLineVecR 5
    rw [ceBR_mulVec, hdot]
    have hcoeff : ((5 + ceR5) / 20) * (ceR5 - 1) = ceR5 / 5 := by
      ring_nf; rw [ceR5_sq]; ring
    rw [hcoeff]
    ext k; fin_cases k <;> simp [ceVR, ceLineVecR, ceC1] <;> ring_nf
    rw [ceR5_sq]; ring
  · have hdot : dotProduct ceVR (ceLineVecR 5) = 1 - ceR5 := by
      simp [ceVR, ceLineVecR, dotProduct, Fin.sum_univ_three]
    change ceBR *ᵥ ceLineVecR 5 = (-1 : ℝ) • ceLineVecR 4
    rw [ceBR_mulVec, hdot]
    have hcoeff : ((5 + ceR5) / 20) * (1 - ceR5) = -ceR5 / 5 := by
      ring_nf; rw [ceR5_sq]; ring
    rw [hcoeff]
    ext k; fin_cases k <;> simp [ceVR, ceLineVecR, ceC1] <;> ring_nf
    rw [ceR5_sq]; ring

private noncomputable def ceLineVec (i : Fin 6) : Fin 3 → ℂ :=
  fun k => (ceLineVecR i k : ℂ)

private noncomputable def ceA : Matrix (Fin 3) (Fin 3) ℂ :=
  ceAR.map Complex.ofReal

private noncomputable def ceB : Matrix (Fin 3) (Fin 3) ℂ :=
  ceBR.map Complex.ofReal

private lemma ceOfReal_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (M.map Complex.ofReal) *ᵥ (fun j => (v j : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma ceA_mulVec_lineVec (i : Fin 6) :
    ceA *ᵥ ceLineVec i = ceLineVec (cePerm0 i) := by
  ext k
  change ((ceAR.map Complex.ofReal) *ᵥ (fun j => (ceLineVecR i j : ℂ))) k =
    (ceLineVecR (cePerm0 i) k : ℂ)
  rw [ceOfReal_mulVec, ceAR_mulVec_lineVec]

private lemma ceB_mulVec_lineVec (i : Fin 6) :
    ceB *ᵥ ceLineVec i = (if ceBSgn i then (1 : ℂ) else -1) • ceLineVec (cePerm1 i) := by
  ext k
  change ((ceBR.map Complex.ofReal) *ᵥ (fun j => (ceLineVecR i j : ℂ))) k =
    ((if ceBSgn i then (1 : ℂ) else -1) • ceLineVec (cePerm1 i)) k
  rw [ceOfReal_mulVec, ceBR_mulVec_lineVec]
  by_cases hs : ceBSgn i <;> simp [hs, ceLineVec]

private lemma ceLineVec_span_zero (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h0 : M *ᵥ ceLineVec 0 = 0) (h1 : M *ᵥ ceLineVec 1 = 0) (h5 : M *ᵥ ceLineVec 5 = 0) :
    M = 0 := by
  have he2 : (Pi.single (2 : Fin 3) (1 : ℂ)) = ceLineVec 5 := by
    ext k; fin_cases k <;> simp [ceLineVec, ceLineVecR]
  have he0 : (Pi.single (0 : Fin 3) (1 : ℂ)) =
      ((ceR5 : ℂ) / 2) • ceLineVec 0 - ((1 : ℂ) / 2) • ceLineVec 5 := by
    ext k; fin_cases k
    · have hreal : (1 : ℝ) = (ceR5 / 2) * (2 * ceR5 / 5) - (1 / 2) * 0 := by
        ring_nf; rw [ceR5_sq]; ring
      simpa [ceLineVec, ceLineVecR] using congrArg Complex.ofReal hreal
    · simp [ceLineVec, ceLineVecR]
    · have hreal : (0 : ℝ) = (ceR5 / 2) * (ceR5 / 5) - (1 / 2) * 1 := by
        ring_nf; rw [ceR5_sq]; ring
      simpa [ceLineVec, ceLineVecR] using congrArg Complex.ofReal hreal
  have h2sr_ne : (2 * (ceS1 : ℂ) * (ceR5 : ℂ)) ≠ 0 := by
    norm_cast
    exact mul_ne_zero (mul_ne_zero (by norm_num) ceS1_pos.ne') ceR5_pos.ne'
  have he1 : (Pi.single (1 : Fin 3) (1 : ℂ)) =
      ((2 * (ceS1 : ℂ) * (ceR5 : ℂ) / 5)⁻¹) •
        (ceLineVec 1 - ((2 * (ceC1 : ℂ) * (ceR5 : ℂ) / 5) • Pi.single (0 : Fin 3) 1 +
          ((ceR5 : ℂ) / 5) • Pi.single (2 : Fin 3) 1)) := by
    ext k; fin_cases k
    · simp [ceLineVec, ceLineVecR]
    · simp [ceLineVec, ceLineVecR]
      exact (div_self h2sr_ne).symm
    · simp [ceLineVec, ceLineVecR]
  have hMe2 : M *ᵥ Pi.single (2 : Fin 3) 1 = 0 := by rw [he2, h5]
  have hMe0 : M *ᵥ Pi.single (0 : Fin 3) 1 = 0 := by
    simp [he0, Matrix.mulVec_sub, Matrix.mulVec_smul, h0, h5]
  have hMe1 : M *ᵥ Pi.single (1 : Fin 3) 1 = 0 := by
    simp [he1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add, h1, hMe0, hMe2]
  ext i j
  fin_cases j
  · simpa [Matrix.mulVec_single] using congr_fun hMe0 i
  · simpa [Matrix.mulVec_single] using congr_fun hMe1 i
  · simpa [Matrix.mulVec_single] using congr_fun hMe2 i

private lemma ceA_pow_five : ceA ^ 5 = 1 := by
  have hvec : ∀ i : Fin 6, (ceA ^ 5) *ᵥ ceLineVec i = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ceLineVec i := by
    intro i
    have hpow : ∀ n : ℕ, (ceA ^ n) *ᵥ ceLineVec i = ceLineVec ((cePerm0 ^ n) i) := by
      intro n
      induction n generalizing i with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, ceA_mulVec_lineVec, pow_succ', Equiv.Perm.mul_apply]
    have hp5 : cePerm0 ^ 5 = 1 := by decide
    rw [hpow 5, hp5]
    simp
  rw [← sub_eq_zero]
  refine ceLineVec_span_zero _ ?_ ?_ ?_
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 0
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 1
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 5

private lemma ceB_sq : ceB * ceB = 1 := by
  have hvec : ∀ i : Fin 6, (ceB * ceB) *ᵥ ceLineVec i = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ ceLineVec i := by
    intro i
    rw [← Matrix.mulVec_mulVec, ceB_mulVec_lineVec, Matrix.mulVec_smul, ceB_mulVec_lineVec, smul_smul]
    have hp : cePerm1 (cePerm1 i) = i ∧ ceBSgn (cePerm1 i) = ceBSgn i := by
      fin_cases i <;> decide
    rw [hp.1, hp.2]
    cases h : ceBSgn i <;> simp
  rw [← sub_eq_zero]
  refine ceLineVec_span_zero _ ?_ ?_ ?_
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 0
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 1
  · simp only [Matrix.sub_mulVec, sub_eq_zero]; exact hvec 5

private noncomputable def ceUnitMat : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun a => if a = 0 then ceA else ceB

private lemma ceUnitMat_isUnit (a : Fin 2) : IsUnit (ceUnitMat a) := by
  fin_cases a
  · refine ⟨⟨ceA, ceA ^ 4, ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', ceA_pow_five]
    · rw [← pow_succ, ceA_pow_five]
  · refine ⟨⟨ceB, ceB, ceB_sq, ceB_sq⟩, rfl⟩

private noncomputable def ceZeta : ℂ := ⟨ceC1, ceS1⟩

private lemma ceZeta_pow_two : ceZeta ^ 2 = ⟨ceC2, ceS2⟩ := by
  rw [pow_two]
  apply Complex.ext
  · simp only [Complex.mul_re, ceZeta]
    rw [← pow_two, ← pow_two, ceC1_sq_sub_ceS1_sq]
  · simp [ceZeta, ceS2]; ring

private lemma ceZeta_pow_three : ceZeta ^ 3 = ⟨ceC2, -ceS2⟩ := by
  rw [pow_succ, ceZeta_pow_two]
  apply Complex.ext <;> simp [ceZeta]
  · linarith [ceC1_mul_ceC2_sub]
  · linarith [ceC1_mul_ceS2_add]

private lemma ceZeta_pow_four : ceZeta ^ 4 = ⟨ceC1, -ceS1⟩ := by
  rw [pow_succ, ceZeta_pow_three]
  apply Complex.ext <;> simp [ceZeta]
  · linarith [ceC1_mul_ceC2_add]
  · linarith [ceS1_mul_ceC2_sub]

private lemma ceZeta_pow_five : ceZeta ^ 5 = 1 := by
  rw [pow_succ, ceZeta_pow_four]
  apply Complex.ext <;> simp [ceZeta]
  · linarith [ceC1_sq_add_ceS1_sq]
  · ring

private lemma ceZeta_ne_zero : ceZeta ≠ 0 := by
  intro h
  have h5 : ceZeta ^ 5 = 0 := by rw [h]; norm_num
  rw [ceZeta_pow_five] at h5
  exact one_ne_zero h5

private noncomputable def ceF : Fin 3 → ℂ :=
  ![(ceR5 : ℂ) / 2, ((ceR5 : ℂ) / 2) * Complex.I, 0]

private noncomputable def ceResetMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ceLineVec 0 i * ceF j

private lemma ceF_dot_lineVec (i : Fin 6) :
    dotProduct ceF (ceLineVec i) = if i = 5 then 0 else ceZeta ^ i.1 := by
  fin_cases i <;> dsimp
  · rw [pow_zero]
    apply Complex.ext
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
  · rw [pow_one]
    apply Complex.ext
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three, ceZeta]
      ring_nf; rw [ceR5_sq]; ring
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three, ceZeta]
      ring_nf; rw [ceR5_sq]; ring
  · rw [ceZeta_pow_two]
    apply Complex.ext
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
  · rw [ceZeta_pow_three]
    apply Complex.ext
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
  · rw [ceZeta_pow_four]
    apply Complex.ext
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
    · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]
      ring_nf; rw [ceR5_sq]; ring
  · simp [ceF, ceLineVec, ceLineVecR, dotProduct, Fin.sum_univ_three]

private lemma ceResetMat_ne_zero : ceResetMat ≠ 0 := by
  intro h
  have h00 : ceResetMat 0 0 = 0 := congr_fun (congr_fun h 0) 0
  simp only [ceResetMat, Matrix.of_apply, ceLineVec, ceLineVecR, ceF,
    Fin.isValue, Matrix.cons_val_zero] at h00
  have hreal : (2 * ceR5 / 5) * (ceR5 / 2) = 0 := by exact_mod_cast h00
  have h1 : (2 * ceR5 / 5) * (ceR5 / 2) = 1 := by
    ring_nf; rw [ceR5_sq]; ring
  linarith

private lemma ceResetMat_rank : ceResetMat.rank = 1 := by
  let col : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ => ceLineVec 0 i
  let row : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ j => ceF j
  have hfac : ceResetMat = col * row := by
    ext i j
    simp [ceResetMat, col, row, Matrix.mul_apply]
  have hle : ceResetMat.rank ≤ 1 := by
    rw [hfac]
    calc (col * row).rank ≤ col.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_width _
      _ = 1 := by simp
  have hpos : 0 < ceResetMat.rank := rank_pos_of_ne_zero ceResetMat_ne_zero
  omega

private def ceLineState (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 6)) (ε : Fin 6 → Bool),
    ∀ i : Fin 6, U *ᵥ ceLineVec i = (if ε i then (1 : ℂ) else -1) • ceLineVec (σ i)

private lemma ceLineState_one : ceLineState 1 :=
  ⟨1, fun _ => true, fun i => by simp⟩

private lemma ceLineState_mul {U V : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : ceLineState U) (hV : ceLineState V) : ceLineState (U * V) := by
  rcases hU with ⟨σ₁, ε₁, hU⟩
  rcases hV with ⟨σ₂, ε₂, hV⟩
  refine ⟨σ₁ * σ₂, fun i => (ε₂ i == ε₁ (σ₂ i)), fun i => ?_⟩
  rw [← Matrix.mulVec_mulVec, hV i, Matrix.mulVec_smul, hU (σ₂ i), smul_smul]
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : ε₁ (σ₂ i) = true <;> by_cases h2 : ε₂ i = true <;> simp [h1, h2]

private lemma ceLineState_gen (a : Fin 2) : ceLineState (ceUnitMat a) := by
  fin_cases a
  · refine ⟨cePerm0, fun _ => true, fun i => ?_⟩
    simpa [ceUnitMat] using ceA_mulVec_lineVec i
  · refine ⟨cePerm1, ceBSgn, fun i => ?_⟩
    simpa [ceUnitMat] using ceB_mulVec_lineVec i

private lemma ceLineState_set_finite : { U : Matrix (Fin 3) (Fin 3) ℂ | ceLineState U }.Finite := by
  let Φ : Matrix (Fin 3) (Fin 3) ℂ → (Fin 6 → Fin 3 → ℂ) := fun M i => M *ᵥ ceLineVec i
  have hΦ_inj : Function.Injective Φ := by
    intro M₁ M₂ h
    rw [← sub_eq_zero]
    refine ceLineVec_span_zero _ ?_ ?_ ?_
    · rw [Matrix.sub_mulVec, sub_eq_zero]; exact congr_fun h 0
    · rw [Matrix.sub_mulVec, sub_eq_zero]; exact congr_fun h 1
    · rw [Matrix.sub_mulVec, sub_eq_zero]; exact congr_fun h 5
  let target : Set (Fin 6 → Fin 3 → ℂ) :=
    Set.range fun p : Equiv.Perm (Fin 6) × (Fin 6 → Bool) =>
      fun i => (if p.2 i then (1 : ℂ) else -1) • ceLineVec (p.1 i)
  have htarget_fin : target.Finite := Set.finite_range _
  have him_sub : Φ '' { U : Matrix (Fin 3) (Fin 3) ℂ | ceLineState U } ⊆ target := by
    rintro _ ⟨U, ⟨σ, ε, hU⟩, rfl⟩
    exact ⟨(σ, ε), (funext hU).symm⟩
  exact Set.Finite.of_finite_image (htarget_fin.subset him_sub) hΦ_inj.injOn

private lemma ceReset_mul_unit_mul_reset {U : Matrix (Fin 3) (Fin 3) ℂ}
    {σ : Equiv.Perm (Fin 6)} {ε : Fin 6 → Bool}
    (hU : ∀ i : Fin 6, U *ᵥ ceLineVec i = (if ε i then (1 : ℂ) else -1) • ceLineVec (σ i)) :
    ceResetMat * U * ceResetMat =
      if σ 0 = 5 then 0
      else ((if ε 0 then (1 : ℂ) else -1) * ceZeta ^ (σ 0).1) • ceResetMat := by
  ext i j
  calc (ceResetMat * U * ceResetMat) i j
      = ∑ k : Fin 3, (∑ l : Fin 3, ceResetMat i l * U l k) * ceResetMat k j := by
          simp [Matrix.mul_apply]
    _ = ∑ k : Fin 3, (∑ l : Fin 3, ceLineVec 0 i * ceF l * U l k) * (ceLineVec 0 k * ceF j) := by
          simp [ceResetMat]
    _ = ceLineVec 0 i * ceF j * (∑ l : Fin 3, ceF l * (∑ k : Fin 3, U l k * ceLineVec 0 k)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    _ = (dotProduct ceF (U *ᵥ ceLineVec 0)) * (ceLineVec 0 i * ceF j) := by
          simp [dotProduct, Matrix.mulVec, mul_comm, mul_assoc]
    _ = (if σ 0 = 5 then 0 else ((if ε 0 then (1 : ℂ) else -1) * ceZeta ^ (σ 0).1)) *
          ceResetMat i j := by
          rw [hU 0, dotProduct_smul, ceF_dot_lineVec]
          by_cases h5 : σ 0 = 5
          · simp [h5]
          · simp [h5, ceResetMat, smul_eq_mul]
    _ = (if σ 0 = 5 then (0 : Matrix (Fin 3) (Fin 3) ℂ)
          else ((if ε 0 then (1 : ℂ) else -1) * ceZeta ^ (σ 0).1) • ceResetMat) i j := by
          by_cases h5 : σ 0 = 5 <;> simp [h5]

private noncomputable def ceScalar (b : Bool) (k : Fin 5) : ℂ :=
  (if b then (1 : ℂ) else -1) * ceZeta ^ k.1

private lemma ceScalar_ne_zero (b : Bool) (k : Fin 5) : ceScalar b k ≠ 0 := by
  unfold ceScalar
  refine mul_ne_zero ?_ (pow_ne_zero _ ceZeta_ne_zero)
  cases b <;> norm_num

private lemma ceScalar_mul (b₁ b₂ : Bool) (k₁ k₂ : Fin 5) :
    ceScalar b₁ k₁ * ceScalar b₂ k₂ =
      ceScalar (b₁ == b₂) ⟨(k₁.1 + k₂.1) % 5, Nat.mod_lt _ (by decide)⟩ := by
  unfold ceScalar
  have hpow : ceZeta ^ k₁.1 * ceZeta ^ k₂.1 = ceZeta ^ ((k₁.1 + k₂.1) % 5) := by
    rw [← pow_add]
    conv_lhs =>
      rw [← Nat.div_add_mod (k₁.1 + k₂.1) 5, pow_add, pow_mul, ceZeta_pow_five, one_pow, one_mul]
  rw [show ((if b₁ then (1 : ℂ) else -1) * ceZeta ^ k₁.1) *
      ((if b₂ then (1 : ℂ) else -1) * ceZeta ^ k₂.1) =
      ((if b₁ then (1 : ℂ) else -1) * (if b₂ then (1 : ℂ) else -1)) *
        (ceZeta ^ k₁.1 * ceZeta ^ k₂.1) by ring, hpow]
  congr 1
  cases b₁ <;> cases b₂ <;> norm_num

private noncomputable def ceSet : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {0} ∪ { U : Matrix (Fin 3) (Fin 3) ℂ | ceLineState U } ∪
    Set.range (fun p : (Bool × Fin 5) ×
        ({ U : Matrix (Fin 3) (Fin 3) ℂ // ceLineState U } ×
         { V : Matrix (Fin 3) (Fin 3) ℂ // ceLineState V }) =>
      ceScalar p.1.1 p.1.2 • (p.2.1.1 * ceResetMat * p.2.2.1))

private lemma ceSet_finite : ceSet.Finite := by
  have : Finite { U : Matrix (Fin 3) (Fin 3) ℂ // ceLineState U } := ceLineState_set_finite.to_subtype
  exact ((Set.finite_singleton 0).union ceLineState_set_finite).union (Set.finite_range _)

private lemma ceSet_mul {X Y : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ ceSet) (hY : Y ∈ ceSet) :
    X * Y ∈ ceSet := by
  rcases hX with (rfl | hU) | ⟨⟨⟨b₁, k₁⟩, ⟨⟨U₁, hU₁⟩, ⟨V₁, hV₁⟩⟩⟩, rfl⟩
  · simp only [zero_mul]; left; left; rfl
  · rcases hY with (rfl | hV) | ⟨⟨⟨b₂, k₂⟩, ⟨⟨U₂, hU₂⟩, ⟨V₂, hV₂⟩⟩⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · left; right; exact ceLineState_mul hU hV
    · right; refine ⟨((b₂, k₂), (⟨X * U₂, ceLineState_mul hU hU₂⟩, ⟨V₂, hV₂⟩)), ?_⟩
      dsimp only
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · rcases hY with (rfl | hV) | ⟨⟨⟨b₂, k₂⟩, ⟨⟨U₂, hU₂⟩, ⟨V₂, hV₂⟩⟩⟩, rfl⟩
    · simp only [mul_zero]; left; left; rfl
    · right; refine ⟨((b₁, k₁), (⟨U₁, hU₁⟩, ⟨V₁ * Y, ceLineState_mul hV₁ hV⟩)), ?_⟩
      dsimp only
      rw [Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    · dsimp only
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmid : (U₁ * ceResetMat * V₁) * (U₂ * ceResetMat * V₂) =
          U₁ * (ceResetMat * (V₁ * U₂) * ceResetMat) * V₂ := by
        simp only [Matrix.mul_assoc]
      rw [hmid]
      obtain ⟨σ, ε, hVU⟩ := ceLineState_mul hV₁ hU₂
      rw [ceReset_mul_unit_mul_reset hVU]
      by_cases h5 : σ 0 = 5
      · simp [h5]; left; left; rfl
      · simp only [h5, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        let k3 : Fin 5 := ⟨(σ 0).1, by have := (σ 0).2; omega⟩
        have hsc : ceScalar b₁ k₁ * ceScalar b₂ k₂ * ((if ε 0 then (1 : ℂ) else -1) * ceZeta ^ (σ 0).1) =
            (ceScalar b₁ k₁ * ceScalar b₂ k₂) * ceScalar (ε 0) k3 := by
          congr 1
        rw [hsc, ceScalar_mul, ceScalar_mul]
        right
        exact ⟨(((b₁ == b₂) == ε 0,
            ⟨((k₁.1 + k₂.1) % 5 + k3.1) % 5, Nat.mod_lt _ (by decide)⟩),
            (⟨U₁, hU₁⟩, ⟨V₂, hV₂⟩)), rfl⟩

private lemma ceMonoid_finite :
    Set.Finite (MatGenMonoid (Set.insert ceResetMat (Set.range ceUnitMat)) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hsub : (MatGenMonoid (Set.insert ceResetMat (Set.range ceUnitMat)) :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) ⊆ ceSet := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨a, rfl⟩
      · right
        refine ⟨((true, 0), (⟨1, ceLineState_one⟩, ⟨1, ceLineState_one⟩)), ?_⟩
        simp [ceScalar]
      · left; right; exact ceLineState_gen a
    | one => left; right; exact ceLineState_one
    | mul _ _ _ _ hx hy => exact ceSet_mul hx hy
  exact ceSet_finite.subset hsub

private def ceGapPerm (g : List (Fin 2)) : Equiv.Perm (Fin 6) :=
  g.foldl (fun p a => ceUnitPerm a * p) 1

private noncomputable def ceGen : Fin 2 ⊕ Unit → Matrix (Fin 3) (Fin 3) ℂ :=
  Sum.elim ceUnitMat (fun _ => ceResetMat)

private lemma ce_eval_unitWord_gen (l : List (Fin 2)) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (p₀ : Equiv.Perm (Fin 6)) (ε₀ : Fin 6 → Bool)
    (hM : ∀ i : Fin 6, M *ᵥ ceLineVec i = (if ε₀ i then (1 : ℂ) else -1) • ceLineVec (p₀ i)) :
    ∃ ε : Fin 6 → Bool,
      ∀ i : Fin 6, (evalMatWord (l.map ceUnitMat) * M) *ᵥ ceLineVec i =
        (if ε i then (1 : ℂ) else -1) • ceLineVec ((l.foldl (fun p a => ceUnitPerm a * p) p₀) i) := by
  induction l generalizing M p₀ ε₀ with
  | nil =>
    exact ⟨ε₀, fun i => by simpa using hM i⟩
  | cons a l ih =>
    simp only [List.map_cons, evalMatWord_cons, List.foldl_cons, Matrix.mul_assoc]
    have ha_state : ∃ εa : Fin 6 → Bool,
        ∀ i : Fin 6, ceUnitMat a *ᵥ ceLineVec i =
          (if εa i then (1 : ℂ) else -1) • ceLineVec (ceUnitPerm a i) := by
      fin_cases a
      · refine ⟨fun _ => true, fun i => ?_⟩
        simpa [ceUnitMat, ceUnitPerm] using ceA_mulVec_lineVec i
      · refine ⟨ceBSgn, fun i => ?_⟩
        simpa [ceUnitMat, ceUnitPerm] using ceB_mulVec_lineVec i
    rcases ha_state with ⟨εa, ha⟩
    refine ih (ceUnitMat a * M) (ceUnitPerm a * p₀) (fun i => ε₀ i == εa (p₀ i)) ?_
    intro i
    rw [← Matrix.mulVec_mulVec, hM i, Matrix.mulVec_smul, ha (p₀ i), smul_smul]
    simp only [Equiv.Perm.mul_apply]
    congr 1
    by_cases h1 : ε₀ i = true <;> by_cases h2 : εa (p₀ i) = true <;> simp [h1, h2]

private lemma ce_eval_unitWord_state (l : List (Fin 2)) :
    ∃ ε : Fin 6 → Bool,
      ∀ i : Fin 6, evalMatWord (l.map ceUnitMat) *ᵥ ceLineVec i =
        (if ε i then (1 : ℂ) else -1) • ceLineVec (ceGapPerm l i) := by
  simpa [ceGapPerm] using
    ce_eval_unitWord_gen l 1 1 (fun _ => true) (fun i => by simp)

private lemma ce_eval_unitWord_isUnit (l : List (Fin 2)) :
    IsUnit (evalMatWord (l.map ceUnitMat)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, evalMatWord_cons]
    exact ih.mul (ceUnitMat_isUnit a)

private lemma ce_eval_wordWithH_mid (gaps : List (List (Fin 2))) :
    (∃ g ∈ gaps, ceGapPerm g 0 = 5) ∧ evalMatWord ((wordWithH [] gaps []).map ceGen) = 0 ∨
    (∀ g ∈ gaps, ceGapPerm g 0 ≠ 5) ∧
      ∃ c : ℂ, c ≠ 0 ∧ evalMatWord ((wordWithH [] gaps []).map ceGen) = c • ceResetMat := by
  induction gaps with
  | nil =>
    right
    refine ⟨fun _ h => by simp at h, 1, one_ne_zero, ?_⟩
    simp [wordWithH, ceGen]
  | cons g gs ih =>
    have hsplit : wordWithH ([] : List (Fin 2)) (g :: gs) [] =
        [Sum.inr ()] ++ g.map Sum.inl ++ wordWithH ([] : List (Fin 2)) gs [] := by
      rw [wordWithH, wordWithH_split_ends g gs []]
      simp
    have hmap : (wordWithH ([] : List (Fin 2)) (g :: gs) []).map ceGen =
        [ceResetMat] ++ g.map ceUnitMat ++ (wordWithH ([] : List (Fin 2)) gs []).map ceGen := by
      rw [hsplit]
      simp [List.map_append, List.map_map, ceGen, Function.comp_def]
    rw [hmap, evalMatWord_append, evalMatWord_append, evalMatWord_singleton]
    rcases ih with ⟨⟨g', hg', h5⟩, hev⟩ | ⟨hgs_ne, c, hc_ne, hev⟩
    · left
      exact ⟨⟨g', List.mem_cons_of_mem _ hg', h5⟩, by simp [hev]⟩
    · obtain ⟨ε, hε⟩ := ce_eval_unitWord_state g
      rw [hev, Matrix.smul_mul, ← Matrix.mul_assoc, ceReset_mul_unit_mul_reset hε]
      by_cases hg5 : ceGapPerm g 0 = 5
      · left
        refine ⟨⟨g, List.mem_cons_self, hg5⟩, ?_⟩
        simp [hg5]
      · right
        refine ⟨fun g' hg' => ?_, c * ((if ε 0 then (1 : ℂ) else -1) * ceZeta ^ (ceGapPerm g 0).1), ?_, ?_⟩
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact hg5
          · exact hgs_ne g' hg''
        · refine mul_ne_zero hc_ne (mul_ne_zero ?_ (pow_ne_zero _ ceZeta_ne_zero))
          cases ε 0 <;> norm_num
        · simp [hg5, smul_smul]

private lemma ce_zero_word_iff (w : List (Fin 2 ⊕ Unit)) :
    evalMatWord (w.map ceGen) = 0 ↔
      ∃ (pre : List (Fin 2 ⊕ Unit)) (gap : List (Fin 2)) (_suf : List (Fin 2 ⊕ Unit)),
        w = pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ _suf ∧
        ceGapPerm gap 0 = 5 := by
  by_cases hwin : Sum.inr () ∈ w
  · obtain ⟨pre, gaps, suf, rfl⟩ := exists_wordWithH_of_mem_inr w hwin
    have hsplit := wordWithH_split_ends pre gaps suf
    have hmap : (wordWithH pre gaps suf).map ceGen =
        pre.map ceUnitMat ++ (wordWithH ([] : List (Fin 2)) gaps []).map ceGen ++ suf.map ceUnitMat := by
      conv_lhs => rw [hsplit]
      simp [List.map_append, List.map_map, ceGen, Function.comp_def]
    rw [hmap, evalMatWord_append, evalMatWord_append]
    have hunit_suf : IsUnit (evalMatWord (suf.map ceUnitMat)) := ce_eval_unitWord_isUnit suf
    have hunit_pre : IsUnit (evalMatWord (pre.map ceUnitMat)) := ce_eval_unitWord_isUnit pre
    have hzero_iff : evalMatWord (suf.map ceUnitMat) *
        (evalMatWord ((wordWithH ([] : List (Fin 2)) gaps []).map ceGen) *
          evalMatWord (pre.map ceUnitMat)) = 0 ↔
        ∃ g ∈ gaps, ceGapPerm g 0 = 5 := by
      rw [hunit_suf.mul_right_eq_zero, hunit_pre.mul_left_eq_zero]
      rcases ce_eval_wordWithH_mid gaps with ⟨hex, hev⟩ | ⟨hne, c, hc_ne, hev⟩
      · rw [hev]
        exact iff_of_true rfl hex
      · rw [hev, smul_eq_zero]
        refine iff_of_false (not_or.mpr ⟨hc_ne, ceResetMat_ne_zero⟩) ?_
        rintro ⟨g, hg, h5⟩
        exact hne g hg h5
    rw [hzero_iff]
    exact exists_gap_mem_wordWithH_iff (fun g => ceGapPerm g 0 = 5) pre gaps suf
  · obtain ⟨l, rfl⟩ := list_map_inl_of_inr_not_mem_local w hwin
    have hmap : (l.map Sum.inl).map ceGen = l.map ceUnitMat := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hne : evalMatWord (l.map ceUnitMat) ≠ 0 := (ce_eval_unitWord_isUnit l).ne_zero
    refine iff_of_false hne ?_
    rintro ⟨pre, gap, suf, heq, _⟩
    have hmem : Sum.inr () ∈ pre ++ [Sum.inr ()] ++ gap.map Sum.inl ++ [Sum.inr ()] ++ suf := by
      simp
    rw [← heq] at hmem
    exact hwin hmem

private lemma ce_gapPerm_val_le (g : List (Fin 2)) (p₀ : Equiv.Perm (Fin 6)) (x : Fin 6) :
    ((g.foldl (fun p a => ceUnitPerm a * p) p₀) x).1 ≤ (p₀ x).1 + g.length := by
  induction g generalizing p₀ with
  | nil => simp
  | cons a g ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hstep : ∀ y : Fin 6, (ceUnitPerm a y).1 ≤ y.1 + 1 := by
      intro y
      fin_cases a <;> fin_cases y <;> decide
    have h1 := ih (ceUnitPerm a * p₀)
    have h2 := hstep (p₀ x)
    change ((g.foldl (fun p b => ceUnitPerm b * p) (ceUnitPerm a * p₀)) x).1 ≤
      (p₀ x).1 + (g.length + 1)
    have h3 : ((ceUnitPerm a * p₀) x).1 ≤ (p₀ x).1 + 1 := by
      simpa [Equiv.Perm.mul_apply] using h2
    omega

private lemma ce_witness_zero :
    ceGapPerm [0, 0, 0, 0, 1] 0 = 5 := by
  decide

private noncomputable def ceLineAction : LineActionData ℂ 3 6 where
  startLine := 0
  targetLine := 5
  start_ne_target := by decide
  numUnits := 2
  unitMat := ceUnitMat
  unitPerm := ceUnitPerm
  unitPerm_even a := by
    fin_cases a
    · simpa [ceUnitPerm] using cePerm0_mem_alt
    · simpa [ceUnitPerm] using cePerm1_mem_alt
  resetMat := ceResetMat
  reset_rank_one := ceResetMat_rank
  monoid_finite := ceMonoid_finite
  zero_mem := by
    let w : List (Fin 2 ⊕ Unit) :=
      [Sum.inr (), Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inr ()]
    have hev : evalMatWord (w.map ceGen) = 0 := by
      rw [ce_zero_word_iff w]
      exact ⟨[], [0, 0, 0, 0, 1], [], by simp [w], ce_witness_zero⟩
    rw [← hev]
    refine evalMatWord_mem_matGenMonoid fun A hA => ?_
    rcases List.mem_map.mp hA with ⟨x, _, rfl⟩
    cases x with
    | inl a => exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
    | inr _ => exact Set.mem_insert _ _
  zero_word_iff := ce_zero_word_iff

private lemma ceLineAction_shortestZeroLen :
    shortestZeroLen (Set.insert ceResetMat (Set.range ceUnitMat)) = 7 := by
  let Lset : Set (Matrix (Fin 3) (Fin 3) ℂ) := Set.insert ceResetMat (Set.range ceUnitMat)
  let w0 : List (Fin 2 ⊕ Unit) :=
    [Sum.inr (), Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 0, Sum.inl 1, Sum.inr ()]
  have hLset_eq : Lset = Set.range ceGen := by
    ext A; constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
    · rintro ⟨a | _, rfl⟩
      · exact Set.mem_insert_of_mem _ ⟨a, rfl⟩
      · exact Set.mem_insert _ _
  have hw0_mem : ∀ A ∈ w0.map ceGen, A ∈ Lset := fun A hA => by
    rcases List.mem_map.mp hA with ⟨x, _, rfl⟩
    rw [hLset_eq]
    exact ⟨x, rfl⟩
  have hw0_eval : evalMatWord (w0.map ceGen) = 0 := by
    rw [ce_zero_word_iff w0]
    exact ⟨[], [0, 0, 0, 0, 1], [], by simp [w0], ce_witness_zero⟩
  have hle : shortestZeroLen Lset ≤ 7 :=
    (shortestZeroLen_le_of_word hw0_mem hw0_eval).trans_eq (by simp [w0])
  have hge : 7 ≤ shortestZeroLen Lset := by
    obtain ⟨w', hw'_mem, hw'_len, hw'_eval⟩ := exists_shortest_zero_word ceLineAction.zero_mem
    have hw'_lift : ∀ A ∈ w', ∃ x : Fin 2 ⊕ Unit, ceGen x = A := by
      intro A hA
      change A ∈ Set.range ceGen
      rw [← hLset_eq]
      exact hw'_mem A hA
    obtain ⟨w, rfl⟩ := exists_list_map_of_mem_local hw'_lift
    obtain ⟨pre, gap, suf, hw_eq, hgap⟩ := (ce_zero_word_iff w).mp hw'_eval
    have hgap_len : 5 ≤ gap.length := by
      have hv := ce_gapPerm_val_le gap 1 0
      change (ceGapPerm gap 0).1 ≤ ((1 : Equiv.Perm (Fin 6)) 0).1 + gap.length at hv
      rw [hgap] at hv
      simp at hv
      omega
    have hw_len : 7 ≤ w.length := by
      rw [hw_eq]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega
    calc 7 ≤ w.length := hw_len
      _ = (w.map ceGen).length := (List.length_map _).symm
      _ = shortestZeroLen Lset := hw'_len
  exact le_antisymm hle hge

end ComplexExcessOne

section ComplexRankOne

private lemma complex_exists_sq_eq (z : ℂ) : ∃ w : ℂ, w * w = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_plus : 0 ≤ (r + z.re) / 2 := by
    have hprod : 0 ≤ (r - z.re) * (r + z.re) := by nlinarith [hr_sq, sq_nonneg z.im]
    nlinarith
  have hr_minus : 0 ≤ (r - z.re) / 2 := by
    have hprod : 0 ≤ (r - z.re) * (r + z.re) := by nlinarith [hr_sq, sq_nonneg z.im]
    nlinarith
  let x : ℝ := Real.sqrt ((r + z.re) / 2)
  let y0 : ℝ := Real.sqrt ((r - z.re) / 2)
  let y : ℝ := if 0 ≤ z.im then y0 else -y0
  have hx_sq : x ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hr_plus
  have hy0_sq : y0 ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hr_minus
  have hy_sq : y ^ 2 = (r - z.re) / 2 := by
    dsimp only [y]
    split_ifs <;> simp [hy0_sq]
  refine ⟨⟨x, y⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    linarith [hx_sq, hy_sq]
  · simp only [Complex.mul_im]
    have h2xy_sq : (2 * x * y) ^ 2 = z.im ^ 2 := by
      calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
        _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hx_sq, hy_sq]
        _ = r ^ 2 - z.re ^ 2 := by ring
        _ = z.im ^ 2 := by linarith [hr_sq]
    have hmul : (2 * x * y - z.im) * (2 * x * y + z.im) = 0 := by linarith [h2xy_sq]
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hy0_nn : 0 ≤ y0 := Real.sqrt_nonneg _
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · by_cases him : 0 ≤ z.im
      · have hy_nn : 0 ≤ y := by simp [y, him, hy0_nn]
        have hprod_nn : 0 ≤ 2 * x * y := by positivity
        linarith
      · have him_lt : z.im < 0 := lt_of_not_ge him
        have hy_np : y ≤ 0 := by simp [y, him, hy0_nn]
        have hprod_np : 2 * x * y ≤ 0 := by nlinarith
        linarith

private lemma mat2_exists_eigenvector (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (lam : ℂ) (v : Fin 2 → ℂ), v ≠ 0 ∧ A *ᵥ v = lam • v := by
  let tr : ℂ := A 0 0 + A 1 1
  let detA : ℂ := A 0 0 * A 1 1 - A 0 1 * A 1 0
  obtain ⟨d, hd⟩ := complex_exists_sq_eq (tr ^ 2 - 4 * detA)
  let lam : ℂ := (tr + d) / 2
  have hchar : (A 0 0 - lam) * (A 1 1 - lam) - A 0 1 * A 1 0 = 0 := by
    have h1 : lam ^ 2 - tr * lam + detA = (d * d - (tr ^ 2 - 4 * detA)) / 4 := by
      dsimp only [lam]; ring
    have h2 : d * d - (tr ^ 2 - 4 * detA) = 0 := sub_eq_zero.mpr hd
    rw [h2, zero_div] at h1
    linear_combination h1
  by_cases h01 : A 0 1 ≠ 0
  · refine ⟨lam, ![A 0 1, lam - A 0 0], ?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      simp at h0
      exact h01 h0
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination -hchar
  · push Not at h01
    by_cases h11 : A 1 1 = lam
    · refine ⟨lam, ![0, 1], ?_, ?_⟩
      · intro h
        have h1 := congr_fun h 1
        simp at h1
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11]
    · have h00 : A 0 0 = lam := by
        have hprod : (A 0 0 - lam) * (A 1 1 - lam) = 0 := by
          rw [h01, zero_mul, sub_zero] at hchar; exact hchar
        rcases mul_eq_zero.mp hprod with h | h
        · exact sub_eq_zero.mp h
        · exact absurd (sub_eq_zero.mp h) h11
      refine ⟨lam, ![A 1 1 - lam, -A 1 0], ?_, ?_⟩
      · intro h
        have h0 := congr_fun h 0
        simp at h0
        exact h11 (sub_eq_zero.mp h0)
      · ext i; fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma mat2_diagonalize_of_finite_order {A : Matrix (Fin 2) (Fin 2) ℂ} {N : ℕ}
    (hN : 0 < N) (hAN : A ^ N = 1) :
    (∃ lam : ℂ, lam ^ N = 1 ∧ A = lam • 1) ∨
      (∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (lam μ : ℂ),
        IsUnit M ∧ lam ^ N = 1 ∧ μ ^ N = 1 ∧ lam ≠ μ ∧
          A = M * !![lam, 0; 0, μ] * M⁻¹) := by
  obtain ⟨lam, v, hv_ne, hv_eig⟩ := mat2_exists_eigenvector A
  let w : Fin 2 → ℂ := if v 0 ≠ 0 then ![0, 1] else ![1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then v i else w i
  have hP_det : P.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    by_cases hv0 : v 0 ≠ 0
    · simp [P, w, hv0]
    · have hv0' : v 0 = 0 := not_not.mp hv0
      have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv_ne
        ext i; fin_cases i
        · exact hv0'
        · exact h1
      simp [P, w, hv0', hv1]
  have hP_unit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (Ne.isUnit hP_det)
  have hP_det_unit : IsUnit P.det := Ne.isUnit hP_det
  have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det_unit
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det_unit
  let T : Matrix (Fin 2) (Fin 2) ℂ := P⁻¹ * A * P
  have hPe0 : P *ᵥ ![1, 0] = v := by
    ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hTe0 : T *ᵥ ![1, 0] = ![lam, 0] := by
    calc T *ᵥ ![1, 0] = (P⁻¹ * A * P) *ᵥ ![1, 0] := rfl
      _ = P⁻¹ *ᵥ (A *ᵥ (P *ᵥ ![1, 0])) := by simp [← Matrix.mulVec_mulVec]
      _ = P⁻¹ *ᵥ (lam • v) := by rw [hPe0, hv_eig]
      _ = lam • (P⁻¹ *ᵥ (P *ᵥ ![1, 0])) := by rw [Matrix.mulVec_smul, hPe0]
      _ = lam • ((P⁻¹ * P) *ᵥ ![1, 0]) := by rw [Matrix.mulVec_mulVec]
      _ = ![lam, 0] := by rw [hP_inv_mul, Matrix.one_mulVec]; ext i; fin_cases i <;> simp
  have hT00 : T 0 0 = lam := by
    have h := congr_fun hTe0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hT10 : T 1 0 = 0 := by
    have h := congr_fun hTe0 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  set c : ℂ := T 0 1
  set μ : ℂ := T 1 1
  have hT_eq : T = !![lam, c; 0, μ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hT00, hT10, c, μ]
  have hT_pow : ∀ n : ℕ, T ^ n = P⁻¹ * A ^ n * P := by
    intro n
    induction n with
    | zero => simp [hP_inv_mul]
    | succ n ih =>
      calc T ^ (n + 1) = T ^ n * T := pow_succ T n
        _ = (P⁻¹ * A ^ n * P) * (P⁻¹ * A * P) := by rw [ih]
        _ = P⁻¹ * A ^ n * (P * P⁻¹) * A * P := by simp only [Matrix.mul_assoc]
        _ = P⁻¹ * (A ^ n * A) * P := by rw [hP_mul_inv]; simp only [Matrix.mul_assoc, mul_one]
        _ = P⁻¹ * A ^ (n + 1) * P := by rw [← pow_succ]
  have hTN : T ^ N = 1 := by rw [hT_pow N, hAN, mul_one, hP_inv_mul]
  have hT_pow_entries : ∀ n : ℕ, (T ^ n) 0 0 = lam ^ n ∧ (T ^ n) 1 0 = 0 ∧ (T ^ n) 1 1 = μ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rcases ih with ⟨h00, h10, h11⟩
      rw [pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, hT00, hT10, pow_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, hT00, hT10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10, h11, μ, pow_succ]
  have hlamN : lam ^ N = 1 := by
    have h := (hT_pow_entries N).1
    rw [hTN] at h
    simpa using h.symm
  have hμN : μ ^ N = 1 := by
    have h := (hT_pow_entries N).2.2
    rw [hTN] at h
    simpa using h.symm
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hpow : lam ^ N = 0 := by rw [h0]; exact zero_pow hN.ne'
    rw [hlamN] at hpow
    exact one_ne_zero hpow
  have hA_conj : A = P * T * P⁻¹ := by
    calc A = 1 * A * 1 := by simp
      _ = (P * P⁻¹) * A * (P * P⁻¹) := by rw [hP_mul_inv]
      _ = P * (P⁻¹ * A * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
  by_cases hlm : lam = μ
  · left
    have hT_pow_01 : ∀ n : ℕ, (T ^ (n + 1)) 0 1 = ((n + 1 : ℕ) : ℂ) * lam ^ n * c := by
      intro n
      induction n with
      | zero => simp [c]
      | succ n ih =>
        have h00 := (hT_pow_entries (n + 1)).1
        rw [pow_succ]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
        rw [h00, ih, show T 0 1 = c from rfl, show T 1 1 = lam from hlm.symm]
        push_cast
        ring
    rcases Nat.exists_eq_succ_of_ne_zero hN.ne' with ⟨m, rfl⟩
    have h01_zero : (T ^ (m + 1)) 0 1 = 0 := by rw [hTN]; simp
    rw [hT_pow_01 m] at h01_zero
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hlm_ne : lam ^ m ≠ 0 := pow_ne_zero m hlam_ne
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp h01_zero with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' hm1_ne
        · exact absurd h' hlm_ne
      · exact h
    have hT_scal : T = lam • 1 := by
      rw [hT_eq, hc0, hlm]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨lam, hlamN, ?_⟩
    rw [hA_conj, hT_scal, Matrix.mul_smul, Matrix.smul_mul, mul_one, hP_mul_inv]
  · right
    let q : ℂ := c / (μ - lam)
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1, q; 0, 1]
    let Qinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -q; 0, 1]
    have hQQinv : Q * Qinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hQinvQ : Qinv * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
    have hQ_unit : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
    have hQ_inv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_right_inv hQQinv
    have hTQ : T * Q = Q * !![lam, 0; 0, μ] := by
      rw [hT_eq]
      have hne : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
      dsimp only [q]
      field_simp [hne]
      ring
    have hT_diag : T = Q * !![lam, 0; 0, μ] * Q⁻¹ := by
      rw [hQ_inv_eq]
      calc T = T * (Q * Qinv) := by rw [hQQinv, mul_one]
        _ = (T * Q) * Qinv := by dsimp only [T]; simp only [Matrix.mul_assoc]
        _ = Q * !![lam, 0; 0, μ] * Qinv := by rw [hTQ]
    let M := P * Q
    have hM_unit : IsUnit M := hP_unit.mul hQ_unit
    have hM_inv : M⁻¹ = Q⁻¹ * P⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc (P * Q) * (Q⁻¹ * P⁻¹) = P * (Q * Q⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = P * 1 * P⁻¹ := by rw [hQ_inv_eq, hQQinv]
        _ = 1 := by rw [mul_one, hP_mul_inv]
    refine ⟨M, lam, μ, hM_unit, hlamN, hμN, hlm, ?_⟩
    rw [hA_conj, hT_diag, hM_inv]
    simp only [M, Matrix.mul_assoc]

private lemma complex_rank_one_factor {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM0 : M ≠ 0) (hM_nu : ¬ IsUnit M) :
    ∃ (u f : Fin 2 → ℂ), u ≠ 0 ∧ f ≠ 0 ∧ ∀ i j : Fin 2, M i j = u i * f j := by
  have hdet_nu : ¬ IsUnit M.det := by
    intro h
    exact hM_nu ((Matrix.isUnit_iff_isUnit_det M).mpr h)
  have hdet0 : M.det = 0 := by
    by_contra h
    exact hdet_nu (Ne.isUnit h)
  rw [Matrix.det_fin_two] at hdet0
  have hcross : M 0 0 * M 1 1 = M 0 1 * M 1 0 := sub_eq_zero.mp hdet0
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨![M 0 0, M 1 0], ![1, M 0 1 / M 0 0], ?_, ?_, ?_⟩
    · intro h; exact h00 (by simpa using congr_fun h 0)
    · intro h; have h0 := congr_fun h 0; simp at h0
    · intro i j; fin_cases i <;> fin_cases j
      · simp
      · simp [mul_div_cancel₀ _ h00]
      · simp
      · simp; field_simp [h00]; linear_combination hcross
  · push Not at h00
    by_cases h10 : M 1 0 ≠ 0
    · have h01 : M 0 1 = 0 := by
        rw [h00, zero_mul] at hcross
        exact (mul_eq_zero.mp hcross.symm).resolve_right h10
      refine ⟨![0, M 1 0], ![1, M 1 1 / M 1 0], ?_, ?_, ?_⟩
      · intro h; exact h10 (by simpa using congr_fun h 1)
      · intro h; have h0 := congr_fun h 0; simp at h0
      · intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, mul_div_cancel₀ _ h10]
    · push Not at h10
      refine ⟨![M 0 1, M 1 1], ![0, 1], ?_, ?_, ?_⟩
      · intro h
        apply hM0
        ext i j; fin_cases i <;> fin_cases j
        · exact h00
        · simpa using congr_fun h 0
        · exact h10
        · simpa using congr_fun h 1
      · intro h; have h1 := congr_fun h 1; simp at h1
      · intro i j; fin_cases i <;> fin_cases j <;> simp [h00, h10]

private lemma complex_circle_three_points_false {b : ℂ} (hb : b ≠ 0) {c : ℝ}
    {z : Fin 3 → ℂ} (hinj : Function.Injective z)
    (hnorm : ∀ i : Fin 3, Complex.normSq (z i) = 1)
    (hline : ∀ i : Fin 3, b.re * (z i).re + b.im * (z i).im = c) : False := by
  have hbnorm : b.re ^ 2 + b.im ^ 2 ≠ 0 := by
    intro h0
    apply hb
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  by_cases hre : b.re ≠ 0
  · have hlin : ∀ i : Fin 3, b.re * (z i).re = c - b.im * (z i).im :=
      fun i => by linarith [hline i]
    have hy_inj : Function.Injective (fun i => (z i).im) := by
      intro i j hij
      dsimp only at hij
      apply hinj
      apply Complex.ext
      · refine mul_left_cancel₀ hre ?_
        rw [hlin i, hlin j, hij]
      · exact hij
    have hquad : ∀ i : Fin 3,
        (b.re ^ 2 + b.im ^ 2) * ((z i).im) ^ 2 - 2 * c * b.im * (z i).im + (c ^ 2 - b.re ^ 2) = 0 := by
      intro i
      have hni := hnorm i
      rw [Complex.normSq_apply] at hni
      have hli := hlin i
      linear_combination (b.re ^ 2) * hni - (b.re * (z i).re + (c - b.im * (z i).im)) * hli
    set y0 := (z 0).im
    set y1 := (z 1).im
    set y2 := (z 2).im
    have hy01 : y0 - y1 ≠ 0 := sub_ne_zero.mpr (hy_inj.ne (by decide))
    have hy02 : y0 - y2 ≠ 0 := sub_ne_zero.mpr (hy_inj.ne (by decide))
    have hy12 : y1 - y2 ≠ 0 := sub_ne_zero.mpr (hy_inj.ne (by decide))
    have hd01 : (y0 - y1) * ((b.re ^ 2 + b.im ^ 2) * (y0 + y1) - 2 * c * b.im) = 0 := by
      linear_combination hquad 0 - hquad 1
    have h01 : (b.re ^ 2 + b.im ^ 2) * (y0 + y1) - 2 * c * b.im = 0 :=
      (mul_eq_zero.mp hd01).resolve_left hy01
    have hd02 : (y0 - y2) * ((b.re ^ 2 + b.im ^ 2) * (y0 + y2) - 2 * c * b.im) = 0 := by
      linear_combination hquad 0 - hquad 2
    have h02 : (b.re ^ 2 + b.im ^ 2) * (y0 + y2) - 2 * c * b.im = 0 :=
      (mul_eq_zero.mp hd02).resolve_left hy02
    have h12 : (b.re ^ 2 + b.im ^ 2) * (y1 - y2) = 0 := by
      linear_combination h01 - h02
    exact (mul_ne_zero hbnorm hy12) h12
  · have him : b.im ≠ 0 := by
      intro h0
      apply hbnorm
      have : b.re = 0 := not_not.mp hre
      rw [this, h0]; ring
    have hlin : ∀ i : Fin 3, b.im * (z i).im = c - b.re * (z i).re :=
      fun i => by linarith [hline i]
    have hx_inj : Function.Injective (fun i => (z i).re) := by
      intro i j hij
      dsimp only at hij
      apply hinj
      apply Complex.ext
      · exact hij
      · refine mul_left_cancel₀ him ?_
        rw [hlin i, hlin j, hij]
    have hquad : ∀ i : Fin 3,
        (b.re ^ 2 + b.im ^ 2) * ((z i).re) ^ 2 - 2 * c * b.re * (z i).re + (c ^ 2 - b.im ^ 2) = 0 := by
      intro i
      have hni := hnorm i
      rw [Complex.normSq_apply] at hni
      have hli := hlin i
      linear_combination (b.im ^ 2) * hni - (b.im * (z i).im + (c - b.re * (z i).re)) * hli
    set x0 := (z 0).re
    set x1 := (z 1).re
    set x2 := (z 2).re
    have hx01 : x0 - x1 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
    have hx02 : x0 - x2 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
    have hx12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (by decide))
    have hd01 : (x0 - x1) * ((b.re ^ 2 + b.im ^ 2) * (x0 + x1) - 2 * c * b.re) = 0 := by
      linear_combination hquad 0 - hquad 1
    have h01 : (b.re ^ 2 + b.im ^ 2) * (x0 + x1) - 2 * c * b.re = 0 :=
      (mul_eq_zero.mp hd01).resolve_left hx01
    have hd02 : (x0 - x2) * ((b.re ^ 2 + b.im ^ 2) * (x0 + x2) - 2 * c * b.re) = 0 := by
      linear_combination hquad 0 - hquad 2
    have h02 : (b.re ^ 2 + b.im ^ 2) * (x0 + x2) - 2 * c * b.re = 0 :=
      (mul_eq_zero.mp hd02).resolve_left hx02
    have h12 : (b.re ^ 2 + b.im ^ 2) * (x1 - x2) = 0 := by
      linear_combination h01 - h02
    exact (mul_ne_zero hbnorm hx12) h12

private lemma complex_circle_zero_or_unit_order_le_three
    {a b ζ : ℂ} {N : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hN : 0 < N)
    (hζN : ζ ^ N = 1) (hζ1 : ζ ≠ 1)
    (hvals : ∀ j : ℕ, a * ζ ^ j + b = 0 ∨ Complex.normSq (a * ζ ^ j + b) = 1)
    (hj0 : ∃ j₀ : ℕ, a * ζ ^ j₀ + b = 0) :
    ∃ j : ℕ, j ≤ 2 ∧ a * ζ ^ j + b = 0 := by
  classical
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have hpow : ζ ^ N = 0 := by rw [h0]; exact zero_pow hN.ne'
    rw [hζN] at hpow
    exact one_ne_zero hpow
  have hζ_norm : Complex.normSq ζ = 1 := by
    have hpow : (Complex.normSq ζ) ^ N = 1 := by
      rw [← map_pow, hζN, Complex.normSq_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (Complex.normSq_nonneg ζ) hlt hN.ne').ne hpow
    · exact (one_lt_pow₀ hgt hN.ne').ne' hpow
  have hex : ∃ m : ℕ, 0 < m ∧ ζ ^ m = 1 := ⟨N, hN, hζN⟩
  let k : ℕ := Nat.find hex
  have hk_spec : 0 < k ∧ ζ ^ k = 1 := Nat.find_spec hex
  have hk_pos : 0 < k := hk_spec.1
  have hk_pow : ζ ^ k = 1 := hk_spec.2
  have hk_min : ∀ m : ℕ, 0 < m → m < k → ζ ^ m ≠ 1 := by
    intro m hm hlt hpow
    exact Nat.find_min hex hlt ⟨hm, hpow⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hk_pow
    exact hζ1 hk_pow
  have hk_le3 : k ≤ 3 := by
    by_contra hk4
    have hk_ge4 : 4 ≤ k := by omega
    let w : Fin 4 → ℂ := fun j => a * ζ ^ j.1 + b
    have hw_inj : Function.Injective w := by
      have h_of_lt : ∀ i j : Fin 4, i.1 < j.1 → w i = w j → False := by
        intro i j hij_lt hij
        have hmul : a * ζ ^ i.1 = a * ζ ^ j.1 := add_right_cancel hij
        have hpow_eq : ζ ^ i.1 = ζ ^ j.1 := mul_left_cancel₀ ha hmul
        have hsplit : j.1 = i.1 + (j.1 - i.1) := by omega
        have hpow_eq2 : ζ ^ i.1 * 1 = ζ ^ i.1 * ζ ^ (j.1 - i.1) := by
          calc ζ ^ i.1 * 1 = ζ ^ i.1 := mul_one _
            _ = ζ ^ j.1 := hpow_eq
            _ = ζ ^ (i.1 + (j.1 - i.1)) := by rw [← hsplit]
            _ = ζ ^ i.1 * ζ ^ (j.1 - i.1) := pow_add _ _ _
        have hpow1 : ζ ^ (j.1 - i.1) = 1 := (mul_left_cancel₀ (pow_ne_zero _ hζ_ne) hpow_eq2).symm
        exact hk_min (j.1 - i.1) (by omega) (by omega) hpow1
      intro i j hij
      rcases lt_trichotomy i.1 j.1 with hij_lt | hij_eq | hij_gt
      · exact absurd hij (h_of_lt i j hij_lt)
      · exact Fin.ext hij_eq
      · exact absurd hij.symm (h_of_lt j i hij_gt)
    have hw_dist : ∀ j : Fin 4, Complex.normSq (w j - b) = Complex.normSq a := by
      intro j
      change Complex.normSq (a * ζ ^ j.1 + b - b) = Complex.normSq a
      rw [add_sub_cancel_right, Complex.normSq_mul, map_pow, hζ_norm, one_pow, mul_one]
    have hw_line : ∀ j : Fin 4, w j ≠ 0 →
        b.re * (w j).re + b.im * (w j).im = (1 + Complex.normSq b - Complex.normSq a) / 2 := by
      intro j hwj
      have hnorm : Complex.normSq (w j) = 1 := (hvals j.1).resolve_left hwj
      have hsub := Complex.normSq_sub (w j) b
      rw [hw_dist j, hnorm] at hsub
      have hre : ((w j) * starRingEnd ℂ b).re = b.re * (w j).re + b.im * (w j).im := by
        simp [Complex.mul_re]; ring
      linarith
    have hnorm_nz : ∀ j : Fin 4, w j ≠ 0 → Complex.normSq (w j) = 1 :=
      fun j hwj => (hvals j.1).resolve_left hwj
    by_cases h0 : w 0 = 0
    · refine complex_circle_three_points_false hb (c := (1 + Complex.normSq b - Complex.normSq a) / 2) (z := ![w 1, w 2, w 3]) ?_ ?_ ?_
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
        all_goals exact absurd (hw_inj hij) (by decide)
      · intro i; fin_cases i
        · exact hnorm_nz 1 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
        · exact hnorm_nz 2 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
        · exact hnorm_nz 3 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
      · intro i; fin_cases i
        · exact hw_line 1 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
        · exact hw_line 2 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
        · exact hw_line 3 (fun h => absurd (hw_inj (h.trans h0.symm)) (by decide))
    · by_cases h1 : w 1 = 0
      · refine complex_circle_three_points_false hb (c := (1 + Complex.normSq b - Complex.normSq a) / 2) (z := ![w 0, w 2, w 3]) ?_ ?_ ?_
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          all_goals exact absurd (hw_inj hij) (by decide)
        · intro i; fin_cases i
          · exact hnorm_nz 0 h0
          · exact hnorm_nz 2 (fun h => absurd (hw_inj (h.trans h1.symm)) (by decide))
          · exact hnorm_nz 3 (fun h => absurd (hw_inj (h.trans h1.symm)) (by decide))
        · intro i; fin_cases i
          · exact hw_line 0 h0
          · exact hw_line 2 (fun h => absurd (hw_inj (h.trans h1.symm)) (by decide))
          · exact hw_line 3 (fun h => absurd (hw_inj (h.trans h1.symm)) (by decide))
      · by_cases h2 : w 2 = 0
        · refine complex_circle_three_points_false hb (c := (1 + Complex.normSq b - Complex.normSq a) / 2) (z := ![w 0, w 1, w 3]) ?_ ?_ ?_
          · intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            all_goals exact absurd (hw_inj hij) (by decide)
          · intro i; fin_cases i
            · exact hnorm_nz 0 h0
            · exact hnorm_nz 1 h1
            · exact hnorm_nz 3 (fun h => absurd (hw_inj (h.trans h2.symm)) (by decide))
          · intro i; fin_cases i
            · exact hw_line 0 h0
            · exact hw_line 1 h1
            · exact hw_line 3 (fun h => absurd (hw_inj (h.trans h2.symm)) (by decide))
        · refine complex_circle_three_points_false hb (c := (1 + Complex.normSq b - Complex.normSq a) / 2) (z := ![w 0, w 1, w 2]) ?_ ?_ ?_
          · intro i j hij
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
            all_goals exact absurd (hw_inj hij) (by decide)
          · intro i; fin_cases i
            · exact hnorm_nz 0 h0
            · exact hnorm_nz 1 h1
            · exact hnorm_nz 2 h2
          · intro i; fin_cases i
            · exact hw_line 0 h0
            · exact hw_line 1 h1
            · exact hw_line 2 h2
  obtain ⟨j₀, hj₀⟩ := hj0
  refine ⟨j₀ % k, by have := Nat.mod_lt j₀ hk_pos; omega, ?_⟩
  have hpow_mod : ζ ^ (j₀ % k) = ζ ^ j₀ := by
    conv_rhs =>
      rw [← Nat.div_add_mod j₀ k, pow_add, pow_mul, hk_pow, one_pow, one_mul]
  rw [hpow_mod]
  exact hj₀

private lemma complex_unit_plus_rank_one_zero_len_le_four
    {U R : Matrix (Fin 2) (Fin 2) ℂ} (hU : IsUnit U) (hR0 : R ≠ 0) (hR_nu : ¬ IsUnit R)
    (hmort : IsMortalMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ))) :
    shortestZeroLen ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ≤ 4 := by
  classical
  obtain ⟨u, f, hu0, hf0, hR_fac⟩ := complex_rank_one_factor hR0 hR_nu
  let φ : Matrix (Fin 2) (Fin 2) ℂ → ℂ := fun M => dotProduct f (M *ᵥ u)
  have hRMR : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, R * M * R = φ M • R := by
    intro M
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hR_fac, Matrix.smul_apply, smul_eq_mul,
      φ, dotProduct, Matrix.mulVec]
    ring
  have hU_mem : U ∈ MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    Submonoid.subset_closure (by simp)
  have hR_mem : R ∈ MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    Submonoid.subset_closure (by simp)
  by_cases hφ1 : φ 1 = 0
  · have hRR : R * R = 0 := by
      have h := hRMR 1
      rw [mul_one, hφ1, zero_smul] at h
      exact h
    let w : List (Matrix (Fin 2) (Fin 2) ℂ) := [R, R]
    have hw_mem : ∀ X ∈ w, X ∈ ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
      intro X hX; simp [w] at hX; rw [hX]; simp
    have hw_eval : evalMatWord w = 0 := by simpa [w] using hRR
    exact (shortestZeroLen_le_of_word hw_mem hw_eval).trans (by simp [w])
  · have : Finite (MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ))) := hmort.1.to_subtype
    have hpow_mem : ∀ n : ℕ, U ^ n ∈ MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
      fun n => (MatGenMonoid _).pow_mem hU_mem n
    obtain ⟨m, n, hmn, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
        (⟨U ^ n, hpow_mem n⟩ : MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ))))
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
    have hUmn : U ^ m = U ^ n := congrArg Subtype.val heq
    have hsplit : n = m + (n - m) := by omega
    have hUm_unit : IsUnit (U ^ m) := hU.pow m
    have hUN : U ^ (n - m) = 1 := by
      have h1 : U ^ m * 1 = U ^ m * U ^ (n - m) := by
        calc U ^ m * 1 = U ^ m := mul_one _
          _ = U ^ n := hUmn
          _ = U ^ (m + (n - m)) := by rw [← hsplit]
          _ = U ^ m * U ^ (n - m) := pow_add _ _ _
      exact (hUm_unit.mul_left_cancel h1).symm
    set N := n - m
    have hN : 0 < N := by omega
    have hφ_zero_ex : ∃ j₀ : ℕ, φ (U ^ j₀) = 0 := by
      by_contra hne
      push Not at hne
      let S : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
        { M | (∃ k : ℕ, M = U ^ k) ∨
          (∃ (c : ℂ) (p s : ℕ), c ≠ 0 ∧ M = c • (U ^ s * R * U ^ p)) }
      have hS_one : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ S := Or.inl ⟨0, by simp⟩
      have hS_U : U ∈ S := Or.inl ⟨1, by simp⟩
      have hS_R : R ∈ S := Or.inr ⟨1, 0, 0, one_ne_zero, by simp⟩
      have hS_mul : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S := by
        rintro X (⟨k₁, rfl⟩ | ⟨c₁, p₁, s₁, hc₁, rfl⟩) Y (⟨k₂, rfl⟩ | ⟨c₂, p₂, s₂, hc₂, rfl⟩)
        · exact Or.inl ⟨k₁ + k₂, (pow_add U k₁ k₂).symm⟩
        · refine Or.inr ⟨c₂, p₂, k₁ + s₂, hc₂, ?_⟩
          rw [Matrix.mul_smul, pow_add]
          simp only [Matrix.mul_assoc]
        · refine Or.inr ⟨c₁, p₁ + k₂, s₁, hc₁, ?_⟩
          rw [Matrix.smul_mul, pow_add]
          simp only [Matrix.mul_assoc]
        · refine Or.inr ⟨c₁ * c₂ * φ (U ^ (p₁ + s₂)), p₂, s₁,
            mul_ne_zero (mul_ne_zero hc₁ hc₂) (hne (p₁ + s₂)), ?_⟩
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          have hmid : (U ^ s₁ * R * U ^ p₁) * (U ^ s₂ * R * U ^ p₂) =
              U ^ s₁ * (R * U ^ (p₁ + s₂) * R) * U ^ p₂ := by
            simp only [Matrix.mul_assoc, pow_add]
          rw [hmid, hRMR, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have hmon_sub : (MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Set _) ⊆ S := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem x hx =>
          rcases hx with rfl | rfl
          · exact hS_U
          · exact hS_R
        | one => exact hS_one
        | mul _ _ _ _ hx hy => exact hS_mul _ hx _ hy
      rcases hmon_sub hmort.2 with ⟨k, hk⟩ | ⟨c, p, s, hc, hzero_eq⟩
      · exact (hU.pow k).ne_zero hk.symm
      · have h0' : c • (U ^ s * R * U ^ p) = 0 := hzero_eq.symm
        rw [smul_eq_zero] at h0'
        rcases h0' with rfl | hmid0
        · exact hc rfl
        · rw [(hU.pow p).mul_left_eq_zero, (hU.pow s).mul_right_eq_zero] at hmid0
          exact hR0 hmid0
    have hφ_vals : ∀ j : ℕ, φ (U ^ j) = 0 ∨ Complex.normSq (φ (U ^ j)) = 1 := by
      intro j
      by_cases hj : φ (U ^ j) = 0
      · exact Or.inl hj
      · right
        let X : Matrix (Fin 2) (Fin 2) ℂ := R * U ^ j
        have hX_ne : X ≠ 0 := by
          intro h0
          rw [(hU.pow j).mul_left_eq_zero] at h0
          exact hR0 h0
        have hX_mem : X ∈ MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
          (MatGenMonoid _).mul_mem hR_mem (hpow_mem j)
        have hX_sq : X * X = φ (U ^ j) • X := by
          dsimp only [X]
          calc (R * U ^ j) * (R * U ^ j) = (R * U ^ j * R) * U ^ j := by simp only [Matrix.mul_assoc]
            _ = (φ (U ^ j) • R) * U ^ j := by rw [hRMR]
            _ = φ (U ^ j) • (R * U ^ j) := by rw [Matrix.smul_mul]
        have hX_pow : ∀ n : ℕ, X ^ (n + 1) = (φ (U ^ j) ^ n) • X := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, ih, Matrix.smul_mul, hX_sq, smul_smul, pow_succ', mul_comm (φ (U ^ j) ^ n)]
        obtain ⟨a, b, hab, heqX⟩ :=
          Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
            (⟨X ^ (n + 1), (MatGenMonoid _).pow_mem hX_mem (n + 1)⟩ :
              MatGenMonoid ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ))))
        wlog hab_lt : a < b generalizing a b
        · exact this b a hab.symm heqX.symm (lt_of_le_of_ne (le_of_not_gt hab_lt) hab.symm)
        have hXab : X ^ (a + 1) = X ^ (b + 1) := congrArg Subtype.val heqX
        rw [hX_pow a, hX_pow b] at hXab
        have hsc : φ (U ^ j) ^ a = φ (U ^ j) ^ b := smul_left_injective ℂ hX_ne hXab
        have hsplit2 : b = a + (b - a) := by omega
        have hpow_diff : φ (U ^ j) ^ (b - a) = 1 := by
          have h1 : φ (U ^ j) ^ a * 1 = φ (U ^ j) ^ a * φ (U ^ j) ^ (b - a) := by
            calc φ (U ^ j) ^ a * 1 = φ (U ^ j) ^ a := mul_one _
              _ = φ (U ^ j) ^ b := hsc
              _ = φ (U ^ j) ^ (a + (b - a)) := by rw [← hsplit2]
              _ = φ (U ^ j) ^ a * φ (U ^ j) ^ (b - a) := pow_add _ _ _
          exact (mul_left_cancel₀ (pow_ne_zero a hj) h1).symm
        have hnsq_pow : (Complex.normSq (φ (U ^ j))) ^ (b - a) = 1 := by
          rw [← map_pow, hpow_diff, Complex.normSq_one]
        by_contra hne1
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · exact (pow_lt_one₀ (Complex.normSq_nonneg _) hlt1 (by omega : b - a ≠ 0)).ne hnsq_pow
        · exact (one_lt_pow₀ hgt1 (by omega : b - a ≠ 0)).ne' hnsq_pow
    rcases mat2_diagonalize_of_finite_order hN hUN with
      ⟨lam, hlamN, hU_scal⟩ | ⟨M, lam, μ, hM_unit, hlamN, hμN, hlm, hU_diag⟩
    · have hlam_ne : lam ≠ 0 := by
        intro h0
        have hpow : lam ^ N = 0 := by rw [h0]; exact zero_pow hN.ne'
        rw [hlamN] at hpow
        exact one_ne_zero hpow
      exfalso
      obtain ⟨j₀, hj₀⟩ := hφ_zero_ex
      have hpow_scal : U ^ j₀ = lam ^ j₀ • 1 := by
        rw [hU_scal, smul_pow, one_pow]
      have hφ_scal : φ (U ^ j₀) = lam ^ j₀ * φ 1 := by
        simp [φ, hpow_scal, Matrix.smul_mulVec, dotProduct]
        ring
      rw [hj₀] at hφ_scal
      exact (mul_ne_zero (pow_ne_zero j₀ hlam_ne) hφ1) hφ_scal.symm
    · have hM_det_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
      have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det_unit
      have hU_pow : ∀ j : ℕ, U ^ j = M * !![lam ^ j, 0; 0, μ ^ j] * M⁻¹ := by
        intro j
        induction j with
        | zero =>
          simp only [pow_zero]
          have hid : (!![(1 : ℂ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hid, mul_one, hM_mul_inv]
        | succ j ih =>
          rw [pow_succ, ih, hU_diag]
          have hmid : (M * !![lam ^ j, 0; 0, μ ^ j] * M⁻¹) * (M * !![lam, 0; 0, μ] * M⁻¹) =
              M * (!![lam ^ j, 0; 0, μ ^ j] * (M⁻¹ * M) * !![lam, 0; 0, μ]) * M⁻¹ := by
            simp only [Matrix.mul_assoc]
          rw [hmid, Matrix.nonsing_inv_mul M hM_det_unit, mul_one]
          congr 2
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
      let u' : Fin 2 → ℂ := M⁻¹ *ᵥ u
      let f' : Fin 2 → ℂ := fun k => dotProduct f (fun i => M i k)
      have hφ_formula : ∀ j : ℕ, φ (U ^ j) = (f' 0 * u' 0) * lam ^ j + (f' 1 * u' 1) * μ ^ j := by
        intro j
        have hvec : U ^ j *ᵥ u = M *ᵥ ![lam ^ j * u' 0, μ ^ j * u' 1] := by
          rw [hU_pow j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          congr 1
          change !![lam ^ j, 0; 0, μ ^ j] *ᵥ u' = ![lam ^ j * u' 0, μ ^ j * u' 1]
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        dsimp only [φ]
        rw [hvec]
        simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, f',
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have hpow : μ ^ N = 0 := by rw [h0]; exact zero_pow hN.ne'
        rw [hμN] at hpow
        exact one_ne_zero hpow
      have hμ_norm : Complex.normSq μ = 1 := by
        have hpow : (Complex.normSq μ) ^ N = 1 := by
          rw [← map_pow, hμN, Complex.normSq_one]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ (Complex.normSq_nonneg μ) hlt hN.ne').ne hpow
        · exact (one_lt_pow₀ hgt hN.ne').ne' hpow
      set a : ℂ := f' 0 * u' 0
      set b : ℂ := f' 1 * u' 1
      set ζ : ℂ := lam / μ
      have hζN : ζ ^ N = 1 := by
        dsimp only [ζ]
        rw [div_pow, hlamN, hμN, div_one]
      have hζ1 : ζ ≠ 1 := by
        intro h
        apply hlm
        have : lam = 1 * μ := (div_eq_iff hμ_ne).mp h
        simpa using this
      have hζ_ne : ζ ≠ 0 := by
        intro h0
        have hpow : ζ ^ N = 0 := by rw [h0]; exact zero_pow hN.ne'
        rw [hζN] at hpow
        exact one_ne_zero hpow
      have hφ_factor : ∀ j : ℕ, φ (U ^ j) = μ ^ j * (a * ζ ^ j + b) := by
        intro j
        rw [hφ_formula j]
        have hlam_eq : lam = μ * ζ := (mul_div_cancel₀ lam hμ_ne).symm
        rw [hlam_eq, mul_pow]
        ring
      have hab_sum : a + b ≠ 0 := by
        have h := hφ_factor 0
        simp only [pow_zero, one_mul, mul_one] at h
        rw [← h]
        exact hφ1
      obtain ⟨j₀, hj₀⟩ := hφ_zero_ex
      have hj₀_fac : a * ζ ^ j₀ + b = 0 := by
        rw [hφ_factor j₀] at hj₀
        exact (mul_eq_zero.mp hj₀).resolve_left (pow_ne_zero j₀ hμ_ne)
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_mul, zero_add] at hj₀_fac
        apply hab_sum
        rw [ha0, hj₀_fac, add_zero]
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, add_zero] at hj₀_fac
        have ha0 : a = 0 := (mul_eq_zero.mp hj₀_fac).resolve_right (pow_ne_zero j₀ hζ_ne)
        apply hab_sum
        rw [ha0, hb0, add_zero]
      have hvals : ∀ j : ℕ, a * ζ ^ j + b = 0 ∨ Complex.normSq (a * ζ ^ j + b) = 1 := by
        intro j
        by_cases h0 : a * ζ ^ j + b = 0
        · exact Or.inl h0
        · right
          have hφ_nz : φ (U ^ j) ≠ 0 := by
            rw [hφ_factor j]
            exact mul_ne_zero (pow_ne_zero j hμ_ne) h0
          have hnorm_φ : Complex.normSq (φ (U ^ j)) = 1 := (hφ_vals j).resolve_left hφ_nz
          rw [hφ_factor j, Complex.normSq_mul, map_pow, hμ_norm, one_pow, one_mul] at hnorm_φ
          exact hnorm_φ
      obtain ⟨j, hj_le, hj_eq⟩ :=
        complex_circle_zero_or_unit_order_le_three ha_ne hb_ne hN hζN hζ1 hvals ⟨j₀, hj₀_fac⟩
      have hφj : φ (U ^ j) = 0 := by
        rw [hφ_factor j, hj_eq, mul_zero]
      have hRUR : R * U ^ j * R = 0 := by
        rw [hRMR, hφj, zero_smul]
      have hrep_eval : ∀ k : ℕ, evalMatWord (List.replicate k U) = U ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ, evalMatWord_cons, ih, pow_succ]
      let w : List (Matrix (Fin 2) (Fin 2) ℂ) := [R] ++ List.replicate j U ++ [R]
      have hw_mem : ∀ X ∈ w, X ∈ ({U, R} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
        intro X hX
        simp only [w, List.mem_append, List.mem_singleton, List.mem_replicate] at hX
        rcases hX with (rfl | ⟨_, rfl⟩) | rfl <;> simp
      have hw_eval : evalMatWord w = 0 := by
        simp only [w, evalMatWord_append, evalMatWord_singleton, hrep_eval]
        rw [← Matrix.mul_assoc]
        exact hRUR
      refine (shortestZeroLen_le_of_word hw_mem hw_eval).trans ?_
      simp only [w, List.length_append, List.length_singleton, List.length_replicate]
      omega

end ComplexRankOne

section SharpnessResults

/-- **Section 7: Complex first excess at odd rank (`d = 2 * r + 1`, `ℓ₀ = 7 > 5`)**:
For every odd `r ≥ 3`, in dimension `2 * r + 1` over `ℂ`, there exists a finite mortal
monoid with `leastPosRank = r` and `shortestZeroLen = 7`. -/
theorem complex_excess_one_odd_rank {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    ∃ G : Set (Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ),
      G.Finite ∧
      IsMortalMonoid G ∧
      leastPosRank G = r ∧
      shortestZeroLen G = 7 := by
  let s := r - 1
  have hs : 0 < s := by omega
  have heven : Even s := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hv2_pos : 1 ≤ v2 s := by
    rcases heven with ⟨t, ht⟩
    have ht_pos : 0 < t := by omega
    have hs2 : s = 2 * t := by omega
    rw [hs2, v2_two_mul ht_pos]
    omega
  have hm : 0 < complexCliffordBound s := by
    unfold complexCliffordBound; omega
  have hfit : 6 ≤ complexCliffordBound s + 2 := by
    unfold complexCliffordBound; omega
  obtain ⟨J⟩ := complex_clifford_exists hs
  obtain ⟨C⟩ := exists_typeA_isometry_group hs hm J
  obtain ⟨G₁, hG₁_fin, hG₁_mort, hG₁_rank, hG₁_len⟩ :=
    direct_sum_synchronization (k := 3) (n := 6) (s := s) (m := complexCliffordBound s)
      (by decide) hs hm hfit ceLineAction C
  have hdim : 3 + 2 * s = 2 * r + 1 := by omega
  let e : Fin (3 + 2 * s) ≃ Fin (2 * r + 1) := finCongr hdim
  let f : Matrix (Fin (3 + 2 * s)) (Fin (3 + 2 * s)) ℂ →
      Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ := fun M => M.reindex e e
  obtain ⟨hf_fin, hf_mort, hf_rank, hf_len⟩ := reindex_monoid_invariants e G₁
  refine ⟨f '' G₁, hf_fin hG₁_fin, hf_mort hG₁_mort, ?_, ?_⟩
  · rw [hf_rank, hG₁_rank]; omega
  · rw [hf_len, hG₁_len]
    exact ceLineAction_shortestZeroLen

/-- **Section 7: Real excess two at odd rank (`d = 2 * r + 2`, `ℓ₀ = 5 > 4`)**:
For every odd `r ≥ 3`, in dimension `2 * r + 2` over `ℝ`, there exists a finite mortal
monoid with `leastPosRank = r` and `shortestZeroLen = 5`. -/
theorem real_excess_two_odd_rank {r : ℕ} (hr : 3 ≤ r) (hodd : Odd r) :
    ∃ G : Set (Matrix (Fin (2 * r + 2)) (Fin (2 * r + 2)) ℝ),
      G.Finite ∧
      IsMortalMonoid G ∧
      leastPosRank G = r ∧
      shortestZeroLen G = 5 := by
  let s := r - 1
  have hs : 0 < s := by omega
  have heven : Even s := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hv2_pos : v2 1 < v2 s := by
    rcases heven with ⟨t, ht⟩
    have ht_pos : 0 < t := by omega
    have hs2 : s = 2 * t := by omega
    rw [v2_one, hs2, v2_two_mul ht_pos]
    omega
  have hm : 0 < hurwitzRadon s := hurwitzRadon_pos s
  have hfit : 4 ≤ hurwitzRadon s + 2 := by
    have hlt := hurwitzRadon_lt_of_v2_lt hv2_pos
    rw [hurwitzRadon_odd odd_one] at hlt
    omega
  obtain ⟨J⟩ := real_hurwitzRadon_exists hs
  obtain ⟨C⟩ := exists_typeA_isometry_group hs hm J
  obtain ⟨G₁, hG₁_fin, hG₁_mort, hG₁_rank, hG₁_len⟩ :=
    direct_sum_synchronization (k := 4) (n := 4) (s := s) (m := hurwitzRadon s)
      (by decide) hs hm hfit re4LineAction C
  have hdim : 4 + 2 * s = 2 * r + 2 := by omega
  let e : Fin (4 + 2 * s) ≃ Fin (2 * r + 2) := finCongr hdim
  let f : Matrix (Fin (4 + 2 * s)) (Fin (4 + 2 * s)) ℝ →
      Matrix (Fin (2 * r + 2)) (Fin (2 * r + 2)) ℝ := fun M => M.reindex e e
  obtain ⟨hf_fin, hf_mort, hf_rank, hf_len⟩ := reindex_monoid_invariants e G₁
  refine ⟨f '' G₁, hf_fin hG₁_fin, hf_mort hG₁_mort, ?_, ?_⟩
  · rw [hf_rank, hG₁_rank]; omega
  · rw [hf_len, hG₁_len]
    exact re4LineAction_shortestZeroLen

/-- **Section 7: Three generators needed at complex rank 1**:
In dimension `2` over `ℂ`, any finite mortal monoid generated by at most `2` matrices
with `leastPosRank = 1` satisfies `shortestZeroLen ≤ 4` (strictly below the maximum `5`). -/
theorem complex_rank_one_needs_three_generators
    (G : Finset (Matrix (Fin 2) (Fin 2) ℂ))
    (hcard : G.card ≤ 2)
    (hmort : IsMortalMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)))
    (hrank : leastPosRank (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) = 1) :
    shortestZeroLen (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) ≤ 4 := by
  classical
  let _ := hrank
  by_cases h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ G
  · have hw_mem : ∀ X ∈ [(0 : Matrix (Fin 2) (Fin 2) ℂ)], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
      intro X hX; simp at hX; rw [hX]; exact h0
    have hw_eval : evalMatWord [(0 : Matrix (Fin 2) (Fin 2) ℂ)] = 0 := by simp
    exact (shortestZeroLen_le_of_word hw_mem hw_eval).trans (by simp)
  · have hc : G.card = 0 ∨ G.card = 1 ∨ G.card = 2 := by omega
    rcases hc with hc0 | hc1 | hc2
    · exfalso
      have hGempty : G = ∅ := Finset.card_eq_zero.mp hc0
      have hsub : (MatGenMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
          Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ {(1 : Matrix (Fin 2) (Fin 2) ℂ)} := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem x hx => simp [hGempty] at hx
        | one => rfl
        | mul _ _ _ _ hx hy =>
          rcases hx with rfl
          rcases hy with rfl
          simp
      have h10 : (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := hsub hmort.2
      exact zero_ne_one h10
    · obtain ⟨A, hA_eq⟩ := Finset.card_eq_one.mp hc1
      have hG_set : (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {A} := by simp [hA_eq]
      have hA_mem : A ∈ G := by simp [hA_eq]
      have hA0 : A ≠ 0 := fun h => h0 (h ▸ hA_mem)
      by_cases hAu : IsUnit A
      · exfalso
        have hsub : (MatGenMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
            Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ { M | IsUnit M } := by
          intro M hM
          induction hM using Submonoid.closure_induction with
          | mem x hx =>
            rw [hG_set] at hx
            simp only [Set.mem_singleton_iff] at hx
            exact hx ▸ hAu
          | one => exact isUnit_one
          | mul _ _ _ _ hx hy => exact hx.mul hy
        exact not_isUnit_zero (hsub hmort.2)
      · obtain ⟨u, f, hu0, hf0, hA_fac⟩ := complex_rank_one_factor hA0 hAu
        let c := dotProduct f u
        have hAA : A * A = c • A := by
          ext i j
          simp only [Matrix.mul_apply, Fin.sum_univ_two, hA_fac, Matrix.smul_apply, smul_eq_mul,
            c, dotProduct]
          ring
        by_cases hc0' : c = 0
        · rw [hc0', zero_smul] at hAA
          have hw_mem : ∀ X ∈ [A, A], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
            intro X hX; simp at hX; subst hX; exact hA_mem
          have hw_eval : evalMatWord [A, A] = 0 := by simpa using hAA
          exact (shortestZeroLen_le_of_word hw_mem hw_eval).trans (by simp)
        · exfalso
          let S : Set (Matrix (Fin 2) (Fin 2) ℂ) := { M | M = 1 ∨ ∃ α : ℂ, α ≠ 0 ∧ M = α • A }
          have hsub : (MatGenMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
              Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ S := by
            intro M hM
            induction hM using Submonoid.closure_induction with
            | mem x hx =>
              rw [hG_set] at hx
              simp only [Set.mem_singleton_iff] at hx
              exact Or.inr ⟨1, one_ne_zero, by simp [hx]⟩
            | one => exact Or.inl rfl
            | mul _ _ _ _ hx hy =>
              rcases hx with rfl | ⟨α, hα, rfl⟩
              · simpa using hy
              · rcases hy with rfl | ⟨β, hβ, rfl⟩
                · exact Or.inr ⟨α, hα, by simp⟩
                · refine Or.inr ⟨α * β * c, mul_ne_zero (mul_ne_zero hα hβ) hc0', ?_⟩
                  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAA, smul_smul]
          rcases hsub hmort.2 with h10 | ⟨α, hα, h0eq⟩
          · exact zero_ne_one h10
          · have h0' : α • A = 0 := h0eq.symm
            rw [smul_eq_zero] at h0'
            exact h0'.elim hα hA0
    · obtain ⟨A, B, _, hAB_eq⟩ := Finset.card_eq_two.mp hc2
      have hG_set : (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {A, B} := by simp [hAB_eq]
      have hA_mem : A ∈ G := by simp [hAB_eq]
      have hB_mem : B ∈ G := by simp [hAB_eq]
      have hA0 : A ≠ 0 := fun h => h0 (h ▸ hA_mem)
      have hB0 : B ≠ 0 := fun h => h0 (h ▸ hB_mem)
      by_cases hAu : IsUnit A <;> by_cases hBu : IsUnit B
      · exfalso
        have hsub : (MatGenMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) :
            Set (Matrix (Fin 2) (Fin 2) ℂ)) ⊆ { M | IsUnit M } := by
          intro M hM
          induction hM using Submonoid.closure_induction with
          | mem x hx =>
            rw [hG_set] at hx
            rcases hx with rfl | rfl <;> assumption
          | one => exact isUnit_one
          | mul _ _ _ _ hx hy => exact hx.mul hy
        exact not_isUnit_zero (hsub hmort.2)
      · rw [hG_set]
        exact complex_unit_plus_rank_one_zero_len_le_four hAu hB0 hBu (hG_set ▸ hmort)
      · rw [hG_set, Set.pair_comm A B]
        have hmort' : IsMortalMonoid ({B, A} : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [Set.pair_comm B A, ← hG_set]
          exact hmort
        exact complex_unit_plus_rank_one_zero_len_le_four hBu hA0 hAu hmort'
      · by_cases hAA : A * A = 0
        · have hw_mem : ∀ X ∈ [A, A], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
            intro X hX; simp at hX; subst hX; exact hA_mem
          exact (shortestZeroLen_le_of_word hw_mem (by simpa using hAA)).trans (by simp)
        · by_cases hAB : A * B = 0
          · have hw_mem : ∀ X ∈ [B, A], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
              intro X hX; simp at hX; rcases hX with rfl | rfl; exact hB_mem; exact hA_mem
            exact (shortestZeroLen_le_of_word hw_mem (by simpa using hAB)).trans (by simp)
          · by_cases hBA : B * A = 0
            · have hw_mem : ∀ X ∈ [A, B], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
                intro X hX; simp at hX; rcases hX with rfl | rfl; exact hA_mem; exact hB_mem
              exact (shortestZeroLen_le_of_word hw_mem (by simpa using hBA)).trans (by simp)
            · by_cases hBB : B * B = 0
              · have hw_mem : ∀ X ∈ [B, B], X ∈ (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
                  intro X hX; simp at hX; subst hX; exact hB_mem
                exact (shortestZeroLen_le_of_word hw_mem (by simpa using hBB)).trans (by simp)
              · exfalso
                obtain ⟨uA, fA, huA, hfA, hA_fac⟩ := complex_rank_one_factor hA0 hAu
                obtain ⟨uB, fB, huB, hfB, hB_fac⟩ := complex_rank_one_factor hB0 hBu
                have hdot_mul : ∀ (u₁ f₁ u₂ f₂ : Fin 2 → ℂ),
                    (Matrix.of fun i j => u₁ i * f₁ j) * (Matrix.of fun i j => u₂ i * f₂ j) =
                      Matrix.of fun i j => dotProduct f₁ u₂ * u₁ i * f₂ j := by
                  intro u₁ f₁ u₂ f₂
                  ext i j
                  simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
                  ring
                have hA_mat : A = Matrix.of fun i j => uA i * fA j := by
                  ext i j; exact hA_fac i j
                have hB_mat : B = Matrix.of fun i j => uB i * fB j := by
                  ext i j; exact hB_fac i j
                have hAA_dot : dotProduct fA uA ≠ 0 := by
                  intro h0'
                  apply hAA
                  rw [hA_mat, hdot_mul, h0']
                  ext i j; simp
                have hAB_dot : dotProduct fA uB ≠ 0 := by
                  intro h0'
                  apply hAB
                  rw [hA_mat, hB_mat, hdot_mul, h0']
                  ext i j; simp
                have hBA_dot : dotProduct fB uA ≠ 0 := by
                  intro h0'
                  apply hBA
                  rw [hB_mat, hA_mat, hdot_mul, h0']
                  ext i j; simp
                have hBB_dot : dotProduct fB uB ≠ 0 := by
                  intro h0'
                  apply hBB
                  rw [hB_mat, hdot_mul, h0']
                  ext i j; simp
                let S : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
                  { M | M = 1 ∨ ∃ (c : ℂ) (u f : Fin 2 → ℂ),
                    c ≠ 0 ∧ (u = uA ∨ u = uB) ∧ (f = fA ∨ f = fB) ∧
                      M = Matrix.of fun i j => c * u i * f j }
                have hsub : (MatGenMonoid (G : Set (Matrix (Fin 2) (Fin 2) ℂ)) : Set _) ⊆ S := by
                  intro M hM
                  induction hM using Submonoid.closure_induction with
                  | mem x hx =>
                    rw [hG_set] at hx
                    rcases hx with rfl | rfl
                    · exact Or.inr ⟨1, uA, fA, one_ne_zero, Or.inl rfl, Or.inl rfl, by ext i j; simp [hA_fac]⟩
                    · exact Or.inr ⟨1, uB, fB, one_ne_zero, Or.inr rfl, Or.inr rfl, by ext i j; simp [hB_fac]⟩
                  | one => exact Or.inl rfl
                  | mul _ _ _ _ hx hy =>
                    rcases hx with rfl | ⟨c₁, u₁, f₁, hc₁, hu₁, hf₁, rfl⟩
                    · simpa using hy
                    · rcases hy with rfl | ⟨c₂, u₂, f₂, hc₂, hu₂, hf₂, rfl⟩
                      · exact Or.inr ⟨c₁, u₁, f₁, hc₁, hu₁, hf₁, by simp⟩
                      · have hdot_ne : dotProduct f₁ u₂ ≠ 0 := by
                          rcases hf₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
                          · exact hAA_dot
                          · exact hAB_dot
                          · exact hBA_dot
                          · exact hBB_dot
                        refine Or.inr ⟨c₁ * c₂ * dotProduct f₁ u₂, u₁, f₂,
                          mul_ne_zero (mul_ne_zero hc₁ hc₂) hdot_ne, hu₁, hf₂, ?_⟩
                        ext i j
                        simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
                        ring
                rcases hsub hmort.2 with h10 | ⟨c, u, f, hc, hu, hf, h0eq⟩
                · exact zero_ne_one h10
                · have h_nonzero_vec : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ i : Fin 2, v i ≠ 0 := by
                    intro v hv
                    by_contra hall
                    push Not at hall
                    exact hv (funext hall)
                  have hu_ne : u ≠ 0 := hu.elim (fun h => h ▸ huA) (fun h => h ▸ huB)
                  have hf_ne : f ≠ 0 := hf.elim (fun h => h ▸ hfA) (fun h => h ▸ hfB)
                  obtain ⟨i₀, hi₀⟩ := h_nonzero_vec u hu_ne
                  obtain ⟨j₀, hj₀⟩ := h_nonzero_vec f hf_ne
                  have hij := congr_fun (congr_fun h0eq i₀) j₀
                  simp only [Matrix.zero_apply, Matrix.of_apply] at hij
                  exact (mul_ne_zero (mul_ne_zero hc hi₀) hj₀) hij.symm

end SharpnessResults

end ExactHalfRankMortality

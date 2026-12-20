module

public import RealCorankOneMonoids.Reducible
public import Mathlib.Data.List.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-!
# Section 5: Rational Parallel Algorithms and Exact Mathematical Correctness

This module formalizes all rational algorithms of Section 5 (*Selecting the tree in parallel*) over `ℚ`, and proves their exact mathematical equivalence with
the real monoid properties in `RealCorankOneMonoids`:
- **Pivoting & Contact Array**: factoring each nonidentity complement `I - P_i = u_i f_i` at the
  first nonzero diagonal entry `p_i` (`trace(I - P_i) = 1`), and forming the contact array
  `T_{ij} = f_i(u_j)`.
- **SCC Decomposition & Source-Factor Reduction (`optWord`, `optRank`)**:
  decomposing the contact digraph (`i → j ↔ T_{ij} ≠ 0`) into strongly connected components,
  sorting SCCs in reverse topological order via predecessor-set sizes `(predCount, index)`,
  deduplicating proportional rows and columns inside each component `T[C, C]`, choosing the
  sparse side (transposing and reversing if dual), building shortest-path tree words with fixed
  index tie breaks, and concatenating to obtain an exact optimal word of length `d - minRank`.
- **Irreducibility Test (`testIrreducible`, no finiteness promise)**:
  `IsIrreducibleAct` holds iff `d = 1`, or `d ≥ 2` with a nonempty single contact SCC,
  `det(U * Uᵀ) ≠ 0`, and `det(Fᵀ * F) ≠ 0`.
- **Finiteness Test on Irreducible Inputs (`testFiniteIfIrreducible`, no finiteness promise)**:
  `d = 1` is finite directly; for `d ≥ 2`, checks that one side of the deduplicated transverse
  graph has degree `≤ 2`, propagates positive scales along a BFS spanning tree using
  alternating edge-weight products via tree reachability and level parity, and verifies
  `s_f * s_u * |f(u)| = 1` on every edge.
-/

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section RationalInputAndPivots

/-- Interpret a rational `d × d` matrix as a real linear endomorphism on `Fin d → ℝ`. -/
noncomputable def ratMatToEnd {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    Module.End ℝ (Fin d → ℝ) :=
  (M.map (Rat.cast : ℚ → ℝ)).mulVecLin

/-- Interpret a rational column vector as a real vector in `Fin d → ℝ`. -/
noncomputable def ratVecToReal {d : ℕ} (u : Fin d → ℚ) : Fin d → ℝ :=
  fun i => (u i : ℝ)

/-- Interpret a rational row vector as a real linear functional on `Fin d → ℝ`. -/
noncomputable def ratFuncToDual {d : ℕ} (f : Fin d → ℚ) : Module.Dual ℝ (Fin d → ℝ) :=
  { toFun := fun x => ∑ k : Fin d, (f k : ℝ) * x k
    map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c x => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring }

@[simp]
lemma ratFuncToDual_apply {d : ℕ} (f : Fin d → ℚ) (x : Fin d → ℝ) :
    ratFuncToDual f x = ∑ k : Fin d, (f k : ℝ) * x k := rfl

lemma ratFuncToDual_ratVecToReal {d : ℕ} (f u : Fin d → ℚ) :
    ratFuncToDual f (ratVecToReal u) = ((∑ k : Fin d, f k * u k : ℚ) : ℝ) := by
  simp [ratFuncToDual, ratVecToReal]

/-- The generating set of real endomorphisms induced by a finite list `P` of rational matrices. -/
noncomputable def ratGenSet {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    Set (Module.End ℝ (Fin d → ℝ)) :=
  Set.range fun i : Fin m => ratMatToEnd (P i)

/-- A valid rational input family of `m` matrices in dimension `d ≥ 1` whose real actions are
allowed generators (corank-one projections or the identity `1`). -/
def IsValidRatInput (d m : ℕ) (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Prop :=
  1 ≤ d ∧ ∀ i : Fin m, IsAllowedGen (ratMatToEnd (P i))

/-- Computable identity check for a rational `d × d` matrix. -/
def isIdMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) : Bool :=
  decide (M = 1)

/-- Smallest diagonal index `k` with `D k k ≠ 0` (defaulting to `0` if none). -/
def pivotIdx {d : ℕ} [NeZero d] (D : Matrix (Fin d) (Fin d) ℚ) : Fin d :=
  ((List.finRange d).find? fun k => decide (D k k ≠ 0)).getD ⟨0, NeZero.pos d⟩

/-- Pivot column `u_i` of `I - P` (or `0` when `P = 1`). -/
def pivotCol {d : ℕ} [NeZero d] (P : Matrix (Fin d) (Fin d) ℚ) : Fin d → ℚ :=
  fun r => if isIdMat P then 0 else (1 - P) r (pivotIdx (1 - P))

/-- Unnormalized pivot row `raw_f_i` of `I - P` (or `0` when `P = 1`). -/
def rawPivotRow {d : ℕ} [NeZero d] (P : Matrix (Fin d) (Fin d) ℚ) : Fin d → ℚ :=
  fun c => if isIdMat P then 0 else (1 - P) (pivotIdx (1 - P)) c

/-- Pivot diagonal entry `(1 - P)_{p, p}` (or `1` when `P = 1`). -/
def pivotDenom {d : ℕ} [NeZero d] (P : Matrix (Fin d) (Fin d) ℚ) : ℚ :=
  if isIdMat P then 1 else (1 - P) (pivotIdx (1 - P)) (pivotIdx (1 - P))

/-- Normalized pivot row `f_i = raw_f_i / (1 - P)_{p, p}` (or `0` when `P = 1`). -/
def pivotRow {d : ℕ} [NeZero d] (P : Matrix (Fin d) (Fin d) ℚ) : Fin d → ℚ :=
  fun c => rawPivotRow P c / pivotDenom P

/-- `ratMatToEnd` preserves `1` and reflects `1`: `ratMatToEnd M = 1 ↔ M = 1`.
*Proof hint*: Evaluate `ratMatToEnd M (Pi.single j 1) i` and use `Rat.cast_injective`. -/
lemma ratMatToEnd_eq_one_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    ratMatToEnd M = 1 ↔ M = 1 := by
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun f : Module.End ℝ (Fin d → ℝ) => f (Pi.single j (1 : ℝ)) i) h
    simp only [ratMatToEnd, Matrix.mulVecLin_apply, Matrix.mulVec_single, MulOpposite.op_one,
      one_smul, Matrix.col_apply, Matrix.map_apply, Module.End.one_apply, Pi.single_apply] at hij
    have hij' : ((M i j : ℚ) : ℝ) = (((1 : Matrix (Fin d) (Fin d) ℚ) i j : ℚ) : ℝ) := by
      rw [hij]
      by_cases hji : i = j <;> simp [Matrix.one_apply, hji]
    exact Rat.cast_injective hij'
  · rintro rfl
    ext x i
    simp [ratMatToEnd]

lemma isIdMat_eq_true_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) :
    isIdMat M = true ↔ ratMatToEnd M = 1 := by
  rw [isIdMat, decide_eq_true_eq, ratMatToEnd_eq_one_iff]

/-- If `P` is a rational matrix whose real map is a corank-one projection, then `1 - P` has
trace `1`, a nonzero diagonal pivot at `pivotIdx (1 - P)`, and factors as
`(1 - P) = vecMulVec (pivotCol P) (pivotRow P)` with `∑ k, pivotRow P k * pivotCol P k = 1`.
*Proof hint*: Lift `1 - P` to `ℝ` via `exists_rankOneProj_of_corankOne`, note `trace(u f) = f u = 1`
so `∑ k, (1 - P) k k = 1`, hence some `(1 - P) k k ≠ 0`, `pivotIdx` picks the first one,
and rank-one idempotence `(1 - P)^2 = (1 - P)` gives `(1 - P)_{r,p} (1 - P)_{p,c} = (1 - P)_{p,p} (1 - P)_{r,c}`. -/
lemma corankOne_trace_one_and_pivot {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℚ}
    (hP : IsCorankOneProj (ratMatToEnd P)) :
    (1 - P).trace = 1 ∧
    pivotDenom P ≠ 0 ∧
    (1 - P) = Matrix.vecMulVec (pivotCol P) (pivotRow P) ∧
    (∑ k : Fin d, pivotRow P k * pivotCol P k) = 1 := by
  have hP_ne_one : ratMatToEnd P ≠ 1 := by
    intro h1
    have hdim := hP.2
    rw [h1, show (1 : Module.End ℝ (Fin d → ℝ)) = LinearMap.id from rfl,
      LinearMap.ker_id, finrank_bot] at hdim
    exact Nat.zero_ne_one hdim
  have hisId : isIdMat P = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    exact hP_ne_one ((isIdMat_eq_true_iff P).mp h)
  obtain ⟨u, f, hfu, _, hsub⟩ := exists_rankOneProj_of_corankOne hP
  have hentry : ∀ r c : Fin d, (((1 - P) r c : ℚ) : ℝ) = u r * f (Pi.single c 1) := by
    intro r c
    have h1 : (1 - ratMatToEnd P) (Pi.single c (1 : ℝ)) r =
        (f.smulRight u) (Pi.single c (1 : ℝ)) r := by
      rw [hsub]
    simp only [LinearMap.sub_apply, Module.End.one_apply, ratMatToEnd, Matrix.mulVecLin_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.sub_apply, Matrix.col_apply,
      Matrix.map_apply, LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (f (Pi.single c 1))] at h1
    have hsub_cast : (((1 - P) r c : ℚ) : ℝ) =
        ((Pi.single c (1 : ℝ) : Fin d → ℝ) r - (P r c : ℝ)) := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Pi.single_apply, eq_comm, Rat.cast_sub]
      split_ifs <;> simp
    rw [hsub_cast]
    exact h1
  have hu_expand : u = ∑ c : Fin d, u c • Pi.single c (1 : ℝ) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  have hfu_sum : ∑ k : Fin d, u k * f (Pi.single k 1) = 1 := by
    have := congrArg f hu_expand
    simp only [map_sum, map_smul, smul_eq_mul] at this
    rw [hfu] at this
    exact this.symm
  have htr : (1 - P).trace = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Matrix.trace, Matrix.diag, Rat.cast_sum, Rat.cast_one]
    simp_rw [hentry]
    exact hfu_sum
  have hex_diag : ∃ k : Fin d, (1 - P) k k ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (1 - P).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, h]
    rw [htr] at h0
    exact one_ne_zero h0
  have hp_ne : (1 - P) (pivotIdx (1 - P)) (pivotIdx (1 - P)) ≠ 0 := by
    rw [pivotIdx]
    have hsome : ((List.finRange d).find? fun k => decide ((1 - P) k k ≠ 0)).isSome := by
      rw [List.find?_isSome]
      obtain ⟨k, hk⟩ := hex_diag
      exact ⟨k, List.mem_finRange k, decide_eq_true hk⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    rw [hp, Option.getD_some]
    exact of_decide_eq_true (List.find?_some (p := fun k => decide ((1 - P) k k ≠ 0)) hp)
  have hdenom : pivotDenom P ≠ 0 := by
    simpa [pivotDenom, hisId] using hp_ne
  have hfactor : (1 - P) = Matrix.vecMulVec (pivotCol P) (pivotRow P) := by
    ext r c
    have hmul_real : (((1 - P) r (pivotIdx (1 - P)) *
        (1 - P) (pivotIdx (1 - P)) c : ℚ) : ℝ) =
        (((1 - P) (pivotIdx (1 - P)) (pivotIdx (1 - P)) * (1 - P) r c : ℚ) : ℝ) := by
      simp only [Rat.cast_mul, hentry]
      ring
    have hmul := Rat.cast_injective hmul_real
    simp only [Matrix.vecMulVec_apply, pivotCol, rawPivotRow, pivotRow, pivotDenom, hisId,
      Bool.false_eq_true, ↓reduceIte]
    rw [mul_div_assoc', hmul, mul_div_cancel_left₀ _ hp_ne]
  have hsum : (∑ k : Fin d, pivotRow P k * pivotCol P k) = 1 := by
    calc ∑ k : Fin d, pivotRow P k * pivotCol P k
        = ∑ k : Fin d, pivotCol P k * pivotRow P k :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = ∑ k : Fin d, (1 - P) k k :=
          Finset.sum_congr rfl fun k _ => by
            have := congrFun (congrFun hfactor k) k
            simpa [Matrix.vecMulVec_apply] using this.symm
      _ = (1 - P).trace := rfl
      _ = 1 := htr
  exact ⟨htr, hdenom, hfactor, hsum⟩

/-- For a rational corank-one projection `P`, `ratMatToEnd P` equals `rankOneProj` at
`(ratVecToReal (pivotCol P), ratFuncToDual (pivotRow P))`.
*Proof hint*: Immediate from `corankOne_trace_one_and_pivot` and `rankOneProj` definition (`1 - u f`). -/
lemma ratMatToEnd_eq_rankOneProj {d : ℕ} [NeZero d] {P : Matrix (Fin d) (Fin d) ℚ}
    (hP : IsCorankOneProj (ratMatToEnd P))
    (hne : ratFuncToDual (pivotRow P) (ratVecToReal (pivotCol P)) ≠ 0) :
    ratMatToEnd P =
      rankOneProj (ratVecToReal (pivotCol P)) (ratFuncToDual (pivotRow P)) hne := by
  obtain ⟨_, _, hfac, hsum⟩ := corankOne_trace_one_and_pivot hP
  have hval : ratFuncToDual (pivotRow P) (ratVecToReal (pivotCol P)) = 1 := by
    rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one]
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [rankOneProj_apply, hval, div_one]
  simp only [ratMatToEnd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ratFuncToDual_apply, ratVecToReal]
  have hrow : (∑ k : Fin d, (pivotRow P k : ℝ) * x k) * (pivotCol P i : ℝ) =
      ∑ k : Fin d, (((1 - P) i k : ℚ) : ℝ) * x k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfk : (1 - P) i k = pivotCol P i * pivotRow P k :=
      congrFun (congrFun hfac i) k
    rw [hfk, Rat.cast_mul]
    ring
  rw [hrow]
  simp only [Matrix.sub_apply, Matrix.one_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin d, ((if i = k then (1 : ℚ) else 0 : ℚ) : ℝ) * x k) = x i := by
    simp [apply_ite (Rat.cast : ℚ → ℝ)]
  rw [h1]
  ring_nf

end RationalInputAndPivots

section ContactGraphAndSCC

/-- Contact array `T_{ij} = f_i(u_j)` over `ℚ` (Section 5). -/
def contactArray {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i j : Fin m) : ℚ :=
  ∑ k : Fin d, pivotRow (P i) k * pivotCol (P j) k

/-- Contact digraph arc `i → j` iff both `P_i, P_j` are nonidentity and `T_{ij} = f_i(u_j) ≠ 0`
(Section 5). Note this is the reverse of `TransverseGraph.ContactArc`. -/
def contactArc {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i j : Fin m) : Bool :=
  (!isIdMat (P i)) && (!isIdMat (P j)) && decide (contactArray P i j ≠ 0)

/-- Boolean matrix multiplication over `Fin n`. -/
def boolMatMul {n : ℕ} (A B : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  (List.finRange n).any fun k => A i k && B k j

/-- Boolean matrix powering `A ^ t` (`t = 0` gives the identity matrix). -/
def boolMatPow {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ → Fin n → Fin n → Bool
  | 0 => fun i j => decide (i = j)
  | t + 1 => boolMatMul A (boolMatPow A t)

/-- Reflexive-transitive reachability in the contact digraph (`(I ∨ A)^m`), restricted to
nonidentity arcs (and reflexive at every vertex). -/
def contactReach {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i j : Fin m) : Bool :=
  boolMatPow (fun a b => decide (a = b) || contactArc P a b) m i j

/-- Same strongly connected component in the contact digraph. -/
def sameSCC {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i j : Fin m) : Bool :=
  contactReach P i j && contactReach P j i

/-- Canonical SCC representative of `i`: smallest `j` in the same SCC. -/
def sccRep {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i : Fin m) : Fin m :=
  ((List.finRange m).find? fun j => sameSCC P i j).getD i

/-- Predecessor-set size `|{x | x →* i}|` used for topological ordering of SCCs. -/
def predCount {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i : Fin m) : ℕ :=
  ((List.finRange m).filter fun x => contactReach P x i).length

/-- Total order relation `≤_rev` on `Fin m` for reverse topological order of SCCs:
larger `predCount` comes first, with ties broken by smaller index `i`. -/
def revTopoLe {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (a b : Fin m) : Bool :=
  predCount P b < predCount P a || (predCount P a == predCount P b && a.1 ≤ b.1)

/-- Nonidentity SCC representatives sorted in reverse topological order (sinks first, sources last). -/
def sccRepsList {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : List (Fin m) :=
  ((List.finRange m).filter fun i => (!isIdMat (P i)) && decide (sccRep P i = i)).insertionSort
    (fun a b => revTopoLe P a b = true)

/-- Boolean matrix reachability `boolMatPow (I ∨ A) n` equals `Relation.ReflTransGen`.
*Proof hint*: Show `boolMatPow (I ∨ A) t i j = true ↔` walk of length `≤ t` from `i` to `j` in `A`,
and any path in an `n`-vertex graph can be shortened to length `< n ≤ n` by removing cycles. -/
lemma boolMatPow_reach_iff_diReach {n : ℕ} (A : Fin n → Fin n → Bool) (i j : Fin n) :
    boolMatPow (fun a b => decide (a = b) || A a b) n i j = true ↔
      DiReach (fun a b => A a b = true) i j := by
  let B : Fin n → Fin n → Bool := fun a b => decide (a = b) || A a b
  have hB_refl : ∀ x, B x x = true := fun x => by simp [B]
  constructor
  · have hto : ∀ t x y, boolMatPow B t x y = true → DiReach (fun a b => A a b = true) x y := by
      intro t
      induction t with
      | zero =>
        intro x y h
        simp only [boolMatPow, decide_eq_true_eq] at h
        subst h
        exact Relation.ReflTransGen.refl
      | succ t ih =>
        intro x y h
        simp only [boolMatPow, boolMatMul, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true] at h
        obtain ⟨k, hxk, hky⟩ := h
        have hreach_ky := ih k y hky
        simp only [B, Bool.or_eq_true, decide_eq_true_eq] at hxk
        rcases hxk with rfl | hAxk
        · exact hreach_ky
        · exact Relation.ReflTransGen.head hAxk hreach_ky
    exact hto n i j
  · intro hreach
    let Pre : ℕ → Finset (Fin n) := fun t => Finset.univ.filter fun x => boolMatPow B t x j = true
    have hPre_mono : ∀ t, Pre t ⊆ Pre (t + 1) := by
      intro t x hx
      simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp only [boolMatPow, boolMatMul, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true]
      exact ⟨x, hB_refl x, hx⟩
    have hPre_le : ∀ {s t}, s ≤ t → Pre s ⊆ Pre t := by
      intro s t hst
      induction hst with
      | refl => exact Finset.Subset.rfl
      | step _ ih => exact ih.trans (hPre_mono _)
    have hPre_stab : ∀ t, Pre t = Pre (t + 1) → ∀ k, Pre (t + k) = Pre t := by
      intro t hstab k
      induction k with
      | zero => rfl
      | succ k ih =>
        ext x
        simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and]
        have hstep : ∀ u, boolMatPow B (u + 1) x j = true ↔
            ∃ y, B x y = true ∧ boolMatPow B u y j = true := by
          intro u
          simp [boolMatPow, boolMatMul]
        rw [← Nat.add_assoc, hstep (t + k)]
        have hih : ∀ y, boolMatPow B (t + k) y j = true ↔ boolMatPow B t y j = true := by
          intro y
          have hy := congrArg (fun S : Finset (Fin n) => y ∈ S) ih
          simpa [Pre] using hy
        simp_rw [hih]
        rw [← hstep t]
        have hst : x ∈ Pre (t + 1) ↔ x ∈ Pre t := by rw [hstab]
        simpa [Pre] using hst
    have hex_stab : ∃ t < n, Pre t = Pre (t + 1) := by
      by_contra hno
      push Not at hno
      have hcard : ∀ t ≤ n, t + 1 ≤ (Pre t).card := by
        intro t ht
        induction t with
        | zero =>
          have hj : j ∈ Pre 0 := by simp [Pre, boolMatPow]
          exact Finset.card_pos.mpr ⟨j, hj⟩
        | succ t ih =>
          have ht_lt : t < n := ht
          have hsub : Pre t ⊂ Pre (t + 1) :=
            ssubset_iff_subset_ne.mpr ⟨hPre_mono t, hno t ht_lt⟩
          have hlt := Finset.card_lt_card hsub
          have iht := ih (Nat.le_of_lt ht_lt)
          omega
      have hn := hcard n le_rfl
      have hle : (Pre n).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Pre n)
      omega
    obtain ⟨t, ht_lt, ht_stab⟩ := hex_stab
    have hPre_all : ∀ s, Pre s ⊆ Pre n := by
      intro s
      by_cases hsn : s ≤ n
      · exact hPre_le hsn
      · have hts : t ≤ s := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
        rw [hPre_stab t ht_stab k]
        exact hPre_le (Nat.le_of_lt ht_lt)
    have hex_s : ∃ s, i ∈ Pre s := by
      induction hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, by simp [Pre, boolMatPow]⟩
      | @head a b hab _ ih =>
        obtain ⟨s, hs⟩ := ih
        refine ⟨s + 1, ?_⟩
        simp only [Pre, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        simp only [boolMatPow, boolMatMul, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true]
        exact ⟨b, by simp [B, hab], hs⟩
    obtain ⟨s, hs⟩ := hex_s
    have hin : i ∈ Pre n := hPre_all s hs
    simpa [Pre] using hin

/-- `contactReach P i j = true` iff `i` reaches `j` in `contactArc P`.
*Proof hint*: Direct specialization of `boolMatPow_reach_iff_diReach`. -/
lemma contactReach_iff_diReach {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i j : Fin m) :
    contactReach P i j = true ↔ DiReach (fun a b => contactArc P a b = true) i j :=
  boolMatPow_reach_iff_diReach (contactArc P) i j

private lemma boolMatPow_add {n : ℕ} (A : Fin n → Fin n → Bool) (s t : ℕ) (x y : Fin n) :
    boolMatPow A (s + t) x y = true ↔
      ∃ z : Fin n, boolMatPow A s x z = true ∧ boolMatPow A t z y = true := by
  induction s generalizing x with
  | zero =>
    simp only [Nat.zero_add, boolMatPow, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨x, rfl, h⟩
    · rintro ⟨z, rfl, h⟩; exact h
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [boolMatPow, boolMatMul, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true]
    constructor
    · rintro ⟨w, hxw, hwy⟩
      obtain ⟨z, hwz, hzy⟩ := (ih w).mp hwy
      exact ⟨z, ⟨w, hxw, hwz⟩, hzy⟩
    · rintro ⟨z, ⟨w, hxw, hwz⟩, hzy⟩
      exact ⟨w, hxw, (ih w).mpr ⟨z, hwz, hzy⟩⟩

private lemma exists_short_walk_of_diReach {n : ℕ} (A : Fin n → Fin n → Bool) {x y : Fin n}
    (hreach : DiReach (fun a b => A a b = true) x y) :
    ∃ t < n, boolMatPow A t x y = true := by
  let R : ℕ → Finset (Fin n) := fun t =>
    Finset.univ.filter fun z => ∃ s ≤ t, boolMatPow A s x z = true
  have hR_mono : ∀ t, R t ⊆ R (t + 1) := by
    intro t z hz
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨s, hs, hpow⟩ := hz
    exact ⟨s, Nat.le_succ_of_le hs, hpow⟩
  have hex_stab : ∃ t < n, R t = R (t + 1) := by
    by_contra hno
    push Not at hno
    have hcard : ∀ t ≤ n, t + 1 ≤ (R t).card := by
      intro t ht
      induction t with
      | zero =>
        have hx : x ∈ R 0 := by
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨0, le_rfl, by simp [boolMatPow]⟩
        exact Finset.card_pos.mpr ⟨x, hx⟩
      | succ t ih =>
        have ht_lt : t < n := ht
        have hsub : R t ⊂ R (t + 1) :=
          ssubset_iff_subset_ne.mpr ⟨hR_mono t, hno t ht_lt⟩
        have hlt := Finset.card_lt_card hsub
        have iht := ih (Nat.le_of_lt ht_lt)
        omega
    have hn := hcard n le_rfl
    have hle : (R n).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (R n)
    omega
  obtain ⟨t, ht_lt, ht_stab⟩ := hex_stab
  have hclosed : ∀ z ∈ R t, ∀ w, A z w = true → w ∈ R t := by
    intro z hz w hzw
    rw [ht_stab]
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨s, hs, hpow⟩ := hz
    refine ⟨s + 1, Nat.succ_le_succ hs, ?_⟩
    exact (boolMatPow_add A s 1 x w).mpr ⟨z, hpow, by
      simp [boolMatPow, boolMatMul, hzw]⟩
  have hy_mem : y ∈ R t := by
    induction hreach with
    | refl =>
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, Nat.zero_le t, by simp [boolMatPow]⟩
    | tail _ hzw ih =>
      exact hclosed _ ih _ hzw
  simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hy_mem
  obtain ⟨s, hs, hpow⟩ := hy_mem
  exact ⟨s, lt_of_le_of_lt hs ht_lt, hpow⟩

/-- `sameSCC` is an equivalence relation and `sccRep` is a constant selector on each SCC class.
*Proof hint*: Direct from `DiReach` reflexivity and transitivity plus `List.find?` properties. -/
lemma sameSCC_equiv_and_rep {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    Equivalence (fun i j => sameSCC P i j = true) ∧
    (∀ i, sameSCC P i (sccRep P i) = true) ∧
    (∀ i j, sameSCC P i j = true → sccRep P i = sccRep P j) := by
  have heq : Equivalence (fun i j => sameSCC P i j = true) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [sameSCC, Bool.and_eq_true, contactReach_iff_diReach]
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · intro i j hij
      simp only [sameSCC, Bool.and_eq_true] at hij ⊢
      exact ⟨hij.2, hij.1⟩
    · intro i j k hij hjk
      simp only [sameSCC, Bool.and_eq_true, contactReach_iff_diReach] at hij hjk ⊢
      exact ⟨Relation.ReflTransGen.trans hij.1 hjk.1, Relation.ReflTransGen.trans hjk.2 hij.2⟩
  have hrep_some : ∀ i, ∃ r, ((List.finRange m).find? fun j => sameSCC P i j) = some r ∧
      sameSCC P i r = true := by
    intro i
    have hsome : ((List.finRange m).find? fun j => sameSCC P i j).isSome := by
      rw [List.find?_isSome]
      exact ⟨i, List.mem_finRange i, heq.refl i⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨r, hr, List.find?_some (p := fun j => sameSCC P i j) hr⟩
  refine ⟨heq, ?_, ?_⟩
  · intro i
    obtain ⟨r, hr, hsame⟩ := hrep_some i
    simpa [sccRep, hr] using hsame
  · intro i j hij
    obtain ⟨ri, hri, _⟩ := hrep_some i
    have hpred : (fun k => sameSCC P i k) = (fun k => sameSCC P j k) := by
      ext k
      rw [Bool.eq_iff_iff]
      exact ⟨fun hik => heq.trans (heq.symm hij) hik, fun hjk => heq.trans hij hjk⟩
    dsimp only [sccRep]
    rw [← hpred, hri]
    rfl

/-- Predecessor counts strictly increase along edges between distinct SCCs (Section 5).
*Proof hint*: Every predecessor `x` of `a` reaches `b` by transitivity, and `b` reaches `b`
without reaching `a` since `sameSCC P a b = false`. -/
lemma predCount_strict_lt_across_scc {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) {a b : Fin m}
    (hreach : contactReach P a b = true) (hne : sameSCC P a b = false) :
    predCount P a < predCount P b := by
  have hlen : ∀ c : Fin m,
      predCount P c = (Finset.univ.filter fun x => contactReach P x c = true).card := by
    intro c
    rw [predCount, ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext x
    simp
  rw [hlen a, hlen b]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, contactReach_iff_diReach] at hx ⊢
    exact Relation.ReflTransGen.trans hx (contactReach_iff_diReach P a b |>.mp hreach)
  · intro heq
    have hb_mem : b ∈ Finset.univ.filter fun x => contactReach P x b = true := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, contactReach_iff_diReach]
      exact Relation.ReflTransGen.refl
    rw [← heq] at hb_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb_mem
    have hsame : sameSCC P a b = true := by
      simp [sameSCC, hreach, hb_mem]
    rw [hne] at hsame
    exact Bool.false_ne_true hsame

/-- Source-component reduction (Section 5):
For a source SCC `C` of nonidentity letters, put `W = span {u_i : i ∈ C}` and
`Z = W ∩ ⋂_{i ∈ C} ker f_i`. Then `W` and `Z` are invariant under all generators,
letters outside `C` fix `W` pointwise, letters in `C` act as `1` on `ℝ^d / W` and fix `Z`
pointwise, and the induced action of `C` on `W / Z` is irreducible.
*Proof hint*: For `a ∉ C, j ∈ C`, no arc `a → j` exists so `f_a(u_j) = 0`, hence `P_a(u_j) = u_j`;
for `i ∈ C`, `1 - P_i` has image `ℝ u_i ⊆ W` so `P_i` acts as `1` on `ℝ^d / W`, and fixes `Z`
by `Z ⊆ ker f_i`; irreducibility on `W / Z` uses `irreducible_iff_span_sep_scc` since `[u_i]`
span `W / Z`, `[f_i]` separate `W / Z`, and `C` is strongly connected! -/
private lemma abstract_source_scc {d m : ℕ} [NeZero d]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ}
    (rem : Fin m → Bool) (Q : Fin m → Module.End ℝ V)
    (u : Fin m → V) (f : Fin m → Module.Dual ℝ V)
    (hrem_nonid : ∀ i : Fin m, rem i = true → isIdMat (P i) = false)
    (hrem_sink : ∀ a b : Fin m, rem a = true → contactArc P a b = true → rem b = true)
    (hQ_id : ∀ i : Fin m, rem i = false → Q i = 1)
    (_hQ_cor : ∀ i : Fin m, rem i = true → IsCorankOneProj (Q i))
    (hfu : ∀ i : Fin m, rem i = true → f i (u i) = 1)
    (hQ_eq : ∀ i : Fin m, rem i = true → ∀ hne : f i (u i) ≠ 0, Q i = rankOneProj (u i) (f i) hne)
    (hT_eq : ∀ i j : Fin m, rem i = true → rem j = true → (contactArray P i j : ℝ) = f i (u j))
    (r : Fin m) (hrem_r : rem r = true)
    (hr_source : ∀ a : Fin m, rem a = true → contactReach P a r = true → sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
    let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
    (∀ i ∈ C, rem i = true) ∧
    (∀ i : Fin m, ∀ x ∈ W, Q i x ∈ W) ∧
    (∀ i : Fin m, ∀ x ∈ Z, Q i x ∈ Z) ∧
    (∀ a : Fin m, a ∉ C → ∀ x ∈ W, Q a x = x) ∧
    (∀ i ∈ C, ∀ x : V, Q i x - x ∈ W) ∧
    (∀ i ∈ C, ∀ x ∈ Z, Q i x = x) ∧
    (∀ a : Fin m, rem a = true → a ∉ C → ∀ x ∈ W, f a x = 0) ∧
    IsIrreducibleAct {R : Module.End ℝ (W ⧸ Z.comap W.subtype) |
      ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, Q i x ∈ W) (hiZ : ∀ x ∈ Z, Q i x ∈ Z),
        R = subquotientEnd inf_le_left (Q i) hiZ hiW} := by
  dsimp only
  let C : Set (Fin m) := {i | sameSCC P r i = true}
  let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
  let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
  have heq_scc := (sameSCC_equiv_and_rep P).1
  have hC_rem : ∀ i ∈ C, rem i = true := by
    intro i hi
    have hii : contactReach P r i = true := by
      simp only [C, Set.mem_ofPred_eq, sameSCC, Bool.and_eq_true] at hi
      exact hi.1
    have hreach : DiReach (fun a b => contactArc P a b = true) r i :=
      (contactReach_iff_diReach P r i).mp hii
    clear hi hii
    induction hreach with
    | refl => exact hrem_r
    | tail _ hbc ih => exact hrem_sink _ _ ih hbc
  have hfa_gen : ∀ a : Fin m, rem a = true → a ∉ C → ∀ j ∈ C, f a (u j) = 0 := by
    intro a ha haC j hj
    by_contra hne
    have hj_rem : rem j = true := hC_rem j hj
    have hT_ne : contactArray P a j ≠ 0 := by
      intro h0
      apply hne
      rw [← hT_eq a j ha hj_rem, h0, Rat.cast_zero]
    have harc : contactArc P a j = true := by
      simp [contactArc, hrem_nonid a ha, hrem_nonid j hj_rem, hT_ne]
    have hreach_aj : contactReach P a j = true :=
      (contactReach_iff_diReach P a j).mpr (Relation.ReflTransGen.single harc)
    have hreach_jr : contactReach P j r = true := by
      simp only [C, Set.mem_ofPred_eq, sameSCC, Bool.and_eq_true] at hj
      exact hj.2
    have hreach_ar : contactReach P a r = true := by
      rw [contactReach_iff_diReach]
      exact Relation.ReflTransGen.trans
        ((contactReach_iff_diReach P a j).mp hreach_aj)
        ((contactReach_iff_diReach P j r).mp hreach_jr)
    exact haC (heq_scc.symm (hr_source a ha hreach_ar))
  have hfa_W : ∀ a : Fin m, rem a = true → a ∉ C → ∀ x ∈ W, f a x = 0 := by
    intro a ha haC x hx
    induction hx using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, rfl⟩ := hv
      exact hfa_gen a ha haC j hj
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  have ha_fix_W : ∀ a : Fin m, a ∉ C → ∀ x ∈ W, Q a x = x := by
    intro a haC x hx
    cases ha : rem a
    · rw [hQ_id a ha, Module.End.one_apply]
    · have hne : f a (u a) ≠ 0 := by rw [hfu a ha]; exact one_ne_zero
      rw [hQ_eq a ha hne, rankOneProj_apply, hfa_W a ha haC x hx, zero_div, zero_smul, sub_zero]
  have hi_diff_W : ∀ i ∈ C, ∀ x : V, Q i x - x ∈ W := by
    intro i hi x
    have hirem := hC_rem i hi
    have hne : f i (u i) ≠ 0 := by rw [hfu i hirem]; exact one_ne_zero
    rw [hQ_eq i hirem hne, rankOneProj_apply, sub_sub_cancel_left]
    exact W.neg_mem (W.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  have hW_inv : ∀ i : Fin m, ∀ x ∈ W, Q i x ∈ W := by
    intro i x hx
    by_cases hi : i ∈ C
    · have hsub := hi_diff_W i hi x
      have heq : Q i x = (Q i x - x) + x := by abel
      rw [heq]
      exact W.add_mem hsub hx
    · rw [ha_fix_W i hi x hx]
      exact hx
  have hi_fix_Z : ∀ i ∈ C, ∀ x ∈ Z, Q i x = x := by
    intro i hi x hx
    have hirem := hC_rem i hi
    have hne : f i (u i) ≠ 0 := by rw [hfu i hirem]; exact one_ne_zero
    have hfx : f i x = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx.2 i) hi)
    rw [hQ_eq i hirem hne, rankOneProj_apply, hfx, zero_div, zero_smul, sub_zero]
  have hZ_inv : ∀ i : Fin m, ∀ x ∈ Z, Q i x ∈ Z := by
    intro i x hx
    by_cases hi : i ∈ C
    · rwa [hi_fix_Z i hi x hx]
    · rwa [ha_fix_W i hi x hx.1]
  refine ⟨hC_rem, hW_inv, hZ_inv, ha_fix_W, hi_diff_W, hi_fix_Z, hfa_W, ?_⟩
  let ι := {i : Fin m // i ∈ C}
  have hrC : r ∈ C := heq_scc.refl r
  have : Nonempty ι := ⟨⟨r, hrC⟩⟩
  let Z' : Submodule ℝ W := Z.comap W.subtype
  let uq : ι → (W ⧸ Z') := fun k =>
    Submodule.Quotient.mk ⟨u k.1, Submodule.subset_span ⟨k.1, k.2, rfl⟩⟩
  have hZ'_ker : ∀ k : ι, Z' ≤ LinearMap.ker ((f k.1).comp W.subtype) := by
    intro k y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 k.1) k.2)
  let fq : ι → Module.Dual ℝ (W ⧸ Z') := fun k =>
    Z'.liftQ ((f k.1).comp W.subtype) (hZ'_ker k)
  have hfuq : ∀ k : ι, fq k (uq k) ≠ 0 := by
    intro k
    change f k.1 (u k.1) ≠ 0
    rw [hfu k.1 (hC_rem k.1 k.2)]
    exact one_ne_zero
  have hact_eq : {R : Module.End ℝ (W ⧸ Z') |
      ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, Q i x ∈ W) (hiZ : ∀ x ∈ Z, Q i x ∈ Z),
        R = subquotientEnd inf_le_left (Q i) hiZ hiW} =
      Set.range (fun k : ι => rankOneProj (uq k) (fq k) (hfuq k)) := by
    ext R
    constructor
    · rintro ⟨i, hi, hiW, hiZ, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [subquotientEnd_mk, rankOneProj_apply]
        have hirem := hC_rem i hi
        have hne : f i (u i) ≠ 0 := by rw [hfu i hirem]; exact one_ne_zero
        have hQx : Q i x.1 = x.1 - (f i x.1 / f i (u i)) • u i := by
          rw [hQ_eq i hirem hne, rankOneProj_apply]
        have hfx : fq ⟨i, hi⟩ (Submodule.Quotient.mk x) = f i x.1 := rfl
        have hfu_eq : fq ⟨i, hi⟩ (uq ⟨i, hi⟩) = f i (u i) := rfl
        rw [hfx, hfu_eq]
        change Submodule.Quotient.mk x - (f i x.1 / f i (u i)) • Submodule.Quotient.mk
            (⟨u i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ : W) =
          Submodule.Quotient.mk (⟨Q i x.1, hiW x.1 x.2⟩ : W)
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        congr 1
        apply Subtype.ext
        exact hQx.symm
    · rintro ⟨⟨i, hi⟩, rfl⟩
      refine ⟨i, hi, hW_inv i, hZ_inv i, ?_⟩
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [subquotientEnd_mk, rankOneProj_apply]
        have hirem := hC_rem i hi
        have hne : f i (u i) ≠ 0 := by rw [hfu i hirem]; exact one_ne_zero
        have hQx : Q i x.1 = x.1 - (f i x.1 / f i (u i)) • u i := by
          rw [hQ_eq i hirem hne, rankOneProj_apply]
        have hfx : fq ⟨i, hi⟩ (Submodule.Quotient.mk x) = f i x.1 := rfl
        have hfu_eq : fq ⟨i, hi⟩ (uq ⟨i, hi⟩) = f i (u i) := rfl
        rw [hfx, hfu_eq]
        change Submodule.Quotient.mk x - (f i x.1 / f i (u i)) • Submodule.Quotient.mk
            (⟨u i, Submodule.subset_span ⟨i, hi, rfl⟩⟩ : W) =
          Submodule.Quotient.mk (⟨Q i x.1, hW_inv i x.1 x.2⟩ : W)
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        congr 1
        apply Subtype.ext
        exact hQx.symm
  rw [hact_eq, irreducible_iff_span_sep_scc uq fq hfuq]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rcases x with ⟨x, hxW⟩
      have hmem : ∀ y (hy : y ∈ W),
          (Submodule.Quotient.mk ⟨y, hy⟩ : W ⧸ Z') ∈ Submodule.span ℝ (Set.range uq) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨i, hi, rfl⟩ := hv
          exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        | zero =>
          change (0 : W ⧸ Z') ∈ _
          exact Submodule.zero_mem _
        | add a b ha hb iha ihb =>
          have hadd : (Submodule.Quotient.mk ⟨a + b, W.add_mem ha hb⟩ : W ⧸ Z') =
              Submodule.Quotient.mk ⟨a, ha⟩ + Submodule.Quotient.mk ⟨b, hb⟩ := rfl
          rw [hadd]
          exact Submodule.add_mem _ iha ihb
        | smul c a ha iha =>
          have hsm : (Submodule.Quotient.mk ⟨c • a, W.smul_mem c ha⟩ : W ⧸ Z') =
              c • Submodule.Quotient.mk ⟨a, ha⟩ := rfl
          rw [hsm]
          exact Submodule.smul_mem _ c iha
      exact hmem x hxW
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨x.2, (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_⟩
      rw [LinearMap.mem_ker]
      exact hq ⟨i, hi⟩
  · intro a b
    have hreach_ba : DiReach (fun x y => contactArc P x y = true) b.1 a.1 := by
      have hsb : sameSCC P r b.1 = true := b.2
      have hsa : sameSCC P r a.1 = true := a.2
      have hba : sameSCC P b.1 a.1 = true := heq_scc.trans (heq_scc.symm hsb) hsa
      simp only [sameSCC, Bool.and_eq_true] at hba
      exact (contactReach_iff_diReach P b.1 a.1).mp hba.1
    have haux : ∀ x y : Fin m, DiReach (fun p q => contactArc P p q = true) x y →
        ∀ (hx : x ∈ C) (hy : y ∈ C), DiReach (ContactArc uq fq) ⟨y, hy⟩ ⟨x, hx⟩ := by
      intro x y hxy
      induction hxy with
      | refl =>
        intro hx hy
        have heq : (⟨x, hy⟩ : ι) = ⟨x, hx⟩ := rfl
        rw [heq]
        exact Relation.ReflTransGen.refl
      | @tail p q hpq hstep ih =>
        intro hx hq
        have hpC : p ∈ C := by
          have hx_split : contactReach P r x = true := by
            simp only [C, Set.mem_ofPred_eq, sameSCC, Bool.and_eq_true] at hx
            exact hx.1
          have hq_split : contactReach P q r = true := by
            simp only [C, Set.mem_ofPred_eq, sameSCC, Bool.and_eq_true] at hq
            exact hq.2
          have hrp : contactReach P r p = true := by
            rw [contactReach_iff_diReach]
            exact Relation.ReflTransGen.trans ((contactReach_iff_diReach P r x).mp hx_split) hpq
          have hpr : contactReach P p r = true := by
            rw [contactReach_iff_diReach]
            exact Relation.ReflTransGen.head hstep ((contactReach_iff_diReach P q r).mp hq_split)
          simp [C, sameSCC, hrp, hpr]
        have harc : ContactArc uq fq ⟨q, hq⟩ ⟨p, hpC⟩ := by
          change f p (u q) ≠ 0
          rw [← hT_eq p q (hC_rem p hpC) (hC_rem q hq)]
          simp only [contactArc, Bool.and_eq_true, decide_eq_true_eq] at hstep
          exact Rat.cast_ne_zero.mpr hstep.2
        exact Relation.ReflTransGen.head harc (ih hx hpC)
    exact haux b.1 a.1 hreach_ba b.2 a.2

lemma source_scc_invariant_and_irreducible_factor {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (r : Fin m) (hr_nonid : isIdMat (P r) = false)
    (hr_source : ∀ a : Fin m, isIdMat (P a) = false → contactReach P a r = true →
      sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ (Fin d → ℝ) :=
      Submodule.span ℝ {v | ∃ i ∈ C, v = ratVecToReal (pivotCol (P i))}
    let Z : Submodule ℝ (Fin d → ℝ) :=
      W ⊓ ⨅ i ∈ C, LinearMap.ker (ratFuncToDual (pivotRow (P i)))
    (∀ i : Fin m, ∀ x ∈ W, ratMatToEnd (P i) x ∈ W) ∧
    (∀ i : Fin m, ∀ x ∈ Z, ratMatToEnd (P i) x ∈ Z) ∧
    (∀ a : Fin m, a ∉ C → ∀ x ∈ W, ratMatToEnd (P a) x = x) ∧
    (∀ i ∈ C, ∀ x : Fin d → ℝ, ratMatToEnd (P i) x - x ∈ W) ∧
    (∀ i ∈ C, ∀ x ∈ Z, ratMatToEnd (P i) x = x) ∧
    IsIrreducibleAct {Q : Module.End ℝ (W ⧸ Z.comap W.subtype) |
      ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, ratMatToEnd (P i) x ∈ W)
        (hiZ : ∀ x ∈ Z, ratMatToEnd (P i) x ∈ Z),
        Q = subquotientEnd inf_le_left (ratMatToEnd (P i)) hiZ hiW} := by
  have hcor : ∀ i : Fin m, isIdMat (P i) = false → IsCorankOneProj (ratMatToEnd (P i)) := by
    intro i hi
    rcases hvalid.2 i with h1 | hc
    · exfalso; exact Bool.false_ne_true (hi.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
    · exact hc
  have hres := abstract_source_scc (P := P)
    (fun i => !isIdMat (P i)) (fun i => ratMatToEnd (P i))
    (fun i => ratVecToReal (pivotCol (P i))) (fun i => ratFuncToDual (pivotRow (P i)))
    (fun i hi => by simpa using hi)
    (fun a b _ hab => by
      simp only [contactArc, Bool.and_eq_true] at hab
      exact hab.1.2)
    (fun i hi => by
      have ht : isIdMat (P i) = true := by simpa using hi
      exact (isIdMat_eq_true_iff (P i)).mp ht)
    (fun i hi => hcor i (by simpa using hi))
    (fun i hi => by
      have hsum := (corankOne_trace_one_and_pivot (hcor i (by simpa using hi))).2.2.2
      rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one])
    (fun i hi hne => ratMatToEnd_eq_rankOneProj (hcor i (by simpa using hi)) hne)
    (fun i j _ _ => by rw [ratFuncToDual_ratVecToReal]; rfl)
    r (by simp [hr_nonid])
    (fun a ha hreach => hr_source a (by simpa using ha) hreach)
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.2⟩

end ContactGraphAndSCC

section ComponentTreeWordAndOptRank

/-- Two rows `i, i' ∈ C` are proportional in the local subarray `T[C, C]`. -/
def rowPropInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool)
    (i i' : Fin m) : Bool :=
  inC i && inC i' &&
    decide (∀ j₁ j₂ : Fin m, inC j₁ = true → inC j₂ = true →
      T i j₁ * T i' j₂ = T i j₂ * T i' j₁)

/-- Two columns `j, j' ∈ C` are proportional in the local subarray `T[C, C]`. -/
def colPropInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool)
    (j j' : Fin m) : Bool :=
  inC j && inC j' &&
    decide (∀ i₁ i₂ : Fin m, inC i₁ = true → inC i₂ = true →
      T i₁ j * T i₂ j' = T i₂ j * T i₁ j')

/-- Canonical row representative of `i` in `C` (smallest `i' ∈ C` proportional to `i`). -/
def rowRepInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (i : Fin m) : Fin m :=
  ((List.finRange m).find? fun i' => rowPropInC T inC i i').getD i

/-- Canonical column representative of `j` in `C` (smallest `j' ∈ C` proportional to `j`). -/
def colRepInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (j : Fin m) : Fin m :=
  ((List.finRange m).find? fun j' => colPropInC T inC j j').getD j

def isRowRep {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (i : Fin m) : Bool :=
  inC i && decide (rowRepInC T inC i = i)

def isColRep {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (j : Fin m) : Bool :=
  inC j && decide (colRepInC T inC j = j)

def kerDegInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (j : Fin m) : ℕ :=
  ((List.finRange m).filter fun i => isRowRep T inC i && decide (T i j ≠ 0)).length

def imgDegInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) (i : Fin m) : ℕ :=
  ((List.finRange m).filter fun j => isColRep T inC j && decide (T i j ≠ 0)).length

def isKernelSparseInC {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool) : Bool :=
  decide (∀ j : Fin m, isColRep T inC j = true → kerDegInC T inC j ≤ 2)

/-- Smallest input-letter index `k ∈ C` whose deduplicated column is `j` and row is `i`. -/
def suppliedWitness {m : ℕ} (colRep rowRep : Fin m → Fin m) (inC : Fin m → Bool)
    (j i : Fin m) : Option (Fin m) :=
  (List.finRange m).find? fun k => inC k && decide (colRep k = j && rowRep k = i)

/-- Row digraph adjacency `x → y` on deduplicated rows when a degree-2 column `j` connects `x, y`
and `(j, y)` is supplied (Section 4 `RowDigraphAdj`, Section 5). -/
def rowDigraphAdj {m : ℕ} (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m)
    (isCol isRow inC : Fin m → Bool) (x y : Fin m) : Bool :=
  isRow x && isRow y && decide (x ≠ y) &&
    (List.finRange m).any fun j =>
      isCol j &&
      decide (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 2) &&
      decide (T x j ≠ 0) && decide (T y j ≠ 0) &&
      (suppliedWitness colRep rowRep inC j y).isSome

/-- Shortest-path distance from `r` to `y` in `adj` via Boolean matrix powering. -/
def rowDist {m : ℕ} (adj : Fin m → Fin m → Bool) (r y : Fin m) : ℕ :=
  ((List.range m).find? fun t => boolMatPow adj t r y).getD 0

/-- Build the optimal spanning-tree word on the sparse primal side of a component `C`.
When applied to `(Tᵀ, rowRep, colRep, isRow, isCol, inC)` and reversed, gives the dual word. -/
def buildSparsePrimalWord {m : ℕ} (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m)
    (isCol isRow inC : Fin m → Bool) : List (Fin m) :=
  let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let deg1Col? := (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)
  match (List.finRange m).find? fun i => isRow i with
  | none => []
  | some fallbackRoot =>
    let rootInfo : Fin m × Option (Fin m) :=
      match deg1Col? with
      | none => (fallbackRoot, none)
      | some j₀ =>
        match (List.finRange m).find? fun i => isRow i && decide (T i j₀ ≠ 0) with
        | none => (fallbackRoot, none)
        | some r => (r, suppliedWitness colRep rowRep inC j₀ r)
    let r := rootInfo.1
    let rootWit? := rootInfo.2
    let dist (y : Fin m) : ℕ := rowDist adj r y
    let stepLetter (y : Fin m) : Fin m :=
      match (List.finRange m).find? fun p =>
          isRow p && adj p y && decide (dist p + 1 = dist y) with
      | none => y
      | some p =>
        match (List.finRange m).find? fun j =>
            isCol j && decide (kerDeg j = 2) &&
            decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
            (suppliedWitness colRep rowRep inC j y).isSome with
        | none => y
        | some j => (suppliedWitness colRep rowRep inC j y).getD y
    let nonRootRows := (List.finRange m).filter fun y => isRow y && decide (y ≠ r)
    let sortedRows := nonRootRows.insertionSort fun a b =>
      dist b < dist a || (dist a = dist b && a.1 ≤ b.1)
    sortedRows.map stepLetter ++ rootWit?.toList

/-- Optimal local word for a single contact SCC represented by `r`, transposed and reversed
when the component's sparse side is the dual side (Section 5). -/
def componentWord {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (r : Fin m) : List (Fin m) :=
  let T := contactArray P
  let inC (i : Fin m) : Bool := (!isIdMat (P i)) && sameSCC P r i
  let colRep := colRepInC T inC
  let rowRep := rowRepInC T inC
  let isCol := isColRep T inC
  let isRow := isRowRep T inC
  if isKernelSparseInC T inC then
    buildSparsePrimalWord T colRep rowRep isCol isRow inC
  else
    (buildSparsePrimalWord (fun a b => T b a) rowRep colRep isRow isCol inC).reverse

/-- Full Section 5 optimal word as a list of input-letter indices: concatenates per-SCC words
in reverse topological order. -/
def optWord {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : List (Fin m) :=
  (sccRepsList P).flatMap (componentWord P)

/-- Full Section 5 computed minimum rank `s = d - (optWord P).length`. -/
def optRank {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  d - (optWord P).length

/-- Proportionality of rows and columns in `T[C, C]` identifies physical kernel lines and
image hyperplanes on `W / Z` (Section 5).
*Proof hint*: Use `source_scc_invariant_and_irreducible_factor`: `[u_i]` (`i ∈ C`) span `W / Z`
and `[f_i]` separate points of `W / Z`, so `u_j, u_{j'}` are proportional mod `Z` iff
`f_i(u_j) / f_i(u_{j'})` is constant for all `i ∈ C`, i.e., `colPropInC T inC j j' = true`
(and symmetrically for `rowPropInC`). -/
private lemma abstract_propInC_iff {d m : ℕ} [NeZero d]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ}
    (rem : Fin m → Bool) (Q : Fin m → Module.End ℝ V)
    (u : Fin m → V) (f : Fin m → Module.Dual ℝ V)
    (hrem_nonid : ∀ i : Fin m, rem i = true → isIdMat (P i) = false)
    (hrem_sink : ∀ a b : Fin m, rem a = true → contactArc P a b = true → rem b = true)
    (hQ_id : ∀ i : Fin m, rem i = false → Q i = 1)
    (hQ_cor : ∀ i : Fin m, rem i = true → IsCorankOneProj (Q i))
    (hfu : ∀ i : Fin m, rem i = true → f i (u i) = 1)
    (hQ_eq : ∀ i : Fin m, rem i = true → ∀ hne : f i (u i) ≠ 0, Q i = rankOneProj (u i) (f i) hne)
    (hT_eq : ∀ i j : Fin m, rem i = true → rem j = true → (contactArray P i j : ℝ) = f i (u j))
    (r : Fin m) (hrem_r : rem r = true)
    (hr_source : ∀ a : Fin m, rem a = true → contactReach P a r = true → sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
    let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
    let Z' : Submodule ℝ W := Z.comap W.subtype
    let uq : Fin m → (W ⧸ Z') := fun j =>
      if hj : j ∈ C then Submodule.Quotient.mk ⟨u j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ else 0
    let fq : Fin m → Module.Dual ℝ (W ⧸ Z') := fun i =>
      if hi : i ∈ C then
        Z'.liftQ ((f i).comp W.subtype) (fun y hy => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
          exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 i) hi))
      else 0
    let T := contactArray P
    let inC : Fin m → Bool := fun i => (!isIdMat (P i)) && sameSCC P r i
    (∀ i : Fin m, inC i = true ↔ i ∈ C) ∧
    (∀ i ∈ C, ∀ j ∈ C, fq i (uq j) = (T i j : ℝ)) ∧
    (∀ i ∈ C, fq i (uq i) = 1) ∧
    (∀ j ∈ C, uq j ≠ 0) ∧
    (∀ i ∈ C, fq i ≠ 0) ∧
    (∀ j j' : Fin m, colPropInC T inC j j' = true ↔
      inC j = true ∧ inC j' = true ∧ Submodule.span ℝ {uq j} = Submodule.span ℝ {uq j'}) ∧
    (∀ i i' : Fin m, rowPropInC T inC i i' = true ↔
      inC i = true ∧ inC i' = true ∧ LinearMap.ker (fq i) = LinearMap.ker (fq i')) := by
  dsimp only
  let C : Set (Fin m) := {i | sameSCC P r i = true}
  let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
  let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
  let Z' : Submodule ℝ W := Z.comap W.subtype
  let uq : Fin m → (W ⧸ Z') := fun j =>
    if hj : j ∈ C then Submodule.Quotient.mk ⟨u j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ else 0
  let fq : Fin m → Module.Dual ℝ (W ⧸ Z') := fun i =>
    if hi : i ∈ C then
      Z'.liftQ ((f i).comp W.subtype) (fun y hy => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 i) hi))
    else 0
  let T := contactArray P
  let inC : Fin m → Bool := fun i => (!isIdMat (P i)) && sameSCC P r i
  have hC_rem := (abstract_source_scc rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor hfu hQ_eq hT_eq
    r hrem_r hr_source).1
  have hinC_iff : ∀ i : Fin m, inC i = true ↔ i ∈ C := by
    intro i
    simp only [inC, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · exact fun h => h.2
    · intro hi
      exact ⟨hrem_nonid i (hC_rem i hi), hi⟩
  have hfq_uq : ∀ i ∈ C, ∀ j ∈ C, fq i (uq j) = (T i j : ℝ) := by
    intro i hi j hj
    simp only [fq, uq, dif_pos hi, dif_pos hj]
    change f i (u j) = (contactArray P i j : ℝ)
    exact (hT_eq i j (hC_rem i hi) (hC_rem j hj)).symm
  have hfq_one : ∀ i ∈ C, fq i (uq i) = 1 := by
    intro i hi
    simp only [fq, uq, dif_pos hi]
    change f i (u i) = 1
    exact hfu i (hC_rem i hi)
  have huq_ne : ∀ j ∈ C, uq j ≠ 0 := by
    intro j hj h0
    have h1 := hfq_one j hj
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hfq_ne : ∀ i ∈ C, fq i ≠ 0 := by
    intro i hi h0
    have h1 := hfq_one i hi
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hsep : ∀ q : W ⧸ Z', (∀ i ∈ C, fq i q = 0) → q = 0 := by
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨x.2, (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_⟩
      rw [LinearMap.mem_ker]
      have hqi := hq i hi
      simpa [fq, dif_pos hi] using hqi
  have hspan : Submodule.span ℝ {v | ∃ j ∈ C, v = uq j} = ⊤ := by
    rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rcases x with ⟨x, hxW⟩
      have hmem : ∀ y (hy : y ∈ W),
          (Submodule.Quotient.mk ⟨y, hy⟩ : W ⧸ Z') ∈ Submodule.span ℝ {v | ∃ j ∈ C, v = uq j} := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨j, hj, rfl⟩ := hv
          exact Submodule.subset_span ⟨j, hj, by simp [uq, hj]⟩
        | zero =>
          change (0 : W ⧸ Z') ∈ _
          exact Submodule.zero_mem _
        | add a b ha hb iha ihb =>
          have hadd : (Submodule.Quotient.mk ⟨a + b, W.add_mem ha hb⟩ : W ⧸ Z') =
              Submodule.Quotient.mk ⟨a, ha⟩ + Submodule.Quotient.mk ⟨b, hb⟩ := rfl
          rw [hadd]
          exact Submodule.add_mem _ iha ihb
        | smul c a ha iha =>
          have hsm : (Submodule.Quotient.mk ⟨c • a, W.smul_mem c ha⟩ : W ⧸ Z') =
              c • Submodule.Quotient.mk ⟨a, ha⟩ := rfl
          rw [hsm]
          exact Submodule.smul_mem _ c iha
      exact hmem x hxW
  have hcolProp_iff : ∀ j j' : Fin m, colPropInC T inC j j' = true ↔
      inC j = true ∧ inC j' = true ∧ Submodule.span ℝ {uq j} = Submodule.span ℝ {uq j'} := by
    intro j j'
    simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hj, hj'⟩, hprop⟩
      have hjC : j ∈ C := (hinC_iff j).mp hj
      have hj'C : j' ∈ C := (hinC_iff j').mp hj'
      have hjj : T j j = 1 := by
        apply Rat.cast_injective (α := ℝ)
        rw [← hfq_uq j hjC j hjC, hfq_one j hjC, Rat.cast_one]
      have hvec : uq j' = (T j j' : ℝ) • uq j := by
        rw [← sub_eq_zero]
        apply hsep
        intro i hiC
        have hi_in : inC i = true := (hinC_iff i).mpr hiC
        have heq := congrArg (Rat.cast : ℚ → ℝ) (hprop j i hj hi_in)
        rw [hjj, one_mul, Rat.cast_mul, ← hfq_uq i hiC j hjC, ← hfq_uq i hiC j' hj'C,
          ← hfq_uq j hjC j' hj'C] at heq
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero, ← hfq_uq j hjC j' hj'C]
        rw [mul_comm (fq j (uq j'))]
        exact heq
      have hc_ne : (T j j' : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hvec
        exact huq_ne j' hj'C hvec
      refine ⟨hj, hj', ?_⟩
      rw [hvec, Submodule.span_singleton_smul_eq hc_ne.isUnit]
    · rintro ⟨hj, hj', hsp⟩
      have hjC : j ∈ C := (hinC_iff j).mp hj
      have hj'C : j' ∈ C := (hinC_iff j').mp hj'
      refine ⟨⟨hj, hj'⟩, fun i₁ i₂ hi₁ hi₂ => ?_⟩
      have hi₁C : i₁ ∈ C := (hinC_iff i₁).mp hi₁
      have hi₂C : i₂ ∈ C := (hinC_iff i₂).mp hi₂
      have hmem : uq j' ∈ Submodule.span ℝ {uq j} := by
        rw [hsp]
        exact Submodule.subset_span (Set.mem_singleton _)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_mul, ← hfq_uq i₁ hi₁C j hjC, ← hfq_uq i₂ hi₂C j hjC,
        ← hfq_uq i₁ hi₁C j' hj'C, ← hfq_uq i₂ hi₂C j' hj'C, ← hc, map_smul, smul_eq_mul]
      ring
  have hrowProp_iff : ∀ i i' : Fin m, rowPropInC T inC i i' = true ↔
      inC i = true ∧ inC i' = true ∧ LinearMap.ker (fq i) = LinearMap.ker (fq i') := by
    intro i i'
    simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hi, hi'⟩, hprop⟩
      have hiC : i ∈ C := (hinC_iff i).mp hi
      have hi'C : i' ∈ C := (hinC_iff i').mp hi'
      have hii : T i i = 1 := by
        apply Rat.cast_injective (α := ℝ)
        rw [← hfq_uq i hiC i hiC, hfq_one i hiC, Rat.cast_one]
      have hfunc : fq i' = (T i' i : ℝ) • fq i := by
        refine LinearMap.ext fun q => ?_
        have hq : q ∈ Submodule.span ℝ {v | ∃ j ∈ C, v = uq j} :=
          hspan ▸ Submodule.mem_top
        induction hq using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨j, hjC, rfl⟩ := hv
          have hj_in : inC j = true := (hinC_iff j).mpr hjC
          have heq := congrArg (Rat.cast : ℚ → ℝ) (hprop i j hi hj_in)
          rw [hii, one_mul, Rat.cast_mul, ← hfq_uq i hiC j hjC, ← hfq_uq i' hi'C j hjC,
            ← hfq_uq i' hi'C i hiC] at heq
          simp only [LinearMap.smul_apply, smul_eq_mul, ← hfq_uq i' hi'C i hiC]
          linarith
        | zero => simp
        | add a b _ _ ha hb => simp [map_add, ha, hb]
        | smul c a _ ha => simp [map_smul, ha]
      have hc_ne : (T i' i : ℝ) ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hfunc
        exact hfq_ne i' hi'C hfunc
      refine ⟨hi, hi', ?_⟩
      rw [hfunc, LinearMap.ker_smul _ _ hc_ne]
    · rintro ⟨hi, hi', hker⟩
      have hiC : i ∈ C := (hinC_iff i).mp hi
      have hi'C : i' ∈ C := (hinC_iff i').mp hi'
      refine ⟨⟨hi, hi'⟩, fun j₁ j₂ hj₁ hj₂ => ?_⟩
      have hj₁C : j₁ ∈ C := (hinC_iff j₁).mp hj₁
      have hj₂C : j₂ ∈ C := (hinC_iff j₂).mp hj₂
      have hfi_u : fq i (uq i) ≠ 0 := by rw [hfq_one i hiC]; exact one_ne_zero
      let c : ℝ := fq i' (uq i) / fq i (uq i)
      have hfunc : fq i' = c • fq i := by
        refine LinearMap.ext fun q => ?_
        have hsub : q - (fq i q / fq i (uq i)) • uq i ∈ LinearMap.ker (fq i) := by
          simp [LinearMap.mem_ker, div_mul_cancel₀ _ hfi_u]
        rw [hker, LinearMap.mem_ker] at hsub
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hsub
        simp only [LinearMap.smul_apply, smul_eq_mul, c]
        rw [hsub]
        ring
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_mul, ← hfq_uq i hiC j₁ hj₁C, ← hfq_uq i hiC j₂ hj₂C,
        ← hfq_uq i' hi'C j₁ hj₁C, ← hfq_uq i' hi'C j₂ hj₂C, hfunc, LinearMap.smul_apply,
        smul_eq_mul]
      ring
  exact ⟨hinC_iff, hfq_uq, hfq_one, huq_ne, hfq_ne, hcolProp_iff, hrowProp_iff⟩

lemma propInC_matches_subquotient {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (r : Fin m) (hr_nonid : isIdMat (P r) = false)
    (hr_source : ∀ a : Fin m, isIdMat (P a) = false → contactReach P a r = true →
      sameSCC P a r = true) :
    let T := contactArray P
    let inC : Fin m → Bool := fun i => (!isIdMat (P i)) && sameSCC P r i
    Equivalence (fun i i' : {i : Fin m // inC i = true} => rowPropInC T inC i.1 i'.1 = true) ∧
    Equivalence (fun j j' : {j : Fin m // inC j = true} => colPropInC T inC j.1 j'.1 = true) ∧
    (∀ i i', inC i = true → inC i' = true → rowPropInC T inC i i' = true →
      ∀ j, inC j = true → (T i j = 0 ↔ T i' j = 0)) ∧
    (∀ j j', inC j = true → inC j' = true → colPropInC T inC j j' = true →
      ∀ i, inC i = true → (T i j = 0 ↔ T i j' = 0)) := by
  have hcor : ∀ i : Fin m, isIdMat (P i) = false → IsCorankOneProj (ratMatToEnd (P i)) := by
    intro i hi
    rcases hvalid.2 i with h1 | hc
    · exfalso; exact Bool.false_ne_true (hi.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
    · exact hc
  obtain ⟨hinC_iff, hfq_uq, _, _, _, hcolProp_iff, hrowProp_iff⟩ := abstract_propInC_iff (P := P)
    (fun i => !isIdMat (P i)) (fun i => ratMatToEnd (P i))
    (fun i => ratVecToReal (pivotCol (P i))) (fun i => ratFuncToDual (pivotRow (P i)))
    (fun i hi => by simpa using hi)
    (fun a b _ hab => by simp only [contactArc, Bool.and_eq_true] at hab; exact hab.1.2)
    (fun i hi => (isIdMat_eq_true_iff (P i)).mp (by simpa using hi))
    (fun i hi => hcor i (by simpa using hi))
    (fun i hi => by
      have hsum := (corankOne_trace_one_and_pivot (hcor i (by simpa using hi))).2.2.2
      rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one])
    (fun i hi hne => ratMatToEnd_eq_rankOneProj (hcor i (by simpa using hi)) hne)
    (fun i j _ _ => by rw [ratFuncToDual_ratVecToReal]; rfl)
    r (by simp [hr_nonid])
    (fun a ha hreach => hr_source a (by simpa using ha) hreach)
  dsimp only
  let C : Set (Fin m) := {i | sameSCC P r i = true}
  let W : Submodule ℝ (Fin d → ℝ) :=
    Submodule.span ℝ {v | ∃ l ∈ C, v = ratVecToReal (pivotCol (P l))}
  let Z : Submodule ℝ (Fin d → ℝ) :=
    W ⊓ ⨅ l ∈ C, LinearMap.ker (ratFuncToDual (pivotRow (P l)))
  let Z' : Submodule ℝ W := Z.comap W.subtype
  let uq : Fin m → (W ⧸ Z') := fun k =>
    if hk : k ∈ C then Submodule.Quotient.mk (⟨ratVecToReal (pivotCol (P k)),
      Submodule.subset_span ⟨k, hk, rfl⟩⟩ : W) else 0
  let fq : Fin m → Module.Dual ℝ (W ⧸ Z') := fun k =>
    if hk : k ∈ C then Z'.liftQ ((ratFuncToDual (pivotRow (P k))).comp W.subtype) (fun y hy => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 k) hk))
    else 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => (hrowProp_iff i.1 i.1).mpr ⟨i.2, i.2, rfl⟩,
      fun {i i'} h => ?_, fun {i₁ i₂ i₃} h12 h23 => ?_⟩
    · rw [hrowProp_iff] at h ⊢
      exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · rw [hrowProp_iff] at h12 h23 ⊢
      exact ⟨h12.1, h23.2.1, h12.2.2.trans h23.2.2⟩
  · refine ⟨fun j => (hcolProp_iff j.1 j.1).mpr ⟨j.2, j.2, rfl⟩,
      fun {j j'} h => ?_, fun {j₁ j₂ j₃} h12 h23 => ?_⟩
    · rw [hcolProp_iff] at h ⊢
      exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · rw [hcolProp_iff] at h12 h23 ⊢
      exact ⟨h12.1, h23.2.1, h12.2.2.trans h23.2.2⟩
  · intro i i' hi hi' hprop j hj
    have hker : LinearMap.ker (fq i) = LinearMap.ker (fq i') := ((hrowProp_iff i i').mp hprop).2.2
    have h0_iff : ∀ k, k ∈ C → (contactArray P k j = 0 ↔ fq k (uq j) = 0) := by
      intro k hk
      rw [← Rat.cast_eq_zero (α := ℝ), ← hfq_uq k hk j ((hinC_iff j).mp hj)]
    rw [h0_iff i ((hinC_iff i).mp hi), h0_iff i' ((hinC_iff i').mp hi')]
    rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker]
  · intro j j' hj hj' hprop i hi
    have hsp : Submodule.span ℝ {uq j} = Submodule.span ℝ {uq j'} :=
      ((hcolProp_iff j j').mp hprop).2.2
    have hmem : uq j' ∈ Submodule.span ℝ {uq j} := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hmem' : uq j ∈ Submodule.span ℝ {uq j'} := by
      rw [← hsp]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hmem
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hmem'
    have hcast_eq : ∀ k, k ∈ C → (contactArray P i k : ℝ) = fq i (uq k) :=
      fun k hk => (hfq_uq i ((hinC_iff i).mp hi) k hk).symm
    constructor
    · intro h0
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_zero, hcast_eq j' ((hinC_iff j').mp hj'), ← hc₁, map_smul, smul_eq_mul,
        ← hcast_eq j ((hinC_iff j).mp hj), h0, Rat.cast_zero, mul_zero]
    · intro h0
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_zero, hcast_eq j ((hinC_iff j).mp hj), ← hc₂, map_smul, smul_eq_mul,
        ← hcast_eq j' ((hinC_iff j').mp hj'), h0, Rat.cast_zero, mul_zero]

private lemma dualEnd_rankOneProj' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0) :
    dualEnd (rankOneProj u f hfu) =
      rankOneProj f (Module.Dual.eval ℝ V u) (by simpa using hfu) := by
  ext g x
  simp only [dualEnd_apply, rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
    Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  ring

private lemma ker_eq_ker_smul' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : Module.Dual ℝ V} (hf : f ≠ 0)
    (hker : LinearMap.ker f = LinearMap.ker g) :
    ∃ c : ℝ, c ≠ 0 ∧ g = c • f := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf (LinearMap.ext h)
  refine ⟨g x₀ / f x₀, div_ne_zero (fun h0 => hx₀ ?_) hx₀, ?_⟩
  · rw [← LinearMap.mem_ker, hker, LinearMap.mem_ker]; exact h0
  · ext y
    have hy0 : f (f x₀ • y - f y • x₀) = 0 := by
      simp [map_sub, map_smul, smul_eq_mul, mul_comm]
    have hy1 : g (f x₀ • y - f y • x₀) = 0 := by
      rw [← LinearMap.mem_ker, ← hker, LinearMap.mem_ker]; exact hy0
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply] at hy1 ⊢
    field_simp [hx₀]; linarith

private lemma span_smul_singleton_eq' {W : Type*} [AddCommGroup W] [Module ℝ W]
    {c : ℝ} (hc : c ≠ 0) (v : W) :
    Submodule.span ℝ ({c • v} : Set W) = Submodule.span ℝ ({v} : Set W) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
  · rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hmem : c⁻¹ • (c • v) ∈ Submodule.span ℝ ({c • v} : Set W) :=
      Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton _))
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

private lemma span_eval_ker_eq' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v : V} (hu : u ≠ 0)
    (hspan : Submodule.span ℝ {u} = Submodule.span ℝ {v}) :
    LinearMap.ker (Module.Dual.eval ℝ V u) = LinearMap.ker (Module.Dual.eval ℝ V v) := by
  have hu_mem : u ∈ Submodule.span ℝ {v} := by
    rw [← hspan]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
  have hc0 : c ≠ 0 := fun h0 => hu (by rw [← hc, h0, zero_smul])
  ext g
  simp only [LinearMap.mem_ker, Module.Dual.eval_apply, ← hc, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hc0, fun h => by rw [h, mul_zero]⟩

private lemma corankOne_eq_rankOneProj' {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Module.End ℝ V} (hP : IsCorankOneProj P)
    {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    (hker : LinearMap.ker P = Submodule.span ℝ {u})
    (hrange : LinearMap.range P = LinearMap.ker f) :
    P = rankOneProj u f hfu := by
  ext x
  have hPx_mem : P x ∈ LinearMap.ker f := by
    rw [← hrange]
    exact ⟨x, rfl⟩
  have hfx_P : f (P x) = 0 := LinearMap.mem_ker.mp hPx_mem
  have hdiff_ker : x - P x ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker, map_sub]
    have hPP : P (P x) = P x := by
      have hm : (P * P) x = P x := by rw [hP.1]
      exact hm
    rw [hPP, sub_self]
  rw [hker] at hdiff_ker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff_ker
  have hc_eq : c = f x / f u := by
    have hfdiff : f (c • u) = f (x - P x) := by rw [hc]
    rw [map_smul, smul_eq_mul, map_sub, hfx_P, sub_zero] at hfdiff
    exact (eq_div_iff hfu).mpr hfdiff
  have hPx : P x = x - (f x / f u) • u := by
    rw [← hc_eq, hc]
    abel
  rw [hPx, rankOneProj_apply]

private lemma evalWord_preserve_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.Dual ℝ V) {l : List (Module.End ℝ V)}
    (hl : ∀ R ∈ l, ∀ v : V, f (R v) = f v) (v : V) :
    f (evalWord l v) = f v := by
  induction l generalizing v with
  | nil => simp [evalWord]
  | cons R l ih =>
    rw [evalWord_cons, Module.End.mul_apply,
      ih (fun S hS => hl S (List.mem_cons_of_mem _ hS)),
      hl R List.mem_cons_self]

private lemma linRank_step_rankOneProj_drop {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    {l : List (Module.End ℝ V)}
    (hl : ∀ R ∈ l, ∀ v : V, f (R v) = f v) :
    linRank (evalWord (rankOneProj u f hfu :: l)) + 1 = linRank (evalWord l) := by
  classical
  let Q := rankOneProj u f hfu
  let M := evalWord l
  have hMf : ∀ v : V, f (M v) = f v := fun v => evalWord_preserve_dual f hl v
  have hrange_sup : LinearMap.range M =
      LinearMap.range (M * Q) ⊔ Submodule.span ℝ {M u} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = Q v + (f v / f u) • u := by
        simp only [Q, rankOneProj_apply]
        abel
      rw [hv, map_add, map_smul]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
        (Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))))
    · refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨v, rfl⟩
        exact ⟨Q v, rfl⟩
      · rintro _ rfl
        exact ⟨u, rfl⟩
  have hdisj : LinearMap.range (M * Q) ⊓ Submodule.span ℝ {M u} = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨v, rfl⟩, hw_sp⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_sp
    have hf_lhs : f ((M * Q) v) = 0 := by
      rw [Module.End.mul_apply, hMf (Q v)]
      simp [Q, rankOneProj_apply, div_mul_cancel₀ _ hfu]
    have hfu_M : f (M u) = f u := hMf u
    have hc0 : c = 0 := by
      have hc' : c * f u = 0 := by
        rw [← hfu_M, ← smul_eq_mul, ← map_smul, hc]
        exact hf_lhs
      exact (mul_eq_zero.mp hc').resolve_right hfu
    rw [← hc, hc0, zero_smul, Submodule.mem_bot]
  have hMu_ne : M u ≠ 0 := fun h0 => hfu (by rw [← hMf u, h0, map_zero])
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (M * Q)) (Submodule.span ℝ {M u})
  rw [← hrange_sup, hdisj, finrank_bot, add_zero, finrank_span_singleton hMu_ne] at hdim
  have hdim' : linRank (M * Q) + 1 = linRank M := hdim.symm
  change linRank (evalWord (Q :: l)) + 1 = linRank (evalWord l)
  rw [evalWord_cons]
  exact hdim'

private lemma find_rep_props {m : ℕ} (R : Fin m → Fin m → Bool) (inC : Fin m → Bool)
    (hsub : ∀ a b : Fin m, R a b = true → inC a = true ∧ inC b = true)
    (heqv : Equivalence (fun a b : {k : Fin m // inC k = true} => R a.1 b.1 = true)) :
    (∀ a b : Fin m, R a b = true →
      ((List.finRange m).find? (R a)).getD a = ((List.finRange m).find? (R b)).getD b) ∧
    (∀ a : Fin m, inC a = true →
      let rep := ((List.finRange m).find? (R a)).getD a
      inC rep = true ∧ R a rep = true ∧ ((List.finRange m).find? (R rep)).getD rep = rep) := by
  have hfun : ∀ a b : Fin m, R a b = true →
      ((List.finRange m).find? (R a)).getD a = ((List.finRange m).find? (R b)).getD b := by
    intro a b hab
    obtain ⟨ha, hb⟩ := hsub a b hab
    have hab' : R (⟨a, ha⟩ : {k : Fin m // inC k = true}).1
        (⟨b, hb⟩ : {k : Fin m // inC k = true}).1 = true := hab
    have hR_eq : R a = R b := by
      ext x
      rw [Bool.eq_iff_iff]
      constructor
      · intro hax
        have hx := (hsub a x hax).2
        have hax' : R (⟨a, ha⟩ : {k : Fin m // inC k = true}).1
            (⟨x, hx⟩ : {k : Fin m // inC k = true}).1 = true := hax
        exact heqv.trans (heqv.symm hab') hax'
      · intro hbx
        have hx := (hsub b x hbx).2
        have hbx' : R (⟨b, hb⟩ : {k : Fin m // inC k = true}).1
            (⟨x, hx⟩ : {k : Fin m // inC k = true}).1 = true := hbx
        exact heqv.trans hab' hbx'
    have hsome : ((List.finRange m).find? (R b)).isSome := by
      rw [List.find?_isSome]
      exact ⟨b, List.mem_finRange b, heqv.refl ⟨b, hb⟩⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    rw [hR_eq, hc]
    rfl
  refine ⟨hfun, fun a ha => ?_⟩
  have hsome : ((List.finRange m).find? (R a)).isSome := by
    rw [List.find?_isSome]
    exact ⟨a, List.mem_finRange a, heqv.refl ⟨a, ha⟩⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  have hac : R a c = true := List.find?_some hc
  have hrep_eq : ((List.finRange m).find? (R a)).getD a = c := by rw [hc]; rfl
  rw [hrep_eq]
  exact ⟨(hsub a c hac).2, hac, (hfun a c hac).symm.trans hrep_eq⟩

private lemma subquotientEnd_evalWord {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W Z : Submodule ℝ V} (hZW : Z ≤ W)
    (Q : Fin m → Module.End ℝ V)
    (hW : ∀ i : Fin m, ∀ x ∈ W, Q i x ∈ W)
    (hZ : ∀ i : Fin m, ∀ x ∈ Z, Q i x ∈ Z)
    (l : List (Fin m)) :
    ∃ (hlW : ∀ x ∈ W, evalWord (l.map Q) x ∈ W)
      (hlZ : ∀ x ∈ Z, evalWord (l.map Q) x ∈ Z),
      evalWord (l.map fun i => subquotientEnd hZW (Q i) (hZ i) (hW i)) =
        subquotientEnd hZW (evalWord (l.map Q)) hlZ hlW := by
  induction l with
  | nil =>
    refine ⟨fun x hx => hx, fun x hx => hx, ?_⟩
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [List.map_nil, evalWord_nil, Module.End.one_apply, subquotientEnd_mk]
      rfl
  | cons a l ih =>
    obtain ⟨hlW, hlZ, heq⟩ := ih
    refine ⟨fun x hx => hlW _ (hW a x hx), fun x hx => hlZ _ (hZ a x hx), ?_⟩
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [List.map_cons, evalWord_cons, Module.End.mul_apply, heq, subquotientEnd_mk]
      rfl

private lemma buildSparsePrimalWord_optimal {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    (T : Fin m → Fin m → ℚ)
    (colRep rowRep : Fin m → Fin m)
    (isCol isRow inC : Fin m → Bool)
    (Q_map : Fin m → Module.End ℝ V)
    (u_vec : Fin m → V)
    (f_dual : Fin m → Module.Dual ℝ V)
    (hu_ne : ∀ j : Fin m, isCol j = true → u_vec j ≠ 0)
    (hf_ne : ∀ i : Fin m, isRow i = true → f_dual i ≠ 0)
    (hker_dist : ∀ j₁ j₂ : Fin m, isCol j₁ = true → isCol j₂ = true →
      Submodule.span ℝ {u_vec j₁} = Submodule.span ℝ {u_vec j₂} → j₁ = j₂)
    (himg_dist : ∀ i₁ i₂ : Fin m, isRow i₁ = true → isRow i₂ = true →
      LinearMap.ker (f_dual i₁) = LinearMap.ker (f_dual i₂) → i₁ = i₂)
    (hocc_ker : ∀ L : Submodule ℝ V, OccurringKernelLine G L ↔
      ∃ j : Fin m, isCol j = true ∧ Submodule.span ℝ {u_vec j} = L)
    (hocc_img : ∀ H : Submodule ℝ V, OccurringImageHyperplane G H ↔
      ∃ i : Fin m, isRow i = true ∧ LinearMap.ker (f_dual i) = H)
    (hT_nz : ∀ i j : Fin m, isRow i = true → isCol j = true →
      (f_dual i (u_vec j) ≠ 0 ↔ T i j ≠ 0))
    (hker_sparse : ∀ j : Fin m, isCol j = true →
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length ≤ 2)
    (hQ_inC : ∀ k : Fin m, inC k = true → Q_map k ∈ G ∧
      ∃ j i : Fin m, isCol j = true ∧ isRow i = true ∧ colRep k = j ∧ rowRep k = i ∧
      ∃ hne : f_dual i (u_vec j) ≠ 0, Q_map k = rankOneProj (u_vec j) (f_dual i) hne)
    (hG_sup : ∀ P ∈ G, IsCorankOneProj P → ∃ k : Fin m, inC k = true ∧ Q_map k = P) :
    let w := buildSparsePrimalWord T colRep rowRep isCol isRow inC
    (∀ k ∈ w, inC k = true) ∧
    w.length + minRank G = Module.finrank ℝ V ∧
    linRank (evalWord (w.map Q_map)) = minRank G := by
  classical
  let TG : TransverseGraph V :=
    { KerIdx := {j : Fin m // isCol j = true}
      ImgIdx := {i : Fin m // isRow i = true}
      kerVec := fun j => u_vec j.1
      imgFunc := fun i => f_dual i.1
      kerVec_ne_zero := fun j => hu_ne j.1 j.2
      imgFunc_ne_zero := fun i => hf_ne i.1 i.2
      ker_distinct := fun j₁ j₂ h => Subtype.ext (hker_dist j₁.1 j₂.1 j₁.2 j₂.2 h)
      img_distinct := fun i₁ i₂ h => Subtype.ext (himg_dist i₁.1 i₂.1 i₁.2 i₂.2 h) }
  have hTG : IsTransverseGraphOf TG G := by
    constructor
    · intro L
      rw [hocc_ker]
      exact ⟨fun ⟨j, hj, hL⟩ => ⟨⟨j, hj⟩, hL⟩, fun ⟨j, hL⟩ => ⟨j.1, j.2, hL⟩⟩
    · intro H
      rw [hocc_img]
      exact ⟨fun ⟨i, hi, hH⟩ => ⟨⟨i, hi⟩, hH⟩, fun ⟨i, hH⟩ => ⟨i.1, i.2, hH⟩⟩
  have hTG_adj : ∀ (j : TG.KerIdx) (i : TG.ImgIdx), TG.Adj j i ↔ T i.1 j.1 ≠ 0 :=
    fun j i => hT_nz i.1 j.1 i.2 j.2
  have hkerDeg_eq : ∀ j : TG.KerIdx,
      ((List.finRange m).filter fun i => isRow i && decide (T i j.1 ≠ 0)).length = TG.kerDeg j := by
    intro j
    unfold TransverseGraph.kerDeg
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    refine Finset.card_bij (fun i hi => ⟨i, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true] at hi
        exact hi.1⟩) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hTG_adj j ⟨i, hi.1⟩).mpr hi.2⟩
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · rintro ⟨i, hi_row⟩ hi
      rw [Finset.mem_filter] at hi
      have hTij : T i j.1 ≠ 0 := (hTG_adj j ⟨i, hi_row⟩).mp hi.2
      refine ⟨i, ?_, rfl⟩
      simp [hi_row, hTij]
  have hdeg : ∀ j : TG.KerIdx, TG.kerDeg j ≤ 2 := fun j => by
    rw [← hkerDeg_eq j]
    exact hker_sparse j.1 j.2
  have hsup_iff : ∀ (j : TG.KerIdx) (i : TG.ImgIdx),
      IsSuppliedPair G j i ↔ ∃ k : Fin m, inC k = true ∧ colRep k = j.1 ∧ rowRep k = i.1 := by
    intro j i
    constructor
    · rintro ⟨P, hPG, hPproj, hPker, hPrange⟩
      obtain ⟨k, hk_inC, rfl⟩ := hG_sup P hPG hPproj
      obtain ⟨_, j', i', hj', hi', hcol_k, hrow_k, hne', hQeq⟩ := hQ_inC k hk_inC
      have hj_eq : j' = j.1 := by
        apply hker_dist j' j.1 hj' j.2
        rw [← rankOneProj_ker (u_vec j') (f_dual i') hne', ← hQeq]
        exact hPker
      have hi_eq : i' = i.1 := by
        apply himg_dist i' i.1 hi' i.2
        rw [← rankOneProj_range (u_vec j') (f_dual i') hne', ← hQeq]
        exact hPrange
      exact ⟨k, hk_inC, hcol_k.trans hj_eq, hrow_k.trans hi_eq⟩
    · rintro ⟨k, hk_inC, hcol_k, hrow_k⟩
      obtain ⟨hQG, j', i', hj', hi', hcol_k', hrow_k', hne', hQeq⟩ := hQ_inC k hk_inC
      have hj_eq : j' = j.1 := hcol_k'.symm.trans hcol_k
      have hi_eq : i' = i.1 := hrow_k'.symm.trans hrow_k
      subst hj_eq hi_eq
      refine ⟨Q_map k, hQG, ?_, ?_, ?_⟩
      · rw [hQeq]; exact rankOneProj_isCorankOneProj _ _ _
      · rw [hQeq, rankOneProj_ker]
      · rw [hQeq, rankOneProj_range]
  have hrowAdj_iff : ∀ (x y : TG.ImgIdx),
      RowDigraphAdj (T := TG) G x y ↔ rowDigraphAdj T colRep rowRep isCol isRow inC x.1 y.1 = true := by
    intro x y
    unfold RowDigraphAdj rowDigraphAdj
    simp only [x.2, y.2, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_finRange, true_and, List.find?_isSome, suppliedWitness]
    constructor
    · rintro ⟨hxy, j, hj2, hjx, hjy, hsup⟩
      refine ⟨fun h => hxy (Subtype.ext h), j.1, ⟨⟨⟨⟨j.2, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · rw [hkerDeg_eq j]; exact hj2
      · exact (hTG_adj j x).mp hjx
      · exact (hTG_adj j y).mp hjy
      · obtain ⟨k, hk_inC, hk_col, hk_row⟩ := (hsup_iff j y).mp hsup
        exact ⟨k, by simp [hk_inC, hk_col, hk_row]⟩
    · rintro ⟨hxy, j, ⟨⟨⟨⟨hj_col, hker2⟩, hTx⟩, hTy⟩, ⟨k, hk_spec⟩⟩⟩
      refine ⟨fun h => hxy (congrArg Subtype.val h), ⟨j, hj_col⟩, ?_, ?_, ?_, ?_⟩
      · rw [← hkerDeg_eq ⟨j, hj_col⟩]; exact hker2
      · exact (hTG_adj ⟨j, hj_col⟩ x).mpr hTx
      · exact (hTG_adj ⟨j, hj_col⟩ y).mpr hTy
      · exact (hsup_iff ⟨j, hj_col⟩ y).mpr ⟨k, hk_spec.1, hk_spec.2.1, hk_spec.2.2⟩
  obtain ⟨⟨j_any⟩, ⟨i_any⟩, _⟩ := transverse_connected hG hirr hdim hTG
  have : Nonempty TG.ImgIdx := ⟨i_any⟩
  have ⟨hdeg1, hscc⟩ := degree_one_supplied_and_rowDigraph_scc hG hfin hirr hdim hTG hdeg
  let kerDeg : Fin m → ℕ := fun j =>
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
  have hfb_ex : ((List.finRange m).find? fun i => isRow i).isSome := by
    rw [List.find?_isSome]
    exact ⟨i_any.1, List.mem_finRange i_any.1, i_any.2⟩
  obtain ⟨fb, hfb_eq⟩ := Option.isSome_iff_exists.mp hfb_ex
  have hfb_row : isRow fb = true := List.find?_some hfb_eq
  have hroot_branch : ∃ (r : Fin m) (rootWit? : Option (Fin m)) (j₀? : Option (Fin m)),
      isRow r = true ∧
      (buildSparsePrimalWord T colRep rowRep isCol isRow inC =
        let dist := rowDist adj r
        let stepLetter (y : Fin m) : Fin m :=
          match (List.finRange m).find? fun p =>
              isRow p && adj p y && decide (dist p + 1 = dist y) with
          | none => y
          | some p =>
            match (List.finRange m).find? fun j =>
                isCol j && decide (kerDeg j = 2) &&
                decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
                (suppliedWitness colRep rowRep inC j y).isSome with
            | none => y
            | some j => (suppliedWitness colRep rowRep inC j y).getD y
        let nonRootRows := (List.finRange m).filter fun y => isRow y && decide (y ≠ r)
        let sortedRows := nonRootRows.insertionSort fun a b =>
          dist b < dist a || (dist a = dist b && a.1 ≤ b.1)
        sortedRows.map stepLetter ++ rootWit?.toList) ∧
      (∀ k ∈ rootWit?.toList, inC k = true) ∧
      linRank (evalWord (rootWit?.toList.map Q_map)) + rootWit?.toList.length =
        Module.finrank ℝ V ∧
      (∀ y : Fin m, isRow y = true → y ≠ r → ∀ R ∈ rootWit?.toList.map Q_map,
        ∀ v : V, f_dual y (R v) = f_dual y v) ∧
      (rootWit? = none → ∀ j : TG.KerIdx, TG.kerDeg j = 2) := by
    cases hdeg1_find : (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1) with
    | none =>
      refine ⟨fb, none, none, hfb_row, ?_, fun _ h => by simp at h, ?_, ?_, ?_⟩
      · unfold buildSparsePrimalWord
        dsimp only
        rw [hfb_eq]
        dsimp only
        have hdeg1_find' : (List.finRange m).find? (fun j => isCol j && decide
            (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 1)) =
            none := hdeg1_find
        rw [hdeg1_find']
      · simp [linRank_one]
      · intro _ _ _ _ h; simp at h
      · intro _ j
        have hne1 : TG.kerDeg j ≠ 1 := by
          intro h1
          have h1' : kerDeg j.1 = 1 := by rw [← hkerDeg_eq j] at h1; exact h1
          have hex : ((List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)).isSome := by
            rw [List.find?_isSome]
            exact ⟨j.1, List.mem_finRange j.1, by simp [j.2, h1']⟩
          rw [hdeg1_find] at hex
          simp at hex
        have hpos : 1 ≤ TG.kerDeg j := by
          obtain ⟨P, hPG, hPproj, hPker⟩ := (hTG.1 (Submodule.span ℝ {TG.kerVec j})).mpr ⟨j, rfl⟩
          obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
          have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
          have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
          obtain ⟨i, hi⟩ := (hTG.2 (LinearMap.range P)).mp ⟨P, hPG, hPproj, rfl⟩
          have hadj : TG.Adj j i := by
            intro h0
            have hmem : TG.kerVec j ∈ LinearMap.ker (TG.imgFunc i) := LinearMap.mem_ker.mpr h0
            rw [hi, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
            have hu_mem : u₁ ∈ Submodule.span ℝ {TG.kerVec j} := by
              rw [← hPker, hP', rankOneProj_ker]
              exact Submodule.subset_span (Set.mem_singleton u₁)
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
            exact hne (by rw [← hc, map_smul, hmem, smul_zero])
          exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        have hle2 := hdeg j
        omega
    | some j₀ =>
      have hj₀_spec := List.find?_some hdeg1_find
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj₀_spec
      rcases hj₀_spec with ⟨hj₀_col, hker1⟩
      have hr_ex : ((List.finRange m).filter fun i => isRow i && decide (T i j₀ ≠ 0)).length = 1 :=
        hker1
      have hne_nil : ((List.finRange m).filter fun i => isRow i && decide (T i j₀ ≠ 0)) ≠ [] := by
        intro hnil; rw [hnil, List.length_nil] at hr_ex; exact zero_ne_one hr_ex
      obtain ⟨r₀, hr₀_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have hr_find_some : ((List.finRange m).find? fun i => isRow i && decide (T i j₀ ≠ 0)).isSome := by
        rw [List.find?_isSome]
        simp only [List.mem_filter] at hr₀_mem
        exact ⟨r₀, hr₀_mem.1, hr₀_mem.2⟩
      obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp hr_find_some
      have hr_spec := List.find?_some hr_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_spec
      rcases hr_spec with ⟨hr_row, hTrj₀⟩
      have hTG1 : TG.kerDeg ⟨j₀, hj₀_col⟩ = 1 := by
        rw [← hkerDeg_eq ⟨j₀, hj₀_col⟩]; exact hker1
      have hsup_j₀r : IsSuppliedPair (T := TG) G ⟨j₀, hj₀_col⟩ ⟨r, hr_row⟩ :=
        hdeg1 ⟨j₀, hj₀_col⟩ hTG1 ⟨r, hr_row⟩ ((hTG_adj ⟨j₀, hj₀_col⟩ ⟨r, hr_row⟩).mpr hTrj₀)
      obtain ⟨k₀_wit, hk₀_inC, hk₀_col, hk₀_row⟩ := (hsup_iff ⟨j₀, hj₀_col⟩ ⟨r, hr_row⟩).mp hsup_j₀r
      have hwit_some : (suppliedWitness colRep rowRep inC j₀ r).isSome := by
        unfold suppliedWitness
        rw [List.find?_isSome]
        exact ⟨k₀_wit, List.mem_finRange k₀_wit, by simp [hk₀_inC, hk₀_col, hk₀_row]⟩
      obtain ⟨k₀, hk₀_eq⟩ := Option.isSome_iff_exists.mp hwit_some
      have hk₀_spec : inC k₀ = true ∧ colRep k₀ = j₀ ∧ rowRep k₀ = r := by
        have hs := List.find?_some hk₀_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨hs.1, hs.2.1, hs.2.2⟩
      obtain ⟨hk₀_G, j', i', hj', hi', hcol_k₀, hrow_k₀, hne_k₀, hQk₀_eq⟩ :=
        hQ_inC k₀ hk₀_spec.1
      have hj'_e : j' = j₀ := hcol_k₀.symm.trans hk₀_spec.2.1
      have hi'_e : i' = r := hrow_k₀.symm.trans hk₀_spec.2.2
      have hne_k₀' : f_dual r (u_vec j₀) ≠ 0 := by rw [← hj'_e, ← hi'_e]; exact hne_k₀
      have hQk₀_eq' : Q_map k₀ = rankOneProj (u_vec j₀) (f_dual r) hne_k₀' := by
        rw [hQk₀_eq]; ext v; simp [rankOneProj_apply, hj'_e, hi'_e]
      refine ⟨r, some k₀, some j₀, hr_row, ?_, ?_, ?_, ?_, fun h => by cases h⟩
      · unfold buildSparsePrimalWord
        dsimp only
        rw [hfb_eq]
        dsimp only
        have hdeg1_find' : (List.finRange m).find? (fun j => isCol j && decide
            (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 1)) =
            some j₀ := hdeg1_find
        rw [hdeg1_find']
        dsimp only
        simp only [hr_eq, hk₀_eq]
        rfl
      · intro k hk
        simp only [Option.toList_some, List.mem_singleton] at hk
        subst hk
        exact hk₀_spec.1
      · simp only [Option.toList_some, List.map_cons, List.map_nil, evalWord_singleton,
          List.length_cons, List.length_nil, Nat.zero_add]
        have hPproj : IsCorankOneProj (Q_map k₀) := by
          rw [hQk₀_eq']; exact rankOneProj_isCorankOneProj _ _ _
        have hrn := LinearMap.finrank_range_add_finrank_ker (Q_map k₀)
        change linRank (Q_map k₀) + Module.finrank ℝ (LinearMap.ker (Q_map k₀)) =
          Module.finrank ℝ V at hrn
        rw [hPproj.2] at hrn
        exact hrn
      · intro y hy_row hy_ne R hR v
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hR
        subst hR
        have hTyj₀ : T y j₀ = 0 := by
          by_contra hnz
          have hpair : ({⟨r, hr_row⟩, ⟨y, hy_row⟩} : Finset TG.ImgIdx) ⊆
              Finset.univ.filter fun i => TG.Adj ⟨j₀, hj₀_col⟩ i := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hz with rfl | rfl
            · exact (hTG_adj ⟨j₀, hj₀_col⟩ ⟨r, hr_row⟩).mpr hTrj₀
            · exact (hTG_adj ⟨j₀, hj₀_col⟩ ⟨y, hy_row⟩).mpr hnz
          have hcard2 : ({⟨r, hr_row⟩, ⟨y, hy_row⟩} : Finset TG.ImgIdx).card = 2 := by
            rw [Finset.card_pair]
            intro h
            exact hy_ne (congrArg Subtype.val h).symm
          have hle := Finset.card_le_card hpair
          rw [hcard2] at hle
          change 2 ≤ TG.kerDeg ⟨j₀, hj₀_col⟩ at hle
          rw [hTG1] at hle
          omega
        have hf0 : f_dual y (u_vec j₀) = 0 := by
          by_contra hnz
          exact (hT_nz y j₀ hy_row hj₀_col).mp hnz hTyj₀
        rw [hQk₀_eq', rankOneProj_apply, map_sub, map_smul, hf0, smul_zero, sub_zero]
  obtain ⟨r, rootWit?, j₀?, hr_row, hword_eq, hroot_inC, hroot_rank, hroot_pres, hroot_deg2⟩ :=
    hroot_branch
  let dist := rowDist adj r
  let stepLetter (y : Fin m) : Fin m :=
    match (List.finRange m).find? fun p =>
        isRow p && adj p y && decide (dist p + 1 = dist y) with
    | none => y
    | some p =>
      match (List.finRange m).find? fun j =>
          isCol j && decide (kerDeg j = 2) &&
          decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
          (suppliedWitness colRep rowRep inC j y).isSome with
      | none => y
      | some j => (suppliedWitness colRep rowRep inC j y).getD y
  let nonRootRows := (List.finRange m).filter fun y => isRow y && decide (y ≠ r)
  let sortedRows := nonRootRows.insertionSort fun a b =>
    dist b < dist a || (dist a = dist b && a.1 ≤ b.1)
  have hreach_adj : ∀ y : Fin m, isRow y = true →
      DiReach (fun a b => adj a b = true) r y := by
    intro y hy_row
    have hdi' : ∀ b : TG.ImgIdx, DiReach (RowDigraphAdj (T := TG) G) ⟨r, hr_row⟩ b →
        DiReach (fun a c => adj a c = true) r b.1 := by
      intro b hdb
      induction hdb with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a c _ hac ih =>
        exact Relation.ReflTransGen.tail ih ((hrowAdj_iff a c).mp hac)
    exact hdi' ⟨y, hy_row⟩ (hscc ⟨r, hr_row⟩ ⟨y, hy_row⟩)
  have hdist_spec : ∀ y : Fin m, isRow y = true →
      dist y < m ∧ boolMatPow adj (dist y) r y = true ∧
      ∀ t < dist y, boolMatPow adj t r y = false := by
    intro y hy_row
    obtain ⟨t, ht_lt, hpow⟩ := exists_short_walk_of_diReach adj (hreach_adj y hy_row)
    have hsome : ((List.range m).find? fun s => boolMatPow adj s r y).isSome := by
      rw [List.find?_isSome]
      exact ⟨t, List.mem_range.mpr ht_lt, hpow⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    have hdist_eq : dist y = d := by
      change ((List.range m).find? fun s => boolMatPow adj s r y).getD 0 = d
      rw [hd]
      rfl
    rw [List.find?_eq_some_iff_getElem] at hd
    rcases hd with ⟨hd_pow, i, hi_lt, hi_eq, hmin⟩
    have hi_len : i < m := by simpa [List.length_range] using hi_lt
    have hi_val : i = d := by rw [← hi_eq, List.getElem_range]
    subst hi_val
    refine ⟨by omega, ?_, ?_⟩
    · rw [hdist_eq]; exact hd_pow
    · intro s hs
      rw [hdist_eq] at hs
      have hnot := hmin s hs
      rw [List.getElem_range] at hnot
      simpa using hnot
  have hstep_spec : ∀ y : Fin m, isRow y = true → y ≠ r →
      ∃ p j k_y : Fin m, isRow p = true ∧ isCol j = true ∧
        dist p + 1 = dist y ∧ kerDeg j = 2 ∧ T p j ≠ 0 ∧ T y j ≠ 0 ∧
        stepLetter y = k_y ∧ inC k_y = true ∧ colRep k_y = j ∧ rowRep k_y = y := by
    intro y hy_row hy_ne
    obtain ⟨hd_lt, hd_pow, hd_min⟩ := hdist_spec y hy_row
    have hd_pos : 0 < dist y := by
      by_contra h0
      have hd0 : dist y = 0 := by omega
      rw [hd0, boolMatPow] at hd_pow
      simp only [decide_eq_true_eq] at hd_pow
      exact hy_ne hd_pow.symm
    let d' := dist y - 1
    have hd_eq : dist y = d' + 1 := (Nat.sub_add_cancel hd_pos).symm
    have hd_pow' : boolMatPow adj (d' + 1) r y = true := by rwa [← hd_eq]
    obtain ⟨p0, hp0_pow, hp0_adj1⟩ := (boolMatPow_add adj d' 1 r y).mp hd_pow'
    have hp0_adj : adj p0 y = true := by simpa [boolMatPow, boolMatMul] using hp0_adj1
    have hp0_row : isRow p0 = true := by
      have hp0_a := hp0_adj
      simp only [adj, rowDigraphAdj, Bool.and_eq_true] at hp0_a
      exact hp0_a.1.1.1
    have hp0_dist : dist p0 = d' := by
      obtain ⟨_, hp0_dpow, hp0_dmin⟩ := hdist_spec p0 hp0_row
      have hle : dist p0 ≤ d' := by
        by_contra hgt
        have hfalse := hp0_dmin d' (by omega)
        rw [hp0_pow] at hfalse
        exact Bool.false_ne_true hfalse.symm
      have hge : d' ≤ dist p0 := by
        by_contra hlt
        have hfalse := hd_min (dist p0 + 1) (by omega)
        have htrue : boolMatPow adj (dist p0 + 1) r y = true :=
          (boolMatPow_add adj (dist p0) 1 r y).mpr
            ⟨p0, hp0_dpow, by simpa [boolMatPow, boolMatMul] using hp0_adj⟩
        rw [htrue] at hfalse
        exact Bool.false_ne_true hfalse.symm
      omega
    have hp_find_some : ((List.finRange m).find? fun p =>
        isRow p && adj p y && decide (dist p + 1 = dist y)).isSome := by
      rw [List.find?_isSome]
      exact ⟨p0, List.mem_finRange p0, by simp [hp0_row, hp0_adj, hp0_dist, hd_eq]⟩
    obtain ⟨p, hp_eq⟩ := Option.isSome_iff_exists.mp hp_find_some
    have hp_spec := List.find?_some hp_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_spec
    rcases hp_spec with ⟨⟨hp_row, hp_adj⟩, hp_dist⟩
    have hj_ex : ((List.finRange m).find? fun j =>
        isCol j && decide (kerDeg j = 2) &&
        decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
        (suppliedWitness colRep rowRep inC j y).isSome).isSome := by
      have hp_a := hp_adj
      simp only [adj, rowDigraphAdj, Bool.and_eq_true, List.any_eq_true,
        List.mem_finRange, true_and] at hp_a
      obtain ⟨j, hj_spec⟩ := hp_a.2
      rw [List.find?_isSome]
      exact ⟨j, List.mem_finRange j, by
        simpa only [kerDeg, Bool.and_eq_true, decide_eq_true_eq] using hj_spec⟩
    obtain ⟨j, hj_eq⟩ := Option.isSome_iff_exists.mp hj_ex
    have hj_spec := List.find?_some hj_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_spec
    rcases hj_spec with ⟨⟨⟨⟨hj_col, hker2⟩, hTpj⟩, hTyj⟩, hwit⟩
    obtain ⟨k_y, hky_eq⟩ := Option.isSome_iff_exists.mp hwit
    have hky_spec := List.find?_some (p := fun k => inC k && decide (colRep k = j && rowRep k = y))
      hky_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hky_spec
    refine ⟨p, j, k_y, hp_row, hj_col, hp_dist, hker2, hTpj, hTyj, ?_,
      hky_spec.1, hky_spec.2.1, hky_spec.2.2⟩
    dsimp only [stepLetter]
    rw [hp_eq]
    dsimp only
    rw [hj_eq]
    dsimp only
    rw [hky_eq]
    rfl
  have hlist_ind : ∀ l : List (Fin m),
      l.Nodup →
      (∀ y ∈ l, isRow y = true ∧ y ≠ r) →
      l.Pairwise (fun a b => dist b ≤ dist a) →
      (∀ k ∈ l.map stepLetter ++ rootWit?.toList, inC k = true) ∧
      linRank (evalWord ((l.map stepLetter ++ rootWit?.toList).map Q_map)) +
        (l.map stepLetter ++ rootWit?.toList).length = Module.finrank ℝ V := by
    intro l
    induction l with
    | nil =>
      intro _ _ _
      simp only [List.map_nil, List.nil_append]
      exact ⟨hroot_inC, hroot_rank⟩
    | cons y l ih =>
      intro hnd hmem hpw
      rcases List.nodup_cons.mp hnd with ⟨hy_nmem, hl_nd⟩
      have hpw_head := (List.pairwise_cons.mp hpw).1
      have hl_pw := (List.pairwise_cons.mp hpw).2
      have hih := ih hl_nd (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) hl_pw
      obtain ⟨hy_row, hy_ne⟩ := hmem y List.mem_cons_self
      obtain ⟨p, j, k_y, hp_row, hj_col, hp_dist, hker2, hTpj, hTyj,
        hstep_y, hky_inC, hky_col, hky_row⟩ := hstep_spec y hy_row hy_ne
      obtain ⟨_, j', i', hj', hi', hcol_k', hrow_k', hne_yj, hQky_eq⟩ := hQ_inC k_y hky_inC
      have hj'_e : j' = j := hcol_k'.symm.trans hky_col
      have hi'_e : i' = y := hrow_k'.symm.trans hky_row
      have hne_yj' : f_dual y (u_vec j) ≠ 0 := by rw [← hj'_e, ← hi'_e]; exact hne_yj
      have hQky_eq' : Q_map k_y = rankOneProj (u_vec j) (f_dual y) hne_yj' := by
        rw [hQky_eq]; ext v; simp [rankOneProj_apply, hj'_e, hi'_e]
      have hpres_tail : ∀ R ∈ (l.map stepLetter ++ rootWit?.toList).map Q_map,
          ∀ v : V, f_dual y (R v) = f_dual y v := by
        intro R hR v
        rw [List.mem_map] at hR
        obtain ⟨k, hk_mem, rfl⟩ := hR
        rw [List.mem_append] at hk_mem
        rcases hk_mem with hk_l | hk_root
        · rw [List.mem_map] at hk_l
          obtain ⟨z, hz_mem, rfl⟩ := hk_l
          have hz_ne_y : z ≠ y := fun h => hy_nmem (h ▸ hz_mem)
          have hz_dist_le : dist z ≤ dist y := hpw_head z hz_mem
          obtain ⟨hz_row, hz_ne_r⟩ := hmem z (List.mem_cons_of_mem _ hz_mem)
          obtain ⟨pz, jz, kz, hpz_row, hjz_col, hpz_dist, hkerz2, hTpz, hTz,
            hstep_z, hkz_inC, hkz_col, hkz_row⟩ := hstep_spec z hz_row hz_ne_r
          rw [hstep_z]
          obtain ⟨_, jz', iz', hjz', hiz', hcol_z', hrow_z', hne_z, hQkz_eq⟩ := hQ_inC kz hkz_inC
          have hjz'_e : jz' = jz := hcol_z'.symm.trans hkz_col
          have hiz'_e : iz' = z := hrow_z'.symm.trans hkz_row
          have hne_z' : f_dual z (u_vec jz) ≠ 0 := by rw [← hjz'_e, ← hiz'_e]; exact hne_z
          have hQkz_eq' : Q_map kz = rankOneProj (u_vec jz) (f_dual z) hne_z' := by
            rw [hQkz_eq]; ext w; simp [rankOneProj_apply, hjz'_e, hiz'_e]
          have hpz_ne_y : pz ≠ y := fun h => by rw [h] at hpz_dist; omega
          have hpz_ne_z : pz ≠ z := fun h => by rw [h] at hpz_dist; omega
          have hTyjz : T y jz = 0 := by
            by_contra hnz
            have htriple : ({⟨pz, hpz_row⟩, ⟨z, hz_row⟩, ⟨y, hy_row⟩} : Finset TG.ImgIdx) ⊆
                Finset.univ.filter fun i => TG.Adj ⟨jz, hjz_col⟩ i := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hw with rfl | rfl | rfl
              · exact (hTG_adj ⟨jz, hjz_col⟩ ⟨pz, hpz_row⟩).mpr hTpz
              · exact (hTG_adj ⟨jz, hjz_col⟩ ⟨z, hz_row⟩).mpr hTz
              · exact (hTG_adj ⟨jz, hjz_col⟩ ⟨y, hy_row⟩).mpr hnz
            have hcard3 : ({⟨pz, hpz_row⟩, ⟨z, hz_row⟩, ⟨y, hy_row⟩} : Finset TG.ImgIdx).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair]
              · intro h; exact hz_ne_y (congrArg Subtype.val h)
              · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hpz_ne_z (congrArg Subtype.val h),
                  fun h => hpz_ne_y (congrArg Subtype.val h)⟩
            have hle := Finset.card_le_card htriple
            rw [hcard3] at hle
            change 3 ≤ TG.kerDeg ⟨jz, hjz_col⟩ at hle
            rw [← hkerDeg_eq ⟨jz, hjz_col⟩] at hle
            change 3 ≤ kerDeg jz at hle
            omega
          have hf0 : f_dual y (u_vec jz) = 0 := by
            by_contra hnz
            exact (hT_nz y jz hy_row hjz_col).mp hnz hTyjz
          rw [hQkz_eq', rankOneProj_apply, map_sub, map_smul, hf0, smul_zero, sub_zero]
        · exact hroot_pres y hy_row hy_ne (Q_map k) (List.mem_map_of_mem hk_root) v
      constructor
      · intro k hk
        simp only [List.map_cons, List.cons_append, List.mem_cons] at hk
        rcases hk with rfl | hk'
        · rw [hstep_y]; exact hky_inC
        · exact hih.1 k hk'
      · simp only [List.map_cons, List.cons_append, List.length_cons]
        rw [hstep_y, hQky_eq']
        have hdrop := linRank_step_rankOneProj_drop hne_yj' hpres_tail
        omega
  let cmp : Fin m → Fin m → Prop := fun a b => (dist b < dist a || (dist a = dist b && a.1 ≤ b.1)) = true
  have : Std.Total cmp := ⟨fun a b => by
    simp only [cmp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases lt_trichotomy (dist a) (dist b) with hlt | heq | hgt
    · right; left; exact hlt
    · rcases le_total a.1 b.1 with hab | hba
      · left; right; exact ⟨heq, hab⟩
      · right; right; exact ⟨heq.symm, hba⟩
    · left; left; exact hgt⟩
  have : IsTrans (Fin m) cmp := ⟨fun a b c hab hbc => by
    simp only [cmp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
    omega⟩
  have hsorted_perm : sortedRows.Perm nonRootRows := by
    change (nonRootRows.insertionSort cmp).Perm nonRootRows
    exact List.perm_insertionSort cmp nonRootRows
  have hsorted_nd : sortedRows.Nodup :=
    hsorted_perm.nodup_iff.mpr ((List.nodup_finRange m).filter _)
  have hsorted_mem : ∀ y ∈ sortedRows, isRow y = true ∧ y ≠ r := by
    intro y hy
    have hy' := hsorted_perm.mem_iff.mp hy
    simp only [nonRootRows, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at hy'
    exact hy'
  have hsorted_pw : sortedRows.Pairwise (fun a b => dist b ≤ dist a) := by
    have hpw : (nonRootRows.insertionSort cmp).Pairwise cmp := List.pairwise_insertionSort cmp nonRootRows
    change sortedRows.Pairwise cmp at hpw
    exact hpw.imp fun {a b} h => by
      simp only [cmp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
  obtain ⟨hw_inC, hw_rank⟩ := hlist_ind sortedRows hsorted_nd hsorted_mem hsorted_pw
  have hword_inC : ∀ k ∈ buildSparsePrimalWord T colRep rowRep isCol isRow inC, inC k = true := by
    rw [hword_eq]; exact hw_inC
  have hword_rank :
      linRank (evalWord ((buildSparsePrimalWord T colRep rowRep isCol isRow inC).map Q_map)) +
        (buildSparsePrimalWord T colRep rowRep isCol isRow inC).length = Module.finrank ℝ V := by
    rw [hword_eq]; exact hw_rank
  have hsorted_len : sortedRows.length + 1 = Fintype.card TG.ImgIdx := by
    rw [hsorted_perm.length_eq]
    have hnd_nr : nonRootRows.Nodup := (List.nodup_finRange m).filter _
    have hnd_all : ((List.finRange m).filter isRow).Nodup := (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd_nr]
    have hcard_all : ((List.finRange m).filter isRow).toFinset.card = Fintype.card TG.ImgIdx := by
      refine Finset.card_bij (fun i hi => ⟨i, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi
          exact hi⟩) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · rintro ⟨i, hi⟩ _; exact ⟨i, by simp [hi], rfl⟩
    have hsub_s : nonRootRows.toFinset = ((List.finRange m).filter isRow).toFinset.erase r := by
      ext y
      simp only [nonRootRows, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq, Finset.mem_erase, ne_eq]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hsub_s, Finset.card_erase_of_mem (by simp [hr_row]), hcard_all]
    have hpos : 0 < Fintype.card TG.ImgIdx := Fintype.card_pos
    omega
  have hmem_monoid :
      evalWord ((buildSparsePrimalWord T colRep rowRep isCol isRow inC).map Q_map) ∈ GenMonoid G := by
    apply evalWord_mem_genMonoid
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨k, hk, rfl⟩ := hP
    exact (hQ_inC k (hword_inC k hk)).1
  have hmin_le : minRank G ≤
      linRank (evalWord ((buildSparsePrimalWord T colRep rowRep isCol isRow inC).map Q_map)) :=
    minRank_le hmem_monoid
  cases hroot : rootWit? with
  | some k₀ =>
    have hlen_card :
        (buildSparsePrimalWord T colRep rowRep isCol isRow inC).length = Fintype.card TG.ImgIdx := by
      rw [hword_eq, hroot]
      simp only [Option.toList_some, List.length_append, List.length_map, List.length_cons,
        List.length_nil, Nat.zero_add]
      exact hsorted_len
    have hsep_img : ∀ v : V, (∀ i : Fin m, isRow i = true → f_dual i v = 0) → v = 0 := by
      intro v hv
      have hinv : ∀ P ∈ G, Submodule.map P (ℝ ∙ v) ≤ ℝ ∙ v := by
        intro P hPG
        rcases hG P hPG with rfl | hPproj
        · rw [Module.End.one_eq_id, Submodule.map_id]
        · have hOcc : OccurringImageHyperplane G (LinearMap.range P) :=
            ⟨P, hPG, hPproj, rfl⟩
          obtain ⟨i, hi_row, hi_ker⟩ := (hocc_img (LinearMap.range P)).mp hOcc
          have hv_mem : v ∈ LinearMap.range P := by
            rw [← hi_ker, LinearMap.mem_ker]
            exact hv i hi_row
          obtain ⟨w, hw⟩ := hv_mem
          have hPv : P v = v := by
            rw [← hw]
            change (P * P) w = P w
            rw [hPproj.1]
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          change P v ∈ ℝ ∙ v
          rw [hPv]
          exact Submodule.subset_span (Set.mem_singleton v)
      rcases hirr.2 (ℝ ∙ v) hinv with hbot | htop
      · rw [Submodule.span_singleton_eq_bot] at hbot; exact hbot
      · exfalso
        have h1 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
          by_cases hv0 : v = 0
          · have h0 : (ℝ ∙ v) = ⊥ := Submodule.span_singleton_eq_bot.mpr hv0
            rw [h0, finrank_bot]
            exact zero_le_one
          · exact (finrank_span_singleton hv0).le
        have h2 : Module.finrank ℝ (ℝ ∙ v) = Module.finrank ℝ V := by rw [htop, finrank_top]
        omega
    let Φ : V →ₗ[ℝ] (TG.ImgIdx → ℝ) :=
      { toFun := fun v i => f_dual i.1 v
        map_add' := fun x y => by ext i; simp
        map_smul' := fun c x => by ext i; simp }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact hsep_img v (fun i hi => congrFun hv ⟨i, hi⟩)
    have hcard_ge_dim : Module.finrank ℝ V ≤ Fintype.card TG.ImgIdx := by
      have h1 := LinearMap.finrank_range_of_inj hΦ_inj
      have h2 := Submodule.finrank_le (LinearMap.range Φ)
      rw [Module.finrank_pi] at h2
      omega
    refine ⟨hword_inC, ?_, ?_⟩ <;> omega
  | none =>
    have hlen_pred :
        (buildSparsePrimalWord T colRep rowRep isCol isRow inC).length =
          Fintype.card TG.ImgIdx - 1 := by
      rw [hword_eq, hroot]
      simp only [Option.toList_none, List.append_nil, List.length_map]
      change sortedRows.length = Fintype.card TG.ImgIdx - 1
      omega
    have hdeg2_all := hroot_deg2 hroot
    have hdrop_eq : treeRankDrop TG = Fintype.card TG.ImgIdx - 1 := by
      unfold treeRankDrop
      have hno1 : ¬ ∃ j : TG.KerIdx, TG.kerDeg j = 1 := by
        rintro ⟨j, hj⟩
        have hj2 := hdeg2_all j
        omega
      simp [hno1]
    have hmod2 := mod2_lattice_rank_lower_bound hG hfin hirr hdim hTG hdeg
    obtain ⟨M, hMG, hM_rank⟩ := exists_mem_genMonoid_linRank_eq_minRank G
    have hdim_le : Module.finrank ℝ V ≤ minRank G + (Fintype.card TG.ImgIdx - 1) := by
      have hm := hmod2 M hMG
      rw [hM_rank, hdrop_eq] at hm
      exact hm
    refine ⟨hword_inC, ?_, ?_⟩ <;> omega

private lemma abstract_componentWord_optimal {d m : ℕ} [NeZero d]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ}
    (rem : Fin m → Bool) (Q : Fin m → Module.End ℝ V)
    (u : Fin m → V) (f : Fin m → Module.Dual ℝ V)
    (hrem_nonid : ∀ i : Fin m, rem i = true → isIdMat (P i) = false)
    (hrem_sink : ∀ a b : Fin m, rem a = true → contactArc P a b = true → rem b = true)
    (hQ_id : ∀ i : Fin m, rem i = false → Q i = 1)
    (hQ_cor : ∀ i : Fin m, rem i = true → IsCorankOneProj (Q i))
    (hfu : ∀ i : Fin m, rem i = true → f i (u i) = 1)
    (hQ_eq : ∀ i : Fin m, rem i = true → ∀ hne : f i (u i) ≠ 0, Q i = rankOneProj (u i) (f i) hne)
    (hT_eq : ∀ i j : Fin m, rem i = true → rem j = true → (contactArray P i j : ℝ) = f i (u j))
    (hfin : Set.Finite (GenMonoid (Set.range Q) : Set (Module.End ℝ V)))
    (r : Fin m) (hrem_r : rem r = true)
    (hr_source : ∀ a : Fin m, rem a = true → contactReach P a r = true → sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
    let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
    let wC := componentWord P r
    (∀ i ∈ wC, i ∈ C ∧ isIdMat (P i) = false) ∧
    ∃ (hwC_W : ∀ x ∈ W, evalWord (wC.map Q) x ∈ W)
      (hwC_Z : ∀ x ∈ Z, evalWord (wC.map Q) x ∈ Z),
      let factorAct : Set (Module.End ℝ (W ⧸ Z.comap W.subtype)) :=
        {R | ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, Q i x ∈ W)
          (hiZ : ∀ x ∈ Z, Q i x ∈ Z),
          R = subquotientEnd inf_le_left (Q i) hiZ hiW}
      let evalQ := subquotientEnd inf_le_left (evalWord (wC.map Q)) hwC_Z hwC_W
      wC.length + minRank factorAct = Module.finrank ℝ (W ⧸ Z.comap W.subtype) ∧
      linRank evalQ = minRank factorAct := by
  classical
  dsimp only
  let C : Set (Fin m) := {i | sameSCC P r i = true}
  let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
  let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
  let Z' : Submodule ℝ W := Z.comap W.subtype
  let T := contactArray P
  let inC : Fin m → Bool := fun i => (!isIdMat (P i)) && sameSCC P r i
  let colRep := colRepInC T inC
  let rowRep := rowRepInC T inC
  let isCol := isColRep T inC
  let isRow := isRowRep T inC
  have hscc_res := abstract_source_scc rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor hfu hQ_eq hT_eq
    r hrem_r hr_source
  obtain ⟨hC_rem, hW_inv, hZ_inv, _, _, _, _, hfactor_irred⟩ := hscc_res
  have hprop_res := abstract_propInC_iff rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor hfu hQ_eq hT_eq
    r hrem_r hr_source
  obtain ⟨hinC_iff, hfq_uq, hfq_one, huq_ne, hfq_ne, hcolProp_iff, hrowProp_iff⟩ := hprop_res
  let uq : Fin m → (W ⧸ Z') := fun j =>
    if hj : j ∈ C then Submodule.Quotient.mk ⟨u j, Submodule.subset_span ⟨j, hj, rfl⟩⟩ else 0
  let fq : Fin m → Module.Dual ℝ (W ⧸ Z') := fun i =>
    if hi : i ∈ C then
      Z'.liftQ ((f i).comp W.subtype) (fun y hy => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy.2 i) hi))
    else 0
  let factorAct : Set (Module.End ℝ (W ⧸ Z')) :=
    {R | ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, Q i x ∈ W) (hiZ : ∀ x ∈ Z, Q i x ∈ Z),
      R = subquotientEnd inf_le_left (Q i) hiZ hiW}
  let Q_sub : Fin m → Module.End ℝ (W ⧸ Z') := fun i =>
    subquotientEnd inf_le_left (Q i) (hZ_inv i) (hW_inv i)
  have hfactorAct_mem : ∀ i ∈ C, Q_sub i ∈ factorAct := fun i hi =>
    ⟨i, hi, hW_inv i, hZ_inv i, rfl⟩
  have hQ_sub_rankOne : ∀ k ∈ C,
      ∃ hne : fq k (uq k) ≠ 0, Q_sub k = rankOneProj (uq k) (fq k) hne := by
    intro k hk
    have hne : fq k (uq k) ≠ 0 := by rw [hfq_one k hk]; exact one_ne_zero
    refine ⟨hne, ?_⟩
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [subquotientEnd_mk, rankOneProj_apply]
      have hkrem := hC_rem k hk
      have hne0 : f k (u k) ≠ 0 := by rw [hfu k hkrem]; exact one_ne_zero
      have hQx : Q k x.1 = x.1 - (f k x.1 / f k (u k)) • u k := by
        rw [hQ_eq k hkrem hne0, rankOneProj_apply]
      have hfx : fq k (Submodule.Quotient.mk x) = f k x.1 := by simp [fq, dif_pos hk]
      have hfu_eq : fq k (uq k) = f k (u k) := by simp [fq, uq, dif_pos hk]
      rw [hfx, hfu_eq]
      change Submodule.Quotient.mk (⟨Q k x.1, hW_inv k x.1 x.2⟩ : W) = _
      have huq_k : uq k = Submodule.Quotient.mk ⟨u k, Submodule.subset_span ⟨k, hk, rfl⟩⟩ := by
        simp [uq, dif_pos hk]
      rw [huq_k, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
      congr 1
      apply Subtype.ext
      exact hQx
  have hfactor_G : ∀ R ∈ factorAct, IsAllowedGen R := by
    rintro R ⟨i, hi, hiW, hiZ, rfl⟩
    right
    obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne i hi
    have hsame : subquotientEnd inf_le_left (Q i) hiZ hiW = Q_sub i := rfl
    rw [hsame, hQ_eq']
    exact rankOneProj_isCorankOneProj _ _ _
  have hGen_inv : ∀ M : Module.End ℝ V, M ∈ GenMonoid (Set.range Q) →
      (∀ x ∈ W, M x ∈ W) ∧ (∀ x ∈ Z, M x ∈ Z) := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem P hP =>
      obtain ⟨i, rfl⟩ := hP
      exact ⟨hW_inv i, hZ_inv i⟩
    | one => exact ⟨fun x hx => hx, fun x hx => hx⟩
    | mul A B _ _ ihA ihB =>
      exact ⟨fun x hx => ihA.1 _ (ihB.1 _ hx), fun x hx => ihA.2 _ (ihB.2 _ hx)⟩
  have hfactor_fin : Set.Finite (GenMonoid factorAct : Set (Module.End ℝ (W ⧸ Z'))) := by
    have : Finite {M : Module.End ℝ V // M ∈ GenMonoid (Set.range Q)} := hfin.to_subtype
    let liftMap : {M : Module.End ℝ V // M ∈ GenMonoid (Set.range Q)} → Module.End ℝ (W ⧸ Z') :=
      fun M => subquotientEnd inf_le_left M.1 (hGen_inv M.1 M.2).2 (hGen_inv M.1 M.2).1
    have hsub : (GenMonoid factorAct : Set (Module.End ℝ (W ⧸ Z'))) ⊆ Set.range liftMap := by
      intro R hR
      change R ∈ GenMonoid factorAct at hR
      induction hR using Submonoid.closure_induction with
      | mem S hS =>
        obtain ⟨i, _, hiW, hiZ, rfl⟩ := hS
        have hQi : Q i ∈ GenMonoid (Set.range Q) := Submonoid.subset_closure ⟨i, rfl⟩
        refine ⟨⟨Q i, hQi⟩, ?_⟩
        rfl
      | one =>
        refine ⟨⟨1, (GenMonoid (Set.range Q)).one_mem⟩, ?_⟩
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x => rfl
      | mul A B _ _ ihA ihB =>
        obtain ⟨⟨MA, hMA⟩, rfl⟩ := ihA
        obtain ⟨⟨MB, hMB⟩, rfl⟩ := ihB
        refine ⟨⟨MA * MB, (GenMonoid (Set.range Q)).mul_mem hMA hMB⟩, ?_⟩
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x => rfl
    exact (Set.finite_range liftMap).subset hsub
  have heqv_col : Equivalence (fun j₁ j₂ : {k : Fin m // inC k = true} => colPropInC T inC j₁.1 j₂.1 = true) := by
    refine ⟨fun j => (hcolProp_iff j.1 j.1).mpr ⟨j.2, j.2, rfl⟩,
      fun {j₁ j₂} h => ?_, fun {j₁ j₂ j₃} h12 h23 => ?_⟩
    · rw [hcolProp_iff] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · rw [hcolProp_iff] at h12 h23 ⊢; exact ⟨h12.1, h23.2.1, h12.2.2.trans h23.2.2⟩
  have heqv_row : Equivalence (fun i₁ i₂ : {k : Fin m // inC k = true} => rowPropInC T inC i₁.1 i₂.1 = true) := by
    refine ⟨fun i => (hrowProp_iff i.1 i.1).mpr ⟨i.2, i.2, rfl⟩,
      fun {i₁ i₂} h => ?_, fun {i₁ i₂ i₃} h12 h23 => ?_⟩
    · rw [hrowProp_iff] at h ⊢; exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · rw [hrowProp_iff] at h12 h23 ⊢; exact ⟨h12.1, h23.2.1, h12.2.2.trans h23.2.2⟩
  have hcol_sub : ∀ a b : Fin m, colPropInC T inC a b = true → inC a = true ∧ inC b = true := by
    intro a b hab
    simp only [colPropInC, Bool.and_eq_true] at hab
    exact hab.1
  have hrow_sub : ∀ a b : Fin m, rowPropInC T inC a b = true → inC a = true ∧ inC b = true := by
    intro a b hab
    simp only [rowPropInC, Bool.and_eq_true] at hab
    exact hab.1
  obtain ⟨hcolRep_congr, hcolRep_self⟩ := find_rep_props (colPropInC T inC) inC hcol_sub heqv_col
  obtain ⟨hrowRep_congr, hrowRep_self⟩ := find_rep_props (rowPropInC T inC) inC hrow_sub heqv_row
  have hcolRep_span : ∀ k : Fin m, k ∈ C →
      inC (colRep k) = true ∧ isCol (colRep k) = true ∧
      Submodule.span ℝ {uq k} = Submodule.span ℝ {uq (colRep k)} := by
    intro k hkC
    have hkin : inC k = true := (hinC_iff k).mpr hkC
    obtain ⟨hin_r, hprop_r, hidemp_r⟩ := hcolRep_self k hkin
    have hsp := ((hcolProp_iff k (colRep k)).mp hprop_r).2.2
    refine ⟨hin_r, ?_, hsp⟩
    simp only [isCol, isColRep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hin_r, hidemp_r⟩
  have hrowRep_ker : ∀ k : Fin m, k ∈ C →
      inC (rowRep k) = true ∧ isRow (rowRep k) = true ∧
      LinearMap.ker (fq k) = LinearMap.ker (fq (rowRep k)) := by
    intro k hkC
    have hkin : inC k = true := (hinC_iff k).mpr hkC
    obtain ⟨hin_r, hprop_r, hidemp_r⟩ := hrowRep_self k hkin
    have hker := ((hrowProp_iff k (rowRep k)).mp hprop_r).2.2
    refine ⟨hin_r, ?_, hker⟩
    simp only [isRow, isRowRep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hin_r, hidemp_r⟩
  have hcol_inC : ∀ j : Fin m, isCol j = true → inC j = true ∧ colRep j = j := by
    intro j hj
    simp only [isCol, isColRep, Bool.and_eq_true, decide_eq_true_eq] at hj
    exact hj
  have hrow_inC : ∀ i : Fin m, isRow i = true → inC i = true ∧ rowRep i = i := by
    intro i hi
    simp only [isRow, isRowRep, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi
  have hwrap : ∀ w : List (Fin m),
      (∀ i ∈ w, inC i = true) →
      (w.length + minRank factorAct = Module.finrank ℝ (W ⧸ Z') ∧
       linRank (evalWord (w.map Q_sub)) = minRank factorAct) →
      (∀ i ∈ w, i ∈ C ∧ isIdMat (P i) = false) ∧
      ∃ (hw_W : ∀ x ∈ W, evalWord (w.map Q) x ∈ W)
        (hw_Z : ∀ x ∈ Z, evalWord (w.map Q) x ∈ Z),
        let evalQ := subquotientEnd inf_le_left (evalWord (w.map Q)) hw_Z hw_W
        w.length + minRank factorAct = Module.finrank ℝ (W ⧸ Z') ∧
        linRank evalQ = minRank factorAct := by
    intro w hw_inC ⟨hlen, hrank⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · have hiC := (hinC_iff i).mp (hw_inC i hi)
      exact ⟨hiC, hrem_nonid i (hC_rem i hiC)⟩
    · obtain ⟨hw_W, hw_Z, heval⟩ := subquotientEnd_evalWord inf_le_left Q hW_inv hZ_inv w
      refine ⟨hw_W, hw_Z, hlen, ?_⟩
      change linRank (subquotientEnd inf_le_left (evalWord (w.map Q)) hw_Z hw_W) = minRank factorAct
      rw [← heval]
      exact hrank
  have hnt : Nontrivial (W ⧸ Z') := hfactor_irred.1
  have hdim_pos : 1 ≤ Module.finrank ℝ (W ⧸ Z') := Module.finrank_pos
  rcases eq_or_lt_of_le hdim_pos with hdim1 | hdim_ge2
  · have hrC : r ∈ C := (sameSCC_equiv_and_rep P).1.refl r
    have hspan_top : ∀ j ∈ C, Submodule.span ℝ {uq j} = ⊤ := fun j hj =>
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton (huq_ne j hj)).trans hdim1)
    have hker_bot : ∀ i ∈ C, LinearMap.ker (fq i) = ⊥ := by
      intro i hi
      have hrange_top : LinearMap.range (fq i) = ⊤ := by
        obtain ⟨q₀, hq₀⟩ : ∃ q₀ : W ⧸ Z', fq i q₀ ≠ 0 := by
          by_contra h0; push Not at h0; exact hfq_ne i hi (LinearMap.ext h0)
        rw [eq_top_iff]
        intro y _
        exact ⟨(y / fq i q₀) • q₀, by simp [smul_eq_mul, div_mul_cancel₀ _ hq₀]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker (fq i)
      rw [hrange_top, finrank_top, Module.finrank_self ℝ, hdim1] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hcolProp_all : ∀ j₁ ∈ C, ∀ j₂ : Fin m, colPropInC T inC j₁ j₂ = inC j₂ := by
      intro j₁ hj₁ j₂
      rw [Bool.eq_iff_iff]
      constructor
      · intro h; exact (hcol_sub j₁ j₂ h).2
      · intro hj₂
        exact (hcolProp_iff j₁ j₂).mpr
          ⟨(hinC_iff j₁).mpr hj₁, hj₂, by rw [hspan_top j₁ hj₁, hspan_top j₂ ((hinC_iff j₂).mp hj₂)]⟩
    have hrowProp_all : ∀ i₁ ∈ C, ∀ i₂ : Fin m, rowPropInC T inC i₁ i₂ = inC i₂ := by
      intro i₁ hi₁ i₂
      rw [Bool.eq_iff_iff]
      constructor
      · intro h; exact (hrow_sub i₁ i₂ h).2
      · intro hi₂
        exact (hrowProp_iff i₁ i₂).mpr
          ⟨(hinC_iff i₁).mpr hi₁, hi₂, by rw [hker_bot i₁ hi₁, hker_bot i₂ ((hinC_iff i₂).mp hi₂)]⟩
    have hi₀_ex : ((List.finRange m).find? inC).isSome := by
      rw [List.find?_isSome]
      exact ⟨r, List.mem_finRange r, (hinC_iff r).mpr hrC⟩
    obtain ⟨i₀, hi₀_eq⟩ := Option.isSome_iff_exists.mp hi₀_ex
    have hi₀_inC : inC i₀ = true := List.find?_some hi₀_eq
    have hi₀C : i₀ ∈ C := (hinC_iff i₀).mp hi₀_inC
    have hcolRep_eq : ∀ k ∈ C, colRep k = i₀ := by
      intro k hk
      change ((List.finRange m).find? fun j' => colPropInC T inC k j').getD k = i₀
      have hfun : (fun j' => colPropInC T inC k j') = inC := funext (hcolProp_all k hk)
      rw [hfun, hi₀_eq]
      rfl
    have hrowRep_eq : ∀ k ∈ C, rowRep k = i₀ := by
      intro k hk
      change ((List.finRange m).find? fun i' => rowPropInC T inC k i').getD k = i₀
      have hfun : (fun i' => rowPropInC T inC k i') = inC := funext (hrowProp_all k hk)
      rw [hfun, hi₀_eq]
      rfl
    have hisCol_iff : ∀ j : Fin m, isCol j = true ↔ j = i₀ := by
      intro j
      constructor
      · intro hj
        obtain ⟨hj_inC, hj_rep⟩ := hcol_inC j hj
        rw [← hj_rep, hcolRep_eq j ((hinC_iff j).mp hj_inC)]
      · intro hj
        rw [hj]
        simp only [isCol, isColRep, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hi₀_inC, hcolRep_eq i₀ hi₀C⟩
    have hisRow_iff : ∀ i : Fin m, isRow i = true ↔ i = i₀ := by
      intro i
      constructor
      · intro hi
        obtain ⟨hi_inC, hi_rep⟩ := hrow_inC i hi
        rw [← hi_rep, hrowRep_eq i ((hinC_iff i).mp hi_inC)]
      · intro hi
        rw [hi]
        simp only [isRow, isRowRep, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hi₀_inC, hrowRep_eq i₀ hi₀C⟩
    have hTi₀i₀ : T i₀ i₀ ≠ 0 := by
      intro h0
      have hfq0 : fq i₀ (uq i₀) = 0 := by
        rw [hfq_uq i₀ hi₀C i₀ hi₀C]
        change (T i₀ i₀ : ℝ) = 0
        rw [h0, Rat.cast_zero]
      rw [hfq_one i₀ hi₀C] at hfq0
      exact one_ne_zero hfq0
    have hkerDeg_i₀ : kerDegInC T inC i₀ = 1 := by
      unfold kerDegInC
      change ((List.finRange m).filter fun i => isRow i && decide (T i i₀ ≠ 0)).length = 1
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      have hset : ((List.finRange m).filter fun i => isRow i && decide (T i i₀ ≠ 0)).toFinset = {i₀} := by
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · intro h; exact (hisRow_iff i).mp h.1
        · intro hi; rw [hi]; exact ⟨(hisRow_iff i₀).mpr rfl, hTi₀i₀⟩
      rw [hset, Finset.card_singleton]
    have hsparse : isKernelSparseInC T inC = true := by
      simp only [isKernelSparseInC, decide_eq_true_eq]
      intro j hj
      rw [(hisCol_iff j).mp hj, hkerDeg_i₀]
      omega
    have hcomp_eq : componentWord P r = [i₀] := by
      dsimp only [componentWord]
      change (if isKernelSparseInC T inC then buildSparsePrimalWord T colRep rowRep isCol isRow inC
        else _) = [i₀]
      rw [if_pos hsparse]
      have hfind_row : (List.finRange m).find? (fun i => isRow i) = some i₀ := by
        have hsome : ((List.finRange m).find? fun i => isRow i).isSome := by
          rw [List.find?_isSome]
          exact ⟨i₀, List.mem_finRange i₀, (hisRow_iff i₀).mpr rfl⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
        have hb_eq : b = i₀ := (hisRow_iff b).mp (List.find?_some hb)
        subst hb_eq; exact hb
      have hfind_deg1 : (List.finRange m).find? (fun j => isCol j && decide
          (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 1)) =
          some i₀ := by
        have hsome : ((List.finRange m).find? (fun j => isCol j && decide
            (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 1))).isSome := by
          rw [List.find?_isSome]
          refine ⟨i₀, List.mem_finRange i₀, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(hisCol_iff i₀).mpr rfl, hkerDeg_i₀⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
        have hb_spec := List.find?_some hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_spec
        have hb_eq : b = i₀ := (hisCol_iff b).mp hb_spec.1
        subst hb_eq; exact hb
      have hfind_r : (List.finRange m).find? (fun i => isRow i && decide (T i i₀ ≠ 0)) = some i₀ := by
        have hsome : ((List.finRange m).find? fun i => isRow i && decide (T i i₀ ≠ 0)).isSome := by
          rw [List.find?_isSome]
          exact ⟨i₀, List.mem_finRange i₀, by simp [(hisRow_iff i₀).mpr rfl, hTi₀i₀]⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
        have hb_spec := List.find?_some hb
        simp only [Bool.and_eq_true] at hb_spec
        have hb_eq : b = i₀ := (hisRow_iff b).mp hb_spec.1
        subst hb_eq; exact hb
      have hsup_i₀ : suppliedWitness colRep rowRep inC i₀ i₀ = some i₀ := by
        change (List.finRange m).find? (fun k => inC k && decide (colRep k = i₀ && rowRep k = i₀)) = some i₀
        have hle_i₀ : ∀ k : Fin m, (inC k && decide (colRep k = i₀ && rowRep k = i₀)) = true → i₀ ≤ k := by
          intro k hk
          simp only [Bool.and_eq_true] at hk
          have hidx := List.find?_eq_some_iff_getElem.mp hi₀_eq
          rcases hidx with ⟨_, pos, hpos_lt, hpos_eq, hmin⟩
          by_contra hlt
          have hkt : k.1 < pos := by
            have hpos_val : pos = i₀.1 := by rw [← hpos_eq]; simp
            omega
          have hnot := hmin k.1 hkt
          simp only [List.getElem_finRange, Bool.not_eq_true'] at hnot
          have hne : inC ⟨k.1, by simp at hpos_lt; omega⟩ = false := hnot
          have hne' : inC k = false := by convert hne
          exact Bool.false_ne_true (hne'.symm.trans hk.1)
        have hsome : (suppliedWitness colRep rowRep inC i₀ i₀).isSome := by
          dsimp only [suppliedWitness]
          rw [List.find?_isSome]
          exact ⟨i₀, List.mem_finRange i₀, by
            simp [hi₀_inC, hcolRep_eq i₀ hi₀C, hrowRep_eq i₀ hi₀C]⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
        have hb_spec := List.find?_some hb
        have hle1 : i₀ ≤ b := hle_i₀ b hb_spec
        have hidx_b := List.find?_eq_some_iff_getElem.mp hb
        rcases hidx_b with ⟨_, pb, hpb_lt, hpb_eq, hmin_b⟩
        have hle2 : b ≤ i₀ := by
          by_contra hgt
          have hpb_val : pb = b.1 := by rw [← hpb_eq]; simp
          have hi₀_lt : i₀.1 < pb := by omega
          have hnot := hmin_b i₀.1 hi₀_lt
          simp only [List.getElem_finRange, Bool.not_eq_true'] at hnot
          have hi₀_true : (inC i₀ && decide (colRep i₀ = i₀ && rowRep i₀ = i₀)) = true := by
            simp [hi₀_inC, hcolRep_eq i₀ hi₀C, hrowRep_eq i₀ hi₀C]
          have hfalse : (inC ⟨i₀.1, by simp at hpb_lt; omega⟩ &&
              decide (colRep ⟨i₀.1, _⟩ = i₀ && rowRep ⟨i₀.1, _⟩ = i₀)) = false := hnot
          have : (inC i₀ && decide (colRep i₀ = i₀ && rowRep i₀ = i₀)) = false := by convert hfalse
          exact Bool.false_ne_true (this.symm.trans hi₀_true)
        have hbi₀ : b = i₀ := le_antisymm hle2 hle1
        subst hbi₀; exact hb
      have hnr_nil : ((List.finRange m).filter fun y => isRow y && decide (y ≠ i₀)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y _
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hy hne
        exact hne ((hisRow_iff y).mp hy)
      simp only [buildSparsePrimalWord, hfind_row, hfind_deg1, hfind_r, hsup_i₀, hnr_nil,
        List.insertionSort_nil, List.map_nil, Option.toList_some, List.nil_append]
    rw [hcomp_eq]
    apply hwrap [i₀] (fun i hi => by rw [List.mem_singleton.mp hi]; exact hi₀_inC)
    have hrank0_single : linRank (Q_sub i₀) = 0 := by
      obtain ⟨hne, hQeq'⟩ := hQ_sub_rankOne i₀ hi₀C
      have hPproj : IsCorankOneProj (Q_sub i₀) := by
        rw [hQeq']; exact rankOneProj_isCorankOneProj _ _ _
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q_sub i₀)
      change linRank (Q_sub i₀) + Module.finrank ℝ (LinearMap.ker (Q_sub i₀)) =
        Module.finrank ℝ (W ⧸ Z') at hrn
      rw [hPproj.2, hdim1] at hrn
      omega
    have hrank0 : linRank (evalWord ([i₀].map Q_sub)) = 0 := by
      simp only [List.map_cons, List.map_nil, evalWord_singleton]
      exact hrank0_single
    have hmin0 : minRank factorAct = 0 := by
      have hle := minRank_le (G := factorAct) (Submonoid.subset_closure (hfactorAct_mem i₀ hi₀C))
      change minRank factorAct ≤ linRank (Q_sub i₀) at hle
      omega
    refine ⟨?_, ?_⟩
    · simp [hmin0, hdim1]
    · rw [hrank0, hmin0]
  · have hu_ne : ∀ j : Fin m, isCol j = true → uq j ≠ 0 := fun j hj =>
      huq_ne j ((hinC_iff j).mp (hcol_inC j hj).1)
    have hf_ne : ∀ i : Fin m, isRow i = true → fq i ≠ 0 := fun i hi =>
      hfq_ne i ((hinC_iff i).mp (hrow_inC i hi).1)
    have hker_dist : ∀ j₁ j₂ : Fin m, isCol j₁ = true → isCol j₂ = true →
        Submodule.span ℝ {uq j₁} = Submodule.span ℝ {uq j₂} → j₁ = j₂ := by
      intro j₁ j₂ hj₁ hj₂ hsp
      obtain ⟨hj₁_inC, hj₁_rep⟩ := hcol_inC j₁ hj₁
      obtain ⟨hj₂_inC, hj₂_rep⟩ := hcol_inC j₂ hj₂
      have hprop : colPropInC T inC j₁ j₂ = true :=
        (hcolProp_iff j₁ j₂).mpr ⟨hj₁_inC, hj₂_inC, hsp⟩
      rw [← hj₁_rep, ← hj₂_rep]
      exact hcolRep_congr j₁ j₂ hprop
    have himg_dist : ∀ i₁ i₂ : Fin m, isRow i₁ = true → isRow i₂ = true →
        LinearMap.ker (fq i₁) = LinearMap.ker (fq i₂) → i₁ = i₂ := by
      intro i₁ i₂ hi₁ hi₂ hker
      obtain ⟨hi₁_inC, hi₁_rep⟩ := hrow_inC i₁ hi₁
      obtain ⟨hi₂_inC, hi₂_rep⟩ := hrow_inC i₂ hi₂
      have hprop : rowPropInC T inC i₁ i₂ = true :=
        (hrowProp_iff i₁ i₂).mpr ⟨hi₁_inC, hi₂_inC, hker⟩
      rw [← hi₁_rep, ← hi₂_rep]
      exact hrowRep_congr i₁ i₂ hprop
    have hocc_ker : ∀ L : Submodule ℝ (W ⧸ Z'), OccurringKernelLine factorAct L ↔
        ∃ j : Fin m, isCol j = true ∧ Submodule.span ℝ {uq j} = L := by
      intro L
      constructor
      · rintro ⟨R, hRG, _, rfl⟩
        rcases hRG with ⟨k, hkC, hiW, hiZ, rfl⟩
        obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne k hkC
        have hsame : subquotientEnd inf_le_left (Q k) hiZ hiW = Q_sub k := rfl
        obtain ⟨_, hcol_is, hsp⟩ := hcolRep_span k hkC
        refine ⟨colRep k, hcol_is, ?_⟩
        rw [← hsp, ← rankOneProj_ker (uq k) (fq k) hne, ← hQ_eq', hsame]
      · rintro ⟨j, hj_col, rfl⟩
        have hjC : j ∈ C := (hinC_iff j).mp (hcol_inC j hj_col).1
        obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne j hjC
        refine ⟨Q_sub j, hfactorAct_mem j hjC, ?_, ?_⟩
        · rw [hQ_eq']; exact rankOneProj_isCorankOneProj _ _ _
        · rw [hQ_eq', rankOneProj_ker]
    have hocc_img : ∀ H : Submodule ℝ (W ⧸ Z'), OccurringImageHyperplane factorAct H ↔
        ∃ i : Fin m, isRow i = true ∧ LinearMap.ker (fq i) = H := by
      intro H
      constructor
      · rintro ⟨R, hRG, _, rfl⟩
        rcases hRG with ⟨k, hkC, hiW, hiZ, rfl⟩
        obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne k hkC
        have hsame : subquotientEnd inf_le_left (Q k) hiZ hiW = Q_sub k := rfl
        obtain ⟨_, hrow_is, hker⟩ := hrowRep_ker k hkC
        refine ⟨rowRep k, hrow_is, ?_⟩
        rw [← hker, ← rankOneProj_range (uq k) (fq k) hne, ← hQ_eq', hsame]
      · rintro ⟨i, hi_row, rfl⟩
        have hiC : i ∈ C := (hinC_iff i).mp (hrow_inC i hi_row).1
        obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne i hiC
        refine ⟨Q_sub i, hfactorAct_mem i hiC, ?_, ?_⟩
        · rw [hQ_eq']; exact rankOneProj_isCorankOneProj _ _ _
        · rw [hQ_eq', rankOneProj_range]
    have hT_nz : ∀ i j : Fin m, isRow i = true → isCol j = true →
        (fq i (uq j) ≠ 0 ↔ T i j ≠ 0) := by
      intro i j hi hj
      have hiC := (hinC_iff i).mp (hrow_inC i hi).1
      have hjC := (hinC_iff j).mp (hcol_inC j hj).1
      rw [hfq_uq i hiC j hjC]
      exact not_congr Rat.cast_eq_zero
    have hQ_inC_primal : ∀ k : Fin m, inC k = true → Q_sub k ∈ factorAct ∧
        ∃ j i : Fin m, isCol j = true ∧ isRow i = true ∧ colRep k = j ∧ rowRep k = i ∧
        ∃ hne : fq i (uq j) ≠ 0, Q_sub k = rankOneProj (uq j) (fq i) hne := by
      intro k hk_inC
      have hkC := (hinC_iff k).mp hk_inC
      obtain ⟨_, hcol_is, hsp⟩ := hcolRep_span k hkC
      obtain ⟨_, hrow_is, hker⟩ := hrowRep_ker k hkC
      obtain ⟨hne_k, hQ_k⟩ := hQ_sub_rankOne k hkC
      have hPproj : IsCorankOneProj (Q_sub k) := by
        rw [hQ_k]; exact rankOneProj_isCorankOneProj _ _ _
      have hPker : LinearMap.ker (Q_sub k) = Submodule.span ℝ {uq (colRep k)} := by
        rw [hQ_k, rankOneProj_ker, hsp]
      have hPrange : LinearMap.range (Q_sub k) = LinearMap.ker (fq (rowRep k)) := by
        rw [hQ_k, rankOneProj_range, hker]
      have hne_rep : fq (rowRep k) (uq (colRep k)) ≠ 0 := by
        intro h0
        have hmem : uq (colRep k) ∈ LinearMap.ker (fq (rowRep k)) := LinearMap.mem_ker.mpr h0
        rw [← hPrange, hQ_k, rankOneProj_range, LinearMap.mem_ker] at hmem
        have hu_mem : uq k ∈ Submodule.span ℝ {uq (colRep k)} := by
          rw [← hPker, hQ_k, rankOneProj_ker]; exact Submodule.subset_span (Set.mem_singleton _)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
        exact hne_k (by rw [← hc, map_smul, hmem, smul_zero])
      refine ⟨hfactorAct_mem k hkC, colRep k, rowRep k, hcol_is, hrow_is, rfl, rfl, hne_rep,
        corankOne_eq_rankOneProj' hPproj hne_rep hPker hPrange⟩
    have hG_sup_primal : ∀ R ∈ factorAct, IsCorankOneProj R →
        ∃ k : Fin m, inC k = true ∧ Q_sub k = R := by
      rintro R ⟨i, hiC, hiW, hiZ, rfl⟩ _
      exact ⟨i, (hinC_iff i).mpr hiC, rfl⟩
    by_cases hsp : isKernelSparseInC T inC = true
    · have hker_sparse : ∀ j : Fin m, isCol j = true →
          ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length ≤ 2 := by
        simp only [isKernelSparseInC, decide_eq_true_eq] at hsp
        exact hsp
      have hcomp_eq : componentWord P r = buildSparsePrimalWord T colRep rowRep isCol isRow inC := by
        dsimp only [componentWord]
        change (if isKernelSparseInC T inC then _ else _) = _
        rw [if_pos hsp]
      rw [hcomp_eq]
      obtain ⟨hw_inC, hw_len, hw_rank⟩ := buildSparsePrimalWord_optimal hfactor_G hfactor_fin
        hfactor_irred hdim_ge2 T colRep rowRep isCol isRow inC Q_sub uq fq
        hu_ne hf_ne hker_dist himg_dist hocc_ker hocc_img hT_nz hker_sparse
        hQ_inC_primal hG_sup_primal
      exact hwrap _ hw_inC ⟨hw_len, hw_rank⟩
    · have hcomp_eq : componentWord P r =
          (buildSparsePrimalWord (fun a b => T b a) rowRep colRep isRow isCol inC).reverse := by
        dsimp only [componentWord]
        change (if isKernelSparseInC T inC then _ else _) = _
        rw [if_neg hsp]
      let TG_p : TransverseGraph (W ⧸ Z') :=
        { KerIdx := {j : Fin m // isCol j = true}
          ImgIdx := {i : Fin m // isRow i = true}
          kerVec := fun j => uq j.1
          imgFunc := fun i => fq i.1
          kerVec_ne_zero := fun j => hu_ne j.1 j.2
          imgFunc_ne_zero := fun i => hf_ne i.1 i.2
          ker_distinct := fun j₁ j₂ h => Subtype.ext (hker_dist j₁.1 j₂.1 j₁.2 j₂.2 h)
          img_distinct := fun i₁ i₂ h => Subtype.ext (himg_dist i₁.1 i₂.1 i₁.2 i₂.2 h) }
      have hTG_p : IsTransverseGraphOf TG_p factorAct := by
        constructor
        · intro L; rw [hocc_ker]; exact ⟨fun ⟨j, hj, hL⟩ => ⟨⟨j, hj⟩, hL⟩, fun ⟨j, hL⟩ => ⟨j.1, j.2, hL⟩⟩
        · intro H; rw [hocc_img]; exact ⟨fun ⟨i, hi, hH⟩ => ⟨⟨i, hi⟩, hH⟩, fun ⟨i, hH⟩ => ⟨i.1, i.2, hH⟩⟩
      have hkerDeg_eq_p : ∀ j : TG_p.KerIdx, kerDegInC T inC j.1 = TG_p.kerDeg j := by
        intro j
        unfold kerDegInC TransverseGraph.kerDeg
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
        refine Finset.card_bij (fun i hi => ⟨i, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              Bool.and_eq_true] at hi
            exact hi.1⟩) ?_ ?_ ?_
        · intro i hi
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq] at hi
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hT_nz i j.1 hi.1 j.2).mpr hi.2⟩
        · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
        · rintro ⟨i, hi_row⟩ hi
          rw [Finset.mem_filter] at hi
          refine ⟨i, ?_, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hi_row, (hT_nz i j.1 hi_row j.2).mp hi.2⟩
      have himgDeg_eq_p : ∀ i : TG_p.ImgIdx, imgDegInC T inC i.1 = TG_p.imgDeg i := by
        intro i
        unfold imgDegInC TransverseGraph.imgDeg
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
        refine Finset.card_bij (fun j hj => ⟨j, by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              Bool.and_eq_true] at hj
            exact hj.1⟩) ?_ ?_ ?_
        · intro j hj
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq] at hj
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hT_nz i.1 j i.2 hj.1).mpr hj.2⟩
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · rintro ⟨j, hj_col⟩ hj
          rw [Finset.mem_filter] at hj
          refine ⟨j, ?_, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hj_col, (hT_nz i.1 j i.2 hj_col).mp hj.2⟩
      have hnot_ker : ¬ ∀ j : TG_p.KerIdx, TG_p.kerDeg j ≤ 2 := by
        intro hall
        apply hsp
        simp only [isKernelSparseInC, decide_eq_true_eq]
        intro j hj
        rw [hkerDeg_eq_p ⟨j, hj⟩]
        exact hall ⟨j, hj⟩
      have himg_le2 : ∀ i : TG_p.ImgIdx, TG_p.imgDeg i ≤ 2 :=
        (lemma_2_one_side_degree_le_two hfactor_G hfactor_fin hfactor_irred hdim_ge2 hTG_p).resolve_left
          hnot_ker
      have hG_dual : ∀ R ∈ dualSet factorAct, IsAllowedGen R := by
        rintro R ⟨P₀, hP₀, rfl⟩
        rcases hfactor_G P₀ hP₀ with rfl | hP₀_proj
        · left; exact dualEnd_one
        · right; exact dualEnd_isCorankOneProj hP₀_proj
      have hfin_dual : Set.Finite (GenMonoid (dualSet factorAct) :
          Set (Module.End ℝ (Module.Dual ℝ (W ⧸ Z')))) := by
        have himg : (GenMonoid (dualSet factorAct) :
            Set (Module.End ℝ (Module.Dual ℝ (W ⧸ Z')))) =
            dualEnd '' (GenMonoid factorAct : Set (Module.End ℝ (W ⧸ Z'))) := by
          ext M
          constructor
          · intro hM
            change M ∈ GenMonoid (dualSet factorAct) at hM
            obtain ⟨w', hw', rfl⟩ := exists_word_of_mem_genMonoid hM
            have hlift : ∃ w : List (Module.End ℝ (W ⧸ Z')),
                (∀ P₀ ∈ w, P₀ ∈ factorAct) ∧ w.map dualEnd = w' := by
              clear hM
              induction w' with
              | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
              | cons R₀ w' ih =>
                obtain ⟨P₀, hP₀, rfl⟩ := hw' R₀ List.mem_cons_self
                obtain ⟨w, hw, hwmap⟩ := ih (fun S hS => hw' S (List.mem_cons_of_mem _ hS))
                exact ⟨P₀ :: w, fun S hS => by
                  rcases List.mem_cons.mp hS with rfl | hS'
                  · exact hP₀
                  · exact hw S hS',
                  by simp [hwmap]⟩
            obtain ⟨w, hwG, rfl⟩ := hlift
            refine ⟨evalWord w.reverse, evalWord_mem_genMonoid fun P₀ hP₀ =>
              hwG P₀ (List.mem_reverse.mp hP₀), ?_⟩
            rw [dualEnd_evalWord, List.reverse_reverse]
          · rintro ⟨M₀, hM₀, rfl⟩
            exact mem_genMonoid_dualSet_iff.mpr hM₀
        rw [himg]
        exact hfactor_fin.image dualEnd
      have hirr_dual : IsIrreducibleAct (dualSet factorAct) :=
        (isIrreducibleAct_dualSet_iff factorAct).mpr hfactor_irred
      have hdim_dual : 2 ≤ Module.finrank ℝ (Module.Dual ℝ (W ⧸ Z')) := by
        rw [Subspace.dual_finrank_eq]; exact hdim_ge2
      let fq_vec : Fin m → Module.Dual ℝ (W ⧸ Z') := fq
      let uq_eval : Fin m → Module.Dual ℝ (Module.Dual ℝ (W ⧸ Z')) :=
        fun j => Module.Dual.eval ℝ (W ⧸ Z') (uq j)
      have hsep_fq : ∀ q : W ⧸ Z', (∀ i ∈ C, fq i q = 0) → q = 0 := by
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨x.2, (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr fun hi => ?_⟩
          rw [LinearMap.mem_ker]
          have hqi := hq i hi
          simpa [fq, dif_pos hi] using hqi
      have hu_ne_dual : ∀ i : Fin m, isRow i = true → fq_vec i ≠ 0 := hf_ne
      have hf_ne_dual : ∀ j : Fin m, isCol j = true → uq_eval j ≠ 0 := by
        intro j hj h0
        apply hu_ne j hj
        apply hsep_fq
        intro i hi
        have hev := congrFun (congrArg DFunLike.coe h0) (fq i)
        simpa [uq_eval, Module.Dual.eval_apply] using hev
      have hker_dist_dual : ∀ i₁ i₂ : Fin m, isRow i₁ = true → isRow i₂ = true →
          Submodule.span ℝ {fq_vec i₁} = Submodule.span ℝ {fq_vec i₂} → i₁ = i₂ := by
        intro i₁ i₂ hi₁ hi₂ hsp
        apply himg_dist i₁ i₂ hi₁ hi₂
        have hmem : fq_vec i₁ ∈ Submodule.span ℝ {fq_vec i₂} := by
          rw [← hsp]; exact Submodule.subset_span (Set.mem_singleton _)
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
        dsimp only [fq_vec] at hc
        have hc0 : c ≠ 0 := fun h0 => hf_ne i₁ hi₁ (by rw [← hc, h0, zero_smul])
        ext q
        simp only [LinearMap.mem_ker, ← hc, LinearMap.smul_apply, smul_eq_mul]
        exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hc0, fun h => by rw [h, mul_zero]⟩
      have himg_dist_dual : ∀ j₁ j₂ : Fin m, isCol j₁ = true → isCol j₂ = true →
          LinearMap.ker (uq_eval j₁) = LinearMap.ker (uq_eval j₂) → j₁ = j₂ := by
        intro j₁ j₂ hj₁ hj₂ hker
        apply hker_dist j₁ j₂ hj₁ hj₂
        obtain ⟨c, hc0, hc⟩ := ker_eq_ker_smul' (hf_ne_dual j₁ hj₁) hker
        have hu_eq : uq j₂ = c • uq j₁ := by
          rw [← sub_eq_zero]
          apply hsep_fq
          intro i hi
          have hev := congrFun (congrArg DFunLike.coe hc) (fq i)
          simp only [uq_eval, Module.Dual.eval_apply, LinearMap.smul_apply, smul_eq_mul] at hev
          rw [map_sub, map_smul, smul_eq_mul, hev, sub_self]
        rw [hu_eq, span_smul_singleton_eq' hc0 (uq j₁)]
      have hocc_ker_dual : ∀ L : Submodule ℝ (Module.Dual ℝ (W ⧸ Z')),
          OccurringKernelLine (dualSet factorAct) L ↔
            ∃ i : Fin m, isRow i = true ∧ Submodule.span ℝ {fq_vec i} = L := by
        intro L
        constructor
        · rintro ⟨R, ⟨P₀, hP₀, rfl⟩, _, rfl⟩
          rcases hP₀ with ⟨k, hkC, hiW, hiZ, rfl⟩
          obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne k hkC
          have hsame : subquotientEnd inf_le_left (Q k) hiZ hiW = Q_sub k := rfl
          have hdual : dualEnd (Q_sub k) =
              rankOneProj (fq k) (Module.Dual.eval ℝ (W ⧸ Z') (uq k)) (by simpa using hne) := by
            rw [hQ_eq', dualEnd_rankOneProj' hne]
          have hker_eq : LinearMap.ker (fq (rowRep k)) = LinearMap.ker (fq k) :=
            (hrowRep_ker k hkC).2.2.symm
          obtain ⟨c, hc0, hc⟩ := ker_eq_ker_smul' (hfq_ne (rowRep k) (hrow_inC _ (hrowRep_ker k hkC).2.1 |> fun h => (hinC_iff _).mp h.1)) hker_eq
          refine ⟨rowRep k, (hrowRep_ker k hkC).2.1, ?_⟩
          rw [hsame, hdual, rankOneProj_ker, hc]
          exact (span_smul_singleton_eq' hc0 (fq (rowRep k))).symm
        · rintro ⟨i, hi_row, rfl⟩
          have hiC := (hinC_iff i).mp (hrow_inC i hi_row).1
          obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne i hiC
          refine ⟨dualEnd (Q_sub i), ⟨Q_sub i, hfactorAct_mem i hiC, rfl⟩, ?_, ?_⟩
          · exact dualEnd_isCorankOneProj (by rw [hQ_eq']; exact rankOneProj_isCorankOneProj _ _ _)
          · rw [hQ_eq', dualEnd_rankOneProj' hne, rankOneProj_ker]
      have hocc_img_dual : ∀ H : Submodule ℝ (Module.Dual ℝ (W ⧸ Z')),
          OccurringImageHyperplane (dualSet factorAct) H ↔
            ∃ j : Fin m, isCol j = true ∧ LinearMap.ker (uq_eval j) = H := by
        intro H
        constructor
        · rintro ⟨R, ⟨P₀, hP₀, rfl⟩, _, rfl⟩
          rcases hP₀ with ⟨k, hkC, hiW, hiZ, rfl⟩
          obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne k hkC
          have hsame : subquotientEnd inf_le_left (Q k) hiZ hiW = Q_sub k := rfl
          have hdual : dualEnd (Q_sub k) =
              rankOneProj (fq k) (Module.Dual.eval ℝ (W ⧸ Z') (uq k)) (by simpa using hne) := by
            rw [hQ_eq', dualEnd_rankOneProj' hne]
          have hsp_eq : Submodule.span ℝ {uq k} = Submodule.span ℝ {uq (colRep k)} :=
            (hcolRep_span k hkC).2.2
          refine ⟨colRep k, (hcolRep_span k hkC).2.1, ?_⟩
          rw [hsame, hdual, rankOneProj_range]
          exact (span_eval_ker_eq' (huq_ne k hkC) hsp_eq).symm
        · rintro ⟨j, hj_col, rfl⟩
          have hjC := (hinC_iff j).mp (hcol_inC j hj_col).1
          obtain ⟨hne, hQ_eq'⟩ := hQ_sub_rankOne j hjC
          refine ⟨dualEnd (Q_sub j), ⟨Q_sub j, hfactorAct_mem j hjC, rfl⟩, ?_, ?_⟩
          · exact dualEnd_isCorankOneProj (by rw [hQ_eq']; exact rankOneProj_isCorankOneProj _ _ _)
          · rw [hQ_eq', dualEnd_rankOneProj' hne, rankOneProj_range]
      have hT_nz_dual : ∀ j i : Fin m, isCol j = true → isRow i = true →
          (uq_eval j (fq_vec i) ≠ 0 ↔ (fun a b => T b a) j i ≠ 0) := by
        intro j i hj hi
        simp only [uq_eval, fq_vec, Module.Dual.eval_apply]
        exact hT_nz i j hi hj
      have hker_sparse_dual : ∀ i : Fin m, isRow i = true →
          ((List.finRange m).filter fun j => isCol j && decide ((fun a b => T b a) j i ≠ 0)).length ≤ 2 := by
        intro i hi
        dsimp only
        change imgDegInC T inC i ≤ 2
        rw [himgDeg_eq_p ⟨i, hi⟩]
        exact himg_le2 ⟨i, hi⟩
      have hQ_inC_dual : ∀ k : Fin m, inC k = true →
          dualEnd (Q_sub k) ∈ dualSet factorAct ∧
          ∃ i j : Fin m, isRow i = true ∧ isCol j = true ∧ rowRep k = i ∧ colRep k = j ∧
          ∃ hne : uq_eval j (fq_vec i) ≠ 0,
            dualEnd (Q_sub k) = rankOneProj (fq_vec i) (uq_eval j) hne := by
        intro k hk_inC
        obtain ⟨hmem, j, i, hj_col, hi_row, hcol_k, hrow_k, hne, hQ_eq'⟩ := hQ_inC_primal k hk_inC
        have hne' : uq_eval j (fq_vec i) ≠ 0 := by simpa [uq_eval, fq_vec, Module.Dual.eval_apply] using hne
        refine ⟨⟨Q_sub k, hmem, rfl⟩, i, j, hi_row, hj_col, hrow_k, hcol_k, hne', ?_⟩
        rw [hQ_eq', dualEnd_rankOneProj' hne]
      have hG_sup_dual : ∀ R ∈ dualSet factorAct, IsCorankOneProj R →
          ∃ k : Fin m, inC k = true ∧ dualEnd (Q_sub k) = R := by
        rintro R ⟨P₀, hP₀, rfl⟩ _
        rcases hP₀ with ⟨k, hkC, hiW, hiZ, rfl⟩
        exact ⟨k, (hinC_iff k).mpr hkC, rfl⟩
      let wDual := buildSparsePrimalWord (fun a b => T b a) rowRep colRep isRow isCol inC
      obtain ⟨hw_inC, hw_len, hw_rank⟩ := buildSparsePrimalWord_optimal hG_dual hfin_dual
        hirr_dual hdim_dual (fun a b => T b a) rowRep colRep isRow isCol inC
        (fun k => dualEnd (Q_sub k)) fq_vec uq_eval hu_ne_dual hf_ne_dual
        hker_dist_dual himg_dist_dual hocc_ker_dual hocc_img_dual hT_nz_dual hker_sparse_dual
        hQ_inC_dual hG_sup_dual
      rw [hcomp_eq]
      apply hwrap wDual.reverse (fun k hk => hw_inC k (List.mem_reverse.mp hk))
      refine ⟨?_, ?_⟩
      · rw [List.length_reverse]
        rw [minRank_dualSet, Subspace.dual_finrank_eq] at hw_len
        exact hw_len
      · rw [← linRank_dualEnd (evalWord (wDual.reverse.map Q_sub)), dualEnd_evalWord,
          ← List.map_reverse, List.reverse_reverse, List.map_map]
        change linRank (evalWord (wDual.map (fun k => dualEnd (Q_sub k)))) = minRank factorAct
        rw [hw_rank, minRank_dualSet]

/-- For a source SCC `C` whose induced action on `W / Z` generates a finite monoid,
`componentWord P r` uses only indices in `C` and induces an optimal-length word on `W / Z`
attaining `minRank` of the factor action.
*Proof hint*: If `dim(W/Z) = 1`, all rows/columns in `C` are proportional so `componentWord`
returns one index `[i₀]` dropping rank from `1` to `0`. If `dim(W/Z) ≥ 2`, `propInC_matches_subquotient`
gives a `TransverseGraph (W / Z)` matching `isColRep, isRowRep`; `lemma_2_one_side_degree_le_two`
ensures `isKernelSparseInC` holds on primal or dual; then `exists_tree_word_rank_sub_k`,
`mod2_lattice_rank_lower_bound`, and `irreducible_optimal_word_length` (with `dualEnd_evalWord`
for the dual reverse) conclude optimality! -/
lemma componentWord_optimal_on_factor {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hfin : Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))
    (r : Fin m) (hr_nonid : isIdMat (P r) = false)
    (hr_source : ∀ a : Fin m, isIdMat (P a) = false → contactReach P a r = true →
      sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ (Fin d → ℝ) :=
      Submodule.span ℝ {v | ∃ i ∈ C, v = ratVecToReal (pivotCol (P i))}
    let Z : Submodule ℝ (Fin d → ℝ) :=
      W ⊓ ⨅ i ∈ C, LinearMap.ker (ratFuncToDual (pivotRow (P i)))
    let wC := componentWord P r
    (∀ i ∈ wC, i ∈ C ∧ isIdMat (P i) = false) ∧
    ∃ (hwC_W : ∀ x ∈ W, evalWord (wC.map fun i => ratMatToEnd (P i)) x ∈ W)
      (hwC_Z : ∀ x ∈ Z, evalWord (wC.map fun i => ratMatToEnd (P i)) x ∈ Z),
      let factorAct : Set (Module.End ℝ (W ⧸ Z.comap W.subtype)) :=
        {Q | ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, ratMatToEnd (P i) x ∈ W)
          (hiZ : ∀ x ∈ Z, ratMatToEnd (P i) x ∈ Z),
          Q = subquotientEnd inf_le_left (ratMatToEnd (P i)) hiZ hiW}
      let evalQ := subquotientEnd inf_le_left
        (evalWord (wC.map fun i => ratMatToEnd (P i))) hwC_Z hwC_W
      wC.length + minRank factorAct = Module.finrank ℝ (W ⧸ Z.comap W.subtype) ∧
      linRank evalQ = minRank factorAct := by
  have hcor : ∀ i : Fin m, isIdMat (P i) = false → IsCorankOneProj (ratMatToEnd (P i)) := by
    intro i hi
    rcases hvalid.2 i with h1 | hc
    · exfalso; exact Bool.false_ne_true (hi.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
    · exact hc
  exact abstract_componentWord_optimal (P := P)
    (fun i => !isIdMat (P i)) (fun i => ratMatToEnd (P i))
    (fun i => ratVecToReal (pivotCol (P i))) (fun i => ratFuncToDual (pivotRow (P i)))
    (fun i hi => by simpa using hi)
    (fun a b _ hab => by simp only [contactArc, Bool.and_eq_true] at hab; exact hab.1.2)
    (fun i hi => (isIdMat_eq_true_iff (P i)).mp (by simpa using hi))
    (fun i hi => hcor i (by simpa using hi))
    (fun i hi => by
      have hsum := (corankOne_trace_one_and_pivot (hcor i (by simpa using hi))).2.2.2
      rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one])
    (fun i hi hne => ratMatToEnd_eq_rankOneProj (hcor i (by simpa using hi)) hne)
    (fun i j _ _ => by rw [ratFuncToDual_ratVecToReal]; rfl)
    hfin
    r (by simp [hr_nonid])
    (fun a ha hreach => hr_source a (by simpa using ha) hreach)

/-- On the quotient `ℝ^d / W` by a source SCC `C`, the remaining projections `P_a` (`a ∉ C`)
have the exact same contact array `T_{a, b}` (`a, b ∉ C`), the same `contactArc` digraph,
and the same `sccRepsList` (with `r` removed at the end of the reverse topological list).
*Proof hint*: For `a ∉ C`, `u_a + W` and `f_a` (which vanishes on `W` because `f_a(u_j) = 0` for
all `j ∈ C`) satisfy `(f_a|_quot)(u_b + W) = f_a(u_b) = T_{a, b}` (Section 5). -/
lemma quotient_contacts_unchanged {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (r : Fin m) (hr_nonid : isIdMat (P r) = false)
    (hr_source : ∀ a : Fin m, isIdMat (P a) = false → contactReach P a r = true →
      sameSCC P a r = true) :
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ (Fin d → ℝ) :=
      Submodule.span ℝ {v | ∃ i ∈ C, v = ratVecToReal (pivotCol (P i))}
    (∀ a : Fin m, a ∉ C → ∀ u ∈ W, ratFuncToDual (pivotRow (P a)) u = 0) ∧
    (∀ a b : Fin m, a ∉ C → b ∉ C →
      (contactArray P a b : ℝ) =
        ratFuncToDual (pivotRow (P a)) (ratVecToReal (pivotCol (P b)))) := by
  have hcor : ∀ i : Fin m, isIdMat (P i) = false → IsCorankOneProj (ratMatToEnd (P i)) := by
    intro i hi
    rcases hvalid.2 i with h1 | hc
    · exfalso; exact Bool.false_ne_true (hi.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
    · exact hc
  have hres := abstract_source_scc (P := P)
    (fun i => !isIdMat (P i)) (fun i => ratMatToEnd (P i))
    (fun i => ratVecToReal (pivotCol (P i))) (fun i => ratFuncToDual (pivotRow (P i)))
    (fun i hi => by simpa using hi)
    (fun a b _ hab => by simp only [contactArc, Bool.and_eq_true] at hab; exact hab.1.2)
    (fun i hi => (isIdMat_eq_true_iff (P i)).mp (by simpa using hi))
    (fun i hi => hcor i (by simpa using hi))
    (fun i hi => by
      have hsum := (corankOne_trace_one_and_pivot (hcor i (by simpa using hi))).2.2.2
      rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one])
    (fun i hi hne => ratMatToEnd_eq_rankOneProj (hcor i (by simpa using hi)) hne)
    (fun i j _ _ => by rw [ratFuncToDual_ratVecToReal]; rfl)
    r (by simp [hr_nonid])
    (fun a ha hreach => hr_source a (by simpa using ha) hreach)
  constructor
  · intro a haC u huW
    by_cases ha : isIdMat (P a) = true
    · simp [pivotRow, rawPivotRow, ha, ratFuncToDual]
    · have ha' : (!isIdMat (P a)) = true := by simp [Bool.eq_false_iff.mpr ha]
      exact hres.2.2.2.2.2.2.1 a ha' haC u huW
  · intro a b _ _
    rw [ratFuncToDual_ratVecToReal]
    rfl

/-- **Correctness of Section 5 optimal rank and word algorithm** (`optWord`, `optRank`):
For every valid finite rational input `P`, `optWord P` is a list of input-letter indices
of length `d - minRank (ratGenSet P)`, `optRank P = minRank (ratGenSet P)`, and evaluating
`optWord P` in application order attains `minRank (ratGenSet P)`.
*Proof hint*: Induction on the number of nonidentity SCCs in `sccRepsList P` (using
`predCount_strict_lt_across_scc` so the last element of `sccRepsList P` is a source SCC `r`),
applying `source_scc_invariant_and_irreducible_factor`, `componentWord_optimal_on_factor`,
`quotient_contacts_unchanged`, and the rank-additivity split argument from `Reducible.lean`
(`reducible_split_optimal_word_aux`). Note `Z` contributes only fixed directions (`P_i|_Z = 1`),
and quotient word comes first (`lQ ++ lU`, reverse topological order!). -/
private lemma sccRepsList_props {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    (sccRepsList P).Nodup ∧
    (∀ x : Fin m, x ∈ sccRepsList P ↔ isIdMat (P x) = false ∧ sccRep P x = x) ∧
    (sccRepsList P).Pairwise (fun a b => contactReach P a b = false) := by
  let base : List (Fin m) :=
    (List.finRange m).filter fun i => (!isIdMat (P i)) && decide (sccRep P i = i)
  let cmp : Fin m → Fin m → Prop := fun a b => revTopoLe P a b = true
  have : Std.Total cmp := ⟨fun a b => by
    simp only [cmp, revTopoLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rcases lt_trichotomy (predCount P a) (predCount P b) with hlt | heq | hgt
    · right; left; exact hlt
    · rcases le_total a.1 b.1 with hab | hba
      · left; right; exact ⟨heq, hab⟩
      · right; right; exact ⟨heq.symm, hba⟩
    · left; left; exact hgt⟩
  have : IsTrans (Fin m) cmp := ⟨fun a b c hab hbc => by
    simp only [cmp, revTopoLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      at hab hbc ⊢
    omega⟩
  have hperm : (sccRepsList P).Perm base := List.perm_insertionSort cmp base
  have hnd : (sccRepsList P).Nodup :=
    hperm.nodup_iff.mpr ((List.nodup_finRange m).filter _)
  have hmem : ∀ x : Fin m, x ∈ sccRepsList P ↔ isIdMat (P x) = false ∧ sccRep P x = x := by
    intro x
    rw [hperm.mem_iff]
    simp [base]
  have hpw_cmp : (sccRepsList P).Pairwise cmp := List.pairwise_insertionSort cmp base
  have combine_pw : ∀ (l : List (Fin m)), l.Nodup → l.Pairwise cmp →
      l.Pairwise (fun a b => a ≠ b ∧ cmp a b) := by
    intro l h1 h2
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp h1 with ⟨ha, ht1⟩
      rcases List.pairwise_cons.mp h2 with ⟨hc, ht2⟩
      exact List.pairwise_cons.mpr ⟨fun b hb => ⟨fun h => ha (h ▸ hb), hc b hb⟩, ih ht1 ht2⟩
  have imp_mem : ∀ (l : List (Fin m)), (∀ x ∈ l, x ∈ sccRepsList P) →
      l.Pairwise (fun a b => a ≠ b ∧ cmp a b) →
      l.Pairwise (fun a b => contactReach P a b = false) := by
    intro l hl hpw'
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.pairwise_cons.mp hpw' with ⟨ha, ht⟩
      refine List.pairwise_cons.mpr
        ⟨fun b hb => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ht⟩
      have ha_mem := hl a List.mem_cons_self
      have hb_mem := hl b (List.mem_cons_of_mem _ hb)
      have hne_ab : a ≠ b := (ha b hb).1
      have hcmp_ab : cmp a b := (ha b hb).2
      have ha_rep : sccRep P a = a := ((hmem a).mp ha_mem).2
      have hb_rep : sccRep P b = b := ((hmem b).mp hb_mem).2
      have hnsame : sameSCC P a b = false := by
        rw [Bool.eq_false_iff]
        intro hs
        exact hne_ab (ha_rep.symm.trans (((sameSCC_equiv_and_rep P).2.2 a b hs).trans hb_rep))
      rw [Bool.eq_false_iff]
      intro hreach
      have hlt := predCount_strict_lt_across_scc P hreach hnsame
      simp only [cmp, revTopoLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hcmp_ab
      omega
  exact ⟨hnd, hmem, imp_mem (sccRepsList P) (fun _ hx => hx) (combine_pw _ hnd hpw_cmp)⟩

private lemma linRank_quotientEnd_add_finrank_of_fix
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Z : Submodule ℝ V) (M : Module.End ℝ V)
    (hfix : ∀ z ∈ Z, M z = z) :
    linRank (quotientEnd Z M (fun z hz => by rw [hfix z hz]; exact hz)) + Module.finrank ℝ Z =
      linRank M := by
  have hZ_inv : ∀ z ∈ Z, M z ∈ Z := fun z hz => by rw [hfix z hz]; exact hz
  let qM : LinearMap.range M →ₗ[ℝ] V ⧸ Z := Z.mkQ.comp (LinearMap.range M).subtype
  have hqM_range : LinearMap.range qM = LinearMap.range (quotientEnd Z M hZ_inv) := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, qM]
      constructor
      · rintro ⟨⟨_, z, rfl⟩, hy⟩
        exact ⟨Submodule.Quotient.mk z, hy⟩
      · rintro ⟨q', hq'⟩
        induction q' using Submodule.Quotient.induction_on with
        | _ z =>
          exact ⟨⟨M z, z, rfl⟩, hq'⟩
  have hker_eq : (LinearMap.ker qM).map (LinearMap.range M).subtype = Z := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hv
      change Z.mkQ v.1 = 0 at hv
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
    · intro z hz
      refine ⟨⟨z, LinearMap.mem_range.mpr ⟨z, hfix z hz⟩⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Z.mkQ z = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hz
  have hker_dim : Module.finrank ℝ (LinearMap.ker qM) = Module.finrank ℝ Z := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.range M) (LinearMap.ker qM), hker_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker qM
  rw [hqM_range, hker_dim] at hrn
  exact hrn

private lemma evalWord_mem_submodule
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (w : List (Module.End ℝ V))
    (hw : ∀ P ∈ w, ∀ x ∈ W, P x ∈ W) :
    ∀ x ∈ W, evalWord w x ∈ W := by
  intro x hx
  induction w generalizing x with
  | nil => exact hx
  | cons P w ih =>
    rw [evalWord_cons, Module.End.mul_apply]
    exact ih (fun R hR => hw R (List.mem_cons_of_mem P hR)) (P x) (hw P List.mem_cons_self x hx)

private lemma quotientEnd_evalWord_list
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (w : List (Module.End ℝ V))
    (hw : ∀ P ∈ w, ∀ x ∈ W, P x ∈ W)
    (hwe : ∀ x ∈ W, evalWord w x ∈ W) :
    quotientEnd W (evalWord w) hwe =
      evalWord (w.attach.map fun ⟨P, hP⟩ => quotientEnd W P (hw P hP)) := by
  induction w with
  | nil =>
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x => simp [quotientEnd_mk]
  | cons P w ih =>
    have hw' : ∀ R ∈ w, ∀ x ∈ W, R x ∈ W := fun R hR => hw R (List.mem_cons_of_mem P hR)
    have hwe' : ∀ x ∈ W, evalWord w x ∈ W := evalWord_mem_submodule W w hw'
    have hP : ∀ x ∈ W, P x ∈ W := hw P List.mem_cons_self
    have hmul : quotientEnd W (evalWord (P :: w)) hwe =
        quotientEnd W (evalWord w) hwe' * quotientEnd W P hP := by
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x => simp [evalWord_cons, quotientEnd_mk]
    rw [hmul, ih hw' hwe']
    have hmap : ((P :: w).attach.map fun ⟨Q, hQ⟩ => quotientEnd W Q (hw Q hQ)) =
        quotientEnd W P hP :: (w.attach.map fun ⟨Q, hQ⟩ => quotientEnd W Q (hw' Q hQ)) := by
      simp [List.attach_cons, List.map_map, Function.comp_def]
    rw [hmap, evalWord_cons]

private lemma evalWord_restrict_list
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) (w : List (Module.End ℝ V))
    (hw : ∀ P ∈ w, ∀ x ∈ W, P x ∈ W)
    (hwe : ∀ x ∈ W, evalWord w x ∈ W) :
    (evalWord w).restrict hwe =
      evalWord (w.attach.map fun ⟨P, hP⟩ => P.restrict (hw P hP)) := by
  induction w with
  | nil =>
    ext x
    simp
  | cons P w ih =>
    have hw' : ∀ R ∈ w, ∀ x ∈ W, R x ∈ W := fun R hR => hw R (List.mem_cons_of_mem P hR)
    have hwe' : ∀ x ∈ W, evalWord w x ∈ W := evalWord_mem_submodule W w hw'
    have hP : ∀ x ∈ W, P x ∈ W := hw P List.mem_cons_self
    have hmul : (evalWord (P :: w)).restrict hwe =
        (evalWord w).restrict hwe' * P.restrict hP := by
      ext x
      simp [evalWord_cons]
    rw [hmul, ih hw' hwe']
    have hmap : ((P :: w).attach.map fun ⟨Q, hQ⟩ => Q.restrict (hw Q hQ)) =
        P.restrict hP :: (w.attach.map fun ⟨Q, hQ⟩ => Q.restrict (hw' Q hQ)) := by
      simp [List.attach_cons, List.map_map, Function.comp_def]
    rw [hmap, evalWord_cons]

private lemma reducible_one_step_split
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (W : Submodule ℝ V)
    (hW_inv : ∀ P ∈ G, ∀ x ∈ W, P x ∈ W)
    (lQ lU : List (Module.End ℝ V))
    (hlQ_mem : ∀ P ∈ lQ, P ∈ G)
    (hlU_mem : ∀ P ∈ lU, P ∈ G ∧ ∀ h : ∀ x ∈ W, P x ∈ W, quotientEnd W P h = 1)
    (G_Q : Set (Module.End ℝ (V ⧸ W)))
    (hGQ_eq : G_Q = {R | ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h})
    (G_W : Set (Module.End ℝ W))
    (hGW_eq : G_W = {R | ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h})
    (hlQ_opt : ∃ hQ_eval : ∀ x ∈ W, evalWord lQ x ∈ W,
      lQ.length + minRank G_Q = Module.finrank ℝ (V ⧸ W) ∧
      linRank (quotientEnd W (evalWord lQ) hQ_eval) = minRank G_Q)
    (hlU_opt : ∃ hU_eval : ∀ x ∈ W, evalWord lU x ∈ W,
      lU.length + minRank G_W = Module.finrank ℝ W ∧
      linRank ((evalWord lU).restrict hU_eval) = minRank G_W) :
    (lQ ++ lU).length + minRank G = Module.finrank ℝ V ∧
    linRank (evalWord (lQ ++ lU)) = minRank G := by
  subst hGQ_eq hGW_eq
  obtain ⟨hQ_we, hlQ_len, hlQ_rank⟩ := hlQ_opt
  obtain ⟨hU_we, hlU_len, hlU_rank⟩ := hlU_opt
  have hgen_inv : ∀ M ∈ GenMonoid G, ∀ x ∈ W, M x ∈ W := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem P hP => exact hW_inv P hP
    | one => intro x hx; exact hx
    | mul A B _ _ ihA ihB => intro x hx; exact ihA _ (ihB x hx)
  have hmin_ge : minRank {R : Module.End ℝ (V ⧸ W) |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} +
      minRank {R : Module.End ℝ W |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} ≤ minRank G := by
    obtain ⟨M, hM, hMrank⟩ := exists_mem_genMonoid_linRank_eq_minRank G
    have hM_inv : ∀ x ∈ W, M x ∈ W := hgen_inv M hM
    let MQ : Module.End ℝ (V ⧸ W) := quotientEnd W M hM_inv
    let MW : Module.End ℝ W := M.restrict hM_inv
    obtain ⟨w, hw, hMw⟩ := exists_word_of_mem_genMonoid hM
    have hw_inv : ∀ P ∈ w, ∀ x ∈ W, P x ∈ W := fun P hP => hW_inv P (hw P hP)
    have hMQ_mem : MQ ∈ GenMonoid {R : Module.End ℝ (V ⧸ W) |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} := by
      have hM_inv' : ∀ x ∈ W, evalWord w x ∈ W := by rw [hMw]; exact hM_inv
      have heq : MQ = quotientEnd W (evalWord w) hM_inv' := by
        apply LinearMap.ext; intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x => simp [MQ, hMw]
      rw [heq, quotientEnd_evalWord_list W w hw_inv hM_inv']
      apply evalWord_mem_genMonoid
      intro R hR
      rw [List.mem_map] at hR
      obtain ⟨⟨P, hPw⟩, _, rfl⟩ := hR
      exact ⟨P, hw P hPw, hw_inv P hPw, rfl⟩
    have hMW_mem : MW ∈ GenMonoid {R : Module.End ℝ W |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} := by
      have hM_inv' : ∀ x ∈ W, evalWord w x ∈ W := by rw [hMw]; exact hM_inv
      have heq : MW = (evalWord w).restrict hM_inv' := by
        ext x; simp [MW, hMw]
      rw [heq, evalWord_restrict_list W w hw_inv hM_inv']
      apply evalWord_mem_genMonoid
      intro R hR
      rw [List.mem_map] at hR
      obtain ⟨⟨P, hPw⟩, _, rfl⟩ := hR
      exact ⟨P, hw P hPw, hw_inv P hPw, rfl⟩
    have hMQ_lb := minRank_le hMQ_mem
    have hMW_lb := minRank_le hMW_mem
    have hrank_add : linRank MQ + linRank MW ≤ linRank M := by
      let compM : LinearMap.range M →ₗ[ℝ] V ⧸ W := W.mkQ.comp (LinearMap.range M).subtype
      have hcomp_range : LinearMap.range compM = LinearMap.range MQ := by
        ext q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, compM, MQ]
          constructor
          · rintro ⟨⟨_, z, rfl⟩, hy⟩
            exact ⟨Submodule.Quotient.mk z, hy⟩
          · rintro ⟨q', hq'⟩
            induction q' using Submodule.Quotient.induction_on with
            | _ z => exact ⟨⟨M z, z, rfl⟩, hq'⟩
      have hker_fin : Module.finrank ℝ (LinearMap.range MW) ≤
          Module.finrank ℝ (LinearMap.ker compM) := by
        let incW : LinearMap.range MW →ₗ[ℝ] LinearMap.ker compM :=
          { toFun := fun v =>
              ⟨⟨v.1.1, by
                  obtain ⟨x, hx⟩ := v.2
                  have hxv : (MW x).1 = v.1.1 := congrArg Subtype.val hx
                  rw [← hxv]; exact ⟨x.1, rfl⟩⟩,
                by
                  rw [LinearMap.mem_ker]
                  change W.mkQ v.1.1 = 0
                  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                  exact v.1.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective incW := by
          intro a b hab
          ext1; ext1
          exact congrArg (fun z : LinearMap.ker compM => (z.1 : V)) hab
        exact incW.finrank_le_finrank_of_injective hinj
      have hrn_comp := LinearMap.finrank_range_add_finrank_ker compM
      rw [hcomp_range] at hrn_comp
      change linRank MQ + Module.finrank ℝ (LinearMap.ker compM) = linRank M at hrn_comp
      change linRank MW ≤ Module.finrank ℝ (LinearMap.ker compM) at hker_fin
      omega
    omega
  let w := lQ ++ lU
  have hw_mem : ∀ P ∈ w, P ∈ G := by
    intro P hP
    rcases List.mem_append.mp hP with h | h
    · exact hlQ_mem P h
    · exact (hlU_mem P h).1
  have hmin_le : minRank G ≤ linRank (evalWord w) :=
    minRank_le (evalWord_mem_genMonoid hw_mem)
  have hrank_ub : linRank (evalWord w) ≤
      minRank {R : Module.End ℝ (V ⧸ W) |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} +
      minRank {R : Module.End ℝ W |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} := by
    let E_Q : Module.End ℝ V := evalWord lQ
    let E_U : Module.End ℝ V := evalWord lU
    have hE_eq : evalWord w = E_U * E_Q := evalWord_append lQ lU
    let R_Q := LinearMap.range E_Q
    let qW : R_Q →ₗ[ℝ] V ⧸ W := W.mkQ.comp R_Q.subtype
    have hqW_range : LinearMap.range qW ≤ LinearMap.range (quotientEnd W E_Q hQ_we) := by
      rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
      change W.mkQ (E_Q y) ∈ LinearMap.range (quotientEnd W E_Q hQ_we)
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    have hqW_range_dim : Module.finrank ℝ (LinearMap.range qW) ≤
        minRank {R : Module.End ℝ (V ⧸ W) |
          ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} := by
      rw [← hlQ_rank]
      exact Submodule.finrank_mono hqW_range
    let rEU : R_Q →ₗ[ℝ] V := E_U.comp R_Q.subtype
    have hrEU_range : LinearMap.range rEU = LinearMap.range (evalWord w) := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, rEU]
      constructor
      · rintro ⟨⟨_, y, rfl⟩, rfl⟩; exact ⟨y, by rw [hE_eq]; rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨⟨E_Q y, y, rfl⟩, by rw [hE_eq]; rfl⟩
    let K : Submodule ℝ R_Q := LinearMap.ker qW
    let phi : R_Q →ₗ[ℝ] (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) :=
      ((K.map rEU).comap (LinearMap.range rEU).subtype).mkQ.comp rEU.rangeRestrict
    have hphi_surj : Function.Surjective phi :=
      (Submodule.mkQ_surjective _).comp rEU.surjective_rangeRestrict
    have hK_le_ker_phi : K ≤ LinearMap.ker phi := by
      intro v hv
      rw [LinearMap.mem_ker]
      change ((K.map rEU).comap (LinearMap.range rEU).subtype).mkQ (rEU.rangeRestrict v) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact ⟨v, hv, rfl⟩
    let psi : (R_Q ⧸ K) →ₗ[ℝ]
        (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) :=
      K.liftQ phi hK_le_ker_phi
    have hpsi_surj : Function.Surjective psi := by
      intro y
      obtain ⟨v, rfl⟩ := hphi_surj y
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hdim_quot_le :
        Module.finrank ℝ (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) ≤
          Module.finrank ℝ (R_Q ⧸ K) :=
      LinearMap.finrank_le_finrank_of_surjective hpsi_surj
    have hdim_WK : Module.finrank ℝ (R_Q ⧸ K) = Module.finrank ℝ (LinearMap.range qW) :=
      LinearEquiv.finrank_eq qW.quotKerEquivRange
    have hKmap_le : K.map rEU ≤ (LinearMap.range (E_U.restrict hU_we)).map W.subtype := by
      rintro _ ⟨v, hv, rfl⟩
      have hvW : v.1 ∈ W := by
        have h0 : qW v = 0 := LinearMap.mem_ker.mp hv
        change W.mkQ v.1 = 0 at h0
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact ⟨(E_U.restrict hU_we) ⟨v.1, hvW⟩, ⟨⟨v.1, hvW⟩, rfl⟩, rfl⟩
    have hKmap_dim : Module.finrank ℝ ((K.map rEU).comap (LinearMap.range rEU).subtype) ≤
        minRank {R : Module.End ℝ W |
          ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} := by
      have h1 : Module.finrank ℝ ((K.map rEU).comap (LinearMap.range rEU).subtype) =
          Module.finrank ℝ (K.map rEU) := by
        have hle : K.map rEU ≤ LinearMap.range rEU := by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
        exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
      have h2 : Module.finrank ℝ (K.map rEU) ≤
          Module.finrank ℝ ((LinearMap.range (E_U.restrict hU_we)).map W.subtype) :=
        Submodule.finrank_mono hKmap_le
      have h3 : Module.finrank ℝ ((LinearMap.range (E_U.restrict hU_we)).map W.subtype) =
          Module.finrank ℝ (LinearMap.range (E_U.restrict hU_we)) :=
        Submodule.finrank_map_subtype_eq W (LinearMap.range (E_U.restrict hU_we))
      rw [h1]
      have h4 : Module.finrank ℝ (LinearMap.range (E_U.restrict hU_we)) =
          minRank {R : Module.End ℝ W |
            ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} := hlU_rank
      omega
    have hrn_rEU :=
      ((K.map rEU).comap (LinearMap.range rEU).subtype).finrank_quotient_add_finrank
    unfold linRank
    rw [← hrEU_range]
    omega
  have hrank_eq : linRank (evalWord w) = minRank G := by omega
  have hw_len_lb : Module.finrank ℝ V ≤ linRank (evalWord w) + w.length :=
    evalWord_rank_lower_bound (fun P hP => hG P (hw_mem P hP))
  have hdim_split := Submodule.finrank_quotient_add_finrank W
  have hlen_w : w.length = lQ.length + lU.length := List.length_append
  have hsum : w.length + (minRank {R : Module.End ℝ (V ⧸ W) |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} +
      minRank {R : Module.End ℝ W |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h}) = Module.finrank ℝ V := by
    rw [hlen_w, ← hdim_split, ← hlQ_len, ← hlU_len]
    ring
  have hmin_eq : minRank G =
      minRank {R : Module.End ℝ (V ⧸ W) |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = quotientEnd W P h} +
      minRank {R : Module.End ℝ W |
        ∃ P ∈ G, ∃ h : ∀ x ∈ W, P x ∈ W, R = P.restrict h} := by omega
  have hw_len_exact : (lQ ++ lU).length + minRank G = Module.finrank ℝ V := by
    change w.length + minRank G = Module.finrank ℝ V
    rw [hmin_eq]
    exact hsum
  refine ⟨hw_len_exact, hrank_eq⟩

private lemma optWord_inductive {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ}
    (reps : List (Fin m)) :
    ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (rem : Fin m → Bool) (Q : Fin m → Module.End ℝ V)
      (u : Fin m → V) (f : Fin m → Module.Dual ℝ V),
      (∀ i : Fin m, rem i = true → isIdMat (P i) = false) →
      (∀ a b : Fin m, rem a = true → contactArc P a b = true → rem b = true) →
      (∀ i : Fin m, rem i = false → Q i = 1) →
      (∀ i : Fin m, rem i = true → IsCorankOneProj (Q i)) →
      (∀ i : Fin m, rem i = true → f i (u i) = 1) →
      (∀ i : Fin m, rem i = true → ∀ hne : f i (u i) ≠ 0, Q i = rankOneProj (u i) (f i) hne) →
      (∀ i j : Fin m, rem i = true → rem j = true → (contactArray P i j : ℝ) = f i (u j)) →
      Set.Finite (GenMonoid (Set.range Q) : Set (Module.End ℝ V)) →
      reps.Nodup →
      (∀ x : Fin m, x ∈ reps ↔ rem x = true ∧ sccRep P x = x) →
      reps.Pairwise (fun a b => contactReach P a b = false) →
      (reps.flatMap (componentWord P)).length + minRank (Set.range Q) = Module.finrank ℝ V ∧
      linRank (evalWord ((reps.flatMap (componentWord P)).map Q)) = minRank (Set.range Q) := by
  induction reps using List.reverseRecOn with
  | nil =>
    intro V _ _ _ rem Q u f _ hrem_sink hQ_id _ _ _ _ _ _ hreps_mem _
    have hrem_all_false : ∀ i : Fin m, rem i = false := by
      intro i
      rw [Bool.eq_false_iff]
      intro hrem_i
      have hreach_i_rep : contactReach P i (sccRep P i) = true := by
        have hs := (sameSCC_equiv_and_rep P).2.1 i
        simp only [sameSCC, Bool.and_eq_true] at hs
        exact hs.1
      have hdi : DiReach (fun a b => contactArc P a b = true) i (sccRep P i) :=
        (contactReach_iff_diReach P i (sccRep P i)).mp hreach_i_rep
      have hrem_rep : rem (sccRep P i) = true := by
        have hrem_path : ∀ b, DiReach (fun a b => contactArc P a b = true) i b → rem b = true := by
          intro b hb
          induction hb with
          | refl => exact hrem_i
          | tail _ hbc ih => exact hrem_sink _ _ ih hbc
        exact hrem_path (sccRep P i) hdi
      have hrep_idem : sccRep P (sccRep P i) = sccRep P i :=
        (sameSCC_equiv_and_rep P).2.2 (sccRep P i) i
          ((sameSCC_equiv_and_rep P).1.symm ((sameSCC_equiv_and_rep P).2.1 i))
      have hmem_nil : sccRep P i ∈ ([] : List (Fin m)) :=
        (hreps_mem (sccRep P i)).mpr ⟨hrem_rep, hrep_idem⟩
      simp at hmem_nil
    have hQ_all_1 : ∀ i : Fin m, Q i = 1 := fun i => hQ_id i (hrem_all_false i)
    have hgen_sub1 : (GenMonoid (Set.range Q) : Set (Module.End ℝ V)) ⊆ {1} := by
      intro M hM
      change M ∈ GenMonoid (Set.range Q) at hM
      induction hM using Submonoid.closure_induction with
      | mem R hR =>
        obtain ⟨i, rfl⟩ := hR
        rw [hQ_all_1 i, Set.mem_singleton_iff]
      | one => exact Set.mem_singleton 1
      | mul A B _ _ ihA ihB =>
        rw [Set.mem_singleton_iff] at ihA ihB ⊢
        rw [ihA, ihB, mul_one]
    have hmin_eq : minRank (Set.range Q) = Module.finrank ℝ V := by
      apply le_antisymm (minRank_le_dim (Set.range Q))
      obtain ⟨M, hM, hMrank⟩ := exists_mem_genMonoid_linRank_eq_minRank (Set.range Q)
      have hM1 : M = 1 := Set.mem_singleton_iff.mp (hgen_sub1 hM)
      rw [← hMrank, hM1, linRank_one]
    simp [hmin_eq, linRank_one]
  | append_singleton reps' r ih =>
    intro V _ _ _ rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor hfu hQ_eq hT_eq hfin
      hreps_nd hreps_mem hreps_pw
    have hr_mem : r ∈ reps' ++ [r] := by simp
    obtain ⟨hrem_r, hr_rep⟩ := (hreps_mem r).mp hr_mem
    have hr_nmem : r ∉ reps' := by
      intro hr'
      have hnd_rev := hreps_nd
      rw [← List.nodup_reverse, List.reverse_append] at hnd_rev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.nodup_cons, List.mem_reverse] at hnd_rev
      exact hnd_rev.1 hr'
    have hreps'_nd : reps'.Nodup := (List.nodup_append.mp hreps_nd).1
    have hreps'_pw : reps'.Pairwise (fun a b => contactReach P a b = false) :=
      (List.pairwise_append.mp hreps_pw).1
    have hr_after : ∀ x ∈ reps', contactReach P x r = false := by
      intro x hx
      exact (List.pairwise_append.mp hreps_pw).2.2 x hx r List.mem_cons_self
    have hr_source : ∀ a : Fin m, rem a = true → contactReach P a r = true →
        sameSCC P a r = true := by
      intro a hrem_a har
      let sa := sccRep P a
      have hsame_a : sameSCC P a sa = true := (sameSCC_equiv_and_rep P).2.1 a
      have hreach_a_sa : contactReach P a sa = true := by
        simp only [sameSCC, Bool.and_eq_true] at hsame_a; exact hsame_a.1
      have hreach_sa_a : contactReach P sa a = true := by
        simp only [sameSCC, Bool.and_eq_true] at hsame_a; exact hsame_a.2
      have hrem_sa : rem sa = true := by
        have hrem_path : ∀ b, DiReach (fun a b => contactArc P a b = true) a b → rem b = true := by
          intro b hb
          induction hb with
          | refl => exact hrem_a
          | tail _ hbc ih => exact hrem_sink _ _ ih hbc
        exact hrem_path sa ((contactReach_iff_diReach P a sa).mp hreach_a_sa)
      have hsa_rep : sccRep P sa = sa :=
        (sameSCC_equiv_and_rep P).2.2 sa a ((sameSCC_equiv_and_rep P).1.symm hsame_a)
      have hsa_mem : sa ∈ reps' ++ [r] := (hreps_mem sa).mpr ⟨hrem_sa, hsa_rep⟩
      rcases List.mem_append.mp hsa_mem with hsa' | hsa_r
      · exfalso
        have hfalse := hr_after sa hsa'
        have hreach_sa_r : contactReach P sa r = true := by
          rw [contactReach_iff_diReach]
          exact Relation.ReflTransGen.trans
            ((contactReach_iff_diReach P sa a).mp hreach_sa_a)
            ((contactReach_iff_diReach P a r).mp har)
        rw [hfalse] at hreach_sa_r
        exact Bool.false_ne_true hreach_sa_r
      · have hsa_eq : sa = r := List.mem_singleton.mp hsa_r
        rw [← hsa_eq]
        exact hsame_a
    let C : Set (Fin m) := {i | sameSCC P r i = true}
    let W : Submodule ℝ V := Submodule.span ℝ {v | ∃ i ∈ C, v = u i}
    let Z : Submodule ℝ V := W ⊓ ⨅ i ∈ C, LinearMap.ker (f i)
    have hscc_res := abstract_source_scc rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor hfu hQ_eq hT_eq
      r hrem_r hr_source
    obtain ⟨hC_rem, hW_inv, hZ_inv, ha_fix_W, hi_diff_W, hi_fix_Z, hfa_W, _⟩ := hscc_res
    let rem' : Fin m → Bool := fun i => rem i && !sameSCC P r i
    let Q' : Fin m → Module.End ℝ (V ⧸ W) := fun i => quotientEnd W (Q i) (hW_inv i)
    let u' : Fin m → V ⧸ W := fun i => Submodule.Quotient.mk (u i)
    have hf_ker_W : ∀ i : Fin m, rem' i = true → ∀ x ∈ W, f i x = 0 := by
      intro i hi x hx
      simp only [rem', Bool.and_eq_true, Bool.not_eq_true'] at hi
      exact hfa_W i hi.1 (by simp only [Set.mem_ofPred_eq]; rw [hi.2]; exact Bool.false_ne_true) x hx
    let f' : Fin m → Module.Dual ℝ (V ⧸ W) := fun i =>
      if hi : rem' i = true then
        W.liftQ (f i) (fun x hx => LinearMap.mem_ker.mpr (hf_ker_W i hi x hx))
      else 0
    have hrem'_nonid : ∀ i : Fin m, rem' i = true → isIdMat (P i) = false := fun i hi => by
      simp only [rem', Bool.and_eq_true] at hi
      exact hrem_nonid i hi.1
    have hrem'_sink : ∀ a b : Fin m, rem' a = true → contactArc P a b = true → rem' b = true := by
      intro a b ha hab
      simp only [rem', Bool.and_eq_true, Bool.not_eq_true'] at ha ⊢
      refine ⟨hrem_sink a b ha.1 hab, ?_⟩
      by_contra hb_t
      have hb_true : sameSCC P r b = true := Bool.eq_true_of_not_eq_false hb_t
      have hbr : contactReach P b r = true := by
        simp only [sameSCC, Bool.and_eq_true] at hb_true; exact hb_true.2
      have har : contactReach P a r = true := by
        rw [contactReach_iff_diReach]
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hab)
          ((contactReach_iff_diReach P b r).mp hbr)
      have hsame_ar : sameSCC P a r = true := hr_source a ha.1 har
      have hsame_ra : sameSCC P r a = true := (sameSCC_equiv_and_rep P).1.symm hsame_ar
      rw [ha.2] at hsame_ra
      exact Bool.false_ne_true hsame_ra
    have hQ'_id : ∀ i : Fin m, rem' i = false → Q' i = 1 := by
      intro i hi
      simp only [rem', Bool.and_eq_false_iff, Bool.not_eq_false'] at hi
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [quotientEnd_mk, Module.End.one_apply]
        rcases hi with hrem_f | hC_t
        · rw [hQ_id i hrem_f, Module.End.one_apply]
        · rw [Submodule.Quotient.eq]
          exact hi_diff_W i hC_t x
    have hfu' : ∀ i : Fin m, rem' i = true → f' i (u' i) = 1 := by
      intro i hi
      have hi1 : rem i = true := by simp only [rem', Bool.and_eq_true] at hi; exact hi.1
      simp only [f', dif_pos hi, u', Submodule.liftQ_apply]
      exact hfu i hi1
    have hQ'_eq : ∀ i : Fin m, rem' i = true → ∀ hne : f' i (u' i) ≠ 0,
        Q' i = rankOneProj (u' i) (f' i) hne := by
      intro i hi hne
      have hi1 : rem i = true := by simp only [rem', Bool.and_eq_true] at hi; exact hi.1
      have hne0 : f i (u i) ≠ 0 := by rw [hfu i hi1]; exact one_ne_zero
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [quotientEnd_mk, rankOneProj_apply]
        have hfx : f' i (Submodule.Quotient.mk x) = f i x := by
          simp only [f', dif_pos hi, Submodule.liftQ_apply]
        have hfu_eq : f' i (u' i) = f i (u i) := by
          simp only [f', dif_pos hi, u', Submodule.liftQ_apply]
        rw [hfx, hfu_eq]
        change Submodule.Quotient.mk (Q i x) =
          Submodule.Quotient.mk x - (f i x / f i (u i)) • Submodule.Quotient.mk (u i)
        rw [hQ_eq i hi1 hne0, rankOneProj_apply, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_sub]
    have hQ'_cor : ∀ i : Fin m, rem' i = true → IsCorankOneProj (Q' i) := by
      intro i hi
      have hne : f' i (u' i) ≠ 0 := by rw [hfu' i hi]; exact one_ne_zero
      rw [hQ'_eq i hi hne]
      exact rankOneProj_isCorankOneProj _ _ _
    have hT'_eq : ∀ i j : Fin m, rem' i = true → rem' j = true →
        (contactArray P i j : ℝ) = f' i (u' j) := by
      intro i j hi hj
      have hi1 : rem i = true := by simp only [rem', Bool.and_eq_true] at hi; exact hi.1
      have hj1 : rem j = true := by simp only [rem', Bool.and_eq_true] at hj; exact hj.1
      simp only [f', dif_pos hi, u', Submodule.liftQ_apply]
      exact hT_eq i j hi1 hj1
    have hG_inv_W : ∀ M ∈ GenMonoid (Set.range Q), ∀ x ∈ W, M x ∈ W := by
      intro M hM
      induction hM using Submonoid.closure_induction with
      | mem R hR => obtain ⟨i, rfl⟩ := hR; exact hW_inv i
      | one => intro x hx; exact hx
      | mul A B _ _ ihA ihB => intro x hx; exact ihA _ (ihB x hx)
    have hfin' : Set.Finite (GenMonoid (Set.range Q') : Set (Module.End ℝ (V ⧸ W))) := by
      have : Finite {M : Module.End ℝ V // M ∈ GenMonoid (Set.range Q)} := hfin.to_subtype
      let liftMap : {M : Module.End ℝ V // M ∈ GenMonoid (Set.range Q)} → Module.End ℝ (V ⧸ W) :=
        fun M => quotientEnd W M.1 (hG_inv_W M.1 M.2)
      have hsub : (GenMonoid (Set.range Q') : Set (Module.End ℝ (V ⧸ W))) ⊆ Set.range liftMap := by
        intro R hR
        change R ∈ GenMonoid (Set.range Q') at hR
        induction hR using Submonoid.closure_induction with
        | mem S hS =>
          obtain ⟨i, rfl⟩ := hS
          refine ⟨⟨Q i, Submonoid.subset_closure ⟨i, rfl⟩⟩, ?_⟩
          rfl
        | one =>
          refine ⟨⟨1, (GenMonoid (Set.range Q)).one_mem⟩, ?_⟩
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | _ x => rfl
        | mul A B _ _ ihA ihB =>
          obtain ⟨⟨MA, hMA⟩, rfl⟩ := ihA
          obtain ⟨⟨MB, hMB⟩, rfl⟩ := ihB
          refine ⟨⟨MA * MB, (GenMonoid (Set.range Q)).mul_mem hMA hMB⟩, ?_⟩
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | _ x => rfl
      exact (Set.finite_range liftMap).subset hsub
    have hreps'_mem : ∀ x : Fin m, x ∈ reps' ↔ rem' x = true ∧ sccRep P x = x := by
      intro x
      constructor
      · intro hx
        have hmem_full : x ∈ reps' ++ [r] := List.mem_append_left [r] hx
        obtain ⟨hrem_x, hx_rep⟩ := (hreps_mem x).mp hmem_full
        have hx_ne_r : x ≠ r := fun h => hr_nmem (h ▸ hx)
        have hnsame : sameSCC P r x = false := by
          rw [Bool.eq_false_iff]
          intro hs
          exact hx_ne_r (hx_rep.symm.trans (((sameSCC_equiv_and_rep P).2.2 x r ((sameSCC_equiv_and_rep P).1.symm hs)).trans hr_rep))
        exact ⟨by simp [rem', hrem_x, hnsame], hx_rep⟩
      · rintro ⟨hrem'_x, hx_rep⟩
        simp only [rem', Bool.and_eq_true, Bool.not_eq_true'] at hrem'_x
        have hmem_full : x ∈ reps' ++ [r] := (hreps_mem x).mpr ⟨hrem'_x.1, hx_rep⟩
        rcases List.mem_append.mp hmem_full with hx' | hx_r
        · exact hx'
        · exfalso
          have hxr : x = r := List.mem_singleton.mp hx_r
          rw [hxr, (sameSCC_equiv_and_rep P).1.refl r] at hrem'_x
          exact Bool.false_ne_true hrem'_x.2.symm
    obtain ⟨hlQ_len, hlQ_rank⟩ := ih rem' Q' u' f' hrem'_nonid hrem'_sink hQ'_id hQ'_cor
      hfu' hQ'_eq hT'_eq hfin' hreps'_nd hreps'_mem hreps'_pw
    have hcomp_opt := abstract_componentWord_optimal rem Q u f hrem_nonid hrem_sink hQ_id hQ_cor
      hfu hQ_eq hT_eq hfin r hrem_r hr_source
    obtain ⟨hwC_spec, hwC_W, hwC_Z, hwC_len, hwC_rank⟩ := hcomp_opt
    let G := Set.range Q
    have hG_allowed : ∀ R ∈ G, IsAllowedGen R := by
      rintro _ ⟨i, rfl⟩
      cases hri : rem i
      · left; exact hQ_id i hri
      · right; exact hQ_cor i hri
    have hW_all : ∀ R ∈ G, ∀ x ∈ W, R x ∈ W := by rintro _ ⟨i, rfl⟩; exact hW_inv i
    let lQ_idx := reps'.flatMap (componentWord P)
    let lU_idx := componentWord P r
    let lQ := lQ_idx.map Q
    let lU := lU_idx.map Q
    have hlQ_mem : ∀ R ∈ lQ, R ∈ G := by
      intro R hR
      rw [List.mem_map] at hR
      obtain ⟨i, _, rfl⟩ := hR
      exact ⟨i, rfl⟩
    have hlU_mem : ∀ R ∈ lU, R ∈ G ∧ ∀ h : ∀ x ∈ W, R x ∈ W, quotientEnd W R h = 1 := by
      intro R hR
      rw [List.mem_map] at hR
      obtain ⟨i, hi_mem, rfl⟩ := hR
      refine ⟨⟨i, rfl⟩, fun h => ?_⟩
      have hiC := (hwC_spec i hi_mem).1
      apply LinearMap.ext; intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [quotientEnd_mk, Module.End.one_apply, Submodule.Quotient.eq]
        exact hi_diff_W i hiC x
    let G_Q : Set (Module.End ℝ (V ⧸ W)) :=
      {R | ∃ P₀ ∈ G, ∃ h : ∀ x ∈ W, P₀ x ∈ W, R = quotientEnd W P₀ h}
    let G_W : Set (Module.End ℝ W) :=
      {R | ∃ P₀ ∈ G, ∃ h : ∀ x ∈ W, P₀ x ∈ W, R = P₀.restrict h}
    have hGQ_eq : G_Q = Set.range Q' := by
      ext R
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, h, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Q i, ⟨i, rfl⟩, hW_inv i, rfl⟩
    have hlQ_opt : ∃ hQ_eval : ∀ x ∈ W, evalWord lQ x ∈ W,
        lQ.length + minRank G_Q = Module.finrank ℝ (V ⧸ W) ∧
        linRank (quotientEnd W (evalWord lQ) hQ_eval) = minRank G_Q := by
      have hQ_eval : ∀ x ∈ W, evalWord lQ x ∈ W :=
        hG_inv_W _ (evalWord_mem_genMonoid hlQ_mem)
      refine ⟨hQ_eval, ?_, ?_⟩
      · rw [List.length_map, hGQ_eq]; exact hlQ_len
      · have hq_eq_aux : ∀ (l : List (Fin m)) (hwe : ∀ x ∈ W, evalWord (l.map Q) x ∈ W),
            quotientEnd W (evalWord (l.map Q)) hwe = evalWord (l.map Q') := by
          intro l
          induction l with
          | nil =>
            intro hwe
            apply LinearMap.ext; intro q
            induction q using Submodule.Quotient.induction_on with | _ x => rfl
          | cons a t iht =>
            intro hwe
            have hwe' : ∀ x ∈ W, evalWord (t.map Q) x ∈ W :=
              evalWord_mem_submodule W (t.map Q) (fun R hR => by
                rcases List.mem_map.mp hR with ⟨k, _, rfl⟩; exact hW_inv k)
            have hmul : quotientEnd W (evalWord ((a :: t).map Q)) hwe =
                quotientEnd W (evalWord (t.map Q)) hwe' * quotientEnd W (Q a) (hW_inv a) := by
              apply LinearMap.ext; intro q
              induction q using Submodule.Quotient.induction_on with
              | _ x => simp only [List.map_cons, evalWord_cons, quotientEnd_mk, Module.End.mul_apply]
            rw [hmul, iht hwe', List.map_cons, evalWord_cons]
        rw [hq_eq_aux lQ_idx hQ_eval, hGQ_eq]
        exact hlQ_rank
    let Z' : Submodule ℝ W := Z.comap W.subtype
    let factorAct : Set (Module.End ℝ (W ⧸ Z')) :=
      {R | ∃ i ∈ C, ∃ (hiW : ∀ x ∈ W, Q i x ∈ W) (hiZ : ∀ x ∈ Z, Q i x ∈ Z),
        R = subquotientEnd inf_le_left (Q i) hiZ hiW}
    have hfix_W_all : ∀ R ∈ G_W, ∀ z ∈ Z', R z = z := by
      rintro R ⟨_, ⟨i, rfl⟩, h, rfl⟩ ⟨z, hzW⟩ hzZ
      apply Subtype.ext
      change Q i z = z
      by_cases hiC : i ∈ C
      · exact hi_fix_Z i hiC z hzZ
      · exact ha_fix_W i hiC z hzW
    have hfix_GenW : ∀ M ∈ GenMonoid G_W, ∀ z ∈ Z', M z = z := by
      intro M hM
      induction hM using Submonoid.closure_induction with
      | mem R hR => exact hfix_W_all R hR
      | one => intro z _; rfl
      | mul A B _ _ ihA ihB => intro z hz; rw [Module.End.mul_apply, ihB z hz, ihA z hz]
    have hmin_W_eq : minRank G_W = minRank factorAct + Module.finrank ℝ Z' := by
      apply le_antisymm
      · obtain ⟨Mfac, hMfac, hMfac_rank⟩ := exists_mem_genMonoid_linRank_eq_minRank factorAct
        obtain ⟨wfac, hwfac, hMfac_eq⟩ := exists_word_of_mem_genMonoid hMfac
        rw [← hMfac_eq] at hMfac_rank
        have hliftW : ∃ wW : List (Module.End ℝ W), (∀ R ∈ wW, R ∈ G_W) ∧
            ∀ hze : ∀ z ∈ Z', evalWord wW z ∈ Z',
              quotientEnd Z' (evalWord wW) hze = evalWord wfac := by
          clear hMfac_rank hMfac_eq
          induction wfac with
          | nil =>
            exact ⟨[], fun _ h => by simp at h, fun _ => by
              apply LinearMap.ext; intro q
              induction q using Submodule.Quotient.induction_on with | _ x => rfl⟩
          | cons R wfac ihw =>
            have hR_fac : R ∈ factorAct := hwfac R List.mem_cons_self
            obtain ⟨i, hiC, hiW, hiZ, rfl⟩ := hR_fac
            obtain ⟨wW', hwW', hqW'⟩ := ihw (fun S hS => hwfac S (List.mem_cons_of_mem _ hS))
            have hwW'_fix : ∀ z ∈ Z', evalWord wW' z = z :=
              hfix_GenW (evalWord wW') (evalWord_mem_genMonoid hwW')
            have hze' : ∀ z ∈ Z', evalWord wW' z ∈ Z' := fun z hz => by
              rw [hwW'_fix z hz]; exact hz
            refine ⟨(Q i).restrict hiW :: wW', fun S hS => by
              rcases List.mem_cons.mp hS with rfl | hS'
              · exact ⟨Q i, ⟨i, rfl⟩, hiW, rfl⟩
              · exact hwW' S hS', fun hze => ?_⟩
            have hQi_Z' : ∀ z ∈ Z', (Q i).restrict hiW z ∈ Z' := fun z hz =>
              Submodule.mem_comap.mpr (hiZ z.1 (Submodule.mem_comap.mp hz))
            have hmul : quotientEnd Z' (evalWord ((Q i).restrict hiW :: wW')) hze =
                quotientEnd Z' (evalWord wW') hze' *
                  quotientEnd Z' ((Q i).restrict hiW) hQi_Z' := by
              apply LinearMap.ext; intro q
              induction q using Submodule.Quotient.induction_on with
              | _ x =>
                rw [quotientEnd_mk, Module.End.mul_apply, quotientEnd_mk, quotientEnd_mk,
                  evalWord_cons, Module.End.mul_apply]
            rw [hmul, hqW' hze', evalWord_cons]
            congr 1
        obtain ⟨wW, hwW, hqw⟩ := hliftW
        have hMW_mem : evalWord wW ∈ GenMonoid G_W := evalWord_mem_genMonoid hwW
        have hMW_fix : ∀ z ∈ Z', evalWord wW z = z := hfix_GenW (evalWord wW) hMW_mem
        have hlb := minRank_le hMW_mem
        have hrn := linRank_quotientEnd_add_finrank_of_fix Z' (evalWord wW) hMW_fix
        rw [hqw _, hMfac_rank] at hrn
        omega
      · obtain ⟨MW, hMW, hMW_rank⟩ := exists_mem_genMonoid_linRank_eq_minRank G_W
        have hMW_fix : ∀ z ∈ Z', MW z = z := hfix_GenW MW hMW
        let hMW_Z' : ∀ z ∈ Z', MW z ∈ Z' := fun z hz => by rw [hMW_fix z hz]; exact hz
        have hq_mem : quotientEnd Z' MW hMW_Z' ∈ GenMonoid factorAct := by
          suffices h : ∀ M ∈ GenMonoid G_W, ∀ (hM_Z' : ∀ z ∈ Z', M z ∈ Z'),
              quotientEnd Z' M hM_Z' ∈ GenMonoid factorAct from h MW hMW hMW_Z'
          intro M hM
          induction hM using Submonoid.closure_induction with
          | mem R hR =>
            intro hR_Z'
            rcases hR with ⟨_, ⟨i, rfl⟩, hW', rfl⟩
            by_cases hiC : i ∈ C
            · have hZ' : ∀ x ∈ Z, Q i x ∈ Z := hZ_inv i
              have heq : quotientEnd Z' ((Q i).restrict hW') hR_Z' =
                  subquotientEnd inf_le_left (Q i) hZ' hW' := by
                apply LinearMap.ext; intro q
                induction q using Submodule.Quotient.induction_on with | _ x => rfl
              rw [heq]
              exact Submonoid.subset_closure ⟨i, hiC, hW', hZ', rfl⟩
            · have heq1 : quotientEnd Z' ((Q i).restrict hW') hR_Z' = 1 := by
                apply LinearMap.ext; intro q
                induction q using Submodule.Quotient.induction_on with
                | _ x =>
                  rw [quotientEnd_mk, Module.End.one_apply]
                  congr 1
                  exact Subtype.ext (ha_fix_W i hiC x.1 x.2)
              rw [heq1]
              exact (GenMonoid factorAct).one_mem
          | one =>
            intro h1
            have heq1 : quotientEnd Z' (1 : Module.End ℝ W) h1 = 1 := by
              apply LinearMap.ext; intro q
              induction q using Submodule.Quotient.induction_on with | _ x => rfl
            rw [heq1]
            exact (GenMonoid factorAct).one_mem
          | mul A B hA hB ihA ihB =>
            intro hAB
            have hA_inv : ∀ z ∈ Z', A z ∈ Z' := fun z hz => by
              rw [hfix_GenW A hA z hz]; exact hz
            have hB_inv : ∀ z ∈ Z', B z ∈ Z' := fun z hz => by
              rw [hfix_GenW B hB z hz]; exact hz
            have heqm : quotientEnd Z' (A * B) hAB =
                quotientEnd Z' A hA_inv * quotientEnd Z' B hB_inv := by
              apply LinearMap.ext; intro q
              induction q using Submodule.Quotient.induction_on with
              | _ x => simp only [quotientEnd_mk, Module.End.mul_apply]
            rw [heqm]
            exact (GenMonoid factorAct).mul_mem (ihA hA_inv) (ihB hB_inv)
        have hlb_fac := minRank_le hq_mem
        have hrn := linRank_quotientEnd_add_finrank_of_fix Z' MW hMW_fix
        rw [hMW_rank] at hrn
        omega
    have hlU_opt : ∃ hU_eval : ∀ x ∈ W, evalWord lU x ∈ W,
        lU.length + minRank G_W = Module.finrank ℝ W ∧
        linRank ((evalWord lU).restrict hU_eval) = minRank G_W := by
      have hlU_mem' : ∀ R ∈ lU, R ∈ G := fun R hR => (hlU_mem R hR).1
      have hU_eval : ∀ x ∈ W, evalWord lU x ∈ W :=
        hG_inv_W _ (evalWord_mem_genMonoid hlU_mem')
      refine ⟨hU_eval, ?_, ?_⟩
      · have hdimW := Submodule.finrank_quotient_add_finrank Z'
        have hlenU : lU.length = lU_idx.length := List.length_map _
        have hfac_eq : Module.finrank ℝ (W ⧸ Z') =
            lU_idx.length + minRank factorAct := hwC_len.symm
        omega
      · have hlU_inv : ∀ R ∈ lU, ∀ x ∈ W, R x ∈ W := fun R hR => hW_all R (hlU_mem' R hR)
        have hres_mem : (evalWord lU).restrict hU_eval ∈ GenMonoid G_W := by
          rw [evalWord_restrict_list W lU hlU_inv hU_eval]
          apply evalWord_mem_genMonoid
          intro R hR
          rw [List.mem_map] at hR
          obtain ⟨⟨P₀, hP₀⟩, _, rfl⟩ := hR
          exact ⟨P₀, hlU_mem' P₀ hP₀, hlU_inv P₀ hP₀, rfl⟩
        have hres_fix : ∀ z ∈ Z', (evalWord lU).restrict hU_eval z = z :=
          hfix_GenW _ hres_mem
        have hrn := linRank_quotientEnd_add_finrank_of_fix Z' ((evalWord lU).restrict hU_eval) hres_fix
        have hq_eq : quotientEnd Z' ((evalWord lU).restrict hU_eval)
              (fun z hz => by rw [hres_fix z hz]; exact hz) =
            subquotientEnd inf_le_left (evalWord lU) hwC_Z hwC_W := by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with | _ x => rfl
        rw [hq_eq, hwC_rank] at hrn
        change minRank factorAct + Module.finrank ℝ Z' =
            linRank ((evalWord lU).restrict hU_eval) at hrn
        rw [← hmin_W_eq] at hrn
        exact hrn.symm
    have hsplit := reducible_one_step_split hG_allowed W hW_all lQ lU hlQ_mem hlU_mem
      G_Q rfl G_W rfl hlQ_opt hlU_opt
    have hflat_eq : (reps' ++ [r]).flatMap (componentWord P) = lQ_idx ++ lU_idx := by
      simp [lQ_idx, lU_idx, List.flatMap_append]
    have hmap_eq : ((reps' ++ [r]).flatMap (componentWord P)).map Q = lQ ++ lU := by
      rw [hflat_eq, List.map_append]
    have hlen_eq : ((reps' ++ [r]).flatMap (componentWord P)).length = (lQ ++ lU).length := by
      rw [hflat_eq, List.length_append, List.length_append, List.length_map, List.length_map]
    rw [hlen_eq, hmap_eq]
    exact hsplit

theorem optWord_correct_and_optimal {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hfin : Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ)))) :
    (optWord P).length + minRank (ratGenSet P) = d ∧
    optRank P = minRank (ratGenSet P) ∧
    linRank (evalWord ((optWord P).map fun i => ratMatToEnd (P i))) = minRank (ratGenSet P) := by
  have hcor : ∀ i : Fin m, isIdMat (P i) = false → IsCorankOneProj (ratMatToEnd (P i)) := by
    intro i hi
    rcases hvalid.2 i with h1 | hc
    · exfalso; exact Bool.false_ne_true (hi.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
    · exact hc
  obtain ⟨hnd, hmem, hpw⟩ := sccRepsList_props P
  have hres := optWord_inductive (sccRepsList P)
    (fun i => !isIdMat (P i)) (fun i => ratMatToEnd (P i))
    (fun i => ratVecToReal (pivotCol (P i))) (fun i => ratFuncToDual (pivotRow (P i)))
    (fun i hi => by simpa using hi)
    (fun a b _ hab => by simp only [contactArc, Bool.and_eq_true] at hab; exact hab.1.2)
    (fun i hi => (isIdMat_eq_true_iff (P i)).mp (by simpa using hi))
    (fun i hi => hcor i (by simpa using hi))
    (fun i hi => by
      have hsum := (corankOne_trace_one_and_pivot (hcor i (by simpa using hi))).2.2.2
      rw [ratFuncToDual_ratVecToReal, hsum, Rat.cast_one])
    (fun i hi hne => ratMatToEnd_eq_rankOneProj (hcor i (by simpa using hi)) hne)
    (fun i j _ _ => by rw [ratFuncToDual_ratVecToReal]; rfl)
    hfin hnd (fun x => by simpa using hmem x) hpw
  change (optWord P).length + minRank (ratGenSet P) = Module.finrank ℝ (Fin d → ℝ) ∧
    linRank (evalWord ((optWord P).map fun i => ratMatToEnd (P i))) = minRank (ratGenSet P) at hres
  rw [Module.finrank_fin_fun] at hres
  refine ⟨hres.1, ?_, hres.2⟩
  unfold optRank
  omega

end ComponentTreeWordAndOptRank

section IrreducibilityDecision

/-- Column matrix `U : Matrix (Fin d) (Fin m) ℚ` whose `j`-th column is `pivotCol (P j)`
(`0` when `P j = 1`). -/
def U_mat {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    Matrix (Fin d) (Fin m) ℚ :=
  fun r j => pivotCol (P j) r

/-- Row matrix `F : Matrix (Fin m) (Fin d) ℚ` whose `i`-th row is `rawPivotRow (P i)`
(`0` when `P i = 1`). Note `rawPivotRow` avoids rational division while preserving row space. -/
def F_mat {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    Matrix (Fin m) (Fin d) ℚ :=
  fun i c => rawPivotRow (P i) c

/-- Section 5 irreducibility test (no finiteness promise):
`d = 1` is irreducible directly; for `d ≥ 2`, returns `true` iff there is at least one
nonidentity generator, the contact digraph on nonidentity generators is strongly connected,
`det(U * Uᵀ) ≠ 0`, and `det(Fᵀ * F) ≠ 0`. -/
def testIrreducible {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Bool :=
  if d = 1 then true
  else
    decide (∃ i₀ : Fin m, isIdMat (P i₀) = false) &&
    decide (∀ i j : Fin m, isIdMat (P i) = false → isIdMat (P j) = false →
      contactReach P i j = true) &&
    decide ((U_mat P * (U_mat P)ᵀ).det ≠ 0) &&
    decide (((F_mat P)ᵀ * F_mat P).det ≠ 0)

/-- Gram nonsingularity characterizes spanning columns (Section 5):
`det(U * Uᵀ) ≠ 0` over `ℚ` iff the real columns of `U` span `Fin d → ℝ` (invariant under
nonzero column scaling!).
*Proof hint*: Show `(U * Uᵀ) *ᵥ x = 0 ↔ Uᵀ *ᵥ x = 0` via `x ⬝ᵥ ((U * Uᵀ) *ᵥ x) = ∑ j, (Uᵀ *ᵥ x) j ^ 2`,
then lift `ℚ ↔ ℝ` via `Rat.cast` preserving `det` (`RingHom.map_det`), and show
`(span cols)⊥ = ker (Uᵀ)`! -/
lemma gram_det_ne_zero_iff_span_top {d m : ℕ} (U : Matrix (Fin d) (Fin m) ℚ) :
    (U * Uᵀ).det ≠ 0 ↔
      Submodule.span ℝ (Set.range fun j : Fin m => fun r : Fin d => (U r j : ℝ)) = ⊤ := by
  let U_R : Matrix (Fin d) (Fin m) ℝ := U.map (Rat.cast : ℚ → ℝ)
  let cols : Set (Fin d → ℝ) := Set.range fun j : Fin m => fun r : Fin d => (U r j : ℝ)
  have hcast : ((U * Uᵀ).det : ℝ) = (U_R * U_Rᵀ).det := by
    have h := (Rat.castHom ℝ).map_det (U * Uᵀ)
    change ((U * Uᵀ).det : ℝ) = ((U * Uᵀ).map (Rat.castHom ℝ)).det at h
    rw [h]
    congr 1
    ext i j
    simp [U_R, Matrix.mul_apply]
  have hdet_iff : (U * Uᵀ).det ≠ 0 ↔ ∀ x : Fin d → ℝ, (U_R * U_Rᵀ) *ᵥ x = 0 → x = 0 := by
    have h1 : (U * Uᵀ).det ≠ 0 ↔ (U_R * U_Rᵀ).det ≠ 0 := by
      rw [← Rat.cast_ne_zero (α := ℝ), hcast]
    rw [h1]
    constructor
    · intro hdet x hx
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (U_R * U_Rᵀ)).mpr (Ne.isUnit hdet)
      have hinv : ((u⁻¹ : Units (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *
          (U_R * U_Rᵀ) = 1 := by
        rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h0 : ((u⁻¹ : Units (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          ((U_R * U_Rᵀ) *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h0
    · intro hinj
      have hlin : Function.Injective (U_R * U_Rᵀ).mulVecLin := fun x y hxy => by
        have hsub : (U_R * U_Rᵀ) *ᵥ (x - y) = 0 := by
          rw [Matrix.mulVec_sub]
          exact sub_eq_zero.mpr hxy
        exact sub_eq_zero.mp (hinj (x - y) hsub)
      have hsurj := LinearMap.injective_iff_surjective.mp hlin
      choose w hw using fun j : Fin d => hsurj (Pi.single j 1)
      let B : Matrix (Fin d) (Fin d) ℝ := fun i j => w j i
      have hmul : (U_R * U_Rᵀ) * B = 1 := by
        ext i j
        have hcol := congrFun (hw j) i
        rw [Matrix.mulVecLin_apply, Pi.single_apply, eq_comm] at hcol
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hcol.symm
      intro hdet0
      have h1 : ((U_R * U_Rᵀ) * B).det = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hmul]
      rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at h1
      exact zero_ne_one h1
  have hgram_ker : ∀ x : Fin d → ℝ, (U_R * U_Rᵀ) *ᵥ x = 0 ↔ U_Rᵀ *ᵥ x = 0 := by
    intro x
    constructor
    · intro hx
      have hdot : dotProduct x ((U_R * U_Rᵀ) *ᵥ x) = 0 := by simp [hx]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
      have hsum : ∑ j : Fin m, (U_Rᵀ *ᵥ x) j * (U_Rᵀ *ᵥ x) j = 0 := hdot
      have hsq : ∀ j ∈ (Finset.univ : Finset (Fin m)), (U_Rᵀ *ᵥ x) j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((U_Rᵀ *ᵥ x) j)).mp
          (by simpa [sq] using hsum)
      ext j
      exact sq_eq_zero_iff.mp (hsq j (Finset.mem_univ j))
    · intro hx
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rw [hdet_iff]
  constructor
  · intro hinj
    have hlin : Function.Injective (U_R * U_Rᵀ).mulVecLin := fun x y hxy => by
      have hsub : (U_R * U_Rᵀ) *ᵥ (x - y) = 0 := by
        rw [Matrix.mulVec_sub]
        exact sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (hinj (x - y) hsub)
    have hsurj := LinearMap.injective_iff_surjective.mp hlin
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw⟩ := hsurj z
    rw [← hw]
    change (U_R * U_Rᵀ) *ᵥ w ∈ Submodule.span ℝ cols
    rw [← Matrix.mulVec_mulVec]
    have hmem : U_R *ᵥ (U_Rᵀ *ᵥ w) =
        ∑ j : Fin m, (U_Rᵀ *ᵥ w) j • (fun r : Fin d => (U r j : ℝ)) := by
      ext r
      simp [Matrix.mulVec, dotProduct, U_R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hmem]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro htop x hx
    have hx' : U_Rᵀ *ᵥ x = 0 := (hgram_ker x).mp hx
    have hcol : ∀ v ∈ Submodule.span ℝ cols, dotProduct v x = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        have hj := congrFun hx' j
        simpa [Matrix.mulVec, dotProduct, U_R] using hj
      | zero => simp
      | add a b _ _ ha hb => simp [add_dotProduct, ha, hb]
      | smul c a _ ha => simp [smul_dotProduct, ha]
    have hxx : dotProduct x x = 0 := hcol x (htop ▸ Submodule.mem_top)
    have hsq : ∀ r ∈ (Finset.univ : Finset (Fin d)), x r ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (x r)).mp
        (by simpa [dotProduct, sq] using hxx)
    ext r
    exact sq_eq_zero_iff.mp (hsq r (Finset.mem_univ r))

/-- Gram nonsingularity characterizes point-separating rows (Section 5):
`det(Fᵀ * F) ≠ 0` over `ℚ` iff the real rows of `F` separate points of `Fin d → ℝ`.
*Proof hint*: Apply `gram_det_ne_zero_iff_span_top` to `Fᵀ`, noting row separation is
`∀ x, F_ℝ *ᵥ x = 0 ↔ x = 0`, i.e., `ker ((Fᵀ)ᵀ) = ⊥`, i.e., `det(Fᵀ * F) ≠ 0`. -/
lemma gram_det_ne_zero_iff_sep {d m : ℕ} (F : Matrix (Fin m) (Fin d) ℚ) :
    (Fᵀ * F).det ≠ 0 ↔
      ∀ x : Fin d → ℝ, (∀ i : Fin m, (∑ c : Fin d, (F i c : ℝ) * x c) = 0) → x = 0 := by
  let F_R : Matrix (Fin m) (Fin d) ℝ := F.map (Rat.cast : ℚ → ℝ)
  have hcast : ((Fᵀ * F).det : ℝ) = (F_Rᵀ * F_R).det := by
    have h := (Rat.castHom ℝ).map_det (Fᵀ * F)
    change ((Fᵀ * F).det : ℝ) = ((Fᵀ * F).map (Rat.castHom ℝ)).det at h
    rw [h]
    congr 1
    ext i j
    simp [F_R, Matrix.mul_apply]
  have hdet_iff : (Fᵀ * F).det ≠ 0 ↔ ∀ x : Fin d → ℝ, (F_Rᵀ * F_R) *ᵥ x = 0 → x = 0 := by
    have h1 : (Fᵀ * F).det ≠ 0 ↔ (F_Rᵀ * F_R).det ≠ 0 := by
      rw [← Rat.cast_ne_zero (α := ℝ), hcast]
    rw [h1]
    constructor
    · intro hdet x hx
      obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (F_Rᵀ * F_R)).mpr (Ne.isUnit hdet)
      have hinv : ((u⁻¹ : Units (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *
          (F_Rᵀ * F_R) = 1 := by
        rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have h0 : ((u⁻¹ : Units (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ) *ᵥ
          ((F_Rᵀ * F_R) *ᵥ x) = 0 := by rw [hx, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h0
    · intro hinj
      have hlin : Function.Injective (F_Rᵀ * F_R).mulVecLin := fun x y hxy => by
        have hsub : (F_Rᵀ * F_R) *ᵥ (x - y) = 0 := by
          rw [Matrix.mulVec_sub]
          exact sub_eq_zero.mpr hxy
        exact sub_eq_zero.mp (hinj (x - y) hsub)
      have hsurj := LinearMap.injective_iff_surjective.mp hlin
      choose w hw using fun j : Fin d => hsurj (Pi.single j 1)
      let B : Matrix (Fin d) (Fin d) ℝ := fun i j => w j i
      have hmul : (F_Rᵀ * F_R) * B = 1 := by
        ext i j
        have hcol := congrFun (hw j) i
        rw [Matrix.mulVecLin_apply, Pi.single_apply, eq_comm] at hcol
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact hcol.symm
      intro hdet0
      have h1 : ((F_Rᵀ * F_R) * B).det = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [hmul]
      rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at h1
      exact zero_ne_one h1
  have hgram_ker : ∀ x : Fin d → ℝ, (F_Rᵀ * F_R) *ᵥ x = 0 ↔ F_R *ᵥ x = 0 := by
    intro x
    constructor
    · intro hx
      have hdot : dotProduct x ((F_Rᵀ * F_R) *ᵥ x) = 0 := by simp [hx]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at hdot
      have hsum : ∑ i : Fin m, (F_R *ᵥ x) i * (F_R *ᵥ x) i = 0 := hdot
      have hsq : ∀ i ∈ (Finset.univ : Finset (Fin m)), (F_R *ᵥ x) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((F_R *ᵥ x) i)).mp
          (by simpa [sq] using hsum)
      ext i
      exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
    · intro hx
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  rw [hdet_iff]
  constructor
  · intro h x hx
    apply h x
    rw [hgram_ker]
    ext i
    simpa [Matrix.mulVec, dotProduct, F_R] using hx i
  · intro h x hx
    apply h x
    intro i
    have hi := congrFun ((hgram_ker x).mp hx) i
    simpa [Matrix.mulVec, dotProduct, F_R] using hi

/-- **Correctness of Section 5 irreducibility test** (without any finiteness promise!):
For every valid rational input `P`, `testIrreducible P = true ↔ IsIrreducibleAct (ratGenSet P)`.
*Proof hint*: For `d = 1`, use `isIrreducibleAct_dim_one`. For `d ≥ 2`, if `IsIrreducibleAct`,
there is at least one nonidentity letter (`transverse_connected` argument); restrict to nonidentity
indices `I_nz`, use `irreducible_iff_span_sep_scc`, `contactReach_iff_diReach`,
`gram_det_ne_zero_iff_span_top`, and `gram_det_ne_zero_iff_sep` (noting identity letters contribute
`0` columns/rows to `U_mat`/`F_mat`, and `rawPivotRow` is a nonzero scalar multiple of `pivotRow`
for nonidentity letters!). -/
theorem testIrreducible_iff {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P) :
    testIrreducible P = true ↔ IsIrreducibleAct (ratGenSet P) := by
  by_cases hd : d = 1
  · simp only [testIrreducible, hd, ↓reduceIte, true_iff]
    exact isIrreducibleAct_dim_one (by simp [hd]) _
  · simp only [testIrreducible, hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    have hnonid_of_irr : IsIrreducibleAct (ratGenSet P) → ∃ i₀ : Fin m, isIdMat (P i₀) = false := by
      intro hirr
      by_contra hno
      push Not at hno
      have hall1 : ∀ Q ∈ ratGenSet P, Q = 1 := by
        rintro _ ⟨i, rfl⟩
        exact (isIdMat_eq_true_iff (P i)).mp (by
          have hi := hno i
          cases h : isIdMat (P i) <;> simp_all)
      have h2 : 2 ≤ Module.finrank ℝ (Fin d → ℝ) := by
        rw [Module.finrank_fin_fun]
        have := NeZero.pos d
        omega
      have : Nontrivial (Fin d → ℝ) := hirr.1
      obtain ⟨v, hv0⟩ := exists_ne (0 : Fin d → ℝ)
      have hinv : ∀ Q ∈ ratGenSet P,
          Submodule.map Q (Submodule.span ℝ {v}) ≤ Submodule.span ℝ {v} := by
        intro Q hQ
        rw [hall1 Q hQ, Module.End.one_eq_id, Submodule.map_id]
      rcases hirr.2 (Submodule.span ℝ {v}) hinv with hbot | htop
      · rw [Submodule.span_singleton_eq_bot] at hbot
        exact hv0 hbot
      · have h1 : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
        rw [htop, finrank_top] at h1
        omega
    have hequiv_with_witness : ∀ i₀ : Fin m, isIdMat (P i₀) = false →
        (((∀ i j : Fin m, isIdMat (P i) = false → isIdMat (P j) = false →
            contactReach P i j = true) ∧
          (U_mat P * (U_mat P)ᵀ).det ≠ 0) ∧
          ((F_mat P)ᵀ * F_mat P).det ≠ 0 ↔ IsIrreducibleAct (ratGenSet P)) := by
      intro i₀ hi₀
      let ι := {i : Fin m // isIdMat (P i) = false}
      have : Nonempty ι := ⟨⟨i₀, hi₀⟩⟩
      have hcor : ∀ k : ι, IsCorankOneProj (ratMatToEnd (P k.1)) := by
        intro k
        rcases hvalid.2 k.1 with h1 | hc
        · exfalso
          have htrue := (isIdMat_eq_true_iff (P k.1)).mpr h1
          rw [k.2] at htrue
          exact Bool.false_ne_true htrue
        · exact hc
      let u : ι → (Fin d → ℝ) := fun k => ratVecToReal (pivotCol (P k.1))
      let f : ι → Module.Dual ℝ (Fin d → ℝ) := fun k => ratFuncToDual (pivotRow (P k.1))
      have hdenom : ∀ k : ι, pivotDenom (P k.1) ≠ 0 :=
        fun k => (corankOne_trace_one_and_pivot (hcor k)).2.1
      have hfu : ∀ k : ι, f k (u k) ≠ 0 := by
        intro k
        have hsum := (corankOne_trace_one_and_pivot (hcor k)).2.2.2
        simp only [f, u, ratFuncToDual_ratVecToReal, hsum, Rat.cast_one]
        exact one_ne_zero
      have hproj_eq : ∀ k : ι, ratMatToEnd (P k.1) = rankOneProj (u k) (f k) (hfu k) :=
        fun k => ratMatToEnd_eq_rankOneProj (hcor k) (hfu k)
      have hirr_iff : IsIrreducibleAct (ratGenSet P) ↔
          IsIrreducibleAct (Set.range fun k : ι => rankOneProj (u k) (f k) (hfu k)) := by
        have hinv_iff : ∀ U : Submodule ℝ (Fin d → ℝ),
            (∀ Q ∈ ratGenSet P, Submodule.map Q U ≤ U) ↔
            (∀ Q ∈ Set.range (fun k : ι => rankOneProj (u k) (f k) (hfu k)),
              Submodule.map Q U ≤ U) := by
          intro U
          constructor
          · rintro h _ ⟨k, rfl⟩
            dsimp only
            rw [← hproj_eq k]
            exact h _ ⟨k.1, rfl⟩
          · rintro h _ ⟨i, rfl⟩
            dsimp only
            by_cases hi : isIdMat (P i) = true
            · rw [(isIdMat_eq_true_iff (P i)).mp hi, Module.End.one_eq_id, Submodule.map_id]
            · have hi' : isIdMat (P i) = false := Bool.eq_false_iff.mpr hi
              rw [hproj_eq ⟨i, hi'⟩]
              exact h _ ⟨⟨i, hi'⟩, rfl⟩
        simp only [IsIrreducibleAct, hinv_iff]
      rw [hirr_iff, irreducible_iff_span_sep_scc u f hfu]
      have hspan_iff : (U_mat P * (U_mat P)ᵀ).det ≠ 0 ↔ Submodule.span ℝ (Set.range u) = ⊤ := by
        rw [gram_det_ne_zero_iff_span_top (U_mat P)]
        have hsp : Submodule.span ℝ (Set.range fun j : Fin m => fun r : Fin d => (U_mat P r j : ℝ)) =
            Submodule.span ℝ (Set.range u) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            dsimp only
            by_cases hj : isIdMat (P j) = true
            · have hzero : (fun r : Fin d => (U_mat P r j : ℝ)) = 0 := by
                ext r
                simp [U_mat, pivotCol, hj]
              rw [hzero]
              exact Submodule.zero_mem _
            · have hj' : isIdMat (P j) = false := Bool.eq_false_iff.mpr hj
              exact Submodule.subset_span ⟨⟨j, hj'⟩, rfl⟩
          · rw [Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            exact Submodule.subset_span ⟨k.1, rfl⟩
        rw [hsp]
      have hsep_iff : ((F_mat P)ᵀ * F_mat P).det ≠ 0 ↔
          ∀ x : Fin d → ℝ, (∀ k : ι, f k x = 0) → x = 0 := by
        rw [gram_det_ne_zero_iff_sep (F_mat P)]
        constructor
        · intro h x hx
          apply h x
          intro i
          by_cases hi : isIdMat (P i) = true
          · simp [F_mat, rawPivotRow, hi]
          · have hi' : isIdMat (P i) = false := Bool.eq_false_iff.mpr hi
            have hxi := hx ⟨i, hi'⟩
            have hd_ne : pivotDenom (P i) ≠ 0 := hdenom ⟨i, hi'⟩
            have hrow : ∀ c : Fin d, (F_mat P i c : ℝ) =
                (pivotDenom (P i) : ℝ) * (pivotRow (P i) c : ℝ) := by
              intro c
              simp only [F_mat, pivotRow]
              rw [← Rat.cast_mul, mul_div_cancel₀ _ hd_ne]
            simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
            have hsum0 : (∑ c : Fin d, (pivotRow (P i) c : ℝ) * x c) = 0 := hxi
            rw [hsum0, mul_zero]
        · intro h x hx
          apply h x
          intro k
          have hxk := hx k.1
          have hd_ne : pivotDenom (P k.1) ≠ 0 := hdenom k
          have hrow : ∀ c : Fin d, (F_mat P k.1 c : ℝ) =
              (pivotDenom (P k.1) : ℝ) * (pivotRow (P k.1) c : ℝ) := by
            intro c
            simp only [F_mat, pivotRow]
            rw [← Rat.cast_mul, mul_div_cancel₀ _ hd_ne]
          simp_rw [hrow, mul_assoc, ← Finset.mul_sum] at hxk
          rcases mul_eq_zero.mp hxk with h0 | h0
          · exact absurd (Rat.cast_eq_zero.mp h0) hd_ne
          · exact h0
      have hscc_iff : (∀ i j : Fin m, isIdMat (P i) = false → isIdMat (P j) = false →
            contactReach P i j = true) ↔ IsStronglyConnected (ContactArc u f) := by
        constructor
        · intro h a b
          have hreach := (contactReach_iff_diReach P b.1 a.1).mp (h b.1 a.1 b.2 a.2)
          have haux : ∀ x y : Fin m, DiReach (fun p q => contactArc P p q = true) x y →
              ∀ hx : isIdMat (P x) = false, ∃ hy : isIdMat (P y) = false,
                DiReach (ContactArc u f) ⟨y, hy⟩ ⟨x, hx⟩ := by
            intro x y hxy
            induction hxy with
            | refl =>
              intro hx
              exact ⟨hx, Relation.ReflTransGen.refl⟩
            | @tail p q _ hpq ih =>
              intro hx
              obtain ⟨hp, hreach_p⟩ := ih hx
              simp only [contactArc, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpq
              have hq : isIdMat (P q) = false := hpq.1.2
              have harc : ContactArc u f ⟨q, hq⟩ ⟨p, hp⟩ := by
                simp only [ContactArc, u, f, ratFuncToDual_ratVecToReal, ne_eq, Rat.cast_eq_zero]
                exact hpq.2
              exact ⟨hq, Relation.ReflTransGen.head harc hreach_p⟩
          exact (haux b.1 a.1 hreach b.2).2
        · intro h i j hi hj
          rw [contactReach_iff_diReach]
          have hreach := h ⟨j, hj⟩ ⟨i, hi⟩
          have haux : ∀ a b : ι, DiReach (ContactArc u f) a b →
              DiReach (fun p q => contactArc P p q = true) b.1 a.1 := by
            intro a b hab
            induction hab with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q _ hpq ih =>
              have harc : contactArc P q.1 p.1 = true := by
                simp only [contactArc, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                  q.2, p.2, and_self, true_and]
                simp only [ContactArc, u, f, ratFuncToDual_ratVecToReal, ne_eq,
                  Rat.cast_eq_zero] at hpq
                exact hpq
              exact Relation.ReflTransGen.head harc ih
          exact haux ⟨j, hj⟩ ⟨i, hi⟩ hreach
      rw [hspan_iff, hsep_iff, hscc_iff]
      tauto
    constructor
    · rintro ⟨⟨⟨⟨i₀, hi₀⟩, hscc⟩, hU⟩, hF⟩
      exact (hequiv_with_witness i₀ hi₀).mp ⟨⟨hscc, hU⟩, hF⟩
    · intro hirr
      obtain ⟨i₀, hi₀⟩ := hnonid_of_irr hirr
      have h := (hequiv_with_witness i₀ hi₀).mpr hirr
      exact ⟨⟨⟨⟨i₀, hi₀⟩, h.1.1⟩, h.1.2⟩, h.2⟩

end IrreducibilityDecision

section IrreducibleFinitenessDecision

/-- Global column representatives among all nonidentity generators `I_nz`. -/
def isColRepAll {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) (j : Fin m) : Bool :=
  isColRep (contactArray P) (fun k => !isIdMat (P k)) j

/-- Global row representatives among all nonidentity generators `I_nz`. -/
def isRowRepAll {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) (i : Fin m) : Bool :=
  isRowRep (contactArray P) (fun k => !isIdMat (P k)) i

/-- Degree-at-most-two check on either side of the global deduplicated transverse graph. -/
def isSparseSideAll {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Bool :=
  let T := contactArray P
  let inAll (k : Fin m) : Bool := !isIdMat (P k)
  decide (∀ j : Fin m, isColRepAll P j = true → kerDegInC T inAll j ≤ 2) ||
  decide (∀ i : Fin m, isRowRepAll P i = true → imgDegInC T inAll i ≤ 2)

/-- Undirected bipartite adjacency on `Fin m ⊕ Fin m` restricted to deduplicated nonidentity
vertices `(isColRepAll, isRowRepAll)`. -/
def bipAdj {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (u v : Fin m ⊕ Fin m) : Bool :=
  match u, v with
  | Sum.inl j, Sum.inr i => isColRepAll P j && isRowRepAll P i && decide (contactArray P i j ≠ 0)
  | Sum.inr i, Sum.inl j => isColRepAll P j && isRowRepAll P i && decide (contactArray P i j ≠ 0)
  | _, _ => false

/-- Canonical root of the bipartite spanning tree: smallest deduplicated column index. -/
def bipRoot? {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Option (Fin m ⊕ Fin m) :=
  ((List.finRange m).find? fun j => isColRepAll P j).map Sum.inl

/-- BFS distance from `root` in the `2m`-vertex bipartite graph `bipAdj P`. -/
def bipDist {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (root v : Fin m ⊕ Fin m) : ℕ :=
  let adj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    bipAdj P (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
  ((List.range (m + m)).find? fun t =>
    boolMatPow adj t (finSumFinEquiv root) (finSumFinEquiv v)).getD 0

/-- Canonical BFS parent `p` of `v ≠ root`: smallest vertex with `bipAdj p v` and
`bipDist p + 1 = bipDist v`. -/
def bipParent {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (root v : Fin m ⊕ Fin m) : Fin m ⊕ Fin m :=
  let verts : List (Fin m ⊕ Fin m) :=
    (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr
  (verts.find? fun p =>
    bipAdj P p v && decide (bipDist P root p + 1 = bipDist P root v)).getD root

/-- Directed reachability `c →* v` in the rooted parent-to-child spanning tree (Section 5). -/
def bipTreeReach {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (root c v : Fin m ⊕ Fin m) : Bool :=
  let treeAdj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    let va := finSumFinEquiv.symm a
    let vb := finSumFinEquiv.symm b
    decide (vb ≠ root) && decide (bipParent P root vb = va)
  boolMatPow (fun a b => decide (a = b) || treeAdj a b) (m + m)
    (finSumFinEquiv c) (finSumFinEquiv v)

/-- Positive rational edge weight `|T_{ij}|` between bipartite vertices `u, v` (or `1` if non-edge). -/
def edgeAbsWeight {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (u v : Fin m ⊕ Fin m) : ℚ :=
  match u, v with
  | Sum.inl j, Sum.inr i => |contactArray P i j|
  | Sum.inr i, Sum.inl j => |contactArray P i j|
  | _, _ => 1

/-- Numerator of the alternating tree-propagated scale `s(v)` (Section 5). -/
def treeScaleNum {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (root v : Fin m ⊕ Fin m) : ℚ :=
  let verts : List (Fin m ⊕ Fin m) :=
    (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr
  (verts.map fun c =>
    if c ≠ root ∧ bipTreeReach P root c v = true ∧
        bipDist P root c % 2 ≠ bipDist P root v % 2 then
      edgeAbsWeight P (bipParent P root c) c
    else 1).prod

/-- Denominator of the alternating tree-propagated scale `s(v)` (Section 5). -/
def treeScaleDen {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (root v : Fin m ⊕ Fin m) : ℚ :=
  let verts : List (Fin m ⊕ Fin m) :=
    (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr
  (verts.map fun c =>
    if c ≠ root ∧ bipTreeReach P root c v = true ∧
        bipDist P root c % 2 = bipDist P root v % 2 then
      edgeAbsWeight P (bipParent P root c) c
    else 1).prod

/-- Check `s_f(i) * s_u(j) * |T_{ij}| = 1` on every edge `(j, i)` of the deduplicated
transverse graph without division (cleared-denominator cross-multiplication). -/
def allEdgesUnitScaled {d m : ℕ} [NeZero d] (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Bool :=
  match bipRoot? P with
  | none => true
  | some root =>
    decide (∀ j i : Fin m, isColRepAll P j = true → isRowRepAll P i = true →
      contactArray P i j ≠ 0 →
      treeScaleNum P root (Sum.inl j) * treeScaleNum P root (Sum.inr i) * |contactArray P i j| =
        treeScaleDen P root (Sum.inl j) * treeScaleDen P root (Sum.inr i))

/-- **Section 5 finiteness test on irreducible inputs** (no finiteness promise): `d = 1` is finite directly; for `d ≥ 2`, checks that one side has degree `≤ 2` and
that the alternating tree-propagated scales satisfy `s_f * s_u * |f(u)| = 1` on all edges. -/
def testFiniteIfIrreducible {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : Bool :=
  if d = 1 then true
  else isSparseSideAll P && allEdgesUnitScaled P

/-- Under irreducibility and `d ≥ 2`, the bipartite deduplicated transverse graph is nonempty
and connected from `root`, `bipDist` strictly increases along `bipParent`, and `bipTreeReach`
captures the unique tree path from `root` to every vertex `v`.
*Proof hint*: Use `transverse_connected` via the deduplicated representatives `(isColRepAll, isRowRepAll)`
to get reachability in `≤ 2m - 1` steps, then standard BFS distance & tree-parent induction. -/
private lemma ratTransverseGraph_props {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hirr : IsIrreducibleAct (ratGenSet P)) (hdim : 2 ≤ d) :
    (∀ j : {j : Fin m // isColRepAll P j = true}, ratVecToReal (pivotCol (P j.1)) ≠ 0) ∧
    (∀ i : {i : Fin m // isRowRepAll P i = true}, ratFuncToDual (pivotRow (P i.1)) ≠ 0) ∧
    (∀ j₁ j₂ : {j : Fin m // isColRepAll P j = true},
      Submodule.span ℝ {ratVecToReal (pivotCol (P j₁.1))} =
        Submodule.span ℝ {ratVecToReal (pivotCol (P j₂.1))} → j₁ = j₂) ∧
    (∀ i₁ i₂ : {i : Fin m // isRowRepAll P i = true},
      LinearMap.ker (ratFuncToDual (pivotRow (P i₁.1))) =
        LinearMap.ker (ratFuncToDual (pivotRow (P i₂.1))) → i₁ = i₂) ∧
    (∀ L, OccurringKernelLine (ratGenSet P) L ↔
      ∃ j : {j : Fin m // isColRepAll P j = true},
        Submodule.span ℝ {ratVecToReal (pivotCol (P j.1))} = L) ∧
    (∀ H, OccurringImageHyperplane (ratGenSet P) H ↔
      ∃ i : {i : Fin m // isRowRepAll P i = true},
        LinearMap.ker (ratFuncToDual (pivotRow (P i.1))) = H) := by
  have hd_ne1 : d ≠ 1 := by omega
  have htest := (testIrreducible_iff hvalid).mpr hirr
  simp only [testIrreducible, hd_ne1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htest
  obtain ⟨⟨⟨⟨i₀, hi₀⟩, _⟩, hUdet⟩, hFdet⟩ := htest
  have hcor : ∀ k : Fin m, isIdMat (P k) = false → IsCorankOneProj (ratMatToEnd (P k)) := by
    intro k hk
    rcases hvalid.2 k with h1 | hc
    · exfalso
      have ht := (isIdMat_eq_true_iff (P k)).mpr h1
      rw [hk] at ht
      exact Bool.false_ne_true ht
    · exact hc
  let u : Fin m → (Fin d → ℝ) := fun k => ratVecToReal (pivotCol (P k))
  let f : Fin m → Module.Dual ℝ (Fin d → ℝ) := fun k => ratFuncToDual (pivotRow (P k))
  have hfu_one : ∀ k : Fin m, isIdMat (P k) = false → f k (u k) = 1 := by
    intro k hk
    have hsum := (corankOne_trace_one_and_pivot (hcor k hk)).2.2.2
    simp only [f, u, ratFuncToDual_ratVecToReal, hsum, Rat.cast_one]
  have hu_ne : ∀ k : Fin m, isIdMat (P k) = false → u k ≠ 0 := by
    intro k hk h0
    have h1 := hfu_one k hk
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hf_ne : ∀ k : Fin m, isIdMat (P k) = false → f k ≠ 0 := by
    intro k hk h0
    have h1 := hfu_one k hk
    rw [h0, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  have hspan_top : Submodule.span ℝ {v | ∃ k : Fin m, isIdMat (P k) = false ∧ v = u k} = ⊤ := by
    rw [gram_det_ne_zero_iff_span_top (U_mat P)] at hUdet
    rw [← hUdet]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      by_cases hk : isIdMat (P k) = true
      · have h0 : (fun r : Fin d => (U_mat P r k : ℝ)) = 0 := by
          ext r
          simp [U_mat, pivotCol, hk]
        rw [h0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨k, Bool.eq_false_iff.mpr hk, rfl⟩
  have hsep_pt : ∀ x : Fin d → ℝ, (∀ k : Fin m, isIdMat (P k) = false → f k x = 0) → x = 0 := by
    rw [gram_det_ne_zero_iff_sep (F_mat P)] at hFdet
    intro x hx
    apply hFdet x
    intro k
    by_cases hk : isIdMat (P k) = true
    · simp [F_mat, rawPivotRow, hk]
    · have hk' : isIdMat (P k) = false := Bool.eq_false_iff.mpr hk
      have hd_ne : pivotDenom (P k) ≠ 0 := (corankOne_trace_one_and_pivot (hcor k hk')).2.1
      have hrow : ∀ c : Fin d, (F_mat P k c : ℝ) =
          (pivotDenom (P k) : ℝ) * (pivotRow (P k) c : ℝ) := by
        intro c
        simp only [F_mat, pivotRow]
        rw [← Rat.cast_mul, mul_div_cancel₀ _ hd_ne]
      simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
      have h0 : (∑ c : Fin d, (pivotRow (P k) c : ℝ) * x c) = 0 := hx k hk'
      rw [h0, mul_zero]
  let inAll : Fin m → Bool := fun k => !isIdMat (P k)
  let T_arr := contactArray P
  have hT_eq : ∀ i j : Fin m, (T_arr i j : ℝ) = f i (u j) := fun i j => by
    simp [T_arr, contactArray, f, u, ratVecToReal]
  have hcolProp_iff : ∀ j j' : Fin m, colPropInC T_arr inAll j j' = true ↔
      inAll j = true ∧ inAll j' = true ∧ Submodule.span ℝ {u j} = Submodule.span ℝ {u j'} := by
    intro j j'
    simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hj, hj'⟩, hprop⟩
      have hj_nz : isIdMat (P j) = false := by simpa [inAll] using hj
      have hj'_nz : isIdMat (P j') = false := by simpa [inAll] using hj'
      have hjj : T_arr j j = 1 := by
        apply Rat.cast_injective (α := ℝ)
        rw [hT_eq, Rat.cast_one]
        exact hfu_one j hj_nz
      have hvec : u j' = (T_arr j j' : ℝ) • u j := by
        rw [← sub_eq_zero]
        apply hsep_pt
        intro i hi
        have hi_in : inAll i = true := by simp [inAll, hi]
        have heq := congrArg (Rat.cast : ℚ → ℝ) (hprop j i hj hi_in)
        rw [hjj, one_mul, Rat.cast_mul, hT_eq, hT_eq] at heq
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
        rw [mul_comm (T_arr j j' : ℝ), heq]
      have hc_ne : (T_arr j j' : ℝ) ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hvec
        exact hu_ne j' hj'_nz hvec
      refine ⟨hj, hj', ?_⟩
      rw [hvec, Submodule.span_singleton_smul_eq hc_ne.isUnit]
    · rintro ⟨hj, hj', hsp⟩
      refine ⟨⟨hj, hj'⟩, fun i₁ i₂ _ _ => ?_⟩
      have hmem : u j' ∈ Submodule.span ℝ {u j} := by
        rw [hsp]
        exact Submodule.subset_span (Set.mem_singleton _)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_mul, hT_eq, ← hc, map_smul, smul_eq_mul]
      ring
  have hrowProp_iff : ∀ i i' : Fin m, rowPropInC T_arr inAll i i' = true ↔
      inAll i = true ∧ inAll i' = true ∧ LinearMap.ker (f i) = LinearMap.ker (f i') := by
    intro i i'
    simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hi, hi'⟩, hprop⟩
      have hi_nz : isIdMat (P i) = false := by simpa [inAll] using hi
      have hi'_nz : isIdMat (P i') = false := by simpa [inAll] using hi'
      have hii : T_arr i i = 1 := by
        apply Rat.cast_injective (α := ℝ)
        rw [hT_eq, Rat.cast_one]
        exact hfu_one i hi_nz
      have hfunc : f i' = (T_arr i' i : ℝ) • f i := by
        refine LinearMap.ext fun x => ?_
        have hx : x ∈ Submodule.span ℝ {v | ∃ k : Fin m, isIdMat (P k) = false ∧ v = u k} :=
          hspan_top ▸ Submodule.mem_top
        induction hx using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨j, hj, rfl⟩ := hv
          have hj_in : inAll j = true := by simp [inAll, hj]
          have heq := congrArg (Rat.cast : ℚ → ℝ) (hprop i j hi hj_in)
          rw [hii, one_mul, Rat.cast_mul, hT_eq, hT_eq] at heq
          simp only [LinearMap.smul_apply, smul_eq_mul]
          linarith
        | zero => simp
        | add a b _ _ ha hb => simp [map_add, ha, hb]
        | smul c a _ ha => simp [map_smul, ha]
      have hc_ne : (T_arr i' i : ℝ) ≠ 0 := by
        intro hc0
        rw [hc0, zero_smul] at hfunc
        exact hf_ne i' hi'_nz hfunc
      refine ⟨hi, hi', ?_⟩
      rw [hfunc, LinearMap.ker_smul _ _ hc_ne]
    · rintro ⟨hi, hi', hker⟩
      refine ⟨⟨hi, hi'⟩, fun j₁ j₂ _ _ => ?_⟩
      have hi_nz : isIdMat (P i) = false := by simpa [inAll] using hi
      have hfi_u : f i (u i) ≠ 0 := by rw [hfu_one i hi_nz]; exact one_ne_zero
      let c : ℝ := f i' (u i) / f i (u i)
      have hfunc : f i' = c • f i := by
        refine LinearMap.ext fun x => ?_
        have hsub : x - (f i x / f i (u i)) • u i ∈ LinearMap.ker (f i) := by
          simp [LinearMap.mem_ker, div_mul_cancel₀ _ hfi_u]
        rw [hker, LinearMap.mem_ker] at hsub
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hsub
        simp only [LinearMap.smul_apply, smul_eq_mul, c]
        rw [hsub]
        ring
      apply Rat.cast_injective (α := ℝ)
      simp only [Rat.cast_mul, hT_eq, hfunc, LinearMap.smul_apply, smul_eq_mul]
      ring
  have hcolRep_spec : ∀ j : Fin m, isIdMat (P j) = false →
      isColRepAll P (colRepInC T_arr inAll j) = true ∧
      Submodule.span ℝ {u (colRepInC T_arr inAll j)} = Submodule.span ℝ {u j} := by
    intro j hj
    have hj_in : inAll j = true := by simp [inAll, hj]
    have hsome : ((List.finRange m).find? fun j' => colPropInC T_arr inAll j j').isSome := by
      rw [List.find?_isSome]
      refine ⟨j, List.mem_finRange j, (hcolProp_iff j j).mpr ⟨hj_in, hj_in, rfl⟩⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have hprop := List.find?_some (p := fun j' => colPropInC T_arr inAll j j') hr
    rw [hcolProp_iff] at hprop
    have hr_in : inAll r = true := hprop.2.1
    have hr_sp : Submodule.span ℝ {u j} = Submodule.span ℝ {u r} := hprop.2.2
    have hpred : (fun j' => colPropInC T_arr inAll r j') = (fun j' => colPropInC T_arr inAll j j') := by
      ext j'
      rw [Bool.eq_iff_iff, hcolProp_iff, hcolProp_iff]
      constructor
      · rintro ⟨_, hj', h⟩
        exact ⟨hj_in, hj', hr_sp.trans h⟩
      · rintro ⟨_, hj', h⟩
        exact ⟨hr_in, hj', hr_sp.symm.trans h⟩
    have hrep_eq : colRepInC T_arr inAll j = r := by
      dsimp only [colRepInC]; rw [hr]; rfl
    have hrr : colRepInC T_arr inAll r = r := by
      dsimp only [colRepInC]; rw [hpred, hr]; rfl
    rw [hrep_eq]
    refine ⟨?_, hr_sp.symm⟩
    simp only [isColRepAll, isColRep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr_in, hrr⟩
  have hrowRep_spec : ∀ i : Fin m, isIdMat (P i) = false →
      isRowRepAll P (rowRepInC T_arr inAll i) = true ∧
      LinearMap.ker (f (rowRepInC T_arr inAll i)) = LinearMap.ker (f i) := by
    intro i hi
    have hi_in : inAll i = true := by simp [inAll, hi]
    have hsome : ((List.finRange m).find? fun i' => rowPropInC T_arr inAll i i').isSome := by
      rw [List.find?_isSome]
      refine ⟨i, List.mem_finRange i, (hrowProp_iff i i).mpr ⟨hi_in, hi_in, rfl⟩⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have hprop := List.find?_some (p := fun i' => rowPropInC T_arr inAll i i') hr
    rw [hrowProp_iff] at hprop
    have hr_in : inAll r = true := hprop.2.1
    have hr_ker : LinearMap.ker (f i) = LinearMap.ker (f r) := hprop.2.2
    have hpred : (fun i' => rowPropInC T_arr inAll r i') = (fun i' => rowPropInC T_arr inAll i i') := by
      ext i'
      rw [Bool.eq_iff_iff, hrowProp_iff, hrowProp_iff]
      constructor
      · rintro ⟨_, hi', h⟩
        exact ⟨hi_in, hi', hr_ker.trans h⟩
      · rintro ⟨_, hi', h⟩
        exact ⟨hr_in, hi', hr_ker.symm.trans h⟩
    have hrep_eq : rowRepInC T_arr inAll i = r := by
      dsimp only [rowRepInC]; rw [hr]; rfl
    have hrr : rowRepInC T_arr inAll r = r := by
      dsimp only [rowRepInC]; rw [hpred, hr]; rfl
    rw [hrep_eq]
    refine ⟨?_, hr_ker.symm⟩
    simp only [isRowRepAll, isRowRep, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hr_in, hrr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj : isIdMat (P j.1) = false := by
      have := j.2
      simp only [isColRepAll, isColRep, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
    exact hu_ne j.1 hj
  · intro i
    have hi : isIdMat (P i.1) = false := by
      have := i.2
      simp only [isRowRepAll, isRowRep, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
    exact hf_ne i.1 hi
  · intro j₁ j₂ hsp
    have hj₁ : inAll j₁.1 = true := by
      have := j₁.2
      simp only [isColRepAll, isColRep, Bool.and_eq_true] at this
      exact this.1
    have hj₂ : inAll j₂.1 = true := by
      have := j₂.2
      simp only [isColRepAll, isColRep, Bool.and_eq_true] at this
      exact this.1
    have hpred : (fun k => colPropInC T_arr inAll j₁.1 k) =
        (fun k => colPropInC T_arr inAll j₂.1 k) := by
      ext k
      rw [Bool.eq_iff_iff, hcolProp_iff, hcolProp_iff]
      constructor
      · rintro ⟨_, hk, h⟩
        exact ⟨hj₂, hk, hsp.symm.trans h⟩
      · rintro ⟨_, hk, h⟩
        exact ⟨hj₁, hk, hsp.trans h⟩
    have hrep1 : colRepInC T_arr inAll j₁.1 = j₁.1 := by
      have := j₁.2
      simp only [isColRepAll, isColRep, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hrep2 : colRepInC T_arr inAll j₂.1 = j₂.1 := by
      have := j₂.2
      simp only [isColRepAll, isColRep, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hsome : ((List.finRange m).find? fun k => colPropInC T_arr inAll j₁.1 k).isSome := by
      rw [List.find?_isSome]
      exact ⟨j₁.1, List.mem_finRange j₁.1, (hcolProp_iff j₁.1 j₁.1).mpr ⟨hj₁, hj₁, rfl⟩⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have hr1 : colRepInC T_arr inAll j₁.1 = r := by simp [colRepInC, hr]
    have hr2 : colRepInC T_arr inAll j₂.1 = r := by simp [colRepInC, ← hpred, hr]
    exact Subtype.ext (hrep1.symm.trans (hr1.trans (hr2.symm.trans hrep2)))
  · intro i₁ i₂ hker
    have hi₁ : inAll i₁.1 = true := by
      have := i₁.2
      simp only [isRowRepAll, isRowRep, Bool.and_eq_true] at this
      exact this.1
    have hi₂ : inAll i₂.1 = true := by
      have := i₂.2
      simp only [isRowRepAll, isRowRep, Bool.and_eq_true] at this
      exact this.1
    have hpred : (fun k => rowPropInC T_arr inAll i₁.1 k) =
        (fun k => rowPropInC T_arr inAll i₂.1 k) := by
      ext k
      rw [Bool.eq_iff_iff, hrowProp_iff, hrowProp_iff]
      constructor
      · rintro ⟨_, hk, h⟩
        exact ⟨hi₂, hk, hker.symm.trans h⟩
      · rintro ⟨_, hk, h⟩
        exact ⟨hi₁, hk, hker.trans h⟩
    have hrep1 : rowRepInC T_arr inAll i₁.1 = i₁.1 := by
      have := i₁.2
      simp only [isRowRepAll, isRowRep, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hrep2 : rowRepInC T_arr inAll i₂.1 = i₂.1 := by
      have := i₂.2
      simp only [isRowRepAll, isRowRep, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    have hsome : ((List.finRange m).find? fun k => rowPropInC T_arr inAll i₁.1 k).isSome := by
      rw [List.find?_isSome]
      exact ⟨i₁.1, List.mem_finRange i₁.1, (hrowProp_iff i₁.1 i₁.1).mpr ⟨hi₁, hi₁, rfl⟩⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
    have hr1 : rowRepInC T_arr inAll i₁.1 = r := by simp [rowRepInC, hr]
    have hr2 : rowRepInC T_arr inAll i₂.1 = r := by simp [rowRepInC, ← hpred, hr]
    exact Subtype.ext (hrep1.symm.trans (hr1.trans (hr2.symm.trans hrep2)))
  · intro L
    constructor
    · rintro ⟨Q, ⟨k, rfl⟩, hQk, rfl⟩
      have hk : isIdMat (P k) = false := by
        have h1 : ratMatToEnd (P k) ≠ 1 := by
          intro heq
          have hker_eq : LinearMap.ker (ratMatToEnd (P k)) = ⊥ := by
            rw [heq]; exact LinearMap.ker_id
          have hfin := hQk.2
          change Module.finrank ℝ (LinearMap.ker (ratMatToEnd (P k))) = 1 at hfin
          rw [hker_eq, finrank_bot] at hfin
          exact Nat.zero_ne_one hfin
        exact Bool.eq_false_iff.mpr fun ht => h1 ((isIdMat_eq_true_iff (P k)).mp ht)
      have hfu_ne : f k (u k) ≠ 0 := by rw [hfu_one k hk]; exact one_ne_zero
      have hPeq := ratMatToEnd_eq_rankOneProj hQk hfu_ne
      have hker_k : LinearMap.ker (ratMatToEnd (P k)) = Submodule.span ℝ {u k} := by
        calc LinearMap.ker (ratMatToEnd (P k))
            = LinearMap.ker (rankOneProj (u k) (f k) hfu_ne) := by rw [hPeq]
          _ = Submodule.span ℝ {u k} := rankOneProj_ker _ _ _
      obtain ⟨hr_rep, hr_sp⟩ := hcolRep_spec k hk
      exact ⟨⟨colRepInC T_arr inAll k, hr_rep⟩, hr_sp.trans hker_k.symm⟩
    · rintro ⟨j, rfl⟩
      have hj : isIdMat (P j.1) = false := by
        have := j.2
        simp only [isColRepAll, isColRep, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hfu_ne : f j.1 (u j.1) ≠ 0 := by rw [hfu_one j.1 hj]; exact one_ne_zero
      have hPeq := ratMatToEnd_eq_rankOneProj (hcor j.1 hj) hfu_ne
      refine ⟨ratMatToEnd (P j.1), ⟨j.1, rfl⟩, hcor j.1 hj, ?_⟩
      rw [hPeq, rankOneProj_ker]
  · intro H
    constructor
    · rintro ⟨Q, ⟨k, rfl⟩, hQk, rfl⟩
      have hk : isIdMat (P k) = false := by
        have h1 : ratMatToEnd (P k) ≠ 1 := by
          intro heq
          have hker_eq : LinearMap.ker (ratMatToEnd (P k)) = ⊥ := by
            rw [heq]; exact LinearMap.ker_id
          have hfin := hQk.2
          change Module.finrank ℝ (LinearMap.ker (ratMatToEnd (P k))) = 1 at hfin
          rw [hker_eq, finrank_bot] at hfin
          exact Nat.zero_ne_one hfin
        exact Bool.eq_false_iff.mpr fun ht => h1 ((isIdMat_eq_true_iff (P k)).mp ht)
      have hfu_ne : f k (u k) ≠ 0 := by rw [hfu_one k hk]; exact one_ne_zero
      have hPeq := ratMatToEnd_eq_rankOneProj hQk hfu_ne
      have hrng_k : LinearMap.range (ratMatToEnd (P k)) = LinearMap.ker (f k) := by
        calc LinearMap.range (ratMatToEnd (P k))
            = LinearMap.range (rankOneProj (u k) (f k) hfu_ne) := by rw [hPeq]
          _ = LinearMap.ker (f k) := rankOneProj_range _ _ _
      obtain ⟨hr_rep, hr_ker⟩ := hrowRep_spec k hk
      exact ⟨⟨rowRepInC T_arr inAll k, hr_rep⟩, hr_ker.trans hrng_k.symm⟩
    · rintro ⟨i, rfl⟩
      have hi : isIdMat (P i.1) = false := by
        have := i.2
        simp only [isRowRepAll, isRowRep, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hfu_ne : f i.1 (u i.1) ≠ 0 := by rw [hfu_one i.1 hi]; exact one_ne_zero
      have hPeq := ratMatToEnd_eq_rankOneProj (hcor i.1 hi) hfu_ne
      refine ⟨ratMatToEnd (P i.1), ⟨i.1, rfl⟩, hcor i.1 hi, ?_⟩
      rw [hPeq, rankOneProj_range]

lemma bipDist_and_treeReach_props {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hirr : IsIrreducibleAct (ratGenSet P)) (hdim : 2 ≤ d) :
    ∃ root : Fin m ⊕ Fin m, bipRoot? P = some root ∧
      (∀ v : Fin m ⊕ Fin m,
        (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
        (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true) →
        bipTreeReach P root root v = true ∧
        treeScaleDen P root v ≠ 0 ∧
        (v ≠ root → bipAdj P (bipParent P root v) v = true ∧
          bipDist P root (bipParent P root v) + 1 = bipDist P root v ∧
          edgeAbsWeight P (bipParent P root v) v ≠ 0)) := by
  obtain ⟨hu_ne, hf_ne, hker_dist, himg_dist, hocc_ker, hocc_img⟩ :=
    ratTransverseGraph_props hvalid hirr hdim
  let TG : TransverseGraph (Fin d → ℝ) :=
    { KerIdx := {j : Fin m // isColRepAll P j = true}
      ImgIdx := {i : Fin m // isRowRepAll P i = true}
      kerVec := fun j => ratVecToReal (pivotCol (P j.1))
      imgFunc := fun i => ratFuncToDual (pivotRow (P i.1))
      kerVec_ne_zero := hu_ne
      imgFunc_ne_zero := hf_ne
      ker_distinct := hker_dist
      img_distinct := himg_dist }
  have hTG : IsTransverseGraphOf TG (ratGenSet P) := ⟨hocc_ker, hocc_img⟩
  have hG : ∀ Q ∈ ratGenSet P, IsAllowedGen Q := by
    rintro _ ⟨k, rfl⟩
    exact hvalid.2 k
  have hdim' : 2 ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa using hdim
  obtain ⟨⟨j_any⟩, _, hconn⟩ := transverse_connected hG hirr hdim' hTG
  have hfind_root : ((List.finRange m).find? fun j => isColRepAll P j).isSome := by
    rw [List.find?_isSome]
    exact ⟨j_any.1, List.mem_finRange j_any.1, j_any.2⟩
  obtain ⟨j₀, hj₀_find⟩ := Option.isSome_iff_exists.mp hfind_root
  have hj₀ : isColRepAll P j₀ = true :=
    List.find?_some (p := fun j => isColRepAll P j) hj₀_find
  let root : Fin m ⊕ Fin m := Sum.inl j₀
  have hroot : bipRoot? P = some root := by
    simp [bipRoot?, hj₀_find, root]
  let fromTG : (TG.KerIdx ⊕ TG.ImgIdx) → Fin m ⊕ Fin m := fun x =>
    match x with
    | Sum.inl j => Sum.inl j.1
    | Sum.inr i => Sum.inr i.1
  let isValid : Fin m ⊕ Fin m → Prop := fun v =>
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  have hTG_adj : ∀ a b : TG.KerIdx ⊕ TG.ImgIdx,
      TG.BipartiteAdj a b → bipAdj P (fromTG a) (fromTG b) = true := by
    intro a b hab
    cases a with
    | inl j =>
      cases b with
      | inl _ => exact False.elim hab
      | inr i =>
        have hne : TG.imgFunc i (TG.kerVec j) ≠ 0 := hab
        have hne_q : contactArray P i.1 j.1 ≠ 0 := by
          intro h0
          apply hne
          change ratFuncToDual (pivotRow (P i.1)) (ratVecToReal (pivotCol (P j.1))) = 0
          rw [ratFuncToDual_ratVecToReal]
          change ((contactArray P i.1 j.1 : ℚ) : ℝ) = 0
          simp [h0]
        simp [bipAdj, fromTG, j.2, i.2, hne_q]
    | inr i =>
      cases b with
      | inl j =>
        have hne : TG.imgFunc i (TG.kerVec j) ≠ 0 := hab
        have hne_q : contactArray P i.1 j.1 ≠ 0 := by
          intro h0
          apply hne
          change ratFuncToDual (pivotRow (P i.1)) (ratVecToReal (pivotCol (P j.1))) = 0
          rw [ratFuncToDual_ratVecToReal]
          change ((contactArray P i.1 j.1 : ℚ) : ℝ) = 0
          simp [h0]
        simp [bipAdj, fromTG, j.2, i.2, hne_q]
      | inr _ => exact False.elim hab
  let adj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    bipAdj P (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
  have hreach_valid : ∀ v : Fin m ⊕ Fin m, isValid v →
      DiReach (fun a b => adj a b = true) (finSumFinEquiv root) (finSumFinEquiv v) := by
    have haux : ∀ a b : TG.KerIdx ⊕ TG.ImgIdx, DiReach TG.BipartiteAdj a b →
        DiReach (fun x y => adj x y = true) (finSumFinEquiv (fromTG a)) (finSumFinEquiv (fromTG b)) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        refine Relation.ReflTransGen.tail ih ?_
        simp [adj, hTG_adj _ _ hbc]
    intro v hv
    have hv_tg : ∃ v_tg : TG.KerIdx ⊕ TG.ImgIdx, fromTG v_tg = v := by
      rcases hv with ⟨j, rfl, hj⟩ | ⟨i, rfl, hi⟩
      · exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    obtain ⟨v_tg, rfl⟩ := hv_tg
    exact haux (Sum.inl ⟨j₀, hj₀⟩) v_tg (hconn (Sum.inl ⟨j₀, hj₀⟩) v_tg)
  have hvalid_of_adj : ∀ {u v : Fin m ⊕ Fin m}, bipAdj P u v = true → isValid u := by
    intro u v huv
    cases u with
    | inl j =>
      cases v with
      | inl _ => simp [bipAdj] at huv
      | inr i =>
        simp only [bipAdj, Bool.and_eq_true] at huv
        exact Or.inl ⟨j, rfl, huv.1.1⟩
    | inr i =>
      cases v with
      | inl j =>
        simp only [bipAdj, Bool.and_eq_true] at huv
        exact Or.inr ⟨i, rfl, huv.1.2⟩
      | inr _ => simp [bipAdj] at huv
  have hdist_spec : ∀ v : Fin m ⊕ Fin m, isValid v →
      bipDist P root v < m + m ∧
      boolMatPow adj (bipDist P root v) (finSumFinEquiv root) (finSumFinEquiv v) = true ∧
      (∀ t < bipDist P root v, boolMatPow adj t (finSumFinEquiv root) (finSumFinEquiv v) = false) := by
    intro v hv
    obtain ⟨t, ht_lt, hpow⟩ := exists_short_walk_of_diReach adj (hreach_valid v hv)
    have hsome : ((List.range (m + m)).find? fun s =>
        boolMatPow adj s (finSumFinEquiv root) (finSumFinEquiv v)).isSome := by
      rw [List.find?_isSome]
      exact ⟨t, List.mem_range.mpr ht_lt, hpow⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    have hdist_eq : bipDist P root v = d := by
      change ((List.range (m + m)).find? fun s =>
        boolMatPow adj s (finSumFinEquiv root) (finSumFinEquiv v)).getD 0 = d
      rw [hd]
      rfl
    rw [List.find?_eq_some_iff_getElem] at hd
    rcases hd with ⟨hd_pow, i, hi_lt, hi_eq, hmin⟩
    have hi_len : i < m + m := by simpa [List.length_range] using hi_lt
    have hi_val : i = d := by
      rw [← hi_eq, List.getElem_range]
    subst hi_val
    refine ⟨by omega, ?_, ?_⟩
    · rw [hdist_eq]; exact hd_pow
    · intro s hs
      rw [hdist_eq] at hs
      have hnot := hmin s hs
      rw [List.getElem_range] at hnot
      simpa using hnot
  have hparent_props : ∀ v : Fin m ⊕ Fin m, isValid v → v ≠ root →
      bipAdj P (bipParent P root v) v = true ∧
      bipDist P root (bipParent P root v) + 1 = bipDist P root v ∧
      edgeAbsWeight P (bipParent P root v) v ≠ 0 := by
    intro v hv hv_ne
    obtain ⟨hd_lt, hd_pow, hd_min⟩ := hdist_spec v hv
    have hd_pos : 0 < bipDist P root v := by
      by_contra h0
      have hd0 : bipDist P root v = 0 := by omega
      rw [hd0, boolMatPow] at hd_pow
      simp only [decide_eq_true_eq] at hd_pow
      exact hv_ne (finSumFinEquiv.injective hd_pow.symm)
    let d' := bipDist P root v - 1
    have hd_eq : bipDist P root v = d' + 1 := (Nat.sub_add_cancel hd_pos).symm
    have hd_pow' : boolMatPow adj (d' + 1) (finSumFinEquiv root) (finSumFinEquiv v) = true := by
      rwa [← hd_eq]
    obtain ⟨p', hp'_pow, hp'_adj⟩ := (boolMatPow_add adj d' 1 _ _).mp hd_pow'
    have hp'_adj1 : adj p' (finSumFinEquiv v) = true := by
      simpa [boolMatPow, boolMatMul] using hp'_adj
    let p : Fin m ⊕ Fin m := finSumFinEquiv.symm p'
    have hp_adj : bipAdj P p v = true := by
      simpa [adj, p] using hp'_adj1
    have hp_valid : isValid p := hvalid_of_adj hp_adj
    have hp_dist : bipDist P root p = d' := by
      obtain ⟨hp_lt, hp_d_pow, _⟩ := hdist_spec p hp_valid
      have hle : bipDist P root p ≤ d' := by
        by_contra hgt
        have hlt : d' < bipDist P root p := by omega
        have hfalse := (hdist_spec p hp_valid).2.2 d' hlt
        have hp_pow'' : boolMatPow adj d' (finSumFinEquiv root) (finSumFinEquiv p) = true := by
          simpa [p] using hp'_pow
        rw [hp_pow''] at hfalse
        exact Bool.false_ne_true hfalse.symm
      have hge : d' ≤ bipDist P root p := by
        by_contra hlt
        have hs : bipDist P root p + 1 < bipDist P root v := by omega
        have hfalse := hd_min (bipDist P root p + 1) hs
        have htrue : boolMatPow adj (bipDist P root p + 1) (finSumFinEquiv root) (finSumFinEquiv v) = true :=
          (boolMatPow_add adj (bipDist P root p) 1 _ _).mpr
            ⟨finSumFinEquiv p, hp_d_pow, by simpa [boolMatPow, boolMatMul, adj] using hp_adj⟩
        rw [htrue] at hfalse
        exact Bool.false_ne_true hfalse.symm
      omega
    let verts : List (Fin m ⊕ Fin m) :=
      (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr
    have hp_mem : p ∈ verts := by
      cases p with
      | inl j => simp [verts]
      | inr i => simp [verts]
    have hfind_p : (verts.find? fun q =>
        bipAdj P q v && decide (bipDist P root q + 1 = bipDist P root v)).isSome := by
      rw [List.find?_isSome]
      refine ⟨p, hp_mem, ?_⟩
      simp [hp_adj, hp_dist, hd_eq]
    obtain ⟨q, hq_find⟩ := Option.isSome_iff_exists.mp hfind_p
    have hq_spec := List.find?_some (p := fun q =>
      bipAdj P q v && decide (bipDist P root q + 1 = bipDist P root v)) hq_find
    have hparent_eq : bipParent P root v = q := by
      dsimp only [bipParent]
      change (verts.find? fun p =>
        bipAdj P p v && decide (bipDist P root p + 1 = bipDist P root v)).getD root = q
      rw [hq_find]
      rfl
    rw [hparent_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_spec
    have hw_ne : edgeAbsWeight P q v ≠ 0 := by
      have hadj := hq_spec.1
      cases q with
      | inl j =>
        cases v with
        | inl _ => simp [bipAdj] at hadj
        | inr i =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at hadj
          simpa [edgeAbsWeight] using hadj.2
      | inr i =>
        cases v with
        | inl j =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at hadj
          simpa [edgeAbsWeight] using hadj.2
        | inr _ => simp [bipAdj] at hadj
    exact ⟨hq_spec.1, hq_spec.2, hw_ne⟩
  let treeAdj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    let va := finSumFinEquiv.symm a
    let vb := finSumFinEquiv.symm b
    decide (vb ≠ root) && decide (bipParent P root vb = va)
  have htree_reach : ∀ n : ℕ, ∀ v : Fin m ⊕ Fin m, isValid v →
      bipDist P root v = n → bipTreeReach P root root v = true := by
    intro n
    induction n with
    | zero =>
      intro v hv hd0
      have hv_root : v = root := by
        by_contra hne
        have hdist := (hparent_props v hv hne).2.1
        omega
      subst hv_root
      rw [show bipTreeReach P root root root = true from
        (boolMatPow_reach_iff_diReach treeAdj _ _).mpr Relation.ReflTransGen.refl]
    | succ n ih =>
      intro v hv hdn
      have hne : v ≠ root := by
        intro hvr
        subst hvr
        have hm_pos : 0 < m + m := by have := j₀.isLt; omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
        have hd0 : bipDist P root root = 0 := by
          simp [bipDist, hk, List.range_succ_eq_map, boolMatPow]
        omega
      obtain ⟨hadj, hdist_p, _⟩ := hparent_props v hv hne
      have hp_valid : isValid (bipParent P root v) := hvalid_of_adj hadj
      have hp_reach := ih (bipParent P root v) hp_valid (by omega)
      change boolMatPow (fun a b => decide (a = b) || treeAdj a b) (m + m)
        (finSumFinEquiv root) (finSumFinEquiv v) = true
      rw [boolMatPow_reach_iff_diReach]
      refine Relation.ReflTransGen.tail ((boolMatPow_reach_iff_diReach treeAdj _ _).mp hp_reach) ?_
      simp [treeAdj, hne]
  have hlist_prod_ne_zero : ∀ l : List ℚ, (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.prod_cons]
      exact mul_ne_zero (hl a List.mem_cons_self)
        (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
  refine ⟨root, hroot, fun v hv => ?_⟩
  refine ⟨htree_reach (bipDist P root v) v hv rfl, ?_, hparent_props v hv⟩
  dsimp only [treeScaleDen]
  apply hlist_prod_ne_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  split_ifs with hc
  · rcases hc with ⟨hc_ne, hc_reach, _⟩
    have hc_valid : isValid c := by
      have hdi : DiReach (fun a b => treeAdj a b = true) (finSumFinEquiv c) (finSumFinEquiv v) :=
        (boolMatPow_reach_iff_diReach treeAdj _ _).mp hc_reach
      have haux : ∀ a b : Fin (m + m), DiReach (fun x y => treeAdj x y = true) a b →
          isValid (finSumFinEquiv.symm b) → isValid (finSumFinEquiv.symm a) := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => exact id
        | @head x y hxy _ ih =>
          intro hy_v
          have hy_valid := ih hy_v
          simp only [treeAdj, Bool.and_eq_true, decide_eq_true_eq] at hxy
          have hadj_xy : bipAdj P (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) = true := by
            rw [← hxy.2]
            exact (hparent_props _ hy_valid hxy.1).1
          exact hvalid_of_adj hadj_xy
      simpa using haux (finSumFinEquiv c) (finSumFinEquiv v) hdi (by simpa using hv)
    exact (hparent_props c hc_valid hc_ne).2.2
  · exact one_ne_zero

/-- On every tree edge `(bipParent P root c, c)` (for valid `c ≠ root`), the tree-propagated
scale `s(v) = treeScaleNum / treeScaleDen` satisfies `s(parent c) * s(c) * |w(parent c, c)| = 1`.
*Proof hint*: The tree ancestors of `c` equal `{c} ∪ (tree ancestors of parent c)`, and since
`bipDist (parent c) + 1 = bipDist c`, the parities relative to `c` vs `parent c` flip, swapping
`treeScaleNum` and `treeScaleDen` except for the single factor `edgeAbsWeight (parent c) c`! -/
lemma treeScale_tree_edge_unit {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hirr : IsIrreducibleAct (ratGenSet P)) (hdim : 2 ≤ d)
    {root c : Fin m ⊕ Fin m} (hroot : bipRoot? P = some root)
    (hc_mem : (∃ j, c = Sum.inl j ∧ isColRepAll P j = true) ∨
              (∃ i, c = Sum.inr i ∧ isRowRepAll P i = true))
    (hc_ne : c ≠ root) :
    (treeScaleNum P root (bipParent P root c) / treeScaleDen P root (bipParent P root c)) *
      (treeScaleNum P root c / treeScaleDen P root c) *
      edgeAbsWeight P (bipParent P root c) c = 1 := by
  obtain ⟨root', hroot', hprops⟩ := bipDist_and_treeReach_props hvalid hirr hdim
  have hroot_eq : root' = root := Option.some.inj (hroot'.symm.trans hroot)
  rw [hroot_eq] at hprops
  let isValid : Fin m ⊕ Fin m → Prop := fun v =>
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  have hvalid_of_adj : ∀ {u v : Fin m ⊕ Fin m}, bipAdj P u v = true → isValid u ∧ isValid v := by
    intro u v huv
    cases u with
    | inl j =>
      cases v with
      | inl _ => simp [bipAdj] at huv
      | inr i =>
        simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
        exact ⟨Or.inl ⟨j, rfl, huv.1.1⟩, Or.inr ⟨i, rfl, huv.1.2⟩⟩
    | inr i =>
      cases v with
      | inl j =>
        simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
        exact ⟨Or.inr ⟨i, rfl, huv.1.2⟩, Or.inl ⟨j, rfl, huv.1.1⟩⟩
      | inr _ => simp [bipAdj] at huv
  let p := bipParent P root c
  obtain ⟨_, hden_c_ne, hc_sub⟩ := hprops c hc_mem
  obtain ⟨hadj_pc, hdist_pc, hw_ne⟩ := hc_sub hc_ne
  have hp_mem : isValid p := (hvalid_of_adj hadj_pc).1
  obtain ⟨_, hden_p_ne, _⟩ := hprops p hp_mem
  let treeAdj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    let va := finSumFinEquiv.symm a
    let vb := finSumFinEquiv.symm b
    decide (vb ≠ root) && decide (bipParent P root vb = va)
  have hreach_iff : ∀ x v : Fin m ⊕ Fin m,
      bipTreeReach P root x v = true ↔
        DiReach (fun a b => treeAdj a b = true) (finSumFinEquiv x) (finSumFinEquiv v) :=
    fun x v => boolMatPow_reach_iff_diReach treeAdj _ _
  have hreach_valid : ∀ a b : Fin (m + m),
      DiReach (fun x y => treeAdj x y = true) a b →
      isValid (finSumFinEquiv.symm b) → isValid (finSumFinEquiv.symm a) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | @head x y hxy _ ih =>
      intro hb
      have hy := ih hb
      simp only [treeAdj, Bool.and_eq_true, decide_eq_true_eq] at hxy
      have hadj_xy : bipAdj P (finSumFinEquiv.symm x) (finSumFinEquiv.symm y) = true := by
        rw [← hxy.2]
        exact ((hprops _ hy).2.2 hxy.1).1
      exact (hvalid_of_adj hadj_xy).1
  have hdist_mono : ∀ a b : Fin (m + m),
      DiReach (fun x y => treeAdj x y = true) a b →
      isValid (finSumFinEquiv.symm b) →
      bipDist P root (finSumFinEquiv.symm a) ≤ bipDist P root (finSumFinEquiv.symm b) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => le_rfl
    | @head x y hxy _ ih =>
      intro hb
      have hy := hreach_valid _ _ ‹DiReach _ y b› hb
      simp only [treeAdj, Bool.and_eq_true, decide_eq_true_eq] at hxy
      have hsub := (hprops _ hy).2.2 hxy.1
      have hdist_xy : bipDist P root (finSumFinEquiv.symm x) + 1 =
          bipDist P root (finSumFinEquiv.symm y) := by
        rw [← hxy.2]; exact hsub.2.1
      have ihb := ih hb
      omega
  have hnot_reach_cp : bipTreeReach P root c p = false := by
    rw [Bool.eq_false_iff]
    intro hcp
    rw [hreach_iff] at hcp
    have hle := hdist_mono _ _ hcp (by simpa using hp_mem)
    simp only [finSumFinEquiv.symm_apply_apply] at hle
    change bipDist P root c ≤ bipDist P root (bipParent P root c) at hle
    omega
  have hreach_c_iff : ∀ x : Fin m ⊕ Fin m,
      bipTreeReach P root x c = true ↔ x = c ∨ bipTreeReach P root x p = true := by
    intro x
    rw [hreach_iff, hreach_iff]
    constructor
    · intro hxc
      rcases Relation.ReflTransGen.cases_tail hxc with hEq | ⟨y, hyx, hyc⟩
      · left
        exact finSumFinEquiv.injective hEq.symm
      · right
        simp only [treeAdj, Bool.and_eq_true, decide_eq_true_eq,
          finSumFinEquiv.symm_apply_apply] at hyc
        have hyp : y = finSumFinEquiv p := by
          apply finSumFinEquiv.symm.injective
          rw [finSumFinEquiv.symm_apply_apply]
          exact hyc.2.symm
        rwa [← hyp]
    · rintro (rfl | hxp)
      · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.tail hxp ?_
        simp [treeAdj, hc_ne, p]
  have hdist_pc' : bipDist P root p + 1 = bipDist P root c := hdist_pc
  have hmod2 : ∀ x : Fin m ⊕ Fin m,
      (bipDist P root x % 2 = bipDist P root c % 2 ↔
        bipDist P root x % 2 ≠ bipDist P root p % 2) ∧
      (bipDist P root x % 2 ≠ bipDist P root c % 2 ↔
        bipDist P root x % 2 = bipDist P root p % 2) := by
    intro x
    omega
  have hnum_c_eq_den_p : treeScaleNum P root c = treeScaleDen P root p := by
    simp only [treeScaleNum, treeScaleDen]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases hxc : x = c
    · subst hxc
      simp [hnot_reach_cp]
    · have hrc := hreach_c_iff x
      have hpar := (hmod2 x).2
      simp only [hxc, false_or] at hrc
      simp only [hrc, hpar]
  let verts : List (Fin m ⊕ Fin m) :=
    (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr
  have hverts_nodup : verts.Nodup := by
    apply List.Nodup.append
    · exact (List.nodup_finRange m).map Sum.inl_injective
    · exact (List.nodup_finRange m).map Sum.inr_injective
    · intro x hx₁ hx₂
      simp only [List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨a, _, rfl⟩
      rcases hx₂ with ⟨b, _, h⟩
      cases h
  have hverts_mem : ∀ x : Fin m ⊕ Fin m, x ∈ verts := by
    intro x
    cases x with
    | inl j => simp [verts]
    | inr i => simp [verts]
  have hprod_eq : ∀ g : (Fin m ⊕ Fin m) → ℚ,
      (verts.map g).prod = ∏ x : Fin m ⊕ Fin m, g x := by
    intro g
    rw [← List.prod_toFinset g hverts_nodup]
    apply Finset.prod_congr
    · ext x
      simp [hverts_mem x]
    · intro x _; rfl
  have hden_c_eq : treeScaleDen P root c =
      edgeAbsWeight P p c * treeScaleNum P root p := by
    let g_den : (Fin m ⊕ Fin m) → ℚ := fun x =>
      if x ≠ root ∧ bipTreeReach P root x c = true ∧
          bipDist P root x % 2 = bipDist P root c % 2 then
        edgeAbsWeight P (bipParent P root x) x
      else 1
    let g_num : (Fin m ⊕ Fin m) → ℚ := fun x =>
      if x ≠ root ∧ bipTreeReach P root x p = true ∧
          bipDist P root x % 2 ≠ bipDist P root p % 2 then
        edgeAbsWeight P (bipParent P root x) x
      else 1
    change (verts.map g_den).prod = edgeAbsWeight P p c * (verts.map g_num).prod
    rw [hprod_eq g_den, hprod_eq g_num]
    rw [← Finset.mul_prod_erase Finset.univ g_den (Finset.mem_univ c)]
    rw [← Finset.mul_prod_erase Finset.univ g_num (Finset.mem_univ c)]
    have hgc_den : g_den c = edgeAbsWeight P p c := by
      have hcc : bipTreeReach P root c c = true :=
        (hreach_iff c c).mpr Relation.ReflTransGen.refl
      simp [g_den, hc_ne, hcc, p]
    have hgc_num : g_num c = 1 := by
      simp [g_num, hnot_reach_cp]
    rw [hgc_den, hgc_num, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
    have hrc := hreach_c_iff x
    have hpar := (hmod2 x).1
    simp only [hxc, false_or] at hrc
    simp only [g_den, g_num, hrc, hpar]
  have hnum_p_ne : treeScaleNum P root p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_c_eq
    exact hden_c_ne hden_c_eq
  dsimp only [p] at hden_p_ne hnum_p_ne hnum_c_eq_den_p hden_c_eq
  rw [hnum_c_eq_den_p, hden_c_eq]
  field_simp [hden_p_ne, hnum_p_ne, hw_ne]

/-- For an irreducible rational input with `d ≥ 2`, `allEdgesUnitScaled P = true` if and only if
there exist nonzero real scalings `α_j, β_i` making `(β_i f_i)(α_j u_j) ∈ {0, 1, -1}` for all
deduplicated vertices `j, i`.
*Proof hint*: `(→)`: set `α_j = treeScale (Sum.inl j)` and `β_i = treeScale (Sum.inr i)`.
`(←)`: given ANY `α_j, β_i` with `|β_i α_j T_{ij}| = 1` on edges, normalize `α'_j = |α_j| / |α_{j₀}|`
and `β'_i = |β_i| * |α_{j₀}|` where `root = Sum.inl j₀`, and prove by induction on `bipDist` along
the spanning tree using `treeScale_tree_edge_unit` that `α'_j = treeScale (Sum.inl j)` and
`β'_i = treeScale (Sum.inr i)`! -/
lemma exists_signed_rescaling_iff_allEdgesUnitScaled {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hirr : IsIrreducibleAct (ratGenSet P)) (hdim : 2 ≤ d) :
    allEdgesUnitScaled P = true ↔
      ∃ (α : {j : Fin m // isColRepAll P j = true} → ℝ)
        (β : {i : Fin m // isRowRepAll P i = true} → ℝ),
        (∀ j, α j ≠ 0) ∧ (∀ i, β i ≠ 0) ∧
        (∀ j i,
          let val := β i * α j * (contactArray P i.1 j.1 : ℝ)
          val = 0 ∨ val = 1 ∨ val = -1) := by
  obtain ⟨root, hroot, hprops⟩ := bipDist_and_treeReach_props hvalid hirr hdim
  have hroot_inl : ∃ j₀ : Fin m, isColRepAll P j₀ = true ∧ root = Sum.inl j₀ := by
    have h := hroot
    simp only [bipRoot?, Option.map_eq_some_iff] at h
    obtain ⟨j₀, hj₀, rfl⟩ := h
    exact ⟨j₀, List.find?_some (p := fun j => isColRepAll P j) hj₀, rfl⟩
  obtain ⟨j₀, hj₀, hroot_eq⟩ := hroot_inl
  let isValid : Fin m ⊕ Fin m → Prop := fun v =>
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  let s : (Fin m ⊕ Fin m) → ℚ := fun v => treeScaleNum P root v / treeScaleDen P root v
  have hroot_num : treeScaleNum P root root = 1 := by
    let treeAdj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
      let va := finSumFinEquiv.symm a
      let vb := finSumFinEquiv.symm b
      decide (vb ≠ root) && decide (bipParent P root vb = va)
    have hno_into_root : ∀ c : Fin m ⊕ Fin m, c ≠ root → bipTreeReach P root c root = false := by
      intro c hc_ne
      rw [Bool.eq_false_iff]
      intro hreach
      have hdi := (boolMatPow_reach_iff_diReach treeAdj (finSumFinEquiv c) (finSumFinEquiv root)).mp hreach
      rcases Relation.ReflTransGen.cases_tail hdi with hEq | ⟨y, _, hyr⟩
      · exact hc_ne (finSumFinEquiv.injective hEq.symm)
      · simp [treeAdj] at hyr
    simp only [treeScaleNum]
    have hmap1 : ∀ c ∈ (List.map Sum.inl (List.finRange m) ++ List.map Sum.inr (List.finRange m)),
        (if c ≠ root ∧ bipTreeReach P root c root = true ∧
            bipDist P root c % 2 ≠ bipDist P root root % 2 then
          edgeAbsWeight P (bipParent P root c) c else 1) = (1 : ℚ) := by
      intro c _
      by_cases hc : c = root
      · simp [hc]
      · have hnr : bipTreeReach P root c root = false := hno_into_root c hc
        simp [hc, hnr]
    have hlist : List.map (fun c =>
        if c ≠ root ∧ bipTreeReach P root c root = true ∧
            bipDist P root c % 2 ≠ bipDist P root root % 2 then
          edgeAbsWeight P (bipParent P root c) c else 1)
        (List.map Sum.inl (List.finRange m) ++ List.map Sum.inr (List.finRange m)) =
        List.replicate (List.map Sum.inl (List.finRange m) ++ List.map Sum.inr (List.finRange m)).length 1 := by
      rw [List.map_eq_replicate_iff]
      exact hmap1
    rw [hlist, List.prod_replicate, one_pow]
  have hs_root : s root = 1 := by
    simp only [s, hroot_num]
    have hroot_den : treeScaleDen P root root = 1 := by
      let treeAdj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
        let va := finSumFinEquiv.symm a
        let vb := finSumFinEquiv.symm b
        decide (vb ≠ root) && decide (bipParent P root vb = va)
      have hno_into_root : ∀ c : Fin m ⊕ Fin m, c ≠ root → bipTreeReach P root c root = false := by
        intro c hc_ne
        rw [Bool.eq_false_iff]
        intro hreach
        have hdi := (boolMatPow_reach_iff_diReach treeAdj (finSumFinEquiv c) (finSumFinEquiv root)).mp hreach
        rcases Relation.ReflTransGen.cases_tail hdi with hEq | ⟨y, _, hyr⟩
        · exact hc_ne (finSumFinEquiv.injective hEq.symm)
        · simp [treeAdj] at hyr
      simp only [treeScaleDen]
      have hlist : List.map (fun c =>
          if c ≠ root ∧ bipTreeReach P root c root = true ∧
              bipDist P root c % 2 = bipDist P root root % 2 then
            edgeAbsWeight P (bipParent P root c) c else 1)
          (List.map Sum.inl (List.finRange m) ++ List.map Sum.inr (List.finRange m)) =
          List.replicate (List.map Sum.inl (List.finRange m) ++ List.map Sum.inr (List.finRange m)).length 1 := by
        rw [List.map_eq_replicate_iff]
        intro c _
        by_cases hc : c = root
        · simp [hc]
        · have hnr : bipTreeReach P root c root = false := hno_into_root c hc
          simp [hc, hnr]
      rw [hlist, List.prod_replicate, one_pow]
    rw [hroot_den, div_one]
  have hs_ne : ∀ v : Fin m ⊕ Fin m, isValid v → s v ≠ 0 := by
    intro v hv
    by_cases hv_root : v = root
    · rw [hv_root, hs_root]; exact one_ne_zero
    · have hunit := treeScale_tree_edge_unit hvalid hirr hdim hroot hv hv_root
      intro hs0
      change s (bipParent P root v) * s v * edgeAbsWeight P (bipParent P root v) v = 1 at hunit
      rw [hs0, mul_zero, zero_mul] at hunit
      exact zero_ne_one hunit
  constructor
  · intro hall
    simp only [allEdgesUnitScaled, hroot, decide_eq_true_eq] at hall
    refine ⟨fun j => (s (Sum.inl j.1) : ℝ), fun i => (s (Sum.inr i.1) : ℝ), ?_, ?_, ?_⟩
    · intro j
      exact Rat.cast_ne_zero.mpr (hs_ne (Sum.inl j.1) (Or.inl ⟨j.1, rfl, j.2⟩))
    · intro i
      exact Rat.cast_ne_zero.mpr (hs_ne (Sum.inr i.1) (Or.inr ⟨i.1, rfl, i.2⟩))
    · intro j i
      dsimp only
      by_cases hij : contactArray P i.1 j.1 = 0
      · left; simp [hij]
      · have hunit_q := hall j.1 i.1 j.2 i.2 hij
        have hden_j : treeScaleDen P root (Sum.inl j.1) ≠ 0 :=
          (hprops (Sum.inl j.1) (Or.inl ⟨j.1, rfl, j.2⟩)).2.1
        have hden_i : treeScaleDen P root (Sum.inr i.1) ≠ 0 :=
          (hprops (Sum.inr i.1) (Or.inr ⟨i.1, rfl, i.2⟩)).2.1
        have hs_prod : s (Sum.inr i.1) * s (Sum.inl j.1) * |contactArray P i.1 j.1| = 1 := by
          simp only [s]
          field_simp [hden_j, hden_i]
          linarith
        have hs_real : (s (Sum.inr i.1) : ℝ) * (s (Sum.inl j.1) : ℝ) *
            |(contactArray P i.1 j.1 : ℝ)| = 1 := by
          have := congrArg (Rat.cast : ℚ → ℝ) hs_prod
          simpa using this
        rcases abs_cases (contactArray P i.1 j.1 : ℝ) with ⟨habs, _⟩ | ⟨habs, _⟩
        · right; left
          simpa [habs] using hs_real
        · right; right
          rw [habs, mul_neg] at hs_real
          linarith
  · rintro ⟨α, β, hα_ne, hβ_ne, hval⟩
    simp only [allEdgesUnitScaled, hroot, decide_eq_true_eq]
    let g : (Fin m ⊕ Fin m) → ℝ := fun v =>
      match v with
      | Sum.inl j => if hj : isColRepAll P j = true then |α ⟨j, hj⟩| / |α ⟨j₀, hj₀⟩| else 1
      | Sum.inr i => if hi : isRowRepAll P i = true then |β ⟨i, hi⟩| * |α ⟨j₀, hj₀⟩| else 1
    have hg_root : g root = 1 := by
      rw [hroot_eq]
      simp [g, hj₀, abs_ne_zero.mpr (hα_ne ⟨j₀, hj₀⟩)]
    have hg_edge : ∀ {u v : Fin m ⊕ Fin m}, bipAdj P u v = true →
        g u * g v * (edgeAbsWeight P u v : ℝ) = 1 := by
      intro u v huv
      have hedge : ∀ (j i : Fin m) (hj : isColRepAll P j = true) (hi : isRowRepAll P i = true),
          contactArray P i j ≠ 0 →
          |β ⟨i, hi⟩| * |α ⟨j, hj⟩| * |(contactArray P i j : ℝ)| = 1 := by
        intro j i hj hi hne
        have hv := hval ⟨j, hj⟩ ⟨i, hi⟩
        have hnz : β ⟨i, hi⟩ * α ⟨j, hj⟩ * (contactArray P i j : ℝ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hβ_ne ⟨i, hi⟩) (hα_ne ⟨j, hj⟩)) (Rat.cast_ne_zero.mpr hne)
        have habs1 : |β ⟨i, hi⟩ * α ⟨j, hj⟩ * (contactArray P i j : ℝ)| = 1 := by
          rcases hv with h0 | h1 | hm1
          · exact absurd h0 hnz
          · rw [h1, abs_one]
          · rw [hm1]; norm_num
        simpa [abs_mul] using habs1
      cases u with
      | inl j =>
        cases v with
        | inl _ => simp [bipAdj] at huv
        | inr i =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
          have h1 := hedge j i huv.1.1 huv.1.2 huv.2
          have hα0 : |α ⟨j₀, hj₀⟩| ≠ 0 := abs_ne_zero.mpr (hα_ne ⟨j₀, hj₀⟩)
          simp only [g, huv.1.1, huv.1.2, ↓reduceDIte, edgeAbsWeight, Rat.cast_abs]
          calc (|α ⟨j, huv.1.1⟩| / |α ⟨j₀, hj₀⟩|) * (|β ⟨i, huv.1.2⟩| * |α ⟨j₀, hj₀⟩|) *
                |(contactArray P i j : ℝ)|
              = |β ⟨i, huv.1.2⟩| * |α ⟨j, huv.1.1⟩| * |(contactArray P i j : ℝ)| := by
                field_simp [hα0]
            _ = 1 := h1
      | inr i =>
        cases v with
        | inl j =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
          have h1 := hedge j i huv.1.1 huv.1.2 huv.2
          have hα0 : |α ⟨j₀, hj₀⟩| ≠ 0 := abs_ne_zero.mpr (hα_ne ⟨j₀, hj₀⟩)
          simp only [g, huv.1.1, huv.1.2, ↓reduceDIte, edgeAbsWeight, Rat.cast_abs]
          calc (|β ⟨i, huv.1.2⟩| * |α ⟨j₀, hj₀⟩|) * (|α ⟨j, huv.1.1⟩| / |α ⟨j₀, hj₀⟩|) *
                |(contactArray P i j : ℝ)|
              = |β ⟨i, huv.1.2⟩| * |α ⟨j, huv.1.1⟩| * |(contactArray P i j : ℝ)| := by
                field_simp [hα0]
            _ = 1 := h1
        | inr _ => simp [bipAdj] at huv
    have hvalid_of_adj : ∀ {u v : Fin m ⊕ Fin m}, bipAdj P u v = true → isValid u ∧ isValid v := by
      intro u v huv
      cases u with
      | inl j =>
        cases v with
        | inl _ => simp [bipAdj] at huv
        | inr i =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
          exact ⟨Or.inl ⟨j, rfl, huv.1.1⟩, Or.inr ⟨i, rfl, huv.1.2⟩⟩
      | inr i =>
        cases v with
        | inl j =>
          simp only [bipAdj, Bool.and_eq_true, decide_eq_true_eq] at huv
          exact ⟨Or.inr ⟨i, rfl, huv.1.2⟩, Or.inl ⟨j, rfl, huv.1.1⟩⟩
        | inr _ => simp [bipAdj] at huv
    have hg_eq_s : ∀ n : ℕ, ∀ v : Fin m ⊕ Fin m, isValid v →
        bipDist P root v = n → g v = (s v : ℝ) := by
      intro n
      induction n with
      | zero =>
        intro v hv hd0
        have hv_root : v = root := by
          by_contra hne
          have hdist := ((hprops v hv).2.2 hne).2.1
          omega
        rw [hv_root, hg_root, hs_root, Rat.cast_one]
      | succ n ih =>
        intro v hv hdn
        have hne : v ≠ root := by
          intro hvr
          rw [hvr] at hdn
          have hm : 0 < m + m := by have := j₀.isLt; omega
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
          have hd0 : bipDist P root root = 0 := by
            simp [bipDist, hk, List.range_succ_eq_map, boolMatPow]
          omega
        obtain ⟨hadj_pv, hdist_pv, hw_ne⟩ := (hprops v hv).2.2 hne
        have hp_valid : isValid (bipParent P root v) := (hvalid_of_adj hadj_pv).1
        have hp_dist : bipDist P root (bipParent P root v) = n := by omega
        have ihp := ih (bipParent P root v) hp_valid hp_dist
        have hs_unit := congrArg (Rat.cast : ℚ → ℝ)
          (treeScale_tree_edge_unit hvalid hirr hdim hroot hv hne)
        have hg_unit := hg_edge hadj_pv
        have hsp_ne : (s (bipParent P root v) : ℝ) ≠ 0 :=
          Rat.cast_ne_zero.mpr (hs_ne _ hp_valid)
        have hw_real : (edgeAbsWeight P (bipParent P root v) v : ℝ) ≠ 0 :=
          Rat.cast_ne_zero.mpr hw_ne
        have hs_unit' : (s (bipParent P root v) : ℝ) * (s v : ℝ) *
            (edgeAbsWeight P (bipParent P root v) v : ℝ) = 1 := by
          simpa [s] using hs_unit
        rw [ihp] at hg_unit
        have heq_mul : (s (bipParent P root v) : ℝ) * (edgeAbsWeight P (bipParent P root v) v : ℝ) *
            g v = (s (bipParent P root v) : ℝ) * (edgeAbsWeight P (bipParent P root v) v : ℝ) *
            (s v : ℝ) := by
          linarith
        exact mul_left_cancel₀ (mul_ne_zero hsp_ne hw_real) heq_mul
    intro j i hj hi hij
    have hgj := hg_eq_s (bipDist P root (Sum.inl j)) (Sum.inl j) (Or.inl ⟨j, rfl, hj⟩) rfl
    have hgi := hg_eq_s (bipDist P root (Sum.inr i)) (Sum.inr i) (Or.inr ⟨i, rfl, hi⟩) rfl
    have hadj_ji : bipAdj P (Sum.inl j) (Sum.inr i) = true := by
      simp [bipAdj, hj, hi, hij]
    have hprod1 := hg_edge hadj_ji
    rw [hgj, hgi] at hprod1
    have hprod_q : s (Sum.inl j) * s (Sum.inr i) * |contactArray P i j| = 1 := by
      apply Rat.cast_injective (α := ℝ)
      simpa [edgeAbsWeight] using hprod1
    have hden_j : treeScaleDen P root (Sum.inl j) ≠ 0 :=
      (hprops (Sum.inl j) (Or.inl ⟨j, rfl, hj⟩)).2.1
    have hden_i : treeScaleDen P root (Sum.inr i) ≠ 0 :=
      (hprops (Sum.inr i) (Or.inr ⟨i, rfl, hi⟩)).2.1
    simp only [s] at hprod_q
    field_simp [hden_j, hden_i] at hprod_q
    linarith

/-- **Correctness of Section 5 finiteness test on irreducible inputs** (no finiteness promise!):
Assuming `IsValidRatInput d m P` and `IsIrreducibleAct (ratGenSet P)`,
`testFiniteIfIrreducible P = true ↔ Set.Finite (GenMonoid (ratGenSet P))`.
*Proof hint*: For `d = 1`, every corank-one projection has rank `0` (`= 0`) and `1` is identity,
so `GenMonoid ⊆ {0, 1}` is finite directly. For `d ≥ 2`, build a `TransverseGraph`
from `isColRepAll` and `isRowRepAll`, and combine `irreducible_finite_iff_sparse_signed_rescaling`
with `exists_signed_rescaling_iff_allEdgesUnitScaled`. -/
theorem testFiniteIfIrreducible_iff {d m : ℕ} [NeZero d]
    {P : Fin m → Matrix (Fin d) (Fin d) ℚ} (hvalid : IsValidRatInput d m P)
    (hirr : IsIrreducibleAct (ratGenSet P)) :
    testFiniteIfIrreducible P = true ↔
      Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))) := by
  by_cases hd : d = 1
  · simp only [testFiniteIfIrreducible, hd, ↓reduceIte, true_iff]
    have hgen_sub : ratGenSet P ⊆ ({0, 1} : Set (Module.End ℝ (Fin d → ℝ))) := by
      rintro Q ⟨k, rfl⟩
      rcases hvalid.2 k with h1 | hcor
      · right; exact h1
      · left
        have hrn := LinearMap.finrank_range_add_finrank_ker (ratMatToEnd (P k))
        have hdim1 : Module.finrank ℝ (Fin d → ℝ) = 1 := by simp [hd]
        rw [hcor.2, hdim1] at hrn
        have hrange0 : LinearMap.range (ratMatToEnd (P k)) = ⊥ :=
          Submodule.finrank_eq_zero.mp (by omega)
        apply LinearMap.ext
        intro x
        have hx : ratMatToEnd (P k) x ∈ (⊥ : Submodule ℝ (Fin d → ℝ)) := by
          rw [← hrange0]; exact ⟨x, rfl⟩
        exact (Submodule.mem_bot ℝ).mp hx
    have hmon_sub : (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))) ⊆ {0, 1} := by
      intro M hM
      change M ∈ GenMonoid (ratGenSet P) at hM
      induction hM using Submonoid.closure_induction with
      | mem Q hQ => exact hgen_sub hQ
      | one => right; rfl
      | mul A B _ _ ihA ihB =>
        rcases ihA with rfl | rfl <;> rcases ihB with rfl | rfl <;> simp
    exact ((Set.finite_singleton (1 : Module.End ℝ (Fin d → ℝ))).insert 0).subset hmon_sub
  · have hdim : 2 ≤ d := by
      have := NeZero.pos d
      omega
    simp only [testFiniteIfIrreducible, hd, ↓reduceIte, Bool.and_eq_true]
    obtain ⟨hu_ne, hf_ne, hker_dist, himg_dist, hocc_ker, hocc_img⟩ :=
      ratTransverseGraph_props hvalid hirr hdim
    let TG : TransverseGraph (Fin d → ℝ) :=
      { KerIdx := {j : Fin m // isColRepAll P j = true}
        ImgIdx := {i : Fin m // isRowRepAll P i = true}
        kerVec := fun j => ratVecToReal (pivotCol (P j.1))
        imgFunc := fun i => ratFuncToDual (pivotRow (P i.1))
        kerVec_ne_zero := hu_ne
        imgFunc_ne_zero := hf_ne
        ker_distinct := hker_dist
        img_distinct := himg_dist }
    have hTG : IsTransverseGraphOf TG (ratGenSet P) := ⟨hocc_ker, hocc_img⟩
    have hG : ∀ Q ∈ ratGenSet P, IsAllowedGen Q := by
      rintro _ ⟨k, rfl⟩
      exact hvalid.2 k
    have hGfin : (ratGenSet P).Finite := Set.finite_range _
    have hdim' : 2 ≤ Module.finrank ℝ (Fin d → ℝ) := by simpa using hdim
    rw [irreducible_finite_iff_sparse_signed_rescaling hGfin hG hirr hdim' hTG]
    have hkerDeg_eq : ∀ j : TG.KerIdx,
        kerDegInC (contactArray P) (fun k => !isIdMat (P k)) j.1 = TG.kerDeg j := by
      classical
      intro j
      unfold kerDegInC TransverseGraph.kerDeg
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      refine Finset.card_bij (fun i hi => ⟨i, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true] at hi
          exact hi.1⟩) ?_ ?_ ?_
      · intro i hi
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [TransverseGraph.Adj, TG]
        intro h0
        apply hi.2
        apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_zero, ← h0, ratFuncToDual_ratVecToReal]
        rfl
      · intro i₁ _ i₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨i, hi_rep⟩ hi
        rw [Finset.mem_filter] at hi
        have hi' : TG.Adj j ⟨i, hi_rep⟩ := hi.2
        simp only [TransverseGraph.Adj, TG] at hi'
        refine ⟨i, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hi_rep, fun h0 => hi' ?_⟩
        rw [ratFuncToDual_ratVecToReal]
        exact (by rw [h0, Rat.cast_zero] : (contactArray P i j.1 : ℝ) = 0)
    have himgDeg_eq : ∀ i : TG.ImgIdx,
        imgDegInC (contactArray P) (fun k => !isIdMat (P k)) i.1 = TG.imgDeg i := by
      classical
      intro i
      unfold imgDegInC TransverseGraph.imgDeg
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      refine Finset.card_bij (fun j hj => ⟨j, by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            Bool.and_eq_true] at hj
          exact hj.1⟩) ?_ ?_ ?_
      · intro j hj
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq] at hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [TransverseGraph.Adj, TG]
        intro h0
        apply hj.2
        apply Rat.cast_injective (α := ℝ)
        rw [Rat.cast_zero, ← h0, ratFuncToDual_ratVecToReal]
        rfl
      · intro j₁ _ j₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨j, hj_rep⟩ hj
        rw [Finset.mem_filter] at hj
        have hj' : TG.Adj ⟨j, hj_rep⟩ i := hj.2
        simp only [TransverseGraph.Adj, TG] at hj'
        refine ⟨j, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hj_rep, fun h0 => hj' ?_⟩
        rw [ratFuncToDual_ratVecToReal]
        exact (by rw [h0, Rat.cast_zero] : (contactArray P i.1 j : ℝ) = 0)
    have hsparse_iff : isSparseSideAll P = true ↔
        (∀ j : TG.KerIdx, TG.kerDeg j ≤ 2) ∨ (∀ i : TG.ImgIdx, TG.imgDeg i ≤ 2) := by
      simp only [isSparseSideAll, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · left; intro j; rw [← hkerDeg_eq j]; exact h j.1 j.2
        · right; intro i; rw [← himgDeg_eq i]; exact h i.1 i.2
      · rintro (h | h)
        · left; intro j hj; rw [hkerDeg_eq ⟨j, hj⟩]; exact h ⟨j, hj⟩
        · right; intro i hi; rw [himgDeg_eq ⟨i, hi⟩]; exact h ⟨i, hi⟩
    have hscale_iff : allEdgesUnitScaled P = true ↔
        ∃ (u : TG.KerIdx → (Fin d → ℝ)) (f : TG.ImgIdx → Module.Dual ℝ (Fin d → ℝ)),
          (∀ j, Submodule.span ℝ {u j} = Submodule.span ℝ {TG.kerVec j} ∧ u j ≠ 0) ∧
          (∀ i, LinearMap.ker (f i) = LinearMap.ker (TG.imgFunc i) ∧ f i ≠ 0) ∧
          (∀ j i, f i (u j) = 0 ∨ f i (u j) = 1 ∨ f i (u j) = -1) := by
      rw [exists_signed_rescaling_iff_allEdgesUnitScaled hvalid hirr hdim]
      constructor
      · rintro ⟨α, β, hα, hβ, hval⟩
        refine ⟨fun j => α j • TG.kerVec j, fun i => β i • TG.imgFunc i, ?_, ?_, ?_⟩
        · intro j
          exact ⟨Submodule.span_singleton_smul_eq (hα j).isUnit _,
            smul_ne_zero (hα j) (TG.kerVec_ne_zero j)⟩
        · intro i
          exact ⟨LinearMap.ker_smul _ _ (hβ i), smul_ne_zero (hβ i) (TG.imgFunc_ne_zero i)⟩
        · intro j i
          have hfu : (β i • TG.imgFunc i) (α j • TG.kerVec j) =
              β i * α j * (contactArray P i.1 j.1 : ℝ) := by
            simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, TG, ratFuncToDual_ratVecToReal,
              contactArray]
            ring
          rw [hfu]
          exact hval j i
      · rintro ⟨u, f, hu, hf, hval⟩
        have hα_ex : ∀ j : TG.KerIdx, ∃ c : ℝ, c ≠ 0 ∧ u j = c • TG.kerVec j := by
          intro j
          have hmem : u j ∈ Submodule.span ℝ {TG.kerVec j} := by
            rw [← (hu j).1]
            exact Submodule.subset_span (Set.mem_singleton _)
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
          have hc0 : c ≠ 0 := fun h0 => (hu j).2 (by rw [← hc, h0, zero_smul])
          exact ⟨c, hc0, hc.symm⟩
        have hβ_ex : ∀ i : TG.ImgIdx, ∃ c : ℝ, c ≠ 0 ∧ f i = c • TG.imgFunc i := by
          intro i
          obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin d → ℝ, TG.imgFunc i x₀ ≠ 0 := by
            by_contra h
            push Not at h
            exact TG.imgFunc_ne_zero i (LinearMap.ext h)
          have hfx₀ : f i x₀ ≠ 0 := by
            intro h0
            apply hx₀
            rw [← LinearMap.mem_ker, ← (hf i).1, LinearMap.mem_ker]
            exact h0
          let c : ℝ := f i x₀ / TG.imgFunc i x₀
          refine ⟨c, div_ne_zero hfx₀ hx₀, LinearMap.ext fun y => ?_⟩
          have hy0 : TG.imgFunc i (TG.imgFunc i x₀ • y - TG.imgFunc i y • x₀) = 0 := by
            simp [map_sub, map_smul, smul_eq_mul, mul_comm]
          have hy1 : f i (TG.imgFunc i x₀ • y - TG.imgFunc i y • x₀) = 0 := by
            rw [← LinearMap.mem_ker, (hf i).1, LinearMap.mem_ker]
            exact hy0
          simp only [map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply, c] at hy1 ⊢
          field_simp [hx₀]
          linarith
        choose α hα_ne hα_eq using hα_ex
        choose β hβ_ne hβ_eq using hβ_ex
        refine ⟨α, β, hα_ne, hβ_ne, fun j i => ?_⟩
        dsimp only
        have hfu : β i * α j * (contactArray P i.1 j.1 : ℝ) = f i (u j) := by
          rw [hα_eq j, hβ_eq i]
          simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, TG, ratFuncToDual_ratVecToReal,
            contactArray]
          ring
        rw [hfu]
        exact hval j i
    rw [hsparse_iff, hscale_iff]

end IrreducibleFinitenessDecision

end RealCorankOneMonoids

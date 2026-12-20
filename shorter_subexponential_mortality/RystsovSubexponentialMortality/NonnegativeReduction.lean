module

public import RystsovSubexponentialMortality.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

@[expose] public section

set_option autoImplicit false

/-!
# Section 5: Nonnegative Real Actions (`cor:nonnegative`)

Formalizes Section 5 (*Nonnegative real actions*, `.tex:593-646`) of
`rystsov_subexponential_mortality.tex`, cleanly reducing `corollary_nonnegative`
to `theorem_main_rat`:

1. `nonnegReach` & `IsStronglyConnectedNonneg`: Reachability via positive matrix
   word entries, reflexivity, and transitivity under `IsNonnegMatrix`.
2. `stronglyConnected_nonneg_fixed_cone_vector`: Flor's extreme-ray cone theorem
   via elementary `Finset` minimal-generator pruning (no Minkowski–Weyl needed),
   producing a nonnegative least-positive-rank idempotent `E`, a nonzero
   nonnegative vector `v₀` fixed by every nonzero corner matrix `E * X * E`, and
   a linear functional `f` with `f v₀ = 1`.
3. `stronglyConnected_nonneg_rational_reduction`: The `0/1` rational shift
   representation `T` of dimension `1 ≤ d' ≤ d` preserving zero words and
   `shortestZeroLen`.
4. `nonneg_mortal_reduces_to_rat_blocks` & `corollary_nonnegative_of_rat_bound`:
   Topological SCC condensation into block upper triangular form and reduction of
   the nonnegative mortality bound to the rational mortality bound.
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace RystsovSubexponentialMortality

/-! ## Section 1: Nonnegative Matrix Helpers and Reachability -/

section NonnegHelpers

lemma nonneg_mul_nonneg {m n p : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {Y : Matrix (Fin n) (Fin p) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j) (i : Fin m) (k : Fin p) :
    0 ≤ (X * Y) i k := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hX i j) (hY j k)

lemma entry_mul_le_mul_apply {m n p : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    {Y : Matrix (Fin n) (Fin p) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hY : ∀ i j, 0 ≤ Y i j)
    (i : Fin m) (j : Fin n) (k : Fin p) :
    X i j * Y j k ≤ (X * Y) i k := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun r _ => mul_nonneg (hX i r) (hY r k)) (Finset.mem_univ j)

lemma nonneg_matrixWord {A : Type*} {d : ℕ} {M : A → Matrix (Fin d) (Fin d) ℝ}
    (hnn : IsNonnegMatrix M) (w : List A) (i j : Fin d) :
    0 ≤ matrixWord M w i j := by
  induction w generalizing i j with
  | nil =>
    simp only [matrixWord_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons a ws ih =>
    rw [matrixWord_cons]
    exact nonneg_mul_nonneg (hnn a) ih i j

lemma nonneg_mulVec {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} {v : Fin n → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hv : ∀ j, 0 ≤ v j) (i : Fin m) :
    0 ≤ (X *ᵥ v) i := by
  rw [Matrix.mulVec]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hX i j) (hv j)

lemma exists_pos_entry_of_nonneg_ne_zero {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hne : X ≠ 0) :
    ∃ i j, 0 < X i j := by
  by_contra h
  push Not at h
  apply hne
  ext i j
  exact le_antisymm (h i j) (hX i j)

lemma nonneg_finset_sum_eq_zero_iff {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x = 0 ↔ ∀ x ∈ s, f x = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg hf

lemma nonneg_pow_diag_pos {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : ∀ i j, 0 ≤ Y i j) {i₀ : Fin d} (hdiag : 0 < Y i₀ i₀) (k : ℕ) :
    0 < (Y ^ (k + 1)) i₀ i₀ ∧ ∀ i j, 0 ≤ (Y ^ (k + 1)) i j := by
  induction k with
  | zero =>
    simpa using ⟨hdiag, hY⟩
  | succ k ih =>
    have hpow : ∀ i j, 0 ≤ (Y ^ (k + 2)) i j := by
      intro i j
      rw [pow_succ]
      exact nonneg_mul_nonneg ih.2 hY i j
    refine ⟨?_, hpow⟩
    rw [pow_succ]
    have hmul : (Y ^ (k + 1)) i₀ i₀ * Y i₀ i₀ ≤ (Y ^ (k + 1) * Y) i₀ i₀ :=
      entry_mul_le_mul_apply ih.2 hY i₀ i₀ i₀
    exact lt_of_lt_of_le (mul_pos ih.1 hdiag) hmul

lemma matrixWord_pow_mem_range {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) {w : List A} {k : ℕ} (hk : 1 ≤ k) :
    (matrixWord M w) ^ k ∈ Set.range (matrixWord M) := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨(List.replicate (k + 1) w).flatten, ?_⟩
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, matrixWord_append, pow_succ']
      rw [ih]

/-- Reachability `i → j` via a strictly positive entry in some word matrix. -/
def nonnegReach {d : ℕ} {A : Type*} (M : A → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : Prop :=
  ∃ w : List A, 0 < matrixWord M w i j

lemma nonnegReach_refl {d : ℕ} {A : Type*} (M : A → Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    nonnegReach M i i :=
  ⟨[], by simp⟩

lemma nonnegReach_trans {d : ℕ} {A : Type*} {M : A → Matrix (Fin d) (Fin d) ℝ}
    (hnn : IsNonnegMatrix M) {i j k : Fin d}
    (hij : nonnegReach M i j) (hjk : nonnegReach M j k) :
    nonnegReach M i k := by
  rcases hij with ⟨u, hu⟩
  rcases hjk with ⟨v, hv⟩
  refine ⟨u ++ v, ?_⟩
  rw [matrixWord_append]
  have hle : matrixWord M u i j * matrixWord M v j k ≤ (matrixWord M u * matrixWord M v) i k :=
    entry_mul_le_mul_apply (nonneg_matrixWord hnn u) (nonneg_matrixWord hnn v) i j k
  exact lt_of_lt_of_le (mul_pos hu hv) hle

/-- Strong connectivity of the nonnegative support of `M`. -/
def IsStronglyConnectedNonneg {d : ℕ} {A : Type*}
    (M : A → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, nonnegReach M i j

end NonnegHelpers

/-! ## Section 2: Flor's Extreme-Ray Cone Theorem -/

section FlorCone

private lemma exists_idempotent_power_of_finite {α : Type*} [Monoid α]
    (y : α) (hfin : (Set.range (fun k : ℕ => y ^ (k + 1))).Finite) :
    ∃ k : ℕ, 1 ≤ k ∧ y ^ k * y ^ k = y ^ k := by
  have hnotinj : ¬ Function.Injective (fun k : ℕ => y ^ (k + 1)) := by
    intro hinj
    have : Finite (Set.range (fun k : ℕ => y ^ (k + 1))) := hfin.to_subtype
    have : Finite ℕ := Finite.of_injective (Set.rangeFactorization (fun k : ℕ => y ^ (k + 1)))
      (fun a b hab => hinj (congrArg Subtype.val hab))
    exact not_finite ℕ
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  set a' := a + 1
  set p := b - a
  have hp : 1 ≤ p := by omega
  have hbase : y ^ (a' + p) = y ^ a' := by
    have : a' + p = b + 1 := by omega
    rw [this]
    exact hab.symm
  have hstep : ∀ t m : ℕ, a' ≤ m → y ^ (m + t * p) = y ^ m := by
    intro t
    induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      have hm' : m + t * p + p = (m - a') + (a' + p) + t * p := by omega
      calc
        y ^ (m + (t + 1) * p) = y ^ (m + t * p + p) := by ring_nf
        _ = y ^ ((m - a') + (a' + p) + t * p) := by rw [hm']
        _ = y ^ (m - a') * y ^ (a' + p) * y ^ (t * p) := by simp [pow_add]
        _ = y ^ (m - a') * y ^ a' * y ^ (t * p) := by rw [hbase]
        _ = y ^ (m + t * p) := by
          have : m - a' + a' + t * p = m + t * p := by omega
          simp [← pow_add, this]
        _ = y ^ m := ih m hm
  set k := a' * p
  have hk1 : 1 ≤ k := Nat.mul_pos (Nat.succ_pos a) hp
  have hka : a' ≤ k := Nat.le_mul_of_pos_right a' hp
  refine ⟨k, hk1, ?_⟩
  calc
    y ^ k * y ^ k = y ^ (k + a' * p) := by rw [← pow_add]
    _ = y ^ k := hstep a' k hka

private lemma rank_range_eq_of_le_of_eq {d : ℕ} {E g : Matrix (Fin d) (Fin d) ℝ}
    (hg : E * g = g) (hrank : g.rank = E.rank) :
    LinearMap.range g.mulVecLin = LinearMap.range E.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    rw [← hg, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact ⟨g *ᵥ v, rfl⟩
  · simpa [← Matrix.finrank_range_mulVecLin] using hrank

private lemma mulVec_single_one_apply {R : Type*} [Semiring R] {m n : Type*}
    [Fintype n] [DecidableEq n] (X : Matrix m n R) (q : n) (p : m) :
    (X *ᵥ Pi.single q (1 : R)) p = X p q := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **Flor's extreme-ray cone theorem (`.tex:596-618`)**:
For any nonempty strongly connected nonnegative finite mortal matrix monoid `M`,
there exists a nonnegative least-positive-rank idempotent `E` in the monoid,
a nonzero nonnegative vector `v₀` fixed by `E` and by every nonzero corner matrix
`E * X * E`, and a linear functional `f` with `f v₀ = 1`. -/
theorem stronglyConnected_nonneg_fixed_cone_vector {d : ℕ} (hd : 1 ≤ d) {A : Type*}
    (M : A → Matrix (Fin d) (Fin d) ℝ)
    (hnn : IsNonnegMatrix M) (hm : IsMortalMonoid M) (hsc : IsStronglyConnectedNonneg M) :
    ∃ (E : Matrix (Fin d) (Fin d) ℝ) (v₀ : Fin d → ℝ) (f : (Fin d → ℝ) →ₗ[ℝ] ℝ),
      E ∈ Set.range (matrixWord M) ∧
      E * E = E ∧
      E ≠ 0 ∧
      E.rank = leastPosRank M ∧
      (∀ i j, 0 ≤ E i j) ∧
      E *ᵥ v₀ = v₀ ∧
      (∀ i, 0 ≤ v₀ i) ∧
      f v₀ = 1 ∧
      ∀ X ∈ Set.range (matrixWord M), E * X * E ≠ 0 → (E * X * E) *ᵥ v₀ = v₀ := by
  classical
  -- Step 1: Least-positive-rank word `C`, link back `B` so `Y = C * B` has positive diagonal.
  set r := leastPosRank M
  obtain ⟨hr_pos, wC, hwC⟩ := leastPosRank_mem hd M
  set C := matrixWord M wC
  have hCnn : ∀ i j, 0 ≤ C i j := nonneg_matrixWord hnn wC
  have hCne : C ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hwC
    omega
  obtain ⟨i₀, j₀, hCpos⟩ := exists_pos_entry_of_nonneg_ne_zero hCnn hCne
  obtain ⟨wB, hwB⟩ := hsc j₀ i₀
  set B := matrixWord M wB
  have hBnn : ∀ i j, 0 ≤ B i j := nonneg_matrixWord hnn wB
  set Y := C * B
  have hYmem : Y ∈ Set.range (matrixWord M) := ⟨wC ++ wB, by simp [Y, C, B]⟩
  have hYnn : ∀ i j, 0 ≤ Y i j := nonneg_mul_nonneg hCnn hBnn
  have hYdiag : 0 < Y i₀ i₀ := lt_of_lt_of_le (mul_pos hCpos hwB)
    (entry_mul_le_mul_apply hCnn hBnn i₀ j₀ i₀)
  -- Take an idempotent power `E = Y ^ k` (`k ≥ 1`).
  have hYpow_fin : (Set.range (fun k : ℕ => Y ^ (k + 1))).Finite := by
    refine hm.1.subset ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨wY, hwY⟩ := hYmem
    rw [← hwY]
    exact matrixWord_pow_mem_range M (Nat.succ_pos k)
  obtain ⟨k, hk1, hEidem⟩ := exists_idempotent_power_of_finite Y hYpow_fin
  set E := Y ^ k
  have hEmem : E ∈ Set.range (matrixWord M) := by
    obtain ⟨wY, hwY⟩ := hYmem
    dsimp [E]
    rw [← hwY]
    exact matrixWord_pow_mem_range M hk1
  have hEnn : ∀ i j, 0 ≤ E i j := by
    cases k with
    | zero => omega
    | succ k' => exact (nonneg_pow_diag_pos hYnn hYdiag k').2
  have hEdiag : 0 < E i₀ i₀ := by
    cases k with
    | zero => omega
    | succ k' => exact (nonneg_pow_diag_pos hYnn hYdiag k').1
  have hEne : E ≠ 0 := by
    intro h0
    rw [h0] at hEdiag
    exact lt_irrefl 0 hEdiag
  have hErank_pos : 0 < E.rank := by
    rw [← Matrix.finrank_range_mulVecLin, Module.finrank_pos_iff, nontrivial_iff]
    refine ⟨⟨E *ᵥ Pi.single i₀ 1, ⟨Pi.single i₀ 1, rfl⟩⟩, 0, ?_⟩
    intro h0
    have hcomp := congrFun (congrArg Subtype.val h0) i₀
    change (E *ᵥ Pi.single i₀ 1) i₀ = 0 at hcomp
    rw [mulVec_single_one_apply] at hcomp
    linarith
  have hErank : E.rank = r := by
    apply le_antisymm
    · cases k with
      | zero => omega
      | succ k' =>
        have hEeq : E = C * (B * Y ^ k') := by
          simp [E, pow_succ', Y, Matrix.mul_assoc]
        rw [hEeq]
        exact (Matrix.rank_mul_le_left C _).trans hwC.le
    · obtain ⟨wE, hwE⟩ := hEmem
      rw [← hwE]
      exact leastPosRank_le_of_pos_rank M (by rw [hwE]; exact hErank_pos)
  -- Step 2: Finite group `G` of nonzero corner matrices `{E * X * E | X ∈ range (matrixWord M)}`.
  let G : Finset (Matrix (Fin d) (Fin d) ℝ) :=
    (hm.1.toFinset.image (fun X => E * X * E)).filter (· ≠ 0)
  have hG_iff : ∀ g, g ∈ G ↔ g ≠ 0 ∧ ∃ X ∈ Set.range (matrixWord M), g = E * X * E := by
    intro g
    simp only [G, Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨X, hX, rfl⟩, hne⟩
      exact ⟨hne, X, hX, rfl⟩
    · rintro ⟨hne, X, hX, rfl⟩
      exact ⟨⟨X, hX, rfl⟩, hne⟩
  have hE_in_G : E ∈ G := (hG_iff E).mpr ⟨hEne, E, hEmem, by simp [hEidem]⟩
  have hG_mem_range : ∀ g ∈ G, g ∈ Set.range (matrixWord M) := by
    intro g hg
    obtain ⟨_, X, hX, rfl⟩ := (hG_iff g).mp hg
    obtain ⟨wE, hwE⟩ := hEmem
    obtain ⟨wX, hwX⟩ := hX
    refine ⟨wE ++ wX ++ wE, ?_⟩
    simp [matrixWord_append, hwE, hwX, Matrix.mul_assoc]
  have hG_mul_E : ∀ g ∈ G, g * E = g := by
    intro g hg
    obtain ⟨_, X, _, rfl⟩ := (hG_iff g).mp hg
    simp [Matrix.mul_assoc, hEidem]
  have hE_mul_G : ∀ g ∈ G, E * g = g := by
    intro g hg
    obtain ⟨_, X, _, rfl⟩ := (hG_iff g).mp hg
    simp [← Matrix.mul_assoc, hEidem]
  have hG_nonneg : ∀ g ∈ G, ∀ i j, 0 ≤ g i j := by
    intro g hg
    obtain ⟨w, hw⟩ := hG_mem_range g hg
    rw [← hw]
    exact nonneg_matrixWord hnn w
  have hG_rank : ∀ g ∈ G, g.rank = r := by
    intro g hg
    obtain ⟨hgne, X, _, rfl⟩ := (hG_iff g).mp hg
    apply le_antisymm
    · calc
        (E * X * E).rank ≤ (E * X).rank := Matrix.rank_mul_le_left _ _
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
        _ = r := hErank
    · have hpos : 0 < (E * X * E).rank := by
        rw [← Matrix.finrank_range_mulVecLin, Module.finrank_pos_iff, nontrivial_iff]
        obtain ⟨p, q, hpq⟩ := exists_pos_entry_of_nonneg_ne_zero
          (hG_nonneg _ hg) hgne
        refine ⟨⟨(E * X * E) *ᵥ Pi.single q 1, ⟨Pi.single q 1, rfl⟩⟩, 0, ?_⟩
        intro h0
        have hcomp := congrFun (congrArg Subtype.val h0) p
        change ((E * X * E) *ᵥ Pi.single q 1) p = 0 at hcomp
        rw [mulVec_single_one_apply] at hcomp
        linarith
      obtain ⟨wg, hwg⟩ := hG_mem_range (E * X * E) hg
      rw [← hwg]
      exact leastPosRank_le_of_pos_rank M (by rw [hwg]; exact hpos)
  have hG_range_eq : ∀ g ∈ G, LinearMap.range g.mulVecLin = LinearMap.range E.mulVecLin := by
    intro g hg
    exact rank_range_eq_of_le_of_eq (hE_mul_G g hg) ((hG_rank g hg).trans hErank.symm)
  have hG_mul_mem : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G := by
    intro g hg h hh
    obtain ⟨_, X, ⟨wX, rfl⟩, rfl⟩ := (hG_iff g).mp hg
    obtain ⟨_, Z, ⟨wZ, rfl⟩, rfl⟩ := (hG_iff h).mp hh
    have hne : (E * matrixWord M wX * E) * (E * matrixWord M wZ * E) ≠ 0 := by
      intro h0
      have hrange : LinearMap.range ((E * matrixWord M wX * E) * (E * matrixWord M wZ * E)).mulVecLin =
          LinearMap.range E.mulVecLin := by
        rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
        rw [hG_range_eq (E * matrixWord M wZ * E) hh]
        have hge : (E * matrixWord M wX * E) * E = E * matrixWord M wX * E := hG_mul_E _ hg
        rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, hge]
        exact hG_range_eq _ hg
      rw [h0] at hrange
      have hbot : LinearMap.range (0 : Matrix (Fin d) (Fin d) ℝ).mulVecLin = ⊥ := by
        ext v
        simp
      rw [hbot] at hrange
      have : E.rank = 0 := by rw [← Matrix.finrank_range_mulVecLin, ← hrange, finrank_bot]
      omega
    rw [hG_iff]
    refine ⟨hne, matrixWord M wX * E * matrixWord M wZ, ?_, ?_⟩
    · obtain ⟨wE, hwE⟩ := hEmem
      refine ⟨wX ++ wE ++ wZ, ?_⟩
      simp [matrixWord_append, hwE, Matrix.mul_assoc]
    · calc
        E * matrixWord M wX * E * (E * matrixWord M wZ * E) =
            E * (matrixWord M wX * (E * E) * matrixWord M wZ) * E := by
          simp only [Matrix.mul_assoc]
        _ = E * (matrixWord M wX * E * matrixWord M wZ) * E := by rw [hEidem]
  have hG_inv : ∀ g ∈ G, ∃ g' ∈ G, g * g' = E ∧ g' * g = E := by
    intro g hg
    have hpow_mem : ∀ n : ℕ, g ^ (n + 1) ∈ G := by
      intro n
      induction n with
      | zero => simpa using hg
      | succ n ih =>
        rw [pow_succ]
        exact hG_mul_mem _ ih g hg
    have hfin : (Set.range (fun n : ℕ => g ^ (n + 1))).Finite :=
      G.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hpow_mem n)
    have hnotinj : ¬ Function.Injective (fun n : ℕ => g ^ (n + 1)) := by
      intro hinj
      have : Finite (Set.range (fun n : ℕ => g ^ (n + 1))) := hfin.to_subtype
      have : Finite ℕ := Finite.of_injective (Set.rangeFactorization (fun n : ℕ => g ^ (n + 1)))
        (fun a b hab => hinj (congrArg Subtype.val hab))
      exact not_finite ℕ
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    -- `g` acts injectively on `W = LinearMap.range E.mulVecLin`.
    have hginj : ∀ u v : Fin d → ℝ,
        u ∈ LinearMap.range E.mulVecLin → v ∈ LinearMap.range E.mulVecLin →
        g *ᵥ u = g *ᵥ v → u = v := by
      intro u v hu hv hguv
      have hinj_lin : Function.Injective
          (g.mulVecLin.restrict (p := LinearMap.range E.mulVecLin)
            (q := LinearMap.range E.mulVecLin) (fun x _ => by
              change g *ᵥ x ∈ LinearMap.range E.mulVecLin
              rw [← hG_range_eq g hg]
              exact ⟨x, rfl⟩)) := by
        rw [LinearMap.injective_iff_surjective]
        intro y
        have hy : y.1 ∈ LinearMap.range g.mulVecLin := by
          rw [hG_range_eq g hg]
          exact y.2
        rcases hy with ⟨x, hx⟩
        refine ⟨⟨E *ᵥ x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
        change g *ᵥ (E *ᵥ x) = y.1
        rw [Matrix.mulVec_mulVec, hG_mul_E g hg]
        exact hx
      exact congrArg Subtype.val (@hinj_lin ⟨u, hu⟩ ⟨v, hv⟩ (Subtype.ext hguv))
    have hfixed : ∀ v ∈ LinearMap.range E.mulVecLin, (g ^ (b - a)) *ᵥ v = v := by
      intro v hv
      have hpow_inj : ∀ n : ℕ, ∀ u₁ u₂ : Fin d → ℝ,
          u₁ ∈ LinearMap.range E.mulVecLin → u₂ ∈ LinearMap.range E.mulVecLin →
          (g ^ n) *ᵥ u₁ = (g ^ n) *ᵥ u₂ → u₁ = u₂ := by
        intro n
        induction n with
        | zero => intro u₁ u₂ _ _ h; simpa using h
        | succ n ih =>
          intro u₁ u₂ hu₁ hu₂ h
          simp_rw [pow_succ', ← Matrix.mulVec_mulVec] at h
          have h1 : (g ^ n) *ᵥ u₁ ∈ LinearMap.range E.mulVecLin := by
            cases n with
            | zero => simpa using hu₁
            | succ n' =>
              rw [← hG_range_eq (g ^ (n' + 1)) (hpow_mem n')]
              exact ⟨u₁, rfl⟩
          have h2 : (g ^ n) *ᵥ u₂ ∈ LinearMap.range E.mulVecLin := by
            cases n with
            | zero => simpa using hu₂
            | succ n' =>
              rw [← hG_range_eq (g ^ (n' + 1)) (hpow_mem n')]
              exact ⟨u₂, rfl⟩
          exact ih u₁ u₂ hu₁ hu₂ (hginj _ _ h1 h2 h)
      have h_in : (g ^ (b - a)) *ᵥ v ∈ LinearMap.range E.mulVecLin := by
        cases hm' : b - a with
        | zero => omega
        | succ m' =>
          rw [← hG_range_eq (g ^ (m' + 1)) (hpow_mem m')]
          exact ⟨v, rfl⟩
      apply hpow_inj (a + 1) ((g ^ (b - a)) *ᵥ v) v h_in hv
      rw [Matrix.mulVec_mulVec, ← pow_add]
      have hidx : a + 1 + (b - a) = b + 1 := by omega
      rw [hidx, hab]
    have hgm_eq_E : g ^ (b - a) = E := by
      ext i j
      have h := congrFun (hfixed (E *ᵥ Pi.single j 1) ⟨Pi.single j 1, rfl⟩) i
      rw [Matrix.mulVec_mulVec] at h
      have hmulE : g ^ (b - a) * E = g ^ (b - a) := by
        cases hm' : b - a with
        | zero => omega
        | succ m' => exact hG_mul_E _ (hpow_mem m')
      rw [hmulE] at h
      simpa [mulVec_single_one_apply] using h
    set m := b - a
    have hm1 : 1 ≤ m := by omega
    by_cases hm_eq : m = 1
    · refine ⟨E, hE_in_G, ?_, ?_⟩
      · have hgE : g = E := by simpa [hm_eq] using hgm_eq_E
        rw [hgE, hEidem]
      · have hgE : g = E := by simpa [hm_eq] using hgm_eq_E
        rw [hgE, hEidem]
    · have hm2 : 2 ≤ m := by omega
      set m' := m - 2
      have hm'_eq : m' + 1 + 1 = m := by omega
      refine ⟨g ^ (m' + 1), hpow_mem m', ?_, ?_⟩
      · rw [← pow_succ', hm'_eq, hgm_eq_E]
      · rw [← pow_succ, hm'_eq, hgm_eq_E]
  -- Step 3: Flor's extreme-ray cone theorem via minimal-generator `Finset` pruning.
  let col : Fin d → (Fin d → ℝ) := fun j => E *ᵥ Pi.single j 1
  have hcol_apply : ∀ j i : Fin d, col j i = E i j := by
    intro j i
    exact mulVec_single_one_apply E j i
  have hcol_nonneg : ∀ j i : Fin d, 0 ≤ col j i := fun j i => by
    rw [hcol_apply]; exact hEnn i j
  have hE_mulVec_col : ∀ j : Fin d, E *ᵥ col j = col j := fun j => by
    dsimp [col]
    rw [Matrix.mulVec_mulVec, hEidem]
  have hE_mulVec_sum : ∀ v : Fin d → ℝ, E *ᵥ v = ∑ k : Fin d, v k • col k := by
    intro v
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hcol_apply, mul_comm]
  let isNonnegCone : Finset (Fin d) → (Fin d → ℝ) → Prop :=
    fun S v => ∃ c : Fin d → ℝ, (∀ j ∈ S, 0 ≤ c j) ∧ v = ∑ j ∈ S, c j • col j
  let S₀ : Finset (Fin d) := Finset.univ.filter (fun j => col j ≠ 0)
  have hS₀_nonempty : S₀.Nonempty := by
    obtain ⟨p, q, hpq⟩ := exists_pos_entry_of_nonneg_ne_zero hEnn hEne
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro h0
    have h := congrFun h0 p
    rw [hcol_apply, Pi.zero_apply] at h
    linarith
  let validSets : Finset (Finset (Fin d)) :=
    S₀.powerset.filter (fun S => ∀ j ∈ S₀, isNonnegCone S (col j))
  have hS₀_valid : S₀ ∈ validSets := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.refl _, fun j hj => ⟨Pi.single j 1, fun m _ => ?_, ?_⟩⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm'
        simp [Pi.single_eq_of_ne hm']
      · intro hj'; exact absurd hj hj'
  obtain ⟨S_min, hSmin_mem, hSmin_min⟩ := validSets.exists_min_image Finset.card ⟨S₀, hS₀_valid⟩
  have hSmin_sub : S_min ⊆ S₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hSmin_mem).1
  have hSmin_gen_S₀ : ∀ j ∈ S₀, isNonnegCone S_min (col j) :=
    (Finset.mem_filter.mp hSmin_mem).2
  have hSmin_ne_zero : ∀ j ∈ S_min, col j ≠ 0 :=
    fun j hj => (Finset.mem_filter.mp (hSmin_sub hj)).2
  have hSmin_gen_all : ∀ j : Fin d, isNonnegCone S_min (col j) := by
    intro j
    by_cases hj : j ∈ S₀
    · exact hSmin_gen_S₀ j hj
    · refine ⟨0, fun _ _ => le_refl 0, ?_⟩
      have hcol0 : col j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [hcol0]
  have hSmin_minimal : ∀ j ∈ S_min, ¬ isNonnegCone (S_min.erase j) (col j) := by
    intro j hj hcone
    rcases hcone with ⟨d_coef, hd_nn, hd_eq⟩
    have hvalid : S_min.erase j ∈ validSets := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset j S_min).trans hSmin_sub, fun k hk => ?_⟩
      obtain ⟨c, hc_nn, hc_eq⟩ := hSmin_gen_S₀ k hk
      refine ⟨fun m => c m + c j * d_coef m, fun m hm' => ?_, ?_⟩
      · have hm_in : m ∈ S_min := Finset.mem_of_mem_erase hm'
        exact add_nonneg (hc_nn m hm_in) (mul_nonneg (hc_nn j hj) (hd_nn m hm'))
      · calc
          col k = ∑ m ∈ S_min, c m • col m := hc_eq
          _ = c j • col j + ∑ m ∈ S_min.erase j, c m • col m := (Finset.add_sum_erase S_min _ hj).symm
          _ = c j • (∑ m ∈ S_min.erase j, d_coef m • col m) + ∑ m ∈ S_min.erase j, c m • col m := by
            rw [hd_eq]
          _ = ∑ m ∈ S_min.erase j, (c m + c j * d_coef m) • col m := by
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [add_smul, mul_smul, add_comm]
    have hcard := hSmin_min (S_min.erase j) hvalid
    have hlt := Finset.card_erase_lt_of_mem hj
    omega
  -- Choose nonnegative coefficients `c k m` representing each `col k` over `S_min`.
  choose c hc_nn hc_eq using hSmin_gen_all
  -- Witness coordinate property for every `j ∈ S_min`.
  have hwitness : ∀ j ∈ S_min, ∃ p : Fin d, 0 < col j p ∧ ∀ j' ∈ S_min, j' ≠ j → col j' p = 0 := by
    intro j hj
    let α : Fin d → Fin d → ℝ := fun u m => ∑ k : Fin d, col u k * c k m
    have hα_nn : ∀ u m, m ∈ S_min → 0 ≤ α u m := fun u m hm' =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hcol_nonneg u k) (hc_nn k m hm')
    have hcol_expand : ∀ u : Fin d, col u = ∑ m ∈ S_min, α u m • col m := by
      intro u
      calc
        col u = E *ᵥ col u := (hE_mulVec_col u).symm
        _ = ∑ k : Fin d, col u k • col k := hE_mulVec_sum (col u)
        _ = ∑ k : Fin d, col u k • ∑ m ∈ S_min, c k m • col m := by
          refine Finset.sum_congr rfl fun k _ => by rw [hc_eq k]
        _ = ∑ k : Fin d, ∑ m ∈ S_min, (col u k * c k m) • col m := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [mul_smul]
        _ = ∑ m ∈ S_min, α u m • col m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [α, Finset.sum_smul]
    have hα_ge_one : ∀ u ∈ S_min, 1 ≤ α u u := by
      intro u hu
      by_contra hlt
      push Not at hlt
      have hpos : 0 < 1 - α u u := by linarith
      apply hSmin_minimal u hu
      refine ⟨fun m => α u m / (1 - α u u), fun m hm' =>
        div_nonneg (hα_nn u m (Finset.mem_of_mem_erase hm')) hpos.le, ?_⟩
      have hexp : col u = α u u • col u + ∑ m ∈ S_min.erase u, α u m • col m := by
        have h := hcol_expand u
        rwa [← Finset.add_sum_erase S_min (fun m => α u m • col m) hu] at h
      have hsub : (1 - α u u) • col u = ∑ m ∈ S_min.erase u, α u m • col m := by
        rw [sub_smul, one_smul]
        ext i
        have hi := congrFun hexp i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        linarith
      calc
        col u = (1 - α u u)⁻¹ • ((1 - α u u) • col u) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        _ = (1 - α u u)⁻¹ • ∑ m ∈ S_min.erase u, α u m • col m := by rw [hsub]
        _ = ∑ m ∈ S_min.erase u, (α u m / (1 - α u u)) • col m := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => by
            rw [smul_smul, div_eq_inv_mul]
    have hαjj_pos : 0 < α j j := lt_of_lt_of_le zero_lt_one (hα_ge_one j hj)
    have hex_p : ∃ p : Fin d, 0 < col j p * c p j := by
      by_contra hno
      push Not at hno
      have hsum0 : α j j = 0 := Finset.sum_eq_zero fun k _ =>
        le_antisymm (hno k) (mul_nonneg (hcol_nonneg j k) (hc_nn k j hj))
      linarith
    obtain ⟨p, hp⟩ := hex_p
    have hp_col : 0 < col j p := by
      by_contra hle
      have h0 : col j p = 0 := le_antisymm (not_lt.mp hle) (hcol_nonneg j p)
      rw [h0, zero_mul] at hp
      exact lt_irrefl 0 hp
    have hp_c : 0 < c p j := by
      by_contra hle
      have h0 : c p j = 0 := le_antisymm (not_lt.mp hle) (hc_nn p j hj)
      rw [h0, mul_zero] at hp
      exact lt_irrefl 0 hp
    refine ⟨p, hp_col, fun j' hj' hne => ?_⟩
    have hexp' : col j' = α j' j' • col j' + ∑ m ∈ S_min.erase j', α j' m • col m := by
      have h := hcol_expand j'
      rwa [← Finset.add_sum_erase S_min (fun m => α j' m • col m) hj'] at h
    have hzero_vec : (α j' j' - 1) • col j' + ∑ m ∈ S_min.erase j', α j' m • col m = 0 := by
      ext i
      have hi := congrFun hexp' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    have hj_in_erase : j ∈ S_min.erase j' := Finset.mem_erase.mpr ⟨hne.symm, hj⟩
    have hterm_zero : ∀ i : Fin d, (α j' j • col j) i = 0 := by
      intro i
      have hsum_i := congrFun hzero_vec i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hsum_i
      have h1 : 0 ≤ (α j' j' - 1) * col j' i :=
        mul_nonneg (sub_nonneg.mpr (hα_ge_one j' hj')) (hcol_nonneg j' i)
      have h2 : 0 ≤ ∑ m ∈ S_min.erase j', α j' m * col m i :=
        Finset.sum_nonneg fun m hm' =>
          mul_nonneg (hα_nn j' m (Finset.mem_of_mem_erase hm')) (hcol_nonneg m i)
      have hsum_erase0 : ∑ m ∈ S_min.erase j', α j' m * col m i = 0 := by linarith
      have hmem0 := (nonneg_finset_sum_eq_zero_iff (S_min.erase j')
        (fun m hm' => mul_nonneg (hα_nn j' m (Finset.mem_of_mem_erase hm')) (hcol_nonneg m i))).mp
        hsum_erase0 j hj_in_erase
      simpa using hmem0
    have hαj'j : α j' j = 0 := by
      by_contra hne0
      apply hSmin_ne_zero j hj
      ext i
      have := hterm_zero i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      exact (mul_eq_zero.mp this).resolve_left hne0
    have hprod0 : col j' p * c p j = 0 := by
      exact (nonneg_finset_sum_eq_zero_iff Finset.univ
        (fun k _ => mul_nonneg (hcol_nonneg j' k) (hc_nn k j hj))).mp hαj'j p (Finset.mem_univ p)
    exact (mul_eq_zero.mp hprod0).resolve_right hp_c.ne'
  choose witness hwit_pos hwit_zero using hwitness
  -- Step 4: Every `g ∈ G` permutes the extreme rays `{col j | j ∈ S_min}`.
  have hSmin_nonempty : S_min.Nonempty := by
    obtain ⟨j₀', hj₀'⟩ := hS₀_nonempty
    obtain ⟨c₀, _, hc₀⟩ := hSmin_gen_S₀ j₀' hj₀'
    by_contra hE_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hE_empty
    rw [hE_empty, Finset.sum_empty] at hc₀
    exact (Finset.mem_filter.mp hj₀').2 hc₀
  have himE_cone : ∀ v : Fin d → ℝ, E *ᵥ v = v → (∀ i, 0 ≤ v i) → isNonnegCone S_min v := by
    intro v hvE hvnn
    refine ⟨fun m => ∑ k : Fin d, v k * c k m, fun m hm' =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hvnn k) (hc_nn k m hm'), ?_⟩
    calc
      v = E *ᵥ v := hvE.symm
      _ = ∑ k : Fin d, v k • col k := hE_mulVec_sum v
      _ = ∑ k : Fin d, v k • ∑ m ∈ S_min, c k m • col m := by
        refine Finset.sum_congr rfl fun k _ => by rw [hc_eq k]
      _ = ∑ k : Fin d, ∑ m ∈ S_min, (v k * c k m) • col m := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_smul]
      _ = ∑ m ∈ S_min, (∑ k : Fin d, v k * c k m) • col m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => by simp [Finset.sum_smul]
  have hG_perm_rays : ∀ g ∈ G, ∀ j ∈ S_min,
      ∃ m ∈ S_min, ∃ s : ℝ, 0 < s ∧ g *ᵥ col j = s • col m := by
    intro g hg j hj
    obtain ⟨g', hg', hgg', hg'g⟩ := hG_inv g hg
    have hgv_E : E *ᵥ (g *ᵥ col j) = g *ᵥ col j := by
      rw [Matrix.mulVec_mulVec, hE_mul_G g hg]
    have hgv_nn : ∀ i, 0 ≤ (g *ᵥ col j) i :=
      nonneg_mulVec (hG_nonneg g hg) (hcol_nonneg j)
    have hgv_ne : g *ᵥ col j ≠ 0 := by
      intro h0
      apply hSmin_ne_zero j hj
      calc
        col j = E *ᵥ col j := (hE_mulVec_col j).symm
        _ = (g' * g) *ᵥ col j := by rw [hg'g]
        _ = g' *ᵥ (g *ᵥ col j) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    obtain ⟨a, ha_nn, ha_eq⟩ := himE_cone (g *ᵥ col j) hgv_E hgv_nn
    have hex_m : ∃ m ∈ S_min, 0 < a m := by
      by_contra hno
      push Not at hno
      apply hgv_ne
      rw [ha_eq]
      exact Finset.sum_eq_zero fun m hm' => by
        have hm0 : a m = 0 := le_antisymm (hno m hm') (ha_nn m hm')
        simp [hm0]
    obtain ⟨m₀, hm₀, ha_pos⟩ := hex_m
    have hg'm₀_ne : g' *ᵥ col m₀ ≠ 0 := by
      intro h0
      apply hSmin_ne_zero m₀ hm₀
      calc
        col m₀ = E *ᵥ col m₀ := (hE_mulVec_col m₀).symm
        _ = (g * g') *ᵥ col m₀ := by rw [hgg']
        _ = g *ᵥ (g' *ᵥ col m₀) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hcone_all : ∀ m ∈ S_min, ∃ b : Fin d → ℝ,
        (∀ n ∈ S_min, 0 ≤ b n) ∧ g' *ᵥ col m = ∑ n ∈ S_min, b n • col n := by
      intro m _
      exact himE_cone (g' *ᵥ col m) (by rw [Matrix.mulVec_mulVec, hE_mul_G g' hg'])
        (nonneg_mulVec (hG_nonneg g' hg') (hcol_nonneg m))
    choose b hb_nn hb_eq using hcone_all
    have hcolj_eq : col j = ∑ n ∈ S_min,
        (∑ m ∈ S_min, a m * (if hm' : m ∈ S_min then b m hm' n else 0)) • col n := by
      calc
        col j = E *ᵥ col j := (hE_mulVec_col j).symm
        _ = (g' * g) *ᵥ col j := by rw [hg'g]
        _ = g' *ᵥ (g *ᵥ col j) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = g' *ᵥ ∑ m ∈ S_min, a m • col m := by rw [ha_eq]
        _ = ∑ m ∈ S_min, a m • (g' *ᵥ col m) := by
          rw [Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun m _ => Matrix.mulVec_smul g' (a m) (col m)
        _ = ∑ m ∈ S_min, a m • (if hm' : m ∈ S_min then ∑ n ∈ S_min, b m hm' n • col n else 0) := by
          refine Finset.sum_congr rfl fun m hm' => by rw [dite_eq_left hm', hb_eq m hm']
        _ = ∑ m ∈ S_min, ∑ n ∈ S_min, (a m * (if hm' : m ∈ S_min then b m hm' n else 0)) • col n := by
          refine Finset.sum_congr rfl fun m hm' => ?_
          rw [dite_eq_left hm', Finset.smul_sum]
          refine Finset.sum_congr rfl fun n _ => by rw [dite_eq_left hm', mul_smul]
        _ = ∑ n ∈ S_min, (∑ m ∈ S_min, a m * (if hm' : m ∈ S_min then b m hm' n else 0)) • col n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => by simp [Finset.sum_smul]
    have hbm₀_zero : ∀ n ∈ S_min, n ≠ j → b m₀ hm₀ n = 0 := by
      intro n hn hnj
      have heval := congrFun hcolj_eq (witness n hn)
      rw [hwit_zero n hn j hj hnj.symm] at heval
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [Finset.sum_eq_single n] at heval
      · have hprod0 : (∑ m ∈ S_min, a m * (if hm' : m ∈ S_min then b m hm' n else 0)) = 0 :=
          (mul_eq_zero.mp heval.symm).resolve_right (hwit_pos n hn).ne'
        have hterm0 := (nonneg_finset_sum_eq_zero_iff S_min (fun m hm' => by
          rw [dite_eq_left hm']
          exact mul_nonneg (ha_nn m hm') (hb_nn m hm' n hn))).mp hprod0 m₀ hm₀
        rw [dite_eq_left hm₀] at hterm0
        exact (mul_eq_zero.mp hterm0).resolve_left ha_pos.ne'
      · intro n' hn' hn'n
        rw [hwit_zero n hn n' hn' hn'n, mul_zero]
      · intro hn_not
        exact absurd hn hn_not
    have hg'm₀_colj : g' *ᵥ col m₀ = b m₀ hm₀ j • col j := by
      rw [hb_eq m₀ hm₀, Finset.sum_eq_single j]
      · intro n hn hnj
        rw [hbm₀_zero n hn hnj, zero_smul]
      · intro hj_not
        exact absurd hj hj_not
    have hbj_pos : 0 < b m₀ hm₀ j := by
      have hne0 : b m₀ hm₀ j ≠ 0 := by
        intro h0
        apply hg'm₀_ne
        rw [hg'm₀_colj, h0, zero_smul]
      exact lt_of_le_of_ne (hb_nn m₀ hm₀ j hj) hne0.symm
    refine ⟨m₀, hm₀, (b m₀ hm₀ j)⁻¹, inv_pos.mpr hbj_pos, ?_⟩
    have hmul : b m₀ hm₀ j • (g *ᵥ col j) = col m₀ := by
      calc
        b m₀ hm₀ j • (g *ᵥ col j) = g *ᵥ (b m₀ hm₀ j • col j) := (Matrix.mulVec_smul g _ _).symm
        _ = g *ᵥ (g' *ᵥ col m₀) := by rw [← hg'm₀_colj]
        _ = (g * g') *ᵥ col m₀ := Matrix.mulVec_mulVec _ _ _
        _ = col m₀ := by rw [hgg', hE_mulVec_col]
    calc
      g *ᵥ col j = (b m₀ hm₀ j)⁻¹ • (b m₀ hm₀ j • (g *ᵥ col j)) := by
        rw [smul_smul, inv_mul_cancel₀ hbj_pos.ne', one_smul]
      _ = (b m₀ hm₀ j)⁻¹ • col m₀ := by rw [hmul]
  -- Step 5: `G`-invariant strictly positive linear functional `φ` and fixed cone vector `v₀`.
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ g ∈ G, ∑ i : Fin d, (g *ᵥ v) i
      map_add' := fun u v => by
        simp only [Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun s v => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum] }
  have hφ_pos : ∀ j ∈ S_min, 0 < φ (col j) := by
    intro j hj
    have hterm_nn : ∀ g ∈ G, 0 ≤ ∑ i : Fin d, (g *ᵥ col j) i := fun g hg =>
      Finset.sum_nonneg fun i _ => nonneg_mulVec (hG_nonneg g hg) (hcol_nonneg j) i
    have hEterm : 0 < ∑ i : Fin d, (E *ᵥ col j) i := by
      rw [hE_mulVec_col j]
      exact lt_of_lt_of_le (hwit_pos j hj) (Finset.single_le_sum
        (fun i _ => hcol_nonneg j i) (Finset.mem_univ (witness j hj)))
    exact lt_of_lt_of_le hEterm (Finset.single_le_sum hterm_nn hE_in_G)
  have hφ_inv : ∀ h ∈ G, ∀ v : Fin d → ℝ, E *ᵥ v = v → φ (h *ᵥ v) = φ v := by
    intro h hh v _
    obtain ⟨h', hh', hhh', hh'h⟩ := hG_inv h hh
    dsimp [φ]
    refine Finset.sum_bij (fun g _ => g * h) ?_ ?_ ?_ ?_
    · intro g hg
      exact hG_mul_mem g hg h hh
    · intro g₁ hg₁ g₂ hg₂ heq
      calc
        g₁ = g₁ * E := (hG_mul_E g₁ hg₁).symm
        _ = (g₁ * h) * h' := by rw [← hhh', Matrix.mul_assoc]
        _ = (g₂ * h) * h' := by rw [heq]
        _ = g₂ * E := by rw [Matrix.mul_assoc, hhh']
        _ = g₂ := hG_mul_E g₂ hg₂
    · intro g hg
      refine ⟨g * h', hG_mul_mem g hg h' hh', ?_⟩
      rw [Matrix.mul_assoc, hh'h, hG_mul_E g hg]
    · intro g _
      rw [Matrix.mulVec_mulVec]
  let u : Fin d → (Fin d → ℝ) := fun j => (φ (col j))⁻¹ • col j
  let v₀ : Fin d → ℝ := ∑ j ∈ S_min, u j
  have hv₀_nn : ∀ i, 0 ≤ v₀ i := by
    intro i
    simp only [v₀, Finset.sum_apply, u, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun j hj =>
      mul_nonneg (inv_nonneg.mpr (hφ_pos j hj).le) (hcol_nonneg j i)
  have hv₀_G : ∀ g ∈ G, g *ᵥ v₀ = v₀ := by
    intro g hg
    obtain ⟨g', _, _, hg'g⟩ := hG_inv g hg
    have hperm : ∀ j ∈ S_min, ∃ m ∈ S_min, g *ᵥ u j = u m := by
      intro j hj
      obtain ⟨m, hm', s, hs_pos, hgm⟩ := hG_perm_rays g hg j hj
      refine ⟨m, hm', ?_⟩
      have hφ_eq : φ (col j) = s * φ (col m) := by
        calc
          φ (col j) = φ (g *ᵥ col j) := (hφ_inv g hg (col j) (hE_mulVec_col j)).symm
          _ = φ (s • col m) := by rw [hgm]
          _ = s * φ (col m) := by simp [map_smul]
      have hscale : (φ (col j))⁻¹ * s = (φ (col m))⁻¹ := by
        rw [hφ_eq, mul_inv]
        have hs0 : s ≠ 0 := hs_pos.ne'
        field_simp
      calc
        g *ᵥ u j = (φ (col j))⁻¹ • (g *ᵥ col j) := Matrix.mulVec_smul g _ _
        _ = (φ (col j))⁻¹ • (s • col m) := by rw [hgm]
        _ = ((φ (col j))⁻¹ * s) • col m := by rw [smul_smul]
        _ = u m := by rw [hscale]
    choose π hπ_mem hπ_eq using hperm
    let fperm : {x // x ∈ S_min} → {x // x ∈ S_min} := fun x => ⟨π x.1 x.2, hπ_mem x.1 x.2⟩
    have hf_inj : Function.Injective fperm := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      have hπeq : π j₁ hj₁ = π j₂ hj₂ := congrArg Subtype.val heq
      have h12 : g *ᵥ u j₁ = g *ᵥ u j₂ := by
        rw [hπ_eq j₁ hj₁, hπ_eq j₂ hj₂, hπeq]
      have hu_eq : u j₁ = u j₂ := by
        calc
          u j₁ = E *ᵥ u j₁ := by
            dsimp [u]; rw [Matrix.mulVec_smul, hE_mulVec_col]
          _ = (g' * g) *ᵥ u j₁ := by rw [hg'g]
          _ = g' *ᵥ (g *ᵥ u j₁) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = g' *ᵥ (g *ᵥ u j₂) := by rw [h12]
          _ = (g' * g) *ᵥ u j₂ := Matrix.mulVec_mulVec _ _ _
          _ = E *ᵥ u j₂ := by rw [hg'g]
          _ = u j₂ := by
            dsimp [u]; rw [Matrix.mulVec_smul, hE_mulVec_col]
      by_contra hne
      have hjne : j₁ ≠ j₂ := fun h => hne (Subtype.ext h)
      have heval := congrFun hu_eq (witness j₁ hj₁)
      simp only [u, Pi.smul_apply, smul_eq_mul] at heval
      rw [hwit_zero j₁ hj₁ j₂ hj₂ hjne.symm, mul_zero] at heval
      have hpos : 0 < (φ (col j₁))⁻¹ * col j₁ (witness j₁ hj₁) :=
        mul_pos (inv_pos.mpr (hφ_pos j₁ hj₁)) (hwit_pos j₁ hj₁)
      linarith
    have hf_bij : Function.Bijective fperm := ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
    calc
      g *ᵥ v₀ = ∑ j ∈ S_min, g *ᵥ u j := Matrix.mulVec_sum g S_min u
      _ = ∑ j ∈ S_min.attach, g *ᵥ u j.1 := (Finset.sum_attach S_min (fun j => g *ᵥ u j)).symm
      _ = ∑ j : {x // x ∈ S_min}, u (fperm j).1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact hπ_eq j.1 j.2
      _ = ∑ m : {x // x ∈ S_min}, u m.1 :=
        Fintype.sum_bijective fperm hf_bij _ (fun m => u m.1) (fun _ => rfl)
      _ = v₀ := Finset.sum_attach S_min u
  have hφv₀_pos : 0 < φ v₀ := by
    have hsum : φ v₀ = ∑ j ∈ S_min, (1 : ℝ) := by
      dsimp [v₀]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp [u]
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ_pos j hj).ne']
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos hSmin_nonempty)
  let f : (Fin d → ℝ) →ₗ[ℝ] ℝ := (φ v₀)⁻¹ • φ
  refine ⟨E, v₀, f, hEmem, hEidem, hEne, hErank, hEnn, hv₀_G E hE_in_G, hv₀_nn, ?_, ?_⟩
  · simp [f, smul_eq_mul, inv_mul_cancel₀ hφv₀_pos.ne']
  · intro X hX hne
    exact hv₀_G (E * X * E) ((hG_iff (E * X * E)).mpr ⟨hne, X, hX, rfl⟩)

end FlorCone

/-! ## Section 3: Rational Shift Representation -/

section RationalShift

/-- **Rational shift representation (`.tex:619-636`)**:
For a strongly connected nonnegative finite mortal monoid `M` of dimension `d ≥ 1`,
the `0/1` table `H P Q = 1_{E P Q E ≠ 0}` has rank `1 ≤ d' ≤ d`, and the shift
operators on its rational column span yield a finite mortal rational matrix monoid `T`
of dimension `d'` having the exact same zero words as `M` (hence the same
`shortestZeroLen`). -/
theorem stronglyConnected_nonneg_rational_reduction {d : ℕ} (hd : 1 ≤ d) {A : Type*}
    (M : A → Matrix (Fin d) (Fin d) ℝ)
    (hnn : IsNonnegMatrix M) (hm : IsMortalMonoid M) (hsc : IsStronglyConnectedNonneg M) :
    ∃ (d' : ℕ) (T : A → Matrix (Fin d') (Fin d') ℚ),
      1 ≤ d' ∧ d' ≤ d ∧
      IsMortalMonoid T ∧
      (∀ w : List A, matrixWord M w = 0 ↔ matrixWord T w = 0) ∧
      shortestZeroLen M = shortestZeroLen T := by
  classical
  obtain ⟨E, v₀, f, hEmem, hEidem, hEne, _, hEnn, hEv₀, _, hfv₀, hGfixed⟩ :=
    stronglyConnected_nonneg_fixed_cone_vector hd M hnn hm hsc
  let S_fin : Finset (Matrix (Fin d) (Fin d) ℝ) := hm.1.toFinset
  have hS_iff : ∀ P, P ∈ S_fin ↔ P ∈ Set.range (matrixWord M) := fun P =>
    Set.Finite.mem_toFinset hm.1
  have hS_one : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ S_fin := (hS_iff 1).mpr ⟨[], rfl⟩
  have hS_E : E ∈ S_fin := (hS_iff E).mpr hEmem
  have hS_mul : ∀ {P Q}, P ∈ S_fin → Q ∈ S_fin → P * Q ∈ S_fin := by
    intro P Q hP hQ
    rcases (hS_iff P).mp hP with ⟨u, rfl⟩
    rcases (hS_iff Q).mp hQ with ⟨v, rfl⟩
    exact (hS_iff _).mpr ⟨u ++ v, by simp⟩
  let H : Matrix S_fin S_fin ℚ := Matrix.of fun P Q =>
    if E * P.1 * Q.1 * E ≠ 0 then 1 else 0
  have hH_real : ∀ P Q : S_fin,
      ((H P Q : ℚ) : ℝ) = f (E *ᵥ (P.1 *ᵥ (Q.1 *ᵥ v₀))) := by
    intro P Q
    have hmul : E *ᵥ (P.1 *ᵥ (Q.1 *ᵥ v₀)) = (E * P.1 * Q.1 * E) *ᵥ v₀ := by
      calc
        E *ᵥ (P.1 *ᵥ (Q.1 *ᵥ v₀)) = E *ᵥ (P.1 *ᵥ (Q.1 *ᵥ (E *ᵥ v₀))) := by rw [hEv₀]
        _ = (E * P.1 * Q.1 * E) *ᵥ v₀ := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul]
    dsimp [H]
    by_cases hne : E * P.1 * Q.1 * E ≠ 0
    · have hPQ : P.1 * Q.1 ∈ Set.range (matrixWord M) := (hS_iff _).mp (hS_mul P.2 Q.2)
      have hne' : E * (P.1 * Q.1) * E ≠ 0 := by simpa [Matrix.mul_assoc] using hne
      have hfix := hGfixed (P.1 * Q.1) hPQ hne'
      have hfix' : (E * P.1 * Q.1 * E) *ᵥ v₀ = v₀ := by simpa [Matrix.mul_assoc] using hfix
      rw [ite_eq_left hne, hfix', hfv₀]
      norm_num
    · have heq0 : E * P.1 * Q.1 * E = 0 := not_not.mp hne
      rw [ite_eq_right hne, heq0, Matrix.zero_mulVec, map_zero]
      norm_num
  -- Column space `W_H = range H.mulVecLin` of dimension `d' = H.rank`.
  let W_H : Submodule ℚ (S_fin → ℚ) := LinearMap.range H.mulVecLin
  let d' : ℕ := Module.finrank ℚ W_H
  have hd'_pos : 1 ≤ d' := by
    rw [Nat.succ_le_iff, Module.finrank_pos_iff, nontrivial_iff]
    let eE : S_fin := ⟨E, hS_E⟩
    refine ⟨⟨H *ᵥ Pi.single eE 1, ⟨Pi.single eE 1, rfl⟩⟩, 0, ?_⟩
    intro h0
    have hcomp := congrFun (congrArg Subtype.val h0) eE
    change (H *ᵥ Pi.single eE 1) eE = 0 at hcomp
    rw [mulVec_single_one_apply] at hcomp
    dsimp [H, eE] at hcomp
    have hEEEE : E * E * E * E ≠ 0 := by simp [hEidem, hEne]
    rw [ite_eq_left hEEEE] at hcomp
    norm_num at hcomp
  have hd'_le : d' ≤ d := by
    let bW : Module.Basis (Fin d') ℚ W_H := Module.finBasis ℚ W_H
    have hx_ex : ∀ i : Fin d', ∃ x : S_fin → ℚ, H *ᵥ x = (bW i : S_fin → ℚ) :=
      fun i => (bW i).2
    choose x hx using hx_ex
    let vR : Fin d' → (S_fin → ℝ) := fun i => (algebraMap ℚ ℝ) ∘ (bW i : S_fin → ℚ)
    have hvQ_indep : LinearIndependent ℚ (fun i : Fin d' => (bW i : S_fin → ℚ)) :=
      bW.linearIndependent.map' W_H.subtype (Submodule.ker_subtype W_H)
    have hvR_indep : LinearIndependent ℝ vR :=
      linearIndependent_algebraMap_comp_iff.mpr hvQ_indep
    let Φ₂ : (Fin d → ℝ) →ₗ[ℝ] (S_fin → ℝ) :=
      { toFun := fun u P => f (E *ᵥ (P.1 *ᵥ u))
        map_add' := fun u₁ u₂ => by
          ext P
          simp [Matrix.mulVec_add, map_add]
        map_smul' := fun r u => by
          ext P
          simp [Matrix.mulVec_smul, map_smul] }
    have hvR_mem : ∀ i : Fin d', vR i ∈ LinearMap.range Φ₂ := by
      intro i
      refine ⟨∑ Q : S_fin, ((x i Q : ℚ) : ℝ) • (Q.1 *ᵥ v₀), ?_⟩
      ext P
      change f (E *ᵥ (P.1 *ᵥ ∑ Q : S_fin, ((x i Q : ℚ) : ℝ) • (Q.1 *ᵥ v₀))) =
        ((bW i : S_fin → ℚ) P : ℝ)
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, map_sum]
      simp only [Matrix.mulVec_smul, map_smul, smul_eq_mul, ← hH_real]
      rw [← hx i, Matrix.mulVec, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun Q _ => ?_
      ring
    let vR_sub : Fin d' → LinearMap.range Φ₂ := fun i => ⟨vR i, hvR_mem i⟩
    have hvR_sub_indep : LinearIndependent ℝ vR_sub :=
      hvR_indep.of_comp (LinearMap.range Φ₂).subtype
    calc
      d' = Fintype.card (Fin d') := (Fintype.card_fin d').symm
      _ ≤ Module.finrank ℝ (LinearMap.range Φ₂) := hvR_sub_indep.fintype_card_le_finrank
      _ ≤ Module.finrank ℝ (Fin d → ℝ) := Φ₂.finrank_range_le
      _ = d := Module.finrank_fin_fun ℝ
  -- Shift action on `S_fin → ℚ` preserving `W_H`.
  let shiftMap : S_fin → (S_fin → ℚ) →ₗ[ℚ] (S_fin → ℚ) := fun s =>
    { toFun := fun z P => z ⟨P.1 * s.1, hS_mul P.2 s.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hshift_col : ∀ s Q : S_fin,
      shiftMap s (H *ᵥ Pi.single Q 1) = H *ᵥ Pi.single ⟨s.1 * Q.1, hS_mul s.2 Q.2⟩ 1 := by
    intro s Q
    ext P
    change (H *ᵥ Pi.single Q 1) ⟨P.1 * s.1, hS_mul P.2 s.2⟩ =
      (H *ᵥ Pi.single ⟨s.1 * Q.1, hS_mul s.2 Q.2⟩ 1) P
    rw [mulVec_single_one_apply, mulVec_single_one_apply]
    simp [H, Matrix.mul_assoc]
  have hshift_mem : ∀ s : S_fin, ∀ z ∈ W_H, shiftMap s z ∈ W_H := by
    rintro s _ ⟨z, rfl⟩
    change shiftMap s (H *ᵥ z) ∈ W_H
    have hz : z = ∑ Q : S_fin, z Q • Pi.single Q (1 : ℚ) := by
      ext Q
      simp [Pi.single_apply]
    have hmul : H *ᵥ z = ∑ Q : S_fin, z Q • (H *ᵥ Pi.single Q 1) := by
      conv_lhs => rw [hz]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun Q _ => Matrix.mulVec_smul H (z Q) _
    rw [hmul, map_sum]
    refine Submodule.sum_mem _ fun Q _ => ?_
    rw [map_smul, hshift_col]
    exact Submodule.smul_mem _ _ ⟨Pi.single ⟨s.1 * Q.1, hS_mul s.2 Q.2⟩ 1, rfl⟩
  let shiftEnd : S_fin → Module.End ℚ W_H := fun s =>
    (shiftMap s).restrict (hshift_mem s)
  have hshiftEnd_one : shiftEnd ⟨1, hS_one⟩ = 1 := by
    ext ⟨z, hz⟩ P
    simp [shiftEnd, shiftMap]
  have hshiftEnd_mul : ∀ s t : S_fin,
      shiftEnd ⟨s.1 * t.1, hS_mul s.2 t.2⟩ = shiftEnd s * shiftEnd t := by
    intro s t
    ext ⟨z, hz⟩ P
    simp [shiftEnd, shiftMap, Matrix.mul_assoc]
  let bW : Module.Basis (Fin d') ℚ W_H := Module.finBasis ℚ W_H
  let T : A → Matrix (Fin d') (Fin d') ℚ := fun a =>
    LinearMap.toMatrix bW bW (shiftEnd ⟨M a, (hS_iff _).mpr ⟨[a], by simp⟩⟩)
  have hT_word : ∀ w : List A,
      matrixWord T w = LinearMap.toMatrix bW bW
        (shiftEnd ⟨matrixWord M w, (hS_iff _).mpr ⟨w, rfl⟩⟩) := by
    intro w
    induction w with
    | nil =>
      rw [matrixWord_nil]
      have h1 : (⟨matrixWord M [], (hS_iff _).mpr ⟨[], rfl⟩⟩ : S_fin) = ⟨1, hS_one⟩ := by
        ext; simp
      rw [h1, hshiftEnd_one]
      simp
    | cons a ws ih =>
      rw [matrixWord_cons, ih]
      dsimp [T]
      rw [← LinearMap.toMatrix_mul, ← hshiftEnd_mul]
      rfl
  have hzero_iff : ∀ w : List A, matrixWord M w = 0 ↔ matrixWord T w = 0 := by
    intro w
    rw [hT_word w]
    have hinj : Function.Injective (LinearMap.toMatrix bW bW) :=
      (LinearMap.toMatrix bW bW).injective
    have hmap0 : LinearMap.toMatrix bW bW 0 = 0 := map_zero _
    constructor
    · intro hw0
      rw [← hmap0]
      congr 1
      ext ⟨z, hz⟩ P
      rcases hz with ⟨x, rfl⟩
      have hx : x = ∑ Q : S_fin, x Q • Pi.single Q (1 : ℚ) := by
        ext Q; simp [Pi.single_apply]
      have hmul : H *ᵥ x = ∑ Q : S_fin, x Q • (H *ᵥ Pi.single Q 1) := by
        conv_lhs => rw [hx]
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun Q _ => Matrix.mulVec_smul H (x Q) _
      change (shiftMap ⟨matrixWord M w, (hS_iff _).mpr ⟨w, rfl⟩⟩ (H *ᵥ x)) P = 0
      rw [hmul, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hshift_col]
      refine Finset.sum_eq_zero fun Q _ => ?_
      have hH0 : (H *ᵥ Pi.single ⟨matrixWord M w * Q.1, hS_mul ((hS_iff _).mpr ⟨w, rfl⟩) Q.2⟩ 1) P = 0 := by
        rw [mulVec_single_one_apply]
        simp [H, hw0]
      rw [hH0, mul_zero]
    · intro hTw0
      have hend0 : shiftEnd ⟨matrixWord M w, (hS_iff _).mpr ⟨w, rfl⟩⟩ = 0 :=
        hinj (by simpa [hmap0] using hTw0)
      by_contra hMne
      set s := matrixWord M w
      have hsnn : ∀ i j, 0 ≤ s i j := nonneg_matrixWord hnn w
      obtain ⟨i₀, j₀, hspos⟩ := exists_pos_entry_of_nonneg_ne_zero hsnn hMne
      obtain ⟨p₀, q₀, hEpos⟩ := exists_pos_entry_of_nonneg_ne_zero hEnn hEne
      obtain ⟨wP, hwP⟩ := hsc q₀ i₀
      obtain ⟨wQ, hwQ⟩ := hsc j₀ p₀
      set P₀ : S_fin := ⟨matrixWord M wP, (hS_iff _).mpr ⟨wP, rfl⟩⟩
      set Q₀ : S_fin := ⟨matrixWord M wQ, (hS_iff _).mpr ⟨wQ, rfl⟩⟩
      have hP₀nn : ∀ i j, 0 ≤ P₀.1 i j := nonneg_matrixWord hnn wP
      have hQ₀nn : ∀ i j, 0 ≤ Q₀.1 i j := nonneg_matrixWord hnn wQ
      have hbig_pos : 0 < (E * P₀.1 * s * Q₀.1 * E) p₀ q₀ := by
        have h1 : 0 < (E * P₀.1) p₀ i₀ := lt_of_lt_of_le (mul_pos hEpos hwP)
          (entry_mul_le_mul_apply hEnn hP₀nn p₀ q₀ i₀)
        have h1nn : ∀ i j, 0 ≤ (E * P₀.1) i j := nonneg_mul_nonneg hEnn hP₀nn
        have h2 : 0 < ((E * P₀.1) * s) p₀ j₀ := lt_of_lt_of_le (mul_pos h1 hspos)
          (entry_mul_le_mul_apply h1nn hsnn p₀ i₀ j₀)
        have h2nn : ∀ i j, 0 ≤ ((E * P₀.1) * s) i j := nonneg_mul_nonneg h1nn hsnn
        have h3 : 0 < ((E * P₀.1 * s) * Q₀.1) p₀ p₀ := lt_of_lt_of_le (mul_pos h2 hwQ)
          (entry_mul_le_mul_apply h2nn hQ₀nn p₀ j₀ p₀)
        have h3nn : ∀ i j, 0 ≤ ((E * P₀.1 * s) * Q₀.1) i j := nonneg_mul_nonneg h2nn hQ₀nn
        exact lt_of_lt_of_le (mul_pos h3 hEpos) (entry_mul_le_mul_apply h3nn hEnn p₀ p₀ q₀)
      have hprod_ne : E * P₀.1 * (s * Q₀.1) * E ≠ 0 := by
        intro h0
        have : (E * P₀.1 * s * Q₀.1 * E) p₀ q₀ = 0 := by
          simpa [Matrix.mul_assoc] using congrFun (congrFun h0 p₀) q₀
        linarith
      have hcol_mem : H *ᵥ Pi.single Q₀ 1 ∈ W_H := ⟨Pi.single Q₀ 1, rfl⟩
      have heval := congrFun (congrArg Subtype.val
        (LinearMap.congr_fun hend0 ⟨H *ᵥ Pi.single Q₀ 1, hcol_mem⟩)) P₀
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.zero_apply,
        shiftEnd, LinearMap.restrict_apply] at heval
      rw [hshift_col, mulVec_single_one_apply] at heval
      change (if E * P₀.1 * (s * Q₀.1) * E ≠ 0 then (1 : ℚ) else 0) = 0 at heval
      rw [ite_eq_left hprod_ne] at heval
      norm_num at heval
  have hT_fin : (Set.range (matrixWord T)).Finite := by
    have hsub : Set.range (matrixWord T) ⊆
        (fun s : S_fin => LinearMap.toMatrix bW bW (shiftEnd s)) '' Set.univ := by
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨matrixWord M w, (hS_iff _).mpr ⟨w, rfl⟩⟩, Set.mem_univ _, (hT_word w).symm⟩
    exact (Set.finite_univ.image _).subset hsub
  have hT_mortal : IsMortalMonoid T := by
    refine ⟨hT_fin, ?_⟩
    obtain ⟨w, hw⟩ := hm.2
    exact ⟨w, (hzero_iff w).mp hw⟩
  have hlen_eq : shortestZeroLen M = shortestZeroLen T := by
    simp only [shortestZeroLen, hzero_iff]
  exact ⟨d', T, hd'_pos, hd'_le, hT_mortal, hzero_iff, hlen_eq⟩

end RationalShift

/-! ## Section 4: Topological SCC Condensation and Final Reduction -/

section SCCReduction

private lemma nonneg_subexpExponent_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    subexpExponent m ≤ subexpExponent n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hlogDim_le : logDim m ≤ logDim n := by
    unfold logDim
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogLogDim_le : logLogDim m ≤ logLogDim n := by
    unfold logLogDim
    have h1 := logDim_pos hm
    exact Real.log_le_log (by linarith) (by linarith)
  unfold subexpExponent
  refine mul_le_mul (mul_le_mul ?_ ?_ (Real.rpow_nonneg (logDim_pos hm).le _)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
    (Real.rpow_nonneg (logLogDim_pos hm).le _)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Real.rpow_nonneg (logDim_pos (hm.trans hmn)).le _))
  · exact Real.rpow_le_rpow hm_pos.le hmn_real (by norm_num)
  · exact Real.rpow_le_rpow (logDim_pos hm).le hlogDim_le (by norm_num)
  · exact Real.rpow_le_rpow (logLogDim_pos hm).le hlogLogDim_le (by norm_num)

private lemma real_log_le_two_mul_subexpExponent {d : ℕ} (hd : 1 ≤ d) :
    Real.log (d : ℝ) ≤ 2 * subexpExponent d := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (subexpExponent_pos (le_refl 1)).le
  · have hd2 : 2 ≤ d := by omega
    have hd2_real : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
    have hexp_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hL_ge : 1 ≤ logDim d := by
      unfold logDim
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hJ_ge : 1 ≤ logLogDim d := by
      unfold logLogDim
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hrpow_le : (d : ℝ) ^ ((2 : ℝ) / 3) ≤ subexpExponent d := by
      unfold subexpExponent
      have hL1 : 1 ≤ (logDim d) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hL_ge (by norm_num)
      have hJ1 : 1 ≤ (logLogDim d) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hJ_ge (by norm_num)
      have hnonneg : 0 ≤ (d : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
      calc
        (d : ℝ) ^ ((2 : ℝ) / 3) = (d : ℝ) ^ ((2 : ℝ) / 3) * 1 * 1 := by ring
        _ ≤ (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((2 : ℝ) / 3) * (logLogDim d) ^ ((1 : ℝ) / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL1 hnonneg) hJ1 (by norm_num)
            (mul_nonneg hnonneg (by linarith))
    set t : ℝ := (d : ℝ) ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    have ht3 : t ^ 3 = (d : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have ht2 : t ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hlog_eq : Real.log (d : ℝ) = 3 * Real.log t := by
      rw [← ht3, Real.log_pow]
      norm_num
    have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    have hpoly : 3 * (t - 1) ≤ 2 * t ^ 2 := by nlinarith
    calc
      Real.log (d : ℝ) = 3 * Real.log t := hlog_eq
      _ ≤ 3 * (t - 1) := by linarith
      _ ≤ 2 * t ^ 2 := hpoly
      _ = 2 * (d : ℝ) ^ ((2 : ℝ) / 3) := by rw [ht2]
      _ ≤ 2 * subexpExponent d := by linarith

private lemma block_upper_tri_concat {d m : ℕ} {A : Type*}
    (M : A → Matrix (Fin d) (Fin d) ℝ)
    (blockOf : Fin d → Fin m)
    (hupper : ∀ (w : List A) (i j : Fin d), matrixWord M w i j ≠ 0 → blockOf i ≤ blockOf j)
    (wk : Fin m → List A)
    (hwk : ∀ k : Fin m, ∀ i j : Fin d, blockOf i = k → blockOf j = k → matrixWord M (wk k) i j = 0) :
    ∃ w : List A, w.length ≤ ∑ k : Fin m, (wk k).length ∧ matrixWord M w = 0 := by
  have hstep : ∀ t : ℕ, t ≤ m →
      ∃ w : List A,
        w.length = ∑ k : Fin m, (if (k : ℕ) < t then (wk k).length else 0) ∧
        ∀ i j : Fin d, (blockOf i : ℕ) < t → (blockOf j : ℕ) < t → matrixWord M w i j = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[], by simp, fun i _ hi => by omega⟩
    | succ t ih =>
      intro ht
      obtain ⟨w, hw_len, hw_zero⟩ := ih (Nat.le_of_succ_le ht)
      let kt : Fin m := ⟨t, ht⟩
      refine ⟨w ++ wk kt, ?_, ?_⟩
      · rw [List.length_append, hw_len]
        have hsplit : ∑ k : Fin m, (if (k : ℕ) < t + 1 then (wk k).length else 0) =
            (∑ k : Fin m, (if (k : ℕ) < t then (wk k).length else 0)) + (wk kt).length := by
          have hadd : ∀ k : Fin m,
              (if (k : ℕ) < t + 1 then (wk k).length else 0) =
              (if (k : ℕ) < t then (wk k).length else 0) +
                (if k = kt then (wk kt).length else 0) := by
            intro k
            by_cases hk : k = kt
            · subst hk; simp [kt]
            · have hk_val : (k : ℕ) ≠ t := fun h => hk (Fin.ext h)
              have hlt_iff : (k : ℕ) < t + 1 ↔ (k : ℕ) < t := by omega
              simp [hk, hlt_iff]
          simp_rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact hsplit.symm
      · intro i j hi hj
        rw [matrixWord_append, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        by_cases h1 : matrixWord M w i ℓ = 0
        · simp [h1]
        · by_cases h2 : matrixWord M (wk kt) ℓ j = 0
          · simp [h2]
          · have hle1 : blockOf i ≤ blockOf ℓ := hupper w i ℓ h1
            have hle2 : blockOf ℓ ≤ blockOf j := hupper (wk kt) ℓ j h2
            have hle2' : (blockOf ℓ : ℕ) ≤ (blockOf j : ℕ) := hle2
            have hj_lt : (blockOf j : ℕ) < t + 1 := hj
            by_cases hℓ_lt : (blockOf ℓ : ℕ) < t
            · have hi_lt : (blockOf i : ℕ) < t := lt_of_le_of_lt hle1 hℓ_lt
              exact absurd (hw_zero i ℓ hi_lt hℓ_lt) h1
            · have hℓ_ge : t ≤ (blockOf ℓ : ℕ) := Nat.le_of_not_lt hℓ_lt
              have hℓ_eq : blockOf ℓ = kt := Fin.ext (by dsimp [kt]; omega)
              have hj_eq : blockOf j = kt := Fin.ext (by dsimp [kt]; omega)
              exact absurd (hwk kt ℓ j hℓ_eq hj_eq) h2
  obtain ⟨w, hw_len, hw_zero⟩ := hstep m (le_refl m)
  refine ⟨w, le_of_eq ?_, ?_⟩
  · rw [hw_len]
    exact Finset.sum_congr rfl fun k _ => ite_eq_left k.isLt
  · ext i j
    exact hw_zero i j (blockOf i).isLt (blockOf j).isLt

/-- **Topological SCC condensation (`.tex:638-646`)**:
Any finite mortal nonnegative real matrix monoid `M` of dimension `d ≥ 1` reduces
to `m` (`1 ≤ m ≤ d`) finite mortal rational matrix monoids `Ts k` of dimensions
`1 ≤ ds k ≤ d` such that `shortestZeroLen M ≤ ∑ k, shortestZeroLen (Ts k)`. -/
theorem nonneg_mortal_reduces_to_rat_blocks {d : ℕ} (hd : 1 ≤ d) {A : Type*}
    (M : A → Matrix (Fin d) (Fin d) ℝ) (hnn : IsNonnegMatrix M) (hm : IsMortalMonoid M) :
    ∃ (m : ℕ) (ds : Fin m → ℕ) (Ts : ∀ k : Fin m, A → Matrix (Fin (ds k)) (Fin (ds k)) ℚ),
      1 ≤ m ∧ m ≤ d ∧
      (∀ k, 1 ≤ ds k ∧ ds k ≤ d) ∧
      (∀ k, IsMortalMonoid (Ts k)) ∧
      shortestZeroLen M ≤ ∑ k : Fin m, shortestZeroLen (Ts k) := by
  classical
  let sccRel : Fin d → Fin d → Prop := fun i j => nonnegReach M i j ∧ nonnegReach M j i
  have hscc_refl : ∀ i, sccRel i i := fun i => ⟨nonnegReach_refl M i, nonnegReach_refl M i⟩
  have hscc_symm : ∀ {i j}, sccRel i j → sccRel j i := fun h => ⟨h.2, h.1⟩
  have hscc_trans : ∀ {i j k}, sccRel i j → sccRel j k → sccRel i k :=
    fun hij hjk => ⟨nonnegReach_trans hnn hij.1 hjk.1, nonnegReach_trans hnn hjk.2 hij.2⟩
  let sccOf : Fin d → Finset (Fin d) := fun i => Finset.univ.filter (fun j => sccRel i j)
  have hi_mem_sccOf : ∀ i, i ∈ sccOf i := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hscc_refl i⟩
  have hsccOf_eq_iff : ∀ i j, sccOf i = sccOf j ↔ sccRel i j := by
    intro i j
    constructor
    · intro h
      have hj : j ∈ sccOf i := by rw [h]; exact hi_mem_sccOf j
      exact (Finset.mem_filter.mp hj).2
    · intro hij
      ext k
      simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hik => hscc_trans (hscc_symm hij) hik, fun hjk => hscc_trans hij hjk⟩
  let sccsFinset : Finset (Finset (Fin d)) := Finset.univ.image sccOf
  let outCount : Fin d → ℕ := fun i => (Finset.univ.filter (fun j => nonnegReach M i j)).card
  let key : Fin d → ℕ := fun i => d - outCount i
  let classKey : Finset (Fin d) → ℕ := fun C => if h : C.Nonempty then key h.choose else 0
  have hkey_const : ∀ {i j : Fin d}, sccRel i j → key i = key j := by
    intro i j hij
    have hset : Finset.univ.filter (fun k => nonnegReach M i k) =
        Finset.univ.filter (fun k => nonnegReach M j k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hik => nonnegReach_trans hnn hij.2 hik, fun hjk => nonnegReach_trans hnn hij.1 hjk⟩
    simp only [key, outCount, hset]
  have hclassKey_eq : ∀ {C : Finset (Fin d)} {i : Fin d},
      C ∈ sccsFinset → i ∈ C → classKey C = key i := by
    intro C i hC hi
    have hne : C.Nonempty := ⟨i, hi⟩
    simp only [classKey, dite_eq_left hne]
    rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
    have hr_choose : sccRel r hne.choose := (Finset.mem_filter.mp hne.choose_spec).2
    have hr_i : sccRel r i := (Finset.mem_filter.mp hi).2
    exact hkey_const (hscc_trans (hscc_symm hr_choose) hr_i)
  have hkey_lt : ∀ {i j : Fin d}, nonnegReach M i j → ¬ nonnegReach M j i → key i < key j := by
    intro i j hij hnji
    have hsub : Finset.univ.filter (fun k => nonnegReach M j k) ⊂
        Finset.univ.filter (fun k => nonnegReach M i k) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, nonnegReach_refl M i⟩, ?_⟩
        intro hi
        exact hnji (Finset.mem_filter.mp hi).2
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, nonnegReach_trans hnn hij hk.2⟩
    have hlt_out : outCount j < outCount i := Finset.card_lt_card hsub
    have hout_le : outCount i ≤ d := by
      calc
        outCount i ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
        _ = d := Fintype.card_fin d
    dsimp [key]
    omega
  let L : List (Finset (Fin d)) :=
    sccsFinset.toList.insertionSort (fun C₁ C₂ => classKey C₁ ≤ classKey C₂)
  have hL_perm : List.Perm L sccsFinset.toList := List.perm_insertionSort _ _
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr sccsFinset.nodup_toList
  have hL_sorted : L.Pairwise (fun C₁ C₂ => classKey C₁ ≤ classKey C₂) :=
    List.pairwise_insertionSort _ _
  have hL_mem : ∀ C, C ∈ L ↔ C ∈ sccsFinset := fun C =>
    hL_perm.mem_iff.trans Finset.mem_toList
  let m : ℕ := L.length
  have hm_pos : 1 ≤ m := by
    have hmem : sccOf ⟨0, hd⟩ ∈ L := (hL_mem _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact List.length_pos_of_mem hmem
  have hm_le : m ≤ d := by
    calc
      m = sccsFinset.toList.length := hL_perm.length_eq
      _ = sccsFinset.card := Finset.length_toList _
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := Fintype.card_fin d
  have hC_pos : ∀ k : Fin m, 1 ≤ (L[k]).card := by
    intro k
    have hk_mem : L[k] ∈ sccsFinset := (hL_mem _).mp (List.getElem_mem k.isLt)
    rcases Finset.mem_image.mp hk_mem with ⟨r, _, hr⟩
    exact Finset.Nonempty.card_pos ⟨r, by rw [← hr]; exact hi_mem_sccOf r⟩
  have hC_le : ∀ k : Fin m, (L[k]).card ≤ d := fun k => by
    calc
      (L[k]).card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
      _ = d := Fintype.card_fin d
  have hblock_ex : ∀ i : Fin d, ∃ k : Fin m, i ∈ L[k] := by
    intro i
    have hi_L : sccOf i ∈ L := (hL_mem _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨k, hk, hLk⟩ := List.mem_iff_getElem.mp hi_L
    refine ⟨⟨k, hk⟩, ?_⟩
    change i ∈ L[k]
    rw [hLk]
    exact hi_mem_sccOf i
  choose blockOf hblockOf using hblock_ex
  have hblockOf_iff : ∀ (i : Fin d) (k : Fin m), i ∈ L[k] ↔ blockOf i = k := by
    intro i k
    constructor
    · intro hik
      by_contra hne
      have hC_ne : L[blockOf i] ≠ L[k] := by
        intro heq
        exact hne (hL_nodup.get_inj_iff.mp heq)
      have h1 : L[blockOf i] ∈ sccsFinset := (hL_mem _).mp (List.getElem_mem _)
      have h2 : L[k] ∈ sccsFinset := (hL_mem _).mp (List.getElem_mem _)
      rcases Finset.mem_image.mp h1 with ⟨r₁, _, hr₁⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, _, hr₂⟩
      have hi_mem1 : i ∈ sccOf r₁ := by
        have := hblockOf i
        rwa [← hr₁] at this
      have hi_mem2 : i ∈ sccOf r₂ := by
        rwa [← hr₂] at hik
      have hi1 : sccRel r₁ i := (Finset.mem_filter.mp hi_mem1).2
      have hi2 : sccRel r₂ i := (Finset.mem_filter.mp hi_mem2).2
      have hEq : L[blockOf i] = L[k] := by
        rw [← hr₁, ← hr₂]
        exact (hsccOf_eq_iff r₁ r₂).mpr (hscc_trans hi1 (hscc_symm hi2))
      exact hC_ne hEq
    · rintro rfl
      exact hblockOf i
  have hupper_tri : ∀ (w : List A) (i j : Fin d),
      matrixWord M w i j ≠ 0 → blockOf i ≤ blockOf j := by
    intro w i j hne
    have hreach : nonnegReach M i j := ⟨w, lt_of_le_of_ne (nonneg_matrixWord hnn w i j) hne.symm⟩
    by_cases heq : blockOf i = blockOf j
    · exact heq.le
    · have hnot_scc : ¬ sccRel i j := by
        intro hscc
        apply heq
        refine ((hblockOf_iff j (blockOf i)).mp ?_).symm
        have hi_mem : L[blockOf i] ∈ sccsFinset := (hL_mem _).mp (List.getElem_mem _)
        rcases Finset.mem_image.mp hi_mem with ⟨r, _, hr⟩
        have hri_mem : i ∈ sccOf r := by
          have := hblockOf i
          rwa [← hr] at this
        have hri : sccRel r i := (Finset.mem_filter.mp hri_mem).2
        rw [← hr]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hscc_trans hri hscc⟩
      have hnji : ¬ nonnegReach M j i := fun h => hnot_scc ⟨hreach, h⟩
      have hlt_key : key i < key j := hkey_lt hreach hnji
      have h1 : classKey (L[blockOf i]) = key i :=
        hclassKey_eq ((hL_mem _).mp (List.getElem_mem _)) (hblockOf i)
      have h2 : classKey (L[blockOf j]) = key j :=
        hclassKey_eq ((hL_mem _).mp (List.getElem_mem _)) (hblockOf j)
      have hlt_ck : classKey (L[blockOf i]) < classKey (L[blockOf j]) := by
        rw [h1, h2]; exact hlt_key
      by_contra hnotle
      have hlt_idx : (blockOf j : ℕ) < (blockOf i : ℕ) := lt_of_not_ge hnotle
      have hpw : classKey (L[blockOf j]) ≤ classKey (L[blockOf i]) :=
        (List.pairwise_iff_getElem.mp hL_sorted)
          (blockOf j) (blockOf i) (blockOf j).isLt (blockOf i).isLt hlt_idx
      omega
  -- Construct each diagonal block `B k` on `C_k = L[k]`.
  let dBlock : Fin m → ℕ := fun k => (L[k]).card
  let emb : ∀ k : Fin m, Fin (dBlock k) ↪o Fin d := fun k => (L[k]).orderEmbOfFin rfl
  let B : ∀ k : Fin m, A → Matrix (Fin (dBlock k)) (Fin (dBlock k)) ℝ := fun k a =>
    Matrix.of fun p q => M a (emb k p) (emb k q)
  have hemb_mem : ∀ (k : Fin m) (p : Fin (dBlock k)), emb k p ∈ L[k] := fun k p =>
    Finset.orderEmbOfFin_mem (L[k]) rfl p
  have hemb_block : ∀ (k : Fin m) (p : Fin (dBlock k)), blockOf (emb k p) = k :=
    fun k p => (hblockOf_iff _ k).mp (hemb_mem k p)
  have hB_word : ∀ (k : Fin m) (w : List A) (p q : Fin (dBlock k)),
      matrixWord (B k) w p q = matrixWord M w (emb k p) (emb k q) := by
    intro k w
    induction w with
    | nil =>
      intro p q
      simp [Matrix.one_apply, (emb k).injective.eq_iff]
    | cons a ws ih =>
      intro p q
      rw [matrixWord_cons, matrixWord_cons, Matrix.mul_apply, Matrix.mul_apply]
      have hsum_filter : ∑ ℓ : Fin d, M a (emb k p) ℓ * matrixWord M ws ℓ (emb k q) =
          ∑ ℓ ∈ L[k], M a (emb k p) ℓ * matrixWord M ws ℓ (emb k q) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro ℓ _ hℓ_not
        by_cases ha0 : M a (emb k p) ℓ = 0
        · simp [ha0]
        · have ha_ne : matrixWord M [a] (emb k p) ℓ ≠ 0 := by simpa using ha0
          have h1 : k ≤ blockOf ℓ := by
            simpa [hemb_block k p] using hupper_tri [a] (emb k p) ℓ ha_ne
          by_cases hw0 : matrixWord M ws ℓ (emb k q) = 0
          · simp [hw0]
          · have h2 : blockOf ℓ ≤ k := by
              simpa [hemb_block k q] using hupper_tri ws ℓ (emb k q) hw0
            have hblk : blockOf ℓ = k := le_antisymm h2 h1
            exact absurd ((hblockOf_iff ℓ k).mpr hblk) hℓ_not
      rw [hsum_filter]
      have hbij : ∑ r : Fin (dBlock k), B k a p r * matrixWord (B k) ws r q =
          ∑ ℓ ∈ L[k], M a (emb k p) ℓ * matrixWord M ws ℓ (emb k q) := by
        refine Finset.sum_bij (fun r _ => emb k r) ?_ ?_ ?_ ?_
        · intro r _; exact hemb_mem k r
        · intro r₁ _ r₂ _ h; exact (emb k).injective h
        · intro ℓ hℓ
          have hrange : ℓ ∈ Set.range (emb k) := by
            rw [Finset.range_orderEmbOfFin]
            exact hℓ
          rcases hrange with ⟨r, rfl⟩
          exact ⟨r, Finset.mem_univ r, rfl⟩
        · intro r _
          simp [B, ih r q]
      exact hbij
  have hB_nonneg : ∀ k : Fin m, IsNonnegMatrix (B k) := fun k a p q => hnn a _ _
  have hB_mortal : ∀ k : Fin m, IsMortalMonoid (B k) := by
    intro k
    refine ⟨?_, ?_⟩
    · have hsub : Set.range (matrixWord (B k)) ⊆
          (fun X : Matrix (Fin d) (Fin d) ℝ => X.submatrix (emb k) (emb k)) ''
            Set.range (matrixWord M) := by
        rintro _ ⟨w, rfl⟩
        refine ⟨matrixWord M w, ⟨w, rfl⟩, ?_⟩
        ext p q
        exact (hB_word k w p q).symm
      exact (hm.1.image _).subset hsub
    · obtain ⟨w, hw⟩ := hm.2
      refine ⟨w, ?_⟩
      ext p q
      rw [hB_word k w p q, hw]
      simp
  have hB_scc : ∀ k : Fin m, IsStronglyConnectedNonneg (B k) := by
    intro k p q
    have hk_mem : L[k] ∈ sccsFinset := (hL_mem _).mp (List.getElem_mem k.isLt)
    rcases Finset.mem_image.mp hk_mem with ⟨r, _, hr⟩
    have hp_mem : emb k p ∈ sccOf r := by
      have := hemb_mem k p
      rwa [← hr] at this
    have hq_mem : emb k q ∈ sccOf r := by
      have := hemb_mem k q
      rwa [← hr] at this
    have hp_r : sccRel r (emb k p) := (Finset.mem_filter.mp hp_mem).2
    have hq_r : sccRel r (emb k q) := (Finset.mem_filter.mp hq_mem).2
    obtain ⟨w, hw⟩ := (hscc_trans (hscc_symm hp_r) hq_r).1
    exact ⟨w, by rwa [hB_word k w p q]⟩
  have hrat_blocks : ∀ k : Fin m, ∃ (d' : ℕ) (T : A → Matrix (Fin d') (Fin d') ℚ),
      1 ≤ d' ∧ d' ≤ d ∧ IsMortalMonoid T ∧ shortestZeroLen (B k) = shortestZeroLen T := by
    intro k
    obtain ⟨d', T, hd'1, hd'k, hTm, _, hTlen⟩ :=
      stronglyConnected_nonneg_rational_reduction (hC_pos k) (B k)
        (hB_nonneg k) (hB_mortal k) (hB_scc k)
    exact ⟨d', T, hd'1, hd'k.trans (hC_le k), hTm, hTlen⟩
  choose ds Ts hds1 hdsd hTsMortal hTsLen using hrat_blocks
  -- Assemble zero word for `M` by concatenating block killers in increasing block order.
  have hkiller : ∀ k : Fin m, ∃ w : List A,
      w.length = shortestZeroLen (B k) ∧
      ∀ i j : Fin d, blockOf i = k → blockOf j = k → matrixWord M w i j = 0 := by
    intro k
    obtain ⟨w, hw_len, hw_zero⟩ := exists_zero_word_of_mortal (hB_mortal k)
    refine ⟨w, hw_len, fun i j hi hj => ?_⟩
    have hi_mem : i ∈ Set.range (emb k) := by
      rw [Finset.range_orderEmbOfFin]
      exact (hblockOf_iff i k).mpr hi
    have hj_mem : j ∈ Set.range (emb k) := by
      rw [Finset.range_orderEmbOfFin]
      exact (hblockOf_iff j k).mpr hj
    rcases hi_mem with ⟨p, rfl⟩
    rcases hj_mem with ⟨q, rfl⟩
    rw [← hB_word k w p q, hw_zero]
    simp
  choose wk hwk_len hwk_zero using hkiller
  obtain ⟨w_full, hw_full_len, hw_full_zero⟩ :=
    block_upper_tri_concat M blockOf hupper_tri wk hwk_zero
  have hlen_le : shortestZeroLen M ≤ ∑ k : Fin m, shortestZeroLen (Ts k) := by
    calc
      shortestZeroLen M ≤ w_full.length := shortestZeroLen_le_of_eq_zero hw_full_zero
      _ ≤ ∑ k : Fin m, (wk k).length := hw_full_len
      _ = ∑ k : Fin m, shortestZeroLen (B k) := Finset.sum_congr rfl fun k _ => hwk_len k
      _ = ∑ k : Fin m, shortestZeroLen (Ts k) := Finset.sum_congr rfl fun k _ => hTsLen k
  exact ⟨m, ds, Ts, hm_pos, hm_le, fun k => ⟨hds1 k, hdsd k⟩, hTsMortal, hlen_le⟩

/-- **Final reduction of Corollary 2 (`cor:nonnegative`) to Theorem 1 (`thm:main` / `theorem_main_rat`)**. -/
theorem corollary_nonnegative_of_rat_bound.{u}
    (hrat : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * subexpExponent d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℝ),
      IsNonnegMatrix M → IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * subexpExponent d := by
  obtain ⟨C, hCpos, hC⟩ := hrat
  refine ⟨C + 2, by linarith, ?_⟩
  intro d hd A M hnn hm
  obtain ⟨m, ds, Ts, hm1, hmd, hds_bd, hTsMortal, hlen⟩ :=
    nonneg_mortal_reduces_to_rat_blocks hd M hnn hm
  have hblock_exp : ∀ k : Fin m,
      1 + (shortestZeroLen (Ts k) : ℝ) ≤ Real.exp (C * subexpExponent d) := by
    intro k
    have hlog : Real.log (1 + (shortestZeroLen (Ts k) : ℝ)) ≤ C * subexpExponent d := by
      calc
        Real.log (1 + (shortestZeroLen (Ts k) : ℝ)) ≤ C * subexpExponent (ds k) :=
          hC (hds_bd k).1 (Ts k) (hTsMortal k)
        _ ≤ C * subexpExponent d :=
          mul_le_mul_of_nonneg_left (nonneg_subexpExponent_mono (hds_bd k).1 (hds_bd k).2) hCpos.le
    have hpos : 0 < 1 + (shortestZeroLen (Ts k) : ℝ) := by positivity
    calc
      1 + (shortestZeroLen (Ts k) : ℝ) = Real.exp (Real.log (1 + (shortestZeroLen (Ts k) : ℝ))) :=
        (Real.exp_log hpos).symm
      _ ≤ Real.exp (C * subexpExponent d) := Real.exp_le_exp.mpr hlog
  have hsum_le : 1 + (shortestZeroLen M : ℝ) ≤ (d : ℝ) * Real.exp (C * subexpExponent d) := by
    have hlen_r : (shortestZeroLen M : ℝ) ≤ ∑ k : Fin m, (shortestZeroLen (Ts k) : ℝ) := by
      exact_mod_cast hlen
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmd_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    calc
      1 + (shortestZeroLen M : ℝ) ≤ (m : ℝ) + ∑ k : Fin m, (shortestZeroLen (Ts k) : ℝ) := by
        linarith
      _ = ∑ k : Fin m, (1 + (shortestZeroLen (Ts k) : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _k : Fin m, Real.exp (C * subexpExponent d) :=
        Finset.sum_le_sum fun k _ => hblock_exp k
      _ = (m : ℝ) * Real.exp (C * subexpExponent d) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * Real.exp (C * subexpExponent d) :=
        mul_le_mul_of_nonneg_right hmd_r (Real.exp_pos _).le
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hlog_final : Real.log (1 + (shortestZeroLen M : ℝ)) ≤
      Real.log (d : ℝ) + C * subexpExponent d := by
    calc
      Real.log (1 + (shortestZeroLen M : ℝ))
          ≤ Real.log ((d : ℝ) * Real.exp (C * subexpExponent d)) :=
        Real.log_le_log (by positivity) hsum_le
      _ = Real.log (d : ℝ) + Real.log (Real.exp (C * subexpExponent d)) :=
        Real.log_mul hd_pos.ne' (Real.exp_ne_zero _)
      _ = Real.log (d : ℝ) + C * subexpExponent d := by rw [Real.log_exp]
  have hlogd : Real.log (d : ℝ) ≤ 2 * subexpExponent d :=
    real_log_le_two_mul_subexpExponent hd
  linarith

end SCCReduction

end RystsovSubexponentialMortality

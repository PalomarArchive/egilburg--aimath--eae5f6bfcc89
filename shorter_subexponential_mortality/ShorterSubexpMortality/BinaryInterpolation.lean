module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Binary Polynomial Interpolation (`lem:interpolation`)

Formalizes Lemma 10 (`lem:interpolation`) of *Shorter subexponential zero words for finite
rational matrix monoids*:

On any nonempty set `S ⊆ (Fin m → ZMod 2)` of cardinality `A`, every function `S → ZMod 2`
agrees on `S` with a squarefree multilinear polynomial of degree at most `Nat.log 2 A`
(i.e. `⌊log₂ A⌋`).

Also provides the elementary combinatorial bound on the number of squarefree monomials of
degree at most `b` in `N` variables (`≤ (N + 1) ^ b`) and the orbit span stabilization
lemma over an arbitrary field `K` (Section 2).
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators

section SpanStabilization

/-- **Orbit span stabilization (Section 2)**:
Let `T : A → Module.End K V` be linear operators on an `n`-dimensional vector space `V`
over a field `K`. For any `v₀ : V`, the span of `{T(w) v₀ | w.length ≤ n}` contains
`T(w) v₀` for every word `w : List A`. If `v₀ ≠ 0`, length `n - 1` already suffices. -/
theorem orbit_span_stabilizes {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : A → Module.End K V) (v₀ : V) :
    ∀ w : List A,
      (w.map T).prod v₀ ∈ Submodule.span K
        {v : V | ∃ u : List A, u.length ≤ Module.finrank K V ∧ (u.map T).prod v₀ = v} := by
  let S : ℕ → Submodule K V := fun k =>
    Submodule.span K {v : V | ∃ u : List A, u.length ≤ k ∧ (u.map T).prod v₀ = v}
  have hmono : ∀ k, S k ≤ S (k + 1) := fun k =>
    Submodule.span_mono fun _ ⟨u, hu, h⟩ => ⟨u, Nat.le_succ_of_le hu, h⟩
  have hstep : ∀ k, S k = S (k + 1) → ∀ a : A, ∀ x ∈ S k, T a x ∈ S k := by
    intro k heq a x hx
    rw [heq]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨u, hu, rfl⟩
      apply Submodule.subset_span
      exact ⟨a :: u, Nat.succ_le_succ hu, by simp⟩
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ c ihy
  have hinv : ∀ k, S k = S (k + 1) → ∀ w : List A, (w.map T).prod v₀ ∈ S k := by
    intro k heq w
    induction w with
    | nil =>
      apply Submodule.subset_span
      exact ⟨[], Nat.zero_le k, by simp⟩
    | cons a w ih =>
      simpa using hstep k heq a _ ih
  -- Since `finrank (S k) ≤ finrank K V`, the chain `S 0 ≤ S 1 ≤ ... ≤ S n` cannot be
  -- strictly increasing at every step, unless `S 0 = ⊥` (i.e. `v₀ = 0`).
  by_cases hv : v₀ = 0
  · intro w
    have : (w.map T).prod v₀ = 0 := by rw [hv, map_zero]
    rw [this]; exact Submodule.zero_mem _
  · -- `finrank (S 0) ≥ 1`, so among `0, ..., n - 1` there is some `k < n` with `S k = S (k+1)`
    -- (or `n = 0`, impossible since `v₀ ≠ 0`).
    have h0_pos : 1 ≤ Module.finrank K (S 0) := by
      have hv_mem : v₀ ∈ S 0 := Submodule.subset_span ⟨[], le_rfl, by simp⟩
      have hne : S 0 ≠ ⊥ := fun h => hv (by simpa [h] using hv_mem)
      exact Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.mp h))
    have hge : ∀ k, (∀ j < k, S j ≠ S (j + 1)) → k + 1 ≤ Module.finrank K (S k) := by
      intro k
      induction k with
      | zero => intro _; exact h0_pos
      | succ k ih =>
        intro hstrict
        have hlt : S k < S (k + 1) := lt_of_le_of_ne (hmono k) (hstrict k (Nat.lt_succ_self k))
        have hfin : Module.finrank K (S k) < Module.finrank K (S (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
        omega
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨w, hw⟩
    have hstrict : ∀ j < Module.finrank K V, S j ≠ S (j + 1) := by
      intro j hj heq
      have hmem : (w.map T).prod v₀ ∈ S j := hinv j heq w
      have hle : S j ≤ S (Module.finrank K V) := by
        clear hw hmem heq
        exact Submodule.span_mono fun _ ⟨u, hu, h⟩ => ⟨u, hu.trans hj.le, h⟩
      exact hw (hle hmem)
    have hbig := hge (Module.finrank K V) hstrict
    have hle := Submodule.finrank_le (S (Module.finrank K V))
    omega

/-- Sharper form when `v₀ ≠ 0`: words of length at most `finrank K V - 1` already span
the orbit (matching Section 2 of the manuscript). -/
theorem orbit_span_stabilizes_pred {K V A : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : A → Module.End K V) {v₀ : V} (hv : v₀ ≠ 0) :
    ∀ w : List A,
      (w.map T).prod v₀ ∈ Submodule.span K
        {v : V | ∃ u : List A, u.length ≤ Module.finrank K V - 1 ∧ (u.map T).prod v₀ = v} := by
  let n := Module.finrank K V
  have hn_pos : 1 ≤ n := by
    by_contra h
    have h0 : Module.finrank K V = 0 := by omega
    have htop : (⊤ : Submodule K V) = ⊥ := by
      rw [← Submodule.finrank_eq_zero, finrank_top]
      exact h0
    have : v₀ ∈ (⊥ : Submodule K V) := htop ▸ Submodule.mem_top
    exact hv (by simpa using this)
  let S : ℕ → Submodule K V := fun k =>
    Submodule.span K {v : V | ∃ u : List A, u.length ≤ k ∧ (u.map T).prod v₀ = v}
  have hmono : ∀ k, S k ≤ S (k + 1) := fun k =>
    Submodule.span_mono fun _ ⟨u, hu, h⟩ => ⟨u, Nat.le_succ_of_le hu, h⟩
  have hstep : ∀ k, S k = S (k + 1) → ∀ a : A, ∀ x ∈ S k, T a x ∈ S k := by
    intro k heq a x hx
    rw [heq]
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨u, hu, rfl⟩
      apply Submodule.subset_span
      exact ⟨a :: u, Nat.succ_le_succ hu, by simp⟩
    | zero => simp
    | add y z _ _ ihy ihz => rw [map_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ihy => rw [map_smul]; exact Submodule.smul_mem _ c ihy
  have hinv : ∀ k, S k = S (k + 1) → ∀ w : List A, (w.map T).prod v₀ ∈ S k := by
    intro k heq w
    induction w with
    | nil => exact Submodule.subset_span ⟨[], Nat.zero_le k, by simp⟩
    | cons a w ih => simpa using hstep k heq a _ ih
  have h0_pos : 1 ≤ Module.finrank K (S 0) := by
    have hv_mem : v₀ ∈ S 0 := Submodule.subset_span ⟨[], le_rfl, by simp⟩
    have hne : S 0 ≠ ⊥ := fun h => hv (by simpa [h] using hv_mem)
    exact Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.mp h))
  have hge : ∀ k, (∀ j < k, S j ≠ S (j + 1)) → k + 1 ≤ Module.finrank K (S k) := by
    intro k
    induction k with
    | zero => intro _; exact h0_pos
    | succ k ih =>
      intro hstrict
      have hlt : S k < S (k + 1) := lt_of_le_of_ne (hmono k) (hstrict k (Nat.lt_succ_self k))
      have hfin : Module.finrank K (S k) < Module.finrank K (S (k + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have := ih (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
      omega
  intro w
  by_cases hex : ∃ j ≤ n - 1, S j = S (j + 1)
  · rcases hex with ⟨j, hj, heq⟩
    have hmem : (w.map T).prod v₀ ∈ S j := hinv j heq w
    have hle : S j ≤ S (n - 1) :=
      Submodule.span_mono fun _ ⟨u, hu, h⟩ => ⟨u, hu.trans hj, h⟩
    exact hle hmem
  · push Not at hex
    have hstrict : ∀ j < n - 1, S j ≠ S (j + 1) := fun j hj => hex j hj.le
    have hbig : n ≤ Module.finrank K (S (n - 1)) := by
      have := hge (n - 1) hstrict
      omega
    have htop : S (n - 1) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hbig)
    change (w.map T).prod v₀ ∈ S (n - 1)
    rw [htop]
    exact Submodule.mem_top

end SpanStabilization

section BinaryInterpolation

variable {m : ℕ}

/-- Evaluation of the squarefree monomial `∏ i ∈ I, x i` on `x : Fin m → ZMod 2`. -/
def sqfreeEval (I : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod 2 :=
  ∏ i ∈ I, x i

@[simp]
lemma sqfreeEval_empty (x : Fin m → ZMod 2) : sqfreeEval (∅ : Finset (Fin m)) x = 1 := by
  simp [sqfreeEval]

lemma sqfreeEval_mul (I J : Finset (Fin m)) (x : Fin m → ZMod 2) :
    sqfreeEval I x * sqfreeEval J x = sqfreeEval (I ∪ J) x := by
  unfold sqfreeEval
  rw [← Finset.prod_union_inter]
  have hsq : ∀ z : ZMod 2, z * z = z := by decide
  have hinter : (∏ i ∈ I ∪ J, x i) * (∏ i ∈ I ∩ J, x i) = ∏ i ∈ I ∪ J, x i := by
    have hsplit : I ∪ J = (I ∩ J) ∪ ((I ∪ J) \ (I ∩ J)) := by
      ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (I ∩ J) ((I ∪ J) \ (I ∩ J)) := Finset.disjoint_sdiff
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    conv_rhs => rw [hsplit, Finset.prod_union hdisj]
    rw [mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hsq (x i)
  exact hinter

/-- Graded colexicographic strict order on `Finset (Fin m)`:
`A ≺ B` iff `A.card < B.card`, or `A.card = B.card` and the largest element of `A ∆ B`
belongs to `B`. -/
def grColex (A B : Finset (Fin m)) : Prop :=
  A.card < B.card ∨
    (A.card = B.card ∧ ∃ h : (symmDiff A B).Nonempty, (symmDiff A B).max' h ∈ B)

lemma grColex_irrefl (A : Finset (Fin m)) : ¬ grColex A A := by
  rintro (h | ⟨_, hne, _⟩)
  · exact lt_irrefl _ h
  · simp at hne

lemma grColex_trans {A B C : Finset (Fin m)} (hAB : grColex A B) (hBC : grColex B C) :
    grColex A C := by
  rcases hAB with h1 | ⟨hc1, hne1, hm1⟩
  · rcases hBC with h2 | ⟨hc2, _, _⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (hc2 ▸ h1)
  · rcases hBC with h2 | ⟨hc2, hne2, hm2⟩
    · exact Or.inl (hc1.symm ▸ h2)
    · right
      refine ⟨hc1.trans hc2, ?_⟩
      let x := (symmDiff A B).max' hne1
      let y := (symmDiff B C).max' hne2
      have hx_mem : x ∈ symmDiff A B := Finset.max'_mem _ hne1
      have hy_mem : y ∈ symmDiff B C := Finset.max'_mem _ hne2
      have hxB : x ∈ B := hm1
      have hyC : y ∈ C := hm2
      have hxA : x ∉ A := by
        rw [Finset.mem_symmDiff] at hx_mem
        rcases hx_mem with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd hxB h
        · exact h
      have hyB : y ∉ B := by
        rw [Finset.mem_symmDiff] at hy_mem
        rcases hy_mem with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd hyC h
        · exact h
      have hxy : x ≠ y := fun h => hyB (h ▸ hxB)
      have hmax_mem : max x y ∈ symmDiff A C ∧ max x y ∈ C := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · rw [max_eq_right hlt.le]
          have hy_not_AB : y ∉ symmDiff A B := fun h =>
            not_lt_of_ge (Finset.le_max' _ y h) hlt
          have hyA : y ∉ A := by
            intro h
            exact hy_not_AB (Finset.mem_symmDiff.mpr (Or.inl ⟨h, hyB⟩))
          exact ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨hyC, hyA⟩), hyC⟩
        · rw [max_eq_left hgt.le]
          have hx_not_BC : x ∉ symmDiff B C := fun h =>
            not_lt_of_ge (Finset.le_max' _ x h) hgt
          have hxC : x ∈ C := by
            by_contra h
            exact hx_not_BC (Finset.mem_symmDiff.mpr (Or.inl ⟨hxB, h⟩))
          exact ⟨Finset.mem_symmDiff.mpr (Or.inr ⟨hxC, hxA⟩), hxC⟩
      have hne3 : (symmDiff A C).Nonempty := ⟨max x y, hmax_mem.1⟩
      refine ⟨hne3, ?_⟩
      have hle_max : ∀ z ∈ symmDiff A C, z ≤ max x y := by
        intro z hz
        have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
          intro a ha
          simp only [Finset.mem_union, Finset.mem_symmDiff] at ha ⊢
          by_cases haB : a ∈ B <;> tauto
        rcases Finset.mem_union.mp (hsub hz) with hz1 | hz2
        · exact (Finset.le_max' _ z hz1).trans (le_max_left x y)
        · exact (Finset.le_max' _ z hz2).trans (le_max_right x y)
      have heq_max : (symmDiff A C).max' hne3 = max x y :=
        le_antisymm (Finset.max'_le _ _ _ hle_max) (Finset.le_max' _ _ hmax_mem.1)
      rw [heq_max]
      exact hmax_mem.2

lemma grColex_union_of_disjoint {K J D : Finset (Fin m)} (hKJ : grColex K J)
    (hJD : Disjoint J D) : grColex (K ∪ D) (J ∪ D) := by
  by_cases hKD : Disjoint K D
  · have hsd : symmDiff (K ∪ D) (J ∪ D) = symmDiff K J := by
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_union]
      have h1 : ¬ (a ∈ K ∧ a ∈ D) := fun ⟨hK, hD⟩ => Finset.disjoint_left.mp hKD hK hD
      have h2 : ¬ (a ∈ J ∧ a ∈ D) := fun ⟨hJ, hD⟩ => Finset.disjoint_left.mp hJD hJ hD
      tauto
    rcases hKJ with hlt | ⟨heq, hne, hm⟩
    · left
      rw [Finset.card_union_of_disjoint hKD, Finset.card_union_of_disjoint hJD]
      omega
    · right
      refine ⟨by rw [Finset.card_union_of_disjoint hKD, Finset.card_union_of_disjoint hJD, heq], ?_⟩
      refine ⟨hsd.symm ▸ hne, ?_⟩
      simp only [hsd, Finset.mem_union]
      exact Or.inl hm
  · left
    have hK_le_J : K.card ≤ J.card := by
      rcases hKJ with hlt | ⟨heq, _, _⟩ <;> omega
    have hne : (K ∩ D).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hKD
    have hpos : 0 < (K ∩ D).card := Finset.card_pos.mpr hne
    have hu := Finset.card_union_add_card_inter K D
    rw [Finset.card_union_of_disjoint hJD]
    omega

lemma sqfreeEval_indicator (s : Fin m → ZMod 2) :
    ∃ c : Finset (Fin m) → ZMod 2, ∀ x : Fin m → ZMod 2,
      (∑ I : Finset (Fin m), c I * sqfreeEval I x) = if x = s then 1 else 0 := by
  refine ⟨fun I => ∏ i ∈ Finset.univ \ I, (1 + s i), fun x => ?_⟩
  have hprod : (∏ i : Fin m, (x i + (1 + s i))) =
      ∑ I : Finset (Fin m), (∏ i ∈ Finset.univ \ I, (1 + s i)) * sqfreeEval I x := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_comm]; rfl
  rw [← hprod]
  have hdiag : ∀ z : ZMod 2, z + (1 + z) = 1 := by decide
  have hoff : ∀ a b : ZMod 2, a ≠ b → a + (1 + b) = 0 := by decide
  by_cases hxs : x = s
  · rw [ite_eq_left hxs, hxs]
    exact Finset.prod_eq_one fun i _ => hdiag (s i)
  · rw [ite_eq_right hxs]
    have hex : ∃ i : Fin m, x i ≠ s i := by
      by_contra h; push Not at h; exact hxs (funext h)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hoff (x i) (s i) hi)

/-- **Lemma 10 (`lem:interpolation`)**:
On any nonempty finite set `S ⊆ (Fin m → ZMod 2)` of cardinality `A`, every function
`f : S → ZMod 2` agrees on `S` with a linear combination of squarefree monomials of
degree at most `Nat.log 2 A`. -/
theorem binary_interpolation (S : Finset (Fin m → ZMod 2))
    (f : S → ZMod 2) :
    ∃ c : Finset (Fin m) → ZMod 2,
      (∀ I, c I ≠ 0 → I.card ≤ Nat.log 2 S.card) ∧
      ∀ x : S, (∑ I : Finset (Fin m), c I * sqfreeEval I x.1) = f x := by
  classical
  -- Restrict monomial evaluation to `S`.
  let ev : Finset (Fin m) → (S → ZMod 2) := fun I x => sqfreeEval I x.1
  let prev (I : Finset (Fin m)) : Submodule (ZMod 2) (S → ZMod 2) :=
    Submodule.span (ZMod 2) (ev '' {J : Finset (Fin m) | grColex J I})
  let Kept : Finset (Finset (Fin m)) := Finset.univ.filter fun I => ev I ∉ prev I
  -- 1. Every `ev I` lies in `span (ev '' Kept)` by well-founded induction on `grColex`.
  have : IsTrans (Finset (Fin m)) (grColex (m := m)) := ⟨fun _ _ _ => grColex_trans⟩
  have : Std.Irrefl (grColex (m := m)) := ⟨grColex_irrefl⟩
  have hwf : WellFounded (grColex (m := m)) :=
    Finite.wellFounded_of_trans_of_irrefl grColex
  have hspan_ev : ∀ I : Finset (Fin m),
      ev I ∈ Submodule.span (ZMod 2) (ev '' (Kept : Set (Finset (Fin m)))) := by
    intro I
    induction I using hwf.induction with
    | h I ih =>
      by_cases hI : ev I ∈ prev I
      · have hle : prev I ≤ Submodule.span (ZMod 2) (ev '' (Kept : Set (Finset (Fin m)))) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨J, hJ, rfl⟩
          exact ih J hJ
        exact hle hI
      · apply Submodule.subset_span
        exact ⟨I, by simp [Kept, hI], rfl⟩
  -- 2. `Kept` is linearly independent over `ZMod 2`.
  have hlin : LinearIndependent (ZMod 2) (fun I : Kept => ev I.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    let supp : Finset (Finset (Fin m)) :=
      (Finset.univ.filter fun I : Kept => g I ≠ 0).image Subtype.val
    have hsupp_ne : supp.Nonempty := by
      rcases hne with ⟨I, hI⟩
      exact ⟨I.1, Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩⟩
    -- Pick a `grColex`-maximal element of `supp`.
    have hmax_ex : ∃ M ∈ supp, ∀ J ∈ supp, ¬ grColex M J := by
      have htot : ∀ A B : Finset (Fin m), A ≠ B → grColex A B ∨ grColex B A := by
        intro A B hAB
        by_cases hc : A.card = B.card
        · have hne : (symmDiff A B).Nonempty := by
            rw [← Finset.ne_empty_iff_nonempty, ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
            exact hAB
          have hm := Finset.max'_mem (symmDiff A B) hne
          rw [Finset.mem_symmDiff] at hm
          rcases hm with ⟨hA, _⟩ | ⟨hB, _⟩
          · right; exact Or.inr ⟨hc.symm, by rw [symmDiff_comm]; exact hne,
              by simpa [symmDiff_comm] using hA⟩
          · left; exact Or.inr ⟨hc, hne, hB⟩
        · rcases lt_or_gt_of_ne hc with hlt | hgt
          · exact Or.inl (Or.inl hlt)
          · exact Or.inr (Or.inl hgt)
      revert hsupp_ne
      induction supp using Finset.induction_on with
      | empty => intro h; simp at h
      | insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · rcases ih hs with ⟨b, hb, hmax⟩
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          rcases htot a b hab with hlt | hgt
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun J hJ => ?_⟩
            rcases Finset.mem_insert.mp hJ with rfl | hJs
            · exact fun h => grColex_irrefl b (grColex_trans h hlt)
            · exact hmax J hJs
          · refine ⟨a, Finset.mem_insert_self a s, fun J hJ => ?_⟩
            rcases Finset.mem_insert.mp hJ with rfl | hJs
            · exact grColex_irrefl J
            · intro h
              have hba : grColex b J := grColex_trans hgt h
              exact hmax J hJs hba
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          refine ⟨a, Finset.mem_insert_self a s, fun J hJ => ?_⟩
          simp only [hs, Finset.mem_insert, Finset.notMem_empty, or_false] at hJ
          rw [hJ]
          exact grColex_irrefl a
    rcases hmax_ex with ⟨M, hMsupp, hMmax⟩
    rcases Finset.mem_image.mp hMsupp with ⟨M', hM'f, rfl⟩
    have hgM : g M' ≠ 0 := (Finset.mem_filter.mp hM'f).2
    have hgM1 : g M' = 1 := by
      have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact h2 _ hgM
    have hevM : ev M'.1 ∈ prev M'.1 := by
      have hsum : ev M'.1 = ∑ I ∈ Finset.univ.erase M', g I • ev I.1 := by
        have h1 : g M' • ev M'.1 + ∑ I ∈ Finset.univ.erase M', g I • ev I.1 = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun I : Kept => g I • ev I.1) (Finset.mem_univ M')]
          exact hg
        rw [hgM1, one_smul] at h1
        ext x
        have hx := congrFun h1 x
        simp only [Pi.add_apply, Pi.zero_apply] at hx
        have hchar : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hchar _ _ hx
      rw [hsum]
      apply Submodule.sum_mem
      intro I hI
      by_cases hgI : g I = 0
      · simp [hgI]
      · apply Submodule.smul_mem
        apply Submodule.subset_span
        have hI_supp : I.1 ∈ supp :=
          Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgI⟩, rfl⟩
        have hne_val : I.1 ≠ M'.1 := fun h => (Finset.mem_erase.mp hI).1 (Subtype.ext h)
        have hlt : grColex I.1 M'.1 := by
          have hnot := hMmax I.1 hI_supp
          by_cases hc : I.1.card = M'.1.card
          · have hne_sd : (symmDiff I.1 M'.1).Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty, ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
              exact hne_val
            have hm := Finset.max'_mem (symmDiff I.1 M'.1) hne_sd
            rw [Finset.mem_symmDiff] at hm
            rcases hm with ⟨hI1, _⟩ | ⟨hM1, _⟩
            · exfalso
              exact hnot (Or.inr ⟨hc.symm, by rw [symmDiff_comm]; exact hne_sd,
                by simpa [symmDiff_comm] using hI1⟩)
            · exact Or.inr ⟨hc, hne_sd, hM1⟩
          · rcases lt_or_gt_of_ne hc with hlt | hgt
            · exact Or.inl hlt
            · exact absurd (Or.inl hgt) hnot
        exact ⟨I.1, hlt, rfl⟩
    exact (Finset.mem_filter.mp M'.2).2 hevM
  -- 3. `Kept.card ≤ S.card`.
  have hKept_card : Kept.card ≤ S.card := by
    have h1 : Fintype.card Kept ≤ Module.finrank (ZMod 2) (S → ZMod 2) := by
      rw [← finrank_span_eq_card hlin]
      exact Submodule.finrank_le _
    simpa [Fintype.card_coe] using h1
  -- 4. Downward closure: `I ∈ Kept → J ⊆ I → J ∈ Kept`.
  have hdown : ∀ I ∈ Kept, ∀ J ⊆ I, J ∈ Kept := by
    intro I hI J hJI
    by_contra hJ
    have hJ_prev : ev J ∈ prev J := by
      simpa [Kept] using hJ
    -- Write `ev J` as a `ZMod 2`-linear combination of `ev K` with `grColex K J`.
    have hI_prev : ev I ∈ prev I := by
      have hIJ : J ∪ (I \ J) = I := Finset.union_sdiff_of_subset hJI
      have hdisj : Disjoint J (I \ J) := Finset.disjoint_sdiff
      have hmul : ∀ g : S → ZMod 2, g ∈ prev J →
          (fun x => g x * ev (I \ J) x) ∈ prev I := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨K, hKJ, rfl⟩
          have heq : (fun x => ev K x * ev (I \ J) x) = ev (K ∪ (I \ J)) := by
            funext x; exact sqfreeEval_mul K (I \ J) x.1
          rw [heq]
          apply Submodule.subset_span
          refine ⟨K ∪ (I \ J), ?_, rfl⟩
          have := grColex_union_of_disjoint hKJ hdisj
          rwa [hIJ] at this
        | zero =>
          have : (fun x : S => (0 : S → ZMod 2) x * ev (I \ J) x) = 0 := by funext x; simp
          rw [this]; exact Submodule.zero_mem _
        | add y z _ _ ihy ihz =>
          have : (fun x : S => (y + z) x * ev (I \ J) x) =
              (fun x => y x * ev (I \ J) x) + (fun x => z x * ev (I \ J) x) := by
            funext x; simp [add_mul]
          rw [this]; exact Submodule.add_mem _ ihy ihz
        | smul a y _ ihy =>
          have : (fun x : S => (a • y) x * ev (I \ J) x) =
              a • (fun x => y x * ev (I \ J) x) := by
            funext x; simp [mul_assoc]
          rw [this]; exact Submodule.smul_mem _ a ihy
      have hprod_eq : (fun x : S => ev J x * ev (I \ J) x) = ev I := by
        funext x; conv_rhs => rw [← hIJ]
        exact sqfreeEval_mul J (I \ J) x.1
      rw [← hprod_eq]
      exact hmul (ev J) hJ_prev
    exact (Finset.mem_filter.mp hI).2 hI_prev
  -- 5. Every `I ∈ Kept` has `I.card ≤ Nat.log 2 S.card`.
  have hdeg : ∀ I ∈ Kept, I.card ≤ Nat.log 2 S.card := by
    intro I hI
    have hpow : 2 ^ I.card ≤ S.card := by
      have hsub : I.powerset ⊆ Kept := fun J hJ => hdown I hI J (Finset.mem_powerset.mp hJ)
      calc
        2 ^ I.card = I.powerset.card := (Finset.card_powerset I).symm
        _ ≤ Kept.card := Finset.card_le_card hsub
        _ ≤ S.card := hKept_card
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  -- 6. Every `f : S → ZMod 2` lies in `span (ev '' Kept)` via point indicators.
  have hf_mem : f ∈ Submodule.span (ZMod 2) (ev '' (Kept : Set (Finset (Fin m)))) := by
    have hdecomp : f = ∑ s : S, f s • (fun x : S => if x.1 = s.1 then (1 : ZMod 2) else 0) := by
      funext x
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro s _ hs
        simp [hs.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hdecomp]
    apply Submodule.sum_mem
    intro s _
    apply Submodule.smul_mem
    obtain ⟨c, hc⟩ := sqfreeEval_indicator s.1
    have hind : (fun x : S => if x.1 = s.1 then (1 : ZMod 2) else 0) =
        ∑ I : Finset (Fin m), c I • ev I := by
      funext x
      rw [Finset.sum_apply, ← hc x.1]
      rfl
    rw [hind]
    exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (hspan_ev I)
  -- Extract coefficients supported on `Kept`.
  have hf_span : f ∈ Submodule.span (ZMod 2) (Set.range fun I : Kept => ev I.1) := by
    have : Set.range (fun I : Kept => ev I.1) = ev '' (Kept : Set (Finset (Fin m))) := by
      ext y; simp
    rw [this]; exact hf_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hf_span
  rcases hf_span with ⟨c', hc'⟩
  refine ⟨fun I => if hI : I ∈ Kept then c' ⟨I, hI⟩ else 0, ?_, ?_⟩
  · intro I hne
    by_cases hI : I ∈ Kept
    · exact hdeg I hI
    · simp [hI] at hne
  · intro x
    have hx := congrFun hc' x
    rw [Finset.sum_apply] at hx
    rw [← hx]
    rw [← Finset.sum_subset (Finset.subset_univ Kept)]
    · rw [← Finset.sum_coe_sort Kept (fun I => (if hI : I ∈ Kept then c' ⟨I, hI⟩ else 0) * sqfreeEval I x.1)]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [I.2, ev]
    · intro I _ hI
      simp [hI]

/-- The number of subsets of `Fin N` of size at most `b` is at most `(N + 1) ^ b`. -/
theorem card_powerset_le_deg (N b : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter fun I => I.card ≤ b).card ≤ (N + 1) ^ b := by
  induction b with
  | zero =>
    have hsub : ((Finset.univ : Finset (Finset (Fin N))).filter fun I => I.card ≤ 0) ⊆ {∅} := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero,
        Finset.card_eq_zero] at hI
      simp [hI]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ b ih =>
    -- Map `(Option (Fin N), I)` with `I.card ≤ b` onto `{J | J.card ≤ b + 1}` via
    -- `none ↦ I`, `some i ↦ insert i I`.
    let S_b := (Finset.univ : Finset (Finset (Fin N))).filter fun I => I.card ≤ b
    let S_b1 := (Finset.univ : Finset (Finset (Fin N))).filter fun I => I.card ≤ b + 1
    let φ : Option (Fin N) × Finset (Fin N) → Finset (Fin N) := fun p =>
      match p.1 with
      | none => p.2
      | some i => insert i p.2
    have hsurj : S_b1 ⊆ ((Finset.univ : Finset (Option (Fin N))) ×ˢ S_b).image φ := by
      intro J hJ
      have hcard : J.card ≤ b + 1 := (Finset.mem_filter.mp hJ).2
      by_cases h0 : J = ∅
      · subst h0
        exact Finset.mem_image.mpr ⟨(none, ∅),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le b⟩⟩, rfl⟩
      · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h0
        have heq : insert i (J.erase i) = J := Finset.insert_erase hi
        have hce : (J.erase i).card ≤ b := by
          have := Finset.card_erase_of_mem hi
          omega
        exact Finset.mem_image.mpr ⟨(some i, J.erase i),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce⟩⟩, heq⟩
    calc
      S_b1.card ≤ (((Finset.univ : Finset (Option (Fin N))) ×ˢ S_b).image φ).card :=
        Finset.card_le_card hsurj
      _ ≤ ((Finset.univ : Finset (Option (Fin N))) ×ˢ S_b).card := Finset.card_image_le
      _ = (N + 1) * S_b.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      _ ≤ (N + 1) * (N + 1) ^ b := Nat.mul_le_mul_left _ ih
      _ = (N + 1) ^ (b + 1) := by rw [pow_succ']

end BinaryInterpolation

end ShorterSubexpMortality

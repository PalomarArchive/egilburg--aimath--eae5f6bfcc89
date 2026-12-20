module

public import RealCorankOneMonoids.TransverseGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section


/-!
# Section 4: Outward Spanning Tree, Mod-2 Lattice, Classification, and Section 5 Finiteness

This module formalizes Section 4 (pp. 4–5) and Section 5's irreducible finiteness criterion
(p. 7) of *Real corank-one projection monoids* (revision r2):
- **Spanning tree upper bound** (`exists_tree_word_rank_sub_k`):
  On the sparse side where every kernel line has degree `1` or `2` (dualizing if needed),
  let `a` be the number of rows (`Fintype.card T.ImgIdx`) and `k` be `a` if a degree-1 column
  exists and `a - 1` otherwise. The row digraph (`x → y` when a degree-2 column joins `x, y`
  and `(u, y)` is supplied) is strongly connected; an outward spanning tree yields `k` supplied
  projections whose application-order product from leaves to root has rank `d - k`.
- **Invariant integer lattice & mod-2 lower bound** (`mod2_lattice_rank_lower_bound`):
  Let `Λ` be the `ℤ`-span of the signed normalized kernel vectors. `Λ` is invariant under
  every generator, embeds into `ℤ^d` via `d` independent signed rows, and its `𝔽₂`-reduction
  `Λ / 2Λ` shows every `M ∈ GenMonoid G` has `linRank M ≥ d - k`.
- **Irreducible optimal word length** (`irreducible_optimal_word_length`):
  In a finite irreducible corank-one projection monoid on `ℝ^d` (`d ≥ 2`), `minRank G = d - k`,
  attained by a supplied word of length `k = d - minRank G`.
- **Theorem 1 Part 2** (`theorem_1_part_2_irreducible_classification`):
  If `GenMonoid G` is finite and `IsIrreducibleAct G`, then `G` or `dualSet G` is equivalent
  to a submonoid of `ModelA d` or `ModelB2 d` (`d = Module.finrank ℝ V`).
- **Irreducible finiteness criterion** (`irreducible_finite_iff_sparse_signed_rescaling`):
  For a nontrivial (`dim V ≥ 2`) irreducible family of allowed projections, `GenMonoid G` is
  finite if and only if some side of the transverse graph has degree `≤ 2` and the rows/columns
  can be rescaled so every contact `f(u) ∈ {0, 1, -1}` (with `1` on edges of a spanning tree /
  every edge having signed unit value).
-/

set_option autoImplicit false

namespace RealCorankOneMonoids

section TreeAndLattice

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A supplied generator witness in `G`: `P ∈ G` is `rankOneProj (u i) (f j)` with `f j (u i) ≠ 0`. -/
def IsSuppliedPair {T : TransverseGraph V} (G : Set (Module.End ℝ V))
    (i : T.KerIdx) (j : T.ImgIdx) : Prop :=
  ∃ P ∈ G, IsCorankOneProj P ∧
    LinearMap.ker P = Submodule.span ℝ {T.kerVec i} ∧
    LinearMap.range P = LinearMap.ker (T.imgFunc j)

/-- Target optimal drop `k`: `a` if some kernel line has degree `1`, else `a - 1`, where
`a = Fintype.card T.ImgIdx` is the number of rows. -/
noncomputable def treeRankDrop (T : TransverseGraph V) : ℕ :=
  by
    classical
    exact if ∃ i : T.KerIdx, T.kerDeg i = 1 then Fintype.card T.ImgIdx
      else Fintype.card T.ImgIdx - 1

/-- Directed edge `x → y` in the row graph: some degree-2 column `i` connects rows `x` and `y`
and the projection `(i, y)` is supplied in `G`. -/
def RowDigraphAdj {T : TransverseGraph V} (G : Set (Module.End ℝ V))
    (x y : T.ImgIdx) : Prop :=
  x ≠ y ∧ ∃ i : T.KerIdx, T.kerDeg i = 2 ∧ T.Adj i x ∧ T.Adj i y ∧ IsSuppliedPair G i y

omit [FiniteDimensional ℝ V] in
private lemma exists_ker_img_of_corankOne
    {G : Set (Module.End ℝ V)} {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    {P : Module.End ℝ V} (hPG : P ∈ G) (hP : IsCorankOneProj P) :
    ∃ (i : T.KerIdx) (j : T.ImgIdx),
      T.Adj i j ∧
      LinearMap.ker P = Submodule.span ℝ {T.kerVec i} ∧
      LinearMap.range P = LinearMap.ker (T.imgFunc j) ∧
      IsSuppliedPair G i j := by
  obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
  have hne : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
  have hP' : P = rankOneProj u f hne := hPeq hne
  obtain ⟨i, hi⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
  obtain ⟨j, hj⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
  have hadj : T.Adj i j := by
    intro h0
    have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
    rw [hj, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
    have hu_mem : u ∈ Submodule.span ℝ {T.kerVec i} := by
      rw [hi, hP', rankOneProj_ker]
      exact Submodule.subset_span (Set.mem_singleton u)
    rw [Submodule.mem_span_singleton] at hu_mem
    obtain ⟨c, hc⟩ := hu_mem
    exact hne (by rw [← hc, map_smul, hmem, smul_zero])
  exact ⟨i, j, hadj, hi.symm, hj.symm, P, hPG, hP, hi.symm, hj.symm⟩

omit [FiniteDimensional ℝ V] in
private lemma adj_of_ker_range_inter_bot
    {T : TransverseGraph V} {P Q : Module.End ℝ V}
    {i : T.KerIdx} {j : T.ImgIdx}
    (hQ : LinearMap.ker Q = Submodule.span ℝ {T.kerVec i})
    (hP : LinearMap.range P = LinearMap.ker (T.imgFunc j))
    (hbot : LinearMap.ker Q ⊓ LinearMap.range P = ⊥) :
    T.Adj i j := by
  intro h0
  have hmem : T.kerVec i ∈ LinearMap.ker Q ⊓ LinearMap.range P := by
    rw [hQ, hP]
    exact ⟨Submodule.subset_span (Set.mem_singleton _), LinearMap.mem_ker.mpr h0⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact T.kerVec_ne_zero i hmem

/-- When every kernel line has degree `≤ 2` in a finite irreducible corank-one projection monoid
(`dim V ≥ 2`), every degree-1 column has its sole edge supplied, and the row digraph is strongly
connected. -/
lemma degree_one_supplied_and_rowDigraph_scc
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (hdeg : ∀ i : T.KerIdx, T.kerDeg i ≤ 2) :
    (∀ i : T.KerIdx, T.kerDeg i = 1 → ∀ j : T.ImgIdx, T.Adj i j → IsSuppliedPair G i j) ∧
    IsStronglyConnected (RowDigraphAdj (T := T) G) := by
  classical
  have hdeg1 : ∀ i : T.KerIdx, T.kerDeg i = 1 → ∀ j : T.ImgIdx, T.Adj i j → IsSuppliedPair G i j := by
    intro i hi1 j hij
    obtain ⟨P, hPG, hP, hPker⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
    obtain ⟨i', j', hij', hker', hrange', hsup'⟩ := exists_ker_img_of_corankOne hT hPG hP
    have hii' : i = i' := T.ker_distinct i i' (hPker.symm.trans hker')
    subst hii'
    have hcard : (Finset.univ.filter fun k : T.ImgIdx => T.Adj i k).card = 1 := hi1
    rw [Finset.card_eq_one] at hcard
    obtain ⟨j₀, hj₀⟩ := hcard
    have hm1 : j ∈ ({j₀} : Finset T.ImgIdx) := by
      rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hm2 : j' ∈ ({j₀} : Finset T.ImgIdx) := by
      rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩
    rw [Finset.mem_singleton] at hm1 hm2
    subst hm1
    rw [← hm2]
    exact hsup'
  have hpair_reach : ∀ {i : T.KerIdx} {y : T.ImgIdx}, T.Adj i y → IsSuppliedPair G i y →
      ∀ x : T.ImgIdx, T.Adj i x → DiReach (RowDigraphAdj (T := T) G) x y := by
    intro i y hiy hsup x hix
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · have hi2 : T.kerDeg i = 2 := by
        have hpair : ({x, y} : Finset T.ImgIdx) ⊆ Finset.univ.filter (fun k => T.Adj i k) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hxy] at hle
        have hge := hdeg i
        change (Finset.univ.filter fun k : T.ImgIdx => T.Adj i k).card ≤ 2 at hge
        change (Finset.univ.filter fun k : T.ImgIdx => T.Adj i k).card = 2
        omega
      exact Relation.ReflTransGen.single ⟨hxy, i, hi2, hix, hiy, hsup⟩
  have hchain_reach : ∀ (l : List (Module.End ℝ V)),
      l ≠ [] →
      (∀ P ∈ l, P ∈ G ∧ IsCorankOneProj P) →
      l.IsChain (fun P Q => LinearMap.ker Q ⊓ LinearMap.range P = ⊥) →
      ∀ {i_h : T.KerIdx} {z : T.ImgIdx},
        LinearMap.ker l.head! = Submodule.span ℝ {T.kerVec i_h} →
        LinearMap.range l.getLast! = LinearMap.ker (T.imgFunc z) →
        ∀ x₀ : T.ImgIdx, T.Adj i_h x₀ →
        DiReach (RowDigraphAdj (T := T) G) x₀ z := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons P₁ tl ih =>
      intro _ hlG hlch i_h z hker_h hrange_z x₀ hx₀
      have hP1_mem : P₁ ∈ P₁ :: tl := List.mem_cons_self
      obtain ⟨hP1G, hP1proj⟩ := hlG P₁ hP1_mem
      obtain ⟨i₁, j₁, hij1, hP1k, hP1r, hsup1⟩ := exists_ker_img_of_corankOne hT hP1G hP1proj
      simp only [List.head!_cons] at hker_h
      have hii1 : i_h = i₁ := T.ker_distinct i_h i₁ (hker_h.symm.trans hP1k)
      subst hii1
      have hreach_x0_j1 : DiReach (RowDigraphAdj (T := T) G) x₀ j₁ := hpair_reach hij1 hsup1 x₀ hx₀
      cases tl with
      | nil =>
        have hlast : ([P₁] : List (Module.End ℝ V)).getLast! = P₁ := by
          rw [List.getLast!_eq_getLast?_getD]; rfl
        rw [hlast] at hrange_z
        have hj1z : j₁ = z := T.img_distinct j₁ z (hP1r.symm.trans hrange_z)
        subst hj1z
        exact hreach_x0_j1
      | cons P₂ tl' =>
        have hP2_mem : P₂ ∈ P₁ :: P₂ :: tl' := List.mem_cons_of_mem P₁ List.mem_cons_self
        obtain ⟨hP2G, hP2proj⟩ := hlG P₂ hP2_mem
        obtain ⟨i₂, j₂, hij2, hP2k, hP2r, _⟩ := exists_ker_img_of_corankOne hT hP2G hP2proj
        have hP1P2 : LinearMap.ker P₂ ⊓ LinearMap.range P₁ = ⊥ :=
          (List.isChain_cons_cons.mp hlch).1
        have hi2j1 : T.Adj i₂ j₁ := adj_of_ker_range_inter_bot hP2k hP1r hP1P2
        have hlast_eq : (P₁ :: P₂ :: tl').getLast! = (P₂ :: tl').getLast! := by
          rw [List.getLast!_eq_getLast?_getD, List.getLast!_eq_getLast?_getD]
          simp [List.getLast?_cons_cons]
        have hreach_j1_z : DiReach (RowDigraphAdj (T := T) G) j₁ z :=
          ih (by simp) (fun Q hQ => hlG Q (List.mem_cons_of_mem P₁ hQ))
            (List.isChain_cons_cons.mp hlch).2
            (by simp [hP2k]) (by rw [← hlast_eq]; exact hrange_z) j₁ hi2j1
        exact Relation.ReflTransGen.trans hreach_x0_j1 hreach_j1_z
  have hstep_reach : ∀ {x y : T.ImgIdx} {i : T.KerIdx}, T.Adj i x → T.Adj i y →
      DiReach (RowDigraphAdj (T := T) G) x y := by
    intro x y i hix hiy
    have hi_occ : IsOccurringKerVec G (T.kerVec i) :=
      ⟨T.kerVec_ne_zero i, (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩⟩
    have hy_occ : IsOccurringImgFunc G (T.imgFunc y) :=
      ⟨T.imgFunc_ne_zero y, (hT.2 (LinearMap.ker (T.imgFunc y))).mpr ⟨y, rfl⟩⟩
    obtain ⟨_, w, ⟨hw_ne, hw_G, ⟨P₁, hP1_mem, hP1_ker⟩, ⟨Pᵣ, hPr_mem, hPr_range⟩, hw_chain⟩, _, _, _⟩ :=
      fayers_completion hG hfin hirr hdim hi_occ hy_occ hiy
    have hP1_eq : P₁ = w.head! := List.mem_singleton.mp hP1_mem
    have hPr_eq : Pᵣ = w.getLast! := List.mem_singleton.mp hPr_mem
    subst hP1_eq hPr_eq
    exact hchain_reach w hw_ne hw_G hw_chain hP1_ker hPr_range x hix
  refine ⟨hdeg1, fun a b => ?_⟩
  obtain ⟨_, _, hconn⟩ := transverse_connected hG hirr hdim hT
  have hwalk : ∀ z : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj (Sum.inr a) z →
      (∀ y : T.ImgIdx, z = Sum.inr y → DiReach (RowDigraphAdj (T := T) G) a y) ∧
      (∀ i : T.KerIdx, z = Sum.inl i → ∃ x : T.ImgIdx, T.Adj i x ∧ DiReach (RowDigraphAdj (T := T) G) a x) := by
    intro z hz
    induction hz with
    | refl =>
      refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
      cases hy
      exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      rcases u with i_u | j_u
      · rcases v with i_v | j_v
        · exact absurd huv id
        · refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
          cases hy
          obtain ⟨x, hix, hax⟩ := ih.2 i_u rfl
          exact Relation.ReflTransGen.trans hax (hstep_reach hix huv)
      · rcases v with i_v | j_v
        · refine ⟨fun _ h => (by cases h), fun i hi => ?_⟩
          cases hi
          exact ⟨j_u, huv, ih.1 j_u rfl⟩
        · exact absurd huv id
  exact (hwalk (Sum.inr b) (hconn (Sum.inr a) (Sum.inr b))).1 b rfl

omit [FiniteDimensional ℝ V] in
private lemma corankOne_eq_rankOneProj {P : Module.End ℝ V} (hP : IsCorankOneProj P)
    {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    (hker : LinearMap.ker P = Submodule.span ℝ {u})
    (hrange : LinearMap.range P = LinearMap.ker f) :
    P = rankOneProj u f hfu := by
  obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
  have hne' : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
  have hP' : P = rankOneProj u' f' hne' := hPeq hne'
  have hu_mem : u' ∈ Submodule.span ℝ {u} := by
    rw [← hker, hP', rankOneProj_ker]
    exact Submodule.subset_span (Set.mem_singleton u')
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
  have hc0 : c ≠ 0 := fun h => hne' (by rw [← hc, h, zero_smul, map_zero])
  have hf_ker : LinearMap.ker f = LinearMap.ker f' := by
    rw [← hrange, hP', rankOneProj_range]
  have hf0 : f ≠ 0 := fun h => hfu (by simp [h])
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (LinearMap.ext h)
  let d : ℝ := f' x₀ / f x₀
  have hd0 : d ≠ 0 := by
    refine div_ne_zero (fun h0 => hx₀ ?_) hx₀
    rw [← LinearMap.mem_ker, hf_ker, LinearMap.mem_ker]; exact h0
  have hd_eq : f' = d • f := by
    ext y
    have hy0 : f (f x₀ • y - f y • x₀) = 0 := by
      simp [map_sub, map_smul, smul_eq_mul, mul_comm]
    have hy1 : f' (f x₀ • y - f y • x₀) = 0 := by
      rw [← LinearMap.mem_ker, ← hf_ker, LinearMap.mem_ker]; exact hy0
    simp only [map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply, d] at hy1 ⊢
    field_simp [hx₀]; linarith
  ext x
  simp only [hP', rankOneProj_apply, ← hc, hd_eq, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_smul]
  congr 2
  field_simp [hc0, hd0, hfu]

private lemma sep_imgFunc_of_irred
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    ∀ x : V, (∀ j : T.ImgIdx, T.imgFunc j x = 0) → x = 0 := by
  obtain ⟨_, ⟨j_any⟩, _⟩ := transverse_connected hG hirr hdim hT
  let K : Submodule ℝ V :=
    { carrier := {x | ∀ j : T.ImgIdx, T.imgFunc j x = 0}
      add_mem' := fun hx hy j => by simp [hx j, hy j]
      zero_mem' := fun j => by simp
      smul_mem' := fun c x hx j => by simp [hx j] }
  have hK_inv : ∀ P ∈ G, Submodule.map P K ≤ K := by
    intro P hPG
    rcases hG P hPG with rfl | hP
    · rw [Module.End.one_eq_id, Submodule.map_id]
    · obtain ⟨_, jP, _, _, hPrange, _⟩ := exists_ker_img_of_corankOne hT hPG hP
      obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
      have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
      have hP' : P = rankOneProj u' f' hne := hPeq hne
      have hf_ker : LinearMap.ker (T.imgFunc jP) = LinearMap.ker f' := by
        rw [← hPrange, hP', rankOneProj_range]
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      rw [Submodule.mem_comap]
      have hfx : f' x = 0 := by
        rw [← LinearMap.mem_ker, ← hf_ker, LinearMap.mem_ker]; exact hx jP
      rwa [hP', rankOneProj_apply_of_ker hne hfx]
  rcases hirr.2 K hK_inv with hbot | htop
  · intro x hx; exact (Submodule.mem_bot ℝ).mp (hbot ▸ (hx : x ∈ K))
  · exfalso
    obtain ⟨P, hPG, hP, hPr⟩ := (hT.2 (LinearMap.ker (T.imgFunc j_any))).mpr ⟨j_any, rfl⟩
    obtain ⟨i, j', hij', _, hrange', _⟩ := exists_ker_img_of_corankOne hT hPG hP
    have hj' : j' = j_any := T.img_distinct j' j_any (hrange'.symm.trans hPr)
    have hmem : T.kerVec i ∈ K := htop ▸ Submodule.mem_top
    exact (hj' ▸ hij') (hmem j_any)

private lemma imgFunc_rel_zero_spread
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (hdeg : ∀ i : T.KerIdx, T.kerDeg i ≤ 2)
    (α : T.ImgIdx → ℝ) (hα : ∑ j : T.ImgIdx, α j • T.imgFunc j = 0) :
    (∀ i : T.KerIdx, T.kerDeg i = 1 → ∀ j : T.ImgIdx, T.Adj i j → α j = 0) ∧
    ((∃ j₀ : T.ImgIdx, α j₀ = 0) → ∀ j : T.ImgIdx, α j = 0) := by
  classical
  obtain ⟨_, _, hconn⟩ := transverse_connected hG hirr hdim hT
  have hcol : ∀ i : T.KerIdx, ∑ j : T.ImgIdx, α j * T.imgFunc j (T.kerVec i) = 0 := by
    intro i
    have := congrArg (fun φ : Module.Dual ℝ V => φ (T.kerVec i)) hα
    simpa using this
  have hdeg1_zero : ∀ i : T.KerIdx, T.kerDeg i = 1 → ∀ j : T.ImgIdx, T.Adj i j → α j = 0 := by
    intro i hi1 j hij
    have hcard : (Finset.univ.filter fun j₀ : T.ImgIdx => T.Adj i j₀).card = 1 := hi1
    rw [Finset.card_eq_one] at hcard
    obtain ⟨j₀, hj₀⟩ := hcard
    have hj_eq : j = j₀ := by
      have hm : j ∈ Finset.univ.filter (fun j₀ : T.ImgIdx => T.Adj i j₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [hj₀, Finset.mem_singleton] at hm; exact hm
    subst hj_eq
    have hsum : ∑ k : T.ImgIdx, α k * T.imgFunc k (T.kerVec i) = α j * T.imgFunc j (T.kerVec i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => T.Adj i k)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ T.Adj i k),
          α k * T.imgFunc k (T.kerVec i) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_filter] at hk
        have h0 : T.imgFunc k (T.kerVec i) = 0 := by
          by_contra hne; exact hk.2 hne
        simp [h0]
      rw [hzero, add_zero, hj₀, Finset.sum_singleton]
    have hcol_i := hcol i
    rw [hsum] at hcol_i
    exact (mul_eq_zero.mp hcol_i).resolve_right hij
  refine ⟨hdeg1_zero, ?_⟩
  rintro ⟨j₀, hj₀⟩ j
  have hprop : ∀ i : T.KerIdx, ∀ j₁ j₂ : T.ImgIdx, T.Adj i j₁ → T.Adj i j₂ →
      α j₁ * T.imgFunc j₁ (T.kerVec i) + α j₂ * T.imgFunc j₂ (T.kerVec i) = 0 ∨ j₁ = j₂ := by
    intro i j₁ j₂ hij₁ hij₂
    by_cases heq : j₁ = j₂
    · exact Or.inr heq
    left
    have hpair : Finset.univ.filter (fun k : T.ImgIdx => T.Adj i k) = {j₁, j₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      · rw [Finset.card_pair heq]; exact hdeg i
    have hsum : ∑ k : T.ImgIdx, α k * T.imgFunc k (T.kerVec i) =
        α j₁ * T.imgFunc j₁ (T.kerVec i) + α j₂ * T.imgFunc j₂ (T.kerVec i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => T.Adj i k)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ T.Adj i k),
          α k * T.imgFunc k (T.kerVec i) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_filter] at hk
        have h0 : T.imgFunc k (T.kerVec i) = 0 := by
          by_contra hne; exact hk.2 hne
        simp [h0]
      rw [hzero, add_zero, hpair, Finset.sum_pair heq]
    rw [← hsum]
    exact hcol i
  have hbip : ∀ z : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj (Sum.inr j₀) z →
      (∀ y, z = Sum.inr y → α y = 0) ∧
      (∀ i, z = Sum.inl i → ∃ y, T.Adj i y ∧ α y = 0) := by
    intro z hz
    induction hz with
    | refl =>
      refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
      rw [← Sum.inr.inj hy]; exact hj₀
    | @tail b c _ hbc ih =>
      rcases b with i_b | j_b
      · rcases c with i_c | j_c
        · exact absurd hbc id
        · refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
          cases hy
          obtain ⟨y', hiy', hy'0⟩ := ih.2 i_b rfl
          rcases hprop i_b y' j_c hiy' hbc with heq | rfl
          · rw [hy'0, zero_mul, zero_add, mul_eq_zero] at heq
            exact heq.resolve_right hbc
          · exact hy'0
      · rcases c with i_c | j_c
        · refine ⟨fun _ h => (by cases h), fun i hi => ?_⟩
          cases hi
          exact ⟨j_b, hbc, ih.1 j_b rfl⟩
        · exact absurd hbc id
  exact (hbip (Sum.inr j) (hconn (Sum.inr j₀) (Sum.inr j))).1 j rfl

private def RowWalkN {T : TransverseGraph V} (G : Set (Module.End ℝ V))
    (r : T.ImgIdx) : ℕ → T.ImgIdx → Prop
  | 0, y => y = r
  | n + 1, y => ∃ x, RowWalkN G r n x ∧ RowDigraphAdj (T := T) G x y

omit [FiniteDimensional ℝ V] in
private lemma exists_rowWalkN_of_diReach {T : TransverseGraph V} {G : Set (Module.End ℝ V)}
    {r y : T.ImgIdx} (h : DiReach (RowDigraphAdj (T := T) G) r y) :
    ∃ n : ℕ, RowWalkN G r n y := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hxy ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hxy⟩

/-- **Spanning-tree upper bound** (Section 4, pp. 4–5):
Under the sparse kernel-side assumption (`∀ i, T.kerDeg i ≤ 2`), there exists a word `w` of
supplied corank-one generators of length `treeRankDrop T` whose product `evalWord w` has rank
`dim V - treeRankDrop T` (equivalently `linRank (evalWord w) + treeRankDrop T = dim V`). -/
theorem exists_tree_word_rank_sub_k
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (hdeg : ∀ i : T.KerIdx, T.kerDeg i ≤ 2) :
    ∃ w : List (Module.End ℝ V),
      (∀ P ∈ w, P ∈ G ∧ IsCorankOneProj P) ∧
      w.length = treeRankDrop T ∧
      linRank (evalWord w) + treeRankDrop T = Module.finrank ℝ V := by
  classical
  obtain ⟨⟨i_any⟩, ⟨j_any⟩, _⟩ := transverse_connected hG hirr hdim hT
  have : Nonempty T.ImgIdx := ⟨j_any⟩
  have ⟨hdeg1, hscc⟩ := degree_one_supplied_and_rowDigraph_scc hG hfin hirr hdim hT hdeg
  have hsep : ∀ x : V, (∀ j : T.ImgIdx, T.imgFunc j x = 0) → x = 0 :=
    sep_imgFunc_of_irred hG hirr hdim hT
  have hdeg2_action : ∀ {x y : T.ImgIdx} {i : T.KerIdx} {P : Module.End ℝ V},
      T.kerDeg i = 2 → T.Adj i x → T.Adj i y → x ≠ y →
      IsCorankOneProj P →
      LinearMap.ker P = Submodule.span ℝ {T.kerVec i} →
      LinearMap.range P = LinearMap.ker (T.imgFunc y) →
      (∀ v : V, T.imgFunc y (P v) = 0) ∧
      (∀ z : T.ImgIdx, z ≠ x → z ≠ y → ∀ v : V, T.imgFunc z (P v) = T.imgFunc z v) := by
    intro x y i P hi2 hix hiy hxy hP hPker hPrange
    have hiy' : T.imgFunc y (T.kerVec i) ≠ 0 := hiy
    have hPeq : P = rankOneProj (T.kerVec i) (T.imgFunc y) hiy' :=
      corankOne_eq_rankOneProj hP hiy' hPker hPrange
    refine ⟨fun v => ?_, fun z hzx hzy v => ?_⟩
    · rw [hPeq, rankOneProj_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hiy', sub_self]
    · have hnot_adj : ¬ T.Adj i z := by
        intro hiz
        have hpair : ({x, y, z} : Finset T.ImgIdx) ⊆ Finset.univ.filter (fun k => T.Adj i k) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        have hle := Finset.card_le_card hpair
        have hyz : y ≠ z := hzy.symm
        have hcard3 : ({x, y, z} : Finset T.ImgIdx).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
          simp [hzx.symm, hxy]
        change (Finset.univ.filter (fun k : T.ImgIdx => T.Adj i k)).card = 2 at hi2
        omega
      have h0 : T.imgFunc z (T.kerVec i) = 0 := by
        by_contra hne; exact hnot_adj hne
      rw [hPeq, rankOneProj_apply, map_sub, map_smul, h0, smul_zero, sub_zero]
  have hroot_spec : ∃ r : T.ImgIdx,
      (∀ h1 : ∃ i : T.KerIdx, T.kerDeg i = 1, ∃ i₀ : T.KerIdx, T.kerDeg i₀ = 1 ∧ T.Adj i₀ r) := by
    by_cases h1 : ∃ i : T.KerIdx, T.kerDeg i = 1
    · obtain ⟨i₀, hi₀⟩ := h1
      have hcard : (Finset.univ.filter fun j : T.ImgIdx => T.Adj i₀ j).card = 1 := hi₀
      rw [Finset.card_eq_one] at hcard
      obtain ⟨r, hr⟩ := hcard
      have har : T.Adj i₀ r := by
        have hm : r ∈ Finset.univ.filter (fun j : T.ImgIdx => T.Adj i₀ j) := by
          rw [hr]; exact Finset.mem_singleton_self r
        exact (Finset.mem_filter.mp hm).2
      exact ⟨r, fun _ => ⟨i₀, hi₀, har⟩⟩
    · exact ⟨j_any, fun h => absurd h h1⟩
  obtain ⟨r, hr_spec⟩ := hroot_spec
  let dist : T.ImgIdx → ℕ := fun y => Nat.find (exists_rowWalkN_of_diReach (hscc r y))
  have hdist_r : dist r = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ rfl)
  have hdist_zero_iff : ∀ y : T.ImgIdx, dist y = 0 ↔ y = r := by
    intro y
    constructor
    · intro hy0
      have hspec := Nat.find_spec (exists_rowWalkN_of_diReach (hscc r y))
      change RowWalkN G r (dist y) y at hspec
      rw [hy0] at hspec
      exact hspec
    · rintro rfl; exact hdist_r
  have hstep_exists : ∀ y : T.ImgIdx, y ≠ r →
      ∃ (p : T.ImgIdx) (P : Module.End ℝ V),
        dist p < dist y ∧
        P ∈ G ∧ IsCorankOneProj P ∧
        (∀ v : V, T.imgFunc y (P v) = 0) ∧
        (∀ z : T.ImgIdx, z ≠ p → z ≠ y → ∀ v : V, T.imgFunc z (P v) = T.imgFunc z v) := by
    intro y hyr
    have hpos : 0 < dist y := Nat.pos_of_ne_zero fun h0 => hyr ((hdist_zero_iff y).mp h0)
    have hspec : RowWalkN G r (dist y) y :=
      Nat.find_spec (exists_rowWalkN_of_diReach (hscc r y))
    have hsucc : dist y = (dist y - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hsucc] at hspec
    obtain ⟨p, hp_walk, hp_adj⟩ := hspec
    have hdist_p : dist p < dist y :=
      lt_of_le_of_lt (Nat.find_le hp_walk) (Nat.sub_lt hpos Nat.zero_lt_one)
    obtain ⟨hpy, i, hi2, hip, hiy, P, hPG, hPproj, hPker, hPrange⟩ := hp_adj
    obtain ⟨hy0, hfix⟩ := hdeg2_action hi2 hip hiy hpy hPproj hPker hPrange
    exact ⟨p, P, hdist_p, hPG, hPproj, hy0, hfix⟩
  let parent : T.ImgIdx → T.ImgIdx := fun y =>
    if h : y = r then r else Classical.choose (hstep_exists y h)
  let stepProj : T.ImgIdx → Module.End ℝ V := fun y =>
    if h : y = r then 1 else Classical.choose (Classical.choose_spec (hstep_exists y h))
  have hstep_spec : ∀ y : T.ImgIdx, y ≠ r →
      dist (parent y) < dist y ∧
      stepProj y ∈ G ∧ IsCorankOneProj (stepProj y) ∧
      (∀ v : V, T.imgFunc y (stepProj y v) = 0) ∧
      (∀ z : T.ImgIdx, z ≠ parent y → z ≠ y → ∀ v : V, T.imgFunc z (stepProj y v) = T.imgFunc z v) := by
    intro y hyr
    simpa [parent, stepProj, hyr] using
      Classical.choose_spec (Classical.choose_spec (hstep_exists y hyr))
  let layer : ℕ → List T.ImgIdx := fun m =>
    (Finset.univ.filter fun y : T.ImgIdx => dist y = m).toList
  let layersUpTo : ℕ → List T.ImgIdx :=
    Nat.rec [] (fun m acc => layer (m + 1) ++ acc)
  have hlayers_mem : ∀ (m : ℕ) (y : T.ImgIdx),
      y ∈ layersUpTo m ↔ 1 ≤ dist y ∧ dist y ≤ m := by
    intro m y
    induction m with
    | zero =>
      simp [layersUpTo]
      omega
    | succ m ih =>
      change y ∈ layer (m + 1) ++ layersUpTo m ↔ _
      rw [List.mem_append, ih]
      simp only [layer, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hlayers_pairwise : ∀ m : ℕ,
      (layersUpTo m).Pairwise (fun a b => dist b ≤ dist a ∧ a ≠ b) := by
    intro m
    induction m with
    | zero => exact List.Pairwise.nil
    | succ m ih =>
      change (layer (m + 1) ++ layersUpTo m).Pairwise _
      rw [List.pairwise_append]
      refine ⟨?_, ih, ?_⟩
      · have hnd : (layer (m + 1)).Nodup := Finset.nodup_toList _
        rw [List.nodup_iff_pairwise_ne] at hnd
        have hmem_dist : ∀ a ∈ layer (m + 1), dist a = m + 1 := by
          intro a ha
          simp only [layer, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact ha
        clear ih
        have hpair_of : ∀ l : List T.ImgIdx, l.Pairwise (fun x1 x2 => x1 ≠ x2) →
            (∀ a ∈ l, dist a = m + 1) →
            l.Pairwise (fun a b => dist b ≤ dist a ∧ a ≠ b) := by
          intro l
          induction l with
          | nil => intro _ _; exact List.Pairwise.nil
          | cons x xs ihx =>
            intro hnd' hmd'
            rw [List.pairwise_cons] at hnd' ⊢
            refine ⟨fun b hb => ?_, ihx hnd'.2 fun a ha => hmd' a (List.mem_cons_of_mem x ha)⟩
            have hx_d : dist x = m + 1 := hmd' x List.mem_cons_self
            have hb_d : dist b = m + 1 := hmd' b (List.mem_cons_of_mem x hb)
            exact ⟨by omega, hnd'.1 b hb⟩
        exact hpair_of (layer (m + 1)) hnd hmem_dist
      · intro a ha b hb
        simp only [layer, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨hb1, hbm⟩ := (hlayers_mem m b).mp hb
        exact ⟨by omega, fun h => by subst h; omega⟩
  have hlayers_len : ∀ m : ℕ,
      (layersUpTo m).length = (Finset.univ.filter fun y : T.ImgIdx => 1 ≤ dist y ∧ dist y ≤ m).card := by
    intro m
    induction m with
    | zero =>
      simp [layersUpTo]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ h; omega
    | succ m ih =>
      change (layer (m + 1) ++ layersUpTo m).length = _
      rw [List.length_append, ih, Finset.length_toList]
      have hunion : Finset.univ.filter (fun y : T.ImgIdx => 1 ≤ dist y ∧ dist y ≤ m + 1) =
          Finset.univ.filter (fun y : T.ImgIdx => dist y = m + 1) ∪
          Finset.univ.filter (fun y : T.ImgIdx => 1 ≤ dist y ∧ dist y ≤ m) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      have hdisj : Disjoint
          (Finset.univ.filter fun y : T.ImgIdx => dist y = m + 1)
          (Finset.univ.filter fun y : T.ImgIdx => 1 ≤ dist y ∧ dist y ≤ m) := by
        rw [Finset.disjoint_filter]
        intro y _ h1 h2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
  let M_dist : ℕ := Finset.univ.sup dist
  let L_tree : List T.ImgIdx := layersUpTo M_dist
  have hL_ne : ∀ y ∈ L_tree, y ≠ r := by
    intro y hy hr
    have h1 := ((hlayers_mem M_dist y).mp hy).1
    rw [hr, hdist_r] at h1
    omega
  have hL_pw : L_tree.Pairwise (fun a b => dist b ≤ dist a ∧ a ≠ b) :=
    hlayers_pairwise M_dist
  have hL_mem : ∀ y : T.ImgIdx, y ≠ r → y ∈ L_tree := by
    intro y hyr
    rw [hlayers_mem]
    have hpos : 0 < dist y := Nat.pos_of_ne_zero fun h0 => hyr ((hdist_zero_iff y).mp h0)
    exact ⟨hpos, Finset.le_sup (Finset.mem_univ y)⟩
  have hL_len : L_tree.length = Fintype.card T.ImgIdx - 1 := by
    rw [hlayers_len]
    have hfilt : (Finset.univ.filter fun y : T.ImgIdx => 1 ≤ dist y ∧ dist y ≤ M_dist) =
        Finset.univ.erase r := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨h1, _⟩
        refine ⟨?_, trivial⟩
        intro hr
        rw [hr, hdist_r] at h1; omega
      · rintro ⟨hyr, _⟩
        have hpos : 0 < dist y := Nat.pos_of_ne_zero fun h0 => hyr ((hdist_zero_iff y).mp h0)
        exact ⟨hpos, Finset.le_sup (Finset.mem_univ y)⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  have hpreserve : ∀ (L : List T.ImgIdx),
      (∀ y ∈ L, y ≠ r) →
      L.Pairwise (fun a b => dist b ≤ dist a ∧ a ≠ b) →
      ∀ (w₀ : T.ImgIdx), (∀ z ∈ L, z ≠ w₀ ∧ dist z ≤ dist w₀) →
      ∀ u : V, T.imgFunc w₀ (evalWord (L.map stepProj) u) = T.imgFunc w₀ u := by
    intro L
    induction L with
    | nil => intro _ _ _ _ u; simp
    | cons z zs ih =>
      intro hne hpw w₀ hw₀ u
      simp only [List.map_cons, evalWord_cons, Module.End.mul_apply]
      have hz_mem : z ∈ z :: zs := List.mem_cons_self
      obtain ⟨hzw₀, hzd⟩ := hw₀ z hz_mem
      have ih_eq := ih (fun y hy => hne y (List.mem_cons_of_mem z hy))
        (List.pairwise_cons.mp hpw).2 w₀
        (fun z' hz' => hw₀ z' (List.mem_cons_of_mem z hz'))
        (stepProj z u)
      rw [ih_eq]
      have hz_ne_r := hne z hz_mem
      obtain ⟨hpd, _, _, _, hfix⟩ := hstep_spec z hz_ne_r
      have hpw₀ : w₀ ≠ parent z := fun h => by rw [h] at hzd; omega
      exact hfix w₀ hpw₀ hzw₀.symm u
  have hkill : ∀ (L : List T.ImgIdx),
      (∀ y ∈ L, y ≠ r) →
      L.Pairwise (fun a b => dist b ≤ dist a ∧ a ≠ b) →
      ∀ y ∈ L, ∀ v : V, T.imgFunc y (evalWord (L.map stepProj) v) = 0 := by
    intro L
    induction L with
    | nil => intro _ _ y hy; simp at hy
    | cons y' ys ih =>
      intro hne hpw y hy v
      simp only [List.map_cons, evalWord_cons, Module.End.mul_apply]
      rcases List.mem_cons.mp hy with rfl | hys
      · have hpw' := (List.pairwise_cons.mp hpw).1
        have hpres := hpreserve ys (fun z hz => hne z (List.mem_cons_of_mem y hz))
          (List.pairwise_cons.mp hpw).2 y
          (fun z hz => ⟨(hpw' z hz).2.symm, (hpw' z hz).1⟩) (stepProj y v)
        rw [hpres]
        exact (hstep_spec y (hne y List.mem_cons_self)).2.2.2.1 v
      · exact ih (fun z hz => hne z (List.mem_cons_of_mem y' hz))
          (List.pairwise_cons.mp hpw).2 y hys (stepProj y' v)
  let w_tree : List (Module.End ℝ V) := L_tree.map stepProj
  have hw_tree_G : ∀ P ∈ w_tree, P ∈ G ∧ IsCorankOneProj P := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨y, hyL, rfl⟩ := hP
    obtain ⟨_, hPG, hPproj, _⟩ := hstep_spec y (hL_ne y hyL)
    exact ⟨hPG, hPproj⟩
  have hw_tree_kill : ∀ y : T.ImgIdx, y ≠ r → ∀ v : V, T.imgFunc y (evalWord w_tree v) = 0 :=
    fun y hyr v => hkill L_tree hL_ne hL_pw y (hL_mem y hyr) v
  let Φ : V →ₗ[ℝ] (T.ImgIdx → ℝ) :=
    { toFun := fun x j => T.imgFunc j x
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hsep x (congrFun hx)
  have hcard_ge_dim : Module.finrank ℝ V ≤ Fintype.card T.ImgIdx := by
    have := LinearMap.finrank_range_of_inj hΦ_inj
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_pi] at hle
    omega
  by_cases h1 : ∃ i : T.KerIdx, T.kerDeg i = 1
  · obtain ⟨i₀, hi₀, hir⟩ := hr_spec h1
    have hir' : T.imgFunc r (T.kerVec i₀) ≠ 0 := hir
    have hdrop : treeRankDrop T = Fintype.card T.ImgIdx := by
      simp [treeRankDrop, h1]
    obtain ⟨P₀, hP0G, hP0proj, hP0ker, hP0range⟩ := hdeg1 i₀ hi₀ r hir
    have hP0_eq : P₀ = rankOneProj (T.kerVec i₀) (T.imgFunc r) hir' :=
      corankOne_eq_rankOneProj hP0proj hir' hP0ker hP0range
    let w := w_tree ++ [P₀]
    have hw_G : ∀ P ∈ w, P ∈ G ∧ IsCorankOneProj P := by
      intro P hP
      rw [List.mem_append, List.mem_singleton] at hP
      rcases hP with hP | rfl
      · exact hw_tree_G P hP
      · exact ⟨hP0G, hP0proj⟩
    have hw_len : w.length = treeRankDrop T := by
      have hpos : 0 < Fintype.card T.ImgIdx := Fintype.card_pos
      simp only [w, w_tree, List.length_append, List.length_singleton, List.length_map, hL_len, hdrop]
      omega
    have heval0 : evalWord w = 0 := by
      ext v
      apply hsep
      intro y
      rw [evalWord_concat, Module.End.mul_apply]
      by_cases hyr : y = r
      · subst hyr
        rw [hP0_eq, rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
          div_mul_cancel₀ _ hir', sub_self]
      · have hnot_adj : ¬ T.Adj i₀ y := by
          intro hiy
          have hcard : (Finset.univ.filter fun k : T.ImgIdx => T.Adj i₀ k).card = 1 := hi₀
          rw [Finset.card_eq_one] at hcard
          obtain ⟨j₀, hj₀⟩ := hcard
          have hm1 : r ∈ ({j₀} : Finset T.ImgIdx) := by
            rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
          have hm2 : y ∈ ({j₀} : Finset T.ImgIdx) := by
            rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩
          rw [Finset.mem_singleton] at hm1 hm2
          exact hyr (hm2.trans hm1.symm)
        have h0 : T.imgFunc y (T.kerVec i₀) = 0 := by
          by_contra hne; exact hnot_adj hne
        rw [hP0_eq, rankOneProj_apply, map_sub, map_smul, h0, smul_zero, sub_zero]
        rw [hw_tree_kill y hyr v]
    have hli : LinearIndependent ℝ T.imgFunc := by
      rw [Fintype.linearIndependent_iff]
      intro α hα
      have hrel := imgFunc_rel_zero_spread hG hirr hdim hT hdeg α hα
      exact hrel.2 ⟨r, hrel.1 i₀ hi₀ r hir⟩
    have hcard_le : Fintype.card T.ImgIdx ≤ Module.finrank ℝ V := by
      have hle := hli.fintype_card_le_finrank
      rwa [Subspace.dual_finrank_eq] at hle
    have hcard_eq : Fintype.card T.ImgIdx = Module.finrank ℝ V := le_antisymm hcard_le hcard_ge_dim
    refine ⟨w, hw_G, hw_len, ?_⟩
    rw [heval0, linRank, LinearMap.range_zero, finrank_bot, zero_add, hdrop, hcard_eq]
  · have hdrop : treeRankDrop T = Fintype.card T.ImgIdx - 1 := by
      simp [treeRankDrop, h1]
    have hw_len : w_tree.length = treeRankDrop T := by
      simp only [w_tree, List.length_map, hL_len, hdrop]
    by_cases hli : LinearIndependent ℝ T.imgFunc
    · have hcard_le : Fintype.card T.ImgIdx ≤ Module.finrank ℝ V := by
        have hle := hli.fintype_card_le_finrank
        rwa [Subspace.dual_finrank_eq] at hle
      have hcard_eq : Fintype.card T.ImgIdx = Module.finrank ℝ V := le_antisymm hcard_le hcard_ge_dim
      let ψ : LinearMap.range (evalWord w_tree) →ₗ[ℝ] ℝ :=
        { toFun := fun x => T.imgFunc r x.1
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨x, v, rfl⟩ hx
        apply Subtype.ext
        apply hsep
        intro y
        by_cases hyr : y = r
        · subst hyr; exact hx
        · exact hw_tree_kill y hyr v
      have hrank_le : linRank (evalWord w_tree) ≤ 1 := by
        have hle := ψ.finrank_le_finrank_of_injective hψ_inj
        rwa [Module.finrank_self] at hle
      have hrank_ge := evalWord_rank_lower_bound (fun P hP => (hw_tree_G P hP).2.isAllowedGen)
      rw [hw_len, hdrop, hcard_eq] at hrank_ge
      refine ⟨w_tree, hw_tree_G, hw_len, ?_⟩
      rw [hdrop, hcard_eq]
      omega
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨α, hα_sum, j_nz, hj_nz⟩ := hli
      have hrel := imgFunc_rel_zero_spread hG hirr hdim hT hdeg α hα_sum
      have hα_ne : ∀ j : T.ImgIdx, α j ≠ 0 := by
        intro j h0
        exact hj_nz (hrel.2 ⟨j, h0⟩ j_nz)
      have hli_erase : LinearIndependent ℝ (fun j : {j : T.ImgIdx // j ≠ j_nz} => T.imgFunc j.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc ⟨j, hj⟩
        let γ : T.ImgIdx → ℝ := fun k => if h : k = j_nz then 0 else c ⟨k, h⟩
        have hγ_sum : ∑ k : T.ImgIdx, γ k • T.imgFunc k = 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun k => γ k • T.imgFunc k) (Finset.mem_univ j_nz)]
          have h0 : γ j_nz • T.imgFunc j_nz = 0 := by simp [γ]
          rw [h0, zero_add]
          have hsum_eq : ∑ k ∈ Finset.univ.erase j_nz, γ k • T.imgFunc k =
              ∑ k : {k : T.ImgIdx // k ≠ j_nz}, c k • T.imgFunc k.1 := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase j_nz)]
            refine Finset.sum_nbij'
              (fun k => ⟨k.1, fun h => (Finset.mem_erase.mp k.2).1 h⟩)
              (fun k => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ => rfl)
              (fun _ _ => rfl)
              (fun k _ => by
                have hkne : k.1 ≠ j_nz := (Finset.mem_erase.mp k.2).1
                simp only [γ, hkne, ↓reduceDIte])
          rw [hsum_eq, hc]
        have hγ0 := (imgFunc_rel_zero_spread hG hirr hdim hT hdeg γ hγ_sum).2 ⟨j_nz, by simp [γ]⟩ j
        simpa [γ, hj] using hγ0
      have hspan_all : Submodule.span ℝ (Set.range T.imgFunc) = ⊤ := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
          (W := Submodule.span ℝ (Set.range T.imgFunc))]
        have hco : (Submodule.span ℝ (Set.range T.imgFunc)).dualCoannihilator = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rw [Submodule.mem_bot]
          apply hsep
          intro j
          rw [Submodule.mem_dualCoannihilator] at hx
          exact hx (T.imgFunc j) (Submodule.subset_span ⟨j, rfl⟩)
        rw [hco, Submodule.dualAnnihilator_bot]
      have hspan_erase :
          Submodule.span ℝ (Set.range fun j : {j : T.ImgIdx // j ≠ j_nz} => T.imgFunc j.1) = ⊤ := by
        rw [eq_top_iff, ← hspan_all, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = j_nz
        · subst hj
          have hadd := (Finset.add_sum_erase Finset.univ (fun k => α k • T.imgFunc k)
            (Finset.mem_univ j)).trans hα_sum
          have heq_f : T.imgFunc j =
              (-(α j)⁻¹) • ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k := by
            have h1 : α j • T.imgFunc j = - ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k :=
              eq_neg_of_add_eq_zero_left hadd
            calc T.imgFunc j = (α j)⁻¹ • (α j • T.imgFunc j) := by
                  rw [smul_smul, inv_mul_cancel₀ hj_nz, one_smul]
              _ = (α j)⁻¹ • (-∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k) := by rw [h1]
              _ = (-(α j)⁻¹) • ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k := by
                  rw [smul_neg, ← neg_smul]
          rw [heq_f]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro k hk
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.ne_of_mem_erase hk⟩, rfl⟩)
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have b_er := Module.Basis.mk hli_erase (le_of_eq hspan_erase.symm)
      have hcard_er : Fintype.card {j : T.ImgIdx // j ≠ j_nz} = Module.finrank ℝ V := by
        rw [← Module.finrank_eq_card_basis b_er, Subspace.dual_finrank_eq]
      rw [Fintype.card_subtype_compl] at hcard_er
      have hsub1 : Fintype.card {x : T.ImgIdx // x = j_nz} = 1 := by simp
      rw [hsub1] at hcard_er
      have heval0 : evalWord w_tree = 0 := by
        ext v
        apply hsep
        intro y
        by_cases hyr : y = r
        · subst hyr
          have hsum_v : ∑ j : T.ImgIdx, α j * T.imgFunc j (evalWord w_tree v) = 0 := by
            have := congrArg (fun φ : Module.Dual ℝ V => φ (evalWord w_tree v)) hα_sum
            simpa using this
          rw [← Finset.add_sum_erase Finset.univ (fun j => α j * T.imgFunc j (evalWord w_tree v))
            (Finset.mem_univ y)] at hsum_v
          have hrest0 : ∑ j ∈ Finset.univ.erase y, α j * T.imgFunc j (evalWord w_tree v) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            rw [hw_tree_kill j (Finset.ne_of_mem_erase hj) v, mul_zero]
          rw [hrest0, add_zero] at hsum_v
          simpa using (mul_eq_zero.mp hsum_v).resolve_left (hα_ne y)
        · simp [hw_tree_kill y hyr v]
      refine ⟨w_tree, hw_tree_G, hw_len, ?_⟩
      rw [heval0, linRank, LinearMap.range_zero, finrank_bot, zero_add, hdrop]
      have hpos : 0 < Fintype.card T.ImgIdx := Fintype.card_pos
      omega

/-- **Invariant integer lattice & mod-2 lower bound** (Section 4, p. 5):
Under `∀ i, T.kerDeg i ≤ 2`, the `ℤ`-span `Λ` of signed normalized kernel vectors is a full
`G`-invariant lattice whose mod-2 reduction shows every `M ∈ GenMonoid G` satisfies
`dim V ≤ linRank M + treeRankDrop T` (i.e., `linRank M ≥ d - k`). -/
theorem mod2_lattice_rank_lower_bound
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (hdeg : ∀ i : T.KerIdx, T.kerDeg i ≤ 2) :
    ∀ M ∈ GenMonoid G, Module.finrank ℝ V ≤ linRank M + treeRankDrop T := by
  classical
  obtain ⟨_, ⟨j_any⟩, _⟩ := transverse_connected hG hirr hdim hT
  have : Nonempty T.ImgIdx := ⟨j_any⟩
  have hsep : ∀ x : V, (∀ j : T.ImgIdx, T.imgFunc j x = 0) → x = 0 :=
    sep_imgFunc_of_irred hG hirr hdim hT
  let Φ : V →ₗ[ℝ] (T.ImgIdx → ℝ) :=
    { toFun := fun x j => T.imgFunc j x
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hsep x (congrFun hx)
  have hcard_ge_dim : Module.finrank ℝ V ≤ Fintype.card T.ImgIdx := by
    have := LinearMap.finrank_range_of_inj hΦ_inj
    have hle := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_pi] at hle
    omega
  by_cases h1 : ∃ i : T.KerIdx, T.kerDeg i = 1
  · have hdrop : treeRankDrop T = Fintype.card T.ImgIdx := by simp [treeRankDrop, h1]
    intro M _
    rw [hdrop]
    omega
  · have hdrop : treeRankDrop T = Fintype.card T.ImgIdx - 1 := by simp [treeRankDrop, h1]
    have hdeg2_all : ∀ i : T.KerIdx, T.kerDeg i = 2 := by
      intro i
      obtain ⟨P, hPG, hP, hPk⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
      obtain ⟨i', j', hij', hker', _, _⟩ := exists_ker_img_of_corankOne hT hPG hP
      have hii' : i = i' := T.ker_distinct i i' (hPk.symm.trans hker')
      have hij : T.Adj i j' := hii' ▸ hij'
      have hpos : 0 < T.kerDeg i :=
        Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have hle := hdeg i
      have hne1 : T.kerDeg i ≠ 1 := fun hi1 => h1 ⟨i, hi1⟩
      omega
    by_cases hli : LinearIndependent ℝ T.imgFunc
    · have hcard_le : Fintype.card T.ImgIdx ≤ Module.finrank ℝ V := by
        have hle := hli.fintype_card_le_finrank
        rwa [Subspace.dual_finrank_eq] at hle
      have hcard_eq : Fintype.card T.ImgIdx = Module.finrank ℝ V := le_antisymm hcard_le hcard_ge_dim
      obtain ⟨u, f, hu_spec, hf_spec, h_signed, h_adj⟩ :=
        exists_signed_representatives hG hfin hirr hdim hT
      have hf_sep : ∀ x : V, (∀ j : T.ImgIdx, f j x = 0) → x = 0 := by
        intro x hx
        apply hsep x
        intro j
        have hker : T.imgFunc j x = 0 ↔ x ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.symm
        rw [hker, ← (hf_spec j).1, LinearMap.mem_ker]
        exact hx j
      have hcol_sum_even : ∀ i : T.KerIdx,
          (∑ j : T.ImgIdx, (if f j (u i) = 0 then (0 : ZMod 2) else 1)) = 0 := by
        intro i
        have hcard2 : (Finset.univ.filter fun j : T.ImgIdx => T.Adj i j).card = 2 := hdeg2_all i
        rw [Finset.card_eq_two] at hcard2
        obtain ⟨j₁, j₂, hj12, hpair⟩ := hcard2
        have hsum : ∑ j : T.ImgIdx, (if f j (u i) = 0 then (0 : ZMod 2) else 1) =
            (if f j₁ (u i) = 0 then (0 : ZMod 2) else 1) +
            (if f j₂ (u i) = 0 then (0 : ZMod 2) else 1) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => T.Adj i j)]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j => ¬ T.Adj i j),
              (if f j (u i) = 0 then (0 : ZMod 2) else 1) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            rw [Finset.mem_filter] at hj
            have h0 : f j (u i) = 0 := by by_contra hne; exact hj.2 ((h_adj i j).mp hne)
            simp [h0]
          rw [hzero, add_zero, hpair, Finset.sum_pair hj12]
        have h1_ne : f j₁ (u i) ≠ 0 := by
          apply (h_adj i j₁).mpr
          have hm : j₁ ∈ Finset.univ.filter (fun j => T.Adj i j) := by
            rw [hpair]; exact Finset.mem_insert_self _ _
          exact (Finset.mem_filter.mp hm).2
        have h2_ne : f j₂ (u i) ≠ 0 := by
          apply (h_adj i j₂).mpr
          have hm : j₂ ∈ Finset.univ.filter (fun j => T.Adj i j) := by
            rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.mem_filter.mp hm).2
        rw [hsum, if_neg h1_ne, if_neg h2_ne]
        decide
      let Λ : Submodule ℤ V := Submodule.span ℤ (Set.range u)
      have hΛ_inv : ∀ P ∈ G, ∀ x ∈ Λ, P x ∈ Λ := by
        intro P hPG x hx
        rcases hG P hPG with rfl | hP
        · simpa using hx
        · obtain ⟨iP, jP, hijP, hPker, hPrange, _⟩ := exists_ker_img_of_corankOne hT hPG hP
          have hfu : f jP (u iP) ≠ 0 := (h_adj iP jP).mpr hijP
          have hPker' : LinearMap.ker P = Submodule.span ℝ {u iP} := by
            rw [hPker, (hu_spec iP).1]
          have hPrange' : LinearMap.range P = LinearMap.ker (f jP) := by
            rw [hPrange, (hf_spec jP).1]
          have hPeq : P = rankOneProj (u iP) (f jP) hfu :=
            corankOne_eq_rankOneProj hP hfu hPker' hPrange'
          induction hx using Submodule.span_induction with
          | mem _ hmem =>
            obtain ⟨i, rfl⟩ := hmem
            rw [hPeq, rankOneProj_apply]
            have hui_mem : u i ∈ Λ := Submodule.subset_span ⟨i, rfl⟩
            have huip_mem : u iP ∈ Λ := Submodule.subset_span ⟨iP, rfl⟩
            rcases h_signed iP jP with h0 | h1p | hm1p
            · exact absurd h0 hfu
            · rcases h_signed i jP with h0' | h1' | hm1'
              · simp [h0', hui_mem]
              · simpa [h1p, h1'] using Λ.sub_mem hui_mem huip_mem
              · simpa [h1p, hm1'] using Λ.add_mem hui_mem huip_mem
            · rcases h_signed i jP with h0' | h1' | hm1'
              · simp [h0', hui_mem]
              · simpa [hm1p, h1'] using Λ.add_mem hui_mem huip_mem
              · simpa [hm1p, hm1'] using Λ.sub_mem hui_mem huip_mem
          | zero => simp
          | add a b _ _ ha hb => rw [map_add]; exact Λ.add_mem ha hb
          | smul z a _ ha =>
            change P (z • a) ∈ Λ
            rw [map_zsmul]
            exact Λ.smul_mem z ha
      have hΛ_inv_monoid : ∀ M ∈ GenMonoid G, ∀ x ∈ Λ, M x ∈ Λ := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem P hP => exact hΛ_inv P hP
        | one => intro x hx; simpa using hx
        | mul A B _ _ ihA ihB => intro x hx; rw [Module.End.mul_apply]; exact ihA _ (ihB x hx)
      have hΨ_int : ∀ x ∈ Λ, ∀ j : T.ImgIdx, ∃ z : ℤ, f j x = (z : ℝ) := by
        intro x hx j
        induction hx using Submodule.span_induction with
        | mem _ hmem =>
          obtain ⟨i, rfl⟩ := hmem
          rcases h_signed i j with h0 | h1p | hm1p
          · exact ⟨0, by simp [h0]⟩
          · exact ⟨1, by simp [h1p]⟩
          · exact ⟨-1, by simp [hm1p]⟩
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨za, hza⟩ := ha
          obtain ⟨zb, hzb⟩ := hb
          exact ⟨za + zb, by simp [map_add, hza, hzb]⟩
        | smul z a _ ha =>
          obtain ⟨za, hza⟩ := ha
          exact ⟨z * za, by
            change f j (z • a) = ((z * za : ℤ) : ℝ)
            rw [map_zsmul, zsmul_eq_mul, hza, Int.cast_mul]⟩
      let toZ : ∀ (x : Λ) (j : T.ImgIdx), ℤ := fun x j => Classical.choose (hΨ_int x.1 x.2 j)
      have htoZ : ∀ (x : Λ) (j : T.ImgIdx), ((toZ x j : ℤ) : ℝ) = f j x.1 :=
        fun x j => (Classical.choose_spec (hΨ_int x.1 x.2 j)).symm
      let ι_Λ : Λ →ₗ[ℤ] (T.ImgIdx → ℤ) :=
        { toFun := toZ
          map_add' := fun x y => by
            ext j
            apply Int.cast_injective (α := ℝ)
            simp only [Pi.add_apply, Int.cast_add, htoZ, Submodule.coe_add, map_add]
          map_smul' := fun c x => by
            ext j
            apply Int.cast_injective (α := ℝ)
            simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, RingHom.id_apply, Int.cast_mul,
              htoZ, SetLike.val_smul, map_zsmul] }
      have hι_spec : ∀ (x : Λ) (j : T.ImgIdx), ((ι_Λ x j : ℤ) : ℝ) = f j x.1 := htoZ
      have hι_inj : Function.Injective ι_Λ := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        apply Subtype.ext
        apply hf_sep
        intro j
        have := congrFun hx j
        rw [← hι_spec x j, this]
        simp
      let b_std : Module.Basis T.ImgIdx ℤ (T.ImgIdx → ℤ) := Pi.basisFun ℤ T.ImgIdx
      obtain ⟨n_Λ, b_Λ'⟩ := Submodule.basisOfPid b_std (LinearMap.range ι_Λ)
      let e_Λ : Λ ≃ₗ[ℤ] LinearMap.range ι_Λ := LinearEquiv.ofInjective ι_Λ hι_inj
      let b_Λ : Module.Basis (Fin n_Λ) ℤ Λ := b_Λ'.map e_Λ.symm
      have : Module.Free ℤ Λ := Module.Free.of_basis b_Λ
      have : Module.Finite ℤ Λ := Module.Finite.of_basis b_Λ
      have hΛ_rank_le : n_Λ ≤ Module.finrank ℝ V := by
        have hle := Submodule.finrank_le (LinearMap.range ι_Λ)
        rw [Module.finrank_eq_card_basis b_Λ', Fintype.card_fin,
          Module.finrank_fintype_fun_eq_card, hcard_eq] at hle
        exact hle
      have hΛ_span_top : Submodule.span ℝ (Λ : Set V) = ⊤ := by
        have hinv_top : ∀ P ∈ G, Submodule.map P (Submodule.span ℝ (Λ : Set V)) ≤
            Submodule.span ℝ (Λ : Set V) := by
          intro P hPG
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          intro x hx
          exact Submodule.subset_span (hΛ_inv P hPG x hx)
        rcases hirr.2 _ hinv_top with hbot | htop
        · exfalso
          obtain ⟨i₀⟩ := (transverse_connected hG hirr hdim hT).1
          have hmem : u i₀ ∈ Submodule.span ℝ (Λ : Set V) :=
            Submodule.subset_span (Submodule.subset_span ⟨i₀, rfl⟩)
          rw [hbot, Submodule.mem_bot] at hmem
          exact (hu_spec i₀).2 hmem
        · exact htop
      have hΛ_rank_ge : Module.finrank ℝ V ≤ n_Λ := by
        let φ : (Fin n_Λ → ℝ) →ₗ[ℝ] V :=
          { toFun := fun c => ∑ k : Fin n_Λ, c k • (b_Λ k).1
            map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun r x => by simp [smul_smul, Finset.smul_sum] }
        have hφ_surj : Function.Surjective φ := by
          rw [← LinearMap.range_eq_top, eq_top_iff, ← hΛ_span_top, Submodule.span_le]
          intro x hx
          have hmem_all : ∀ y : Λ, ∃ c : Fin n_Λ → ℤ, ∑ k : Fin n_Λ, c k • b_Λ k = y := by
            intro y
            have hy : y ∈ Submodule.span ℤ (Set.range b_Λ) := by
              rw [b_Λ.span_eq]; exact Submodule.mem_top
            induction hy using Submodule.span_induction with
            | mem _ hm =>
              obtain ⟨k, rfl⟩ := hm
              refine ⟨fun m => if m = k then 1 else 0, ?_⟩
              simp
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨ca, hca⟩ := ha
              obtain ⟨cb, hcb⟩ := hb
              exact ⟨ca + cb, by simp [add_smul, Finset.sum_add_distrib, hca, hcb]⟩
            | smul z a _ ha =>
              obtain ⟨ca, hca⟩ := ha
              exact ⟨fun k => z * ca k, by simp_rw [mul_smul, ← Finset.smul_sum, hca]⟩
          obtain ⟨c, hc⟩ := hmem_all ⟨x, hx⟩
          refine ⟨fun k => (c k : ℝ), ?_⟩
          have hc' := congrArg Subtype.val hc
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, zsmul_eq_mul,
            ← Int.cast_smul_eq_zsmul ℝ] using hc'
        have hle := LinearMap.finrank_range_le φ
        rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_fin_fun] at hle
        exact hle
      have hn_eq : n_Λ = Module.finrank ℝ V := le_antisymm hΛ_rank_le hΛ_rank_ge
      have : NeZero 2 := ⟨by decide⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let q : Λ →+ ModN Λ 2 := ModN.mkQ 2
      have hq_zero_iff : ∀ x : Λ, q x = 0 ↔ ∃ z : Λ, (2 : ℤ) • z = x := by
        intro x
        change Submodule.Quotient.mk x = 0 ↔ _
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨fun ⟨z, hz⟩ => ⟨z, by simpa [LinearMap.lsmul_apply] using hz⟩,
          fun ⟨z, hz⟩ => ⟨z, by simpa [LinearMap.lsmul_apply] using hz⟩⟩
      have hfin_mod : Module.finrank (ZMod 2) (ModN Λ 2) = Module.finrank ℝ V := by
        have b_mod : Module.Basis (Fin n_Λ) (ZMod 2) (ModN Λ 2) := ModN.basis b_Λ
        rw [Module.finrank_eq_card_basis b_mod, Fintype.card_fin, hn_eq]
      let φ_add : Λ →+ (T.ImgIdx → ZMod 2) :=
        { toFun := fun x j => (ι_Λ x j : ZMod 2)
          map_zero' := by ext j; simp
          map_add' := fun x y => by ext j; simp }
      let φ_mod : ModN Λ 2 →ₗ[ZMod 2] (T.ImgIdx → ZMod 2) :=
        (ModN.liftEquiv' (G := Λ) (H := T.ImgIdx → ZMod 2) (n := 2)).symm
          ⟨φ_add, fun x => by
            ext j
            simp only [nsmul_eq_mul, Pi.smul_apply, Pi.zero_apply]
            rw [ZMod.natCast_self, zero_mul]⟩
      let sumMod : (T.ImgIdx → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun w => ∑ j : T.ImgIdx, w j
          map_add' := fun x y => by simp [Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [Finset.mul_sum] }
      have hcomp_zero : sumMod.comp φ_mod = 0 := by
        apply LinearMap.ext
        intro v
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
        change sumMod (φ_add x) = 0
        have hsum_even : ∀ (y : V) (hy : y ∈ Λ),
            ∑ j : T.ImgIdx, (ι_Λ ⟨y, hy⟩ j : ZMod 2) = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem _ hmem =>
            obtain ⟨i, rfl⟩ := hmem
            have hcol_i := hcol_sum_even i
            have heq_j : ∀ j : T.ImgIdx,
                (ι_Λ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ j : ZMod 2) =
                  if f j (u i) = 0 then (0 : ZMod 2) else 1 := by
              intro j
              have hspec := hι_spec ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ j
              rcases h_signed i j with h0 | h1p | hm1p
              · have hz : ι_Λ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ j = 0 := by
                  apply Int.cast_injective (α := ℝ); rw [hspec, h0]; simp
                simp [h0, hz]
              · have hz : ι_Λ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ j = 1 := by
                  apply Int.cast_injective (α := ℝ); rw [hspec, h1p]; simp
                simp [h1p, hz]
              · have hz : ι_Λ ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩ j = -1 := by
                  apply Int.cast_injective (α := ℝ); rw [hspec, hm1p]; simp
                simp [hm1p, hz]
            simp_rw [heq_j]
            exact hcol_i
          | zero =>
            change ∑ j : T.ImgIdx, (ι_Λ 0 j : ZMod 2) = 0
            simp
          | add a b ha_mem hb_mem ha hb =>
            have h_add : (⟨a + b, Λ.add_mem ha_mem hb_mem⟩ : Λ) =
                ⟨a, ha_mem⟩ + ⟨b, hb_mem⟩ := rfl
            simp_rw [h_add, map_add, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib]
            rw [ha, hb, add_zero]
          | smul z a ha_mem ha =>
            have h_smul : (⟨z • a, Λ.smul_mem z ha_mem⟩ : Λ) = z • ⟨a, ha_mem⟩ := rfl
            simp_rw [h_smul, map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, ← Finset.mul_sum]
            rw [ha, mul_zero]
        exact hsum_even x.1 x.2
      have hker_nontriv : ∃ v₀ : ModN Λ 2, v₀ ≠ 0 ∧ φ_mod v₀ = 0 := by
        have hle_ker : LinearMap.range φ_mod ≤ LinearMap.ker sumMod := by
          rintro _ ⟨v, rfl⟩
          rw [LinearMap.mem_ker]
          exact congrArg (fun f : ModN Λ 2 →ₗ[ZMod 2] ZMod 2 => f v) hcomp_zero
        have hsurj : Function.Surjective sumMod := by
          intro c
          refine ⟨Pi.single j_any c, ?_⟩
          simp [sumMod]
        have hrn_sum := LinearMap.finrank_range_add_finrank_ker sumMod
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          Module.finrank_fintype_fun_eq_card, hcard_eq] at hrn_sum
        have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ_mod
        have hrange_le : Module.finrank (ZMod 2) (LinearMap.range φ_mod) ≤
            Module.finrank (ZMod 2) (LinearMap.ker sumMod) :=
          Submodule.finrank_mono hle_ker
        rw [hfin_mod] at hrn_φ
        have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker φ_mod) := by omega
        rw [Module.finrank_pos_iff] at hker_pos
        obtain ⟨⟨v₀, hv₀⟩, hv₀_ne⟩ := exists_ne (0 : LinearMap.ker φ_mod)
        exact ⟨v₀, fun h => hv₀_ne (Subtype.ext h), LinearMap.mem_ker.mp hv₀⟩
      obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := hker_nontriv
      obtain ⟨x₀, hx₀_eq⟩ := QuotientAddGroup.mk'_surjective _ v₀
      have hx₀_q : q x₀ = v₀ := hx₀_eq
      have hx₀_even : ∀ j : T.ImgIdx, (ι_Λ x₀ j : ZMod 2) = 0 := by
        intro j
        have h1 : φ_mod v₀ = φ_add x₀ := by
          rw [← hx₀_eq]
          rfl
        have h2 := congrFun (h1.symm.trans hv₀_ker) j
        exact h2
      have hcongr_2Λ : ∀ (y₁ y₂ : Λ), q y₁ = q y₂ → ∀ (P : Module.End ℝ V) (hP : P ∈ G),
          q ⟨P y₁.1, hΛ_inv P hP y₁.1 y₁.2⟩ = q ⟨P y₂.1, hΛ_inv P hP y₂.1 y₂.2⟩ := by
        intro y₁ y₂ hq P hP
        have hsub0 : q (y₁ - y₂) = 0 := by rw [map_sub, hq, sub_self]
        obtain ⟨z, hz⟩ := (hq_zero_iff (y₁ - y₂)).mp hsub0
        have hdiff_eq : (⟨P y₁.1, hΛ_inv P hP y₁.1 y₁.2⟩ : Λ) - ⟨P y₂.1, hΛ_inv P hP y₂.1 y₂.2⟩ =
            (2 : ℤ) • ⟨P z.1, hΛ_inv P hP z.1 z.2⟩ := by
          apply Subtype.ext
          have hyz : y₁.1 - y₂.1 = (2 : ℝ) • z.1 := by
            have := (congrArg Subtype.val hz).symm
            simpa [two_smul] using this
          calc P y₁.1 - P y₂.1 = P (y₁.1 - y₂.1) := (map_sub P y₁.1 y₂.1).symm
            _ = P ((2 : ℝ) • z.1) := by rw [hyz]
            _ = (2 : ℝ) • P z.1 := map_smul P (2 : ℝ) z.1
            _ = ((2 : ℤ) • ⟨P z.1, hΛ_inv P hP z.1 z.2⟩ : Λ).1 := by
              rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ]; norm_cast
        have hq0 : q (⟨P y₁.1, hΛ_inv P hP y₁.1 y₁.2⟩ - ⟨P y₂.1, hΛ_inv P hP y₂.1 y₂.2⟩) = 0 :=
          (hq_zero_iff _).mpr ⟨⟨P z.1, hΛ_inv P hP z.1 z.2⟩, hdiff_eq.symm⟩
        rwa [map_sub, sub_eq_zero] at hq0
      have hcongr_monoid : ∀ (M : Module.End ℝ V) (hM : M ∈ GenMonoid G) (y₁ y₂ : Λ), q y₁ = q y₂ →
          q ⟨M y₁.1, hΛ_inv_monoid M hM y₁.1 y₁.2⟩ =
            q ⟨M y₂.1, hΛ_inv_monoid M hM y₂.1 y₂.2⟩ := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem P hP => exact fun y₁ y₂ hq => hcongr_2Λ y₁ y₂ hq P hP
        | one => intro y₁ y₂ hq; simpa using hq
        | mul A B hA hB ihA ihB =>
          intro y₁ y₂ hq
          exact ihA ⟨B y₁.1, hΛ_inv_monoid B hB y₁.1 y₁.2⟩
            ⟨B y₂.1, hΛ_inv_monoid B hB y₂.1 y₂.2⟩ (ihB y₁ y₂ hq)
      intro M hMG
      have hM_fix : q ⟨M x₀.1, hΛ_inv_monoid M hMG x₀.1 x₀.2⟩ = v₀ := by
        induction hMG using Submonoid.closure_induction with
        | mem P hP =>
          rcases hG P hP with rfl | hPproj
          · simpa using hx₀_q
          · obtain ⟨iP, jP, hijP, hPker, hPrange, _⟩ := exists_ker_img_of_corankOne hT hP hPproj
            have hfu : f jP (u iP) ≠ 0 := (h_adj iP jP).mpr hijP
            have hPker' : LinearMap.ker P = Submodule.span ℝ {u iP} := by
              rw [hPker, (hu_spec iP).1]
            have hPrange' : LinearMap.range P = LinearMap.ker (f jP) := by
              rw [hPrange, (hf_spec jP).1]
            have hPeq : P = rankOneProj (u iP) (f jP) hfu :=
              corankOne_eq_rankOneProj hPproj hfu hPker' hPrange'
            have heven_jP : (ι_Λ x₀ jP : ZMod 2) = 0 := hx₀_even jP
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at heven_jP
            obtain ⟨k, hk⟩ := heven_jP
            have hfjP : f jP x₀.1 = (2 : ℝ) * (k : ℝ) := by
              rw [← hι_spec x₀ jP, hk]; push_cast; ring
            let u_iP : Λ := ⟨u iP, Submodule.subset_span ⟨iP, rfl⟩⟩
            have hPx0 : P x₀.1 = x₀.1 - (f jP x₀.1 / f jP (u iP)) • u iP := by
              rw [hPeq, rankOneProj_apply]
            have hq_diff : q (⟨P x₀.1, hΛ_inv P hP x₀.1 x₀.2⟩ - x₀) = 0 := by
              rw [hq_zero_iff]
              rcases h_signed iP jP with h0 | h1p | hm1p
              · exact absurd h0 hfu
              · refine ⟨(-k) • u_iP, ?_⟩
                apply Subtype.ext
                change ((2 : ℤ) • ((-k) • u_iP) : Λ).1 = P x₀.1 - x₀.1
                rw [SetLike.val_smul, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ,
                  ← Int.cast_smul_eq_zsmul ℝ, hPx0, hfjP, h1p]
                simp only [u_iP, Int.cast_neg, div_one, sub_sub_cancel_left]
                rw [smul_smul, ← neg_smul]
                congr 1; push_cast; ring
              · refine ⟨k • u_iP, ?_⟩
                apply Subtype.ext
                change ((2 : ℤ) • (k • u_iP) : Λ).1 = P x₀.1 - x₀.1
                rw [SetLike.val_smul, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ,
                  ← Int.cast_smul_eq_zsmul ℝ, hPx0, hfjP, hm1p]
                simp only [u_iP, div_neg, div_one, neg_smul, sub_neg_eq_add, add_sub_cancel_left]
                rw [smul_smul]
                norm_cast
            rw [map_sub, sub_eq_zero] at hq_diff
            exact hq_diff.trans hx₀_q
        | one => simpa using hx₀_q
        | mul A B hA hB ihA ihB =>
          have h1 : q ⟨(A * B) x₀.1, hΛ_inv_monoid (A * B) ((GenMonoid G).mul_mem hA hB) x₀.1 x₀.2⟩ =
              q ⟨A (B x₀.1), hΛ_inv_monoid A hA (B x₀.1) (hΛ_inv_monoid B hB x₀.1 x₀.2)⟩ := rfl
          rw [h1, hcongr_monoid A hA ⟨B x₀.1, hΛ_inv_monoid B hB x₀.1 x₀.2⟩ x₀ (ihB.trans hx₀_q.symm)]
          exact ihA
      have hM_ne_zero : M ≠ 0 := by
        intro hM0
        have hzero : (⟨M x₀.1, hΛ_inv_monoid M hMG x₀.1 x₀.2⟩ : Λ) = 0 := by
          apply Subtype.ext
          simp [hM0]
        rw [hzero, map_zero] at hM_fix
        exact hv₀_ne hM_fix.symm
      have hrank_pos : 1 ≤ linRank M := by
        by_contra h0
        have hr0 : linRank M = 0 := by omega
        have hbot : LinearMap.range M = ⊥ := Submodule.finrank_eq_zero.mp hr0
        apply hM_ne_zero
        ext x
        have hx : M x ∈ LinearMap.range M := ⟨x, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx
        exact hx
      omega
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨α, hα_sum, j_nz, hj_nz⟩ := hli
      have hrel := imgFunc_rel_zero_spread hG hirr hdim hT hdeg α hα_sum
      have hα_ne : ∀ j : T.ImgIdx, α j ≠ 0 := fun j h0 => hj_nz (hrel.2 ⟨j, h0⟩ j_nz)
      have hli_erase : LinearIndependent ℝ (fun j : {j : T.ImgIdx // j ≠ j_nz} => T.imgFunc j.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc ⟨j, hj⟩
        let γ : T.ImgIdx → ℝ := fun k => if h : k = j_nz then 0 else c ⟨k, h⟩
        have hγ_sum : ∑ k : T.ImgIdx, γ k • T.imgFunc k = 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun k => γ k • T.imgFunc k) (Finset.mem_univ j_nz)]
          have h0 : γ j_nz • T.imgFunc j_nz = 0 := by simp [γ]
          rw [h0, zero_add]
          have hsum_eq : ∑ k ∈ Finset.univ.erase j_nz, γ k • T.imgFunc k =
              ∑ k : {k : T.ImgIdx // k ≠ j_nz}, c k • T.imgFunc k.1 := by
            rw [← Finset.sum_coe_sort (Finset.univ.erase j_nz)]
            refine Finset.sum_nbij'
              (fun k => ⟨k.1, fun h => (Finset.mem_erase.mp k.2).1 h⟩)
              (fun k => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ => rfl)
              (fun _ _ => rfl)
              (fun k _ => by
                have hkne : k.1 ≠ j_nz := (Finset.mem_erase.mp k.2).1
                simp only [γ, hkne, ↓reduceDIte])
          rw [hsum_eq, hc]
        have hγ0 := (imgFunc_rel_zero_spread hG hirr hdim hT hdeg γ hγ_sum).2 ⟨j_nz, by simp [γ]⟩ j
        simpa [γ, hj] using hγ0
      have hspan_all : Submodule.span ℝ (Set.range T.imgFunc) = ⊤ := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq
          (W := Submodule.span ℝ (Set.range T.imgFunc))]
        have hco : (Submodule.span ℝ (Set.range T.imgFunc)).dualCoannihilator = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rw [Submodule.mem_bot]
          apply hsep
          intro j
          rw [Submodule.mem_dualCoannihilator] at hx
          exact hx (T.imgFunc j) (Submodule.subset_span ⟨j, rfl⟩)
        rw [hco, Submodule.dualAnnihilator_bot]
      have hspan_erase :
          Submodule.span ℝ (Set.range fun j : {j : T.ImgIdx // j ≠ j_nz} => T.imgFunc j.1) = ⊤ := by
        rw [eq_top_iff, ← hspan_all, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = j_nz
        · subst hj
          have hadd := (Finset.add_sum_erase Finset.univ (fun k => α k • T.imgFunc k)
            (Finset.mem_univ j)).trans hα_sum
          have heq_f : T.imgFunc j =
              (-(α j)⁻¹) • ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k := by
            have h1 : α j • T.imgFunc j = - ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k :=
              eq_neg_of_add_eq_zero_left hadd
            calc T.imgFunc j = (α j)⁻¹ • (α j • T.imgFunc j) := by
                  rw [smul_smul, inv_mul_cancel₀ hj_nz, one_smul]
              _ = (α j)⁻¹ • (-∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k) := by rw [h1]
              _ = (-(α j)⁻¹) • ∑ k ∈ Finset.univ.erase j, α k • T.imgFunc k := by
                  rw [smul_neg, ← neg_smul]
          rw [heq_f]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro k hk
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, Finset.ne_of_mem_erase hk⟩, rfl⟩)
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have b_er := Module.Basis.mk hli_erase (le_of_eq hspan_erase.symm)
      have hcard_er : Fintype.card {j : T.ImgIdx // j ≠ j_nz} = Module.finrank ℝ V := by
        rw [← Module.finrank_eq_card_basis b_er, Subspace.dual_finrank_eq]
      rw [Fintype.card_subtype_compl] at hcard_er
      have hsub1 : Fintype.card {x : T.ImgIdx // x = j_nz} = 1 := by simp
      rw [hsub1] at hcard_er
      intro M _
      rw [hdrop]
      omega

omit [FiniteDimensional ℝ V] in
private lemma dualEnd_rankOneProj_aux {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0) :
    dualEnd (rankOneProj u f hfu) =
      rankOneProj f (Module.Dual.eval ℝ V u) (by simpa using hfu) := by
  ext g x
  simp only [dualEnd_apply, rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
    Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  ring

omit [FiniteDimensional ℝ V] in
private lemma ker_eq_ker_smul_aux {f g : Module.Dual ℝ V} (hf : f ≠ 0)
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

omit [FiniteDimensional ℝ V] in
private lemma span_eval_ker_eq_aux {u v : V} (hu : u ≠ 0)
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

omit [FiniteDimensional ℝ V] in
private lemma span_smul_singleton_eq_aux {W : Type*} [AddCommGroup W] [Module ℝ W]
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

/-- **Irreducible optimal word length** (Section 4):
In a finite irreducible corank-one projection monoid on `V` (`dim V ≥ 1`), there is a word `w`
in `G` of length `dim V - minRank G` attaining `minRank G`. -/
theorem irreducible_optimal_word_length
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G) :
    ∃ w : List (Module.End ℝ V),
      (∀ P ∈ w, P ∈ G) ∧
      w.length + minRank G = Module.finrank ℝ V ∧
      linRank (evalWord w) = minRank G := by
  classical
  have : Nontrivial V := hirr.1
  have hdim_pos : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  rcases eq_or_lt_of_le hdim_pos with hdim1 | hdim_gt1
  · by_cases hex : ∃ P ∈ G, IsCorankOneProj P
    · obtain ⟨P, hPG, hPproj⟩ := hex
      have hrank0 : linRank P = 0 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker P
        change linRank P + Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ V at hrn
        rw [hPproj.2, ← hdim1] at hrn
        omega
      have hmin0 : minRank G = 0 := by
        have hle := minRank_le (Submonoid.subset_closure hPG)
        rw [hrank0] at hle
        omega
      refine ⟨[P], fun Q hQ => ?_, ?_, ?_⟩
      · rw [List.mem_singleton.mp hQ]; exact hPG
      · simp [hmin0, ← hdim1]
      · simp [hrank0, hmin0]
    · have hG1 : ∀ P ∈ G, P = 1 := fun P hP => (hG P hP).resolve_right fun h => hex ⟨P, hP, h⟩
      have hM1 : ∀ M ∈ GenMonoid G, M = 1 := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem P hP => exact hG1 P hP
        | one => rfl
        | mul A B _ _ ihA ihB => rw [ihA, ihB, mul_one]
      have hmin1 : minRank G = 1 := by
        obtain ⟨M, hM, hMeq⟩ := exists_mem_genMonoid_linRank_eq_minRank G
        rw [hM1 M hM, linRank_one, ← hdim1] at hMeq
        exact hMeq.symm
      refine ⟨[], fun _ h => by simp at h, ?_, ?_⟩
      · simp [hmin1, ← hdim1]
      · simp [linRank_one, ← hdim1, hmin1]
  · have hdim : 2 ≤ Module.finrank ℝ V := hdim_gt1
    have hGfin : G.Finite := hfin.subset fun P hP => Submonoid.subset_closure hP
    obtain ⟨T, hT⟩ := exists_transverseGraph hGfin hG
    have hkernel_side : ∀ {W : Type _} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        {H : Set (Module.End ℝ W)}
        (hH : ∀ P ∈ H, IsAllowedGen P)
        (hHfin : Set.Finite (GenMonoid H : Set (Module.End ℝ W)))
        (hHirr : IsIrreducibleAct H)
        (hHdim : 2 ≤ Module.finrank ℝ W)
        {TH : TransverseGraph W} (hTH : IsTransverseGraphOf TH H)
        (hHdeg : ∀ i : TH.KerIdx, TH.kerDeg i ≤ 2),
        ∃ w : List (Module.End ℝ W),
          (∀ P ∈ w, P ∈ H) ∧
          w.length + minRank H = Module.finrank ℝ W ∧
          linRank (evalWord w) = minRank H := by
      intro W _ _ _ H hH hHfin hHirr hHdim TH hTH hHdeg
      obtain ⟨w, hw_mem, hw_len, hw_rank⟩ :=
        exists_tree_word_rank_sub_k hH hHfin hHirr hHdim hTH hHdeg
      have hlower := mod2_lattice_rank_lower_bound hH hHfin hHirr hHdim hTH hHdeg
      have hw_gen : ∀ P ∈ w, P ∈ H := fun P hP => (hw_mem P hP).1
      have hw_M : evalWord w ∈ GenMonoid H := evalWord_mem_genMonoid hw_gen
      obtain ⟨M₀, hM0, hM0_rank⟩ := exists_mem_genMonoid_linRank_eq_minRank H
      have h1 : linRank (evalWord w) ≤ minRank H := by
        have hM0_lb := hlower M₀ hM0
        rw [hM0_rank] at hM0_lb
        omega
      have h2 : minRank H ≤ linRank (evalWord w) := minRank_le hw_M
      have heq : linRank (evalWord w) = minRank H := le_antisymm h1 h2
      refine ⟨w, hw_gen, ?_, heq⟩
      omega
    rcases lemma_2_one_side_degree_le_two hG hfin hirr hdim hT with hker_deg | himg_deg
    · exact hkernel_side hG hfin hirr hdim hT hker_deg
    · let T' : TransverseGraph (Module.Dual ℝ V) :=
        { KerIdx := T.ImgIdx
          ImgIdx := T.KerIdx
          kerFin := T.imgFin
          imgFin := T.kerFin
          kerDec := T.imgDec
          imgDec := T.kerDec
          kerVec := T.imgFunc
          imgFunc := fun i => Module.Dual.eval ℝ V (T.kerVec i)
          kerVec_ne_zero := T.imgFunc_ne_zero
          imgFunc_ne_zero := fun i h => T.kerVec_ne_zero i
            (Module.eval_apply_injective ℝ (by ext g; simpa using congrArg (fun φ => φ g) h))
          ker_distinct := fun j₁ j₂ hspan => by
            apply T.img_distinct j₁ j₂
            have hker : ∀ j : T.ImgIdx, LinearMap.ker (T.imgFunc j) =
                (Submodule.span ℝ {T.imgFunc j}).dualCoannihilator := by
              intro j; ext x
              simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator,
                Submodule.mem_span_singleton]
              exact ⟨fun hx _ ⟨c, hc⟩ => by rw [← hc]; simp [hx],
                fun h => h (T.imgFunc j) ⟨1, one_smul _ _⟩⟩
            rw [hker j₁, hker j₂, hspan]
          img_distinct := fun i₁ i₂ hker => by
            apply T.ker_distinct i₁ i₂
            have hsp : ∀ i : T.KerIdx, Submodule.span ℝ {T.kerVec i} =
                (LinearMap.ker (Module.Dual.eval ℝ V (T.kerVec i))).dualCoannihilator := by
              intro i
              rw [← Subspace.dualAnnihilator_dualCoannihilator_eq
                (W := Submodule.span ℝ {T.kerVec i})]
              congr 1; ext g
              simp only [Submodule.mem_dualAnnihilator, Submodule.mem_span_singleton,
                LinearMap.mem_ker, Module.Dual.eval_apply]
              exact ⟨fun h => h (T.kerVec i) ⟨1, one_smul _ _⟩,
                fun h _ ⟨c, hc⟩ => by rw [← hc]; simp [h]⟩
            rw [hsp i₁, hsp i₂, hker] }
      have hG' : ∀ Q ∈ dualSet G, IsAllowedGen Q := by
        rintro Q ⟨P, hP, rfl⟩
        exact dualEnd_isAllowedGen (hG P hP)
      have hfin' : Set.Finite (GenMonoid (dualSet G) : Set (Module.End ℝ (Module.Dual ℝ V))) := by
        have himg_eq : (GenMonoid (dualSet G) : Set (Module.End ℝ (Module.Dual ℝ V))) =
            dualEnd '' (GenMonoid G : Set (Module.End ℝ V)) := by
          ext Q
          constructor
          · intro hQ
            obtain ⟨w', hw', rfl⟩ := exists_word_of_mem_genMonoid hQ
            have hlift : ∃ w : List (Module.End ℝ V), (∀ P ∈ w, P ∈ G) ∧ w.map dualEnd = w' := by
              clear hQ
              induction w' with
              | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
              | cons Q' w' ih =>
                obtain ⟨P, hPG, rfl⟩ := hw' Q' List.mem_cons_self
                obtain ⟨w, hw, hwmap⟩ := ih (fun R hR => hw' R (List.mem_cons_of_mem _ hR))
                exact ⟨P :: w, fun R hR => by
                  rcases List.mem_cons.mp hR with rfl | hR'
                  · exact hPG
                  · exact hw R hR',
                  by simp [hwmap]⟩
            obtain ⟨w, hwG, rfl⟩ := hlift
            refine ⟨evalWord w.reverse, evalWord_mem_genMonoid fun P hP =>
              hwG P (List.mem_reverse.mp hP), ?_⟩
            rw [dualEnd_evalWord, List.reverse_reverse]
          · rintro ⟨M, hM, rfl⟩
            exact mem_genMonoid_dualSet_iff.mpr hM
        rw [himg_eq]
        exact hfin.image dualEnd
      have hirr' : IsIrreducibleAct (dualSet G) := (isIrreducibleAct_dualSet_iff G).mpr hirr
      have hdim' : 2 ≤ Module.finrank ℝ (Module.Dual ℝ V) := by
        rw [Subspace.dual_finrank_eq]; exact hdim
      have hnot_one_proj : ¬ IsCorankOneProj (dualEnd (1 : Module.End ℝ V)) := by
        intro hQ
        have hrk := hQ.2
        rw [dualEnd_one, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot] at hrk
        exact absurd hrk (by decide)
      have hT' : IsTransverseGraphOf T' (dualSet G) := by
        constructor
        · intro L
          constructor
          · rintro ⟨Q, ⟨P, hPG, rfl⟩, hQproj, rfl⟩
            have hPproj : IsCorankOneProj P := by
              rcases hG P hPG with rfl | hP'
              · exact absurd hQproj hnot_one_proj
              · exact hP'
            obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
            have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
            have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
            have hdual : dualEnd P =
                rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
              rw [hP', dualEnd_rankOneProj_aux hne]
            have hOcc : OccurringImageHyperplane G (LinearMap.ker f₁) :=
              ⟨P, hPG, hPproj, by rw [hP', rankOneProj_range]⟩
            obtain ⟨j, hj⟩ := (hT.2 (LinearMap.ker f₁)).mp hOcc
            refine ⟨j, ?_⟩
            rw [hdual, rankOneProj_ker]
            have hf0 : f₁ ≠ 0 := fun h => hne (by simp [h])
            obtain ⟨c, hc0, hc_eq⟩ := ker_eq_ker_smul_aux hf0 hj.symm
            change Submodule.span ℝ {T.imgFunc j} = Submodule.span ℝ {f₁}
            rw [hc_eq]
            exact span_smul_singleton_eq_aux hc0 f₁
          · rintro ⟨j, rfl⟩
            obtain ⟨P, hPG, hPproj, hPrange⟩ := (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩
            refine ⟨dualEnd P, ⟨P, hPG, rfl⟩, dualEnd_isCorankOneProj hPproj, ?_⟩
            obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
            have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
            have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
            have hdual : dualEnd P =
                rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
              rw [hP', dualEnd_rankOneProj_aux hne]
            have hker_eq : LinearMap.ker f₁ = LinearMap.ker (T.imgFunc j) := by
              rw [← rankOneProj_range u₁ f₁ hne, ← hP', hPrange]
            have hf0 : f₁ ≠ 0 := fun h => hne (by simp [h])
            obtain ⟨c, hc0, hc_eq⟩ := ker_eq_ker_smul_aux hf0 hker_eq
            change LinearMap.ker (dualEnd P) = Submodule.span ℝ {T.imgFunc j}
            rw [hdual, rankOneProj_ker, hc_eq]
            exact (span_smul_singleton_eq_aux hc0 f₁).symm
        · intro H
          constructor
          · rintro ⟨Q, ⟨P, hPG, rfl⟩, hQproj, rfl⟩
            have hPproj : IsCorankOneProj P := by
              rcases hG P hPG with rfl | hP'
              · exact absurd hQproj hnot_one_proj
              · exact hP'
            obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
            have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
            have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
            have hdual : dualEnd P =
                rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
              rw [hP', dualEnd_rankOneProj_aux hne]
            have hOcc : OccurringKernelLine G (Submodule.span ℝ {u₁}) :=
              ⟨P, hPG, hPproj, by rw [hP', rankOneProj_ker]⟩
            obtain ⟨i, hi⟩ := (hT.1 (Submodule.span ℝ {u₁})).mp hOcc
            refine ⟨i, ?_⟩
            rw [hdual, rankOneProj_range]
            exact span_eval_ker_eq_aux (T.kerVec_ne_zero i) hi
          · rintro ⟨i, rfl⟩
            obtain ⟨P, hPG, hPproj, hPker⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
            refine ⟨dualEnd P, ⟨P, hPG, rfl⟩, dualEnd_isCorankOneProj hPproj, ?_⟩
            obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
            have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
            have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
            have hdual : dualEnd P =
                rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
              rw [hP', dualEnd_rankOneProj_aux hne]
            rw [hdual, rankOneProj_range]
            have hsp : Submodule.span ℝ {u₁} = Submodule.span ℝ {T.kerVec i} := by
              rw [← rankOneProj_ker u₁ f₁ hne, ← hP', hPker]
            have hu0 : u₁ ≠ 0 := fun h => hne (by simp [h])
            exact span_eval_ker_eq_aux hu0 hsp
      have hker_deg' : ∀ j : T'.KerIdx, T'.kerDeg j ≤ 2 := by
        intro j
        have hEq : (Finset.univ.filter fun i : T'.ImgIdx => T'.Adj j i) =
            Finset.univ.filter (fun i : T.KerIdx => T.Adj i j) := by
          ext i; simp [T', TransverseGraph.Adj]; rfl
        unfold TransverseGraph.kerDeg
        rw [hEq]
        exact himg_deg j
      obtain ⟨w', hw', hlen', hrank'⟩ := hkernel_side hG' hfin' hirr' hdim' hT' hker_deg'
      have hlift : ∃ w : List (Module.End ℝ V), (∀ P ∈ w, P ∈ G) ∧ w.map dualEnd = w' := by
        clear hlen' hrank'
        induction w' with
        | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
        | cons Q w' ih =>
          obtain ⟨P, hPG, rfl⟩ := hw' Q List.mem_cons_self
          obtain ⟨w, hw, hwmap⟩ := ih (fun R hR => hw' R (List.mem_cons_of_mem _ hR))
          exact ⟨P :: w, fun R hR => by
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact hPG
            · exact hw R hR',
            by simp [hwmap]⟩
      obtain ⟨w, hwG, hmap⟩ := hlift
      refine ⟨w.reverse, fun P hP => hwG P (List.mem_reverse.mp hP), ?_, ?_⟩
      · rw [List.length_reverse, show w.length = w'.length from by rw [← hmap, List.length_map]]
        rw [minRank_dualSet, Subspace.dual_finrank_eq] at hlen'
        exact hlen'
      · rw [← linRank_dualEnd (evalWord w.reverse), dualEnd_evalWord, List.reverse_reverse, hmap,
          hrank', minRank_dualSet]

end TreeAndLattice

section ClassificationAndFiniteness

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma isSubmonoidEquivalent_mono {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {G : Set (Module.End ℝ V₁)} {H : Set (Module.End ℝ V₂)}
    (e : V₁ ≃ₗ[ℝ] V₂) (he : ∀ P ∈ G, e.conjRingEquiv P ∈ GenMonoid H) :
    IsSubmonoidEquivalent G H := by
  refine ⟨e, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  induction hM using Submonoid.closure_induction with
  | mem P hP => exact he P hP
  | one =>
    rw [map_one]
    exact (GenMonoid H).one_mem
  | mul A B _ _ ihA ihB =>
    rw [map_mul]
    exact (GenMonoid H).mul_mem ihA ihB

private lemma sparse_signed_kernel_classification
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (hdeg : ∀ i : T.KerIdx, T.kerDeg i ≤ 2)
    (u : T.KerIdx → V) (f : T.ImgIdx → Module.Dual ℝ V)
    (hu_spec : ∀ i, Submodule.span ℝ {u i} = Submodule.span ℝ {T.kerVec i} ∧ u i ≠ 0)
    (hf_spec : ∀ j, LinearMap.ker (f j) = LinearMap.ker (T.imgFunc j) ∧ f j ≠ 0)
    (h_signed : ∀ i j, f j (u i) = 0 ∨ f j (u i) = 1 ∨ f j (u i) = -1) :
    IsSubmonoidEquivalent G (ModelA (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent G (ModelB2 (Module.finrank ℝ V)) := by
  classical
  have h_adj : ∀ i j, f j (u i) ≠ 0 ↔ T.Adj i j := by
    intro i j
    have hui_mem : u i ∈ Submodule.span ℝ {T.kerVec i} := by
      rw [← (hu_spec i).1]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hui_mem
    have hc0 : c ≠ 0 := fun h0 => (hu_spec i).2 (by rw [← hc, h0, zero_smul])
    have h1 : f j (u i) ≠ 0 ↔ u i ∉ LinearMap.ker (f j) := by simp [LinearMap.mem_ker]
    have h2 : T.Adj i j ↔ T.kerVec i ∉ LinearMap.ker (T.imgFunc j) := by
      simp [TransverseGraph.Adj, LinearMap.mem_ker]
    rw [h1, h2, (hf_spec j).1, ← hc, LinearMap.mem_ker, LinearMap.mem_ker, map_smul, smul_eq_mul,
      mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨hc0, h⟩⟩
  obtain ⟨⟨i_any⟩, ⟨j_any⟩, hconn⟩ := transverse_connected hG hirr hdim hT
  have : Nonempty T.KerIdx := ⟨i_any⟩
  have : Nonempty T.ImgIdx := ⟨j_any⟩
  have hsep : ∀ x : V, (∀ j : T.ImgIdx, f j x = 0) → x = 0 := by
    let K : Submodule ℝ V :=
      { carrier := {x | ∀ j : T.ImgIdx, f j x = 0}
        add_mem' := fun hx hy j => by simp [hx j, hy j]
        zero_mem' := fun j => by simp
        smul_mem' := fun c x hx j => by simp [hx j] }
    have hK_inv : ∀ P ∈ G, Submodule.map P K ≤ K := by
      intro P hPG
      rcases hG P hPG with rfl | hP
      · rw [Module.End.one_eq_id, Submodule.map_id]
      · obtain ⟨_, jP, _, _, hPrange, _⟩ := exists_ker_img_of_corankOne hT hPG hP
        obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
        have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
        have hP' : P = rankOneProj u' f' hne := hPeq hne
        have hf_ker : LinearMap.ker (f jP) = LinearMap.ker f' := by
          rw [(hf_spec jP).1, ← hPrange, hP', rankOneProj_range]
        rw [Submodule.map_le_iff_le_comap]
        intro x hx
        rw [Submodule.mem_comap]
        have hfx : f' x = 0 := by
          rw [← LinearMap.mem_ker, ← hf_ker, LinearMap.mem_ker]; exact hx jP
        rwa [hP', rankOneProj_apply_of_ker hne hfx]
    rcases hirr.2 K hK_inv with hbot | htop
    · intro x hx; exact (Submodule.mem_bot ℝ).mp (hbot ▸ (hx : x ∈ K))
    · exfalso
      obtain ⟨P, hPG, hP, hPr⟩ := (hT.2 (LinearMap.ker (T.imgFunc j_any))).mpr ⟨j_any, rfl⟩
      obtain ⟨i, j', hij', _, hrange', _⟩ := exists_ker_img_of_corankOne hT hPG hP
      have hj' : j' = j_any := T.img_distinct j' j_any (hrange'.symm.trans hPr)
      have hmem : u i ∈ K := htop ▸ Submodule.mem_top
      exact ((h_adj i j_any).mpr (hj' ▸ hij')) (hmem j_any)
  have hP_signed : ∀ {P : Module.End ℝ V}, P ∈ G → IsCorankOneProj P →
      ∃ iP jP, ∃ hne : f jP (u iP) ≠ 0, P = rankOneProj (u iP) (f jP) hne ∧
        (f jP (u iP) = 1 ∨ f jP (u iP) = -1) := by
    intro P hPG hP
    obtain ⟨iP, jP, hij, hPker, hPrange, _⟩ := exists_ker_img_of_corankOne hT hPG hP
    have hne : f jP (u iP) ≠ 0 := (h_adj iP jP).mpr hij
    have hpm : f jP (u iP) = 1 ∨ f jP (u iP) = -1 := by
      rcases h_signed iP jP with h0 | h1 | hm1
      · exact absurd h0 hne
      · exact Or.inl h1
      · exact Or.inr hm1
    obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
    have hne' : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
    have hP' : P = rankOneProj u' f' hne' := hPeq hne'
    have hu_mem : u' ∈ Submodule.span ℝ {u iP} := by
      rw [(hu_spec iP).1, ← hPker, hP', rankOneProj_ker]
      exact Submodule.subset_span (Set.mem_singleton u')
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hc0 : c ≠ 0 := fun h => hne' (by rw [← hc, h, zero_smul, map_zero])
    have hf_ker : LinearMap.ker (f jP) = LinearMap.ker f' := by
      rw [(hf_spec jP).1, ← hPrange, hP', rankOneProj_range]
    have hf_prop : ∃ d : ℝ, d ≠ 0 ∧ f' = d • f jP := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, f jP x₀ ≠ 0 := by
        by_contra h; push Not at h; exact (hf_spec jP).2 (LinearMap.ext h)
      refine ⟨f' x₀ / f jP x₀, div_ne_zero (fun h0 => hx₀ ?_) hx₀, ?_⟩
      · rw [← LinearMap.mem_ker, hf_ker, LinearMap.mem_ker]; exact h0
      · ext y
        have hy0 : f jP (f jP x₀ • y - f jP y • x₀) = 0 := by
          simp [map_sub, map_smul, smul_eq_mul, mul_comm]
        have hy1 : f' (f jP x₀ • y - f jP y • x₀) = 0 := by
          rw [← LinearMap.mem_ker, ← hf_ker, LinearMap.mem_ker]; exact hy0
        simp only [map_sub, map_smul, smul_eq_mul, LinearMap.smul_apply] at hy1 ⊢
        field_simp [hx₀]; linarith
    obtain ⟨d, hd0, hd_eq⟩ := hf_prop
    refine ⟨iP, jP, hne, ?_, hpm⟩
    have hne1 : (d • f jP) (c • u iP) ≠ 0 := by
      simp [map_smul, smul_eq_mul, hc0, hd0, hne]
    have hne2 : (d • f jP) (u iP) ≠ 0 := by
      simp [hd0, hne]
    have hP'' : P = rankOneProj (c • u iP) (d • f jP) hne1 := by
      ext x
      rw [hP', rankOneProj_apply, rankOneProj_apply, ← hc, hd_eq]
    rw [hP'', rankOneProj_smul_left hne2 hc0 hne1, rankOneProj_smul_right hne hd0 hne2]
  let Φ : V →ₗ[ℝ] (T.ImgIdx → ℝ) :=
    { toFun := fun x j => f j x
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hsep x (congrFun hx)
  have hrel_abs : ∀ (α : T.ImgIdx → ℝ), (∑ j : T.ImgIdx, α j • f j = 0) →
      (∀ i : T.KerIdx, T.kerDeg i = 1 → ∀ j, T.Adj i j → α j = 0) ∧
      (∀ i : T.KerIdx, ∀ j₁ j₂ : T.ImgIdx, T.Adj i j₁ → T.Adj i j₂ →
        α j₁ * f j₁ (u i) + α j₂ * f j₂ (u i) = 0 ∨ j₁ = j₂) := by
    intro α hα
    have hcol : ∀ i : T.KerIdx, ∑ j : T.ImgIdx, α j * f j (u i) = 0 := by
      intro i
      have := congrArg (fun φ : Module.Dual ℝ V => φ (u i)) hα
      simpa using this
    constructor
    · intro i hi1 j hij
      have hcard : (Finset.univ.filter fun j₀ : T.ImgIdx => T.Adj i j₀).card = 1 := hi1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨j₀, hj₀⟩ := hcard
      have hj_eq : j = j₀ := by
        have hm : j ∈ Finset.univ.filter (fun j₀ : T.ImgIdx => T.Adj i j₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        rw [hj₀, Finset.mem_singleton] at hm; exact hm
      subst hj_eq
      have hsum : ∑ k : T.ImgIdx, α k * f k (u i) = α j * f j (u i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => T.Adj i k)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ T.Adj i k), α k * f k (u i) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_filter] at hk
          have h0 : f k (u i) = 0 := by by_contra hne; exact hk.2 ((h_adj i k).mp hne)
          simp [h0]
        rw [hzero, add_zero, hj₀, Finset.sum_singleton]
      have hcol_i := hcol i
      rw [hsum] at hcol_i
      exact (mul_eq_zero.mp hcol_i).resolve_right ((h_adj i j).mpr hij)
    · intro i j₁ j₂ hij₁ hij₂
      by_cases heq : j₁ = j₂
      · exact Or.inr heq
      left
      have hpair : Finset.univ.filter (fun k : T.ImgIdx => T.Adj i k) = {j₁, j₂} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
        · rw [Finset.card_pair heq]; exact hdeg i
      have hsum : ∑ k : T.ImgIdx, α k * f k (u i) = α j₁ * f j₁ (u i) + α j₂ * f j₂ (u i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => T.Adj i k)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ T.Adj i k), α k * f k (u i) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_filter] at hk
          have h0 : f k (u i) = 0 := by by_contra hne; exact hk.2 ((h_adj i k).mp hne)
          simp [h0]
        rw [hzero, add_zero, hpair, Finset.sum_pair heq]
      rw [← hsum]
      exact hcol i
  have hrel_zero_spread : ∀ (α : T.ImgIdx → ℝ), (∑ j : T.ImgIdx, α j • f j = 0) →
      (∃ j₀ : T.ImgIdx, α j₀ = 0) → ∀ j : T.ImgIdx, α j = 0 := by
    intro α hα ⟨j₀, hj₀⟩ j
    have hprop := (hrel_abs α hα).2
    have hbip : ∀ z : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj (Sum.inr j₀) z →
        (∀ y, z = Sum.inr y → α y = 0) ∧
        (∀ i, z = Sum.inl i → ∃ y, T.Adj i y ∧ α y = 0) := by
      intro z hz
      induction hz with
      | refl =>
        refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
        rw [← Sum.inr.inj hy]; exact hj₀
      | @tail b c _ hbc ih =>
        rcases b with i_b | j_b
        · rcases c with i_c | j_c
          · exact absurd hbc id
          · refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
            cases hy
            obtain ⟨y', hiy', hy'0⟩ := ih.2 i_b rfl
            rcases hprop i_b y' j_c hiy' hbc with heq | rfl
            · rw [hy'0, zero_mul, zero_add, mul_eq_zero] at heq
              exact heq.resolve_right ((h_adj i_b j_c).mpr hbc)
            · exact hy'0
        · rcases c with i_c | j_c
          · refine ⟨fun _ h => (by cases h), fun i hi => ?_⟩
            cases hi
            exact ⟨j_b, hbc, ih.1 j_b rfl⟩
          · exact absurd hbc id
    exact (hbip (Sum.inr j) (hconn (Sum.inr j₀) (Sum.inr j))).1 j rfl
  let d := Module.finrank ℝ V
  have hΦ_rank : Module.finrank ℝ (LinearMap.range Φ) = d :=
    LinearMap.finrank_range_of_inj hΦ_inj
  have hcard_le : d ≤ Fintype.card T.ImgIdx := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    rw [Module.finrank_pi] at this
    omega
  by_cases hli : LinearIndependent ℝ f
  · have hcard_eq : Fintype.card T.ImgIdx = d := by
      have hle2 : Fintype.card T.ImgIdx ≤ Module.finrank ℝ (Module.Dual ℝ V) :=
        hli.fintype_card_le_finrank
      rw [Subspace.dual_finrank_eq] at hle2
      omega
    let σ : T.ImgIdx ≃ Fin d := Fintype.equivOfCardEq (by simp [hcard_eq])
    let eLin : V →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun x k => f (σ.symm k) x
        map_add' := fun x y => by ext k; simp
        map_smul' := fun c x => by ext k; simp }
    have hinj : Function.Injective eLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply hsep x
      intro j
      have := congrFun hx (σ j)
      simpa [eLin] using this
    let e : V ≃ₗ[ℝ] (Fin d → ℝ) :=
      (LinearEquiv.ofInjective eLin hinj).trans
        (LinearEquiv.ofTop (LinearMap.range eLin) (Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun])))
    right
    refine isSubmonoidEquivalent_mono e ?_
    intro P hPG
    rcases hG P hPG with rfl | hP
    · rw [map_one]; exact (GenMonoid (ModelB2 d)).one_mem
    · obtain ⟨iP, jP, hne, hP_eq, hpm⟩ := hP_signed hPG hP
      have hdeg_i : T.kerDeg iP = 1 ∨ T.kerDeg iP = 2 := by
        have hpos : 0 < T.kerDeg iP :=
          Finset.card_pos.mpr ⟨jP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP jP).mp hne⟩⟩
        have hle := hdeg iP
        omega
      rcases hdeg_i with h1 | h2
      · have heq : e.conjRingEquiv P = modelB2Deletion d (σ jP) := by
          apply LinearMap.ext; intro y; ext k
          change e (P (e.symm y)) k = modelB2Deletion d (σ jP) y k
          rw [hP_eq, rankOneProj_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have he_k : ∀ v : V, e v k = f (σ.symm k) v := fun v => rfl
          have he_inv_m : ∀ z : Fin d → ℝ, ∀ m : Fin d, f (σ.symm m) (e.symm z) = z m := fun z m =>
            congrFun (e.apply_symm_apply z) m
          have he_inv : ∀ z : Fin d → ℝ, f jP (e.symm z) = z (σ jP) := fun z => by
            simpa using he_inv_m z (σ jP)
          rw [he_k, he_k, he_inv, he_inv_m]
          simp only [modelB2Deletion, LinearMap.sub_apply, Module.End.one_apply,
            LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply]
          by_cases hk : k = σ jP
          · subst hk
            simp [Equiv.symm_apply_apply]
            rw [div_mul_cancel₀ _ hne, sub_self]
          · have hne_j : σ.symm k ≠ jP := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
            have h0 : f (σ.symm k) (u iP) = 0 := by
              by_contra hne0
              have hcard : (Finset.univ.filter fun j => T.Adj iP j).card = 1 := h1
              rw [Finset.card_eq_one] at hcard
              obtain ⟨j₀, hj₀⟩ := hcard
              have hm1 : σ.symm k ∈ ({j₀} : Finset T.ImgIdx) := by
                rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP _).mp hne0⟩
              have hm2 : jP ∈ ({j₀} : Finset T.ImgIdx) := by
                rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP _).mp hne⟩
              rw [Finset.mem_singleton] at hm1 hm2
              exact hne_j (hm1.trans hm2.symm)
            simp [hk, h0]
        rw [heq]
        exact Submonoid.subset_closure (Or.inl ⟨σ jP, rfl⟩)
      · have hcard : (Finset.univ.filter fun j => T.Adj iP j).card = 2 := h2
        rw [Finset.card_eq_two] at hcard
        obtain ⟨j₁, j₂, hne12, hpair⟩ := hcard
        have hjP_mem : jP ∈ ({j₁, j₂} : Finset T.ImgIdx) := by
          rw [← hpair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP jP).mp hne⟩
        have hother : ∃ jQ : T.ImgIdx, jQ ≠ jP ∧ Finset.univ.filter (fun j => T.Adj iP j) = {jP, jQ} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjP_mem
          rcases hjP_mem with rfl | rfl
          · exact ⟨j₂, hne12.symm, hpair⟩
          · exact ⟨j₁, hne12, by rw [hpair, Finset.pair_comm]⟩
        obtain ⟨jQ, hjQP, hpair'⟩ := hother
        have hjQ_adj : T.Adj iP jQ := by
          have hm : jQ ∈ Finset.univ.filter (fun j => T.Adj iP j) := by
            rw [hpair']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact (Finset.mem_filter.mp hm).2
        have hneQ : f jQ (u iP) ≠ 0 := (h_adj iP jQ).mpr hjQ_adj
        have hpmQ : f jQ (u iP) = 1 ∨ f jQ (u iP) = -1 := by
          rcases h_signed iP jQ with h0 | h1' | hm1'
          · exact absurd h0 hneQ
          · exact Or.inl h1'
          · exact Or.inr hm1'
        let z : ℤ := if f jQ (u iP) = f jP (u iP) then -1 else 1
        have hz_mem : z = 1 ∨ z = -1 := by
          dsimp [z]; split_ifs <;> simp
        have hz_val : (z : ℝ) = -(f jQ (u iP) / f jP (u iP)) := by
          dsimp [z]
          rcases hpm with h1' | hm1' <;> rcases hpmQ with h1'' | hm1''
          · simp [h1', h1'']
          · simp [h1', hm1'']; try norm_num
          · simp [hm1', h1'']; try norm_num
          · simp [hm1', hm1'']
        have hne_σ : σ jP ≠ σ jQ := fun h => hjQP (σ.injective h).symm
        have heq : e.conjRingEquiv P = modelB2Transfer d (σ jP) (σ jQ) hne_σ z := by
          apply LinearMap.ext; intro y; ext k
          change e (P (e.symm y)) k = modelB2Transfer d (σ jP) (σ jQ) hne_σ z y k
          rw [hP_eq, rankOneProj_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have he_k : ∀ v : V, e v k = f (σ.symm k) v := fun v => rfl
          have he_inv_m : ∀ z' : Fin d → ℝ, ∀ m : Fin d, f (σ.symm m) (e.symm z') = z' m := fun z' m =>
            congrFun (e.apply_symm_apply z') m
          have he_inv : ∀ z' : Fin d → ℝ, f jP (e.symm z') = z' (σ jP) := fun z' => by
            simpa using he_inv_m z' (σ jP)
          rw [he_k, he_k, he_inv, he_inv_m]
          simp only [modelB2Transfer, LinearMap.sub_apply, Module.End.one_apply,
            LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply]
          by_cases hkP : k = σ jP
          · subst hkP
            simp [Equiv.symm_apply_apply, hne_σ]
            rw [div_mul_cancel₀ _ hne, sub_self]
          · by_cases hkQ : k = σ jQ
            · subst hkQ
              simp [Equiv.symm_apply_apply, hne_σ.symm, hz_val]
              ring
            · have hne_jP : σ.symm k ≠ jP := fun h => hkP (by rw [← h, Equiv.apply_symm_apply])
              have hne_jQ : σ.symm k ≠ jQ := fun h => hkQ (by rw [← h, Equiv.apply_symm_apply])
              have h0 : f (σ.symm k) (u iP) = 0 := by
                by_contra hne0
                have hm : σ.symm k ∈ Finset.univ.filter (fun j => T.Adj iP j) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP _).mp hne0⟩
                rw [hpair', Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · exact hne_jP h
                · exact hne_jQ h
              simp [hkP, hkQ, h0]
        rw [heq]
        exact Submonoid.subset_closure (Or.inr ⟨σ jP, σ jQ, hne_σ, z, hz_mem, rfl⟩)
  · rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨α, hα_sum, j_nz, hj_nz⟩ := hli
    have hα_ne : ∀ j : T.ImgIdx, α j ≠ 0 := by
      intro j h0
      exact hj_nz (hrel_zero_spread α hα_sum ⟨j, h0⟩ j_nz)
    have hdeg_all2 : ∀ i : T.KerIdx, T.kerDeg i = 2 := by
      intro i
      have hnot1 : T.kerDeg i ≠ 1 := by
        intro hi1
        have hcard : (Finset.univ.filter fun j => T.Adj i j).card = 1 := hi1
        rw [Finset.card_eq_one] at hcard
        obtain ⟨j, hj⟩ := hcard
        have hadj : T.Adj i j := by
          have hm : j ∈ Finset.univ.filter (fun j₀ => T.Adj i j₀) := by
            rw [hj]; exact Finset.mem_singleton_self j
          exact (Finset.mem_filter.mp hm).2
        exact hα_ne j ((hrel_abs α hα_sum).1 i hi1 j hadj)
      have hex : ∃ j, T.Adj i j := by
        obtain ⟨P, hPG, hP, hPk⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
        obtain ⟨i', j', hij', hker', _, _⟩ := exists_ker_img_of_corankOne hT hPG hP
        have hii' : i = i' := T.ker_distinct i i' (hPk.symm.trans hker')
        exact ⟨j', hii' ▸ hij'⟩
      obtain ⟨j, hij⟩ := hex
      have hpos : 0 < T.kerDeg i := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have hle := hdeg i
      omega
    let β : T.ImgIdx → ℝ := fun j => α j / α j_nz
    have hβ_sum : ∑ j : T.ImgIdx, β j • f j = 0 := by
      calc ∑ j : T.ImgIdx, (α j / α j_nz) • f j
          = (α j_nz)⁻¹ • ∑ j : T.ImgIdx, α j • f j := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, div_eq_inv_mul]
        _ = 0 := by rw [hα_sum, smul_zero]
    have hβ_nz : β j_nz = 1 := div_self hj_nz
    have hβ_pm : ∀ j : T.ImgIdx, β j = 1 ∨ β j = -1 := by
      intro j
      have hprop := (hrel_abs β hβ_sum).2
      have hbip : ∀ z : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj (Sum.inr j_nz) z →
          (∀ y, z = Sum.inr y → β y = 1 ∨ β y = -1) ∧
          (∀ i, z = Sum.inl i → ∃ y, T.Adj i y ∧ (β y = 1 ∨ β y = -1)) := by
        intro z hz
        induction hz with
        | refl =>
          refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
          rw [← Sum.inr.inj hy]; exact Or.inl hβ_nz
        | @tail b c _ hbc ih =>
          rcases b with i_b | j_b
          · rcases c with i_c | j_c
            · exact absurd hbc id
            · refine ⟨fun y hy => ?_, fun _ h => (by cases h)⟩
              cases hy
              obtain ⟨y', hiy', hy'pm⟩ := ih.2 i_b rfl
              rcases hprop i_b y' j_c hiy' hbc with heq | rfl
              · have h1 : f y' (u i_b) = 1 ∨ f y' (u i_b) = -1 := by
                  rcases h_signed i_b y' with h0 | h1' | hm1'
                  · exact absurd h0 ((h_adj i_b y').mpr hiy')
                  · exact Or.inl h1'
                  · exact Or.inr hm1'
                have h2 : f j_c (u i_b) = 1 ∨ f j_c (u i_b) = -1 := by
                  rcases h_signed i_b j_c with h0 | h1' | hm1'
                  · exact absurd h0 ((h_adj i_b j_c).mpr hbc)
                  · exact Or.inl h1'
                  · exact Or.inr hm1'
                rcases hy'pm with hβy' | hβy' <;> rcases h1 with hf1 | hf1 <;> rcases h2 with hf2 | hf2 <;>
                  simp [hβy', hf1, hf2] at heq <;>
                  first | (left; linarith) | (right; linarith)
              · exact hy'pm
          · rcases c with i_c | j_c
            · refine ⟨fun _ h => (by cases h), fun i hi => ?_⟩
              cases hi
              exact ⟨j_b, hbc, ih.1 j_b rfl⟩
            · exact absurd hbc id
      exact (hbip (Sum.inr j) (hconn (Sum.inr j_nz) (Sum.inr j))).1 j rfl
    let g : T.ImgIdx → Module.Dual ℝ V := fun j => β j • f j
    have hg_sum : ∑ j : T.ImgIdx, g j = 0 := hβ_sum
    have hg_li_erase : LinearIndependent ℝ (fun j : {j : T.ImgIdx // j ≠ j_nz} => g j.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨j, hj⟩
      let γ : T.ImgIdx → ℝ := fun k => if h : k = j_nz then 0 else c ⟨k, h⟩ * β k
      have hγ_sum : ∑ k : T.ImgIdx, γ k • f k = 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun k => γ k • f k) (Finset.mem_univ j_nz)]
        have h0 : γ j_nz • f j_nz = 0 := by simp [γ]
        rw [h0, zero_add]
        have hsum_eq : ∑ k ∈ Finset.univ.erase j_nz, γ k • f k =
            ∑ k : {k : T.ImgIdx // k ≠ j_nz}, c k • g k.1 := by
          rw [← Finset.sum_coe_sort (Finset.univ.erase j_nz)]
          refine Finset.sum_nbij'
            (fun k => ⟨k.1, fun h => (Finset.mem_erase.mp k.2).1 h⟩)
            (fun k => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ => rfl)
            (fun _ _ => rfl)
            (fun k _ => by
              have hkne : k.1 ≠ j_nz := (Finset.mem_erase.mp k.2).1
              simp only [γ, hkne, ↓reduceDIte, g, smul_smul])
        rw [hsum_eq, hc]
      have hγ_zero := hrel_zero_spread γ hγ_sum ⟨j_nz, by simp [γ]⟩ j
      simp only [γ, hj, ↓reduceDIte, mul_eq_zero] at hγ_zero
      rcases hβ_pm j with h1 | hm1
      · exact hγ_zero.resolve_right (by rw [h1]; norm_num)
      · exact hγ_zero.resolve_right (by rw [hm1]; norm_num)
    have hcard_eq : Fintype.card T.ImgIdx = d + 1 := by
      have hle2 : Fintype.card {j : T.ImgIdx // j ≠ j_nz} ≤ Module.finrank ℝ (Module.Dual ℝ V) :=
        hg_li_erase.fintype_card_le_finrank
      rw [Subspace.dual_finrank_eq, Fintype.card_subtype_compl] at hle2
      have hspan_g : Submodule.span ℝ (Set.range g) = ⊤ := by
        rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (Set.range g))]
        have hco : (Submodule.span ℝ (Set.range g)).dualCoannihilator = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rw [Submodule.mem_bot]
          apply hsep
          intro j
          rw [Submodule.mem_dualCoannihilator] at hx
          have hgx : g j x = 0 := hx (g j) (Submodule.subset_span ⟨j, rfl⟩)
          simp only [g, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hgx
          rcases hβ_pm j with h1 | hm1
          · exact hgx.resolve_left (by rw [h1]; norm_num)
          · exact hgx.resolve_left (by rw [hm1]; norm_num)
        rw [hco, Submodule.dualAnnihilator_bot]
      have hspan_erase : Submodule.span ℝ (Set.range fun j : {j : T.ImgIdx // j ≠ j_nz} => g j.1) = ⊤ := by
        rw [eq_top_iff, ← hspan_g, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        by_cases hj : j = j_nz
        · subst hj
          have hgj : g j = - ∑ k ∈ Finset.univ.erase j, g k :=
            eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)).trans hg_sum)
          rw [hgj]
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro k hk
          exact Submodule.subset_span ⟨⟨k, Finset.ne_of_mem_erase hk⟩, rfl⟩
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have b_er := Module.Basis.mk hg_li_erase (le_of_eq hspan_erase.symm)
      have hcard_er : Fintype.card {j : T.ImgIdx // j ≠ j_nz} = d := by
        rw [← Module.finrank_eq_card_basis b_er, Subspace.dual_finrank_eq]
      rw [Fintype.card_subtype_compl] at hcard_er
      have hsub1 : Fintype.card {x : T.ImgIdx // x = j_nz} = 1 := by simp
      rw [hsub1] at hcard_er
      have hpos : 0 < Fintype.card T.ImgIdx := Fintype.card_pos
      omega
    let σ : T.ImgIdx ≃ Fin (d + 1) := Fintype.equivOfCardEq (by simp [hcard_eq])
    let eLin : V →ₗ[ℝ] SumZero d :=
      { toFun := fun x => ⟨fun k => g (σ.symm k) x, by
          change ∑ k : Fin (d + 1), g (σ.symm k) x = 0
          have hsum_g : ∑ j : T.ImgIdx, g j x = 0 := by
            have := congrArg (fun φ : Module.Dual ℝ V => φ x) hg_sum
            simpa using this
          rw [Equiv.sum_comp σ.symm (fun j => g j x), hsum_g]⟩
        map_add' := fun x y => by apply Subtype.ext; ext k; simp
        map_smul' := fun c x => by apply Subtype.ext; ext k; simp }
    have he_inj : Function.Injective eLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply hsep x
      intro j
      have hgx : g j x = 0 := by
        have := congrArg (fun v : SumZero d => v.1 (σ j)) hx
        simpa [eLin] using this
      simp only [g, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero] at hgx
      rcases hβ_pm j with h1 | hm1
      · exact hgx.resolve_left (by rw [h1]; norm_num)
      · exact hgx.resolve_left (by rw [hm1]; norm_num)
    let e : V ≃ₗ[ℝ] SumZero d :=
      (LinearEquiv.ofInjective eLin he_inj).trans
        (LinearEquiv.ofTop (LinearMap.range eLin) (Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj he_inj, finrank_sumZero d])))
    left
    refine isSubmonoidEquivalent_mono e ?_
    intro P hPG
    rcases hG P hPG with rfl | hP
    · rw [map_one]; exact (GenMonoid (ModelA d)).one_mem
    · obtain ⟨iP, jP, hne, hP_eq, _⟩ := hP_signed hPG hP
      have hdeg2 : T.kerDeg iP = 2 := hdeg_all2 iP
      have hcard : (Finset.univ.filter fun j => T.Adj iP j).card = 2 := hdeg2
      rw [Finset.card_eq_two] at hcard
      obtain ⟨j₁, j₂, hne12, hpair⟩ := hcard
      have hjP_mem : jP ∈ ({j₁, j₂} : Finset T.ImgIdx) := by
        rw [← hpair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP jP).mp hne⟩
      have hother : ∃ jQ : T.ImgIdx, jQ ≠ jP ∧ Finset.univ.filter (fun j => T.Adj iP j) = {jP, jQ} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hjP_mem
        rcases hjP_mem with rfl | rfl
        · exact ⟨j₂, hne12.symm, hpair⟩
        · exact ⟨j₁, hne12, by rw [hpair, Finset.pair_comm]⟩
      obtain ⟨jQ, hjQP, hpair'⟩ := hother
      have hsum_g_ui : ∑ j : T.ImgIdx, g j (u iP) = 0 := by
        have := congrArg (fun φ : Module.Dual ℝ V => φ (u iP)) hg_sum
        simpa using this
      have hsum_pair : ∑ j : T.ImgIdx, g j (u iP) = g jP (u iP) + g jQ (u iP) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => T.Adj iP j)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j => ¬ T.Adj iP j), g j (u iP) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_filter] at hj
          have h0 : f j (u iP) = 0 := by by_contra hne0; exact hj.2 ((h_adj iP j).mp hne0)
          simp [g, h0]
        rw [hzero, add_zero, hpair', Finset.sum_pair hjQP.symm]
      rw [hsum_pair] at hsum_g_ui
      have hβ_ne : ∀ j, β j ≠ 0 := fun j => by
        rcases hβ_pm j with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
      have hgjP_ne : g jP (u iP) ≠ 0 := by
        change β jP * f jP (u iP) ≠ 0
        exact mul_ne_zero (hβ_ne jP) hne
      have hne_σ : σ jP ≠ σ jQ := fun h => hjQP (σ.injective h).symm
      have heq : e.conjRingEquiv P = modelAGen d (σ jP) (σ jQ) hne_σ := by
        apply LinearMap.ext; intro y; apply Subtype.ext; ext k
        change (e (P (e.symm y))).1 k = (modelAGen d (σ jP) (σ jQ) hne_σ y).1 k
        rw [hP_eq, rankOneProj_apply, map_sub, map_smul]
        have he_apply : ∀ (v : V) (m : Fin (d + 1)), (e v).1 m = g (σ.symm m) v := fun _ _ => rfl
        have he_inv_k : ∀ z : SumZero d, g (σ.symm k) (e.symm z) = z.1 k := fun z =>
          (he_apply (e.symm z) k).symm.trans (congrArg (fun w : SumZero d => w.1 k) (e.apply_symm_apply z))
        have he_inv_P : ∀ z : SumZero d, g jP (e.symm z) = z.1 (σ jP) := fun z => by
          have h1 := he_apply (e.symm z) (σ jP)
          rw [Equiv.symm_apply_apply] at h1
          exact h1.symm.trans (congrArg (fun w : SumZero d => w.1 (σ jP)) (e.apply_symm_apply z))
        have he_k : ∀ v : V, (e v).1 k = g (σ.symm k) v := fun v => rfl
        have hfg_ratio : f jP (e.symm y) / f jP (u iP) = g jP (e.symm y) / g jP (u iP) := by
          simp only [g, LinearMap.smul_apply, smul_eq_mul]
          have hβ0 := hβ_ne jP
          field_simp [hβ0, hne]
        change (e (e.symm y) - (f jP (e.symm y) / f jP (u iP)) • e (u iP)).1 k = _
        simp only [Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [he_k, he_k, he_inv_k, hfg_ratio, he_inv_P]
        simp only [modelAGen, LinearMap.coe_restrict_apply, coordTransferAmb, LinearMap.sub_apply,
          Module.End.one_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hkP : k = σ jP
        · subst hkP
          simp [Equiv.symm_apply_apply, hne_σ]
          rw [div_mul_cancel₀ _ hgjP_ne, sub_self]
        · by_cases hkQ : k = σ jQ
          · subst hkQ
            have hgjQ_eq : g jQ (u iP) = -g jP (u iP) := eq_neg_of_add_eq_zero_right hsum_g_ui
            simp [Equiv.symm_apply_apply, hne_σ.symm, hgjQ_eq]
            rw [div_mul_cancel₀ _ hgjP_ne]
          · have hne_jP : σ.symm k ≠ jP := fun h => hkP (by rw [← h, Equiv.apply_symm_apply])
            have hne_jQ : σ.symm k ≠ jQ := fun h => hkQ (by rw [← h, Equiv.apply_symm_apply])
            have h0 : g (σ.symm k) (u iP) = 0 := by
              have hf0 : f (σ.symm k) (u iP) = 0 := by
                by_contra hne0
                have hm : σ.symm k ∈ Finset.univ.filter (fun j => T.Adj iP j) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h_adj iP _).mp hne0⟩
                rw [hpair', Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with h | h
                · exact hne_jP h
                · exact hne_jQ h
              simp [g, hf0]
            simp [hkP, hkQ, h0]
      rw [heq]
      exact Submonoid.subset_closure ⟨σ jP, σ jQ, hne_σ, rfl⟩

omit [FiniteDimensional ℝ V] in
private lemma dualEnd_rankOneProj {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0) :
    dualEnd (rankOneProj u f hfu) =
      rankOneProj f (Module.Dual.eval ℝ V u) (by simpa using hfu) := by
  ext g x
  simp only [dualEnd_apply, rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
    Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  ring

omit [FiniteDimensional ℝ V] in
private lemma ker_eq_ker_smul {f g : Module.Dual ℝ V} (hf : f ≠ 0)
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

omit [FiniteDimensional ℝ V] in
private lemma span_eval_ker_eq {u v : V} (hu : u ≠ 0)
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

omit [FiniteDimensional ℝ V] in
private lemma span_smul_singleton_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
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

private lemma dual_sparse_signed_classification
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G)
    (himg_deg : ∀ j : T.ImgIdx, T.imgDeg j ≤ 2)
    (u : T.KerIdx → V) (f : T.ImgIdx → Module.Dual ℝ V)
    (hu : ∀ i, Submodule.span ℝ {u i} = Submodule.span ℝ {T.kerVec i} ∧ u i ≠ 0)
    (hf : ∀ j, LinearMap.ker (f j) = LinearMap.ker (T.imgFunc j) ∧ f j ≠ 0)
    (hsig : ∀ i j, f j (u i) = 0 ∨ f j (u i) = 1 ∨ f j (u i) = -1) :
    IsSubmonoidEquivalent (dualSet G) (ModelA (Module.finrank ℝ (Module.Dual ℝ V))) ∨
    IsSubmonoidEquivalent (dualSet G) (ModelB2 (Module.finrank ℝ (Module.Dual ℝ V))) := by
  classical
  let T' : TransverseGraph (Module.Dual ℝ V) :=
    { KerIdx := T.ImgIdx
      ImgIdx := T.KerIdx
      kerFin := T.imgFin
      imgFin := T.kerFin
      kerDec := T.imgDec
      imgDec := T.kerDec
      kerVec := T.imgFunc
      imgFunc := fun i => Module.Dual.eval ℝ V (T.kerVec i)
      kerVec_ne_zero := T.imgFunc_ne_zero
      imgFunc_ne_zero := fun i h => T.kerVec_ne_zero i
        (Module.eval_apply_injective ℝ (by ext g; simpa using congrArg (fun φ => φ g) h))
      ker_distinct := fun j₁ j₂ hspan => by
        apply T.img_distinct j₁ j₂
        have hker : ∀ j : T.ImgIdx, LinearMap.ker (T.imgFunc j) =
            (Submodule.span ℝ {T.imgFunc j}).dualCoannihilator := by
          intro j; ext x
          simp only [LinearMap.mem_ker, Submodule.mem_dualCoannihilator, Submodule.mem_span_singleton]
          exact ⟨fun hx _ ⟨c, hc⟩ => by rw [← hc]; simp [hx], fun h => h (T.imgFunc j) ⟨1, one_smul _ _⟩⟩
        rw [hker j₁, hker j₂, hspan]
      img_distinct := fun i₁ i₂ hker => by
        apply T.ker_distinct i₁ i₂
        have hsp : ∀ i : T.KerIdx, Submodule.span ℝ {T.kerVec i} =
            (LinearMap.ker (Module.Dual.eval ℝ V (T.kerVec i))).dualCoannihilator := by
          intro i
          rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := Submodule.span ℝ {T.kerVec i})]
          congr 1; ext g
          simp only [Submodule.mem_dualAnnihilator, Submodule.mem_span_singleton, LinearMap.mem_ker,
            Module.Dual.eval_apply]
          exact ⟨fun h => h (T.kerVec i) ⟨1, one_smul _ _⟩, fun h _ ⟨c, hc⟩ => by rw [← hc]; simp [h]⟩
        rw [hsp i₁, hsp i₂, hker] }
  have hG' : ∀ Q ∈ dualSet G, IsAllowedGen Q := by
    rintro Q ⟨P, hP, rfl⟩
    exact dualEnd_isAllowedGen (hG P hP)
  have hirr' : IsIrreducibleAct (dualSet G) := (isIrreducibleAct_dualSet_iff G).mpr hirr
  have hdim' : 2 ≤ Module.finrank ℝ (Module.Dual ℝ V) := by
    rw [Subspace.dual_finrank_eq]; exact hdim
  have hnot_one_proj : ¬ IsCorankOneProj (dualEnd (1 : Module.End ℝ V)) := by
    intro hQ
    have hrk := hQ.2
    rw [dualEnd_one, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot] at hrk
    exact absurd hrk (by decide)
  have hT' : IsTransverseGraphOf T' (dualSet G) := by
    constructor
    · intro L
      constructor
      · rintro ⟨Q, ⟨P, hPG, rfl⟩, hQproj, rfl⟩
        have hPproj : IsCorankOneProj P := by
          rcases hG P hPG with rfl | hP'
          · exact absurd hQproj hnot_one_proj
          · exact hP'
        obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
        have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
        have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
        have hdual : dualEnd P = rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
          rw [hP', dualEnd_rankOneProj hne]
        have hOcc : OccurringImageHyperplane G (LinearMap.ker f₁) :=
          ⟨P, hPG, hPproj, by rw [hP', rankOneProj_range]⟩
        obtain ⟨j, hj⟩ := (hT.2 (LinearMap.ker f₁)).mp hOcc
        refine ⟨j, ?_⟩
        rw [hdual, rankOneProj_ker]
        have hf0 : f₁ ≠ 0 := fun h => hne (by simp [h])
        obtain ⟨c, hc0, hc_eq⟩ := ker_eq_ker_smul hf0 hj.symm
        change Submodule.span ℝ {T.imgFunc j} = Submodule.span ℝ {f₁}
        rw [hc_eq]
        exact span_smul_singleton_eq hc0 f₁
      · rintro ⟨j, rfl⟩
        obtain ⟨P, hPG, hPproj, hPrange⟩ := (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩
        refine ⟨dualEnd P, ⟨P, hPG, rfl⟩, dualEnd_isCorankOneProj hPproj, ?_⟩
        obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
        have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
        have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
        have hdual : dualEnd P = rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
          rw [hP', dualEnd_rankOneProj hne]
        have hker_eq : LinearMap.ker f₁ = LinearMap.ker (T.imgFunc j) := by
          rw [← rankOneProj_range u₁ f₁ hne, ← hP', hPrange]
        have hf0 : f₁ ≠ 0 := fun h => hne (by simp [h])
        obtain ⟨c, hc0, hc_eq⟩ := ker_eq_ker_smul hf0 hker_eq
        change LinearMap.ker (dualEnd P) = Submodule.span ℝ {T.imgFunc j}
        rw [hdual, rankOneProj_ker, hc_eq]
        exact (span_smul_singleton_eq hc0 f₁).symm
    · intro H
      constructor
      · rintro ⟨Q, ⟨P, hPG, rfl⟩, hQproj, rfl⟩
        have hPproj : IsCorankOneProj P := by
          rcases hG P hPG with rfl | hP'
          · exact absurd hQproj hnot_one_proj
          · exact hP'
        obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
        have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
        have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
        have hdual : dualEnd P = rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
          rw [hP', dualEnd_rankOneProj hne]
        have hOcc : OccurringKernelLine G (Submodule.span ℝ {u₁}) :=
          ⟨P, hPG, hPproj, by rw [hP', rankOneProj_ker]⟩
        obtain ⟨i, hi⟩ := (hT.1 (Submodule.span ℝ {u₁})).mp hOcc
        refine ⟨i, ?_⟩
        rw [hdual, rankOneProj_range]
        exact span_eval_ker_eq (T.kerVec_ne_zero i) hi
      · rintro ⟨i, rfl⟩
        obtain ⟨P, hPG, hPproj, hPker⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
        refine ⟨dualEnd P, ⟨P, hPG, rfl⟩, dualEnd_isCorankOneProj hPproj, ?_⟩
        obtain ⟨u₁, f₁, hfu₁, hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
        have hne : f₁ u₁ ≠ 0 := by rw [hfu₁]; exact one_ne_zero
        have hP' : P = rankOneProj u₁ f₁ hne := hPeq hne
        have hdual : dualEnd P = rankOneProj f₁ (Module.Dual.eval ℝ V u₁) (by simpa using hne) := by
          rw [hP', dualEnd_rankOneProj hne]
        rw [hdual, rankOneProj_range]
        have hsp : Submodule.span ℝ {u₁} = Submodule.span ℝ {T.kerVec i} := by
          rw [← rankOneProj_ker u₁ f₁ hne, ← hP', hPker]
        have hu0 : u₁ ≠ 0 := fun h => hne (by simp [h])
        exact span_eval_ker_eq hu0 hsp
  have hker_deg' : ∀ j : T'.KerIdx, T'.kerDeg j ≤ 2 := by
    intro j
    have hEq : (Finset.univ.filter fun i : T'.ImgIdx => T'.Adj j i) =
        Finset.univ.filter (fun i : T.KerIdx => T.Adj i j) := by
      ext i; simp [T', TransverseGraph.Adj]; rfl
    unfold TransverseGraph.kerDeg
    rw [hEq]
    exact himg_deg j
  have hu'_spec : ∀ j : T'.KerIdx,
      Submodule.span ℝ {f j} = Submodule.span ℝ {T'.kerVec j} ∧ f j ≠ 0 := by
    intro j
    refine ⟨?_, (hf j).2⟩
    obtain ⟨c, hc0, hc_eq⟩ := ker_eq_ker_smul (hf j).2 (hf j).1
    change Submodule.span ℝ {f j} = Submodule.span ℝ {T.imgFunc j}
    rw [hc_eq]
    exact (span_smul_singleton_eq hc0 (f j)).symm
  have hf'_spec : ∀ i : T'.ImgIdx,
      LinearMap.ker (Module.Dual.eval ℝ V (u i)) = LinearMap.ker (T'.imgFunc i) ∧
        Module.Dual.eval ℝ V (u i) ≠ 0 := by
    intro i
    refine ⟨span_eval_ker_eq (hu i).2 (hu i).1, fun h => (hu i).2
      (Module.eval_apply_injective ℝ (by ext g; simpa using congrArg (fun φ => φ g) h))⟩
  have h_signed' : ∀ j : T'.KerIdx, ∀ i : T'.ImgIdx,
      (Module.Dual.eval ℝ V (u i)) (f j) = 0 ∨ (Module.Dual.eval ℝ V (u i)) (f j) = 1 ∨
        (Module.Dual.eval ℝ V (u i)) (f j) = -1 := fun j i => hsig i j
  exact sparse_signed_kernel_classification hG' hirr' hdim' hT' hker_deg' f
    (fun i => Module.Dual.eval ℝ V (u i)) hu'_spec hf'_spec h_signed'

/-- **Theorem 1 Part 2** (Irreducible classification, Section 2 p. 2 & Section 4 p. 5):
Let `S = GenMonoid G` be a finite monoid on `V` (`d = Module.finrank ℝ V ≥ 1`) generated by
corank-one projections (with identity allowed). If the action is irreducible, then `G` or its
dual `dualSet G` is linearly equivalent to a submonoid of Fayers's `ModelA d` or `ModelB2 d`. -/
theorem theorem_1_part_2_irreducible_classification
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G) :
    IsSubmonoidEquivalent G (ModelA (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent G (ModelB2 (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent (dualSet G) (ModelA (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent (dualSet G) (ModelB2 (Module.finrank ℝ V)) := by
  classical
  have : Nontrivial V := hirr.1
  have hdim_pos : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  rcases eq_or_lt_of_le hdim_pos with hdim1 | hdim_gt1
  · rw [← hdim1]
    right; left
    let b := Module.finBasis ℝ V
    let e0 : Fin (Module.finrank ℝ V) ≃ Fin 1 := Fintype.equivOfCardEq (by simp [← hdim1])
    let e : V ≃ₗ[ℝ] (Fin 1 → ℝ) := (b.equivFun).trans (LinearEquiv.funCongrLeft ℝ ℝ e0.symm)
    refine isSubmonoidEquivalent_mono e ?_
    intro P hP
    rcases hG P hP with rfl | hPproj
    · rw [map_one]; exact (GenMonoid (ModelB2 1)).one_mem
    · have hrank0 : linRank P = 0 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker P
        change linRank P + Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ V at hrn
        rw [hPproj.2, ← hdim1] at hrn; omega
      have hP0 : P = 0 := by
        ext x
        have hmem : P x ∈ LinearMap.range P := ⟨x, rfl⟩
        have hbot : LinearMap.range P = ⊥ := Submodule.finrank_eq_zero.mp hrank0
        rw [hbot, Submodule.mem_bot] at hmem
        exact hmem
      have heq : e.conjRingEquiv P = modelB2Deletion 1 0 := by
        apply LinearMap.ext; intro y; ext k
        fin_cases k
        change e (P (e.symm y)) 0 = modelB2Deletion 1 0 y 0
        simp [hP0, modelB2Deletion]
      rw [heq]
      exact Submonoid.subset_closure (Or.inl ⟨0, rfl⟩)
  · have hdim : 2 ≤ Module.finrank ℝ V := hdim_gt1
    have hGfin : G.Finite := hfin.subset fun P hP => Submonoid.subset_closure hP
    obtain ⟨T, hT⟩ := exists_transverseGraph hGfin hG
    obtain ⟨u, f, hu_spec, hf_spec, h_signed, _⟩ :=
      exists_signed_representatives hG hfin hirr hdim hT
    rcases lemma_2_one_side_degree_le_two hG hfin hirr hdim hT with hker_deg | himg_deg
    · rcases sparse_signed_kernel_classification hG hirr hdim hT hker_deg u f hu_spec hf_spec h_signed with
        hA | hB
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
    · have hres := dual_sparse_signed_classification hG hirr hdim hT himg_deg u f hu_spec hf_spec h_signed
      rw [Subspace.dual_finrank_eq] at hres
      rcases hres with hA' | hB'
      · exact Or.inr (Or.inr (Or.inl hA'))
      · exact Or.inr (Or.inr (Or.inr hB'))

theorem irreducible_finite_iff_sparse_signed_rescaling
    {G : Set (Module.End ℝ V)}
    (_hGfin : G.Finite)
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    Set.Finite (GenMonoid G : Set (Module.End ℝ V)) ↔
      ((∀ i : T.KerIdx, T.kerDeg i ≤ 2) ∨ (∀ j : T.ImgIdx, T.imgDeg j ≤ 2)) ∧
      ∃ (u : T.KerIdx → V) (f : T.ImgIdx → Module.Dual ℝ V),
        (∀ i, Submodule.span ℝ {u i} = Submodule.span ℝ {T.kerVec i} ∧ u i ≠ 0) ∧
        (∀ j, LinearMap.ker (f j) = LinearMap.ker (T.imgFunc j) ∧ f j ≠ 0) ∧
        (∀ i j, f j (u i) = 0 ∨ f j (u i) = 1 ∨ f j (u i) = -1) := by
  constructor
  · intro hfin
    refine ⟨lemma_2_one_side_degree_le_two hG hfin hirr hdim hT, ?_⟩
    obtain ⟨u, f, hu, hf, hsig, _⟩ := exists_signed_representatives hG hfin hirr hdim hT
    exact ⟨u, f, hu, hf, hsig⟩
  · rintro ⟨hker_or_img, u, f, hu, hf, hsig⟩
    have finite_of_submonoid : ∀ {W₁ W₂ : Type _} [AddCommGroup W₁] [Module ℝ W₁]
        [AddCommGroup W₂] [Module ℝ W₂] {H₁ : Set (Module.End ℝ W₁)} {H₂ : Set (Module.End ℝ W₂)},
        Set.Finite (GenMonoid H₂ : Set (Module.End ℝ W₂)) → IsSubmonoidEquivalent H₁ H₂ →
        Set.Finite (GenMonoid H₁ : Set (Module.End ℝ W₁)) := by
      intro W₁ W₂ _ _ _ _ H₁ H₂ hH₂ ⟨e, he⟩
      exact ((hH₂.subset he).of_finite_image (e.conjRingEquiv.injective.injOn))
    rcases hker_or_img with hker_deg | himg_deg
    · rcases sparse_signed_kernel_classification hG hirr hdim hT hker_deg u f hu hf hsig with hA | hB
      · exact finite_of_submonoid (ModelA_finite (Module.finrank ℝ V)) hA
      · exact finite_of_submonoid (ModelB2_finite (Module.finrank ℝ V)) hB
    · have hfin' : Set.Finite (GenMonoid (dualSet G) : Set (Module.End ℝ (Module.Dual ℝ V))) := by
        rcases dual_sparse_signed_classification hG hirr hdim hT himg_deg u f hu hf hsig with hA' | hB'
        · exact finite_of_submonoid (ModelA_finite (Module.finrank ℝ (Module.Dual ℝ V))) hA'
        · exact finite_of_submonoid (ModelB2_finite (Module.finrank ℝ (Module.Dual ℝ V))) hB'
      have hpre : (GenMonoid G : Set (Module.End ℝ V)) ⊆
          dualEnd ⁻¹' (GenMonoid (dualSet G) : Set (Module.End ℝ (Module.Dual ℝ V))) := by
        intro M hM
        exact mem_genMonoid_dualSet_iff.mpr hM
      exact (hfin'.preimage dualEnd_injective.injOn).subset hpre

end ClassificationAndFiniteness

end RealCorankOneMonoids

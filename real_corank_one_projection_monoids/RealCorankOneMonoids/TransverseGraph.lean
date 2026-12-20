module

public import RealCorankOneMonoids.Defs
public import Mathlib.Data.Finset.Card

@[expose] public section


/-!
# The Signed Transverse Graph, Fayers's Completion Theorem, and Lemma 2

This module formalizes Section 3 of *Real corank-one projection monoids* (revision r2):
- **Irreducibility characterization** (`irreducible_iff_span_sep_scc`): for a nonempty
  indexed family of deviations `(u_i, f_i)`, `IsIrreducibleAct` is equivalent to
  column spanning (`span ℝ (range u) = ⊤`), row separation (`∀ x, (∀ i, f i x = 0) → x = 0`),
  and strong connectivity of the contact digraph `j → i` (`f i (u j) ≠ 0`).
- **Transverse graph structure (`TransverseData`)**: deduplicated kernel lines and image
  hyperplanes occurring among generators, with edges at transverse pairs `(f u ≠ 0)` and
  connectivity (`transverse_connected`) under irreducibility (`dim ≥ 2`).
- **Fayers's Completion Theorem (`fayers_completion`)**: proved directly from scratch without
  external axioms! In a finite irreducible corank-one projection monoid (`dim ≥ 2`), for every
  occurring kernel vector `u` and occurring image functional `f` with `f u ≠ 0`,
  `rankOneProj u f hfu ∈ GenMonoid G`, realized by a supplied word whose consecutive pairs
  are transverse and whose first/last nonidentity letters match `ℝ u` and `ker f`.
- **Signed representatives (`exists_signed_representatives`)**: using the adjugate/complement
  monoid (`dual` / `1 - P` action), if `GenMonoid G` is finite and irreducible (`dim ≥ 2`),
  there exist nonzero representatives `u` for each kernel line and `f` for each image
  hyperplane such that every contact `f u ∈ {0, 1, -1}`.
- **2×2 contact-square restriction (`contact_square_det_ne_zero`)**: a 2×2 transverse square
  with nonproportional columns and nonproportional rows in a finite-power system has nonzero
  determinant.
- **Adjacent high-degree exclusion (`not_adjacent_high_degree`)** and **Lemma 2**
  (`lemma_2_one_side_degree_le_two`): all vertices of degree `≥ 3` lie on one side of the
  transverse graph.
-/

set_option autoImplicit false

namespace RealCorankOneMonoids

section IrreducibilityCriterion

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Directed reachability in a relation `r : α → α → Prop` (`Relation.ReflTransGen r`). -/
def DiReach {α : Type*} (r : α → α → Prop) (a b : α) : Prop :=
  Relation.ReflTransGen r a b

/-- Strong connectivity of a directed relation `r` on `α`. -/
def IsStronglyConnected {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ a b : α, DiReach r a b

/-- Contact digraph edge `j → i` for an indexed family of deviations `(u_k, f_k)`: `f_i(u_j) ≠ 0`. -/
def ContactArc {ι : Type*} (u : ι → V) (f : ι → Module.Dual ℝ V) (j i : ι) : Prop :=
  f i (u j) ≠ 0

lemma span_invariant_of_sink_component {ι : Type*} [Nonempty ι]
    (u : ι → V) (f : ι → Module.Dual ℝ V)
    (hfu : ∀ i, f i (u i) ≠ 0)
    (C : Set ι) (hC : ∀ j ∈ C, ∀ i, ContactArc u f j i → i ∈ C) :
    ∀ k : ι,
      Submodule.map (rankOneProj (u k) (f k) (hfu k)) (Submodule.span ℝ (u '' C)) ≤
        Submodule.span ℝ (u '' C) := by
  intro k
  rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, rankOneProj_apply]
  have huj : u j ∈ Submodule.span ℝ (u '' C) := Submodule.subset_span ⟨j, hj, rfl⟩
  by_cases hjk : f k (u j) = 0
  · simpa [hjk] using huj
  · have hk : k ∈ C := hC j hj k hjk
    have huk : u k ∈ Submodule.span ℝ (u '' C) := Submodule.subset_span ⟨k, hk, rfl⟩
    exact Submodule.sub_mem _ huj (Submodule.smul_mem _ _ huk)

/-- **Irreducibility criterion** (Section 4 p. 5 & Section 5 p. 6–7):
For a nonempty family of corank-one projections `P_i = rankOneProj (u_i) (f_i)` (with `f_i(u_i) ≠ 0`),
`IsIrreducibleAct` holds if and only if:
1. the deviation vectors `u_i` span `V`,
2. the deviation functionals `f_i` separate points (`∀ x, (∀ i, f_i x = 0) → x = 0`), and
3. the contact digraph `j → i` (`f_i(u_j) ≠ 0`) is strongly connected. -/
theorem irreducible_iff_span_sep_scc [FiniteDimensional ℝ V]
    {ι : Type*} [Nonempty ι] (u : ι → V) (f : ι → Module.Dual ℝ V)
    (hfu : ∀ i, f i (u i) ≠ 0) :
    IsIrreducibleAct (Set.range fun i => rankOneProj (u i) (f i) (hfu i)) ↔
      Submodule.span ℝ (Set.range u) = ⊤ ∧
      (∀ x : V, (∀ i, f i x = 0) → x = 0) ∧
      IsStronglyConnected (ContactArc u f) := by
  have hu_ne : ∀ i, u i ≠ 0 := fun i h => hfu i (by simp [h])
  constructor
  · rintro ⟨_, hU⟩
    refine ⟨?_, ?_, ?_⟩
    · have hinv : ∀ P ∈ Set.range (fun i => rankOneProj (u i) (f i) (hfu i)),
          Submodule.map P (Submodule.span ℝ (Set.range u)) ≤ Submodule.span ℝ (Set.range u) := by
        rintro _ ⟨k, rfl⟩
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, rankOneProj_apply]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      rcases hU _ hinv with hbot | htop
      · exfalso
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hmem : u i₀ ∈ Submodule.span ℝ (Set.range u) := Submodule.subset_span ⟨i₀, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hu_ne i₀ hmem
      · exact htop
    · let K : Submodule ℝ V :=
        { carrier := {x | ∀ i, f i x = 0}
          add_mem' := fun hx hy i => by simp [hx i, hy i]
          zero_mem' := fun i => by simp
          smul_mem' := fun c x hx i => by simp [hx i] }
      have hinv : ∀ P ∈ Set.range (fun i => rankOneProj (u i) (f i) (hfu i)),
          Submodule.map P K ≤ K := by
        rintro _ ⟨k, rfl⟩
        rw [Submodule.map_le_iff_le_comap]
        intro x hx
        rw [Submodule.mem_comap, rankOneProj_apply_of_ker (hfu k) (hx k)]
        exact hx
      rcases hU K hinv with hbot | htop
      · intro x hx
        have hxK : x ∈ K := hx
        rw [hbot, Submodule.mem_bot] at hxK
        exact hxK
      · exfalso
        obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hmem : u i₀ ∈ K := htop ▸ Submodule.mem_top
        exact hfu i₀ (hmem i₀)
    · intro a b
      let C : Set ι := {i | DiReach (ContactArc u f) a i}
      have hC : ∀ j ∈ C, ∀ i, ContactArc u f j i → i ∈ C := fun j hj i hji =>
        Relation.ReflTransGen.tail hj hji
      have hinv : ∀ P ∈ Set.range (fun i => rankOneProj (u i) (f i) (hfu i)),
          Submodule.map P (Submodule.span ℝ (u '' C)) ≤ Submodule.span ℝ (u '' C) := by
        rintro _ ⟨k, rfl⟩
        exact span_invariant_of_sink_component u f hfu C hC k
      rcases hU _ hinv with hbot | htop
      · exfalso
        have ha : a ∈ C := Relation.ReflTransGen.refl
        have hmem : u a ∈ Submodule.span ℝ (u '' C) := Submodule.subset_span ⟨a, ha, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hu_ne a hmem
      · by_contra hbc
        have hle : Submodule.span ℝ (u '' C) ≤ LinearMap.ker (f b) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, hj, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          by_contra hfb
          exact hbc (Relation.ReflTransGen.tail hj hfb)
        rw [htop, top_le_iff] at hle
        have hmem : u b ∈ LinearMap.ker (f b) := hle ▸ Submodule.mem_top
        exact hfu b (LinearMap.mem_ker.mp hmem)
  · rintro ⟨hspan, hsep, hscc⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟨⟨u i₀, 0, hu_ne i₀⟩⟩, fun U hinv => ?_⟩
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · right
      have hne : ∃ x ∈ U, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hU
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        exact h x hx
      obtain ⟨x, hxU, hx0⟩ := hne
      have hfj : ∃ j : ι, f j x ≠ 0 := by
        by_contra h
        push Not at h
        exact hx0 (hsep x h)
      obtain ⟨j, hfjx⟩ := hfj
      have hstep : ∀ (k : ι), u k ∈ U → ∀ l : ι, ContactArc u f k l → u l ∈ U := by
        intro k hkU l hkl
        have hPl : rankOneProj (u l) (f l) (hfu l) (u k) ∈ U :=
          hinv _ ⟨l, rfl⟩ (Submodule.mem_map_of_mem hkU)
        have hsub : u k - rankOneProj (u l) (f l) (hfu l) (u k) ∈ U := U.sub_mem hkU hPl
        rw [rankOneProj_apply, sub_sub_cancel] at hsub
        have hcoeff : f l (u k) / f l (u l) ≠ 0 := div_ne_zero hkl (hfu l)
        have hsm := U.smul_mem (f l (u k) / f l (u l))⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm
      have huj : u j ∈ U := by
        have hPj : rankOneProj (u j) (f j) (hfu j) x ∈ U :=
          hinv _ ⟨j, rfl⟩ (Submodule.mem_map_of_mem hxU)
        have hsub : x - rankOneProj (u j) (f j) (hfu j) x ∈ U := U.sub_mem hxU hPj
        rw [rankOneProj_apply, sub_sub_cancel] at hsub
        have hcoeff : f j x / f j (u j) ≠ 0 := div_ne_zero hfjx (hfu j)
        have hsm := U.smul_mem (f j x / f j (u j))⁻¹ hsub
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsm
      have hall : ∀ i : ι, u i ∈ U := by
        intro i
        have hreach : DiReach (ContactArc u f) j i := hscc j i
        induction hreach with
        | refl => exact huj
        | tail _ hkl ih => exact hstep _ ih _ hkl
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i

end IrreducibilityCriterion

section TransverseGraphDefs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Occurring kernel lines and image hyperplanes for a generator set `G` of allowed projections:
lines `L` (1D subspaces) and hyperplanes `H` (kernels of nonzero functionals) realized by
corank-one generators in `G`. -/
def OccurringKernelLine (G : Set (Module.End ℝ V)) (L : Submodule ℝ V) : Prop :=
  ∃ P ∈ G, IsCorankOneProj P ∧ LinearMap.ker P = L

def OccurringImageHyperplane (G : Set (Module.End ℝ V)) (H : Submodule ℝ V) : Prop :=
  ∃ P ∈ G, IsCorankOneProj P ∧ LinearMap.range P = H

/-- A vector `u` represents an occurring kernel line of `G`. -/
def IsOccurringKerVec (G : Set (Module.End ℝ V)) (u : V) : Prop :=
  u ≠ 0 ∧ OccurringKernelLine G (Submodule.span ℝ {u})

/-- A functional `f` represents an occurring image hyperplane of `G`. -/
def IsOccurringImgFunc (G : Set (Module.End ℝ V)) (f : Module.Dual ℝ V) : Prop :=
  f ≠ 0 ∧ OccurringImageHyperplane G (LinearMap.ker f)

/-- A bipartite transverse graph structure on finite vertex sets `K` (kernel lines) and `R`
(image hyperplanes), where each `i : K` is represented by `kerVec i ≠ 0`, each `j : R` by
`imgFunc j ≠ 0`, and edges correspond to `imgFunc j (kerVec i) ≠ 0`. -/
structure TransverseGraph (V : Type*) [AddCommGroup V] [Module ℝ V] where
  KerIdx : Type
  ImgIdx : Type
  [kerFin : Fintype KerIdx]
  [imgFin : Fintype ImgIdx]
  [kerDec : DecidableEq KerIdx]
  [imgDec : DecidableEq ImgIdx]
  kerVec : KerIdx → V
  imgFunc : ImgIdx → Module.Dual ℝ V
  kerVec_ne_zero : ∀ i, kerVec i ≠ 0
  imgFunc_ne_zero : ∀ j, imgFunc j ≠ 0
  ker_distinct : ∀ i₁ i₂, Submodule.span ℝ {kerVec i₁} = Submodule.span ℝ {kerVec i₂} → i₁ = i₂
  img_distinct : ∀ j₁ j₂, LinearMap.ker (imgFunc j₁) = LinearMap.ker (imgFunc j₂) → j₁ = j₂

attribute [instance] TransverseGraph.kerFin TransverseGraph.imgFin
  TransverseGraph.kerDec TransverseGraph.imgDec

/-- Adjacency in a `TransverseGraph`: `(i, j)` is an edge iff `imgFunc j (kerVec i) ≠ 0`. -/
def TransverseGraph.Adj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : TransverseGraph V) (i : T.KerIdx) (j : T.ImgIdx) : Prop :=
  T.imgFunc j (T.kerVec i) ≠ 0

/-- Bipartite undirected adjacency on `T.KerIdx ⊕ T.ImgIdx`. -/
def TransverseGraph.BipartiteAdj {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : TransverseGraph V) : (T.KerIdx ⊕ T.ImgIdx) → (T.KerIdx ⊕ T.ImgIdx) → Prop
  | Sum.inl i, Sum.inr j => T.Adj i j
  | Sum.inr j, Sum.inl i => T.Adj i j
  | _, _ => False

/-- Degree of a kernel-line vertex `i` in `T`. -/
noncomputable def TransverseGraph.kerDeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : TransverseGraph V) (i : T.KerIdx) : ℕ :=
  by classical exact (Finset.univ.filter fun j : T.ImgIdx => T.Adj i j).card

/-- Degree of an image-hyperplane vertex `j` in `T`. -/
noncomputable def TransverseGraph.imgDeg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : TransverseGraph V) (j : T.ImgIdx) : ℕ :=
  by classical exact (Finset.univ.filter fun i : T.KerIdx => T.Adj i j).card

/-- A `TransverseGraph` represents the deduplicated transverse graph of generator set `G`. -/
def IsTransverseGraphOf {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : TransverseGraph V) (G : Set (Module.End ℝ V)) : Prop :=
  (∀ L, OccurringKernelLine G L ↔ ∃ i : T.KerIdx, Submodule.span ℝ {T.kerVec i} = L) ∧
  (∀ H, OccurringImageHyperplane G H ↔ ∃ j : T.ImgIdx, LinearMap.ker (T.imgFunc j) = H)

/-- A word `w` has consecutive transverse projections (`ker(P_{t+1}) ∩ im(P_t) = 0`), with
prescribed start kernel `ℝ u` and end image `ker f` (used in Fayers's Completion Theorem and
Section 4 bipartite return paths). -/
def IsTransverseChainWord {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Set (Module.End ℝ V)) (u : V) (f : Module.Dual ℝ V) (w : List (Module.End ℝ V)) :
    Prop :=
  w ≠ [] ∧
  (∀ P ∈ w, P ∈ G ∧ IsCorankOneProj P) ∧
  (∃ P₁ ∈ [w.head!], LinearMap.ker P₁ = Submodule.span ℝ {u}) ∧
  (∃ Pᵣ ∈ [w.getLast!], LinearMap.range Pᵣ = LinearMap.ker f) ∧
  w.IsChain (fun P Q => LinearMap.ker Q ⊓ LinearMap.range P = ⊥)

/-- When `G` is finite and `∀ P ∈ G, IsAllowedGen P`, a finite deduplicated `TransverseGraph`
exists for `G`. -/
lemma exists_transverseGraph [FiniteDimensional ℝ V] {G : Set (Module.End ℝ V)}
    (hGfin : G.Finite) (_hG : ∀ P ∈ G, IsAllowedGen P) :
    ∃ T : TransverseGraph V, IsTransverseGraphOf T G := by
  classical
  let KSet : Set (Submodule ℝ V) := {L | OccurringKernelLine G L}
  let HSet : Set (Submodule ℝ V) := {H | OccurringImageHyperplane G H}
  have hKfin : KSet.Finite := by
    refine (hGfin.image LinearMap.ker).subset ?_
    rintro L ⟨P, hPG, _, rfl⟩
    exact ⟨P, hPG, rfl⟩
  have hHfin : HSet.Finite := by
    refine (hGfin.image LinearMap.range).subset ?_
    rintro H ⟨P, hPG, _, rfl⟩
    exact ⟨P, hPG, rfl⟩
  have hKrep : ∀ L : KSet, ∃ u : V, u ≠ 0 ∧ Submodule.span ℝ {u} = L.1 := by
    rintro ⟨L, P, _, hP, hPL⟩
    obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
    have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
    have hu0 : u ≠ 0 := fun hu => hfu0 (by simp [hu])
    refine ⟨u, hu0, ?_⟩
    have hker : LinearMap.ker P = Submodule.span ℝ {u} := by
      rw [hPeq hfu0, rankOneProj_ker]
    exact hker.symm.trans hPL
  have hHrep : ∀ H : HSet, ∃ f : Module.Dual ℝ V, f ≠ 0 ∧ LinearMap.ker f = H.1 := by
    rintro ⟨H, P, _, hP, hPH⟩
    obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
    have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
    have hf0 : f ≠ 0 := fun hf => hfu0 (by simp [hf])
    refine ⟨f, hf0, ?_⟩
    have hrange : LinearMap.range P = LinearMap.ker f := by
      rw [hPeq hfu0, rankOneProj_range]
    exact hrange.symm.trans hPH
  letI : Fintype KSet := hKfin.fintype
  letI : Fintype HSet := hHfin.fintype
  let eK : Fin (Fintype.card KSet) ≃ KSet := (Fintype.equivFin KSet).symm
  let eH : Fin (Fintype.card HSet) ≃ HSet := (Fintype.equivFin HSet).symm
  refine ⟨{
    KerIdx := Fin (Fintype.card KSet)
    ImgIdx := Fin (Fintype.card HSet)
    kerVec := fun i => Classical.choose (hKrep (eK i))
    imgFunc := fun j => Classical.choose (hHrep (eH j))
    kerVec_ne_zero := fun i => (Classical.choose_spec (hKrep (eK i))).1
    imgFunc_ne_zero := fun j => (Classical.choose_spec (hHrep (eH j))).1
    ker_distinct := fun i₁ i₂ h => by
      have h1 := (Classical.choose_spec (hKrep (eK i₁))).2
      have h2 := (Classical.choose_spec (hKrep (eK i₂))).2
      exact eK.injective (Subtype.ext (h1.symm.trans (h.trans h2)))
    img_distinct := fun j₁ j₂ h => by
      have h1 := (Classical.choose_spec (hHrep (eH j₁))).2
      have h2 := (Classical.choose_spec (hHrep (eH j₂))).2
      exact eH.injective (Subtype.ext (h1.symm.trans (h.trans h2)))
  }, ?_⟩
  constructor
  · intro L
    constructor
    · intro hL
      refine ⟨eK.symm ⟨L, hL⟩, ?_⟩
      dsimp only
      rw [eK.apply_symm_apply]
      exact (Classical.choose_spec (hKrep ⟨L, hL⟩)).2
    · rintro ⟨i, rfl⟩
      have hmem := (eK i).2
      rwa [← (Classical.choose_spec (hKrep (eK i))).2] at hmem
  · intro H
    constructor
    · intro hH
      refine ⟨eH.symm ⟨H, hH⟩, ?_⟩
      dsimp only
      rw [eH.apply_symm_apply]
      exact (Classical.choose_spec (hHrep ⟨H, hH⟩)).2
    · rintro ⟨j, rfl⟩
      have hmem := (eH j).2
      rwa [← (Classical.choose_spec (hHrep (eH j))).2] at hmem

/-- Connectivity of the transverse graph when `IsIrreducibleAct G` and `dim V ≥ 2`. -/
theorem transverse_connected [FiniteDimensional ℝ V] {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P) (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V) {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    Nonempty T.KerIdx ∧ Nonempty T.ImgIdx ∧
      ∀ a b : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj a b := by
  have hhas_proj : ∃ P ∈ G, IsCorankOneProj P := by
    by_contra hnone
    push Not at hnone
    have hG1 : ∀ P ∈ G, P = 1 := fun P hP => (hG P hP).resolve_right (hnone P hP)
    haveI : Nontrivial V := hirr.1
    obtain ⟨v, hv0⟩ := exists_ne (0 : V)
    have hinv : ∀ P ∈ G, Submodule.map P (Submodule.span ℝ {v}) ≤ Submodule.span ℝ {v} := by
      intro P hP
      rw [hG1 P hP, Module.End.one_eq_id, Submodule.map_id]
    rcases hirr.2 (Submodule.span ℝ {v}) hinv with hbot | htop
    · rw [Submodule.span_singleton_eq_bot] at hbot
      exact hv0 hbot
    · have h1 : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
      rw [htop, finrank_top] at h1
      omega
  have hKerNE : Nonempty T.KerIdx := by
    obtain ⟨P, hPG, hP⟩ := hhas_proj
    obtain ⟨i, _⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
    exact ⟨i⟩
  have hImgNE : Nonempty T.ImgIdx := by
    obtain ⟨P, hPG, hP⟩ := hhas_proj
    obtain ⟨j, _⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
    exact ⟨j⟩
  refine ⟨hKerNE, hImgNE, ?_⟩
  have hG_reach : ∀ (C : Set (T.KerIdx ⊕ T.ImgIdx)),
      (∀ x ∈ C, ∀ y, T.BipartiteAdj x y → y ∈ C) →
      C.Nonempty → ∀ x : T.KerIdx ⊕ T.ImgIdx, x ∈ C := by
    intro C hclosed hCne
    let U : Submodule ℝ V := Submodule.span ℝ {T.kerVec i | i ∈ {i | Sum.inl i ∈ C}}
    have hU_inv : ∀ P ∈ G, Submodule.map P U ≤ U := by
      intro P hPG
      rcases hG P hPG with rfl | hP
      · rw [Module.End.one_eq_id, Submodule.map_id]
      · obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
        have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
        have hP' : P = rankOneProj u f hfu0 := hPeq hfu0
        obtain ⟨i₀, hi₀⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
        obtain ⟨j₀, hj₀⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
        have hker_eq : Submodule.span ℝ {T.kerVec i₀} = Submodule.span ℝ {u} := by
          rw [hi₀, hP', rankOneProj_ker]
        have himg_eq : LinearMap.ker (T.imgFunc j₀) = LinearMap.ker f := by
          rw [hj₀, hP', rankOneProj_range]
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨i, hiC, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hP', rankOneProj_apply]
        by_cases hfi : f (T.kerVec i) = 0
        · simp only [hfi, zero_div, zero_smul, sub_zero]
          exact Submodule.subset_span ⟨i, hiC, rfl⟩
        · have hji : T.Adj i j₀ := by
            intro h0
            have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j₀) := LinearMap.mem_ker.mpr h0
            rw [himg_eq, LinearMap.mem_ker] at hmem
            exact hfi hmem
          have hj₀C : Sum.inr j₀ ∈ C := hclosed (Sum.inl i) hiC (Sum.inr j₀) hji
          have hj₀i₀ : T.Adj i₀ j₀ := by
            intro h0
            have hmem : T.kerVec i₀ ∈ LinearMap.ker (T.imgFunc j₀) := LinearMap.mem_ker.mpr h0
            rw [himg_eq, LinearMap.mem_ker] at hmem
            have hu_mem : u ∈ Submodule.span ℝ {T.kerVec i₀} := by
              rw [hker_eq]
              exact Submodule.subset_span (Set.mem_singleton u)
            rw [Submodule.mem_span_singleton] at hu_mem
            obtain ⟨c, hc⟩ := hu_mem
            apply hfu0
            rw [← hc, map_smul, hmem, smul_zero]
          have hi₀C : Sum.inl i₀ ∈ C := hclosed (Sum.inr j₀) hj₀C (Sum.inl i₀) hj₀i₀
          have hu_mem : u ∈ U := by
            have hu_span : u ∈ Submodule.span ℝ {T.kerVec i₀} := by
              rw [hker_eq]
              exact Submodule.subset_span (Set.mem_singleton u)
            rw [Submodule.mem_span_singleton] at hu_span
            obtain ⟨c, rfl⟩ := hu_span
            exact U.smul_mem c (Submodule.subset_span ⟨i₀, hi₀C, rfl⟩)
          exact U.sub_mem (Submodule.subset_span ⟨i, hiC, rfl⟩) (U.smul_mem _ hu_mem)
    have hC_has_ker : ∃ i : T.KerIdx, Sum.inl i ∈ C := by
      obtain ⟨x, hx⟩ := hCne
      rcases x with i | j
      · exact ⟨i, hx⟩
      · have hex : ∃ i : T.KerIdx, T.Adj i j := by
          obtain ⟨P, hPG, hP, hPr⟩ := (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩
          obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
          have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
          have hP' : P = rankOneProj u f hfu0 := hPeq hfu0
          obtain ⟨i, hi⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
          refine ⟨i, ?_⟩
          intro h0
          have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
          rw [← hPr, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
          have hu_mem : u ∈ Submodule.span ℝ {T.kerVec i} := by
            rw [hi, hP', rankOneProj_ker]
            exact Submodule.subset_span (Set.mem_singleton u)
          rw [Submodule.mem_span_singleton] at hu_mem
          obtain ⟨c, hc⟩ := hu_mem
          exact hfu0 (by rw [← hc, map_smul, hmem, smul_zero])
        obtain ⟨i, hij⟩ := hex
        exact ⟨i, hclosed (Sum.inr j) hx (Sum.inl i) hij⟩
    have hU_top : U = ⊤ := by
      rcases hirr.2 U hU_inv with hbot | htop
      · exfalso
        obtain ⟨i, hi⟩ := hC_has_ker
        have hmem : T.kerVec i ∈ U := Submodule.subset_span ⟨i, hi, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact T.kerVec_ne_zero i hmem
      · exact htop
    have h_all_ker : ∀ i : T.KerIdx, Sum.inl i ∈ C := by
      intro i
      by_contra hiC
      have hexj : ∃ j : T.ImgIdx, T.Adj i j := by
        obtain ⟨P, hPG, hP, hPk⟩ := (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩
        obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
        have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
        have hP' : P = rankOneProj u f hfu0 := hPeq hfu0
        obtain ⟨j, hj⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
        refine ⟨j, ?_⟩
        intro h0
        have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
        rw [hj, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
        have hu_mem : u ∈ Submodule.span ℝ {T.kerVec i} := by
          rw [← hPk, hP', rankOneProj_ker]
          exact Submodule.subset_span (Set.mem_singleton u)
        rw [Submodule.mem_span_singleton] at hu_mem
        obtain ⟨c, hc⟩ := hu_mem
        exact hfu0 (by rw [← hc, map_smul, hmem, smul_zero])
      obtain ⟨j, hij⟩ := hexj
      have hjC : Sum.inr j ∉ C := fun hj => hiC (hclosed (Sum.inr j) hj (Sum.inl i) hij)
      have hUle : U ≤ LinearMap.ker (T.imgFunc j) := by
        rw [Submodule.span_le]
        rintro _ ⟨i', hi'C, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        by_contra hne
        exact hjC (hclosed (Sum.inl i') hi'C (Sum.inr j) hne)
      rw [hU_top, top_le_iff] at hUle
      have h0 : LinearMap.ker (T.imgFunc j) = ⊤ := hUle
      apply T.imgFunc_ne_zero j
      ext x
      have hx : x ∈ LinearMap.ker (T.imgFunc j) := h0 ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
    intro x
    rcases x with i | j
    · exact h_all_ker i
    · obtain ⟨P, hPG, hP, hPr⟩ := (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩
      obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
      have hfu0 : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
      have hP' : P = rankOneProj u f hfu0 := hPeq hfu0
      obtain ⟨i, hi⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
      have hij : T.Adj i j := by
        intro h0
        have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
        rw [← hPr, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
        have hu_mem : u ∈ Submodule.span ℝ {T.kerVec i} := by
          rw [hi, hP', rankOneProj_ker]
          exact Submodule.subset_span (Set.mem_singleton u)
        rw [Submodule.mem_span_singleton] at hu_mem
        obtain ⟨c, hc⟩ := hu_mem
        exact hfu0 (by rw [← hc, map_smul, hmem, smul_zero])
      exact hclosed (Sum.inl i) (h_all_ker i) (Sum.inr j) hij
  intro a b
  exact hG_reach {y | DiReach T.BipartiteAdj a y}
    (fun x hx y hxy => Relation.ReflTransGen.tail hx hxy)
    ⟨a, Relation.ReflTransGen.refl⟩ b

end TransverseGraphDefs

section FayersCompletion

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private lemma getLast!_eq_getLast {α : Type*} [Inhabited α] (l : List α) (hl : l ≠ []) :
    l.getLast! = l.getLast hl := by
  cases l with
  | nil => contradiction
  | cons _ _ =>
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_some_getLast hl]
    rfl

/-- Product of a transverse chain of corank-one projections `P_r ∘ ... ∘ P_1` has kernel
`ker P_1` and image `range P_r` (Fayers's Completion Theorem induction step). -/
lemma transverseChain_ker_and_range {w : List (Module.End ℝ V)}
    (hw_ne : w ≠ []) (hw_proj : ∀ P ∈ w, IsCorankOneProj P)
    (hw_chain : w.IsChain (fun P Q => LinearMap.ker Q ⊓ LinearMap.range P = ⊥)) :
    LinearMap.ker (evalWord w) = LinearMap.ker w.head! ∧
    LinearMap.range (evalWord w) = LinearMap.range w.getLast! := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hw_ne
  | append_singleton w Q ih =>
    have hQ : IsCorankOneProj Q := hw_proj Q (by simp)
    rcases eq_or_ne w [] with rfl | hw_ne'
    · have hhead : ([Q] : List (Module.End ℝ V)).head! = Q := rfl
      have hlast : ([Q] : List (Module.End ℝ V)).getLast! = Q := by
        rw [getLast!_eq_getLast [Q] (by simp)]
        simp
      rw [List.nil_append, evalWord_singleton, hhead, hlast]
      exact ⟨rfl, rfl⟩
    · have hw_proj' : ∀ P ∈ w, IsCorankOneProj P := fun P hP =>
        hw_proj P (List.mem_append_left [Q] hP)
      rw [List.isChain_append] at hw_chain
      rcases hw_chain with ⟨hw_chain', _, hlink⟩
      obtain ⟨ih_ker, ih_range⟩ := ih hw_ne' hw_proj' hw_chain'
      let P := w.getLast hw_ne'
      have hP_last : w.getLast? = some P := List.getLast?_eq_some_getLast hw_ne'
      have hP_mem : P ∈ w := List.getLast_mem hw_ne'
      have hPQ : LinearMap.ker Q ⊓ LinearMap.range P = ⊥ :=
        hlink P hP_last Q rfl
      have hP_last! : w.getLast! = P := getLast!_eq_getLast w hw_ne'
      rw [hP_last!] at ih_range
      have hker_Q : LinearMap.ker Q ⊓ LinearMap.range (evalWord w) = ⊥ := by
        rwa [ih_range]
      have hker_eq : LinearMap.ker (Q * evalWord w) = LinearMap.ker (evalWord w) := by
        apply le_antisymm
        · intro x hx
          rw [LinearMap.mem_ker, Module.End.mul_apply] at hx
          have hmem : evalWord w x ∈ LinearMap.ker Q ⊓ LinearMap.range (evalWord w) :=
            ⟨hx, ⟨x, rfl⟩⟩
          rw [hker_Q, Submodule.mem_bot] at hmem
          exact LinearMap.mem_ker.mpr hmem
        · intro x hx
          rw [LinearMap.mem_ker, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
      have hrange_eq : LinearMap.range (Q * evalWord w) = LinearMap.range Q := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Module.End.mul_eq_comp, LinearMap.range_comp]
          exact LinearMap.map_le_range
        · have hrn1 := LinearMap.finrank_range_add_finrank_ker (Q * evalWord w)
          have hrn2 := LinearMap.finrank_range_add_finrank_ker (evalWord w)
          have hrnQ := LinearMap.finrank_range_add_finrank_ker Q
          have hP_proj : IsCorankOneProj P := hw_proj' P hP_mem
          have hrank_w : Module.finrank ℝ (LinearMap.range (evalWord w)) = Module.finrank ℝ V - 1 := by
            have := LinearMap.finrank_range_add_finrank_ker P
            rw [← ih_range, hP_proj.2] at this
            omega
          rw [hker_eq] at hrn1
          have hrn_eq : Module.finrank ℝ (LinearMap.range (Q * evalWord w)) =
              Module.finrank ℝ (LinearMap.range (evalWord w)) := by omega
          rw [hrn_eq, hrank_w, hQ.2] at *
          omega
      have hhead : (w ++ [Q]).head! = w.head! := List.head!_append [Q] hw_ne'
      have hlast : (w ++ [Q]).getLast! = Q := by
        rw [getLast!_eq_getLast (w ++ [Q]) (by simp)]
        simp
      rw [evalWord_concat, hhead, hlast]
      exact ⟨hker_eq.trans ih_ker, hrange_eq⟩

omit [FiniteDimensional ℝ V] in
private lemma evalWord_replicate_flatten {w : List (Module.End ℝ V)} (m : ℕ) :
    evalWord (List.replicate m w).flatten = (evalWord w) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, evalWord_append, ih, pow_succ]

/-- **Fayers's Completion Theorem** (proved directly from scratch — zero external axioms!):
In a finite irreducible corank-one projection monoid on `V` (`dim V ≥ 2`), for every occurring
kernel vector `u` and occurring image functional `f` with `f u ≠ 0`, `rankOneProj u f hfu`
lies in `GenMonoid G`, and is realized by a power of a transverse chain word from `u` to `f`
(hence giving a return path from `u` to `f` in Section 4). -/
theorem fayers_completion {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {u : V} (hu : IsOccurringKerVec G u)
    {f : Module.Dual ℝ V} (hf : IsOccurringImgFunc G f)
    (hfu : f u ≠ 0) :
    rankOneProj u f hfu ∈ GenMonoid G ∧
    ∃ w : List (Module.End ℝ V),
      IsTransverseChainWord G u f w ∧
      ∃ m : ℕ, 0 < m ∧ evalWord (List.replicate m w).flatten = rankOneProj u f hfu := by
  classical
  let GP : Set (Module.End ℝ V) := {P ∈ G | IsCorankOneProj P}
  have hGP_irr : IsIrreducibleAct GP := by
    refine ⟨hirr.1, fun U hU => hirr.2 U fun P hP => ?_⟩
    rcases hG P hP with rfl | hPproj
    · rw [Module.End.one_eq_id, Submodule.map_id]
    · exact hU P ⟨hP, hPproj⟩
  obtain ⟨P_u, hP_uG, hP_u_proj, hP_u_ker⟩ := hu.2
  have hP_u_mem : P_u ∈ GP := ⟨hP_uG, hP_u_proj⟩
  have : Nonempty GP := ⟨⟨P_u, hP_u_mem⟩⟩
  let u₀ : GP → V := fun P => (exists_rankOneProj_of_corankOne P.2.2).choose
  let f₀ : GP → Module.Dual ℝ V := fun P => (exists_rankOneProj_of_corankOne P.2.2).choose_spec.choose
  have hfu₀ : ∀ P : GP, f₀ P (u₀ P) ≠ 0 := fun P => by
    have h := (exists_rankOneProj_of_corankOne P.2.2).choose_spec.choose_spec.1
    rw [h]; exact one_ne_zero
  have hP_eq : ∀ P : GP, P.1 = rankOneProj (u₀ P) (f₀ P) (hfu₀ P) := fun P =>
    (exists_rankOneProj_of_corankOne P.2.2).choose_spec.choose_spec.2.1 (hfu₀ P)
  have hrange_GP : Set.range (fun P : GP => rankOneProj (u₀ P) (f₀ P) (hfu₀ P)) = GP := by
    ext Q
    constructor
    · rintro ⟨P, rfl⟩
      dsimp only
      rw [← hP_eq P]
      exact P.2
    · intro hQ
      exact ⟨⟨Q, hQ⟩, (hP_eq ⟨Q, hQ⟩).symm⟩
  have hscc : IsStronglyConnected (ContactArc u₀ f₀) := by
    rw [← hrange_GP] at hGP_irr
    exact ((irreducible_iff_span_sep_scc u₀ f₀ hfu₀).mp hGP_irr).2.2
  obtain ⟨P_f, hP_fG, hP_f_proj, hP_f_range⟩ := hf.2
  let i₁ : GP := ⟨P_u, hP_u_mem⟩
  let iᵣ : GP := ⟨P_f, ⟨hP_fG, hP_f_proj⟩⟩
  have hreach : DiReach (ContactArc u₀ f₀) iᵣ i₁ := hscc iᵣ i₁
  have hex_chain : ∀ a : GP, DiReach (ContactArc u₀ f₀) a i₁ →
      ∃ l : List GP, l ≠ [] ∧ l.head? = some a ∧ l.getLast? = some i₁ ∧
      l.IsChain (ContactArc u₀ f₀) := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[i₁], by simp, rfl, rfl, List.isChain_singleton _⟩
    | head hac _ ih =>
      obtain ⟨l, hl_ne, hl_head, hl_last, hl_chain⟩ := ih
      refine ⟨_ :: l, by simp, rfl, ?_, ?_⟩
      · cases l with
        | nil => contradiction
        | cons _ _ => exact hl_last
      · cases l with
        | nil => contradiction
        | cons _ _ =>
          simp only [List.head?_cons, Option.some.injEq] at hl_head
          subst hl_head
          exact List.isChain_cons_cons.mpr ⟨hac, hl_chain⟩
  obtain ⟨l, hl_ne, hl_head, hl_last, hl_chain⟩ := hex_chain iᵣ hreach
  let w : List (Module.End ℝ V) := l.reverse.map Subtype.val
  have hw_ne : w ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp [w] at hlen
    exact hl_ne hlen
  have hw_G : ∀ P ∈ w, P ∈ G ∧ IsCorankOneProj P := by
    intro P hP
    rw [List.mem_map] at hP
    obtain ⟨Q, _, rfl⟩ := hP
    exact Q.2
  have hw_head : w.head! = P_u := by
    have h1 : w.head? = some P_u := by
      change (l.reverse.map Subtype.val).head? = some P_u
      rw [List.head?_map, List.head?_reverse, hl_last]
      rfl
    cases hw : w with
    | nil => exact (hw_ne hw).elim
    | cons x xs =>
      rw [hw] at h1
      simp only [List.head?_cons, Option.some.injEq] at h1
      simp [h1]
  have hw_last : w.getLast! = P_f := by
    have h1 : w.getLast? = some P_f := by
      change (l.reverse.map Subtype.val).getLast? = some P_f
      rw [List.getLast?_map, List.getLast?_reverse, hl_head]
      rfl
    rw [getLast!_eq_getLast w hw_ne]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hw_ne).symm.trans h1)
  have hw_chain : w.IsChain (fun P Q => LinearMap.ker Q ⊓ LinearMap.range P = ⊥) := by
    have hrev_chain : l.reverse.IsChain (fun A B => ContactArc u₀ f₀ B A) :=
      List.isChain_reverse.mpr hl_chain
    change (l.reverse.map Subtype.val).IsChain (fun P Q => LinearMap.ker Q ⊓ LinearMap.range P = ⊥)
    rw [List.isChain_map]
    refine List.IsChain.imp (fun {A B} hBA => ?_) hrev_chain
    have hkerB : LinearMap.ker B.1 = Submodule.span ℝ {u₀ B} := by
      rw [hP_eq B, rankOneProj_ker]
    have hrangeA : LinearMap.range A.1 = LinearMap.ker (f₀ A) := by
      rw [hP_eq A, rankOneProj_range]
    rw [hkerB, hrangeA, eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx_span, hx_ker⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx_span
    obtain ⟨c, rfl⟩ := hx_span
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, smul_eq_mul] at hx_ker
    have hc : c = 0 := (mul_eq_zero.mp hx_ker).resolve_right hBA
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  have hM_kr := transverseChain_ker_and_range hw_ne (fun P hP => (hw_G P hP).2) hw_chain
  rw [hw_head, hw_last, hP_u_ker, hP_f_range] at hM_kr
  let M : Module.End ℝ V := evalWord w
  have hM_mem : M ∈ GenMonoid G := evalWord_mem_genMonoid fun P hP => (hw_G P hP).1
  have hpowers : ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ M ^ m = M ^ (m + k) := by
    have hinj : ¬ Function.Injective (fun n : ℕ => M ^ (n + 1)) := by
      intro hinj
      have hinf : Set.Infinite (Set.range (fun n : ℕ => M ^ (n + 1))) :=
        Set.infinite_range_of_injective hinj
      refine hinf (hfin.subset ?_)
      rintro _ ⟨n, rfl⟩
      exact (GenMonoid G).pow_mem hM_mem (n + 1)
    rw [Function.not_injective_iff] at hinj
    rcases hinj with ⟨a, b, hab, hne⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    refine ⟨a + 1, b - a, Nat.succ_pos a, Nat.sub_pos_of_lt hlt, ?_⟩
    have heq : a + 1 + (b - a) = b + 1 := by omega
    rw [heq]
    exact hab
  obtain ⟨m₀, k, hm₀, hk, hmk⟩ := hpowers
  have hpow_period : ∀ t : ℕ, M ^ m₀ = M ^ (m₀ + t * k) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_mul, one_mul, ← add_assoc, pow_add, ← ih, ← pow_add, hmk]
  obtain ⟨r, hr, hle⟩ : ∃ r : ℕ, 0 < r ∧ m₀ ≤ r * k := ⟨m₀, hm₀, Nat.le_mul_of_pos_right m₀ hk⟩
  let m : ℕ := r * k
  have hm_pos : 0 < m := Nat.mul_pos hr hk
  have hm_idem : M ^ m * M ^ m = M ^ m := by
    obtain ⟨s, hs⟩ : ∃ s : ℕ, m = m₀ + s := ⟨m - m₀, (Nat.add_sub_cancel' hle).symm⟩
    calc M ^ m * M ^ m = M ^ (m + m) := (pow_add M m m).symm
      _ = M ^ (m₀ + s + r * k) := by rw [← hs]
      _ = M ^ (m₀ + r * k + s) := by ring_nf
      _ = M ^ (m₀ + r * k) * M ^ s := pow_add M (m₀ + r * k) s
      _ = M ^ m₀ * M ^ s := by rw [← hpow_period r]
      _ = M ^ (m₀ + s) := (pow_add M m₀ s).symm
      _ = M ^ m := by rw [← hs]
  have hfu_bot : Submodule.span ℝ {u} ⊓ LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx_span, hx_ker⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx_span
    obtain ⟨c, rfl⟩ := hx_span
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, smul_eq_mul] at hx_ker
    have hc : c = 0 := (mul_eq_zero.mp hx_ker).resolve_right hfu
    rw [hc, zero_smul]
    exact Submodule.zero_mem _
  have hpow_ker_range : ∀ n : ℕ, 0 < n →
      LinearMap.ker (M ^ n) = Submodule.span ℝ {u} ∧
      LinearMap.range (M ^ n) = LinearMap.ker f := by
    intro n hn
    induction n with
    | zero => contradiction
    | succ n ih =>
      cases n with
      | zero => simpa using hM_kr
      | succ n =>
        obtain ⟨ih_ker, ih_range⟩ := ih (Nat.succ_pos n)
        rw [pow_succ]
        have hker : LinearMap.ker (M ^ (n + 1) * M) = LinearMap.ker M := by
          apply le_antisymm
          · intro x hx
            rw [LinearMap.mem_ker, Module.End.mul_apply] at hx
            have hmem : M x ∈ Submodule.span ℝ {u} ⊓ LinearMap.ker f := by
              refine ⟨?_, ?_⟩
              · rw [← ih_ker]; exact hx
              · rw [← hM_kr.2]; exact ⟨x, rfl⟩
            rw [hfu_bot, Submodule.mem_bot] at hmem
            exact LinearMap.mem_ker.mpr hmem
          · intro x hx
            rw [LinearMap.mem_ker, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
        have hrange : LinearMap.range (M ^ (n + 1) * M) = LinearMap.range (M ^ (n + 1)) := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Module.End.mul_eq_comp, LinearMap.range_comp]
            exact LinearMap.map_le_range
          · have hrn1 := LinearMap.finrank_range_add_finrank_ker (M ^ (n + 1) * M)
            have hrn2 := LinearMap.finrank_range_add_finrank_ker M
            have hker_dim : Module.finrank ℝ (LinearMap.ker (M ^ (n + 1) * M)) =
                Module.finrank ℝ (LinearMap.ker M) := by rw [hker]
            have hrn3 := LinearMap.finrank_range_add_finrank_ker (M ^ (n + 1))
            have hker_dim2 : Module.finrank ℝ (LinearMap.ker (M ^ (n + 1))) =
                Module.finrank ℝ (LinearMap.ker M) := by rw [ih_ker, hM_kr.1]
            omega
        exact ⟨hker.trans hM_kr.1, hrange.trans ih_range⟩
  obtain ⟨hm_ker, hm_range⟩ := hpow_ker_range m hm_pos
  have hMm_eq : M ^ m = rankOneProj u f hfu := by
    ext x
    have hx_sub : x - (f x / f u) • u ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu, sub_self]
    have hx_range : x - (f x / f u) • u ∈ LinearMap.range (M ^ m) := by
      rw [hm_range]; exact hx_sub
    have hfix : (M ^ m) (x - (f x / f u) • u) = x - (f x / f u) • u :=
      (IsProjection.apply_mem_range hm_idem _).mp hx_range
    have hu_ker : (M ^ m) u = 0 := by
      rw [← LinearMap.mem_ker, hm_ker]
      exact Submodule.subset_span (Set.mem_singleton u)
    rw [map_sub, map_smul, hu_ker, smul_zero, sub_zero] at hfix
    rw [hfix, rankOneProj_apply]
  have hMm_mem : rankOneProj u f hfu ∈ GenMonoid G := by
    rw [← hMm_eq]
    exact (GenMonoid G).pow_mem hM_mem m
  refine ⟨hMm_mem, w, ⟨hw_ne, hw_G, ?_, ?_, hw_chain⟩, m, hm_pos, ?_⟩
  · refine ⟨w.head!, List.mem_singleton.mpr rfl, ?_⟩
    rw [hw_head, hP_u_ker]
  · refine ⟨w.getLast!, List.mem_singleton.mpr rfl, ?_⟩
    rw [hw_last, hP_f_range]
  · rw [evalWord_replicate_flatten, hMm_eq]

end FayersCompletion

section SignedRepresentatives

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Signed representatives** (Section 3, pp. 2–3):
If `GenMonoid G` is finite and irreducible (`dim V ≥ 2`), and `T` is its transverse graph,
then we can rescale each `T.kerVec i` and `T.imgFunc j` to nonzero representatives `u i` and
`f j` (preserving their lines/hyperplanes) such that every contact `f j (u i)` lies in
`{0, 1, -1}` and every transverse pair has `rankOneProj (u i) (f j) ∈ GenMonoid G`. -/
theorem exists_signed_representatives {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    ∃ (u : T.KerIdx → V) (f : T.ImgIdx → Module.Dual ℝ V),
      (∀ i, Submodule.span ℝ {u i} = Submodule.span ℝ {T.kerVec i} ∧ u i ≠ 0) ∧
      (∀ j, LinearMap.ker (f j) = LinearMap.ker (T.imgFunc j) ∧ f j ≠ 0) ∧
      (∀ i j, f j (u i) = 0 ∨ f j (u i) = 1 ∨ f j (u i) = -1) ∧
      (∀ i j, f j (u i) ≠ 0 ↔ T.Adj i j) := by
  classical
  obtain ⟨⟨i₀⟩, ⟨j₀⟩, _hconn⟩ := transverse_connected hG hirr hdim hT
  have hE0_ker : IsOccurringKerVec G (T.kerVec i₀) :=
    ⟨T.kerVec_ne_zero i₀, (hT.1 (Submodule.span ℝ {T.kerVec i₀})).mpr ⟨i₀, rfl⟩⟩
  have hex_edge0 : ∃ j : T.ImgIdx, T.Adj i₀ j := by
    obtain ⟨P, hPG, hP, hPker⟩ := hE0_ker.2
    obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
    have hfu0 : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
    have hP' : P = rankOneProj u' f' hfu0 := hPeq hfu0
    obtain ⟨j, hj⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
    refine ⟨j, ?_⟩
    intro h0
    have hmem : T.kerVec i₀ ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
    rw [hj, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
    have hu_mem : u' ∈ Submodule.span ℝ {T.kerVec i₀} := by
      rw [← hPker, hP', rankOneProj_ker]
      exact Submodule.subset_span (Set.mem_singleton u')
    rw [Submodule.mem_span_singleton] at hu_mem
    obtain ⟨c, hc⟩ := hu_mem
    exact hfu0 (by rw [← hc, map_smul, hmem, smul_zero])
  obtain ⟨j₁, h01⟩ := hex_edge0
  let u₀ : V := (T.imgFunc j₁ (T.kerVec i₀))⁻¹ • T.kerVec i₀
  let f₀ : Module.Dual ℝ V := T.imgFunc j₁
  have hfu0 : f₀ u₀ = 1 := by
    simp [u₀, f₀, map_smul, smul_eq_mul, inv_mul_cancel₀ h01]
  have hfu0_ne : f₀ u₀ ≠ 0 := by rw [hfu0]; exact one_ne_zero
  have hu0_occ : IsOccurringKerVec G u₀ := by
    refine ⟨fun h => hfu0_ne (by simp [h]), ?_⟩
    have hspan : Submodule.span ℝ {u₀} = Submodule.span ℝ {T.kerVec i₀} := by
      apply Submodule.span_singleton_eq_span_singleton.mpr
      refine ⟨Units.mk0 (T.imgFunc j₁ (T.kerVec i₀)) h01, ?_⟩
      change T.imgFunc j₁ (T.kerVec i₀) • u₀ = T.kerVec i₀
      simp [u₀, smul_smul, mul_inv_cancel₀ h01]
    rw [hspan]
    exact hE0_ker.2
  have hf0_occ : IsOccurringImgFunc G f₀ :=
    ⟨T.imgFunc_ne_zero j₁, (hT.2 (LinearMap.ker f₀)).mpr ⟨j₁, rfl⟩⟩
  have hE0_mem : rankOneProj u₀ f₀ hfu0_ne ∈ GenMonoid G :=
    (fayers_completion hG hfin hirr hdim hu0_occ hf0_occ hfu0_ne).1
  let E₀ : Module.End ℝ V := 1 - rankOneProj u₀ f₀ hfu0_ne
  let b₀ := Module.finBasis ℝ V
  let toMat := LinearMap.toMatrixAlgEquiv b₀
  let adjEnd (M : Module.End ℝ V) : Module.End ℝ V := toMat.symm (toMat M).adjugate
  have hadj_mul : ∀ A B : Module.End ℝ V, adjEnd (A * B) = adjEnd B * adjEnd A := by
    intro A B
    simp only [adjEnd, map_mul, Matrix.adjugate_mul_distrib]
  have hadj_one : adjEnd 1 = 1 := by
    simp [adjEnd, map_one, Matrix.adjugate_one]
  have hadj_rankOne : ∀ (u' : V) (f' : Module.Dual ℝ V) (hne : f' u' ≠ 0),
      adjEnd (rankOneProj u' f' hne) = 1 - rankOneProj u' f' hne := by
    intro u' f' hne
    let K := LinearMap.ker f'
    let bK := Module.finBasis ℝ K
    let v : Option (Fin (Module.finrank ℝ K)) → V := fun
      | none => u'
      | some j => (bK j : V)
    have hv_indep : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hf0 : f' (∑ o, g o • v o) = 0 := by rw [hg, map_zero]
      rw [map_sum, Fintype.sum_option] at hf0
      have hsum_k : ∑ j : Fin (Module.finrank ℝ K), f' (g (some j) • v (some j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hj : f' (bK j : V) = 0 := LinearMap.mem_ker.mp (bK j).2
        simp [v, map_smul, hj]
      rw [hsum_k, add_zero] at hf0
      have hg0 : g none = 0 := by
        simp only [v, map_smul, smul_eq_mul] at hf0
        exact (mul_eq_zero.mp hf0).resolve_right hne
      have hrest : ∑ j : Fin (Module.finrank ℝ K), g (some j) • bK j = 0 := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
        rw [← hg, Fintype.sum_option, hg0, zero_smul, zero_add]
      have hcoeff := (Fintype.linearIndependent_iff.mp bK.linearIndependent) _ hrest
      rintro (_ | j)
      · exact hg0
      · exact hcoeff j
    have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      intro x _
      have hxK : x - (f' x / f' u') • u' ∈ K := by
        rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
      have hmemK : (⟨x - (f' x / f' u') • u', hxK⟩ : K) ∈ Submodule.span ℝ (Set.range bK) := by
        rw [bK.span_eq]; trivial
      have hmemV : x - (f' x / f' u') • u' ∈ Submodule.span ℝ (Set.range v) := by
        have hmap : Submodule.map K.subtype (Submodule.span ℝ (Set.range bK)) ≤ Submodule.span ℝ (Set.range v) := by
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨some j, rfl⟩
        exact hmap (Submodule.mem_map_of_mem hmemK)
      have hu : (f' x / f' u') • u' ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
      simpa using Submodule.add_mem _ hmemV hu
    let b := Module.Basis.mk hv_indep hv_span
    let P := rankOneProj u' f' hne
    have hPmat : LinearMap.toMatrixAlgEquiv b P = Matrix.diagonal (Option.elim · 0 (fun _ => 1)) := by
      ext i j
      rw [LinearMap.toMatrixAlgEquiv_apply, Matrix.diagonal_apply]
      cases j with
      | none =>
        have h0 : P (b none) = 0 := by
          simp only [b, Module.Basis.coe_mk, v, P, rankOneProj_self]
        rw [h0, map_zero, Finsupp.zero_apply]
        cases i <;> simp
      | some j₀ =>
        have h1 : P (b (some j₀)) = b (some j₀) := by
          simp only [b, Module.Basis.coe_mk, v]
          exact rankOneProj_apply_of_ker hne (LinearMap.mem_ker.mp (bK j₀).2)
        rw [h1, b.repr_self, Finsupp.single_apply]
        cases i with
        | none => simp
        | some i₀ => simp [eq_comm]
    have hPadj_mat : (LinearMap.toMatrixAlgEquiv b P).adjugate =
        Matrix.diagonal (Option.elim · 1 (fun _ => 0)) := by
      rw [hPmat, Matrix.adjugate_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply]
      split_ifs with hij <;> try rfl
      subst hij
      cases i with
      | none =>
        simp only [Option.elim_none]
        apply Finset.prod_eq_one
        intro k hk
        cases k with
        | none => simp at hk
        | some _ => rfl
      | some i₀ =>
        simp only [Option.elim_some]
        apply Finset.prod_eq_zero (i := none)
        · simp [Finset.mem_erase]
        · rfl
    have h1sub_mat : LinearMap.toMatrixAlgEquiv b (1 - P) =
        Matrix.diagonal (Option.elim · 1 (fun _ => 0)) := by
      rw [map_sub, map_one, hPmat]
      ext i j
      cases i <;> cases j <;> simp [Matrix.diagonal_apply, Matrix.one_apply]
    let e : Option (Fin (Module.finrank ℝ K)) ≃ Fin (Module.finrank ℝ V) :=
      Fintype.equivOfCardEq (by
        have hrn := LinearMap.finrank_range_add_finrank_ker f'
        have hsurj : LinearMap.range f' = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro c
          exact ⟨(c / f' u') • u', by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
        rw [hsurj, finrank_top, Module.finrank_self] at hrn
        simp only [Fintype.card_option, Fintype.card_fin]
        change Module.finrank ℝ (LinearMap.ker f') + 1 = Module.finrank ℝ V
        omega)
    let b' : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := b.reindex e
    have hb'_adj : (LinearMap.toMatrixAlgEquiv b' P).adjugate =
        LinearMap.toMatrixAlgEquiv b' (1 - P) := by
      have hconj_rel : ∀ A : Module.End ℝ V,
          LinearMap.toMatrixAlgEquiv b' A =
            (LinearMap.toMatrixAlgEquiv b A).reindex e e := by
        intro A
        ext i j
        simp only [LinearMap.toMatrixAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          b', Module.Basis.coe_reindex, Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply]
        rfl
      rw [hconj_rel P, hconj_rel (1 - P), Matrix.adjugate_reindex, hPadj_mat, h1sub_mat]
    let C := LinearMap.toMatrix b' b₀ LinearMap.id
    let D := LinearMap.toMatrix b₀ b' LinearMap.id
    have hCD : C * D = 1 := by
      rw [← LinearMap.toMatrix_comp b₀ b' b₀, LinearMap.id_comp, LinearMap.toMatrix_id]
    have hDC : D * C = 1 := by
      rw [← LinearMap.toMatrix_comp b' b₀ b', LinearMap.id_comp, LinearMap.toMatrix_id]
    have hadj_conj : ∀ A : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ,
        C * A.adjugate * D = (C * A * D).adjugate := by
      intro A
      have hdetC : C.det * D.det = 1 := by
        rw [← Matrix.det_mul, hCD, Matrix.det_one]
      have hCD' : C.adjugate = C.det • D := by
        calc C.adjugate = C.adjugate * 1 := (Matrix.mul_one _).symm
          _ = C.adjugate * (C * D) := by rw [hCD]
          _ = (C.adjugate * C) * D := (Matrix.mul_assoc _ _ _).symm
          _ = (C.det • 1) * D := by rw [Matrix.adjugate_mul]
          _ = C.det • D := by simp
      have hDC' : D.adjugate = D.det • C := by
        calc D.adjugate = 1 * D.adjugate := (Matrix.one_mul _).symm
          _ = (C * D) * D.adjugate := by rw [hCD]
          _ = C * (D * D.adjugate) := Matrix.mul_assoc _ _ _
          _ = C * (D.det • 1) := by rw [Matrix.mul_adjugate]
          _ = D.det • C := by simp
      rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hCD', hDC']
      simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← Matrix.mul_assoc]
      rw [hdetC, one_smul]
    have hmat_conj : ∀ A : Module.End ℝ V,
        toMat A = C * LinearMap.toMatrixAlgEquiv b' A * D := by
      intro A
      have h1 : toMat A = LinearMap.toMatrix b₀ b₀ A := rfl
      have h2 : A = (LinearMap.id ∘ₗ A) ∘ₗ LinearMap.id := rfl
      rw [h1]
      conv_lhs => rw [h2, LinearMap.toMatrix_comp b₀ b' b₀, LinearMap.toMatrix_comp b' b' b₀]
      rfl
    apply toMat.injective
    simp only [adjEnd, AlgEquiv.apply_symm_apply]
    rw [hmat_conj P, hmat_conj (1 - P), ← hadj_conj, hb'_adj]
  let AdjMonoid : Set (Module.End ℝ V) := adjEnd '' (GenMonoid G : Set (Module.End ℝ V))
  have hadj_fin : AdjMonoid.Finite := hfin.image adjEnd
  have hE0_adj : adjEnd (rankOneProj u₀ f₀ hfu0_ne) = E₀ := hadj_rankOne u₀ f₀ hfu0_ne
  have hE0_mem_adj : E₀ ∈ AdjMonoid := ⟨rankOneProj u₀ f₀ hfu0_ne, hE0_mem, hE0_adj⟩
  have hAdj_mul : ∀ X ∈ AdjMonoid, ∀ Y ∈ AdjMonoid, X * Y ∈ AdjMonoid := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨B * A, (GenMonoid G).mul_mem hB hA, hadj_mul B A⟩
  have hAdj_one : 1 ∈ AdjMonoid := ⟨1, (GenMonoid G).one_mem, hadj_one⟩
  have hAdj_irr : IsIrreducibleAct AdjMonoid := by
    refine ⟨hirr.1, fun U hU => hirr.2 U fun P hPG => ?_⟩
    rcases hG P hPG with rfl | hPproj
    · rw [Module.End.one_eq_id, Submodule.map_id]
    · obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
      have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
      have hP' : P = rankOneProj u' f' hne := hPeq hne
      have h1sub_mem : 1 - P ∈ AdjMonoid := by
        refine ⟨P, Submonoid.subset_closure hPG, ?_⟩
        rw [hP', hadj_rankOne u' f' hne]
      have hinv := hU (1 - P) h1sub_mem
      rw [Submodule.map_le_iff_le_comap] at hinv ⊢
      intro x hx
      have hmem := hinv hx
      rw [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply] at hmem
      rw [Submodule.mem_comap]
      exact (sub_sub_cancel x (P x)) ▸ U.sub_mem hx hmem
  have hE0_span_top : Submodule.span ℝ {X u₀ | X ∈ AdjMonoid} = ⊤ := by
    let U : Submodule ℝ V := Submodule.span ℝ {X u₀ | X ∈ AdjMonoid}
    have hU_inv : ∀ X ∈ AdjMonoid, Submodule.map X U ≤ U := by
      intro X hX
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨Y, hY, rfl⟩
      exact Submodule.subset_span ⟨X * Y, hAdj_mul X hX Y hY, rfl⟩
    rcases hAdj_irr.2 U hU_inv with hbot | htop
    · exfalso
      have hu0_mem : u₀ ∈ U := Submodule.subset_span ⟨1, hAdj_one, rfl⟩
      rw [hbot, Submodule.mem_bot] at hu0_mem
      exact hfu0_ne (by simp [hu0_mem])
    · exact htop
  have hker_rep : ∀ i : T.KerIdx, ∃ X ∈ AdjMonoid,
      let u := (X * E₀) u₀
      u ≠ 0 ∧ Submodule.span ℝ {u} = Submodule.span ℝ {T.kerVec i} := by
    intro i
    obtain ⟨j, hij⟩ : ∃ j : T.ImgIdx, T.Adj i j := by
      have hi_occ : IsOccurringKerVec G (T.kerVec i) :=
        ⟨T.kerVec_ne_zero i, (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩⟩
      obtain ⟨P, hPG, hP, hPker⟩ := hi_occ.2
      obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
      have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
      have hP' : P = rankOneProj u' f' hne := hPeq hne
      obtain ⟨j, hj⟩ := (hT.2 (LinearMap.range P)).mp ⟨P, hPG, hP, rfl⟩
      refine ⟨j, ?_⟩
      intro h0
      have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
      rw [hj, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
      have hu_mem : u' ∈ Submodule.span ℝ {T.kerVec i} := by
        rw [← hPker, hP', rankOneProj_ker]
        exact Submodule.subset_span (Set.mem_singleton u')
      rw [Submodule.mem_span_singleton] at hu_mem
      obtain ⟨c, hc⟩ := hu_mem
      exact hne (by rw [← hc, map_smul, hmem, smul_zero])
    have hij' : T.imgFunc j (T.kerVec i) ≠ 0 := hij
    have hi_occ : IsOccurringKerVec G (T.kerVec i) :=
      ⟨T.kerVec_ne_zero i, (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩⟩
    have hj_occ : IsOccurringImgFunc G (T.imgFunc j) :=
      ⟨T.imgFunc_ne_zero j, (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩⟩
    have hP_mem : rankOneProj (T.kerVec i) (T.imgFunc j) hij' ∈ GenMonoid G :=
      (fayers_completion hG hfin hirr hdim hi_occ hj_occ hij').1
    let E_ij : Module.End ℝ V := 1 - rankOneProj (T.kerVec i) (T.imgFunc j) hij'
    have hE_ij_mem : E_ij ∈ AdjMonoid :=
      ⟨rankOneProj (T.kerVec i) (T.imgFunc j) hij', hP_mem, hadj_rankOne _ _ hij'⟩
    have hex_X : ∃ Y ∈ AdjMonoid, T.imgFunc j (Y u₀) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hle : Submodule.span ℝ {Y u₀ | Y ∈ AdjMonoid} ≤ LinearMap.ker (T.imgFunc j) := by
        rw [Submodule.span_le]
        rintro _ ⟨Y, hY, rfl⟩
        exact LinearMap.mem_ker.mpr (hnone Y hY)
      rw [hE0_span_top, top_le_iff] at hle
      apply T.imgFunc_ne_zero j
      ext x
      have hx : x ∈ LinearMap.ker (T.imgFunc j) := hle ▸ Submodule.mem_top
      exact LinearMap.mem_ker.mp hx
    obtain ⟨Y, hY, hYj⟩ := hex_X
    refine ⟨E_ij * Y, hAdj_mul E_ij hE_ij_mem Y hY, ?_⟩
    have hE0_u0 : E₀ u₀ = u₀ := by
      simp [E₀, rankOneProj_apply, hfu0]
    have hval : ((E_ij * Y) * E₀) u₀ = (T.imgFunc j (Y u₀) / T.imgFunc j (T.kerVec i)) • T.kerVec i := by
      simp [E_ij, Module.End.mul_apply, hE0_u0]
    have hcoeff : T.imgFunc j (Y u₀) / T.imgFunc j (T.kerVec i) ≠ 0 := div_ne_zero hYj hij'
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact smul_ne_zero hcoeff (T.kerVec_ne_zero i)
    · rw [hval, Submodule.span_singleton_eq_span_singleton]
      refine ⟨(Units.mk0 _ hcoeff)⁻¹, ?_⟩
      change ((Units.mk0 _ hcoeff)⁻¹ : ℝ) • ((T.imgFunc j (Y u₀) / T.imgFunc j (T.kerVec i)) • T.kerVec i) = T.kerVec i
      rw [smul_smul]
      simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [inv_mul_cancel₀ hcoeff, one_smul]
  have hE0_dual_span_top : Submodule.span ℝ {dualEnd X f₀ | X ∈ AdjMonoid} = ⊤ := by
    let W : Submodule ℝ (Module.Dual ℝ V) := Submodule.span ℝ {dualEnd X f₀ | X ∈ AdjMonoid}
    have hW_inv : ∀ Q ∈ dualSet G, Submodule.map Q W ≤ W := by
      rintro _ ⟨P, hPG, rfl⟩
      rcases hG P hPG with rfl | hPproj
      · rw [dualEnd_one, Module.End.one_eq_id, Submodule.map_id]
      · obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hPproj
        have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
        have hP' : P = rankOneProj u' f' hne := hPeq hne
        have h1sub_mem : 1 - P ∈ AdjMonoid := ⟨P, Submonoid.subset_closure hPG, hP' ▸ hadj_rankOne u' f' hne⟩
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨X, hX, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        have hmem1 : dualEnd (X * (1 - P)) f₀ ∈ W :=
          Submodule.subset_span ⟨X * (1 - P), hAdj_mul X hX (1 - P) h1sub_mem, rfl⟩
        have heq : dualEnd P (dualEnd X f₀) = dualEnd X f₀ - dualEnd (X * (1 - P)) f₀ := by
          ext z
          simp [dualEnd_apply, Module.End.mul_apply]
        rw [heq]
        exact W.sub_mem (Submodule.subset_span ⟨X, hX, rfl⟩) hmem1
    have hdual_irr := (isIrreducibleAct_dualSet_iff G).mpr hirr
    rcases hdual_irr.2 W hW_inv with hbot | htop
    · exfalso
      have hf0_mem : f₀ ∈ W := Submodule.subset_span ⟨1, hAdj_one, by simp⟩
      rw [hbot, Submodule.mem_bot] at hf0_mem
      exact hfu0_ne (by simp [hf0_mem])
    · exact htop
  have himg_rep : ∀ j : T.ImgIdx, ∃ Y ∈ AdjMonoid,
      let f := dualEnd (E₀ * Y) f₀
      f ≠ 0 ∧ LinearMap.ker f = LinearMap.ker (T.imgFunc j) := by
    intro j
    obtain ⟨i, hij⟩ : ∃ i : T.KerIdx, T.Adj i j := by
      have hj_occ : IsOccurringImgFunc G (T.imgFunc j) :=
        ⟨T.imgFunc_ne_zero j, (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩⟩
      obtain ⟨P, hPG, hP, hPrange⟩ := hj_occ.2
      obtain ⟨u', f', hfu', hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
      have hne : f' u' ≠ 0 := by rw [hfu']; exact one_ne_zero
      have hP' : P = rankOneProj u' f' hne := hPeq hne
      obtain ⟨i, hi⟩ := (hT.1 (LinearMap.ker P)).mp ⟨P, hPG, hP, rfl⟩
      refine ⟨i, ?_⟩
      intro h0
      have hmem : T.kerVec i ∈ LinearMap.ker (T.imgFunc j) := LinearMap.mem_ker.mpr h0
      rw [← hPrange, hP', rankOneProj_range, LinearMap.mem_ker] at hmem
      have hu_mem : u' ∈ Submodule.span ℝ {T.kerVec i} := by
        rw [hi, hP', rankOneProj_ker]
        exact Submodule.subset_span (Set.mem_singleton u')
      rw [Submodule.mem_span_singleton] at hu_mem
      obtain ⟨c, hc⟩ := hu_mem
      exact hne (by rw [← hc, map_smul, hmem, smul_zero])
    have hij' : T.imgFunc j (T.kerVec i) ≠ 0 := hij
    have hi_occ : IsOccurringKerVec G (T.kerVec i) :=
      ⟨T.kerVec_ne_zero i, (hT.1 (Submodule.span ℝ {T.kerVec i})).mpr ⟨i, rfl⟩⟩
    have hj_occ : IsOccurringImgFunc G (T.imgFunc j) :=
      ⟨T.imgFunc_ne_zero j, (hT.2 (LinearMap.ker (T.imgFunc j))).mpr ⟨j, rfl⟩⟩
    have hP_mem : rankOneProj (T.kerVec i) (T.imgFunc j) hij' ∈ GenMonoid G :=
      (fayers_completion hG hfin hirr hdim hi_occ hj_occ hij').1
    let E_ij : Module.End ℝ V := 1 - rankOneProj (T.kerVec i) (T.imgFunc j) hij'
    have hE_ij_mem : E_ij ∈ AdjMonoid :=
      ⟨rankOneProj (T.kerVec i) (T.imgFunc j) hij', hP_mem, hadj_rankOne _ _ hij'⟩
    have hex_X : ∃ X ∈ AdjMonoid, (dualEnd X f₀) (T.kerVec i) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hle : Submodule.span ℝ {dualEnd X f₀ | X ∈ AdjMonoid} ≤
          LinearMap.ker (Module.Dual.eval ℝ V (T.kerVec i)) := by
        rw [Submodule.span_le]
        rintro _ ⟨X, hX, rfl⟩
        exact LinearMap.mem_ker.mpr (hnone X hX)
      rw [hE0_dual_span_top, top_le_iff] at hle
      have hmem : T.imgFunc j ∈ LinearMap.ker (Module.Dual.eval ℝ V (T.kerVec i)) :=
        hle ▸ Submodule.mem_top
      exact hij' (LinearMap.mem_ker.mp hmem)
    obtain ⟨X, hX, hXi⟩ := hex_X
    refine ⟨X * E_ij, hAdj_mul X hX E_ij hE_ij_mem, ?_⟩
    have hE0_apply : ∀ y : V, f₀ (E₀ y) = f₀ y := fun y => by
      simp [E₀, rankOneProj_apply, hfu0]
    have hval : dualEnd (E₀ * (X * E_ij)) f₀ =
        ((dualEnd X f₀) (T.kerVec i) / T.imgFunc j (T.kerVec i)) • T.imgFunc j := by
      ext z
      simp only [dualEnd_apply, Module.End.mul_apply, hE0_apply, E_ij, LinearMap.sub_apply,
        Module.End.one_apply, rankOneProj_apply, sub_sub_cancel, map_smul, smul_eq_mul,
        LinearMap.smul_apply]
      ring
    have hcoeff : (dualEnd X f₀) (T.kerVec i) / T.imgFunc j (T.kerVec i) ≠ 0 := div_ne_zero hXi hij'
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact smul_ne_zero hcoeff (T.imgFunc_ne_zero j)
    · rw [hval]
      ext z
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hcoeff, fun h => Or.inr h⟩
  let X_ker : T.KerIdx → Module.End ℝ V := fun i => (hker_rep i).choose
  let Y_img : T.ImgIdx → Module.End ℝ V := fun j => (himg_rep j).choose
  let u : T.KerIdx → V := fun i => (X_ker i * E₀) u₀
  let f : T.ImgIdx → Module.Dual ℝ V := fun j => dualEnd (E₀ * Y_img j) f₀
  refine ⟨u, f, ?_, ?_, ?_, ?_⟩
  · intro i
    have hspec := (hker_rep i).choose_spec
    exact ⟨hspec.2.2, hspec.2.1⟩
  · intro j
    have hspec := (himg_rep j).choose_spec
    exact ⟨hspec.2.2, hspec.2.1⟩
  · intro i j
    have hX_mem : X_ker i ∈ AdjMonoid := (hker_rep i).choose_spec.1
    have hY_mem : Y_img j ∈ AdjMonoid := (himg_rep j).choose_spec.1
    let Z : Module.End ℝ V := Y_img j * X_ker i
    have hZ_mem : Z ∈ AdjMonoid := hAdj_mul (Y_img j) hY_mem (X_ker i) hX_mem
    have hE0_Z_ne : E₀ * Z * E₀ = (f₀ (Z u₀)) • E₀ := by
      ext x
      simp only [E₀, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
        rankOneProj_apply, sub_sub_cancel, LinearMap.smul_apply, map_smul, smul_smul,
        hfu0, div_one]
      congr 1
      ring
    have hE0_idem : E₀ * E₀ = E₀ := by
      ext x
      simp [E₀, Module.End.mul_apply, rankOneProj_apply, hfu0]
    have hpow_E : ∀ n : ℕ, (E₀ * Z * E₀) ^ (n + 1) = (f₀ (Z u₀)) ^ (n + 1) • E₀ := by
      intro n
      induction n with
      | zero => simp [hE0_Z_ne]
      | succ n ih =>
        rw [pow_succ', ih, hE0_Z_ne, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          smul_smul, hE0_idem, pow_succ']
        congr 1
        ring
    have hfin_pow : Set.Finite {r : ℝ | ∃ n : ℕ, (f₀ (Z u₀)) ^ n = r} := by
      let S : Set (Module.End ℝ V) := {M | ∃ n : ℕ, (E₀ * Z * E₀) ^ (n + 1) = M}
      have hS_fin : S.Finite := by
        refine hadj_fin.subset ?_
        rintro _ ⟨n, rfl⟩
        have hEZ_mem : E₀ * Z * E₀ ∈ AdjMonoid :=
          hAdj_mul _ (hAdj_mul _ hE0_mem_adj _ hZ_mem) _ hE0_mem_adj
        clear hpow_E hZ_mem hE0_Z_ne
        induction n with
        | zero => simpa using hEZ_mem
        | succ n ih => rw [pow_succ']; exact hAdj_mul _ hEZ_mem _ ih
      have hE0_ne : E₀ ≠ 0 := by
        intro h0
        have hu0_0 : E₀ u₀ = 0 := by rw [h0]; rfl
        have h1 : E₀ u₀ = u₀ := by simp [E₀, rankOneProj_apply, hfu0]
        rw [h1] at hu0_0
        exact hfu0_ne (by simp [hu0_0])
      let φ : ℝ → Module.End ℝ V := fun r => r • E₀
      have hφ_inj : Function.Injective φ := fun a b hab => smul_left_injective ℝ hE0_ne hab
      have hsub : φ '' {r : ℝ | ∃ n : ℕ, (f₀ (Z u₀)) ^ (n + 1) = r} ⊆ S := by
        rintro _ ⟨r, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (hpow_E n)⟩
      have hfin1 : {r : ℝ | ∃ n : ℕ, (f₀ (Z u₀)) ^ (n + 1) = r}.Finite :=
        Set.Finite.of_finite_image (hS_fin.subset hsub) (hφ_inj.injOn)
      have hunion : {r : ℝ | ∃ n : ℕ, (f₀ (Z u₀)) ^ n = r} =
          insert 1 {r : ℝ | ∃ n : ℕ, (f₀ (Z u₀)) ^ (n + 1) = r} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨_ | n, rfl⟩
          · left; simp
          · right; exact ⟨n, rfl⟩
        · rintro (rfl | ⟨n, rfl⟩)
          · exact ⟨0, by simp⟩
          · exact ⟨n + 1, rfl⟩
      rw [hunion]
      exact hfin1.insert 1
    have hE0_u0 : E₀ u₀ = u₀ := by simp [E₀, rankOneProj_apply, hfu0]
    have hE0_apply : ∀ y : V, f₀ (E₀ y) = f₀ y := fun y => by
      simp [E₀, rankOneProj_apply, hfu0]
    have hval_eq : f j (u i) = f₀ (Z u₀) := by
      simp [f, u, Z, dualEnd_apply, Module.End.mul_apply, hE0_u0, hE0_apply]
    rw [hval_eq]
    exact eq_zero_or_pm_one_of_finite_powers hfin_pow
  · intro i j
    have hui_span : Submodule.span ℝ {u i} = Submodule.span ℝ {T.kerVec i} := (hker_rep i).choose_spec.2.2
    have hfj_ker : LinearMap.ker (f j) = LinearMap.ker (T.imgFunc j) := (himg_rep j).choose_spec.2.2
    have hui_mem : u i ∈ Submodule.span ℝ {T.kerVec i} := by
      rw [← hui_span]; exact Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_span_singleton] at hui_mem
    obtain ⟨c, hc⟩ := hui_mem
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hc
      exact (hker_rep i).choose_spec.2.1 hc.symm
    change f j (u i) ≠ 0 ↔ T.imgFunc j (T.kerVec i) ≠ 0
    have h1 : f j (u i) ≠ 0 ↔ u i ∉ LinearMap.ker (f j) := by simp [LinearMap.mem_ker]
    have h2 : T.imgFunc j (T.kerVec i) ≠ 0 ↔ T.kerVec i ∉ LinearMap.ker (T.imgFunc j) := by
      simp [LinearMap.mem_ker]
    rw [h1, h2, hfj_ker, ← hc, LinearMap.mem_ker, LinearMap.mem_ker, map_smul, smul_eq_mul,
      mul_eq_zero, not_or]
    exact ⟨fun h => h.2, fun h => ⟨hc0, h⟩⟩

end SignedRepresentatives

section SquareRestrictionAndLemma2

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **2×2 contact-square restriction** (Section 3, Lemma 2 first paragraph):
If `u₁, u₂ : V` are linearly independent (nonproportional), `f₁, f₂ : Dual ℝ V` are linearly
independent (nonproportional), all four pairings `fᵢ (uⱼ)` are nonzero, and the monoid generated
by `rankOneProj u₁ f₁` and `rankOneProj u₂ f₂` is finite, then the 2×2 contact determinant
`f₁ u₁ * f₂ u₂ - f₁ u₂ * f₂ u₁` is nonzero!
Note: stated generally for any finite-dimensional `V` (including subspace restrictions `ker f`!). -/
theorem contact_square_det_ne_zero
    (u₁ u₂ : V) (f₁ f₂ : Module.Dual ℝ V)
    (hu_indep : LinearIndependent ℝ ![u₁, u₂])
    (hf_indep : LinearIndependent ℝ ![f₁, f₂])
    (h11 : f₁ u₁ ≠ 0) (h12 : f₁ u₂ ≠ 0) (h21 : f₂ u₁ ≠ 0) (h22 : f₂ u₂ ≠ 0)
    (hfin : Set.Finite
      (GenMonoid ({rankOneProj u₁ f₁ h11, rankOneProj u₂ f₂ h22} : Set (Module.End ℝ V)) :
        Set (Module.End ℝ V))) :
    f₁ u₁ * f₂ u₂ - f₁ u₂ * f₂ u₁ ≠ 0 := by
  intro hdet
  let P₁ := rankOneProj u₁ f₁ h11
  let P₂ := rankOneProj u₂ f₂ h22
  let X : Module.End ℝ V := P₂ * P₁
  have hX_mem : X ∈ GenMonoid ({P₁, P₂} : Set (Module.End ℝ V)) :=
    (GenMonoid _).mul_mem (Submonoid.subset_closure (by simp)) (Submonoid.subset_closure (by simp))
  have hX_fin : Set.Finite {Y : Module.End ℝ V | ∃ n : ℕ, X ^ n = Y} := by
    refine hfin.subset ?_
    rintro Y ⟨n, rfl⟩
    exact (GenMonoid _).pow_mem hX_mem n
  have hss := semisimple_one_of_finite_powers X hX_fin
  let w : V := (f₁ u₂) • u₁ - (f₁ u₁) • u₂
  have hw0 : w ≠ 0 := by
    intro hw
    have hcomb : (f₁ u₂) • u₁ + (-f₁ u₁) • u₂ = 0 := by
      simpa [w, sub_eq_add_neg, neg_smul] using hw
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![f₁ u₂, -f₁ u₁] i • ![u₁, u₂] i = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have h0 := (linearIndependent_iff'.mp hu_indep) Finset.univ ![f₁ u₂, -f₁ u₁] hsum 1 (Finset.mem_univ 1)
    simp at h0
    exact h11 h0
  have hw_ker : w ∈ LinearMap.ker (X - 1) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hf1w : f₁ w = 0 := by
      simp [w, map_sub, map_smul, smul_eq_mul, mul_comm]
    have hf2w : f₂ w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul]
      linarith
    have hP1w : P₁ w = w := rankOneProj_apply_of_ker h11 hf1w
    have hP2w : P₂ w = w := rankOneProj_apply_of_ker h22 hf2w
    simp [X, Module.End.mul_apply, hP1w, hP2w]
  have hex1 : ∃ v₁ : V, f₁ v₁ ≠ 0 ∧ f₂ v₁ = 0 := by
    by_contra hnone
    push Not at hnone
    have hcomb : f₂ u₁ • f₁ + (-f₁ u₁) • f₂ = 0 := by
      ext z
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hz2 : f₂ (f₂ u₁ • z - f₂ z • u₁) = 0 := by
        simp [map_sub, map_smul, smul_eq_mul, mul_comm]
      have hz1 : f₁ (f₂ u₁ • z - f₂ z • u₁) = 0 := by
        by_contra hne
        exact hnone (f₂ u₁ • z - f₂ z • u₁) hne hz2
      simp only [map_sub, map_smul, smul_eq_mul] at hz1
      linarith
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![f₂ u₁, -f₁ u₁] i • ![f₁, f₂] i = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have h0 := (linearIndependent_iff'.mp hf_indep) Finset.univ ![f₂ u₁, -f₁ u₁] hsum 1 (Finset.mem_univ 1)
    simp at h0
    exact h11 h0
  have hex2 : ∃ v₂ : V, f₁ v₂ = 0 ∧ f₂ v₂ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hcomb : f₂ u₁ • f₁ + (-f₁ u₁) • f₂ = 0 := by
      ext z
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have hz1 : f₁ (f₁ u₁ • z - f₁ z • u₁) = 0 := by
        simp [map_sub, map_smul, smul_eq_mul, mul_comm]
      have hz2 : f₂ (f₁ u₁ • z - f₁ z • u₁) = 0 :=
        hnone (f₁ u₁ • z - f₁ z • u₁) hz1
      simp only [map_sub, map_smul, smul_eq_mul] at hz2
      linarith
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![f₂ u₁, -f₁ u₁] i • ![f₁, f₂] i = 0 := by
      simpa [Fin.sum_univ_two] using hcomb
    have h0 := (linearIndependent_iff'.mp hf_indep) Finset.univ ![f₂ u₁, -f₁ u₁] hsum 1 (Finset.mem_univ 1)
    simp at h0
    exact h11 h0
  obtain ⟨v₁, hv11, hv12⟩ := hex1
  obtain ⟨v₂, hv21, hv22⟩ := hex2
  have hT_surj : ∀ a b : ℝ, ∃ x : V, f₁ x = a ∧ f₂ x = b := by
    intro a b
    refine ⟨(a / f₁ v₁) • v₁ + (b / f₂ v₂) • v₂, ?_, ?_⟩
    · simp [map_add, map_smul, smul_eq_mul, hv21, div_mul_cancel₀ _ hv11]
    · simp [map_add, map_smul, smul_eq_mul, hv12, div_mul_cancel₀ _ hv22]
  obtain ⟨x, hx1, hx2⟩ := hT_surj (-(f₁ u₁ * f₁ u₂)) (f₁ u₁ * f₂ u₂ - f₁ u₂ * f₂ u₁)
  have hw_range : w ∈ LinearMap.range (X - 1) := by
    refine ⟨x, ?_⟩
    rw [LinearMap.sub_apply, Module.End.one_apply]
    simp only [X, Module.End.mul_apply, P₂, P₁, rankOneProj_apply]
    have hP1x : f₂ (x - (f₁ x / f₁ u₁) • u₁) = f₂ x - (f₁ x / f₁ u₁) * f₂ u₁ := by
      simp [map_sub, map_smul, smul_eq_mul]
    rw [hP1x, hx1, hx2, hdet]
    have hcoef1 : -(-(f₁ u₁ * f₁ u₂) / f₁ u₁) = f₁ u₂ := by field_simp [h11]
    have hcoef2 : -((0 - -(f₁ u₁ * f₁ u₂) / f₁ u₁ * f₂ u₁) / f₂ u₂) = -f₁ u₁ := by
      have heq : f₁ u₂ * f₂ u₁ = f₁ u₁ * f₂ u₂ := by linarith
      field_simp [h11, h22]
      linarith
    calc x - (-(f₁ u₁ * f₁ u₂) / f₁ u₁) • u₁ -
          ((0 - -(f₁ u₁ * f₁ u₂) / f₁ u₁ * f₂ u₁) / f₂ u₂) • u₂ - x
        = (-( -(f₁ u₁ * f₁ u₂) / f₁ u₁)) • u₁ +
            (-((0 - -(f₁ u₁ * f₁ u₂) / f₁ u₁ * f₂ u₁) / f₂ u₂)) • u₂ := by
          simp only [sub_eq_add_neg, neg_smul]; abel
    _ = (f₁ u₂) • u₁ + (-f₁ u₁) • u₂ := by rw [hcoef1, hcoef2]
    _ = w := by simp [w, sub_eq_add_neg, neg_smul]
  have hbot : w ∈ LinearMap.ker (X - 1) ⊓ LinearMap.range (X - 1) := ⟨hw_ker, hw_range⟩
  rw [hss, Submodule.mem_bot] at hbot
  exact hw0 hbot

private lemma linIndep_two_of_not_prop {M : Type*} [AddCommGroup M] [Module ℝ M]
    {a b : M} (_ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ¬ ∃ c : ℝ, a = c • b) : LinearIndependent ℝ ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc0 : c 0 = 0 := by
    by_contra hne
    apply hab
    refine ⟨-(c 1) / c 0, ?_⟩
    have hmul : c 0 • a = (-c 1) • b := by
      have hsub := eq_neg_of_add_eq_zero_left hc
      simpa [neg_smul] using hsub
    have := congrArg ((c 0)⁻¹ • ·) hmul
    simpa [smul_smul, hne, div_eq_inv_mul, mul_comm] using this
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right hb
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private lemma not_adj_case1
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (u v₁ v₂ : W) (f g₁ g₂ : Module.Dual ℝ W)
    (hfu : f u = 1) (hfv₁ : f v₁ = 1) (hfv₂ : f v₂ = 1)
    (hg₁u : g₁ u = 1) (hg₁v₁ : g₁ v₁ = -1) (hg₁v₂ : g₁ v₂ = 0)
    (hg₂u : g₂ u = 1) (hg₂v₁ : g₂ v₁ = 0) (hg₂v₂ : g₂ v₂ = -1)
    (hfin : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W))) :
    False := by
  have hg1v1_ne : g₁ v₁ ≠ 0 := by rw [hg₁v₁]; norm_num
  have hg2v2_ne : g₂ v₂ ≠ 0 := by rw [hg₂v₂]; norm_num
  have hfu_ne : f u ≠ 0 := by rw [hfu]; norm_num
  let Q₁ := rankOneProj v₁ g₁ hg1v1_ne
  let Q₂ := rankOneProj v₂ g₂ hg2v2_ne
  let Q₃ := rankOneProj u f hfu_ne
  let X := Q₃ * Q₂ * Q₁
  let S : Set (Module.End ℝ W) := {Q₁, Q₂, Q₃}
  have hS_sub : S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
      (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} := by
    intro P hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨v₁, g₁, hg1v1_ne, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨v₂, g₂, hg2v2_ne, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨u, f, hfu_ne, Or.inl rfl, Or.inl rfl, rfl⟩
  have hX_mem : X ∈ GenMonoid S :=
    (GenMonoid S).mul_mem
      ((GenMonoid S).mul_mem (Submonoid.subset_closure (by simp [S]))
        (Submonoid.subset_closure (by simp [S])))
      (Submonoid.subset_closure (by simp [S]))
  have hQ1u : Q₁ u = u + v₁ := by
    simp only [Q₁, rankOneProj_apply, hg₁u, hg₁v₁]; module
  have hQ1v1 : Q₁ v₁ = 0 := rankOneProj_self v₁ g₁ hg1v1_ne
  have hQ1v2 : Q₁ v₂ = v₂ := rankOneProj_apply_of_ker hg1v1_ne hg₁v₂
  have hQ2u : Q₂ u = u + v₂ := by
    simp only [Q₂, rankOneProj_apply, hg₂u, hg₂v₂]; module
  have hQ2v1 : Q₂ v₁ = v₁ := rankOneProj_apply_of_ker hg2v2_ne hg₂v₁
  have hQ2v2 : Q₂ v₂ = 0 := rankOneProj_self v₂ g₂ hg2v2_ne
  have hQ3u : Q₃ u = 0 := rankOneProj_self u f hfu_ne
  have hQ3v1 : Q₃ v₁ = v₁ - u := by
    simp only [Q₃, rankOneProj_apply, hfu, hfv₁]; module
  have hQ3v2 : Q₃ v₂ = v₂ - u := by
    simp only [Q₃, rankOneProj_apply, hfu, hfv₂]; module
  let z : W := (-2 : ℝ) • u + v₁ + v₂
  have hz0 : z ≠ 0 := by
    intro h0
    have hval : g₁ z = 0 := by rw [h0, map_zero]
    simp only [z, map_add, map_smul, smul_eq_mul, hg₁u, hg₁v₁, hg₁v₂] at hval
    norm_num at hval
  have hXu : X u = z := by
    simp only [X, Module.End.mul_apply, map_add, hQ1u, hQ2u, hQ2v1, hQ3u, hQ3v1, hQ3v2, z]
    module
  have hXz : X z = (-2 : ℝ) • z := by
    simp only [X, Module.End.mul_apply, z, map_add, map_smul, map_zero, hQ1u, hQ1v1, hQ1v2,
      hQ2u, hQ2v1, hQ2v2, hQ3u, hQ3v1, hQ3v2]
    module
  have hpow : ∀ n : ℕ, (X ^ (n + 1)) u = (-2 : ℝ) ^ n • z := by
    intro n
    induction n with
    | zero => simp [hXu]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hXz, smul_smul, pow_succ']
      congr 1
      ring
  have hfin_pow : Set.Finite {r : ℝ | ∃ n : ℕ, (-2 : ℝ) ^ n = r} := by
    let φ : ℝ → W := fun r => r • z
    have hφ_inj : Function.Injective φ := fun a b hab => smul_left_injective ℝ hz0 hab
    have himg_sub : φ '' {r : ℝ | ∃ n : ℕ, (-2 : ℝ) ^ n = r} ⊆ (fun M : Module.End ℝ W => M u) '' (GenMonoid S : Set (Module.End ℝ W)) := by
      rintro _ ⟨r, ⟨n, rfl⟩, rfl⟩
      exact ⟨X ^ (n + 1), (GenMonoid S).pow_mem hX_mem (n + 1), hpow n⟩
    have hfin_ev : ((fun M : Module.End ℝ W => M u) '' (GenMonoid S : Set (Module.End ℝ W))).Finite :=
      (hfin S hS_sub).image _
    exact Set.Finite.of_finite_image (hfin_ev.subset himg_sub) hφ_inj.injOn
  rcases eq_zero_or_pm_one_of_finite_powers hfin_pow with h | h | h <;> norm_num at h

private lemma not_adj_case2
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (u v₁ v₂ : W) (f g₁ g₂ : Module.Dual ℝ W)
    (hfu : f u = 1) (hfv₁ : f v₁ = 1) (hfv₂ : f v₂ = 1)
    (hg₁u : g₁ u = 1) (hg₁v₁ : g₁ v₁ = -1) (hg₁v₂ : g₁ v₂ = 0)
    (hg₂u : g₂ u = 1) (hg₂v₁ : g₂ v₁ = 0) (hg₂v₂ : g₂ v₂ = 0)
    (hfin : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W))) :
    False := by
  have hg1u_ne : g₁ u ≠ 0 := by rw [hg₁u]; norm_num
  have hfv2_ne : f v₂ ≠ 0 := by rw [hfv₂]; norm_num
  have hg2u_ne : g₂ u ≠ 0 := by rw [hg₂u]; norm_num
  have hfv1_ne : f v₁ ≠ 0 := by rw [hfv₁]; norm_num
  let Q₁ := rankOneProj u g₁ hg1u_ne
  let Q₂ := rankOneProj v₂ f hfv2_ne
  let Q₃ := rankOneProj u g₂ hg2u_ne
  let Q₄ := rankOneProj v₁ f hfv1_ne
  let X := Q₄ * Q₃ * Q₂ * Q₁
  let S : Set (Module.End ℝ W) := {Q₁, Q₂, Q₃, Q₄}
  have hS_sub : S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
      (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} := by
    intro P hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨u, g₁, hg1u_ne, Or.inl rfl, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨v₂, f, hfv2_ne, Or.inr (Or.inr rfl), Or.inl rfl, rfl⟩
    · exact ⟨u, g₂, hg2u_ne, Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨v₁, f, hfv1_ne, Or.inr (Or.inl rfl), Or.inl rfl, rfl⟩
  have hX_mem : X ∈ GenMonoid S :=
    (GenMonoid S).mul_mem
      ((GenMonoid S).mul_mem
        ((GenMonoid S).mul_mem (Submonoid.subset_closure (by simp [S]))
          (Submonoid.subset_closure (by simp [S])))
        (Submonoid.subset_closure (by simp [S])))
      (Submonoid.subset_closure (by simp [S]))
  have hQ1v1 : Q₁ v₁ = v₁ + u := by simp only [Q₁, rankOneProj_apply, hg₁u, hg₁v₁]; module
  have hQ1v2 : Q₁ v₂ = v₂ := rankOneProj_apply_of_ker hg1u_ne hg₁v₂
  have hQ2u : Q₂ u = u - v₂ := by simp only [Q₂, rankOneProj_apply, hfu, hfv₂]; module
  have hQ2v1 : Q₂ v₁ = v₁ - v₂ := by simp only [Q₂, rankOneProj_apply, hfv₁, hfv₂]; module
  have hQ2v2 : Q₂ v₂ = 0 := rankOneProj_self v₂ f hfv2_ne
  have hQ3u : Q₃ u = 0 := rankOneProj_self u g₂ hg2u_ne
  have hQ3v1 : Q₃ v₁ = v₁ := rankOneProj_apply_of_ker hg2u_ne hg₂v₁
  have hQ3v2 : Q₃ v₂ = v₂ := rankOneProj_apply_of_ker hg2u_ne hg₂v₂
  have hQ4v1 : Q₄ v₁ = 0 := rankOneProj_self v₁ f hfv1_ne
  have hQ4v2 : Q₄ v₂ = v₂ - v₁ := by simp only [Q₄, rankOneProj_apply, hfv₁, hfv₂]; module
  let z : W := v₁ - v₂
  have hz0 : z ≠ 0 := by
    intro h0
    have hval : g₁ z = 0 := by rw [h0, map_zero]
    simp only [z, map_sub, hg₁v₁, hg₁v₂] at hval
    norm_num at hval
  have hXz : X z = (2 : ℝ) • z := by
    simp only [X, Module.End.mul_apply, z, map_sub, map_add, map_zero, hQ1v1, hQ1v2,
      hQ2u, hQ2v1, hQ2v2, hQ3u, hQ3v1, hQ3v2, hQ4v1, hQ4v2]
    module
  have hpow : ∀ n : ℕ, (X ^ n) z = (2 : ℝ) ^ n • z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hXz, smul_smul, pow_succ']
      congr 1
      ring
  have hfin_pow : Set.Finite {r : ℝ | ∃ n : ℕ, (2 : ℝ) ^ n = r} := by
    let φ : ℝ → W := fun r => r • z
    have hφ_inj : Function.Injective φ := fun a b hab => smul_left_injective ℝ hz0 hab
    have himg_sub : φ '' {r : ℝ | ∃ n : ℕ, (2 : ℝ) ^ n = r} ⊆ (fun M : Module.End ℝ W => M z) '' (GenMonoid S : Set (Module.End ℝ W)) := by
      rintro _ ⟨r, ⟨n, rfl⟩, rfl⟩
      exact ⟨X ^ n, (GenMonoid S).pow_mem hX_mem n, hpow n⟩
    have hfin_ev : ((fun M : Module.End ℝ W => M z) '' (GenMonoid S : Set (Module.End ℝ W))).Finite :=
      (hfin S hS_sub).image _
    exact Set.Finite.of_finite_image (hfin_ev.subset himg_sub) hφ_inj.injOn
  rcases eq_zero_or_pm_one_of_finite_powers hfin_pow with h | h | h <;> norm_num at h

private lemma not_adj_case3
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (u v₁ v₂ : W) (f g₁ g₂ : Module.Dual ℝ W)
    (hu_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![u, v₁, v₂] i = c • ![u, v₁, v₂] j)
    (hf_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![f, g₁, g₂] i = c • ![f, g₁, g₂] j)
    (hfu : f u = 1) (hfv₁ : f v₁ = 1) (hfv₂ : f v₂ = 1)
    (hg₁u : g₁ u = 1) (hg₁v₁ : g₁ v₁ = 0) (hg₁v₂ : g₁ v₂ = 0)
    (hg₂u : g₂ u = 1) (hg₂v₁ : g₂ v₁ = 0) (hg₂v₂ : g₂ v₂ = 0)
    (hfin : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W))) :
    False := by
  let W₀ := LinearMap.ker f
  let w₁ : W₀ := ⟨v₁ - u, by simp [W₀, LinearMap.mem_ker, hfv₁, hfu]⟩
  let w₂ : W₀ := ⟨v₂ - u, by simp [W₀, LinearMap.mem_ker, hfv₂, hfu]⟩
  let ψ₁ : Module.Dual ℝ W₀ := g₁.comp W₀.subtype
  let ψ₂ : Module.Dual ℝ W₀ := g₂.comp W₀.subtype
  have h11_val : ψ₁ w₁ = -1 := by simp [ψ₁, w₁, hg₁v₁, hg₁u]
  have h12_val : ψ₁ w₂ = -1 := by simp [ψ₁, w₂, hg₁v₂, hg₁u]
  have h21_val : ψ₂ w₁ = -1 := by simp [ψ₂, w₁, hg₂v₁, hg₂u]
  have h22_val : ψ₂ w₂ = -1 := by simp [ψ₂, w₂, hg₂v₂, hg₂u]
  have h11 : ψ₁ w₁ ≠ 0 := by rw [h11_val]; norm_num
  have h12 : ψ₁ w₂ ≠ 0 := by rw [h12_val]; norm_num
  have h21 : ψ₂ w₁ ≠ 0 := by rw [h21_val]; norm_num
  have h22 : ψ₂ w₂ ≠ 0 := by rw [h22_val]; norm_num
  have hw_indep : LinearIndependent ℝ ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hψ : ψ₁ (c 0 • w₁ + c 1 • w₂) = 0 := by rw [hc, map_zero]
    rw [map_add, map_smul, map_smul, h11_val, h12_val, smul_eq_mul, smul_eq_mul] at hψ
    have hc1 : c 1 = -c 0 := by linarith
    have hW_eq : (c 0 • (v₁ - v₂) : W) = 0 := by
      have hval := congrArg Subtype.val hc
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, w₁, w₂] at hval
      calc c 0 • (v₁ - v₂) = c 0 • (v₁ - u) + c 1 • (v₂ - u) := by rw [hc1]; module
        _ = 0 := hval
    have hv_ne : v₁ - v₂ ≠ 0 := by
      intro h0
      apply hu_ne (i := 1) (j := 2) (by decide)
      refine ⟨1, ?_⟩
      simpa [sub_eq_zero] using h0
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hW_eq).resolve_right hv_ne
    intro i
    fin_cases i
    · exact hc0
    · simp [hc1, hc0]
  have hψ_indep : LinearIndependent ℝ ![ψ₁, ψ₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
    have hw : (c 0 • ψ₁ + c 1 • ψ₂) w₁ = 0 := by rw [hc, LinearMap.zero_apply]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h11_val, h21_val] at hw
    have hc1 : c 1 = -c 0 := by linarith
    have hc0 : c 0 = 0 := by
      by_contra hc0_ne
      apply hf_ne (i := 1) (j := 2) (by decide)
      refine ⟨1, ?_⟩
      ext z
      let z' : W₀ := ⟨z - (f z) • u, by
        simp [W₀, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hfu]⟩
      have hz' : (c 0 • ψ₁ + c 1 • ψ₂) z' = 0 := by rw [hc, LinearMap.zero_apply]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ψ₁, ψ₂,
        LinearMap.comp_apply, Submodule.coe_subtype, z', map_sub, map_smul, hg₁u, hg₂u,
        mul_one, hc1] at hz'
      have hdiff : c 0 * (g₁ z - g₂ z) = 0 := by linarith
      have hg_eq : g₁ z = g₂ z := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc0_ne)
      simpa using hg_eq
    intro i
    fin_cases i
    · exact hc0
    · simp [hc1, hc0]
  have hg1u_ne : g₁ u ≠ 0 := by rw [hg₁u]; norm_num
  have hfv1_ne : f v₁ ≠ 0 := by rw [hfv₁]; norm_num
  have hg2u_ne : g₂ u ≠ 0 := by rw [hg₂u]; norm_num
  have hfv2_ne : f v₂ ≠ 0 := by rw [hfv₂]; norm_num
  let R₁ := rankOneProj v₁ f hfv1_ne * rankOneProj u g₁ hg1u_ne
  let R₂ := rankOneProj v₂ f hfv2_ne * rankOneProj u g₂ hg2u_ne
  let S : Set (Module.End ℝ W) :=
    {rankOneProj u g₁ hg1u_ne, rankOneProj v₁ f hfv1_ne,
     rankOneProj u g₂ hg2u_ne, rankOneProj v₂ f hfv2_ne}
  have hS_sub : S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
      (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} := by
    intro P hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact ⟨u, g₁, hg1u_ne, Or.inl rfl, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨v₁, f, hfv1_ne, Or.inr (Or.inl rfl), Or.inl rfl, rfl⟩
    · exact ⟨u, g₂, hg2u_ne, Or.inl rfl, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨v₂, f, hfv2_ne, Or.inr (Or.inr rfl), Or.inl rfl, rfl⟩
  have hR₁_mem : R₁ ∈ GenMonoid S :=
    (GenMonoid S).mul_mem (Submonoid.subset_closure (by simp [S])) (Submonoid.subset_closure (by simp [S]))
  have hR₂_mem : R₂ ∈ GenMonoid S :=
    (GenMonoid S).mul_mem (Submonoid.subset_closure (by simp [S])) (Submonoid.subset_closure (by simp [S]))
  have hR₁_pres : ∀ x ∈ W₀, R₁ x ∈ W₀ := by
    intro x _
    rw [LinearMap.mem_ker, Module.End.mul_apply, rankOneProj_apply, map_sub, map_smul,
      smul_eq_mul, div_mul_cancel₀ _ hfv1_ne, sub_self]
  have hR₂_pres : ∀ x ∈ W₀, R₂ x ∈ W₀ := by
    intro x _
    rw [LinearMap.mem_ker, Module.End.mul_apply, rankOneProj_apply, map_sub, map_smul,
      smul_eq_mul, div_mul_cancel₀ _ hfv2_ne, sub_self]
  have hR₁_eq : R₁.restrict hR₁_pres = rankOneProj w₁ ψ₁ h11 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    have hx : f x.1 = 0 := LinearMap.mem_ker.mp x.2
    simp only [LinearMap.restrict_apply, R₁, Module.End.mul_apply, rankOneProj_apply,
      hg₁u, hfu, hfv₁, div_one, map_sub, map_smul, hx,
      ψ₁, LinearMap.comp_apply, Submodule.coe_subtype, w₁, h11_val, div_neg, Submodule.coe_sub,
      Submodule.coe_smul_of_tower]
    module
  have hR₂_eq : R₂.restrict hR₂_pres = rankOneProj w₂ ψ₂ h22 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    have hx : f x.1 = 0 := LinearMap.mem_ker.mp x.2
    simp only [LinearMap.restrict_apply, R₂, Module.End.mul_apply, rankOneProj_apply,
      hg₂u, hfu, hfv₂, div_one, map_sub, map_smul, hx,
      ψ₂, LinearMap.comp_apply, Submodule.coe_subtype, w₂, h22_val, div_neg, Submodule.coe_sub,
      Submodule.coe_smul_of_tower]
    module
  let Q₀ : Set (Module.End ℝ W₀) := {rankOneProj w₁ ψ₁ h11, rankOneProj w₂ ψ₂ h22}
  have hQ₀_sub_res : ∀ M ∈ GenMonoid Q₀, ∃ A ∈ GenMonoid S,
      ∃ hA : ∀ x ∈ W₀, A x ∈ W₀, A.restrict hA = M := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem N hN =>
      rcases hN with rfl | rfl
      · exact ⟨R₁, hR₁_mem, hR₁_pres, hR₁_eq⟩
      · exact ⟨R₂, hR₂_mem, hR₂_pres, hR₂_eq⟩
    | one =>
      exact ⟨1, (GenMonoid S).one_mem, fun _ hx => hx, by ext x; rfl⟩
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨A₁, hA₁, hp1, rfl⟩
      rcases ih2 with ⟨A₂, hA₂, hp2, rfl⟩
      refine ⟨A₁ * A₂, (GenMonoid S).mul_mem hA₁ hA₂, fun x hx => hp1 _ (hp2 x hx), ?_⟩
      ext x; rfl
  let PresS : Set (Module.End ℝ W) := {A ∈ GenMonoid S | ∀ x ∈ W₀, A x ∈ W₀}
  have hPresS_fin : PresS.Finite := (hfin S hS_sub).subset fun _ h => h.1
  have : Finite PresS := hPresS_fin.to_subtype
  let restr : PresS → Module.End ℝ W₀ := fun A => A.1.restrict A.2.2
  have hfin_Q₀ : Set.Finite (GenMonoid Q₀ : Set (Module.End ℝ W₀)) := by
    refine (Set.finite_range restr).subset ?_
    intro M hM
    obtain ⟨A, hAS, hApres, hAeq⟩ := hQ₀_sub_res M hM
    exact ⟨⟨A, hAS, hApres⟩, hAeq⟩
  have hdet := contact_square_det_ne_zero w₁ w₂ ψ₁ ψ₂ hw_indep hψ_indep h11 h12 h21 h22 hfin_Q₀
  rw [h11_val, h22_val, h12_val, h21_val] at hdet
  norm_num at hdet

/-- **Adjacent high-degree exclusion** (Section 3, Lemma 2 second part):
Rules out the three 3×3 signed contact tables (`f, g₁, g₂` vs `u, v₁, v₂`) for a finite-power
system with all contacts in `{0, 1, -1}` and `f u = f v₁ = f v₂ = g₁ u = g₂ u = 1`.
Stated cleanly so both the base space and restricted subspaces `ker h` can invoke it directly! -/
theorem not_adjacent_high_degree
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (u v₁ v₂ : W) (f g₁ g₂ : Module.Dual ℝ W)
    (hu_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![u, v₁, v₂] i = c • ![u, v₁, v₂] j)
    (hf_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![f, g₁, g₂] i = c • ![f, g₁, g₂] j)
    (hfu : f u = 1) (hfv₁ : f v₁ = 1) (hfv₂ : f v₂ = 1)
    (hg₁u : g₁ u = 1) (hg₂u : g₂ u = 1)
    (hg₁v₁ : g₁ v₁ = 0 ∨ g₁ v₁ = 1 ∨ g₁ v₁ = -1)
    (hg₁v₂ : g₁ v₂ = 0 ∨ g₁ v₂ = 1 ∨ g₁ v₂ = -1)
    (hg₂v₁ : g₂ v₁ = 0 ∨ g₂ v₁ = 1 ∨ g₂ v₁ = -1)
    (hg₂v₂ : g₂ v₂ = 0 ∨ g₂ v₂ = 1 ∨ g₂ v₂ = -1)
    (hfin : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W))) :
    False := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hfu
  have hv₁0 : v₁ ≠ 0 := fun h => by simp [h] at hfv₁
  have hv₂0 : v₂ ≠ 0 := fun h => by simp [h] at hfv₂
  have hf0 : f ≠ 0 := fun h => by simp [h] at hfu
  have hg₁0 : g₁ ≠ 0 := fun h => by simp [h] at hg₁u
  have hg₂0 : g₂ ≠ 0 := fun h => by simp [h] at hg₂u
  have hu_v1 : LinearIndependent ℝ ![u, v₁] :=
    linIndep_two_of_not_prop hu0 hv₁0 (hu_ne (i := 0) (j := 1) (by decide))
  have hu_v2 : LinearIndependent ℝ ![u, v₂] :=
    linIndep_two_of_not_prop hu0 hv₂0 (hu_ne (i := 0) (j := 2) (by decide))
  have hv1_v2 : LinearIndependent ℝ ![v₁, v₂] :=
    linIndep_two_of_not_prop hv₁0 hv₂0 (hu_ne (i := 1) (j := 2) (by decide))
  have hf_g1 : LinearIndependent ℝ ![f, g₁] :=
    linIndep_two_of_not_prop hf0 hg₁0 (hf_ne (i := 0) (j := 1) (by decide))
  have hf_g2 : LinearIndependent ℝ ![f, g₂] :=
    linIndep_two_of_not_prop hf0 hg₂0 (hf_ne (i := 0) (j := 2) (by decide))
  have hg1_g2 : LinearIndependent ℝ ![g₁, g₂] :=
    linIndep_two_of_not_prop hg₁0 hg₂0 (hf_ne (i := 1) (j := 2) (by decide))
  have hfin_pair : ∀ (x₁ x₂ : W) (φ₁ φ₂ : Module.Dual ℝ W)
      (h11 : φ₁ x₁ ≠ 0) (h22 : φ₂ x₂ ≠ 0),
      (x₁ = u ∨ x₁ = v₁ ∨ x₁ = v₂) → (x₂ = u ∨ x₂ = v₁ ∨ x₂ = v₂) →
      (φ₁ = f ∨ φ₁ = g₁ ∨ φ₁ = g₂) → (φ₂ = f ∨ φ₂ = g₁ ∨ φ₂ = g₂) →
      Set.Finite (GenMonoid ({rankOneProj x₁ φ₁ h11, rankOneProj x₂ φ₂ h22} : Set (Module.End ℝ W)) :
        Set (Module.End ℝ W)) := by
    intro x₁ x₂ φ₁ φ₂ h11 h22 hx1 hx2 hφ1 hφ2
    refine hfin _ ?_
    intro P hP
    rcases hP with rfl | rfl
    · exact ⟨x₁, φ₁, h11, hx1, hφ1, rfl⟩
    · exact ⟨x₂, φ₂, h22, hx2, hφ2, rfl⟩
  have hfu_ne : f u ≠ 0 := by rw [hfu]; norm_num
  have hfv1_ne : f v₁ ≠ 0 := by rw [hfv₁]; norm_num
  have hfv2_ne : f v₂ ≠ 0 := by rw [hfv₂]; norm_num
  have hg1u_ne : g₁ u ≠ 0 := by rw [hg₁u]; norm_num
  have hg2u_ne : g₂ u ≠ 0 := by rw [hg₂u]; norm_num
  have h_not_one : ∀ (v : W) (g : Module.Dual ℝ W),
      LinearIndependent ℝ ![u, v] → LinearIndependent ℝ ![f, g] →
      f v = 1 → g u = 1 →
      (v = u ∨ v = v₁ ∨ v = v₂) → (g = f ∨ g = g₁ ∨ g = g₂) →
      g v ≠ 1 := by
    intro v g huv hfg hfv hgu hv hg hgv1
    have hgv_ne : g v ≠ 0 := by rw [hgv1]; norm_num
    have hfv_ne : f v ≠ 0 := by rw [hfv]; norm_num
    have hgu_ne : g u ≠ 0 := by rw [hgu]; norm_num
    have hdet := contact_square_det_ne_zero u v f g huv hfg hfu_ne hfv_ne hgu_ne hgv_ne
      (hfin_pair u v f g hfu_ne hgv_ne (Or.inl rfl) hv (Or.inl rfl) hg)
    rw [hfu, hgv1, hfv, hgu] at hdet
    norm_num at hdet
  have h11' : g₁ v₁ = 0 ∨ g₁ v₁ = -1 := by
    rcases hg₁v₁ with h | h | h
    · exact Or.inl h
    · exact absurd h (h_not_one v₁ g₁ hu_v1 hf_g1 hfv₁ hg₁u (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)))
    · exact Or.inr h
  have h12' : g₁ v₂ = 0 ∨ g₁ v₂ = -1 := by
    rcases hg₁v₂ with h | h | h
    · exact Or.inl h
    · exact absurd h (h_not_one v₂ g₁ hu_v2 hf_g1 hfv₂ hg₁u (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
    · exact Or.inr h
  have h21' : g₂ v₁ = 0 ∨ g₂ v₁ = -1 := by
    rcases hg₂v₁ with h | h | h
    · exact Or.inl h
    · exact absurd h (h_not_one v₁ g₂ hu_v1 hf_g2 hfv₁ hg₂u (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    · exact Or.inr h
  have h22' : g₂ v₂ = 0 ∨ g₂ v₂ = -1 := by
    rcases hg₂v₂ with h | h | h
    · exact Or.inl h
    · exact absurd h (h_not_one v₂ g₂ hu_v2 hf_g2 hfv₂ hg₂u (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
    · exact Or.inr h
  have hrow1 : ¬ (g₁ v₁ = -1 ∧ g₁ v₂ = -1) := by
    rintro ⟨h1, h2⟩
    have h1_ne : g₁ v₁ ≠ 0 := by rw [h1]; norm_num
    have h2_ne : g₁ v₂ ≠ 0 := by rw [h2]; norm_num
    have hdet := contact_square_det_ne_zero v₁ v₂ f g₁ hv1_v2 hf_g1 hfv1_ne hfv2_ne h1_ne h2_ne
      (hfin_pair v₁ v₂ f g₁ hfv1_ne h2_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)))
    rw [hfv₁, h2, hfv₂, h1] at hdet
    norm_num at hdet
  have hrow2 : ¬ (g₂ v₁ = -1 ∧ g₂ v₂ = -1) := by
    rintro ⟨h1, h2⟩
    have h1_ne : g₂ v₁ ≠ 0 := by rw [h1]; norm_num
    have h2_ne : g₂ v₂ ≠ 0 := by rw [h2]; norm_num
    have hdet := contact_square_det_ne_zero v₁ v₂ f g₂ hv1_v2 hf_g2 hfv1_ne hfv2_ne h1_ne h2_ne
      (hfin_pair v₁ v₂ f g₂ hfv1_ne h2_ne (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)))
    rw [hfv₁, h2, hfv₂, h1] at hdet
    norm_num at hdet
  have hcol1 : ¬ (g₁ v₁ = -1 ∧ g₂ v₁ = -1) := by
    rintro ⟨h1, h2⟩
    have h1_ne : g₁ v₁ ≠ 0 := by rw [h1]; norm_num
    have h2_ne : g₂ v₁ ≠ 0 := by rw [h2]; norm_num
    have hdet := contact_square_det_ne_zero u v₁ g₁ g₂ hu_v1 hg1_g2 hg1u_ne h1_ne hg2u_ne h2_ne
      (hfin_pair u v₁ g₁ g₂ hg1u_ne h2_ne (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    rw [hg₁u, h2, h1, hg₂u] at hdet
    norm_num at hdet
  have hcol2 : ¬ (g₁ v₂ = -1 ∧ g₂ v₂ = -1) := by
    rintro ⟨h1, h2⟩
    have h1_ne : g₁ v₂ ≠ 0 := by rw [h1]; norm_num
    have h2_ne : g₂ v₂ ≠ 0 := by rw [h2]; norm_num
    have hdet := contact_square_det_ne_zero u v₂ g₁ g₂ hu_v2 hg1_g2 hg1u_ne h1_ne hg2u_ne h2_ne
      (hfin_pair u v₂ g₁ g₂ hg1u_ne h2_ne (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    rw [hg₁u, h2, h1, hg₂u] at hdet
    norm_num at hdet
  have hfin_swapV : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₂ ∨ x = v₁) ∧ (φ = f ∨ φ = g₁ ∨ φ = g₂) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W)) := by
    intro S hS
    refine hfin S fun P hP => ?_
    obtain ⟨x, φ, h, hx, hφ, rfl⟩ := hS hP
    refine ⟨x, φ, h, ?_, hφ, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  have hfin_swapG : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₁ ∨ x = v₂) ∧ (φ = f ∨ φ = g₂ ∨ φ = g₁) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W)) := by
    intro S hS
    refine hfin S fun P hP => ?_
    obtain ⟨x, φ, h, hx, hφ, rfl⟩ := hS hP
    refine ⟨x, φ, h, hx, ?_, rfl⟩
    rcases hφ with rfl | rfl | rfl <;> simp
  have hfin_swapVG : ∀ S : Set (Module.End ℝ W),
      S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
        (x = u ∨ x = v₂ ∨ x = v₁) ∧ (φ = f ∨ φ = g₂ ∨ φ = g₁) ∧ P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ W)) := by
    intro S hS
    refine hfin S fun P hP => ?_
    obtain ⟨x, φ, h, hx, hφ, rfl⟩ := hS hP
    refine ⟨x, φ, h, ?_, ?_, rfl⟩
    · rcases hx with rfl | rfl | rfl <;> simp
    · rcases hφ with rfl | rfl | rfl <;> simp
  rcases h11' with h11_0 | h11_1
  · rcases h12' with h12_0 | h12_1
    · rcases h21' with h21_0 | h21_1
      · rcases h22' with h22_0 | h22_1
        · exact not_adj_case3 u v₁ v₂ f g₁ g₂ hu_ne hf_ne hfu hfv₁ hfv₂ hg₁u h11_0 h12_0 hg₂u h21_0 h22_0 hfin
        · exact not_adj_case2 u v₂ v₁ f g₂ g₁ hfu hfv₂ hfv₁ hg₂u h22_1 h21_0 hg₁u h12_0 h11_0 hfin_swapVG
      · rcases h22' with h22_0 | h22_1
        · exact not_adj_case2 u v₁ v₂ f g₂ g₁ hfu hfv₁ hfv₂ hg₂u h21_1 h22_0 hg₁u h11_0 h12_0 hfin_swapG
        · exact hrow2 ⟨h21_1, h22_1⟩
    · rcases h21' with h21_0 | h21_1
      · rcases h22' with h22_0 | h22_1
        · exact not_adj_case2 u v₂ v₁ f g₁ g₂ hfu hfv₂ hfv₁ hg₁u h12_1 h11_0 hg₂u h22_0 h21_0 hfin_swapV
        · exact hcol2 ⟨h12_1, h22_1⟩
      · rcases h22' with h22_0 | h22_1
        · exact not_adj_case1 u v₂ v₁ f g₁ g₂ hfu hfv₂ hfv₁ hg₁u h12_1 h11_0 hg₂u h22_0 h21_1 hfin_swapV
        · exact hrow2 ⟨h21_1, h22_1⟩
  · rcases h12' with h12_0 | h12_1
    · rcases h21' with h21_0 | h21_1
      · rcases h22' with h22_0 | h22_1
        · exact not_adj_case2 u v₁ v₂ f g₁ g₂ hfu hfv₁ hfv₂ hg₁u h11_1 h12_0 hg₂u h21_0 h22_0 hfin
        · exact not_adj_case1 u v₁ v₂ f g₁ g₂ hfu hfv₁ hfv₂ hg₁u h11_1 h12_0 hg₂u h21_0 h22_1 hfin
      · exact hcol1 ⟨h11_1, h21_1⟩
    · exact hrow1 ⟨h11_1, h12_1⟩

private lemma rankOneProj_smul_both {W : Type*} [AddCommGroup W] [Module ℝ W]
    {x : W} {φ : Module.Dual ℝ W} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : φ x ≠ 0) (h2 : (b • φ) (a • x) ≠ 0) :
    rankOneProj (a • x) (b • φ) h2 = rankOneProj x φ h1 := by
  have h1' : (b • φ) x ≠ 0 := by simp [hb, h1]
  rw [rankOneProj_smul_left h1' ha h2, rankOneProj_smul_right h1 hb h1']

private lemma lemma2_induct :
    ∀ (k : ℕ) {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (u : Fin (k + 1) → W) (f : Fin (k + 1) → Module.Dual ℝ W)
      (v : Fin 2 → W) (g : Fin 2 → Module.Dual ℝ W),
      (∀ a b, f b (u a) = 0 ∨ f b (u a) = 1 ∨ f b (u a) = -1) →
      (∀ j b, f b (v j) = 0 ∨ f b (v j) = 1 ∨ f b (v j) = -1) →
      (∀ a i, g i (u a) = 0 ∨ g i (u a) = 1 ∨ g i (u a) = -1) →
      (∀ j i, g i (v j) = 0 ∨ g i (v j) = 1 ∨ g i (v j) = -1) →
      (∀ t : Fin (k + 1), f t (u t) ≠ 0) →
      (∀ t : Fin k, f t.succ (u t.castSucc) ≠ 0) →
      (∀ a b : Fin (k + 1), a.1 ≠ b.1 → a.1 + 1 ≠ b.1 → f b (u a) = 0) →
      (∀ j : Fin 2, f 0 (v j) ≠ 0) →
      (∀ (j : Fin 2) (b : Fin (k + 1)), 0 < b.1 → f b (v j) = 0) →
      (∀ i : Fin 2, g i (u (Fin.last k)) ≠ 0) →
      (∀ (i : Fin 2) (a : Fin (k + 1)), a.1 < k → g i (u a) = 0) →
      LinearIndependent ℝ ![v 0, v 1] →
      LinearIndependent ℝ ![g 0, g 1] →
      (∀ i : Fin 2,
        ¬ (g i (v 0) ≠ 0 ∧ g i (v 1) ≠ 0 ∧ f 0 (v 0) * g i (v 1) - f 0 (v 1) * g i (v 0) = 0)) →
      (∀ j : Fin 2,
        ¬ (g 0 (v j) ≠ 0 ∧ g 1 (v j) ≠ 0 ∧
            g 0 (u (Fin.last k)) * g 1 (v j) - g 0 (v j) * g 1 (u (Fin.last k)) = 0)) →
      (∀ S : Set (Module.End ℝ W),
        S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
          ((∃ a, x = u a) ∨ (∃ j, x = v j)) ∧
          ((∃ b, φ = f b) ∨ (∃ i, φ = g i)) ∧
          P = rankOneProj x φ h} →
        Set.Finite (GenMonoid S : Set (Module.End ℝ W))) →
    False
  | 0, W, _, _, _, u, f, v, g, huf, hvf, hug, hvg, hdiag, _hstep, _hzero, hv0, _hv_hi,
      hg_last, _hg_lo, hv_indep, hg_indep, hf_sq, hu_sq, hfin => by
    have hfu_ne : f 0 (u 0) ≠ 0 := hdiag 0
    have hfv0_ne : f 0 (v 0) ≠ 0 := hv0 0
    have hfv1_ne : f 0 (v 1) ≠ 0 := hv0 1
    have hg0u_ne : g 0 (u 0) ≠ 0 := by simpa using hg_last 0
    have hg1u_ne : g 1 (u 0) ≠ 0 := by simpa using hg_last 1
    have hfu_pm : f 0 (u 0) = 1 ∨ f 0 (u 0) = -1 := (huf 0 0).resolve_left hfu_ne
    have hfv0_pm : f 0 (v 0) = 1 ∨ f 0 (v 0) = -1 := (hvf 0 0).resolve_left hfv0_ne
    have hfv1_pm : f 0 (v 1) = 1 ∨ f 0 (v 1) = -1 := (hvf 1 0).resolve_left hfv1_ne
    let su : ℝ := f 0 (u 0)
    let sv0 : ℝ := f 0 (v 0)
    let sv1 : ℝ := f 0 (v 1)
    have hsu_ne : su ≠ 0 := hfu_ne
    have hsv0_ne : sv0 ≠ 0 := hfv0_ne
    have hsv1_ne : sv1 ≠ 0 := hfv1_ne
    have hsu2 : su * su = 1 := by rcases hfu_pm with h | h <;> simp [su, h]
    have hsv02 : sv0 * sv0 = 1 := by rcases hfv0_pm with h | h <;> simp [sv0, h]
    have hsv12 : sv1 * sv1 = 1 := by rcases hfv1_pm with h | h <;> simp [sv1, h]
    let u' : W := su • u 0
    let v1' : W := sv0 • v 0
    let v2' : W := sv1 • v 1
    let f' : Module.Dual ℝ W := f 0
    have hg0u'_ne : g 0 u' ≠ 0 := by
      simp [u', map_smul, smul_eq_mul, hsu_ne, hg0u_ne]
    have hg1u'_ne : g 1 u' ≠ 0 := by
      simp [u', map_smul, smul_eq_mul, hsu_ne, hg1u_ne]
    let sg1 : ℝ := g 0 u'
    let sg2 : ℝ := g 1 u'
    have hpm_mul : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
        a * b = 0 ∨ a * b = 1 ∨ a * b = -1 := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp
    have hg0u'_pm : sg1 = 1 ∨ sg1 = -1 := by
      have h0 : g 0 u' = su * g 0 (u 0) := by simp [u', map_smul, smul_eq_mul]
      have h1 := hpm_mul hfu_pm (hug 0 0)
      rw [← h0] at h1
      exact h1.resolve_left hg0u'_ne
    have hg1u'_pm : sg2 = 1 ∨ sg2 = -1 := by
      have h0 : g 1 u' = su * g 1 (u 0) := by simp [u', map_smul, smul_eq_mul]
      have h1 := hpm_mul hfu_pm (hug 0 1)
      rw [← h0] at h1
      exact h1.resolve_left hg1u'_ne
    have hsg1_ne : sg1 ≠ 0 := hg0u'_ne
    have hsg2_ne : sg2 ≠ 0 := hg1u'_ne
    have hsg12 : sg1 * sg1 = 1 := by rcases hg0u'_pm with h | h <;> simp [sg1, h]
    have hsg22 : sg2 * sg2 = 1 := by rcases hg1u'_pm with h | h <;> simp [sg2, h]
    let g1' : Module.Dual ℝ W := sg1 • g 0
    let g2' : Module.Dual ℝ W := sg2 • g 1
    have hfu' : f' u' = 1 := by simp [f', u', map_smul, smul_eq_mul, su, hsu2]
    have hfv1' : f' v1' = 1 := by simp [f', v1', map_smul, smul_eq_mul, sv0, hsv02]
    have hfv2' : f' v2' = 1 := by simp [f', v2', map_smul, smul_eq_mul, sv1, hsv12]
    have hg1u' : g1' u' = 1 := by simp [g1', sg1, hsg12]
    have hg2u' : g2' u' = 1 := by simp [g2', sg2, hsg22]
    have hg1v1' : g1' v1' = 0 ∨ g1' v1' = 1 ∨ g1' v1' = -1 := by
      have h0 : g1' v1' = sg1 * (sv0 * g 0 (v 0)) := by
        simp [g1', v1', map_smul, smul_eq_mul]; ring
      rw [h0]
      exact hpm_mul hg0u'_pm (hpm_mul hfv0_pm (hvg 0 0))
    have hg1v2' : g1' v2' = 0 ∨ g1' v2' = 1 ∨ g1' v2' = -1 := by
      have h0 : g1' v2' = sg1 * (sv1 * g 0 (v 1)) := by
        simp [g1', v2', map_smul, smul_eq_mul]; ring
      rw [h0]
      exact hpm_mul hg0u'_pm (hpm_mul hfv1_pm (hvg 1 0))
    have hg2v1' : g2' v1' = 0 ∨ g2' v1' = 1 ∨ g2' v1' = -1 := by
      have h0 : g2' v1' = sg2 * (sv0 * g 1 (v 0)) := by
        simp [g2', v1', map_smul, smul_eq_mul]; ring
      rw [h0]
      exact hpm_mul hg1u'_pm (hpm_mul hfv0_pm (hvg 0 1))
    have hg2v2' : g2' v2' = 0 ∨ g2' v2' = 1 ∨ g2' v2' = -1 := by
      have h0 : g2' v2' = sg2 * (sv1 * g 1 (v 1)) := by
        simp [g2', v2', map_smul, smul_eq_mul]; ring
      rw [h0]
      exact hpm_mul hg1u'_pm (hpm_mul hfv1_pm (hvg 1 1))
    have hu_not_v : ∀ j : Fin 2, ¬ ∃ c : ℝ, u 0 = c • v j := by
      intro j ⟨c, hc⟩
      apply hu_sq j
      have hg0v : g 0 (v j) ≠ 0 := fun h0 => hg0u_ne (by rw [hc, map_smul, h0, smul_zero])
      have hg1v : g 1 (v j) ≠ 0 := fun h0 => hg1u_ne (by rw [hc, map_smul, h0, smul_zero])
      refine ⟨hg0v, hg1v, ?_⟩
      simp only [Fin.last_zero, hc, map_smul, smul_eq_mul]
      ring
    have hv_not_u : ∀ j : Fin 2, ¬ ∃ c : ℝ, v j = c • u 0 := by
      intro j ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 => hv0 j (by rw [hc, h0, zero_smul, map_zero])
      apply hu_not_v j
      refine ⟨c⁻¹, ?_⟩
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hv_not_v : ∀ (i j : Fin 2), i ≠ j → ¬ ∃ c : ℝ, v i = c • v j := by
      intro i j hij ⟨c, hc⟩
      rw [Fintype.linearIndependent_iff] at hv_indep
      have hc0 : v 0 = c • v 1 ∨ v 1 = c • v 0 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Or.inl hc
        · exact Or.inr hc
        · exact absurd rfl hij
      rcases hc0 with h01 | h10
      · have hd := hv_indep ![1, -c] (by simp [Fin.sum_univ_two, h01, neg_smul]) 0
        simp at hd
      · have hd := hv_indep ![-c, 1] (by simp [Fin.sum_univ_two, h10, neg_smul]) 1
        simp at hd
    have hu_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![u', v1', v2'] i = c • ![u', v1', v2'] j := by
      intro i j hij ⟨c, hc⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hu_not_v 0 ⟨su⁻¹ * c * sv0, by
          have := congrArg (su⁻¹ • ·) hc
          simpa [u', v1', smul_smul, hsu_ne, mul_assoc] using this⟩
      · exact hu_not_v 1 ⟨su⁻¹ * c * sv1, by
          have := congrArg (su⁻¹ • ·) hc
          simpa [u', v2', smul_smul, hsu_ne, mul_assoc] using this⟩
      · exact hv_not_u 0 ⟨sv0⁻¹ * c * su, by
          have := congrArg (sv0⁻¹ • ·) hc
          simpa [u', v1', smul_smul, hsv0_ne, mul_assoc] using this⟩
      · exact hij rfl
      · exact hv_not_v 0 1 (by decide) ⟨sv0⁻¹ * c * sv1, by
          have := congrArg (sv0⁻¹ • ·) hc
          simpa [v1', v2', smul_smul, hsv0_ne, mul_assoc] using this⟩
      · exact hv_not_u 1 ⟨sv1⁻¹ * c * su, by
          have := congrArg (sv1⁻¹ • ·) hc
          simpa [u', v2', smul_smul, hsv1_ne, mul_assoc] using this⟩
      · exact hv_not_v 1 0 (by decide) ⟨sv1⁻¹ * c * sv0, by
          have := congrArg (sv1⁻¹ • ·) hc
          simpa [v1', v2', smul_smul, hsv1_ne, mul_assoc] using this⟩
      · exact hij rfl
    have hf_not_g : ∀ i : Fin 2, ¬ ∃ c : ℝ, f 0 = c • g i := by
      intro i ⟨c, hc⟩
      apply hf_sq i
      have hg0 : g i (v 0) ≠ 0 := fun h0 => hfv0_ne (by rw [hc, LinearMap.smul_apply, h0, smul_zero])
      have hg1 : g i (v 1) ≠ 0 := fun h0 => hfv1_ne (by rw [hc, LinearMap.smul_apply, h0, smul_zero])
      refine ⟨hg0, hg1, ?_⟩
      simp only [hc, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hg_not_f : ∀ i : Fin 2, ¬ ∃ c : ℝ, g i = c • f 0 := by
      intro i ⟨c, hc⟩
      have hgi_ne : g i (u 0) ≠ 0 := by simpa using hg_last i
      have hc0 : c ≠ 0 := fun h0 => hgi_ne (by rw [hc, h0, zero_smul, LinearMap.zero_apply])
      apply hf_not_g i
      refine ⟨c⁻¹, ?_⟩
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hg_not_g : ∀ (i j : Fin 2), i ≠ j → ¬ ∃ c : ℝ, g i = c • g j := by
      intro i j hij ⟨c, hc⟩
      rw [Fintype.linearIndependent_iff] at hg_indep
      have hc0 : g 0 = c • g 1 ∨ g 1 = c • g 0 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Or.inl hc
        · exact Or.inr hc
        · exact absurd rfl hij
      rcases hc0 with h01 | h10
      · have hd := hg_indep ![1, -c] (by simp [Fin.sum_univ_two, h01, neg_smul]) 0
        simp at hd
      · have hd := hg_indep ![-c, 1] (by simp [Fin.sum_univ_two, h10, neg_smul]) 1
        simp at hd
    have hf_ne : Pairwise fun i j => ¬ ∃ c : ℝ, ![f', g1', g2'] i = c • ![f', g1', g2'] j := by
      intro i j hij ⟨c, hc⟩
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hf_not_g 0 ⟨c * sg1, by simpa [f', g1', smul_smul] using hc⟩
      · exact hf_not_g 1 ⟨c * sg2, by simpa [f', g2', smul_smul] using hc⟩
      · exact hg_not_f 0 ⟨sg1⁻¹ * c, by
          have := congrArg (sg1⁻¹ • ·) hc
          simpa [f', g1', smul_smul, hsg1_ne, mul_assoc] using this⟩
      · exact hij rfl
      · exact hg_not_g 0 1 (by decide) ⟨sg1⁻¹ * c * sg2, by
          have := congrArg (sg1⁻¹ • ·) hc
          simpa [g1', g2', smul_smul, hsg1_ne, mul_assoc] using this⟩
      · exact hg_not_f 1 ⟨sg2⁻¹ * c, by
          have := congrArg (sg2⁻¹ • ·) hc
          simpa [f', g2', smul_smul, hsg2_ne, mul_assoc] using this⟩
      · exact hg_not_g 1 0 (by decide) ⟨sg2⁻¹ * c * sg1, by
          have := congrArg (sg2⁻¹ • ·) hc
          simpa [g1', g2', smul_smul, hsg2_ne, mul_assoc] using this⟩
      · exact hij rfl
    have hfin' : ∀ S : Set (Module.End ℝ W),
        S ⊆ {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
          (x = u' ∨ x = v1' ∨ x = v2') ∧ (φ = f' ∨ φ = g1' ∨ φ = g2') ∧ P = rankOneProj x φ h} →
        Set.Finite (GenMonoid S : Set (Module.End ℝ W)) := by
      intro S hS
      refine hfin S fun P hP => ?_
      obtain ⟨x, φ, hφx, hx, hφ, rfl⟩ := hS hP
      have hx_rep : ∃ (x₀ : W) (cx : ℝ), cx ≠ 0 ∧ x = cx • x₀ ∧
          ((∃ a, x₀ = u a) ∨ (∃ j, x₀ = v j)) := by
        rcases hx with rfl | rfl | rfl
        · exact ⟨u 0, su, hsu_ne, rfl, Or.inl ⟨0, rfl⟩⟩
        · exact ⟨v 0, sv0, hsv0_ne, rfl, Or.inr ⟨0, rfl⟩⟩
        · exact ⟨v 1, sv1, hsv1_ne, rfl, Or.inr ⟨1, rfl⟩⟩
      have hφ_rep : ∃ (φ₀ : Module.Dual ℝ W) (cφ : ℝ), cφ ≠ 0 ∧ φ = cφ • φ₀ ∧
          ((∃ b, φ₀ = f b) ∨ (∃ i, φ₀ = g i)) := by
        rcases hφ with rfl | rfl | rfl
        · exact ⟨f 0, 1, one_ne_zero, (one_smul _ _).symm, Or.inl ⟨0, rfl⟩⟩
        · exact ⟨g 0, sg1, hsg1_ne, rfl, Or.inr ⟨0, rfl⟩⟩
        · exact ⟨g 1, sg2, hsg2_ne, rfl, Or.inr ⟨1, rfl⟩⟩
      obtain ⟨x₀, cx, hcx, rfl, hx₀⟩ := hx_rep
      obtain ⟨φ₀, cφ, hcφ, rfl, hφ₀⟩ := hφ_rep
      have hφ₀x₀ : φ₀ x₀ ≠ 0 := by
        intro h0
        apply hφx
        simp [map_smul, h0]
      exact ⟨x₀, φ₀, hφ₀x₀, hx₀, hφ₀, rankOneProj_smul_both hcx hcφ hφ₀x₀ hφx⟩
    exact not_adjacent_high_degree u' v1' v2' f' g1' g2' hu_ne hf_ne hfu' hfv1' hfv2'
      hg1u' hg2u' hg1v1' hg1v2' hg2v1' hg2v2' hfin'
  | k + 1, W, _, _, _, u, f, v, g, huf, hvf, hug, hvg, hdiag, hstep, hzero, hv0, hv_hi,
      hg_last, hg_lo, hv_indep, hg_indep, hf_sq, hu_sq, hfin => by
    have hbh : f 1 (u 0) ≠ 0 := hstep 0
    have hbh_pm : f 1 (u 0) = 1 ∨ f 1 (u 0) = -1 := (huf 0 1).resolve_left hbh
    let Q : Module.End ℝ W := rankOneProj (u 0) (f 1) hbh
    let W' : Submodule ℝ W := LinearMap.ker (f 1)
    have hQ_mem : ∀ x : W, Q x ∈ W' := by
      intro x
      dsimp only [W', Q]
      rw [LinearMap.mem_ker, rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hbh, sub_self]
    have hQ_eq_self : ∀ x ∈ W', Q x = x := by
      intro x hx
      dsimp only [Q]
      exact rankOneProj_apply_of_ker hbh (LinearMap.mem_ker.mp hx)
    let u' : Fin (k + 1) → W' := fun s => ⟨Q (u s.succ), hQ_mem _⟩
    let f_orig : Fin (k + 1) → Module.Dual ℝ W := fun b => if b.1 = 0 then f 0 else f b.succ
    let f' : Fin (k + 1) → Module.Dual ℝ W' := fun b => (f_orig b).comp W'.subtype
    have hv_mem : ∀ j : Fin 2, v j ∈ W' := fun j => LinearMap.mem_ker.mpr (hv_hi j 1 (by simp))
    let v' : Fin 2 → W' := fun j => ⟨v j, hv_mem j⟩
    let g' : Fin 2 → Module.Dual ℝ W' := fun i => (g i).comp W'.subtype
    have hf1_eq_0_of_ge2 : ∀ i : Fin (k + 2), 2 ≤ i.1 → f 1 (u i) = 0 := by
      intro i hi
      apply hzero i 1
      · have h1 : (1 : Fin (k + 2)).1 = 1 := Fin.val_one k; omega
      · have h1 : (1 : Fin (k + 2)).1 = 1 := Fin.val_one k; omega
    have hu'_val_pos : ∀ (s : Fin (k + 1)), 0 < s.1 → (u' s).1 = u s.succ := by
      intro s hs
      dsimp only [u', Q]
      refine rankOneProj_apply_of_ker hbh (hf1_eq_0_of_ge2 s.succ ?_)
      simp only [Fin.val_succ]; omega
    have hf'_0_eq : ∀ x : W', f' 0 x = f 0 x.1 := fun _ => by simp [f', f_orig]
    have hf'_pos_eq : ∀ (b : Fin (k + 1)), 0 < b.1 → ∀ x : W', f' b x = f b.succ x.1 := by
      intro b hb x
      have hb0 : b.1 ≠ 0 := Nat.ne_of_gt hb
      dsimp [f', f_orig]
      rw [if_neg hb0]
    have hf_hi_u0 : ∀ b : Fin (k + 2), 2 ≤ b.1 → f b (u 0) = 0 := by
      intro b hb
      apply hzero 0 b
      · have h0 : (0 : Fin (k + 2)).1 = 0 := Fin.val_zero (k + 1); omega
      · have h0 : (0 : Fin (k + 2)).1 = 0 := Fin.val_zero (k + 1); omega
    have h01 : f 0 (u 1) = 0 := by
      apply hzero 1 0
      · have h1 : (1 : Fin (k + 2)).1 = 1 := Fin.val_one k
        have h0 : (0 : Fin (k + 2)).1 = 0 := Fin.val_zero (k + 1)
        omega
      · have h1 : (1 : Fin (k + 2)).1 = 1 := Fin.val_one k
        have h0 : (0 : Fin (k + 2)).1 = 0 := Fin.val_zero (k + 1)
        omega
    have hf0_u'0 : f' 0 (u' 0) = -(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0) := by
      rw [hf'_0_eq]
      dsimp only [u', Q]
      rw [rankOneProj_apply, map_sub, map_smul, smul_eq_mul]
      have hs0 : (0 : Fin (k + 1)).succ = 1 := rfl
      rw [hs0, h01]
      ring
    have hpm_mul : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
        a * b = 0 ∨ a * b = 1 ∨ a * b = -1 := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp
    have hpm_neg_div : ∀ {a b : ℝ}, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
        -(a / b) = 1 ∨ -(a / b) = -1 := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    have hg_u0 : ∀ i : Fin 2, g i (u 0) = 0 := fun i => hg_lo i 0 (by simp)
    have hg_Q : ∀ (i : Fin 2) (x : W), g i (Q x) = g i x := by
      intro i x
      dsimp only [Q]
      rw [rankOneProj_apply, map_sub, map_smul, hg_u0 i, smul_zero, sub_zero]
    have hg'_u' : ∀ (i : Fin 2) (a : Fin (k + 1)), g' i (u' a) = g i (u a.succ) :=
      fun i a => hg_Q i (u a.succ)
    have huf' : ∀ a b : Fin (k + 1), f' b (u' a) = 0 ∨ f' b (u' a) = 1 ∨ f' b (u' a) = -1 := by
      intro a b
      by_cases hb : b.1 = 0
      · have hb0 : b = 0 := Fin.ext hb
        subst hb0
        by_cases ha : a.1 = 0
        · have ha0 : a = 0 := Fin.ext ha
          subst ha0
          rw [hf0_u'0]
          exact hpm_mul (hpm_neg_div ((huf 1 1).resolve_left (hdiag 1)) hbh_pm) (huf 0 0)
        · rw [hf'_0_eq, hu'_val_pos a (Nat.pos_of_ne_zero ha)]
          exact huf a.succ 0
      · have hbpos : 0 < b.1 := Nat.pos_of_ne_zero hb
        rw [hf'_pos_eq b hbpos]
        by_cases ha : a.1 = 0
        · have ha0 : a = 0 := Fin.ext ha
          subst ha0
          dsimp only [u', Q]
          rw [rankOneProj_apply, map_sub, map_smul, hf_hi_u0 b.succ (by simp [Fin.val_succ]; omega),
            smul_zero, sub_zero]
          exact huf (0 : Fin (k + 1)).succ b.succ
        · rw [hu'_val_pos a (Nat.pos_of_ne_zero ha)]
          exact huf a.succ b.succ
    have hvf' : ∀ (j : Fin 2) (b : Fin (k + 1)), f' b (v' j) = 0 ∨ f' b (v' j) = 1 ∨ f' b (v' j) = -1 := by
      intro j b
      by_cases hb : b.1 = 0
      · have hb0 : b = 0 := Fin.ext hb; subst hb0; rw [hf'_0_eq]; exact hvf j 0
      · rw [hf'_pos_eq b (Nat.pos_of_ne_zero hb)]; exact hvf j b.succ
    have hug' : ∀ (a : Fin (k + 1)) (i : Fin 2), g' i (u' a) = 0 ∨ g' i (u' a) = 1 ∨ g' i (u' a) = -1 := by
      intro a i; rw [hg'_u' i a]; exact hug a.succ i
    have hvg' : ∀ (j i : Fin 2), g' i (v' j) = 0 ∨ g' i (v' j) = 1 ∨ g' i (v' j) = -1 :=
      fun j i => hvg j i
    have hdiag' : ∀ t : Fin (k + 1), f' t (u' t) ≠ 0 := by
      intro t
      by_cases ht : t.1 = 0
      · have ht0 : t = 0 := Fin.ext ht
        subst ht0
        rw [hf0_u'0]
        exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hdiag 1) hbh)) (hdiag 0)
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero ht
        rw [hf'_pos_eq t htpos, hu'_val_pos t htpos]
        exact hdiag t.succ
    have hstep' : ∀ t : Fin k, f' t.succ (u' t.castSucc) ≠ 0 := by
      intro t
      rw [hf'_pos_eq t.succ (by simp [Fin.val_succ])]
      by_cases ht : t.1 = 0
      · have hcast0 : t.castSucc = 0 := Fin.ext (by simp [ht])
        have htsucc1 : t.succ.succ = (⟨1, by omega⟩ : Fin (k + 1)).succ :=
          Fin.ext (by simp [Fin.val_succ, ht])
        rw [hcast0]
        dsimp only [u', Q]
        rw [rankOneProj_apply, map_sub, map_smul,
          hf_hi_u0 t.succ.succ (by simp [Fin.val_succ]), smul_zero, sub_zero]
        have hs0 : (0 : Fin (k + 1)).succ = (⟨1, by omega⟩ : Fin (k + 1)).castSucc :=
          Fin.ext (by simp)
        rw [hs0, htsucc1]
        exact hstep ⟨1, by omega⟩
      · have htpos : 0 < t.castSucc.1 := by simp [Fin.val_castSucc]; exact Nat.pos_of_ne_zero ht
        rw [hu'_val_pos t.castSucc htpos]
        have heq : t.castSucc.succ = t.succ.castSucc := Fin.ext (by simp [Fin.val_succ])
        rw [heq]
        exact hstep t.succ
    have hzero' : ∀ a b : Fin (k + 1), a.1 ≠ b.1 → a.1 + 1 ≠ b.1 → f' b (u' a) = 0 := by
      intro a b hab hstepab
      by_cases hb : b.1 = 0
      · have hb0 : b = 0 := Fin.ext hb
        subst hb0
        have ha_ne : a.1 ≠ 0 := by intro h; apply hab; simp [h]
        have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero ha_ne
        rw [hf'_0_eq, hu'_val_pos a ha_pos]
        apply hzero a.succ 0
        · simp [Fin.val_succ]
        · simp [Fin.val_succ]
      · have hbpos : 0 < b.1 := Nat.pos_of_ne_zero hb
        rw [hf'_pos_eq b hbpos]
        by_cases ha : a.1 = 0
        · have ha0 : a = 0 := Fin.ext ha
          subst ha0
          dsimp only [u', Q]
          rw [rankOneProj_apply, map_sub, map_smul,
            hf_hi_u0 b.succ (by simp only [Fin.val_succ, Fin.val_zero] at hab hstepab ⊢; omega),
            smul_zero, sub_zero]
          apply hzero (0 : Fin (k + 1)).succ b.succ
          · simp only [Fin.val_succ, Fin.val_zero] at hab hstepab ⊢; omega
          · simp only [Fin.val_succ, Fin.val_zero] at hab hstepab ⊢; omega
        · have hapos : 0 < a.1 := Nat.pos_of_ne_zero ha
          rw [hu'_val_pos a hapos]
          apply hzero a.succ b.succ
          · simp only [Fin.val_succ]; omega
          · simp only [Fin.val_succ]; omega
    have hv0' : ∀ j : Fin 2, f' 0 (v' j) ≠ 0 := fun j => by rw [hf'_0_eq]; exact hv0 j
    have hv_hi' : ∀ (j : Fin 2) (b : Fin (k + 1)), 0 < b.1 → f' b (v' j) = 0 := by
      intro j b hb
      rw [hf'_pos_eq b hb]
      exact hv_hi j b.succ (by simp [Fin.val_succ])
    have hg_last' : ∀ i : Fin 2, g' i (u' (Fin.last k)) ≠ 0 := by
      intro i; rw [hg'_u' i (Fin.last k)]; exact hg_last i
    have hg_lo' : ∀ (i : Fin 2) (a : Fin (k + 1)), a.1 < k → g' i (u' a) = 0 := by
      intro i a ha; rw [hg'_u' i a]; exact hg_lo i a.succ (by simp [Fin.val_succ, ha])
    have hv_indep' : LinearIndependent ℝ ![v' 0, v' 1] := by
      rw [Fintype.linearIndependent_iff] at hv_indep ⊢
      intro c hc
      apply hv_indep c
      have hc' := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, v'] using hc'
    have hg_indep' : LinearIndependent ℝ ![g' 0, g' 1] := by
      rw [Fintype.linearIndependent_iff] at hg_indep ⊢
      intro c hc
      apply hg_indep c
      ext x
      have hcQx : (∑ i : Fin 2, c i • g' i) ⟨Q x, hQ_mem x⟩ = 0 := by
        have := congrArg (fun φ : Module.Dual ℝ W' => φ ⟨Q x, hQ_mem x⟩) hc
        simpa using this
      have hdecomp : x = Q x + (f 1 x / f 1 (u 0)) • u 0 := by
        dsimp only [Q]; rw [rankOneProj_apply]; abel
      have hsumQ : c 0 * g 0 (Q x) + c 1 * g 1 (Q x) = 0 := by
        simpa [Fin.sum_univ_two, g', smul_eq_mul] using hcQx
      have hsum_u0 : c 0 * g 0 (u 0) + c 1 * g 1 (u 0) = 0 := by
        simp [hg_u0 0, hg_u0 1]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      calc c 0 * g 0 x + c 1 * g 1 x
          = c 0 * g 0 (Q x + (f 1 x / f 1 (u 0)) • u 0) +
              c 1 * g 1 (Q x + (f 1 x / f 1 (u 0)) • u 0) := by rw [← hdecomp]
        _ = (c 0 * g 0 (Q x) + c 1 * g 1 (Q x)) +
              (f 1 x / f 1 (u 0)) * (c 0 * g 0 (u 0) + c 1 * g 1 (u 0)) := by
            simp only [map_add, map_smul, smul_eq_mul]; ring
        _ = 0 := by rw [hsumQ, hsum_u0, mul_zero, add_zero]
    have hf_sq' : ∀ i : Fin 2,
        ¬ (g' i (v' 0) ≠ 0 ∧ g' i (v' 1) ≠ 0 ∧
            f' 0 (v' 0) * g' i (v' 1) - f' 0 (v' 1) * g' i (v' 0) = 0) := by
      intro i
      simpa [f', f_orig, g', v'] using hf_sq i
    have hu_sq' : ∀ j : Fin 2,
        ¬ (g' 0 (v' j) ≠ 0 ∧ g' 1 (v' j) ≠ 0 ∧
            g' 0 (u' (Fin.last k)) * g' 1 (v' j) - g' 0 (v' j) * g' 1 (u' (Fin.last k)) = 0) := by
      intro j
      have hg0_last : g' 0 (u' (Fin.last k)) = g 0 (u (Fin.last (k + 1))) := hg'_u' 0 (Fin.last k)
      have hg1_last : g' 1 (u' (Fin.last k)) = g 1 (u (Fin.last (k + 1))) := hg'_u' 1 (Fin.last k)
      rw [hg0_last, hg1_last]
      simpa [g', v'] using hu_sq j
    have hfin' : ∀ S' : Set (Module.End ℝ W'),
        S' ⊆ {P | ∃ (x' : W') (φ' : Module.Dual ℝ W') (h : φ' x' ≠ 0),
          ((∃ a, x' = u' a) ∨ (∃ j, x' = v' j)) ∧
          ((∃ b, φ' = f' b) ∨ (∃ i, φ' = g' i)) ∧
          P = rankOneProj x' φ' h} →
        Set.Finite (GenMonoid S' : Set (Module.End ℝ W')) := by
      intro S' hS'
      let S₀ : Set (Module.End ℝ W) :=
        {P | ∃ (x : W) (φ : Module.Dual ℝ W) (h : φ x ≠ 0),
          ((∃ a, x = u a) ∨ (∃ j, x = v j)) ∧
          ((∃ b, φ = f b) ∨ (∃ i, φ = g i)) ∧
          P = rankOneProj x φ h}
      have hfin_S₀ : Set.Finite (GenMonoid S₀ : Set (Module.End ℝ W)) := hfin S₀ fun _ h => h
      have hQ_in : Q ∈ GenMonoid S₀ :=
        Submonoid.subset_closure ⟨u 0, f 1, hbh, Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, rfl⟩
      have hlift_gen : ∀ R ∈ S',
          ∃ A ∈ GenMonoid S₀, ∃ hA : ∀ y ∈ W', A y ∈ W', R = A.restrict hA := by
        intro R hR
        obtain ⟨x', φ', hφ'x', hx', hφ', rfl⟩ := hS' hR
        have hx_case : (∃ x : W, x' = ⟨Q x, hQ_mem x⟩ ∧ ((∃ a : Fin (k + 1), x = u a.succ) ∨ (∃ j, x = v j))) := by
          rcases hx' with ⟨a, rfl⟩ | ⟨j, rfl⟩
          · exact ⟨u a.succ, rfl, Or.inl ⟨a, rfl⟩⟩
          · exact ⟨v j, Subtype.ext (hQ_eq_self (v j) (hv_mem j)).symm, Or.inr ⟨j, rfl⟩⟩
        have hφ_case : ∃ φ : Module.Dual ℝ W, φ' = φ.comp W'.subtype ∧
            (φ = f 0 ∨ (∃ b : Fin (k + 1), 0 < b.1 ∧ φ = f b.succ) ∨ (∃ i, φ = g i)) := by
          rcases hφ' with ⟨b, rfl⟩ | ⟨i, rfl⟩
          · by_cases hb : b.1 = 0
            · have hb0 : b = 0 := Fin.ext hb; subst hb0
              exact ⟨f 0, by ext y; exact hf'_0_eq y, Or.inl rfl⟩
            · have hbpos : 0 < b.1 := Nat.pos_of_ne_zero hb
              exact ⟨f b.succ, by ext y; exact hf'_pos_eq b hbpos y, Or.inr (Or.inl ⟨b, hbpos, rfl⟩)⟩
          · exact ⟨g i, rfl, Or.inr (Or.inr ⟨i, rfl⟩)⟩
        obtain ⟨x, hx'_eq, hx_info⟩ := hx_case
        obtain ⟨φ, hφ'_eq, hφ_info⟩ := hφ_case
        have hφ'Q : φ' x' = φ (Q x) := by rw [hφ'_eq, hx'_eq]; rfl
        have hx_set : (∃ a, x = u a) ∨ (∃ j, x = v j) := by
          rcases hx_info with ⟨a, rfl⟩ | ⟨j, rfl⟩
          · exact Or.inl ⟨a.succ, rfl⟩
          · exact Or.inr ⟨j, rfl⟩
        have hφ_set : (∃ b, φ = f b) ∨ (∃ i, φ = g i) := by
          rcases hφ_info with rfl | ⟨b, _, rfl⟩ | ⟨i, rfl⟩
          · exact Or.inl ⟨0, rfl⟩
          · exact Or.inl ⟨b.succ, rfl⟩
          · exact Or.inr ⟨i, rfl⟩
        by_cases hzero_case : φ (u 0) = 0 ∨ f 1 x = 0
        · have hφx_eq : φ (Q x) = φ x := by
            dsimp only [Q]
            rw [rankOneProj_apply, map_sub, map_smul, smul_eq_mul]
            rcases hzero_case with h0 | h0
            · simp [h0]
            · simp [h0]
          have hφx : φ x ≠ 0 := by rw [← hφx_eq, ← hφ'Q]; exact hφ'x'
          let P : Module.End ℝ W := rankOneProj x φ hφx
          have hP_in : P ∈ GenMonoid S₀ :=
            Submonoid.subset_closure ⟨x, φ, hφx, hx_set, hφ_set, rfl⟩
          refine ⟨Q * P, (GenMonoid S₀).mul_mem hQ_in hP_in, fun y _ => hQ_mem (P y), ?_⟩
          ext y
          change (rankOneProj x' φ' hφ'x' y).1 = Q (P y.1)
          have hyQ : Q y.1 = y.1 := hQ_eq_self y.1 y.2
          have hx1 : x'.1 = Q x := congrArg Subtype.val hx'_eq
          have hφy : φ' y = φ y.1 := by rw [hφ'_eq]; rfl
          have hPx : P y.1 = y.1 - (φ y.1 / φ x) • x := by
            dsimp only [P]; rw [rankOneProj_apply]
          rw [rankOneProj_apply]
          change y.1 - (φ' y / φ' x') • x'.1 = Q (P y.1)
          rw [hPx, map_sub, map_smul, hyQ, hφy, hφ'Q, hφx_eq, hx1]
        · push Not at hzero_case
          rcases hzero_case with ⟨hφu0, hf1x⟩
          have hφ_eq_f0 : φ = f 0 := by
            rcases hφ_info with rfl | ⟨b, hbpos, rfl⟩ | ⟨i, rfl⟩
            · rfl
            · exfalso
              apply hφu0
              apply hf_hi_u0 b.succ
              simp only [Fin.val_succ]; omega
            · exfalso; exact hφu0 (hg_u0 i)
          have hx_eq_u1 : x = u 1 := by
            rcases hx_info with ⟨a, rfl⟩ | ⟨j, rfl⟩
            · by_cases ha0 : a.1 = 0
              · have : a = 0 := Fin.ext ha0; subst this; rfl
              · exfalso
                apply hf1x
                apply hf1_eq_0_of_ge2 a.succ
                have : 0 < a.1 := Nat.pos_of_ne_zero ha0
                simp only [Fin.val_succ]; omega
            · exfalso; exact hf1x (hv_hi j 1 (by simp))
          subst hφ_eq_f0
          subst hx_eq_u1
          have hf1u1 : f 1 (u 1) ≠ 0 := hdiag 1
          have hf0u0 : f 0 (u 0) ≠ 0 := hdiag 0
          let P₁ : Module.End ℝ W := rankOneProj (u 0) (f 0) hf0u0
          let P₂ : Module.End ℝ W := rankOneProj (u 1) (f 1) hf1u1
          have hP₁_in : P₁ ∈ GenMonoid S₀ :=
            Submonoid.subset_closure ⟨u 0, f 0, hf0u0, Or.inl ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩, rfl⟩
          have hP₂_in : P₂ ∈ GenMonoid S₀ :=
            Submonoid.subset_closure ⟨u 1, f 1, hf1u1, Or.inl ⟨1, rfl⟩, Or.inl ⟨1, rfl⟩, rfl⟩
          have hP₂P₁_pres : ∀ y ∈ W', (P₂ * P₁) y ∈ W' := by
            intro y _
            rw [LinearMap.mem_ker]
            change f 1 (P₂ (P₁ y)) = 0
            dsimp only [P₂, P₁]
            rw [rankOneProj_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf1u1, sub_self]
          refine ⟨P₂ * P₁, (GenMonoid S₀).mul_mem hP₂_in hP₁_in, hP₂P₁_pres, ?_⟩
          ext y
          have hf1y : f 1 y.1 = 0 := LinearMap.mem_ker.mp y.2
          have hP2P1y : (P₂ * P₁) y.1 =
              y.1 + (f 0 y.1 / f 0 (u 0) * (f 1 (u 0) / f 1 (u 1))) • u 1 -
                (f 0 y.1 / f 0 (u 0)) • u 0 := by
            change P₂ (P₁ y.1) = _
            dsimp only [P₂, P₁]
            rw [rankOneProj_apply, rankOneProj_apply, map_sub, map_smul, hf1y, smul_eq_mul,
              zero_sub, neg_div, neg_smul, sub_neg_eq_add]
            have hcoef : f 0 y.1 / f 0 (u 0) * f 1 (u 0) / f 1 (u 1) =
                f 0 y.1 / f 0 (u 0) * (f 1 (u 0) / f 1 (u 1)) := by ring
            rw [hcoef]
            abel
          have hx'Q : x'.1 = Q (u 1) := congrArg Subtype.val hx'_eq
          have hQu1 : Q (u 1) = u 1 - (f 1 (u 1) / f 1 (u 0)) • u 0 := by
            dsimp only [Q]; rw [rankOneProj_apply]
          have hφ'x'_val : φ' x' = -(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0) := by
            rw [hφ'Q, hQu1, map_sub, map_smul, smul_eq_mul, h01, zero_sub, neg_mul]
          have hφ'y : φ' y = f 0 y.1 := by rw [hφ'_eq]; rfl
          change (rankOneProj x' φ' hφ'x' y).1 = (P₂ * P₁) y.1
          rw [rankOneProj_apply]
          change y.1 - (φ' y / φ' x') • x'.1 = (P₂ * P₁) y.1
          rw [hφ'y, hφ'x'_val, hx'Q, hQu1, hP2P1y, smul_sub, smul_smul]
          have hc1 : -(f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0))) =
              f 0 y.1 / f 0 (u 0) * (f 1 (u 0) / f 1 (u 1)) := by
            field_simp [hf1u1, hf0u0, hbh]
          have hc2 : f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0)) * (f 1 (u 1) / f 1 (u 0)) =
              -(f 0 y.1 / f 0 (u 0)) := by
            field_simp [hf1u1, hf0u0, hbh]
          calc y.1 - ((f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0))) • u 1 -
                (f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0)) * (f 1 (u 1) / f 1 (u 0))) • u 0)
              = y.1 + (-(f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0)))) • u 1 +
                  (f 0 y.1 / (-(f 1 (u 1) / f 1 (u 0)) * f 0 (u 0)) * (f 1 (u 1) / f 1 (u 0))) • u 0 := by
                rw [sub_eq_add_neg, neg_sub, sub_eq_add_neg, neg_smul]; abel
            _ = y.1 + (f 0 y.1 / f 0 (u 0) * (f 1 (u 0) / f 1 (u 1))) • u 1 +
                  (-(f 0 y.1 / f 0 (u 0))) • u 0 := by
                rw [hc1, hc2]
            _ = y.1 + (f 0 y.1 / f 0 (u 0) * (f 1 (u 0) / f 1 (u 1))) • u 1 -
                  (f 0 y.1 / f 0 (u 0)) • u 0 := by
                rw [neg_smul, ← sub_eq_add_neg]
      let PresW := {A : Module.End ℝ W | A ∈ GenMonoid S₀ ∧ ∀ y ∈ W', A y ∈ W'}
      have hPresW_fin : PresW.Finite := hfin_S₀.subset fun _ h => h.1
      have : Finite PresW := hPresW_fin.to_subtype
      let restr : PresW → Module.End ℝ W' := fun A => A.1.restrict A.2.2
      have hsub : (GenMonoid S' : Set (Module.End ℝ W')) ⊆ Set.range restr := by
        intro M hM
        induction hM using Submonoid.closure_induction with
        | mem R hR =>
          obtain ⟨A, hAS, hApres, rfl⟩ := hlift_gen R hR
          exact ⟨⟨A, hAS, hApres⟩, rfl⟩
        | one =>
          exact ⟨⟨1, (GenMonoid S₀).one_mem, fun _ hy => hy⟩, by ext y; rfl⟩
        | mul M₁ M₂ _ _ ih₁ ih₂ =>
          obtain ⟨⟨A₁, h1S, h1p⟩, rfl⟩ := ih₁
          obtain ⟨⟨A₂, h2S, h2p⟩, rfl⟩ := ih₂
          exact ⟨⟨A₁ * A₂, (GenMonoid S₀).mul_mem h1S h2S, fun y hy => h1p (A₂ y) (h2p y hy)⟩,
            by ext y; rfl⟩
      exact (Set.finite_range restr).subset hsub
    exact lemma2_induct k u' f' v' g' huf' hvf' hug' hvg' hdiag' hstep' hzero' hv0' hv_hi'
      hg_last' hg_lo' hv_indep' hg_indep' hf_sq' hu_sq' hfin'

private lemma exists_min_bip_chain {M : Type*} [AddCommGroup M] [Module ℝ M]
    {T : TransverseGraph M}
    (hconn : ∀ a b : T.KerIdx ⊕ T.ImgIdx, DiReach T.BipartiteAdj a b)
    (i_high : T.KerIdx) (hi_deg : 3 ≤ T.kerDeg i_high)
    (j_high : T.ImgIdx) (hj_deg : 3 ≤ T.imgDeg j_high) :
    ∃ l : List (T.KerIdx ⊕ T.ImgIdx),
      l ≠ [] ∧
      l.IsChain T.BipartiteAdj ∧
      (∃ j₀, l.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀) ∧
      (∃ i₀, l.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀) ∧
      ∀ l' : List (T.KerIdx ⊕ T.ImgIdx),
        l' ≠ [] → l'.IsChain T.BipartiteAdj →
        (∃ j₀, l'.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀) →
        (∃ i₀, l'.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀) →
        l.length ≤ l'.length := by
  classical
  let Good : List (T.KerIdx ⊕ T.ImgIdx) → Prop := fun l =>
    l ≠ [] ∧ l.IsChain T.BipartiteAdj ∧
    (∃ j₀, l.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀) ∧
    (∃ i₀, l.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀)
  have hex_good : ∃ l, Good l := by
    have hreach : Relation.ReflTransGen T.BipartiteAdj (Sum.inr j_high) (Sum.inl i_high) :=
      hconn (Sum.inr j_high) (Sum.inl i_high)
    have hex_walk : ∀ b, Relation.ReflTransGen T.BipartiteAdj (Sum.inr j_high) b →
        ∃ l : List (T.KerIdx ⊕ T.ImgIdx),
          l ≠ [] ∧ l.head? = some (Sum.inr j_high) ∧ l.getLast? = some b ∧ l.IsChain T.BipartiteAdj := by
      intro b hb
      induction hb with
      | refl =>
        exact ⟨[Sum.inr j_high], by simp, rfl, rfl, List.isChain_singleton _⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hl_ne, hl_h, hl_l, hl_ch⟩ := ih
        refine ⟨l ++ [c], by simp, ?_, by simp, ?_⟩
        · cases l with
          | nil => exact absurd rfl hl_ne
          | cons x xs => simpa using hl_h
        · rw [List.isChain_append]
          refine ⟨hl_ch, List.isChain_singleton _, ?_⟩
          intro x hx y hy
          rw [hl_l] at hx
          cases hx
          simp only [List.head?_cons] at hy
          cases hy
          exact hbc
    obtain ⟨l, hl_ne, hl_h, hl_l, hl_ch⟩ := hex_walk (Sum.inl i_high) hreach
    exact ⟨l, hl_ne, hl_ch, ⟨j_high, hl_h, hj_deg⟩, ⟨i_high, hl_l, hi_deg⟩⟩
  have hex_len : ∃ n : ℕ, ∃ l, Good l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := hex_good
    exact ⟨l.length, l, hl, rfl⟩
  let n₀ := Nat.find hex_len
  obtain ⟨l, hl_good, hl_len⟩ := Nat.find_spec hex_len
  refine ⟨l, hl_good.1, hl_good.2.1, hl_good.2.2.1, hl_good.2.2.2, fun l' h1 h2 h3 h4 => ?_⟩
  rw [hl_len]
  exact Nat.find_min' hex_len ⟨l', ⟨h1, h2, h3, h4⟩, rfl⟩

private lemma bip_chain_properties {M : Type*} [AddCommGroup M] [Module ℝ M]
    {T : TransverseGraph M}
    (l : List (T.KerIdx ⊕ T.ImgIdx))
    (hl_ne : l ≠ [])
    (hl_ch : l.IsChain T.BipartiteAdj)
    (hl_head : ∃ j₀, l.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀)
    (hl_last : ∃ i₀, l.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀)
    (hl_min : ∀ l' : List (T.KerIdx ⊕ T.ImgIdx),
      l' ≠ [] → l'.IsChain T.BipartiteAdj →
      (∃ j₀, l'.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀) →
      (∃ i₀, l'.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀) →
      l.length ≤ l'.length) :
    (∀ (p : ℕ) (hp : p < l.length),
      (Even p → ∃ j, l[p] = Sum.inr j) ∧ (Odd p → ∃ i, l[p] = Sum.inl i)) ∧
    Even l.length ∧ 0 < l.length ∧
    l.Nodup ∧
    (∀ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
      p + 1 < q → ¬ T.BipartiteAdj l[p] l[q]) ∧
    (∀ (p : ℕ) (hp : p < l.length),
      (∀ j, l[p] = Sum.inr j → 0 < p → T.imgDeg j ≤ 2) ∧
      (∀ i, l[p] = Sum.inl i → p + 1 < l.length → T.kerDeg i ≤ 2)) := by
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
  obtain ⟨j₀, hj₀_h, hj₀_deg⟩ := hl_head
  obtain ⟨i₀, hi₀_l, hi₀_deg⟩ := hl_last
  have hhead_val : l[0] = Sum.inr j₀ := by
    have : some l[0] = l.head? := by simp [List.head?_eq_getElem?]
    rw [hj₀_h] at this
    exact Option.some.inj this
  have hlast_val : l[l.length - 1] = Sum.inl i₀ := by
    have : some l[l.length - 1] = l.getLast? := by
      rw [List.getLast?_eq_getElem?]
      simp [Nat.sub_lt hlen_pos zero_lt_one]
    rw [hi₀_l] at this
    exact Option.some.inj this
  have hadj : ∀ p : ℕ, (hp : p + 1 < l.length) →
      T.BipartiteAdj l[p] l[p + 1] := by
    intro p hp
    exact List.isChain_iff_getElem.mp hl_ch p hp
  have hparity : ∀ (p : ℕ) (hp : p < l.length),
      (Even p → ∃ j, l[p] = Sum.inr j) ∧ (Odd p → ∃ i, l[p] = Sum.inl i) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨j₀, hhead_val⟩, fun hodd => absurd hodd (by decide)⟩
    | succ p ih =>
      intro hp
      have hp' : p < l.length := Nat.lt_of_succ_lt hp
      have hbadj := hadj p hp
      obtain ⟨ihe, iho⟩ := ih hp'
      constructor
      · intro heven
        have hodd_p : Odd p := by
          rcases Nat.even_or_odd p with ⟨m, hm⟩ | ho
          · exfalso
            rcases heven with ⟨k, hk⟩
            omega
          · exact ho
        obtain ⟨i, hi⟩ := iho hodd_p
        rw [hi] at hbadj
        cases hlp : l[p + 1] with
        | inl i' => rw [hlp] at hbadj; exact absurd hbadj id
        | inr j' => exact ⟨j', rfl⟩
      · intro hodd
        have heven_p : Even p := by
          rcases Nat.even_or_odd p with he | ⟨m, hm⟩
          · exact he
          · exfalso
            rcases hodd with ⟨k, hk⟩
            omega
        obtain ⟨j, hj⟩ := ihe heven_p
        rw [hj] at hbadj
        cases hlp : l[p + 1] with
        | inl i' => exact ⟨i', rfl⟩
        | inr j' => rw [hlp] at hbadj; exact absurd hbadj id
  have hlen_even : Even l.length := by
    have hlast_odd : Odd (l.length - 1) := by
      rcases Nat.even_or_odd (l.length - 1) with he | ho
      · obtain ⟨j, hj⟩ := (hparity (l.length - 1) (Nat.sub_lt hlen_pos zero_lt_one)).1 he
        rw [hlast_val] at hj; cases hj
      · exact ho
    rcases hlast_odd with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    omega
  have hgetLast_drop : ∀ p : ℕ, p < l.length → (l.drop p).getLast? = l.getLast? := by
    intro p hp
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
    have hsub1 : (l.drop p).length - 1 < (l.drop p).length := by simp [hp]
    have hsub2 : l.length - 1 < l.length := Nat.sub_lt hlen_pos zero_lt_one
    rw [List.getElem?_eq_getElem hsub1, List.getElem_drop, List.getElem?_eq_getElem hsub2]
    have hidx : p + ((l.drop p).length - 1) = l.length - 1 := by
      rw [List.length_drop]; omega
    simp_rw [hidx]
  have hnochord : ∀ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
      p + 1 < q → ¬ T.BipartiteAdj l[p] l[q] := by
    intro p q hp hq hpq hbadj
    let l' := l.take (p + 1) ++ l.drop q
    have hl'_ne : l' ≠ [] := by
      have hdrop_ne : l.drop q ≠ [] := by simp [hq]
      simp [l', hdrop_ne]
    have hl'_head : ∃ j₀, l'.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀ := by
      refine ⟨j₀, ?_, hj₀_deg⟩
      have htake_ne : l.take (p + 1) ≠ [] := by simp [hl_ne]
      rw [List.head?_append_of_ne_nil _ htake_ne]
      cases l with
      | nil => exact absurd rfl hl_ne
      | cons x xs => simpa using hj₀_h
    have hl'_last : ∃ i₀, l'.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀ := by
      refine ⟨i₀, ?_, hi₀_deg⟩
      have hdrop_ne : l.drop q ≠ [] := by simp [hq]
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, hgetLast_drop q hq]
      exact hi₀_l
    have hl'_ch : l'.IsChain T.BipartiteAdj := by
      rw [List.isChain_append]
      refine ⟨hl_ch.take (p + 1), hl_ch.drop q, ?_⟩
      intro x hx y hy
      have hx' : x = l[p] := by
        rw [List.getLast?_eq_getElem?] at hx
        have hlen_t : (l.take (p + 1)).length = p + 1 := List.length_take_of_le (Nat.succ_le_of_lt hp)
        have hlt_t : (l.take (p + 1)).length - 1 < (l.take (p + 1)).length := by omega
        rw [List.getElem?_eq_getElem hlt_t, Option.mem_def, Option.some.injEq] at hx
        have hx0 : x = (l.take (p + 1))[(l.take (p + 1)).length - 1] := hx.symm
        rw [hx0, List.getElem_take]
        congr 1; omega
      have hy' : y = l[q] := by
        rw [List.head?_drop, List.getElem?_eq_getElem hq, Option.mem_def, Option.some.injEq] at hy
        exact hy.symm
      rw [hx', hy']
      exact hbadj
    have hlen_le := hl_min l' hl'_ne hl'_ch hl'_head hl'_last
    have hl'_len : l'.length = p + 1 + (l.length - q) := by
      simp [l', List.length_append, List.length_take_of_le (Nat.succ_le_of_lt hp), List.length_drop]
    omega
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hlt_imp : ∀ (a b : Fin l.length), a.1 < b.1 → l[a.1] = l[b.1] → False := by
      intro a b hlt hab
      let l' := l.take a.1 ++ l.drop b.1
      have hl'_ne : l' ≠ [] := by
        have : l.drop b.1 ≠ [] := by simp [b.2]
        simp [l', this]
      have hl'_head : ∃ j₀, l'.head? = some (Sum.inr j₀) ∧ 3 ≤ T.imgDeg j₀ := by
        refine ⟨j₀, ?_, hj₀_deg⟩
        by_cases ha0 : a.1 = 0
        · have hdrop_head : (l.drop b.1).head? = some l[b.1] := by
            rw [List.head?_drop, List.getElem?_eq_getElem b.2]
          simp only [l', ha0, List.take_zero, List.nil_append]
          rw [hdrop_head, ← hab]
          simpa [ha0] using congrArg some hhead_val
        · have : l.take a.1 ≠ [] := by simp [hl_ne, ha0]
          rw [List.head?_append_of_ne_nil _ this]
          cases l with
          | nil => exact absurd rfl hl_ne
          | cons x xs =>
            simp only [List.head?_cons] at hj₀_h
            cases ha0' : a.1 with
            | zero => exact absurd ha0' ha0
            | succ m => simpa [List.take] using hj₀_h
      have hl'_last : ∃ i₀, l'.getLast? = some (Sum.inl i₀) ∧ 3 ≤ T.kerDeg i₀ := by
        refine ⟨i₀, ?_, hi₀_deg⟩
        have hdrop_ne : l.drop b.1 ≠ [] := by simp [b.2]
        rw [List.getLast?_append_of_ne_nil _ hdrop_ne, hgetLast_drop b.1 b.2]
        exact hi₀_l
      have hl'_ch : l'.IsChain T.BipartiteAdj := by
        rw [List.isChain_append]
        refine ⟨hl_ch.take a.1, hl_ch.drop b.1, ?_⟩
        intro x hx y hy
        have ha0 : 0 < a.1 := by
          cases h0 : a.1 with
          | zero => simp [h0] at hx
          | succ m => simp
        have hx' : x = l[a.1 - 1] := by
          rw [List.getLast?_eq_getElem?] at hx
          have hlen_t : (l.take a.1).length = a.1 := List.length_take_of_le (Nat.le_of_lt a.2)
          have hlt_t : (l.take a.1).length - 1 < (l.take a.1).length := by omega
          rw [List.getElem?_eq_getElem hlt_t, Option.mem_def, Option.some.injEq] at hx
          have hx0 : x = (l.take a.1)[(l.take a.1).length - 1] := hx.symm
          rw [hx0, List.getElem_take]
          congr 1; omega
        have hy' : y = l[b.1] := by
          rw [List.head?_drop, List.getElem?_eq_getElem b.2, Option.mem_def, Option.some.injEq] at hy
          exact hy.symm
        rw [hx', hy', ← hab]
        have hstep := hadj (a.1 - 1) (by omega)
        have ha_sub : a.1 - 1 + 1 = a.1 := by omega
        have : l[a.1 - 1 + 1] = l[a.1] := by congr 1
        rwa [← this]
      have hlen_le := hl_min l' hl'_ne hl'_ch hl'_head hl'_last
      have hl'_len : l'.length = a.1 + (l.length - b.1) := by
        simp [l', List.length_append, List.length_take_of_le (Nat.le_of_lt a.2), List.length_drop]
      omega
    intro a b hab
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (hlt_imp a b hlt hab)
    · exact Fin.ext heq
    · exact False.elim (hlt_imp b a hgt hab.symm)
  have hint_deg : ∀ (p : ℕ) (hp : p < l.length),
      (∀ j, l[p] = Sum.inr j → 0 < p → T.imgDeg j ≤ 2) ∧
      (∀ i, l[p] = Sum.inl i → p + 1 < l.length → T.kerDeg i ≤ 2) := by
    intro p hp
    constructor
    · intro j hlp hp_pos
      by_contra hge
      have hj_deg : 3 ≤ T.imgDeg j := by omega
      let l' := l.drop p
      have hl'_ne : l' ≠ [] := by simp [l', hp]
      have hl'_head : ∃ j', l'.head? = some (Sum.inr j') ∧ 3 ≤ T.imgDeg j' := by
        refine ⟨j, ?_, hj_deg⟩
        rw [List.head?_drop, List.getElem?_eq_getElem hp, hlp]
      have hl'_last : ∃ i', l'.getLast? = some (Sum.inl i') ∧ 3 ≤ T.kerDeg i' := by
        refine ⟨i₀, ?_, hi₀_deg⟩
        rw [hgetLast_drop p hp]
        exact hi₀_l
      have hlen_le := hl_min l' hl'_ne (hl_ch.drop p) hl'_head hl'_last
      have hl'_len : l'.length = l.length - p := List.length_drop
      omega
    · intro i hlp hp_lt
      by_contra hge
      have hi_deg : 3 ≤ T.kerDeg i := by omega
      let l' := l.take (p + 1)
      have hl'_ne : l' ≠ [] := by simp [l', hl_ne]
      have hl'_head : ∃ j', l'.head? = some (Sum.inr j') ∧ 3 ≤ T.imgDeg j' := by
        refine ⟨j₀, ?_, hj₀_deg⟩
        cases l with
        | nil => exact absurd rfl hl_ne
        | cons x xs => simpa [l'] using hj₀_h
      have hl'_last : ∃ i', l'.getLast? = some (Sum.inl i') ∧ 3 ≤ T.kerDeg i' := by
        refine ⟨i, ?_, hi_deg⟩
        rw [List.getLast?_eq_getElem?]
        have hlen_t : l'.length = p + 1 := List.length_take_of_le (Nat.succ_le_of_lt hp)
        rw [hlen_t, List.getElem?_eq_getElem (by omega)]
        simp [l', hlp]
      have hlen_le := hl_min l' hl'_ne (hl_ch.take (p + 1)) hl'_head hl'_last
      have hl'_len : l'.length = p + 1 := List.length_take_of_le (Nat.succ_le_of_lt hp)
      omega
  exact ⟨hparity, hlen_even, hlen_pos, hnodup, hnochord, hint_deg⟩

private lemma signed_not_prop {M : Type*} [AddCommGroup M] [Module ℝ M]
    {u₁ u₂ : M} (hu₁ : u₁ ≠ 0) (_hu₂ : u₂ ≠ 0)
    (hspan : Submodule.span ℝ {u₁} ≠ Submodule.span ℝ {u₂}) :
    ¬ ∃ c : ℝ, u₁ = c • u₂ := by
  rintro ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc => hu₁ (by simp [hc])
  apply hspan
  ext x
  simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * c, by simp [smul_smul, mul_comm]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * c⁻¹, by simp [smul_smul, hc0]⟩

private lemma signed_not_prop_dual {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f₁ f₂ : Module.Dual ℝ M} (hf₁ : f₁ ≠ 0) (_hf₂ : f₂ ≠ 0)
    (hker : LinearMap.ker f₁ ≠ LinearMap.ker f₂) :
    ¬ ∃ c : ℝ, f₁ = c • f₂ := by
  rintro ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc => hf₁ (by simp [hc])
  apply hker
  ext x
  simp only [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hc0, fun h => Or.inr h⟩

/-- **Lemma 2** (Section 3, p. 3):
In a finite irreducible corank-one projection monoid on `V` (`dim V ≥ 2`), all vertices of
degree at least `3` lie on one side of the transverse graph `T` (i.e., either every kernel line
has degree `≤ 2`, or every image hyperplane has degree `≤ 2`). -/
theorem lemma_2_one_side_degree_le_two
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    (∀ i : T.KerIdx, T.kerDeg i ≤ 2) ∨ (∀ j : T.ImgIdx, T.imgDeg j ≤ 2) := by
  classical
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hnot_ker, hnot_img⟩
  push Not at hnot_ker hnot_img
  obtain ⟨i_high, hi_deg⟩ := hnot_ker
  obtain ⟨j_high, hj_deg⟩ := hnot_img
  obtain ⟨u₀, f₀, hu_spec, hf_spec, h_signed, h_adj⟩ :=
    exists_signed_representatives hG hfin hirr hdim hT
  obtain ⟨_, _, hconn⟩ := transverse_connected hG hirr hdim hT
  obtain ⟨l, hl_ne, hl_ch, hl_head, hl_last, hl_min⟩ :=
    exists_min_bip_chain hconn i_high hi_deg j_high hj_deg
  obtain ⟨hparity, hlen_even, hlen_pos, hnodup, hnochord, hint_deg⟩ :=
    bip_chain_properties l hl_ne hl_ch hl_head hl_last hl_min
  obtain ⟨m, hm_len⟩ := hlen_even
  have hm_pos : 0 < m := by omega
  let k : ℕ := m - 1
  have hl_len : l.length = 2 * (k + 1) := by omega
  let rows : Fin (k + 1) → T.ImgIdx := fun b =>
    let hb : 2 * b.1 < l.length := by omega
    Classical.choose ((hparity (2 * b.1) hb).1 (even_two_mul b.1))
  let cols : Fin (k + 1) → T.KerIdx := fun a =>
    let ha : 2 * a.1 + 1 < l.length := by omega
    Classical.choose ((hparity (2 * a.1 + 1) ha).2 ⟨a.1, by simp [two_mul]⟩)
  have hrows_spec : ∀ b : Fin (k + 1), l[2 * b.1]'(by omega) = Sum.inr (rows b) := by
    intro b
    exact Classical.choose_spec ((hparity (2 * b.1) (by omega)).1 (even_two_mul b.1))
  have hcols_spec : ∀ a : Fin (k + 1), l[2 * a.1 + 1]'(by omega) = Sum.inl (cols a) := by
    intro a
    exact Classical.choose_spec
      ((hparity (2 * a.1 + 1) (by omega)).2 ⟨a.1, by simp [two_mul]⟩)
  have hadj_chain : ∀ p : ℕ, (hp : p + 1 < l.length) →
      T.BipartiteAdj l[p] l[p + 1] := List.isChain_iff_getElem.mp hl_ch
  have hdiag_adj : ∀ t : Fin (k + 1), T.Adj (cols t) (rows t) := by
    intro t
    have ha := hadj_chain (2 * t.1) (by omega)
    have hidx : l[2 * t.1 + 1]'(by omega) = Sum.inl (cols t) := hcols_spec t
    have hidx0 : l[2 * t.1]'(by omega) = Sum.inr (rows t) := hrows_spec t
    rw [hidx0, hidx] at ha
    exact ha
  have hstep_adj : ∀ t : Fin k, T.Adj (cols t.castSucc) (rows t.succ) := by
    intro t
    have ha := hadj_chain (2 * t.1 + 1) (by omega)
    have h1 : l[2 * t.1 + 1]'(by omega) = Sum.inl (cols t.castSucc) := by
      simpa using hcols_spec t.castSucc
    have h2 : l[2 * t.1 + 1 + 1]'(by omega) = Sum.inr (rows t.succ) := by
      simpa [Nat.mul_succ, add_assoc] using hrows_spec t.succ
    rw [h1, h2] at ha
    exact ha
  have hzero_adj : ∀ a b : Fin (k + 1), a.1 ≠ b.1 → a.1 + 1 ≠ b.1 → ¬ T.Adj (cols a) (rows b) := by
    intro a b hab hstepab hTadj
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hpq : (2 * a.1 + 1) + 1 < 2 * b.1 := by omega
      have hnc := hnochord (2 * a.1 + 1) (2 * b.1) (by omega) (by omega) hpq
      rw [hcols_spec a, hrows_spec b] at hnc
      exact hnc hTadj
    · have hpq : (2 * b.1) + 1 < 2 * a.1 + 1 := by omega
      have hnc := hnochord (2 * b.1) (2 * a.1 + 1) (by omega) (by omega) hpq
      rw [hrows_spec b, hcols_spec a] at hnc
      exact hnc hTadj
  have hrows0_deg : 3 ≤ T.imgDeg (rows 0) := by
    obtain ⟨j₀, hj₀_h, hj₀_deg⟩ := hl_head
    have h0 : l[0] = Sum.inr (rows 0) := hrows_spec 0
    have h0' : some l[0] = l.head? := by simp [List.head?_eq_getElem?]
    rw [hj₀_h, h0] at h0'
    have hj_eq : rows 0 = j₀ := Sum.inr.inj (Option.some.inj h0')
    rwa [hj_eq]
  have hcols_last_deg : 3 ≤ T.kerDeg (cols (Fin.last k)) := by
    obtain ⟨i₀, hi₀_l, hi₀_deg⟩ := hl_last
    have hlast : l[2 * k + 1]'(by omega) = Sum.inl (cols (Fin.last k)) := hcols_spec (Fin.last k)
    have hlast' : some (l[l.length - 1]'(Nat.sub_lt hlen_pos zero_lt_one)) = l.getLast? := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (Nat.sub_lt hlen_pos zero_lt_one)]
    have hidx : l.length - 1 = 2 * k + 1 := by omega
    have hl_eq : l[l.length - 1]'(Nat.sub_lt hlen_pos zero_lt_one) = Sum.inl (cols (Fin.last k)) := by
      simpa [hidx] using hlast
    rw [hi₀_l, hl_eq] at hlast'
    have hi_eq : cols (Fin.last k) = i₀ := Sum.inl.inj (Option.some.inj hlast')
    rwa [hi_eq]
  have hrows_int_deg : ∀ b : Fin (k + 1), 0 < b.1 → T.imgDeg (rows b) ≤ 2 := by
    intro b hb
    exact (hint_deg (2 * b.1) (by omega)).1 (rows b) (hrows_spec b) (by omega)
  have hcols_int_deg : ∀ a : Fin (k + 1), a.1 < k → T.kerDeg (cols a) ≤ 2 := by
    intro a ha
    exact (hint_deg (2 * a.1 + 1) (by omega)).2 (cols a) (hcols_spec a) (by omega)
  have hex_v : ∃ v1 v2 : T.KerIdx,
      v1 ≠ v2 ∧ v1 ≠ cols 0 ∧ v2 ≠ cols 0 ∧ T.Adj v1 (rows 0) ∧ T.Adj v2 (rows 0) := by
    let S_r := Finset.univ.filter fun i : T.KerIdx => T.Adj i (rows 0)
    have hcard : 2 ≤ (S_r.erase (cols 0)).card := by
      have hmem : cols 0 ∈ S_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_adj 0⟩
      rw [Finset.card_erase_of_mem hmem]
      change 2 ≤ T.imgDeg (rows 0) - 1
      omega
    obtain ⟨v1, hv1, v2, hv2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S_r.erase (cols 0)).card)
    rw [Finset.mem_erase, Finset.mem_filter] at hv1 hv2
    exact ⟨v1, v2, hne, hv1.1, hv2.1, hv1.2.2, hv2.2.2⟩
  obtain ⟨v1_idx, v2_idx, hv_ne, hv1_ne_c, hv2_ne_c, hv1_adj, hv2_adj⟩ := hex_v
  let v_idx : Fin 2 → T.KerIdx := ![v1_idx, v2_idx]
  have hv_idx_ne_c : ∀ j : Fin 2, v_idx j ≠ cols 0 := fun j => by
    fin_cases j
    · exact hv1_ne_c
    · exact hv2_ne_c
  have hv_idx_adj : ∀ j : Fin 2, T.Adj (v_idx j) (rows 0) := fun j => by
    fin_cases j
    · exact hv1_adj
    · exact hv2_adj
  have hv_inj : Function.Injective v_idx := fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hv_ne
    · exact absurd h.symm hv_ne
    · rfl
  have hex_g : ∃ g1 g2 : T.ImgIdx,
      g1 ≠ g2 ∧ g1 ≠ rows (Fin.last k) ∧ g2 ≠ rows (Fin.last k) ∧
      T.Adj (cols (Fin.last k)) g1 ∧ T.Adj (cols (Fin.last k)) g2 := by
    let S_c := Finset.univ.filter fun j : T.ImgIdx => T.Adj (cols (Fin.last k)) j
    have hcard : 2 ≤ (S_c.erase (rows (Fin.last k))).card := by
      have hmem : rows (Fin.last k) ∈ S_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_adj (Fin.last k)⟩
      rw [Finset.card_erase_of_mem hmem]
      change 2 ≤ T.kerDeg (cols (Fin.last k)) - 1
      omega
    obtain ⟨g1, hg1, g2, hg2, hne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (S_c.erase (rows (Fin.last k))).card)
    rw [Finset.mem_erase, Finset.mem_filter] at hg1 hg2
    exact ⟨g1, g2, hne, hg1.1, hg2.1, hg1.2.2, hg2.2.2⟩
  obtain ⟨g1_idx, g2_idx, hg_ne, hg1_ne_r, hg2_ne_r, hg1_adj, hg2_adj⟩ := hex_g
  let g_idx : Fin 2 → T.ImgIdx := ![g1_idx, g2_idx]
  have hg_idx_ne_r : ∀ i : Fin 2, g_idx i ≠ rows (Fin.last k) := fun i => by
    fin_cases i
    · exact hg1_ne_r
    · exact hg2_ne_r
  have hg_idx_adj : ∀ i : Fin 2, T.Adj (cols (Fin.last k)) (g_idx i) := fun i => by
    fin_cases i
    · exact hg1_adj
    · exact hg2_adj
  have hg_inj : Function.Injective g_idx := fun a b h => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hg_ne
    · exact absurd h.symm hg_ne
    · rfl
  have hrows_inj : Function.Injective rows := by
    intro a b hab
    have hnd := List.nodup_iff_injective_getElem.mp hnodup
    let pa : Fin l.length := ⟨2 * a.1, by omega⟩
    let pb : Fin l.length := ⟨2 * b.1, by omega⟩
    have heq : l[pa.1] = l[pb.1] := by simp [pa, pb, hrows_spec a, hrows_spec b, hab]
    have hpab := congrArg Fin.val (hnd heq)
    exact Fin.ext (by simp [pa, pb] at hpab; omega)
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    have hnd := List.nodup_iff_injective_getElem.mp hnodup
    let pa : Fin l.length := ⟨2 * a.1 + 1, by omega⟩
    let pb : Fin l.length := ⟨2 * b.1 + 1, by omega⟩
    have heq : l[pa.1] = l[pb.1] := by simp [pa, pb, hcols_spec a, hcols_spec b, hab]
    have hpab := congrArg Fin.val (hnd heq)
    exact Fin.ext (by simp [pa, pb] at hpab; omega)
  have hv_hi_adj : ∀ (j : Fin 2) (b : Fin (k + 1)), 0 < b.1 → ¬ T.Adj (v_idx j) (rows b) := by
    intro j b hb hadj_vb
    let b' : Fin k := ⟨b.1 - 1, by omega⟩
    have hb_succ : b = b'.succ := Fin.ext (by simp [b']; omega)
    let N_b := Finset.univ.filter fun i : T.KerIdx => T.Adj i (rows b)
    have hc1_mem : cols b ∈ N_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_adj b⟩
    have hc0_mem : cols b'.castSucc ∈ N_b := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [← hb_succ] using hstep_adj b'
    have hne_c : cols b'.castSucc ≠ cols b := by
      intro h; have := congrArg Fin.val (hcols_inj h); simp [b'] at this; omega
    have hcard : N_b.card ≤ 2 := hrows_int_deg b hb
    have hpair : ({cols b'.castSucc, cols b} : Finset T.KerIdx) ⊆ N_b := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_card : ({cols b'.castSucc, cols b} : Finset T.KerIdx).card = 2 :=
      Finset.card_pair hne_c
    have hEq : ({cols b'.castSucc, cols b} : Finset T.KerIdx) = N_b :=
      Finset.eq_of_subset_of_card_le hpair (by omega)
    have hv_mem : v_idx j ∈ N_b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_vb⟩
    rw [← hEq, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with hv_eq | hv_eq
    · have hvb_adj : T.Adj (cols b'.castSucc) (rows 0) := by
        rw [← hv_eq]; exact hv_idx_adj j
      by_cases hb1 : b'.1 = 0
      · have : b'.castSucc = 0 := Fin.ext (by simp [hb1])
        rw [this] at hv_eq
        exact hv_idx_ne_c j hv_eq
      · apply hzero_adj b'.castSucc 0
        · simp [Fin.val_castSucc]; exact hb1
        · simp [Fin.val_castSucc]
        · exact hvb_adj
    · have hvb_adj : T.Adj (cols b) (rows 0) := by rw [← hv_eq]; exact hv_idx_adj j
      apply hzero_adj b 0
      · exact Nat.ne_of_gt hb
      · simp
      · exact hvb_adj
  have hg_lo_adj : ∀ (i : Fin 2) (a : Fin (k + 1)), a.1 < k → ¬ T.Adj (cols a) (g_idx i) := by
    intro i a ha hadj_ag
    let a' : Fin k := ⟨a.1, ha⟩
    have ha_cast : a = a'.castSucc := Fin.ext rfl
    let N_a := Finset.univ.filter fun j : T.ImgIdx => T.Adj (cols a) j
    have hr1_mem : rows a ∈ N_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag_adj a⟩
    have hr2_mem : rows a'.succ ∈ N_a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [← ha_cast] using hstep_adj a'
    have hne_r : rows a ≠ rows a'.succ := by
      intro h; have := congrArg Fin.val (hrows_inj h); simp [a'] at this
    have hcard : N_a.card ≤ 2 := hcols_int_deg a ha
    have hpair : ({rows a, rows a'.succ} : Finset T.ImgIdx) ⊆ N_a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_card : ({rows a, rows a'.succ} : Finset T.ImgIdx).card = 2 :=
      Finset.card_pair hne_r
    have hEq : ({rows a, rows a'.succ} : Finset T.ImgIdx) = N_a :=
      Finset.eq_of_subset_of_card_le hpair (by omega)
    have hg_mem : g_idx i ∈ N_a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_ag⟩
    rw [← hEq, Finset.mem_insert, Finset.mem_singleton] at hg_mem
    rcases hg_mem with hg_eq | hg_eq
    · have hag_adj : T.Adj (cols (Fin.last k)) (rows a) := by
        rw [← hg_eq]; exact hg_idx_adj i
      apply hzero_adj (Fin.last k) a
      · simp [Fin.val_last]; omega
      · simp [Fin.val_last]; omega
      · exact hag_adj
    · have hag_adj : T.Adj (cols (Fin.last k)) (rows a'.succ) := by
        rw [← hg_eq]; exact hg_idx_adj i
      by_cases ha_last : a.1 + 1 = k
      · have : a'.succ = Fin.last k := Fin.ext (by simp [a', ha_last])
        rw [this] at hg_eq
        exact hg_idx_ne_r i hg_eq
      · apply hzero_adj (Fin.last k) a'.succ
        · simp [Fin.val_last, a']; omega
        · simp [Fin.val_last, a']; omega
        · exact hag_adj
  let u : Fin (k + 1) → V := fun a => u₀ (cols a)
  let f : Fin (k + 1) → Module.Dual ℝ V := fun b => f₀ (rows b)
  let v : Fin 2 → V := fun j => u₀ (v_idx j)
  let g : Fin 2 → Module.Dual ℝ V := fun i => f₀ (g_idx i)
  have hu_indep : ∀ {i₁ i₂ : T.KerIdx}, i₁ ≠ i₂ → ¬ ∃ c : ℝ, u₀ i₁ = c • u₀ i₂ := by
    intro i₁ i₂ hne
    refine signed_not_prop (hu_spec i₁).2 (hu_spec i₂).2 ?_
    intro hsp
    rw [(hu_spec i₁).1, (hu_spec i₂).1] at hsp
    exact hne (T.ker_distinct i₁ i₂ hsp)
  have hf_indep : ∀ {j₁ j₂ : T.ImgIdx}, j₁ ≠ j₂ → ¬ ∃ c : ℝ, f₀ j₁ = c • f₀ j₂ := by
    intro j₁ j₂ hne
    refine signed_not_prop_dual (hf_spec j₁).2 (hf_spec j₂).2 ?_
    intro hker
    rw [(hf_spec j₁).1, (hf_spec j₂).1] at hker
    exact hne (T.img_distinct j₁ j₂ hker)
  have hv_indep : LinearIndependent ℝ ![v 0, v 1] :=
    linIndep_two_of_not_prop (hu_spec (v_idx 0)).2 (hu_spec (v_idx 1)).2
      (hu_indep (hv_inj.ne (by decide)))
  have hg_indep : LinearIndependent ℝ ![g 0, g 1] :=
    linIndep_two_of_not_prop (hf_spec (g_idx 0)).2 (hf_spec (g_idx 1)).2
      (hf_indep (hg_inj.ne (by decide)))
  have hfin_set : ∀ S : Set (Module.End ℝ V),
      S ⊆ {P | ∃ (x : V) (φ : Module.Dual ℝ V) (h : φ x ≠ 0),
        ((∃ a, x = u a) ∨ (∃ j, x = v j)) ∧
        ((∃ b, φ = f b) ∨ (∃ i, φ = g i)) ∧
        P = rankOneProj x φ h} →
      Set.Finite (GenMonoid S : Set (Module.End ℝ V)) := by
    intro S hS
    refine hfin.subset ?_
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem P hP =>
      obtain ⟨x, φ, hφx, hx, hφ, rfl⟩ := hS hP
      have hx_occ : IsOccurringKerVec G x := by
        rcases hx with ⟨a, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨(hu_spec (cols a)).2, (hT.1 _).mpr ⟨cols a, (hu_spec (cols a)).1.symm⟩⟩
        · exact ⟨(hu_spec (v_idx j)).2, (hT.1 _).mpr ⟨v_idx j, (hu_spec (v_idx j)).1.symm⟩⟩
      have hφ_occ : IsOccurringImgFunc G φ := by
        rcases hφ with ⟨b, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨(hf_spec (rows b)).2, (hT.2 _).mpr ⟨rows b, (hf_spec (rows b)).1.symm⟩⟩
        · exact ⟨(hf_spec (g_idx i)).2, (hT.2 _).mpr ⟨g_idx i, (hf_spec (g_idx i)).1.symm⟩⟩
      exact (fayers_completion hG hfin hirr hdim hx_occ hφ_occ hφx).1
    | one => exact (GenMonoid G).one_mem
    | mul _ _ _ _ ih₁ ih₂ => exact (GenMonoid G).mul_mem ih₁ ih₂
  have hf_sq : ∀ i : Fin 2,
      ¬ (g i (v 0) ≠ 0 ∧ g i (v 1) ≠ 0 ∧ f 0 (v 0) * g i (v 1) - f 0 (v 1) * g i (v 0) = 0) := by
    intro i ⟨hg0, hg1, hdet⟩
    have hg_not_f : ¬ ∃ c : ℝ, f 0 = c • g i := by
      refine hf_indep ?_
      intro heq
      by_cases hk0 : k = 0
      · have h0_last : (0 : Fin (k + 1)) = Fin.last k := Fin.ext hk0.symm
        exact hg_idx_ne_r i (by rw [← h0_last]; exact heq.symm)
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hg0_c0 : ¬ T.Adj (cols 0) (g_idx i) := hg_lo_adj i 0 hkpos
        rw [← heq] at hg0_c0
        exact hg0_c0 (hdiag_adj 0)
    have hfg_indep : LinearIndependent ℝ ![f 0, g i] :=
      linIndep_two_of_not_prop (hf_spec (rows 0)).2 (hf_spec (g_idx i)).2 hg_not_f
    have hfin_pair : Set.Finite (GenMonoid ({rankOneProj (v 0) (f 0) ((h_adj _ _).mpr (hv_idx_adj 0)),
        rankOneProj (v 1) (g i) hg1} : Set (Module.End ℝ V)) : Set (Module.End ℝ V)) := by
      refine hfin_set _ ?_
      intro P hP
      rcases hP with rfl | rfl
      · exact ⟨v 0, f 0, _, Or.inr ⟨0, rfl⟩, Or.inl ⟨0, rfl⟩, rfl⟩
      · exact ⟨v 1, g i, hg1, Or.inr ⟨1, rfl⟩, Or.inr ⟨i, rfl⟩, rfl⟩
    exact contact_square_det_ne_zero (v 0) (v 1) (f 0) (g i) hv_indep hfg_indep
      ((h_adj _ _).mpr (hv_idx_adj 0)) ((h_adj _ _).mpr (hv_idx_adj 1)) hg0 hg1 hfin_pair hdet
  have hu_sq : ∀ j : Fin 2,
      ¬ (g 0 (v j) ≠ 0 ∧ g 1 (v j) ≠ 0 ∧
          g 0 (u (Fin.last k)) * g 1 (v j) - g 0 (v j) * g 1 (u (Fin.last k)) = 0) := by
    intro j ⟨hg0, hg1, hdet⟩
    have huv_not : ¬ ∃ c : ℝ, u (Fin.last k) = c • v j := by
      refine hu_indep ?_
      intro heq
      by_cases hk0 : k = 0
      · have h0_last : (0 : Fin (k + 1)) = Fin.last k := Fin.ext hk0.symm
        exact hv_idx_ne_c j (by rw [h0_last]; exact heq.symm)
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hv_last : ¬ T.Adj (v_idx j) (rows (Fin.last k)) :=
          hv_hi_adj j (Fin.last k) (by simp [Fin.val_last, hkpos])
        rw [← heq] at hv_last
        exact hv_last (hdiag_adj (Fin.last k))
    have huv_indep : LinearIndependent ℝ ![u (Fin.last k), v j] :=
      linIndep_two_of_not_prop (hu_spec (cols (Fin.last k))).2 (hu_spec (v_idx j)).2 huv_not
    let P₀ := rankOneProj (u (Fin.last k)) (g 0) ((h_adj _ _).mpr (hg_idx_adj 0))
    let P₁ := rankOneProj (v j) (g 1) hg1
    have hfin_pair : Set.Finite (GenMonoid ({P₀, P₁} : Set (Module.End ℝ V)) :
        Set (Module.End ℝ V)) := by
      refine hfin_set _ ?_
      intro P hP
      rcases hP with rfl | rfl
      · exact ⟨u (Fin.last k), g 0, _, Or.inl ⟨Fin.last k, rfl⟩, Or.inr ⟨0, rfl⟩, rfl⟩
      · exact ⟨v j, g 1, hg1, Or.inr ⟨j, rfl⟩, Or.inr ⟨1, rfl⟩, rfl⟩
    exact contact_square_det_ne_zero (u (Fin.last k)) (v j) (g 0) (g 1) huv_indep hg_indep
      ((h_adj _ _).mpr (hg_idx_adj 0)) hg0 ((h_adj _ _).mpr (hg_idx_adj 1)) hg1 hfin_pair hdet
  exact lemma2_induct k u f v g
    (fun a b => h_signed _ _)
    (fun j b => h_signed _ _)
    (fun a i => h_signed _ _)
    (fun j i => h_signed _ _)
    (fun t => (h_adj _ _).mpr (hdiag_adj t))
    (fun t => (h_adj _ _).mpr (hstep_adj t))
    (fun a b hab hs => not_ne_iff.mp ((not_iff_not.mpr (h_adj _ _)).mpr (hzero_adj a b hab hs)))
    (fun j => (h_adj _ _).mpr (hv_idx_adj j))
    (fun j b hb => not_ne_iff.mp ((not_iff_not.mpr (h_adj _ _)).mpr (hv_hi_adj j b hb)))
    (fun i => (h_adj _ _).mpr (hg_idx_adj i))
    (fun i a ha => not_ne_iff.mp ((not_iff_not.mpr (h_adj _ _)).mpr (hg_lo_adj i a ha)))
    hv_indep hg_indep hf_sq hu_sq hfin_set

end SquareRestrictionAndLemma2

end RealCorankOneMonoids

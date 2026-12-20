module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Foundational Definitions for Real Corank-One Projection Monoids

This module provides the foundational definitions and basic linear-algebraic properties
for formalizing *Real corank-one projection monoids* (public r4):
- Projections (`IsProjection`), corank-one projections (`IsCorankOneProj`), and allowed
  generators (`IsAllowedGen`: corank-one projections or the identity `1`).
- Explicit rank-one projections `rankOneProj u f hfu := 1 - (f u)⁻¹ • (f.smulRight u)`,
  matching `P_{u, f} = I - u f / f(u)` in Section 3, with `rankOneProj_ker`,
  `rankOneProj_range`, and representation of any corank-one projection (`exists_rankOneProj_of_corankOne`).
- Words in application order (`evalWord [] = 1`, `evalWord (P :: w) = evalWord w * P` so
  `evalWord [P₁, P₂, ..., Pₖ] = Pₖ * ... * P₂ * P₁`, applying `P₁` first!), generated monoid
  `GenMonoid G`, linear rank `linRank M`, and minimum rank `minRank G`.
- Irreducible action (`IsIrreducibleAct`), dual action (`dualEnd`, `dualSet`), and linear
  equivalence of generated monoids (`IsEquivalentMonoid`).
- Fayers's finite models `ModelA d` (on the sum-zero hyperplane of `ℝ^{d+1}`) and `ModelB2 d`
  (on `ℝ^d`), with finiteness proofs `ModelA_finite` and `ModelB2_finite`.
- Rank-drop bounds (`linRank_mul_le`, `linRank_corankOne_mul_ge`, `evalWord_rank_lower_bound`)
  and finite-power semisimplicity at eigenvalue `1` (`semisimple_one_of_finite_powers`).

The Boolean circuit proof of Theorem 1(3) is provided by the NC² modules.
-/

set_option autoImplicit false

namespace RealCorankOneMonoids

section Projections

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A projection on `V` is an idempotent linear endomorphism (`P * P = P`, i.e., `P ∘ₗ P = P`). -/
def IsProjection (P : Module.End ℝ V) : Prop :=
  P * P = P

lemma isProjection_one : IsProjection (1 : Module.End ℝ V) := by
  simp [IsProjection]

lemma isProjection_iff_idem (P : Module.End ℝ V) :
    IsProjection P ↔ ∀ x : V, P (P x) = P x := by
  simp [IsProjection, LinearMap.ext_iff, Module.End.mul_eq_comp]

lemma IsProjection.apply_mem_range {P : Module.End ℝ V} (hP : IsProjection P) (x : V) :
    x ∈ LinearMap.range P ↔ P x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (isProjection_iff_idem P).mp hP y
  · intro hx
    exact ⟨x, hx⟩

/-- A corank-one projection is an idempotent endomorphism with one-dimensional kernel. -/
def IsCorankOneProj (P : Module.End ℝ V) : Prop :=
  IsProjection P ∧ Module.finrank ℝ (LinearMap.ker P) = 1

/-- Allowed generators in Theorem 1: corank-one projections, with identity allowed in the alphabet. -/
def IsAllowedGen (P : Module.End ℝ V) : Prop :=
  P = 1 ∨ IsCorankOneProj P

lemma isAllowedGen_one : IsAllowedGen (1 : Module.End ℝ V) :=
  Or.inl rfl

lemma IsCorankOneProj.isAllowedGen {P : Module.End ℝ V} (hP : IsCorankOneProj P) :
    IsAllowedGen P :=
  Or.inr hP

lemma IsAllowedGen.isProjection {P : Module.End ℝ V} (hP : IsAllowedGen P) : IsProjection P := by
  rcases hP with rfl | ⟨hproj, _⟩
  · exact isProjection_one
  · exact hproj

/-- `rankOneProj u f hfu` is `P_{u, f} = I - (f(u))⁻¹ u f`, the projection with kernel `ℝ u`
and image `ker f` defined when `f u ≠ 0`. -/
noncomputable def rankOneProj (u : V) (f : Module.Dual ℝ V) (_hfu : f u ≠ 0) :
    Module.End ℝ V :=
  1 - (f u)⁻¹ • f.smulRight u

@[simp]
lemma rankOneProj_apply (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) (x : V) :
    rankOneProj u f hfu x = x - (f x / f u) • u := by
  simp [rankOneProj, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    div_eq_inv_mul, mul_smul]

lemma rankOneProj_self (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) :
    rankOneProj u f hfu u = 0 := by
  simp [rankOneProj_apply, div_self hfu]

lemma rankOneProj_apply_of_ker {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    {x : V} (hx : f x = 0) : rankOneProj u f hfu x = x := by
  simp [rankOneProj_apply, hx]

lemma rankOneProj_isProjection (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) :
    IsProjection (rankOneProj u f hfu) := by
  rw [isProjection_iff_idem]
  intro x
  have hfx : f (rankOneProj u f hfu x) = 0 := by
    simp [rankOneProj_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu]
  exact rankOneProj_apply_of_ker hfu hfx

lemma rankOneProj_ker (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) :
    LinearMap.ker (rankOneProj u f hfu) = Submodule.span ℝ {u} := by
  ext x
  simp only [LinearMap.mem_ker, rankOneProj_apply, sub_eq_zero, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨f x / f u, hx.symm⟩
  · rintro ⟨c, rfl⟩
    simp [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hfu]

lemma rankOneProj_range (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) :
    LinearMap.range (rankOneProj u f hfu) = LinearMap.ker f := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    simp [rankOneProj_apply, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu]
  · intro hx
    exact ⟨x, rankOneProj_apply_of_ker hfu hx⟩

lemma rankOneProj_isCorankOneProj (u : V) (f : Module.Dual ℝ V) (hfu : f u ≠ 0) :
    IsCorankOneProj (rankOneProj u f hfu) := by
  refine ⟨rankOneProj_isProjection u f hfu, ?_⟩
  rw [rankOneProj_ker]
  have hu : u ≠ 0 := fun h => hfu (by simp [h])
  exact finrank_span_singleton hu

lemma rankOneProj_smul_left {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (hc' : f (c • u) ≠ 0 := by simp [map_smul, hc, hfu]) :
    rankOneProj (c • u) f hc' = rankOneProj u f hfu := by
  ext x
  simp only [rankOneProj_apply, map_smul, smul_eq_mul, smul_smul]
  congr 2
  field_simp [hc, hfu]

lemma rankOneProj_smul_right {u : V} {f : Module.Dual ℝ V} (hfu : f u ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (hc' : (c • f) u ≠ 0 := by simp [hc, hfu]) :
    rankOneProj u (c • f) hc' = rankOneProj u f hfu := by
  ext x
  simp [rankOneProj_apply]
  field_simp [hc, hfu]

/-- Every corank-one projection has the form `rankOneProj u f hfu`, with `1 - P = f.smulRight u`
once normalized so `f u = 1`. -/
lemma exists_rankOneProj_of_corankOne {P : Module.End ℝ V} (hP : IsCorankOneProj P) :
    ∃ (u : V) (f : Module.Dual ℝ V) (hfu : f u = 1),
      (∀ hne : f u ≠ 0, P = rankOneProj u f hne) ∧ 1 - P = f.smulRight u := by
  rcases hP with ⟨hproj, hdim⟩
  rw [finrank_eq_one_iff'] at hdim
  rcases hdim with ⟨⟨u, hu_ker⟩, hu_ne, hspan⟩
  have hu0 : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hPu : P u = 0 := LinearMap.mem_ker.mp hu_ker
  have hmem : ∀ x : V, (1 - P) x ∈ LinearMap.ker P := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      (isProjection_iff_idem P).mp hproj x, sub_self]
  have hex : ∀ x : V, ∃ c : ℝ, c • u = (1 - P) x := by
    intro x
    rcases hspan ⟨(1 - P) x, hmem x⟩ with ⟨c, hc⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  let f : Module.Dual ℝ V :=
    { toFun := fun x => Classical.choose (hex x)
      map_add' := fun x y => by
        apply smul_left_injective ℝ hu0
        dsimp only
        rw [add_smul, Classical.choose_spec (hex (x + y)), Classical.choose_spec (hex x),
          Classical.choose_spec (hex y), map_add]
      map_smul' := fun a x => by
        apply smul_left_injective ℝ hu0
        dsimp only
        rw [RingHom.id_apply, smul_eq_mul, mul_smul, Classical.choose_spec (hex (a • x)),
          Classical.choose_spec (hex x), map_smul] }
  have hf_spec : ∀ x : V, f x • u = (1 - P) x := fun x => Classical.choose_spec (hex x)
  have hfu : f u = 1 := by
    apply smul_left_injective ℝ hu0
    dsimp only
    rw [hf_spec u, LinearMap.sub_apply, Module.End.one_apply, hPu, sub_zero, one_smul]
  have hsub : 1 - P = f.smulRight u := by
    ext x
    rw [LinearMap.smulRight_apply, hf_spec x]
  refine ⟨u, f, hfu, ?_, hsub⟩
  intro hne
  rw [rankOneProj, hfu, inv_one, one_smul, ← hsub, sub_sub_cancel]

end Projections

section WordsAndMonoid

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluate a list of endomorphisms in **application order**: `evalWord [] = 1`, and
`evalWord (P :: w) = evalWord w * P` (so `[P₁, P₂, ..., Pₖ]` evaluates to `Pₖ * ... * P₁`,
applying `P₁` first and `Pₖ` last). -/
def evalWord : List (Module.End ℝ V) → Module.End ℝ V
  | [] => 1
  | P :: w => evalWord w * P

@[simp]
lemma evalWord_nil : evalWord ([] : List (Module.End ℝ V)) = 1 := rfl

@[simp]
lemma evalWord_cons (P : Module.End ℝ V) (w : List (Module.End ℝ V)) :
    evalWord (P :: w) = evalWord w * P := rfl

@[simp]
lemma evalWord_singleton (P : Module.End ℝ V) : evalWord [P] = P := by
  simp [evalWord]

lemma evalWord_append (w₁ w₂ : List (Module.End ℝ V)) :
    evalWord (w₁ ++ w₂) = evalWord w₂ * evalWord w₁ := by
  induction w₁ with
  | nil => simp
  | cons P w₁ ih => simp [ih, mul_assoc]

lemma evalWord_concat (w : List (Module.End ℝ V)) (P : Module.End ℝ V) :
    evalWord (w ++ [P]) = P * evalWord w := by
  simp [evalWord_append]

/-- The monoid generated by a set `G` of endomorphisms of `V`. -/
def GenMonoid (G : Set (Module.End ℝ V)) : Submonoid (Module.End ℝ V) :=
  Submonoid.closure G

lemma evalWord_mem_genMonoid {G : Set (Module.End ℝ V)} {w : List (Module.End ℝ V)}
    (hw : ∀ P ∈ w, P ∈ G) : evalWord w ∈ GenMonoid G := by
  induction w with
  | nil => exact (GenMonoid G).one_mem
  | cons P w ih =>
    simp only [evalWord_cons]
    exact (GenMonoid G).mul_mem (ih fun Q hQ => hw Q (List.mem_cons_of_mem P hQ))
      (Submonoid.subset_closure (hw P List.mem_cons_self))

lemma exists_word_of_mem_genMonoid {G : Set (Module.End ℝ V)} {M : Module.End ℝ V}
    (hM : M ∈ GenMonoid G) : ∃ w : List (Module.End ℝ V), (∀ P ∈ w, P ∈ G) ∧ evalWord w = M := by
  induction hM using Submonoid.closure_induction with
  | mem x hx => exact ⟨[x], fun Q hQ => by simp_all, evalWord_singleton x⟩
  | one => exact ⟨[], fun _ h => by simp at h, evalWord_nil⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨wx, hwx, rfl⟩
    rcases ihy with ⟨wy, hwy, rfl⟩
    exact ⟨wy ++ wx, fun Q hQ => by
      rcases List.mem_append.mp hQ with h | h
      · exact hwy Q h
      · exact hwx Q h,
      evalWord_append wy wx⟩

/-- Linear rank `finrank ℝ (range M)` of an endomorphism `M : Module.End ℝ V`. -/
noncomputable def linRank (M : Module.End ℝ V) : ℕ :=
  Module.finrank ℝ (LinearMap.range M)

lemma linRank_one [FiniteDimensional ℝ V] :
    linRank (1 : Module.End ℝ V) = Module.finrank ℝ V := by
  rw [linRank, Module.End.one_eq_id, LinearMap.range_id, finrank_top]

lemma linRank_le_dim [FiniteDimensional ℝ V] (M : Module.End ℝ V) :
    linRank M ≤ Module.finrank ℝ V :=
  Submodule.finrank_le _

/-- Minimum rank `min_{M ∈ GenMonoid G} rank M` over the monoid generated by `G`.
Well-defined because `1 ∈ GenMonoid G` makes the set of ranks nonempty. -/
noncomputable def minRank [FiniteDimensional ℝ V] (G : Set (Module.End ℝ V)) : ℕ :=
  sInf {r : ℕ | ∃ M ∈ GenMonoid G, linRank M = r}

lemma minRank_le [FiniteDimensional ℝ V] {G : Set (Module.End ℝ V)} {M : Module.End ℝ V}
    (hM : M ∈ GenMonoid G) : minRank G ≤ linRank M :=
  Nat.sInf_le ⟨M, hM, rfl⟩

lemma exists_mem_genMonoid_linRank_eq_minRank [FiniteDimensional ℝ V]
    (G : Set (Module.End ℝ V)) :
    ∃ M ∈ GenMonoid G, linRank M = minRank G := by
  have hne : {r : ℕ | ∃ M ∈ GenMonoid G, linRank M = r}.Nonempty :=
    ⟨linRank 1, 1, (GenMonoid G).one_mem, rfl⟩
  exact Nat.sInf_mem hne

lemma minRank_le_dim [FiniteDimensional ℝ V] (G : Set (Module.End ℝ V)) :
    minRank G ≤ Module.finrank ℝ V :=
  (minRank_le (GenMonoid G).one_mem).trans_eq linRank_one

/-- `IsIrreducibleAct G`: `V` is nontrivial (`dim V ≥ 1`) and has no proper nontrivial
`G`-invariant subspaces. (Matches Section 2–3: the identity-only action on `ℝ¹` is irreducible.) -/
def IsIrreducibleAct (G : Set (Module.End ℝ V)) : Prop :=
  Nontrivial V ∧
    ∀ U : Submodule ℝ V, (∀ P ∈ G, Submodule.map P U ≤ U) → U = ⊥ ∨ U = ⊤

lemma isIrreducibleAct_genMonoid_iff (G : Set (Module.End ℝ V)) :
    IsIrreducibleAct (GenMonoid G : Set (Module.End ℝ V)) ↔ IsIrreducibleAct G := by
  constructor
  · rintro ⟨hnt, hU⟩
    refine ⟨hnt, fun U hinv => hU U fun M hM => ?_⟩
    change M ∈ GenMonoid G at hM
    induction hM using Submonoid.closure_induction with
    | mem P hP => exact hinv P hP
    | one =>
      rw [Module.End.one_eq_id, Submodule.map_id]
    | mul A B _ _ ihA ihB =>
      rw [Module.End.mul_eq_comp, Submodule.map_comp]
      exact (Submodule.map_mono ihB).trans ihA
  · rintro ⟨hnt, hU⟩
    refine ⟨hnt, fun U hinv => hU U fun P hP => ?_⟩
    exact hinv P (Submonoid.subset_closure hP)

lemma isIrreducibleAct_dim_one [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 1)
    (G : Set (Module.End ℝ V)) : IsIrreducibleAct G := by
  have hnt : Nontrivial V := (Module.finrank_pos_iff (R := ℝ) (M := V)).mp (by omega)
  refine ⟨hnt, fun U _ => ?_⟩
  have hle : Module.finrank ℝ U ≤ 1 := hdim ▸ Submodule.finrank_le U
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm))

end WordsAndMonoid

section RankBounds

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma linRank_mul_le_left (A B : Module.End ℝ V) : linRank (A * B) ≤ linRank A := by
  unfold linRank
  apply Submodule.finrank_mono
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  exact LinearMap.map_le_range

lemma linRank_mul_le_right (A B : Module.End ℝ V) : linRank (A * B) ≤ linRank B := by
  unfold linRank
  rw [Module.End.mul_eq_comp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

/-- Multiplying by a corank-one projection lowers rank by at most `1`:
`linRank M - 1 ≤ linRank (P * M)` (equivalently `linRank M ≤ linRank (P * M) + 1`). -/
lemma linRank_le_corankOne_mul_add_one {P : Module.End ℝ V} (hP : IsCorankOneProj P)
    (M : Module.End ℝ V) : linRank M ≤ linRank (P * M) + 1 := by
  let Q : LinearMap.range M →ₗ[ℝ] V := P.comp (LinearMap.range M).subtype
  have hrange : LinearMap.range Q = LinearMap.range (P * M) := by
    simp [Q, Module.End.mul_eq_comp, LinearMap.range_comp, Submodule.range_subtype]
  let inc : LinearMap.ker Q →ₗ[ℝ] LinearMap.ker P :=
    { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinc_inj : Function.Injective inc := by
    intro x y hxy
    ext1; ext1
    exact congrArg (fun z : LinearMap.ker P => (z : V)) hxy
  have hker_le : Module.finrank ℝ (LinearMap.ker Q) ≤ Module.finrank ℝ (LinearMap.ker P) :=
    inc.finrank_le_finrank_of_injective hinc_inj
  have hrn := LinearMap.finrank_range_add_finrank_ker Q
  rw [hrange] at hrn
  have hdim_ker : Module.finrank ℝ (LinearMap.ker P) = 1 := hP.2
  unfold linRank
  omega

lemma linRank_le_allowed_mul_add_one {P : Module.End ℝ V} (hP : IsAllowedGen P)
    (M : Module.End ℝ V) : linRank M ≤ linRank (P * M) + 1 := by
  rcases hP with rfl | hP'
  · rw [one_mul]
    exact Nat.le_succ _
  · exact linRank_le_corankOne_mul_add_one hP' M

/-- Multiplication on the right by a corank-one projection also lowers rank by at most `1`. -/
lemma linRank_le_mul_corankOne_add_one {P : Module.End ℝ V} (hP : IsCorankOneProj P)
    (M : Module.End ℝ V) : linRank M ≤ linRank (M * P) + 1 := by
  let R : LinearMap.range P →ₗ[ℝ] V := M.comp (LinearMap.range P).subtype
  have hrange : LinearMap.range R = LinearMap.range (M * P) := by
    simp [R, Module.End.mul_eq_comp, LinearMap.range_comp, Submodule.range_subtype]
  let inc : LinearMap.ker R →ₗ[ℝ] LinearMap.ker M :=
    { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinc_inj : Function.Injective inc := by
    intro x y hxy
    ext1; ext1
    exact congrArg (fun z : LinearMap.ker M => (z : V)) hxy
  have hker_le : Module.finrank ℝ (LinearMap.ker R) ≤ Module.finrank ℝ (LinearMap.ker M) :=
    inc.finrank_le_finrank_of_injective hinc_inj
  have hrnR := LinearMap.finrank_range_add_finrank_ker R
  rw [hrange] at hrnR
  have hrnP := LinearMap.finrank_range_add_finrank_ker P
  have hrnM := LinearMap.finrank_range_add_finrank_ker M
  have hdim_ker : Module.finrank ℝ (LinearMap.ker P) = 1 := hP.2
  unfold linRank
  omega

/-- Lower bound for word length (Section 2): reaching rank `linRank (evalWord w)` in dimension `d`
from allowed generators requires at least `d - linRank (evalWord w)` letters. -/
lemma evalWord_rank_lower_bound {w : List (Module.End ℝ V)} (hw : ∀ P ∈ w, IsAllowedGen P) :
    Module.finrank ℝ V ≤ linRank (evalWord w) + w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [linRank_one]
  | append_singleton w P ih =>
    have hw' : ∀ Q ∈ w, IsAllowedGen Q := fun Q hQ => hw Q (List.mem_append_left [P] hQ)
    have hP : IsAllowedGen P := hw P (by simp)
    rw [evalWord_concat, List.length_append, List.length_singleton]
    have hstep := linRank_le_allowed_mul_add_one hP (evalWord w)
    linarith [ih hw']

lemma minRank_word_length_lower_bound {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P) {w : List (Module.End ℝ V)}
    (hw : ∀ P ∈ w, P ∈ G) (hmin : linRank (evalWord w) = minRank G) :
    Module.finrank ℝ V - minRank G ≤ w.length := by
  have h1 := evalWord_rank_lower_bound (fun P hP => hG P (hw P hP))
  omega

/-- Finite-power semisimplicity at eigenvalue `1` (used in Lemma 2): if `{X ^ n | n : ℕ}` is
finite, then `ker (X - 1) ⊓ range (X - 1) = ⊥` (i.e., `1` has no Jordan block of size `≥ 2`). -/
lemma semisimple_one_of_finite_powers (X : Module.End ℝ V)
    (hfin : Set.Finite {Y : Module.End ℝ V | ∃ n : ℕ, X ^ n = Y}) :
    LinearMap.ker (X - 1) ⊓ LinearMap.range (X - 1) = ⊥ := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => X ^ n) := by
    intro hinj
    have hinf : Set.Infinite {Y : Module.End ℝ V | ∃ n : ℕ, X ^ n = Y} := by
      have hrange : {Y : Module.End ℝ V | ∃ n : ℕ, X ^ n = Y} = Set.range (fun n : ℕ => X ^ n) := rfl
      rw [hrange]
      exact Set.infinite_range_of_injective hinj
    exact hinf hfin
  rw [Function.not_injective_iff] at hnotinj
  rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℕ, 0 < b ∧ j = i + b := ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.add_sub_cancel' hij.le).symm⟩
  rw [eq_bot_iff]
  rintro v ⟨hv_ker, w, rfl⟩
  rw [Submodule.mem_bot]
  have hXv : X ((X - 1) w) = (X - 1) w := by
    have h0 : (X - 1) ((X - 1) w) = 0 := LinearMap.mem_ker.mp hv_ker
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
    exact h0
  have hpow : ∀ n : ℕ, (X ^ n) w = w + (n : ℝ) • (X - 1) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hXv]
      have hXw : X w = w + (X - 1) w := by
        rw [LinearMap.sub_apply, Module.End.one_apply]
        abel
      rw [hXw, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  have h1 := congrArg (fun f : Module.End ℝ V => f w) hij_eq
  rw [hpow i, hpow (i + b)] at h1
  have h2 : (i : ℝ) • (X - 1) w = ((i + b : ℕ) : ℝ) • (X - 1) w := add_left_cancel h1
  have h3 : ((b : ℝ)) • (X - 1) w = 0 := by
    rw [Nat.cast_add, add_smul] at h2
    exact (add_eq_left.mp h2.symm)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  exact (smul_eq_zero.mp h3).resolve_left hb0

lemma eq_zero_or_pm_one_of_finite_powers {c : ℝ}
    (hfin : Set.Finite {r : ℝ | ∃ n : ℕ, c ^ n = r}) :
    c = 0 ∨ c = 1 ∨ c = -1 := by
  have hnotinj : ¬ Function.Injective (fun n : ℕ => c ^ n) := by
    intro hinj
    have hinf : Set.Infinite {r : ℝ | ∃ n : ℕ, c ^ n = r} := by
      have hrange : {r : ℝ | ∃ n : ℕ, c ^ n = r} = Set.range (fun n : ℕ => c ^ n) := rfl
      rw [hrange]
      exact Set.infinite_range_of_injective hinj
    exact hinf hfin
  rw [Function.not_injective_iff] at hnotinj
  rcases hnotinj with ⟨i, j, hij_eq, hij_ne⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have hcb : c ^ (j - i) = 1 := by
    have hpow : c ^ i * c ^ (j - i) = c ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, hij_eq]
    exact mul_left_cancel₀ (pow_ne_zero i hc) hpow
  have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
  have habs : |c| ^ (j - i) = 1 := by
    rw [← abs_pow, hcb, abs_one]
  have habs_eq : |c| = 1 := by
    rcases lt_trichotomy |c| 1 with hlt | heq | hgt
    · have : |c| ^ (j - i) < 1 := pow_lt_one₀ (abs_nonneg c) hlt hpos.ne'
      linarith
    · exact heq
    · have : 1 < |c| ^ (j - i) := one_lt_pow₀ hgt hpos.ne'
      linarith
  exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs_eq

end RankBounds

section DualAction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The dual endomorphism `M*` on `Module.Dual ℝ V`, given by `Module.Dual.transpose`. -/
def dualEnd (M : Module.End ℝ V) : Module.End ℝ (Module.Dual ℝ V) :=
  Module.Dual.transpose M

@[simp]
lemma dualEnd_apply (M : Module.End ℝ V) (f : Module.Dual ℝ V) (x : V) :
    dualEnd M f x = f (M x) := rfl

@[simp]
lemma dualEnd_one : dualEnd (1 : Module.End ℝ V) = 1 := by
  ext f x
  simp

lemma dualEnd_mul (A B : Module.End ℝ V) :
    dualEnd (A * B) = dualEnd B * dualEnd A := by
  ext f x
  simp [Module.End.mul_eq_comp]

lemma dualEnd_evalWord (w : List (Module.End ℝ V)) :
    dualEnd (evalWord w) = evalWord (w.reverse.map dualEnd) := by
  induction w with
  | nil => simp
  | cons P w ih =>
    simp [evalWord_cons, dualEnd_mul, evalWord_append, ih]

/-- The dual generating set `G* = {P* | P ∈ G}` acting on `Module.Dual ℝ V`. -/
def dualSet (G : Set (Module.End ℝ V)) : Set (Module.End ℝ (Module.Dual ℝ V)) :=
  dualEnd '' G

lemma dualEnd_injective : Function.Injective (dualEnd (V := V)) := by
  intro A B hAB
  ext x
  apply Module.eval_apply_injective ℝ
  ext f
  simpa [dualEnd_apply] using congrArg (fun g => g f x) hAB

lemma mem_genMonoid_dualSet_iff {G : Set (Module.End ℝ V)} {M : Module.End ℝ V} :
    dualEnd M ∈ GenMonoid (dualSet G) ↔ M ∈ GenMonoid G := by
  constructor
  · intro hM
    obtain ⟨w', hw', heval⟩ := exists_word_of_mem_genMonoid hM
    have hlift : ∃ w : List (Module.End ℝ V), (∀ P ∈ w, P ∈ G) ∧ w.map dualEnd = w' := by
      clear heval
      induction w' with
      | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
      | cons Q w' ih =>
        have hQ : Q ∈ dualSet G := hw' Q List.mem_cons_self
        obtain ⟨P, hPG, rfl⟩ := hQ
        obtain ⟨w, hw, hwmap⟩ := ih (fun R hR => hw' R (List.mem_cons_of_mem _ hR))
        exact ⟨P :: w, fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact hPG
          · exact hw R hR',
          by simp [hwmap]⟩
    obtain ⟨w, hwG, rfl⟩ := hlift
    have hev : dualEnd (evalWord w.reverse) = dualEnd M := by
      rw [dualEnd_evalWord, List.reverse_reverse, heval]
    rw [← dualEnd_injective hev]
    exact evalWord_mem_genMonoid fun P hP => hwG P (List.mem_reverse.mp hP)
  · intro hM
    obtain ⟨w, hwG, rfl⟩ := exists_word_of_mem_genMonoid hM
    rw [dualEnd_evalWord]
    apply evalWord_mem_genMonoid
    intro Q hQ
    rw [List.mem_map] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    exact ⟨P, hwG P (List.mem_reverse.mp hP), rfl⟩

lemma dualEnd_isCorankOneProj [FiniteDimensional ℝ V] {P : Module.End ℝ V}
    (hP : IsCorankOneProj P) : IsCorankOneProj (dualEnd P) := by
  obtain ⟨u, f, hfu, hPeq, _⟩ := exists_rankOneProj_of_corankOne hP
  have hne : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
  have hP' : P = rankOneProj u f hne := hPeq hne
  have hev : (Module.Dual.eval ℝ V u) f ≠ 0 := by
    simpa [Module.Dual.eval_apply] using hne
  have hdual : dualEnd P = rankOneProj f (Module.Dual.eval ℝ V u) hev := by
    ext g x
    simp only [dualEnd_apply, hP', rankOneProj_apply, map_sub, map_smul, smul_eq_mul,
      Module.Dual.eval_apply, LinearMap.sub_apply, LinearMap.smul_apply, hfu, div_one]
    ring
  rw [hdual]
  exact rankOneProj_isCorankOneProj f (Module.Dual.eval ℝ V u) hev

lemma dualEnd_isAllowedGen [FiniteDimensional ℝ V] {P : Module.End ℝ V}
    (hP : IsAllowedGen P) : IsAllowedGen (dualEnd P) := by
  rcases hP with rfl | hP'
  · simp [isAllowedGen_one]
  · exact (dualEnd_isCorankOneProj hP').isAllowedGen

lemma linRank_dualEnd [FiniteDimensional ℝ V] (M : Module.End ℝ V) :
    linRank (dualEnd M) = linRank M := by
  exact LinearMap.finrank_range_dualMap_eq_finrank_range M

lemma isIrreducibleAct_dualSet_iff [FiniteDimensional ℝ V] (G : Set (Module.End ℝ V)) :
    IsIrreducibleAct (dualSet G) ↔ IsIrreducibleAct G := by
  constructor
  · rintro ⟨hnt, hW⟩
    refine ⟨(Module.nontrivial_dual_iff ℝ).mp hnt, fun U hinv => ?_⟩
    have hW_inv : ∀ Q ∈ dualSet G, Submodule.map Q U.dualAnnihilator ≤ U.dualAnnihilator := by
      rintro Q ⟨P, hP, rfl⟩
      rw [Submodule.map_le_iff_le_comap]
      intro f hf
      rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
      intro u hu
      rw [Submodule.mem_dualAnnihilator] at hf
      exact hf (P u) (hinv P hP (Submodule.mem_map_of_mem hu))
    rcases hW U.dualAnnihilator hW_inv with hbot | htop
    · right
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), hbot,
        Submodule.dualCoannihilator_bot]
    · left
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := U), htop,
        Submodule.dualCoannihilator_top]
  · rintro ⟨hnt, hU⟩
    refine ⟨(Module.nontrivial_dual_iff ℝ).mpr hnt, fun W hinv => ?_⟩
    have hU_inv : ∀ P ∈ G, Submodule.map P W.dualCoannihilator ≤ W.dualCoannihilator := by
      intro P hP
      rw [Submodule.map_le_iff_le_comap]
      intro u hu
      rw [Submodule.mem_comap, Submodule.mem_dualCoannihilator]
      intro f hf
      rw [Submodule.mem_dualCoannihilator] at hu
      exact hu (dualEnd P f) (hinv (dualEnd P) ⟨P, hP, rfl⟩ (Submodule.mem_map_of_mem hf))
    rcases hU W.dualCoannihilator hU_inv with hbot | htop
    · right
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hbot,
        Submodule.dualAnnihilator_bot]
    · left
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), htop,
        Submodule.dualAnnihilator_top]

lemma minRank_dualSet [FiniteDimensional ℝ V] (G : Set (Module.End ℝ V)) :
    minRank (dualSet G) = minRank G := by
  unfold minRank
  congr 1
  ext r
  constructor
  · rintro ⟨N, hN, rfl⟩
    obtain ⟨w', hw', heval⟩ := exists_word_of_mem_genMonoid hN
    have hlift : ∃ w : List (Module.End ℝ V), (∀ P ∈ w, P ∈ G) ∧ w.map dualEnd = w' := by
      clear heval hN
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
    obtain ⟨w, hwG, rfl⟩ := hlift
    refine ⟨evalWord w.reverse, evalWord_mem_genMonoid fun P hP => hwG P (List.mem_reverse.mp hP), ?_⟩
    rw [← heval, ← linRank_dualEnd, dualEnd_evalWord, List.reverse_reverse]
  · rintro ⟨M, hM, rfl⟩
    exact ⟨dualEnd M, mem_genMonoid_dualSet_iff.mpr hM, linRank_dualEnd M⟩

end DualAction

section EquivalenceAndModels

/-- Two sets of endomorphisms `G₁` on `V₁` and `G₂` on `V₂` generate equivalent monoids
(meaning `GenMonoid G₁` is conjugate to a submonoid—or the exact monoid—via a linear isomorphism
`e : V₁ ≃ₗ[ℝ] V₂`). -/
def IsEquivalentMonoid {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (G₁ : Set (Module.End ℝ V₁)) (G₂ : Set (Module.End ℝ V₂)) : Prop :=
  ∃ e : V₁ ≃ₗ[ℝ] V₂,
    (e.conjRingEquiv '' (GenMonoid G₁ : Set (Module.End ℝ V₁))) =
      (GenMonoid G₂ : Set (Module.End ℝ V₂))

/-- `G` is equivalent to a submonoid of `H` via a linear equivalence `e : V₁ ≃ₗ[ℝ] V₂`. -/
def IsSubmonoidEquivalent {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (G : Set (Module.End ℝ V₁)) (H : Set (Module.End ℝ V₂)) : Prop :=
  ∃ e : V₁ ≃ₗ[ℝ] V₂,
    (e.conjRingEquiv '' (GenMonoid G : Set (Module.End ℝ V₁))) ⊆
      (GenMonoid H : Set (Module.End ℝ V₂))

/-- The sum-zero hyperplane in `ℝ^{d+1}` (Section 2, definition of `𝒜_d`). -/
def SumZero (d : ℕ) : Submodule ℝ (Fin (d + 1) → ℝ) where
  carrier := {x | ∑ i : Fin (d + 1), x i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i : Fin (d + 1), (x i + y i) = 0
    change ∑ i : Fin (d + 1), x i = 0 at hx
    change ∑ i : Fin (d + 1), y i = 0 at hy
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    change ∑ i : Fin (d + 1), c * x i = 0
    change ∑ i : Fin (d + 1), x i = 0 at hx
    rw [← Finset.mul_sum, hx, mul_zero]

lemma finrank_sumZero (d : ℕ) : Module.finrank ℝ (SumZero d) = d := by
  let sumFunc : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i : Fin (d + 1), x i
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hker : SumZero d = LinearMap.ker sumFunc := by
    ext x
    rfl
  have hsurj : Function.Surjective sumFunc := by
    intro c
    refine ⟨Pi.single 0 c, ?_⟩
    simp [sumFunc]
  have hrn := LinearMap.finrank_range_add_finrank_ker sumFunc
  have hrange : Module.finrank ℝ (LinearMap.range sumFunc) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hdim : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by
    simp
  rw [← hker, hrange, hdim] at hrn
  omega

/-- Coordinate transfer map on `ℝ^{d+1}` sending `e_i ↦ e_j` and fixing `e_k` (`k ≠ i`).
In coordinates: `(coordTransfer d i j x) k = if k = i then 0 else if k = j then x j + x i else x k`. -/
noncomputable def coordTransferAmb (d : ℕ) (i j : Fin (d + 1)) :
    Module.End ℝ (Fin (d + 1) → ℝ) :=
  let u : Fin (d + 1) → ℝ := Pi.single i 1 - Pi.single j 1
  let f : Module.Dual ℝ (Fin (d + 1) → ℝ) := LinearMap.proj i
  1 - f.smulRight u

lemma coordTransferAmb_preserves_sumZero (d : ℕ) (i j : Fin (d + 1)) :
    ∀ x ∈ SumZero d, coordTransferAmb d i j x ∈ SumZero d := by
  intro x hx
  change ∑ k : Fin (d + 1), coordTransferAmb d i j x k = 0
  change ∑ k : Fin (d + 1), x k = 0 at hx
  simp only [coordTransferAmb, LinearMap.sub_apply, Module.End.one_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, hx, zero_sub, neg_eq_zero, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  simp

/-- Restricted generator of Fayers's model `𝒜_d` on `SumZero d` for `i ≠ j`. -/
noncomputable def modelAGen (d : ℕ) (i j : Fin (d + 1)) (_hij : i ≠ j) :
    Module.End ℝ (SumZero d) :=
  (coordTransferAmb d i j).restrict (coordTransferAmb_preserves_sumZero d i j)

/-- Fayers's model `𝒜_d` generating set on the sum-zero hyperplane of `ℝ^{d+1}` (Section 2). -/
def ModelA (d : ℕ) : Set (Module.End ℝ (SumZero d)) :=
  {P | ∃ (i j : Fin (d + 1)) (hij : i ≠ j), P = modelAGen d i j hij}

lemma modelAGen_isCorankOneProj (d : ℕ) (i j : Fin (d + 1)) (hij : i ≠ j) :
    IsCorankOneProj (modelAGen d i j hij) := by
  let u : SumZero d := ⟨Pi.single (M := fun _ => ℝ) i 1 - Pi.single (M := fun _ => ℝ) j 1, by
    change ∑ k : Fin (d + 1), (Pi.single (M := fun _ => ℝ) i 1 - Pi.single (M := fun _ => ℝ) j 1) k = 0
    simp [Finset.sum_sub_distrib]⟩
  let f : Module.Dual ℝ (SumZero d) := (LinearMap.proj i).comp (SumZero d).subtype
  have hfu : f u = 1 := by
    simp [f, u, hij.symm]
  have hne : f u ≠ 0 := by rw [hfu]; exact one_ne_zero
  have heq : modelAGen d i j hij = rankOneProj u f hne := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext k
    simp [modelAGen, coordTransferAmb, rankOneProj_apply, hfu, f, u]
  rw [heq]
  exact rankOneProj_isCorankOneProj u f hne

lemma ModelA_finite (d : ℕ) : Set.Finite (GenMonoid (ModelA d) : Set (Module.End ℝ (SumZero d))) := by
  let evalA (φ : Fin (d + 1) → Fin (d + 1)) (x : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
    fun r => ∑ k : Fin (d + 1), if φ k = r then x k else 0
  let F : Set (Module.End ℝ (SumZero d)) :=
    {P | ∃ φ : Fin (d + 1) → Fin (d + 1), ∀ x : SumZero d, (P x : Fin (d + 1) → ℝ) = evalA φ x.1}
  have heval_id : ∀ (y : Fin (d + 1) → ℝ), evalA id y = y := by
    intro y
    ext r
    simp [evalA]
  have hgen_sub : ModelA d ⊆ F := by
    rintro P ⟨i, j, hij, rfl⟩
    refine ⟨fun k => if k = i then j else k, fun x => ?_⟩
    ext r
    change coordTransferAmb d i j x.1 r =
      ∑ k : Fin (d + 1), if (if k = i then j else k) = r then x.1 k else 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (∑ k ∈ Finset.univ.erase i, if (if k = i then j else k) = r then x.1 k else 0) =
        ∑ k ∈ Finset.univ.erase i, if k = r then x.1 k else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [hrest]
    simp only [coordTransferAmb, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ↓reduceIte]
    by_cases hri : r = i
    · subst hri
      have hzero : (∑ k ∈ Finset.univ.erase r, if k = r then x.1 k else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => if_neg (Finset.ne_of_mem_erase hk)
      rw [hzero, if_neg hij, if_neg hij.symm]
      simp
    · have hsum_r : (∑ k ∈ Finset.univ.erase i, if k = r then x.1 k else 0) = x.1 r := by
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_erase, hri]
      rw [hsum_r]
      by_cases hrj : r = j
      · subst hrj
        simp [hri, add_comm]
      · simp [hri, hrj, Ne.symm hrj]
  have hone : (1 : Module.End ℝ (SumZero d)) ∈ F := by
    refine ⟨id, fun x => ?_⟩
    exact (heval_id x.1).symm
  have hmul : ∀ {P Q : Module.End ℝ (SumZero d)}, P ∈ F → Q ∈ F → P * Q ∈ F := by
    rintro P Q ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    refine ⟨φ ∘ ψ, fun x => ?_⟩
    rw [Module.End.mul_apply, hφ (Q x), hψ x]
    ext r
    dsimp only [evalA, Function.comp_apply]
    have h1 : (∑ m : Fin (d + 1), if φ m = r then ∑ k : Fin (d + 1), (if ψ k = m then x.1 k else 0) else 0) =
        ∑ m : Fin (d + 1), ∑ k : Fin (d + 1), if φ m = r then (if ψ k = m then x.1 k else 0) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : (∑ m : Fin (d + 1), if φ m = r then if ψ k = m then x.1 k else 0 else 0) =
        ∑ m : Fin (d + 1), if m = ψ k then (if φ m = r then x.1 k else 0) else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m = ψ k <;> by_cases hφm : φ m = r <;> simp [hm, eq_comm, hφm]
    rw [h2, Finset.sum_ite_eq']
    simp
  have hsub : (GenMonoid (ModelA d) : Set (Module.End ℝ (SumZero d))) ⊆ F := by
    intro P hP
    induction hP using Submonoid.closure_induction with
    | mem Q hQ => exact hgen_sub hQ
    | one => exact hone
    | mul A B _ _ ihA ihB => exact hmul ihA ihB
  have hF_fin : F.Finite := by
    let f : F → (Fin (d + 1) → Fin (d + 1)) := fun P => Classical.choose P.2
    have hinj : Function.Injective f := by
      intro P Q hPQ
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      ext m
      have h1 := congrArg (fun v : Fin (d + 1) → ℝ => v m) (Classical.choose_spec P.2 x)
      have h2 := congrArg (fun v : Fin (d + 1) → ℝ => v m) (Classical.choose_spec Q.2 x)
      rw [h1, h2]
      change evalA (f P) x.1 m = evalA (f Q) x.1 m
      rw [hPQ]
    have : Finite F := Finite.of_injective f hinj
    exact Set.toFinite F
  exact hF_fin.subset hsub

/-- Signed generator of Fayers's model `ℬ_d^2` on `ℝ^d` (Section 2):
- `none`: deletion sending `e_i ↦ 0` and fixing `e_k` (`k ≠ i`),
- `some (j, s)` (`j ≠ i`, `s ∈ {1, -1}`): signed transfer sending `e_i ↦ s • e_j` and fixing others. -/
noncomputable def modelB2Deletion (d : ℕ) (i : Fin d) : Module.End ℝ (Fin d → ℝ) :=
  1 - (LinearMap.proj i).smulRight (Pi.single i 1)

noncomputable def modelB2Transfer (d : ℕ) (i j : Fin d) (_hij : i ≠ j) (z : ℤ) :
    Module.End ℝ (Fin d → ℝ) :=
  1 - (LinearMap.proj i).smulRight (Pi.single i 1 - (z : ℝ) • Pi.single j 1)

/-- Fayers's model `ℬ_d^2` generating set on `ℝ^d` (Section 2). -/
def ModelB2 (d : ℕ) : Set (Module.End ℝ (Fin d → ℝ)) :=
  {P | (∃ i : Fin d, P = modelB2Deletion d i) ∨
       (∃ (i j : Fin d) (hij : i ≠ j) (z : ℤ), (z = 1 ∨ z = -1) ∧
          P = modelB2Transfer d i j hij z)}

lemma modelB2Deletion_isCorankOneProj (d : ℕ) (i : Fin d) :
    IsCorankOneProj (modelB2Deletion d i) := by
  have hfu : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (Pi.single i 1) = 1 := by simp
  have hne : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) (Pi.single i 1) ≠ 0 := by
    rw [hfu]; exact one_ne_zero
  have heq : modelB2Deletion d i = rankOneProj (Pi.single i 1) (LinearMap.proj i) hne := by
    ext x k
    simp [modelB2Deletion, rankOneProj_apply, hfu]
  rw [heq]
  exact rankOneProj_isCorankOneProj _ _ hne

lemma modelB2Transfer_isCorankOneProj (d : ℕ) (i j : Fin d) (hij : i ≠ j) (z : ℤ) :
    IsCorankOneProj (modelB2Transfer d i j hij z) := by
  let u : Fin d → ℝ := Pi.single i 1 - (z : ℝ) • Pi.single j 1
  have hfu : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) u = 1 := by
    simp [u, hij.symm]
  have hne : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) u ≠ 0 := by
    rw [hfu]; exact one_ne_zero
  have heq : modelB2Transfer d i j hij z = rankOneProj u (LinearMap.proj i) hne := by
    ext x k
    simp [modelB2Transfer, rankOneProj_apply, hfu, u]
  rw [heq]
  exact rankOneProj_isCorankOneProj _ _ hne

lemma ModelB2_finite (d : ℕ) : Set.Finite (GenMonoid (ModelB2 d) : Set (Module.End ℝ (Fin d → ℝ))) := by
  let coeff : Option (Fin d × Bool) → Fin d → ℝ
    | none, _ => 0
    | some (m, b), r => if m = r then (if b then 1 else -1) else 0
  let evalB2 (φ : Fin d → Option (Fin d × Bool)) (x : Fin d → ℝ) : Fin d → ℝ :=
    fun r => ∑ k : Fin d, x k * coeff (φ k) r
  let F : Set (Module.End ℝ (Fin d → ℝ)) :=
    {P | ∃ φ : Fin d → Option (Fin d × Bool), ∀ x : Fin d → ℝ, P x = evalB2 φ x}
  have hgen_sub : ModelB2 d ⊆ F := by
    rintro P (⟨i, rfl⟩ | ⟨i, j, hij, z, hz, rfl⟩)
    · refine ⟨fun k => if k = i then none else some (k, true), fun x => ?_⟩
      ext r
      change modelB2Deletion d i x r =
        ∑ k : Fin d, x k * coeff (if k = i then none else some (k, true)) r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : (∑ k ∈ Finset.univ.erase i, x k * coeff (if k = i then none else some (k, true)) r) =
          ∑ k ∈ Finset.univ.erase i, if k = r then x k else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_neg (Finset.ne_of_mem_erase hk)]
        simp [coeff]
      rw [hrest]
      simp only [modelB2Deletion, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, ↓reduceIte, coeff, mul_zero, zero_add]
      by_cases hri : r = i
      · subst hri
        have hzero : (∑ k ∈ Finset.univ.erase r, if k = r then x k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => if_neg (Finset.ne_of_mem_erase hk)
        simp [hzero]
      · have hsum_r : (∑ k ∈ Finset.univ.erase i, if k = r then x k else 0) = x r := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_erase, hri]
        simp [hri, hsum_r]
    · refine ⟨fun k => if k = i then some (j, decide (z = 1)) else some (k, true), fun x => ?_⟩
      ext r
      change modelB2Transfer d i j hij z x r =
        ∑ k : Fin d, x k * coeff (if k = i then some (j, decide (z = 1)) else some (k, true)) r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : (∑ k ∈ Finset.univ.erase i,
            x k * coeff (if k = i then some (j, decide (z = 1)) else some (k, true)) r) =
          ∑ k ∈ Finset.univ.erase i, if k = r then x k else 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_neg (Finset.ne_of_mem_erase hk)]
        simp [coeff]
      rw [hrest]
      simp only [modelB2Transfer, LinearMap.sub_apply, Module.End.one_apply,
        LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, ↓reduceIte]
      by_cases hri : r = i
      · subst hri
        have hzero : (∑ k ∈ Finset.univ.erase r, if k = r then x k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => if_neg (Finset.ne_of_mem_erase hk)
        rw [hzero, if_neg hij]
        simp [coeff, hij.symm]
      · have hsum_r : (∑ k ∈ Finset.univ.erase i, if k = r then x k else 0) = x r := by
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_erase, hri]
        rw [hsum_r]
        by_cases hrj : r = j
        · subst hrj
          rcases hz with rfl | rfl <;> simp [coeff, hri] <;> ring
        · simp [coeff, hri, hrj, Ne.symm hrj]
  have hone : (1 : Module.End ℝ (Fin d → ℝ)) ∈ F := by
    refine ⟨fun k => some (k, true), fun x => ?_⟩
    ext r
    simp [evalB2, coeff]
  have hmul : ∀ {P Q : Module.End ℝ (Fin d → ℝ)}, P ∈ F → Q ∈ F → P * Q ∈ F := by
    rintro P Q ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    let comp : Fin d → Option (Fin d × Bool) := fun k =>
      match ψ k with
      | none => none
      | some (m, b) =>
        match φ m with
        | none => none
        | some (m', b') => some (m', b == b')
    refine ⟨comp, fun x => ?_⟩
    rw [Module.End.mul_apply, hφ (Q x), hψ x]
    ext r
    dsimp only [evalB2]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    cases hψk : ψ k with
    | none => simp [comp, hψk, coeff]
    | some mb =>
      rcases mb with ⟨m, b⟩
      cases hφm : φ m with
      | none =>
        have hsum : (∑ m₁ : Fin d, coeff (some (m, b)) m₁ * coeff (φ m₁) r) = 0 := by
          rw [Finset.sum_eq_single m]
          · simp [hφm, coeff]
          · intro m₁ _ hm₁
            simp [coeff, hm₁.symm]
          · intro hm
            exact (hm (Finset.mem_univ m)).elim
        rw [hsum]
        simp [comp, hψk, hφm, coeff]
      | some m'b' =>
        rcases m'b' with ⟨m', b'⟩
        have hsum : (∑ m₁ : Fin d, coeff (some (m, b)) m₁ * coeff (φ m₁) r) =
            coeff (some (m, b)) m * coeff (φ m) r := by
          rw [Finset.sum_eq_single m]
          · intro m₁ _ hm₁
            simp [coeff, hm₁.symm]
          · intro hm
            exact (hm (Finset.mem_univ m)).elim
        rw [hsum, hφm]
        simp only [comp, hψk, hφm, coeff, ↓reduceIte]
        cases b <;> cases b' <;> by_cases hm'r : m' = r <;> simp [hm'r]
  have hsub : (GenMonoid (ModelB2 d) : Set (Module.End ℝ (Fin d → ℝ))) ⊆ F := by
    intro P hP
    induction hP using Submonoid.closure_induction with
    | mem Q hQ => exact hgen_sub hQ
    | one => exact hone
    | mul A B _ _ ihA ihB => exact hmul ihA ihB
  have hF_fin : F.Finite := by
    let f : F → (Fin d → Option (Fin d × Bool)) := fun P => Classical.choose P.2
    have hinj : Function.Injective f := by
      intro P Q hPQ
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      ext m
      have h1 := congrArg (fun v : Fin d → ℝ => v m) (Classical.choose_spec P.2 x)
      have h2 := congrArg (fun v : Fin d → ℝ => v m) (Classical.choose_spec Q.2 x)
      rw [h1, h2]
      change evalB2 (f P) x m = evalB2 (f Q) x m
      rw [hPQ]
    have : Finite F := Finite.of_injective f hinj
    exact Set.toFinite F
  exact hF_fin.subset hsub

end EquivalenceAndModels

end RealCorankOneMonoids

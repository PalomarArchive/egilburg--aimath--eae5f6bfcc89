module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import ShorterSubexpMortality.BinaryInterpolation
public import ShorterSubexpMortality.DifferenceBound
public import ShorterSubexpMortality.ModTwoDescent
public import ShorterSubexpMortality.TraceVolume

@[expose] public section

/-!
# Complex Mortal Trace-Volume Bound (Appendix A, Equation (2))

This module proves equation (2) from Appendix A of `shorter_subexponential_mortality.tex`:
for every finite mortal complex matrix action `M : A → Matrix (Fin d) (Fin d) ℂ` (`1 ≤ d`),
```
log (1 + shortestZeroLen M) ≤ C · d^{2/3} · (log (2d))^{4/3}
```
for an absolute constant `C > 0`, with no trace-field hypothesis.

Structure:
1. Real-valued VC-dimension binary interpolation (`binary_interpolation_real_vc`) and real
   multivariate polynomial span growth (`exists_short_word_passing_realPoly`).
2. Complex composition-factor reduction (`exists_complex_composition_factors`) and Burnside's
   theorem for irreducible finite-dimensional complex matrix actions (`wordSpan_eq_top_of_simple`).
3. Shattering bound `t = O(Δ^2 log(2Δ))` combining `exists_sqfree_trace_det_ne_zero`,
   `exists_algHom_norm_ge_one_of_isIntegral`, `exists_john_conjugation_frobenius_le_complex`,
   `difference_frobenius_le_complex`, and Lemma 12 (`squarefree_trace_volume`).
4. Batch rank-descent step (`exists_complex_irred_batch_step`) and iteration with
   `Δ = max 1 ⌈(n / L_n)^{1/3}⌉` yielding `theorem_complex_mortal_trace_volume`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped Matrix BigOperators
open RystsovSubexponentialMortality

/-! ## Section 1: Real Binary VC-Interpolation and Real Polynomial Span Growth -/

/-- Squarefree real evaluation `∏_{i ∈ I} (if x i then 1 else 0)`. -/
def sqfreeEvalReal {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ I, if x i then (1 : ℝ) else 0

lemma sqfreeEvalReal_mul {m : ℕ} (I J : Finset (Fin m)) (x : Fin m → Bool) :
    sqfreeEvalReal I x * sqfreeEvalReal J x = sqfreeEvalReal (I ∪ J) x := by
  classical
  have hdisj : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have hunion : I ∪ J = I ∪ (J \ I) := (Finset.union_sdiff_self_eq_union).symm
  have hJ : J = (J ∩ I) ∪ (J \ I) := by
    ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjJ : Disjoint (J ∩ I) (J \ I) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha2).2 (Finset.mem_inter.mp ha1).2
  unfold sqfreeEvalReal
  rw [hunion, Finset.prod_union hdisj]
  have hprodJ : (∏ i ∈ J, if x i then (1 : ℝ) else 0) =
      (∏ i ∈ J ∩ I, if x i then (1 : ℝ) else 0) * (∏ i ∈ J \ I, if x i then (1 : ℝ) else 0) := by
    conv_lhs => rw [hJ]
    exact Finset.prod_union hdisjJ
  rw [hprodJ, ← mul_assoc]
  congr 1
  have hsub : J ∩ I ⊆ I := Finset.inter_subset_right
  have hI : I = (J ∩ I) ∪ (I \ (J ∩ I)) := (Finset.union_sdiff_of_subset hsub).symm
  have hdisjI : Disjoint (J ∩ I) (I \ (J ∩ I)) := Finset.disjoint_sdiff
  have hprodI : (∏ i ∈ I, if x i then (1 : ℝ) else 0) =
      (∏ i ∈ J ∩ I, if x i then (1 : ℝ) else 0) * (∏ i ∈ I \ (J ∩ I), if x i then (1 : ℝ) else 0) := by
    conv_lhs => rw [hI]
    exact Finset.prod_union hdisjI
  rw [hprodI, mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by cases x i <;> simp

/-- **Real VC-dimension binary interpolation**:
On any finite set `S ⊆ (Fin m → Bool)`, if no subset `I` of cardinality `> t` is shattered by `S`
(i.e. has all `2^|I|` patterns realized by elements of `S`), then every function `f : S → ℝ`
agrees on `S` with a real linear combination of squarefree monomials `sqfreeEvalReal I` of
degree `|I| ≤ t`. -/
theorem binary_interpolation_real_vc {m t : ℕ} (S : Finset (Fin m → Bool))
    (hvc : ∀ I : Finset (Fin m), t < I.card →
      ∃ p : I → Bool, ∀ x ∈ S, ∃ i : I, x i.1 ≠ p i)
    (f : S → ℝ) :
    ∃ c : Finset (Fin m) → ℝ,
      (∀ I, c I ≠ 0 → I.card ≤ t) ∧
      ∀ x : S, (∑ I : Finset (Fin m), c I * sqfreeEvalReal I x.1) = f x := by
  classical
  let ev : Finset (Fin m) → (S → ℝ) := fun I x => sqfreeEvalReal I x.1
  let prev (I : Finset (Fin m)) : Submodule ℝ (S → ℝ) :=
    Submodule.span ℝ (ev '' {J : Finset (Fin m) | grColex J I})
  let Kept : Finset (Finset (Fin m)) := Finset.univ.filter fun I => ev I ∉ prev I
  have : IsTrans (Finset (Fin m)) (grColex (m := m)) := ⟨fun _ _ _ => grColex_trans⟩
  have : Std.Irrefl (grColex (m := m)) := ⟨grColex_irrefl⟩
  have hwf : WellFounded (grColex (m := m)) :=
    Finite.wellFounded_of_trans_of_irrefl grColex
  -- 1. `ev '' Kept` spans all `ev I`.
  have hspan_ev : ∀ I : Finset (Fin m),
      ev I ∈ Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))) := by
    intro I
    induction I using hwf.induction with
    | h I ih =>
      by_cases hI : ev I ∈ prev I
      · exact Submodule.span_le.mpr (by rintro _ ⟨J, hJ, rfl⟩; exact ih J hJ) hI
      · exact Submodule.subset_span ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩
  -- 2. Every point indicator `1_{x = s}` lies in `span {ev I}`, so `ev '' Kept` spans `⊤`!
  have hspan_top : Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hg : g = ∑ s : S, g s • (fun x : S => if x = s then (1 : ℝ) else 0) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp
      · intro s _ hsx; simp [Ne.symm hsx]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hg]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    -- Write `1_{x = s} = ∏ i, (if s i then b_i else 1 - b_i) = ∑_{I ⊆ Fin m} c_I * sqfreeEvalReal I x`!
    have hind : (fun x : S => if x = s then (1 : ℝ) else 0) =
        fun x : S => ∏ i : Fin m, (if s.1 i then (if x.1 i then (1 : ℝ) else 0)
                                   else (1 - if x.1 i then (1 : ℝ) else 0)) := by
      funext x
      by_cases hxs : x = s
      · subst hxs; rw [ite_eq_left rfl]
        exact (Finset.prod_eq_one fun i _ => by cases x.1 i <;> simp).symm
      · rw [ite_eq_right hxs]
        have hex : ∃ i : Fin m, x.1 i ≠ s.1 i := by
          by_contra h; push Not at h; exact hxs (Subtype.ext (funext h))
        rcases hex with ⟨i, hi⟩
        refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
        cases hx : x.1 i <;> cases hs : s.1 i
        · exact absurd (hx.trans hs.symm) hi
        · simp
        · simp
        · exact absurd (hx.trans hs.symm) hi
    rw [hind]
    -- Show by induction on `U : Finset (Fin m)` that `∏ i ∈ U, (if s i then b_i else 1 - b_i)` lies in `span (ev '' Kept)`!
    have hprod_mem : ∀ U : Finset (Fin m),
        (fun x : S => ∏ i ∈ U, (if s.1 i then (if x.1 i then (1 : ℝ) else 0)
                                else (1 - if x.1 i then (1 : ℝ) else 0))) ∈
          Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        have h1 : (fun _ : S => (1 : ℝ)) = ev ∅ := by funext x; simp [ev, sqfreeEvalReal]
        simpa [h1] using hspan_ev ∅
      | @insert a U ha ih =>
        -- Multiplication by `ev {a}` preserves `span (ev '' Kept)`!
        let mulA : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
          { toFun := fun v x => v x * sqfreeEvalReal {a} x.1
            map_add' := fun u v => by funext x; dsimp only [Pi.add_apply]; ring
            map_smul' := fun r v => by funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
        have hmulA_mem : ∀ v ∈ Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))),
            mulA v ∈ Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))) := by
          intro v hv
          have h1 : mulA v ∈ Submodule.map mulA (Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m))))) :=
            Submodule.mem_map_of_mem hv
          rw [Submodule.map_span] at h1
          refine Submodule.span_le.mpr ?_ h1
          rintro _ ⟨_, ⟨I, _, rfl⟩, rfl⟩
          have heq : mulA (ev I) = ev (I ∪ {a}) := by
            funext x; exact sqfreeEvalReal_mul I {a} x.1
          rw [heq]; exact hspan_ev (I ∪ {a})
        have hstep : (fun x : S => ∏ i ∈ insert a U,
            (if s.1 i then (if x.1 i then (1 : ℝ) else 0) else (1 - if x.1 i then (1 : ℝ) else 0))) =
            if s.1 a then mulA (fun x : S => ∏ i ∈ U,
              (if s.1 i then (if x.1 i then (1 : ℝ) else 0) else (1 - if x.1 i then (1 : ℝ) else 0)))
            else (fun x : S => ∏ i ∈ U,
              (if s.1 i then (if x.1 i then (1 : ℝ) else 0) else (1 - if x.1 i then (1 : ℝ) else 0))) -
              mulA (fun x : S => ∏ i ∈ U,
                (if s.1 i then (if x.1 i then (1 : ℝ) else 0) else (1 - if x.1 i then (1 : ℝ) else 0))) := by
          funext x
          rw [Finset.prod_insert ha]
          cases hs : s.1 a <;> cases hx : x.1 a <;> simp [mulA, sqfreeEvalReal, hx]
        rw [hstep]
        split_ifs
        · exact hmulA_mem _ ih
        · exact Submodule.sub_mem _ ih (hmulA_mem _ ih)
    exact hprod_mem Finset.univ
  -- 3. `Kept` is linearly independent over `ℝ`.
  have hlin : LinearIndependent ℝ (fun I : Kept => ev I.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    let supp : Finset (Finset (Fin m)) :=
      (Finset.univ.filter fun I : Kept => g I ≠ 0).image Subtype.val
    have hsupp_ne : supp.Nonempty := by
      rcases hne with ⟨I, hI⟩
      exact ⟨I.1, Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩, rfl⟩⟩
    have htot : ∀ A B : Finset (Fin m), A ≠ B → grColex A B ∨ grColex B A := by
      intro A B hAB
      by_cases hc : A.card = B.card
      · have hne' : (symmDiff A B).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty, ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
          exact hAB
        have hm := Finset.max'_mem (symmDiff A B) hne'
        rw [Finset.mem_symmDiff] at hm
        rcases hm with ⟨hA, _⟩ | ⟨hB, _⟩
        · right; exact Or.inr ⟨hc.symm, by rw [symmDiff_comm]; exact hne',
            by simpa [symmDiff_comm] using hA⟩
        · left; exact Or.inr ⟨hc, hne', hB⟩
      · rcases lt_or_gt_of_ne hc with hlt | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inr (Or.inl hgt)
    have hmax_ex_all : ∀ s : Finset (Finset (Fin m)), s.Nonempty → ∃ M ∈ s, ∀ J ∈ s, J ≠ M → grColex J M := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · rcases ih hs with ⟨b, hb, hmax⟩
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          rcases htot a b hab with hlt | hgt
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun J hJ hJb => ?_⟩
            rcases Finset.mem_insert.mp hJ with rfl | hJs
            · exact hlt
            · exact hmax J hJs hJb
          · refine ⟨a, Finset.mem_insert_self a s, fun J hJ hJa => ?_⟩
            rcases Finset.mem_insert.mp hJ with rfl | hJs
            · exact absurd rfl hJa
            · by_cases hJb : J = b
              · subst hJb; exact hgt
              · exact grColex_trans (hmax J hJs hJb) hgt
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun J hJ hne => absurd (Finset.mem_singleton.mp hJ) hne⟩
    rcases hmax_ex_all supp hsupp_ne with ⟨M, hMsupp, hMmax⟩
    rcases Finset.mem_image.mp hMsupp with ⟨M', hM'f, rfl⟩
    have hgM : g M' ≠ 0 := (Finset.mem_filter.mp hM'f).2
    have hM'_not : ev M'.1 ∉ prev M'.1 := (Finset.mem_filter.mp M'.2).2
    apply hM'_not
    have hsum_eq : g M' • ev M'.1 + ∑ I ∈ Finset.univ.erase M', g I • ev I.1 = 0 :=
      (Finset.add_sum_erase Finset.univ (fun I : Kept => g I • ev I.1) (Finset.mem_univ M')).trans hg
    have hev_eq : ev M'.1 = -(g M')⁻¹ • ∑ I ∈ Finset.univ.erase M', g I • ev I.1 := by
      have h1 : g M' • ev M'.1 = -(∑ I ∈ Finset.univ.erase M', g I • ev I.1) :=
        eq_neg_of_add_eq_zero_left hsum_eq
      have h2 := congrArg ((g M')⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hgM, one_smul, smul_neg, ← neg_smul] at h2
      exact h2
    rw [hev_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun I hI => ?_)
    by_cases hgI : g I = 0
    · rw [hgI, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, ?_, rfl⟩)
      have hI_supp : I.1 ∈ supp :=
        Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgI⟩, rfl⟩
      have hne_IM : I.1 ≠ M'.1 := fun h => (Finset.ne_of_mem_erase hI) (Subtype.ext h)
      exact hMmax I.1 hI_supp hne_IM
  -- 4. Downward closure of `Kept`: if `I ∈ Kept` and `J ⊆ I`, then `J ∈ Kept`!
  have hKept_down : ∀ {I J : Finset (Fin m)}, I ∈ Kept → J ⊆ I → J ∈ Kept := by
    intro I J hI hJI
    by_contra hJnot
    have hJprev : ev J ∈ prev J := by
      simp only [Kept, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hJnot; exact hJnot
    let D := I \ J
    have hdisjJD : Disjoint J D := Finset.disjoint_sdiff
    have hJD_eq : J ∪ D = I := Finset.union_sdiff_of_subset hJI
    let mulD : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun v x => v x * sqfreeEvalReal D x.1
        map_add' := fun u v => by funext x; dsimp only [Pi.add_apply]; ring
        map_smul' := fun r v => by funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hIprev : ev I ∈ prev I := by
      have h1 : mulD (ev J) ∈ Submodule.map mulD (prev J) := Submodule.mem_map_of_mem hJprev
      have h2 : mulD (ev J) = ev I := by
        funext x; rw [← hJD_eq]; exact sqfreeEvalReal_mul J D x.1
      rw [h2, Submodule.map_span] at h1
      refine Submodule.span_le.mpr ?_ h1
      rintro _ ⟨_, ⟨K, hKJ, rfl⟩, rfl⟩
      have heq : mulD (ev K) = ev (K ∪ D) := by funext x; exact sqfreeEvalReal_mul K D x.1
      rw [heq]
      -- `K ∪ D` is strictly below `J ∪ D = I` in `grColex`!
      have hlt : grColex (K ∪ D) I := by
        rw [← hJD_eq]
        by_cases hKD : Disjoint K D
        · exact grColex_union_of_disjoint hKJ hdisjJD
        · left
          have hK_le_J : K.card ≤ J.card := by rcases hKJ with h | ⟨h, _⟩ <;> omega
          have hI_card : (J ∪ D).card = J.card + D.card := Finset.card_union_of_disjoint hdisjJD
          have hK_inter : 0 < (K ∩ D).card := Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hKD |>.elim
            fun a ⟨haK, haD⟩ => ⟨a, Finset.mem_inter.mpr ⟨haK, haD⟩⟩)
          have hcard_u := Finset.card_union_add_card_inter K D
          omega
      exact Submodule.subset_span ⟨K ∪ D, hlt, rfl⟩
    exact (Finset.mem_filter.mp hI).2 hIprev
  -- 5. Every `I ∈ Kept` has `I.card ≤ t` (otherwise `I` would be shattered by `S`, contradicting `hvc`)!
  have hKept_deg : ∀ I ∈ Kept, I.card ≤ t := by
    intro I hI
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp⟩ := hvc I hgt
    -- Every `K ⊆ I` lies in `Kept`, so `{ev K | K ⊆ I}` are `2^|I|` linearly independent functions on `S`
    -- factoring through the restriction `res : S → (I → Bool)` whose image misses `p` (size `< 2^|I|`)!
    let res : S → (I → Bool) := fun x i => x.1 i.1
    let Img : Finset (I → Bool) := Finset.univ.image res
    have hp_not_mem : p ∉ Img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hxEq⟩
      rcases hp x.1 x.2 with ⟨i, hi⟩
      exact hi (congrFun hxEq i)
    have hImg_lt : Img.card < 2 ^ I.card := by
      have hssub : Img ⊂ Finset.univ :=
        Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨p, Finset.mem_univ _, hp_not_mem⟩
      calc Img.card < (Finset.univ : Finset (I → Bool)).card := Finset.card_lt_card hssub
        _ = 2 ^ I.card := by simp [Fintype.card_pi]
    -- Every `ev K` (`K ∈ I.powerset`) lies in the range of `pullback : (Img → ℝ) →ₗ[ℝ] (S → ℝ)`!
    let pullback : (Img → ℝ) →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun g x => g ⟨res x, Finset.mem_image_of_mem res (Finset.mem_univ x)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hK_mem_rng : ∀ K : I.powerset, ev K.1 ∈ LinearMap.range pullback := by
      intro K
      have hKI : K.1 ⊆ I := Finset.mem_powerset.mp K.2
      refine ⟨fun q => ∏ i ∈ K.1.attach, if q.1 ⟨i.1, hKI i.2⟩ then (1 : ℝ) else 0, ?_⟩
      funext x
      dsimp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, ev, sqfreeEvalReal, res]
      exact Finset.prod_attach K.1 (fun i => if x.1 i then (1 : ℝ) else 0)
    have hlin_pow : LinearIndependent ℝ (fun K : I.powerset =>
        (⟨ev K.1, hK_mem_rng K⟩ : LinearMap.range pullback)) := by
      have hcomp : ((LinearMap.range pullback).subtype ∘
          fun K : I.powerset => (⟨ev K.1, hK_mem_rng K⟩ : LinearMap.range pullback)) =
          (fun K : Kept => ev K.1) ∘ (fun K : I.powerset => ⟨K.1, hKept_down hI (Finset.mem_powerset.mp K.2)⟩) := rfl
      exact LinearIndependent.of_comp (LinearMap.range pullback).subtype (by
        rw [hcomp]
        exact hlin.comp _ (fun a b h => Subtype.ext (congrArg (fun x : Kept => x.1) h)))
    have hle_fin : 2 ^ I.card ≤ Module.finrank ℝ (LinearMap.range pullback) := by
      have h1 := hlin_pow.fintype_card_le_finrank
      rw [Fintype.card_coe, Finset.card_powerset] at h1
      exact h1
    have hrng_le : Module.finrank ℝ (LinearMap.range pullback) ≤ Img.card := by
      have h1 := LinearMap.finrank_range_le pullback
      rw [Module.finrank_pi ℝ, Fintype.card_coe] at h1
      exact h1
    omega
  -- 6. Express `f` in the spanning set `ev '' Kept`!
  have hf_mem : f ∈ Submodule.span ℝ (ev '' (Kept : Set (Finset (Fin m)))) := by
    rw [hspan_top]; trivial
  rw [Submodule.mem_span_image_iff_exists_fun] at hf_mem
  rcases hf_mem with ⟨s, hs, c_kept, hc_sum⟩
  let c : Finset (Fin m) → ℝ := fun I => if h : I ∈ s then c_kept ⟨I, h⟩ else 0
  refine ⟨c, fun I hI => ?_, fun x => ?_⟩
  · have hIs : I ∈ s := by
      by_contra hnot; exact hI (by simp [c, hnot])
    exact hKept_deg I (hs hIs)
  · have hx := congrFun hc_sum x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ev] at hx
    rw [← hx, ← Finset.sum_subset (Finset.subset_univ s), ← Finset.sum_coe_sort s]
    · refine Finset.sum_congr rfl fun I _ => by simp [c, I.2]
    · intro I _ hnot; simp [c, hnot]

/-- **Real polynomial span growth** for complex matrix words (Appendix A, `.tex:905–909`):
Given `M : A → Matrix (Fin n) (Fin n) ℂ`, real linear readout `L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin m → ℝ)`,
and real polynomial `P(x) = ∑_{α : MonLe m D} c α * ∏_r (x r)^(α r)` of degree at most `D`,
if some word `w₀` satisfies `P (L (matrixWord M w₀)) ≠ 0`, then there exists a word `u` of length
`≤ (2 * n^2 + 1) ^ D` with `P (L (matrixWord M u)) ≠ 0`. -/
theorem exists_short_word_passing_realPoly {A : Type*} {n m D : ℕ}
    (M : A → Matrix (Fin n) (Fin n) ℂ)
    (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin m → ℝ))
    (c : MonLe m D → ℝ)
    (w₀ : List A)
    (hw₀ : (∑ α : MonLe m D, c α * ∏ r : Fin m, (L (matrixWord M w₀) r) ^ (α.1 r)) ≠ 0) :
    ∃ u : List A, u.length ≤ (2 * n ^ 2 + 1) ^ D ∧
      (∑ α : MonLe m D, c α * ∏ r : Fin m, (L (matrixWord M u) r) ^ (α.1 r)) ≠ 0 := by
  classical
  -- Identify `Matrix (Fin n) (Fin n) ℂ` as a real vector space of dimension `2 * n^2` via `Re` and `Im`!
  let M_R : ℕ := 2 * n ^ 2 + 1
  -- Embed `X ∈ M_n(ℂ)` into `V_1 := ℝ × (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ)` via `(1, Re X, Im X)`!
  -- Actually simpler: index the `2 * n^2 + 1` real basis coordinates by `Fin M_R`!
  let e_n2 : Fin (n ^ 2) ≃ Fin n × Fin n :=
    (Fintype.equivFinOfCardEq (by simp [sq])).symm
  let coord : Matrix (Fin n) (Fin n) ℂ → (Fin M_R → ℝ) := fun X j =>
    if h0 : j.1 = 0 then 1
    else if h1 : j.1 - 1 < n ^ 2 then
      (X (e_n2 ⟨j.1 - 1, h1⟩).1 (e_n2 ⟨j.1 - 1, h1⟩).2).re
    else
      (X (e_n2 ⟨j.1 - 1 - n ^ 2, by omega⟩).1 (e_n2 ⟨j.1 - 1 - n ^ 2, by omega⟩).2).im
  -- Each generator `M a` acts linearly on `Fin M_R → ℝ` (fixing coordinate `0`, and acting linearly on `(Re, Im)`)!
  let fromCoord : (Fin M_R → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun v i j =>
    let k := (e_n2.symm (i, j)).1
    ⟨v ⟨k + 1, by omega⟩, v ⟨n ^ 2 + k + 1, by omega⟩⟩
  have hfrom_coord : ∀ X : Matrix (Fin n) (Fin n) ℂ, fromCoord (coord X) = X := by
    intro X; apply Matrix.ext; intro i j; apply Complex.ext
    · dsimp only [fromCoord, coord]
      have hk : (e_n2.symm (i, j)).1 < n ^ 2 := (e_n2.symm (i, j)).2
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hk, Fin.eta, Equiv.apply_symm_apply]
    · dsimp only [fromCoord, coord]
      have hk : (e_n2.symm (i, j)).1 < n ^ 2 := (e_n2.symm (i, j)).2
      have hnot : ¬ (n ^ 2 + (e_n2.symm (i, j)).1 < n ^ 2) := by omega
      have hsub : n ^ 2 + (e_n2.symm (i, j)).1 - n ^ 2 = (e_n2.symm (i, j)).1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, hnot, hsub, Fin.eta, Equiv.apply_symm_apply]
  have hfrom_add : ∀ u v : Fin M_R → ℝ, fromCoord (u + v) = fromCoord u + fromCoord v := by
    intro u v; apply Matrix.ext; intro r s; apply Complex.ext <;> rfl
  have hfrom_smul : ∀ (r : ℝ) (v : Fin M_R → ℝ), fromCoord (r • v) = (r : ℂ) • fromCoord v := by
    intro r v; apply Matrix.ext; intro p q; apply Complex.ext
    · change r * v _ = ((r : ℂ) * fromCoord v p q).re
      simp [fromCoord]
    · change r * v _ = ((r : ℂ) * fromCoord v p q).im
      simp [fromCoord]
  -- Left multiplication by `M a` on `Fin M_R → ℝ`!
  let act1 : A → Module.End ℝ (Fin M_R → ℝ) := fun a =>
    { toFun := fun v j =>
        if j.1 = 0 then v j else coord (M a * fromCoord v) j
      map_add' := fun u v => by
        funext j
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte, Pi.add_apply]
        · simp only [hj0, ↓reduceIte, Pi.add_apply, hfrom_add, Matrix.mul_add]
          dsimp only [coord]
          split_ifs <;> simp
      map_smul' := fun r v => by
        funext j
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        · simp only [hj0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hfrom_smul, Matrix.mul_smul]
          dsimp only [coord]
          split_ifs <;> simp }
  have hact1_coord : ∀ (a : A) (X : Matrix (Fin n) (Fin n) ℂ), act1 a (coord X) = coord (M a * X) := by
    intro a X; funext j
    dsimp only [act1, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]; dsimp only [coord]; simp only [hj0, ↓reduceDIte]
    · simp only [hj0, ↓reduceIte, hfrom_coord]
  -- Induced action on the `D`-fold tensor space `V_D := (Fin D → Fin M_R) → ℝ`!
  let V_D := (Fin D → Fin M_R) → ℝ
  let tensVec : Matrix (Fin n) (Fin n) ℂ → V_D := fun X f => ∏ i : Fin D, coord X (f i)
  -- Action of `act1 a` on `V_D` via `D`-fold tensor product!
  -- Actually `actD a (tensVec X) = tensVec (M a * X)`!
  -- Express `act1 a` as a matrix `Mat1 a : Matrix (Fin M_R) (Fin M_R) ℝ`!
  let Mat1 : A → Matrix (Fin M_R) (Fin M_R) ℝ := fun a j k => act1 a (Pi.single k 1) j
  have hact1_mat : ∀ (a : A) (v : Fin M_R → ℝ) (j : Fin M_R),
      act1 a v j = ∑ k : Fin M_R, Mat1 a j k * v k := by
    intro a v j
    have hv : v = ∑ k : Fin M_R, v k • Pi.single k (1 : ℝ) := by
      ext r; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Mat1]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  let actD : A → Module.End ℝ V_D := fun a =>
    { toFun := fun T f => ∑ g : Fin D → Fin M_R, (∏ i : Fin D, Mat1 a (f i) (g i)) * T g
      map_add' := fun T₁ T₂ => by
        dsimp only [V_D] at T₁ T₂ ⊢
        funext f; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r T => by
        dsimp only [V_D] at T ⊢
        funext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring }
  have hactD_tens : ∀ (a : A) (X : Matrix (Fin n) (Fin n) ℂ),
      actD a (tensVec X) = tensVec (M a * X) := by
    intro a X; funext f
    dsimp only [actD, LinearMap.coe_mk, AddHom.coe_mk, tensVec]
    rw [← hact1_coord a X]
    simp_rw [hact1_mat a (coord X)]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => by rw [← Finset.prod_mul_distrib]
  have hactD_word : ∀ w : List A,
      (w.map actD).prod (tensVec 1) = tensVec (matrixWord M w) := by
    intro w
    induction w with
    | nil => simp [matrixWord]
    | cons a ws ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hactD_tens, matrixWord_cons]
  -- Express `X ↦ ∑ α, c α * ∏ r, (L X r)^(α r)` as a linear functional `Ψ : V_D →ₗ[ℝ] ℝ` applied to `tensVec X`!
  -- Each `L X r` is `∑ k : Fin M_R, coeffL r k * coord X k`!
  let coeffL : Fin m → Fin M_R → ℝ := fun r k =>
    if k.1 = 0 then 0 else L (fromCoord (Pi.single k 1)) r
  have hL_coord : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (r : Fin m),
      L X r = ∑ k : Fin M_R, coeffL r k * coord X k := by
    intro X r
    let fromCoordLin : (Fin M_R → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fromCoord
        map_add' := hfrom_add
        map_smul' := fun c v => by
          rw [RingHom.id_apply, hfrom_smul]; ext p q; simp [Complex.real_smul] }
    have hX : X = ∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • fromCoord (Pi.single k 1) := by
      have hv_eq : fromCoordLin (coord X) =
          fromCoordLin (∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • Pi.single k 1) := by
        apply Matrix.ext; intro p q
        let idx1 : Fin M_R := ⟨(e_n2.symm (p, q)).1 + 1, by omega⟩
        let idx2 : Fin M_R := ⟨n ^ 2 + (e_n2.symm (p, q)).1 + 1, by omega⟩
        have hpos1 : idx1.1 ≠ 0 := Nat.succ_ne_zero _
        have hpos2 : idx2.1 ≠ 0 := Nat.succ_ne_zero _
        apply Complex.ext
        · change coord X idx1 =
            (∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • Pi.single k (1 : ℝ)) idx1
          rw [Finset.sum_apply, Finset.sum_eq_single idx1]
          · simp [hpos1]
          · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
          · intro h; exact absurd (Finset.mem_univ idx1) h
        · change coord X idx2 =
            (∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • Pi.single k (1 : ℝ)) idx2
          rw [Finset.sum_apply, Finset.sum_eq_single idx2]
          · simp [hpos2]
          · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
          · intro h; exact absurd (Finset.mem_univ idx2) h
      calc X = fromCoordLin (coord X) := (hfrom_coord X).symm
        _ = fromCoordLin (∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • Pi.single k 1) := hv_eq
        _ = ∑ k : Fin M_R, (if k.1 = 0 then (0 : ℝ) else coord X k) • fromCoord (Pi.single k 1) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun k _ => map_smul fromCoordLin _ _
    conv_lhs => rw [hX, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, coeffL]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
  -- Each monomial `∏ r, (L X r)^(α r)` (`∑ α r ≤ D`) is a linear functional on `tensVec X` (pad remaining `D - ∑ α r` slots with coordinate `0` = `1`)!
  have hex_lin : ∀ α : MonLe m D, ∃ ψ : V_D →ₗ[ℝ] ℝ,
      ∀ X : Matrix (Fin n) (Fin n) ℂ, ψ (tensVec X) = ∏ r : Fin m, (L X r) ^ (α.1 r) := by
    intro α
    -- Build a list of `D` indices `slot : Fin D → Option (Fin m)` where each `r : Fin m` appears `α.1 r` times and `none` appears `D - ∑ α` times!
    let slotsList : List (Option (Fin m)) :=
      (List.finRange m).flatMap (fun r => List.replicate (α.1 r) (some r)) ++
      List.replicate (D - ∑ r : Fin m, α.1 r) none
    have hslots_len : slotsList.length = D := by
      dsimp only [slotsList]
      rw [List.length_append, List.length_replicate, List.length_flatMap]
      have hsum : ((List.finRange m).map fun r => (List.replicate (α.1 r) (some r)).length).sum =
          ∑ r : Fin m, α.1 r := by
        simp only [List.length_replicate]
        rw [← Fin.sum_univ_def]
      rw [hsum]; exact Nat.add_sub_cancel' α.2
    let slot : Fin D → Option (Fin m) := fun i => slotsList.get (Fin.cast hslots_len.symm i)
    let wSlot : Option (Fin m) → Fin M_R → ℝ := fun o k =>
      match o with
      | some r => coeffL r k
      | none => if k.1 = 0 then 1 else 0
    refine ⟨{ toFun := fun T => ∑ f : Fin D → Fin M_R, (∏ i : Fin D, wSlot (slot i) (f i)) * T f
              map_add' := fun T₁ T₂ => by
                dsimp only [V_D] at T₁ T₂ ⊢
                simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
              map_smul' := fun r T => by
                dsimp only [V_D] at T ⊢
                simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun f _ => by ring }, fun X => ?_⟩
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, tensVec]
    have hprod_sum : (∑ f : Fin D → Fin M_R, (∏ i : Fin D, wSlot (slot i) (f i)) * ∏ i : Fin D, coord X (f i)) =
        ∏ i : Fin D, ∑ k : Fin M_R, wSlot (slot i) k * coord X k := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    rw [hprod_sum]
    have hslot_val : ∀ i : Fin D, ∑ k : Fin M_R, wSlot (slot i) k * coord X k =
        match slot i with
        | some r => L X r
        | none => 1 := by
      intro i
      cases hs : slot i with
      | some r => exact (hL_coord X r).symm
      | none =>
        dsimp only [wSlot]
        rw [Finset.sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin M_R)]
        · simp [coord]
        · intro k _ hk0
          have hk : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
          simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hslot_val]
    -- Reindex product over `Fin D` as `List.prod` over `slotsList`!
    let valOpt : Option (Fin m) → ℝ := fun o => match o with | some r => L X r | none => 1
    have hlist_prod : (∏ i : Fin D, valOpt (slot i)) = (slotsList.map valOpt).prod := by
      have hof : List.ofFn (fun i : Fin D => valOpt (slot i)) = slotsList.map valOpt := by
        refine List.ext_get (by simp [hslots_len]) fun i hi1 hi2 => ?_
        simp [slot]
      rw [← hof, List.prod_ofFn]
    have hprod_flatMap : ∀ (l : List (Fin m)) (g : Fin m → List ℝ),
        (l.flatMap g).prod = (l.map fun a => (g a).prod).prod := by
      intro l g; induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]
    rw [hlist_prod]
    dsimp only [slotsList]
    rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      show valOpt none = 1 from rfl, one_pow, mul_one, List.map_flatMap, hprod_flatMap]
    have h1 : ∀ r : Fin m, ((List.replicate (α.1 r) (some r)).map valOpt).prod = (L X r) ^ (α.1 r) := by
      intro r; rw [List.map_replicate, List.prod_replicate]
    simp_rw [h1]
    exact Fin.prod_univ_def _
  choose ψ_mon hψ_mon using hex_lin
  let Ψ : V_D →ₗ[ℝ] ℝ := ∑ α : MonLe m D, c α • ψ_mon α
  have hΨ_eval : ∀ w : List A,
      Ψ ((w.map actD).prod (tensVec 1)) =
        ∑ α : MonLe m D, c α * ∏ r : Fin m, (L (matrixWord M w) r) ^ (α.1 r) := by
    intro w
    rw [hactD_word w]
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hψ_mon]
  -- Apply `orbit_span_stabilizes` on `V_D` (dimension `M_R ^ D = (2 * n^2 + 1) ^ D`)!
  have hdim_VD : Module.finrank ℝ V_D = M_R ^ D := by
    simp [V_D, Fintype.card_pi]
  have hmem_span : (w₀.map actD).prod (tensVec 1) ∈
      Submodule.span ℝ {v : V_D | ∃ u : List A, u.length ≤ Module.finrank ℝ V_D ∧
        (u.map actD).prod (tensVec 1) = v} :=
    orbit_span_stabilizes actD (tensVec 1) w₀
  -- If every `u` with `u.length ≤ (2 * n^2 + 1)^D` had `Ψ (actD u (tensVec 1)) = 0`, then `Ψ` vanishes on the span!
  by_contra hall
  push Not at hall
  have hker : Submodule.span ℝ {v : V_D | ∃ u : List A, u.length ≤ Module.finrank ℝ V_D ∧
      (u.map actD).prod (tensVec 1) = v} ≤ LinearMap.ker Ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu_len, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hΨ_eval u]
    exact hall u (by rw [← hdim_VD]; exact hu_len)
  have hw0_zero : Ψ ((w₀.map actD).prod (tensVec 1)) = 0 := hker hmem_span
  rw [hΨ_eval w₀] at hw0_zero
  exact hw₀ hw0_zero

/-! ## Section 2: Complex Composition Factors and Burnside's Theorem -/

/-- The complex subalgebra of `M_n(ℂ)` spanned by all words `matrixWord M w`. -/
def wordComplexAlg {A : Type*} {n : ℕ} (M : A → Matrix (Fin n) (Fin n) ℂ) :
    Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := Submodule.span ℂ (Set.range (matrixWord M))
  mul_mem' := by
    intro x y hx hy
    refine Submodule.span_induction
      (p := fun a _ => a * y ∈ Submodule.span ℂ (Set.range (matrixWord M)))
      (fun a ha => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
      (fun z a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ z ha) hx
    rcases ha with ⟨u, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => matrixWord M u * b ∈ Submodule.span ℂ (Set.range (matrixWord M)))
      (fun b hb => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun z a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ z ha) hy
    rcases hb with ⟨v, rfl⟩
    rw [← matrixWord_append]
    exact Submodule.subset_span ⟨u ++ v, rfl⟩
  one_mem' := Submodule.subset_span ⟨[], rfl⟩
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := fun z => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨[], rfl⟩)

/-- Burnside's theorem for finite-dimensional irreducible complex matrix actions:
if `Fin n → ℂ` (`1 ≤ n`) is a simple module over `wordComplexAlg M`, then
`Submodule.span ℂ (Set.range (matrixWord M)) = ⊤`. -/
theorem wordSpan_eq_top_of_simple {A : Type*} {n : ℕ} (hn : 1 ≤ n)
    (M : A → Matrix (Fin n) (Fin n) ℂ)
    (hsimple : IsSimpleModule (wordComplexAlg M) (Fin n → ℂ)) :
    Submodule.span ℂ (Set.range (matrixWord M)) = ⊤ := by
  classical
  let 𝒜 := wordComplexAlg M
  -- Since `Fin n → ℂ` is a faithful simple `𝒜`-module, `Ring.jacobson 𝒜 = ⊥`, so `𝒜` is semisimple!
  have hJ_bot : Ring.jacobson 𝒜 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_bot]
    apply Subtype.ext
    have hann : x ∈ Module.annihilator 𝒜 (Fin n → ℂ) :=
      IsSemisimpleModule.jacobson_le_annihilator 𝒜 (Fin n → ℂ) hx
    ext i j
    have h0 := congrFun (Module.mem_annihilator.mp hann (Pi.single j (1 : ℂ))) i
    change (x.1 *ᵥ Pi.single j (1 : ℂ)) i = 0 at h0
    simpa [Matrix.mulVec_single] using h0
  have : IsArtinianRing 𝒜 := IsArtinianRing.of_finite ℂ 𝒜
  have h𝒜_ss : IsSemisimpleRing 𝒜 := by
    have hq : IsSemisimpleRing (𝒜 ⧸ Ring.jacobson 𝒜) := IsSemiprimaryRing.isSemisimpleRing
    let e : 𝒜 ≃+* (𝒜 ⧸ Ring.jacobson 𝒜) :=
      RingEquiv.ofBijective (Ideal.Quotient.mk (Ring.jacobson 𝒜))
        ⟨fun a b hab => by
          have hsub : a - b ∈ Ring.jacobson 𝒜 := Ideal.Quotient.eq.mp hab
          rw [hJ_bot, Ideal.mem_bot] at hsub
          exact sub_eq_zero.mp hsub,
         Ideal.Quotient.mk_surjective⟩
    exact e.symm.isSemisimpleRing
  -- Wedderburn–Artin over `ℂ`: `𝒜 ≃ₐ[ℂ] Π r : Fin R, M_{m r}(D r)`!
  obtain ⟨R, D, m, hDiv, hAlgD, hFinD, hm_nz, ⟨eWA⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite ℂ 𝒜
  -- Over algebraically closed `ℂ`, every finite-dimensional division algebra `D r` has `finrank ℂ (D r) = 1`!
  have hfinD1 : ∀ r : Fin R, Module.finrank ℂ (D r) = 1 := by
    intro r
    let := hDiv r; let := hAlgD r; have := hFinD r
    -- Every `x : D r` is algebraic over `ℂ`, so `minpoly ℂ x` has a root `λ ∈ ℂ`, giving `x = algebraMap ℂ (D r) λ`!
    have hsurj : Function.Surjective (algebraMap ℂ (D r)) := by
      intro x
      have hx_int : IsIntegral ℂ x := Algebra.IsIntegral.isIntegral x
      have hdeg_pos : 0 < (minpoly ℂ x).natDegree := minpoly.natDegree_pos hx_int
      obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root (minpoly ℂ x) (by
        intro h0; exact (Nat.ne_of_gt hdeg_pos) (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (by
          rw [h0])))
      -- Since `minpoly ℂ x` is irreducible and `(X - C lam) ∣ minpoly ℂ x`, `minpoly ℂ x = X - C lam`!
      have hdvd : Polynomial.X - Polynomial.C lam ∣ minpoly ℂ x := Polynomial.dvd_iff_isRoot.mpr hlam
      have hirr : Irreducible (minpoly ℂ x) := minpoly.irreducible hx_int
      have hlin_irr : Irreducible (Polynomial.X - Polynomial.C lam) := Polynomial.irreducible_X_sub_C lam
      rcases hdvd with ⟨g, hg⟩
      rcases hirr.isUnit_or_isUnit hg with h1 | h2
      · exact absurd h1 hlin_irr.not_isUnit
      · have haev := minpoly.aeval ℂ x
        rw [hg, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at haev
        obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp h2
        have hc0 : (algebraMap ℂ (D r)) c ≠ 0 := by
          intro h0; exact hc.ne_zero ((algebraMap ℂ (D r)).injective (by simpa using h0))
        have hsub0 : x - algebraMap ℂ (D r) lam = 0 := by
          have : (x - algebraMap ℂ (D r) lam) * algebraMap ℂ (D r) c = 0 := by
            simpa [Polynomial.aeval_C] using haev
          exact (mul_eq_zero.mp this).resolve_right hc0
        exact ⟨lam, (sub_eq_zero.mp hsub0).symm⟩
    let eℂ : ℂ ≃ₗ[ℂ] D r :=
      LinearEquiv.ofBijective (Algebra.linearMap ℂ (D r))
        ⟨(algebraMap ℂ (D r)).injective, hsurj⟩
    rw [← eℂ.finrank_eq, Module.finrank_self]
  -- Pick the unique factor `r₀` acting non-trivially on the simple module `Fin n → ℂ`!
  let idem : Fin R → 𝒜 := fun r => eWA.symm (Function.update 0 r 1)
  have hidem_sum : ∑ r : Fin R, idem r = 1 := by
    apply eWA.injective
    rw [map_sum, map_one]
    ext r i j
    simp only [idem, AlgEquiv.apply_symm_apply, Finset.sum_apply, Matrix.sum_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr; simp [Function.update_of_ne (Ne.symm hsr)]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hex_r0 : ∃ r₀ : Fin R, idem r₀ ≠ 0 ∧ ∃ v : Fin n → ℂ, idem r₀ • v ≠ 0 := by
    by_contra hall
    push Not at hall
    let e0 : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have h1 : (1 : 𝒜) • e0 = 0 := by
      rw [← hidem_sum, Finset.sum_smul]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h0 : idem r = 0
      · simp [h0]
      · exact hall r h0 e0
    rw [one_smul] at h1
    have := congrFun h1 ⟨0, hn⟩
    simp [e0] at this
  rcases hex_r0 with ⟨r₀, _, v₀, hv₀⟩
  -- Since `idem r₀` is central in `𝒜`, `{v | idem r₀ • v = v}` is a nonzero `𝒜`-submodule, hence `= ⊤`!
  have hidem_central : ∀ (r : Fin R) (a : 𝒜), idem r * a = a * idem r := by
    intro r a; apply eWA.injective; rw [map_mul, map_mul]
    ext s i j
    by_cases hs : s = r
    · subst hs; simp [idem]
    · simp [idem, Function.update_of_ne hs]
  have hidem_mul_ne : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ → idem r₁ * idem r₂ = 0 := by
    intro r₁ r₂ hne; apply eWA.injective; rw [map_mul, map_zero]
    ext s i j
    by_cases hs : s = r₁
    · subst hs; simp [idem, Function.update_of_ne hne]
    · simp [idem, Function.update_of_ne hs]
  have hidem_sq : ∀ r : Fin R, idem r * idem r = idem r := by
    intro r; apply eWA.injective; rw [map_mul]
    ext s i j
    by_cases hs : s = r
    · subst hs; simp [idem]
    · simp [idem, Function.update_of_ne hs]
  let N : Submodule 𝒜 (Fin n → ℂ) :=
    { carrier := {v | idem r₀ • v = v}
      add_mem' := fun {u v} hu hv => by change idem r₀ • (u + v) = u + v; rw [smul_add, hu, hv]
      zero_mem' := smul_zero _
      smul_mem' := fun a {v} hv => by
        change idem r₀ • (a • v) = a • v
        rw [← mul_smul, hidem_central, mul_smul, hv] }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have hmem : idem r₀ • v₀ ∈ N := by
      change idem r₀ • (idem r₀ • v₀) = idem r₀ • v₀
      rw [← mul_smul, hidem_sq]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv₀ hmem
  have hN_top : N = ⊤ := (hsimple.eq_bot_or_eq_top N).resolve_left hN_ne
  -- Therefore every `r ≠ r₀` has `idem r = 0` (contradicting `1 ≠ 0` in `M_{m r}(D r)`), so `∀ r, r = r₀`!
  have hR_uniq : ∀ r : Fin R, r = r₀ := by
    intro r
    by_contra hne
    have hann : ∀ v : Fin n → ℂ, idem r • v = 0 := by
      intro v
      have hvN : v ∈ N := hN_top ▸ Submodule.mem_top
      change idem r₀ • v = v at hvN
      rw [← hvN, ← mul_smul, hidem_mul_ne r r₀ hne, zero_smul]
    have hidem0 : idem r = 0 := by
      apply Subtype.ext; ext i j
      have h0 := congrFun (hann (Pi.single j (1 : ℂ))) i
      change ((idem r).1 *ᵥ Pi.single j (1 : ℂ)) i = 0 at h0
      simpa [Matrix.mulVec_single] using h0
    have h10 : (1 : Matrix (Fin (m r)) (Fin (m r)) (D r)) = 0 := by
      have h := congrFun (congrArg eWA hidem0) r
      simp [idem] at h
    let := hDiv r
    have hm_pos : 0 < m r := Nat.pos_of_ne_zero (hm_nz r).ne
    have h00 := congrFun (congrFun h10 ⟨0, hm_pos⟩) ⟨0, hm_pos⟩
    simp at h00
  -- Now `𝒜 ≃ₐ[ℂ] M_{m r₀}(D r₀)`, so `finrank ℂ 𝒜 = (m r₀)^2`, and `m r₀ = n` since `Fin n → ℂ` is a simple `M_{m r₀}(ℂ)`-module!
  have h𝒜_dim : Module.finrank ℂ 𝒜 = (m r₀) ^ 2 := by
    rw [eWA.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    rw [Finset.sum_eq_single r₀]
    · let := hDiv r₀; let := hAlgD r₀; have := hFinD r₀
      rw [Module.finrank_matrix, hfinD1 r₀, mul_one, Fintype.card_fin, sq]
    · intro r _ hne; exact absurd (hR_uniq r) hne
    · intro h; exact absurd (Finset.mem_univ r₀) h
  -- Construct a `ℂ`-linear injection from a simple left ideal of `M_{m r₀}(D r₀)` (dimension `m r₀`) onto `Fin n → ℂ`!
  -- Specifically pick a column `E_{·, 0}`: its image on a vector `w` with `E_{0,0} • w ≠ 0` is a nonzero `𝒜`-submodule = `⊤`,
  -- so `n = finrank ℂ (Fin n → ℂ) ≤ m r₀`!
  have hn_le : n ≤ m r₀ := by
    let := hDiv r₀; let := hAlgD r₀; have := hFinD r₀
    have hm_pos : 0 < m r₀ := Nat.pos_of_ne_zero (hm_nz r₀).ne
    let E00 : 𝒜 := eWA.symm (Function.update 0 r₀ (Matrix.single ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ (1 : D r₀)))
    have hE00_ne : E00 ≠ 0 := by
      intro h0
      have := congrFun (congrFun (congrFun (congrArg eWA h0) r₀) ⟨0, hm_pos⟩) ⟨0, hm_pos⟩
      simp [E00] at this
    have hex_w : ∃ w : Fin n → ℂ, E00 • w ≠ 0 := by
      by_contra hall; push Not at hall
      apply hE00_ne; apply Subtype.ext; ext i j
      have h0 := congrFun (hall (Pi.single j 1)) i
      change (E00.1 *ᵥ Pi.single j (1 : ℂ)) i = 0 at h0
      simpa [Matrix.mulVec_single] using h0
    rcases hex_w with ⟨w, hw⟩
    -- Map `φ : (Fin (m r₀) → D r₀) →ₗ[ℂ] (Fin n → ℂ)` sending `u ↦ eWA.symm(col_0 = u) • w`!
    let col0 : (Fin (m r₀) → D r₀) →ₗ[ℂ] 𝒜 :=
      { toFun := fun u => eWA.symm (Function.update 0 r₀ (Matrix.of fun i j => if j = ⟨0, hm_pos⟩ then u i else 0))
        map_add' := fun u₁ u₂ => by
          apply eWA.injective; rw [map_add, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          ext s i j
          by_cases hs : s = r₀
          · subst hs; simp only [Pi.add_apply, Function.update_self, Matrix.add_apply, Matrix.of_apply]
            split_ifs <;> simp
          · simp [Function.update_of_ne hs]
        map_smul' := fun c u => by
          apply eWA.injective; rw [map_smul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          ext s i j
          by_cases hs : s = r₀
          · subst hs; simp only [Pi.smul_apply, Function.update_self, Matrix.smul_apply, Matrix.of_apply]
            split_ifs <;> simp
          · simp [Function.update_of_ne hs] }
    let φ : (Fin (m r₀) → D r₀) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun u => (col0 u) • w
        map_add' := fun u₁ u₂ => by rw [map_add, add_smul]
        map_smul' := fun c u => by
          rw [map_smul]
          change (c • (col0 u).1) *ᵥ w = c • ((col0 u).1 *ᵥ w)
          rw [Matrix.smul_mulVec] }
    -- The range of `φ` is an `𝒜`-submodule of `Fin n → ℂ` containing `E00 • w ≠ 0`, hence `= ⊤`!
    let R_mod : Submodule 𝒜 (Fin n → ℂ) :=
      { carrier := (LinearMap.range φ : Set (Fin n → ℂ))
        add_mem' := fun ha hb => (LinearMap.range φ).add_mem ha hb
        zero_mem' := (LinearMap.range φ).zero_mem
        smul_mem' := fun a _ ⟨u, hu⟩ => by
          rw [← hu]
          refine ⟨(eWA a r₀) *ᵥ u, ?_⟩
          change (col0 ((eWA a r₀) *ᵥ u)) • w = a • ((col0 u) • w)
          rw [← mul_smul]
          congr 1
          apply eWA.injective
          rw [map_mul]
          ext s i j
          by_cases hs : s = r₀
          · subst hs
            simp only [col0, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
              Pi.mul_apply, Function.update_self, Matrix.mul_apply, Matrix.of_apply]
            by_cases hj : j = ⟨0, hm_pos⟩
            · simp [hj, Matrix.mulVec, dotProduct]
            · simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          · exact absurd (hR_uniq s) hs }
    have hR_ne : R_mod ≠ ⊥ := by
      intro hbot
      have hmem : E00 • w ∈ R_mod := by
        refine ⟨Pi.single ⟨0, hm_pos⟩ (1 : D r₀), ?_⟩
        change (col0 (Pi.single ⟨0, hm_pos⟩ (1 : D r₀))) • w = E00 • w
        congr 1
        apply eWA.injective
        ext s i j
        by_cases hs : s = r₀
        · subst hs
          simp only [col0, E00, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply,
            Function.update_self, Matrix.of_apply, Matrix.single_apply, Pi.single_apply]
          split_ifs with hj hi h3 h4 h5
          · rfl
          · exact absurd ⟨hi.symm, hj.symm⟩ h3
          · exact absurd h4.1.symm hi
          · rfl
          · exact absurd h5.2.symm hj
          · rfl
        · exact absurd (hR_uniq s) hs
      rw [hbot, Submodule.mem_bot] at hmem
      exact hw hmem
    have hR_top : R_mod = ⊤ := (hsimple.eq_bot_or_eq_top R_mod).resolve_left hR_ne
    have hφ_top : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]; intro v _
      change v ∈ R_mod
      rw [hR_top]; trivial
    have hle := LinearMap.finrank_range_le φ
    rw [hφ_top, finrank_top, Module.finrank_fin_fun, Module.finrank_pi_fintype] at hle
    simpa [hfinD1 r₀] using hle
  -- Since `𝒜 ≤ M_n(ℂ)` has `finrank ℂ 𝒜 = (m r₀)^2 ≥ n^2 = finrank ℂ (M_n(ℂ))`, `𝒜.toSubmodule = ⊤`!
  have hfin_ge : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) ≤ Module.finrank ℂ 𝒜.toSubmodule := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq]
    change n ^ 2 ≤ Module.finrank ℂ 𝒜
    rw [h𝒜_dim]
    exact Nat.pow_le_pow_left hn_le 2
  have h𝒜_top : 𝒜.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) hfin_ge)
  -- Wait: `wordComplexAlg M` is literally `Submodule.span ℂ (Set.range (matrixWord M))`!
  exact h𝒜_top

/-- **Complex composition-factor reduction** (Appendix A, `.tex:798-800`):
Every finite mortal complex action `M : A → M_d(ℂ)` (`1 ≤ d`) decomposes into a list of
irreducible finite mortal actions `M_r : A → M_{n_r}(ℂ)` (`1 ≤ n_r`, `∑ n_r = d`) whose word
monoids span the full matrix algebra `M_{n_r}(ℂ)`, such that concatenating any list of zero
words `w_r` for the factors yields a zero word for `M`! -/
structure ComplexIrredFactor (A : Type*) where
  n : ℕ
  hn : 1 ≤ n
  act : A → Matrix (Fin n) (Fin n) ℂ
  mortal : IsMortalMonoid act
  span_top : Submodule.span ℂ (Set.range (matrixWord act)) = ⊤

private def actLinOfMod {𝒜 W : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [AddCommGroup W]
    [Module 𝒜 W] [Module ℂ W] [IsScalarTower ℂ 𝒜 W] (a : 𝒜) : W →ₗ[ℂ] W where
  toFun w := a • w
  map_add' u v := smul_add a u v
  map_smul' c w := by
    change a • (c • w) = c • (a • w)
    rw [← algebraMap_smul 𝒜 c w, ← algebraMap_smul 𝒜 c (a • w), ← mul_smul, ← mul_smul, Algebra.commutes]

private noncomputable def actMatOfBasis {𝒜 W : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [AddCommGroup W]
    [Module 𝒜 W] [Module ℂ W] [IsScalarTower ℂ 𝒜 W] {m : ℕ}
    (bW : Module.Basis (Fin m) ℂ W) : 𝒜 →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun a := LinearMap.toMatrix bW bW (actLinOfMod a)
  map_one' := by
    have h1 : actLinOfMod (𝒜 := 𝒜) (W := W) 1 = LinearMap.id := LinearMap.ext fun w => one_smul 𝒜 w
    rw [h1, LinearMap.toMatrix_id]
  map_mul' a b := by
    have hmul : actLinOfMod (𝒜 := 𝒜) (W := W) (a * b) = (actLinOfMod a).comp (actLinOfMod b) :=
      LinearMap.ext fun w => mul_smul a b w
    rw [hmul]
    exact LinearMap.toMatrix_comp bW bW bW (actLinOfMod a) (actLinOfMod b)
  map_zero' := by
    have h0 : actLinOfMod (𝒜 := 𝒜) (W := W) 0 = 0 := LinearMap.ext fun w => zero_smul 𝒜 w
    rw [h0, map_zero]
  map_add' a b := by
    have hadd : actLinOfMod (𝒜 := 𝒜) (W := W) (a + b) = actLinOfMod a + actLinOfMod b :=
      LinearMap.ext fun w => add_smul a b w
    rw [hadd, map_add]
  commutes' c := by
    have hc : actLinOfMod (𝒜 := 𝒜) (W := W) (algebraMap ℂ 𝒜 c) = c • LinearMap.id :=
      LinearMap.ext fun w => by change (algebraMap ℂ 𝒜 c) • w = c • w; exact algebraMap_smul 𝒜 c w
    rw [hc, map_smul, LinearMap.toMatrix_id, Algebra.algebraMap_eq_smul_one]

private lemma matrixWord_algHom {A : Type*} {d m : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℂ)
    (φ : wordComplexAlg M →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (w : List A) :
    matrixWord (fun a => φ ⟨M a, Submodule.subset_span ⟨[a], by simp⟩⟩) w =
      φ ⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩ := by
  induction w with
  | nil =>
    have h1 : (⟨matrixWord M [], Submodule.subset_span ⟨[], rfl⟩⟩ : wordComplexAlg M) = 1 :=
      Subtype.ext (matrixWord_nil M)
    rw [h1, map_one, matrixWord_nil]
  | cons a ws ih =>
    rw [matrixWord_cons, ih]
    have hmul : (⟨M a, Submodule.subset_span ⟨[a], by simp⟩⟩ : wordComplexAlg M) *
        ⟨matrixWord M ws, Submodule.subset_span ⟨ws, rfl⟩⟩ =
        ⟨matrixWord M (a :: ws), Submodule.subset_span ⟨a :: ws, rfl⟩⟩ :=
      Subtype.ext (matrixWord_cons M a ws).symm
    rw [← hmul, map_mul]

set_option maxHeartbeats 600000 in
theorem exists_complex_composition_factors {A : Type*} {d : ℕ} (_hd : 1 ≤ d)
    (M : A → Matrix (Fin d) (Fin d) ℂ) (hm : IsMortalMonoid M) :
    ∃ factors : List (ComplexIrredFactor A),
      (factors.map fun f => f.n).sum = d ∧
      factors.length ≤ d ∧
      ∀ (ws : List (List A)) (hws : ws.length = factors.length),
        (∀ i : Fin factors.length, matrixWord (factors.get i).act (ws.get (Fin.cast hws.symm i)) = 0) →
        matrixWord M ws.flatten = 0 := by
  classical
  let 𝒜 := wordComplexAlg M
  let V := Fin d → ℂ
  have : IsNoetherian 𝒜 V := isNoetherian_of_tower ℂ inferInstance
  have : IsArtinian 𝒜 V := isArtinian_of_tower ℂ inferInstance
  obtain ⟨cs, hcs_head, hcs_last⟩ := exists_compositionSeries_of_isNoetherian_isArtinian 𝒜 V
  -- For each `i`, `cs i` is finite-dimensional over `ℂ` (injects into `Fin d → ℂ`).
  have hcs_fin : ∀ i, Module.Finite ℂ (cs i) := fun i => by
    let inc : (cs i) →ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective inc Subtype.val_injective
  -- For each step `r : Fin cs.length`, define the simple quotient `W r = cs (r+1) / cs r`!
  let _ : Ring 𝒜 := inferInstance
  let W : Fin cs.length → Type := fun r =>
    let _ : AddCommGroup (cs r.succ) := inferInstance
    let _ : Module 𝒜 (cs r.succ) := inferInstance
    (cs r.succ) ⧸ ((cs r.castSucc).comap (cs r.succ).subtype)
  have hW_simple : ∀ r : Fin cs.length, IsSimpleModule 𝒜 (W r) := fun r =>
    (covBy_iff_quot_is_simple (cs.step r).le).mp (cs.step r)
  let qℂ : ∀ r : Fin cs.length, (cs r.succ) →ₗ[ℂ] W r := fun r =>
    { toFun := fun x => Submodule.Quotient.mk x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW_fin : ∀ r : Fin cs.length, Module.Finite ℂ (W r) := fun r => by
    have : Module.Finite ℂ (cs r.succ) := hcs_fin r.succ
    exact Module.Finite.of_surjective (qℂ r) (Submodule.Quotient.mk_surjective _)
  let n_of : Fin cs.length → ℕ := fun r => Module.finrank ℂ (W r)
  have hn_pos : ∀ r : Fin cs.length, 1 ≤ n_of r := by
    intro r
    have : Module.Finite ℂ (W r) := hW_fin r
    have hnt : Nontrivial (W r) := (hW_simple r).nontrivial
    have hne : n_of r ≠ 0 := by
      intro h0
      have hsub := Module.finrank_zero_iff.mp h0
      exact not_subsingleton (W r) hsub
    omega
  -- Choose a `ℂ`-basis `bW r` of `W r` and define the induced matrix action `act_r`!
  let bW : ∀ r : Fin cs.length, Module.Basis (Fin (n_of r)) ℂ (W r) := fun r =>
    have : Module.Finite ℂ (W r) := hW_fin r
    Module.finBasis ℂ (W r)
  let actLin : ∀ (r : Fin cs.length) (a : 𝒜), (W r) →ₗ[ℂ] (W r) := fun _ a => actLinOfMod a
  let actMat : ∀ (r : Fin cs.length), 𝒜 →ₐ[ℂ] Matrix (Fin (n_of r)) (Fin (n_of r)) ℂ := fun r =>
    actMatOfBasis (bW r)
  let act_r : ∀ r : Fin cs.length, A → Matrix (Fin (n_of r)) (Fin (n_of r)) ℂ :=
    fun r a => actMat r ⟨M a, Submodule.subset_span ⟨[a], by simp⟩⟩
  have hword_r : ∀ (r : Fin cs.length) (w : List A),
      matrixWord (act_r r) w = actMat r ⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩ := fun r w =>
    matrixWord_algHom M (actMat r) w
  -- Each `act_r r` is finite & mortal, and its action on `Fin (n_of r) → ℂ` is simple, so its word span is `⊤`!
  let hfactor : Fin cs.length → ComplexIrredFactor A := fun r =>
    { n := n_of r
      hn := hn_pos r
      act := act_r r
      mortal := by
        constructor
        · have hsub : Set.range (matrixWord (act_r r)) ⊆
              (fun X : 𝒜 => actMat r X) '' {X : 𝒜 | X.1 ∈ Set.range (matrixWord M)} := by
            rintro _ ⟨w, rfl⟩
            exact ⟨⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩, ⟨w, rfl⟩, (hword_r r w).symm⟩
          have hfin : {X : 𝒜 | X.1 ∈ Set.range (matrixWord M)}.Finite :=
            Set.Finite.preimage Subtype.val_injective.injOn hm.1
          exact (hfin.image _).subset hsub
        · rcases hm.2 with ⟨w₀, hw₀⟩
          refine ⟨w₀, ?_⟩
          rw [hword_r r w₀]
          have h0 : (⟨matrixWord M w₀, Submodule.subset_span ⟨w₀, rfl⟩⟩ : 𝒜) = 0 := Subtype.ext hw₀
          rw [h0, map_zero]
      span_top := by
        apply wordSpan_eq_top_of_simple (hn_pos r) (act_r r)
        -- Transport `IsSimpleModule 𝒜 (W r)` along `bW r.equivFun : W r ≃ₗ[ℂ] (Fin (n_of r) → ℂ)`!
        refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun N => ?_ }
        · have hmem : (Pi.single ⟨0, hn_pos r⟩ (1 : ℂ) : Fin (n_of r) → ℂ) ∈
              (⊥ : Submodule (wordComplexAlg (act_r r)) (Fin (n_of r) → ℂ)) := h ▸ Submodule.mem_top
          rw [Submodule.mem_bot] at hmem
          have := congrFun hmem ⟨0, hn_pos r⟩; simp at this
        · -- Pull back `N : Submodule (wordComplexAlg (act_r r)) (Fin (n_of r) → ℂ)` to an `𝒜`-submodule of `W r`!
          have himg_mem : ∀ a : 𝒜, actMat r a ∈ wordComplexAlg (act_r r) := by
            intro a
            have ha := a.2
            refine Submodule.span_induction (p := fun X hX => actMat r ⟨X, hX⟩ ∈ wordComplexAlg (act_r r))
              (fun X hX => ?_) (by
                have h0 : (⟨0, Submodule.zero_mem _⟩ : 𝒜) = 0 := rfl
                rw [h0, map_zero]; exact Submodule.zero_mem _)
              (fun X Y hX hY ihX ihY => by
                have hadd : (⟨X + Y, Submodule.add_mem _ hX hY⟩ : 𝒜) = ⟨X, hX⟩ + ⟨Y, hY⟩ := rfl
                rw [hadd, map_add]; exact Submodule.add_mem _ ihX ihY)
              (fun c X hX ihX => by
                have hsm : (⟨c • X, Submodule.smul_mem _ c hX⟩ : 𝒜) = c • ⟨X, hX⟩ := rfl
                rw [hsm, map_smul]; exact Submodule.smul_mem _ c ihX) ha
            rcases hX with ⟨w, rfl⟩
            rw [← hword_r r w]
            exact Submodule.subset_span ⟨w, rfl⟩
          let N_W : Submodule 𝒜 (W r) :=
            { carrier := {w : W r | (bW r).equivFun w ∈ N}
              add_mem' := fun {u v} hu hv => by
                change (bW r).equivFun (u + v) ∈ N; rw [map_add]; exact N.add_mem hu hv
              zero_mem' := by change (bW r).equivFun 0 ∈ N; rw [(bW r).equivFun.map_zero]; exact N.zero_mem
              smul_mem' := fun a {w} hw => by
                change (bW r).equivFun (a • w) ∈ N
                have hmul : (bW r).equivFun (a • w) = (actMat r a) *ᵥ ((bW r).equivFun w) := by
                  have h1 := LinearMap.toMatrix_mulVec_repr (bW r) (bW r) (actLin r a) w
                  simpa [actMat, actLin, actMatOfBasis, actLinOfMod] using h1.symm
                rw [hmul]
                exact N.smul_mem ⟨actMat r a, himg_mem a⟩ hw }
          rcases (hW_simple r).eq_bot_or_eq_top N_W with hbot | htop
          · left
            rw [eq_bot_iff]; intro v hv
            have hw0 : (bW r).equivFun.symm v ∈ N_W := by
              change (bW r).equivFun ((bW r).equivFun.symm v) ∈ N
              rw [LinearEquiv.apply_symm_apply]; exact hv
            rw [hbot, Submodule.mem_bot] at hw0
            have h0 := congrArg (bW r).equivFun hw0
            rw [LinearEquiv.apply_symm_apply, (bW r).equivFun.map_zero] at h0
            exact h0
          · right
            rw [eq_top_iff]; intro v _
            have hw : (bW r).equivFun.symm v ∈ N_W := htop ▸ Submodule.mem_top
            change (bW r).equivFun ((bW r).equivFun.symm v) ∈ N at hw
            rw [LinearEquiv.apply_symm_apply] at hw
            exact hw }
  -- Order factors in forward flag order `0, 1, ..., cs.length - 1`: `ws.flatten` multiplies right-to-left,
  -- so `ws[cs.length-1]` maps `cs[cs.length]=⊤` into `cs[cs.length-1]`, ..., `ws[0]` maps `cs[1]` into `cs[0]=⊥`!
  let factors : List (ComplexIrredFactor A) := List.ofFn hfactor
  have hsum_n : (factors.map fun f => f.n).sum = d := by
    have hsum_cs : ∑ r : Fin cs.length, n_of r = d := by
      have hstep : ∀ r : Fin cs.length,
          Module.finrank ℂ (cs r.succ) = Module.finrank ℂ (cs r.castSucc) + n_of r := by
        intro r
        have : Module.Finite ℂ (cs r.succ) := hcs_fin r.succ
        have : Module.Finite ℂ (W r) := hW_fin r
        let sub_ℂ : Submodule ℂ (cs r.succ) :=
          { carrier := {x : cs r.succ | x.1 ∈ cs r.castSucc}
            add_mem' := fun ha hb => (cs r.castSucc).add_mem ha hb
            zero_mem' := (cs r.castSucc).zero_mem
            smul_mem' := fun c x hx => by
              have := (cs r.castSucc).smul_mem (algebraMap ℂ 𝒜 c) hx
              simpa [Algebra.algebraMap_eq_smul_one] using this }
        have hker : LinearMap.ker (qℂ r) = sub_ℂ := by
          ext x
          change (Submodule.Quotient.mk x : W r) = 0 ↔ x.1 ∈ cs r.castSucc
          rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]; rfl
        have hrng : LinearMap.range (qℂ r) = ⊤ :=
          LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective _)
        have hadd := LinearMap.finrank_range_add_finrank_ker (qℂ r)
        rw [hrng, finrank_top, hker] at hadd
        have hsub_dim : Module.finrank ℂ sub_ℂ = Module.finrank ℂ (cs r.castSucc) := by
          let e : sub_ℂ ≃ₗ[ℂ] cs r.castSucc :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (cs.step r).le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact e.finrank_eq
        rw [hsub_dim] at hadd
        dsimp only [n_of]; omega
      have htel : ∀ k (hk : k ≤ cs.length),
          Module.finrank ℂ (cs ⟨k, Nat.lt_succ_of_le hk⟩) =
            Module.finrank ℂ (cs 0) + ∑ r ∈ Finset.univ.filter (fun r : Fin cs.length => r.1 < k), n_of r := by
        intro k
        induction k with
        | zero => intro _; simp; rfl
        | succ k ih =>
          intro hk
          have hk' : k < cs.length := hk
          have hflt : Finset.univ.filter (fun r : Fin cs.length => r.1 < k + 1) =
              insert ⟨k, hk'⟩ (Finset.univ.filter fun r : Fin cs.length => r.1 < k) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨k, hk'⟩ : Fin cs.length) ∉ Finset.univ.filter (fun r : Fin cs.length => r.1 < k) := by simp
          rw [hflt, Finset.sum_insert hnot]
          have hs := hstep ⟨k, hk'⟩
          have hih := ih (by omega)
          have hcs_eq : (⟨k, hk'⟩ : Fin cs.length).castSucc = ⟨k, Nat.lt_succ_of_le (by omega)⟩ := rfl
          have hsucc_eq : (⟨k, hk'⟩ : Fin cs.length).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          rw [hcs_eq, hsucc_eq] at hs
          omega
      have hfull := htel cs.length le_rfl
      have hall : Finset.univ.filter (fun r : Fin cs.length => r.1 < cs.length) = Finset.univ := by
        ext r; simp
      rw [hall] at hfull
      have h0 : Module.finrank ℂ (cs 0) = 0 := by
        have hbot : cs 0 = ⊥ := hcs_head
        rw [hbot]
        have hsub : Subsingleton (⊥ : Submodule 𝒜 V) := ⟨fun a b => Subtype.ext (by
          have ha : a.1 = 0 := (Submodule.mem_bot 𝒜).mp a.2
          have hb : b.1 = 0 := (Submodule.mem_bot 𝒜).mp b.2
          exact ha.trans hb.symm)⟩
        exact Module.finrank_zero_of_subsingleton
      have hlast : Module.finrank ℂ (cs ⟨cs.length, Nat.lt_succ_self _⟩) = d := by
        have htop : cs ⟨cs.length, Nat.lt_succ_self _⟩ = ⊤ := hcs_last
        rw [htop]
        let eTop : (⊤ : Submodule 𝒜 V) ≃ₗ[ℂ] V :=
          { toFun := Subtype.val
            invFun := fun v => ⟨v, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact eTop.finrank_eq.trans (Module.finrank_fin_fun ℂ)
      omega
    have hmap : (factors.map fun f => f.n).sum = ∑ i : Fin cs.length, n_of i := by
      simp [factors, List.map_ofFn, List.sum_ofFn, hfactor]
    rw [hmap]; exact hsum_cs
  have hlen_le : factors.length ≤ d := by
    have h1 : factors.length ≤ (factors.map fun f => f.n).sum := by
      clear hsum_n
      induction factors with
      | nil => simp
      | cons f fs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have := f.hn; omega
    omega
  refine ⟨factors, hsum_n, hlen_le, fun ws hws_len hkill => ?_⟩
  have hflen : factors.length = cs.length := List.length_ofFn
  -- If `matrixWord (act_r r) w = 0`, then `matrixWord M w` maps `cs r.succ` into `cs r.castSucc`!
  have hstep_drop : ∀ (r : Fin cs.length) (w : List A),
      matrixWord (act_r r) w = 0 → ∀ v ∈ cs r.succ, (matrixWord M w) *ᵥ v ∈ cs r.castSucc := by
    intro r w hw0 v hv
    rw [hword_r r w] at hw0
    have hact0 : actLin r ⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩ = 0 := by
      apply (LinearMap.toMatrix (bW r) (bW r)).injective
      rw [(LinearMap.toMatrix (bW r) (bW r)).map_zero]
      exact hw0
    have hq0 : (Submodule.Quotient.mk ⟨(matrixWord M w) *ᵥ v,
        (cs r.succ).smul_mem ⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩ hv⟩ : W r) = 0 := by
      have h1 := LinearMap.congr_fun hact0 (Submodule.Quotient.mk ⟨v, hv⟩)
      change (⟨matrixWord M w, Submodule.subset_span ⟨w, rfl⟩⟩ : 𝒜) •
        (Submodule.Quotient.mk ⟨v, hv⟩ : W r) = 0 at h1
      rwa [← Submodule.Quotient.mk_smul] at h1
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq0
    exact hq0
  -- By induction on `k ≤ cs.length`, `(ws.drop (cs.length - k)).flatten` maps `⊤` into `cs (cs.length - k)`!
  have hind_drop : ∀ k (hk : k ≤ cs.length) (v : Fin d → ℂ),
      (matrixWord M (ws.drop (cs.length - k)).flatten) *ᵥ v ∈ cs ⟨cs.length - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ v
      have hlast : cs ⟨cs.length - 0, by omega⟩ = ⊤ := hcs_last
      rw [hlast]; trivial
    | succ k ih =>
      intro hk v
      have hidx : cs.length - (k + 1) < ws.length := by omega
      have hdrop_eq : ws.drop (cs.length - (k + 1)) =
          ws.get ⟨cs.length - (k + 1), hidx⟩ :: ws.drop (cs.length - k) := by
        have h1 := List.drop_eq_getElem_cons hidx
        have h2 : cs.length - (k + 1) + 1 = cs.length - k := by omega
        simpa [h2] using h1
      rw [hdrop_eq, List.flatten_cons, matrixWord_append, ← Matrix.mulVec_mulVec]
      let r : Fin cs.length := ⟨cs.length - (k + 1), by omega⟩
      have hkill_r : matrixWord (act_r r) (ws.get ⟨cs.length - (k + 1), hidx⟩) = 0 := by
        have hk0 := hkill ⟨r.1, by omega⟩
        have hgetf : factors.get ⟨r.1, by omega⟩ = hfactor r := by
          simp [factors, List.get_eq_getElem, List.getElem_ofFn, r]
        rw [hgetf] at hk0
        simpa [hfactor, r] using hk0
      have hv_prev : (matrixWord M (ws.drop (cs.length - k)).flatten) *ᵥ v ∈ cs r.succ := by
        have hsucc : r.succ = ⟨cs.length - k, by omega⟩ := Fin.ext (by dsimp only [r, Fin.succ]; omega)
        rw [hsucc]
        exact ih (by omega) v
      exact hstep_drop r _ hkill_r _ hv_prev
  -- At `k = cs.length`, `ws.drop 0 = ws` maps every `v` into `cs 0 = ⊥`!
  ext i j
  have hv0 : (matrixWord M ws.flatten) *ᵥ Pi.single j (1 : ℂ) ∈ cs 0 := by
    have h := hind_drop cs.length le_rfl (Pi.single j 1)
    simpa [Nat.sub_self] using h
  have h0 : cs 0 = ⊥ := hcs_head
  rw [h0, Submodule.mem_bot] at hv0
  have := congrFun hv0 i
  simpa [Matrix.mulVec_single] using this

/-! ## Section 3: Trace Duality, Algebraic Integrality, and Complex Shattering Bound -/

/-- Every matrix `X ∈ M_k(ℂ)` with finite powers has integral trace (`IsIntegral ℤ X.trace`). -/
private lemma isIntegral_trace_of_finite_powers {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ)
    (hfin : (Set.range fun n : ℕ => X ^ n).Finite) :
    IsIntegral ℤ X.trace := by
  -- Use Schur upper-triangularization (`exists_unitary_upperTriangular`): diagonal entries are eigenvalues,
  -- each `0` or a root of unity (`eigenvalue_zero_or_norm_one_of_finite_powers`, actually `λ^a = λ^b` for `a < b`)!
  obtain ⟨U, R, hU1, hU2, hR_eq, hR_tri⟩ := exists_unitary_upperTriangular X
  have htr_eq : X.trace = ∑ i : Fin k, R i i := by
    have h1 : R.trace = X.trace := by
      rw [hR_eq, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    rw [← h1]; rfl
  rw [htr_eq]
  change (∑ i : Fin k, R i i) ∈ integralClosure ℤ ℂ
  refine (integralClosure ℤ ℂ).sum_mem fun i _ => ?_
  -- `R^n` is upper triangular with diagonal `(R i i)^n`, and `{R^n}` is finite, so `(R i i)^a = (R i i)^b` for some `a < b`!
  have hR_pow : ∀ n : ℕ, R ^ n = Uᴴ * X ^ n * U := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU1]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, hR_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
  have hR_fin : (Set.range fun n : ℕ => R ^ n).Finite := by
    have hsub : Set.range (fun n : ℕ => R ^ n) ⊆ (fun Y => Uᴴ * Y * U) '' Set.range (fun n : ℕ => X ^ n) := by
      rintro _ ⟨n, rfl⟩; exact ⟨X ^ n, ⟨n, rfl⟩, (hR_pow n).symm⟩
    exact (hfin.image _).subset hsub
  have hRn_tri : ∀ m (a b : Fin k), b < a → (R ^ m) a b = 0 := by
    intro m; induction m with
    | zero => intro a b hab; rw [pow_zero, Matrix.one_apply_ne (ne_of_gt hab)]
    | succ m ihm =>
      intro a b hab
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hca : c < a
      · rw [ihm a c hca, zero_mul]
      · have hbc : b < c := lt_of_lt_of_le hab (not_lt.mp hca)
        rw [hR_tri hbc, mul_zero]
  have hdiag_pow : ∀ n : ℕ, (R ^ n) i i = (R i i) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, ← ih]
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hRn_tri n i j hlt, zero_mul]
        · rw [hR_tri hgt, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hlam_fin : (Set.range fun n : ℕ => (R i i) ^ n).Finite := by
    have hsub : Set.range (fun n : ℕ => (R i i) ^ n) ⊆ (fun M : Matrix (Fin k) (Fin k) ℂ => M i i) '' Set.range (fun n : ℕ => R ^ n) := by
      rintro _ ⟨n, rfl⟩; exact ⟨R ^ n, ⟨n, rfl⟩, hdiag_pow n⟩
    exact (hR_fin.image _).subset hsub
  have hnot_inj : ¬ Function.Injective (fun n : ℕ => (R i i) ^ n) := by
    intro hinj
    exact Set.infinite_range_of_injective hinj hlam_fin
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a, b, hab, hne⟩
  -- Monic polynomial `X ^ max a b - X ^ min a b ∈ ℤ[X]` kills `R i i`!
  let hi := max a b
  let lo := min a b
  have hlt : lo < hi := lt_of_le_of_ne (min_le_max) (by
    rcases lt_or_gt_of_ne hne with h | h <;> simp [lo, hi, min_eq_left h.le, max_eq_right h.le,
      min_eq_right h.le, max_eq_left h.le] <;> omega)
  have hpow_eq : (R i i) ^ hi = (R i i) ^ lo := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [hi, lo, max_eq_right h.le, min_eq_left h.le]; exact hab.symm
    · simp only [hi, lo, max_eq_left h.le, min_eq_right h.le]; exact hab
  refine ⟨Polynomial.X ^ hi - Polynomial.X ^ lo, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X_pow]; exact_mod_cast hlt)
  · simp [hpow_eq]

/-- **Trace duality on `G * M_k(ℂ) * F`**:
for idempotents `F, G : M_k(ℂ)`, if `A_j` (`j : Fin a₀`) are matrices such that `F * A_j * G` span
`{F * X * G | X ∈ M_k(ℂ)}`, then any `ℂ`-linear functional `φ : M_k(ℂ) →ₗ[ℂ] ℂ` restricted to
`{G * Y * F | Y ∈ M_k(ℂ)}` is a `ℂ`-linear combination of `Y ↦ (F * A_j * G * Y).trace`! -/
private lemma linear_functional_eq_sum_trace {k a₀ : ℕ}
    (F G : Matrix (Fin k) (Fin k) ℂ) (_hF : F * F = F) (_hG : G * G = G)
    (A_bas : Fin a₀ → Matrix (Fin k) (Fin k) ℂ)
    (hspan : ∀ X : Matrix (Fin k) (Fin k) ℂ,
      F * X * G ∈ Submodule.span ℂ (Set.range fun j : Fin a₀ => F * A_bas j * G))
    (φ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ) :
    ∃ c : Fin a₀ → ℂ, ∀ Y : Matrix (Fin k) (Fin k) ℂ,
      φ (G * Y * F) = ∑ j : Fin a₀, c j * (F * A_bas j * G * Y).trace := by
  -- Define `trMap : M_k(ℂ) →ₗ[ℂ] (Fin a₀ → ℂ)` by `Y ↦ (j ↦ (F * A_bas j * G * Y).trace)`!
  -- Show `ker trMap ≤ ker (Y ↦ φ (G * Y * F))`!
  let trMap : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (Fin a₀ → ℂ) :=
    { toFun := fun Y j => (F * A_bas j * G * Y).trace
      map_add' := fun Y₁ Y₂ => by funext j; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Y => by funext j; simp [Matrix.trace_smul] }
  let φ' : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => φ (G * Y * F)
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c Y => by simp [map_smul] }
  have hker_le : LinearMap.ker trMap ≤ LinearMap.ker φ' := by
    intro Y hY
    rw [LinearMap.mem_ker] at hY ⊢
    -- Show `G * Y * F = 0` by checking `((G * Y * F)ᴴ * (G * Y * F)).trace = 0`!
    have htr_all : ∀ X : Matrix (Fin k) (Fin k) ℂ, (F * X * G * Y).trace = 0 := by
      intro X
      have hmem := hspan X
      refine Submodule.span_induction (p := fun Z _ => (Z * Y).trace = 0)
        (fun Z hZ => ?_) (by simp)
        (fun Z₁ Z₂ _ _ h1 h2 => by rw [Matrix.add_mul, Matrix.trace_add, h1, h2, add_zero])
        (fun c Z _ h => by rw [Matrix.smul_mul, Matrix.trace_smul, h, smul_zero]) hmem
      rcases hZ with ⟨j, rfl⟩
      exact congrFun hY j
    have hnorm0 : complexMatFrobSq (G * Y * F) = 0 := by
      have htr0 : ((G * Y * F)ᴴ * (G * Y * F)).trace = 0 := by
        have h1 : (G * Y * F)ᴴ * (G * Y * F) = ((G * Y * F)ᴴ * G) * Y * F := by
          simp [Matrix.mul_assoc]
        have h2 : (((G * Y * F)ᴴ * G) * Y * F).trace = (F * ((G * Y * F)ᴴ * G) * Y).trace := by
          rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
        have h3 : F * ((G * Y * F)ᴴ * G) = F * (G * Y * F)ᴴ * G := by simp [Matrix.mul_assoc]
        rw [h1, h2, h3]
        exact htr_all (G * Y * F)ᴴ
      have hc0 : (complexMatFrobSq (G * Y * F) : ℂ) = 0 := by
        rw [complexMatFrobSq_eq_trace, htr0]
      exact Complex.ofReal_eq_zero.mp hc0
    have hGYF0 : G * Y * F = 0 := by
      ext r s
      unfold complexMatFrobSq at hnorm0
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg ‖(G * Y * F) i j‖).mp hnorm0 r (Finset.mem_univ r)
      have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖(G * Y * F) r j‖).mp hr0 s (Finset.mem_univ s)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs0)
    change φ (G * Y * F) = 0
    rw [hGYF0, map_zero]
  -- Factor `φ'` through `LinearMap.range trMap ≤ (Fin a₀ → ℂ)` and extend to a functional on `Fin a₀ → ℂ`!
  let ψ_rng : LinearMap.range trMap →ₗ[ℂ] ℂ :=
    { toFun := fun v => φ' v.2.choose
      map_add' := fun u v => by
        have hdiff : (u + v).2.choose - (u.2.choose + v.2.choose) ∈ LinearMap.ker trMap := by
          rw [LinearMap.mem_ker, map_sub, map_add, (u + v).2.choose_spec, u.2.choose_spec, v.2.choose_spec]
          change (u.1 + v.1) - (u.1 + v.1) = 0
          exact sub_self _
        have h0 := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_add] at h0
        exact sub_eq_zero.mp h0
      map_smul' := fun r u => by
        have hdiff : (r • u).2.choose - r • u.2.choose ∈ LinearMap.ker trMap := by
          rw [LinearMap.mem_ker, map_sub, map_smul, (r • u).2.choose_spec, u.2.choose_spec]
          change r • u.1 - r • u.1 = 0
          exact sub_self _
        have h0 := hker_le hdiff
        rw [LinearMap.mem_ker, map_sub, map_smul] at h0
        exact sub_eq_zero.mp h0 }
  obtain ⟨M_c, hMc⟩ := Submodule.exists_isCompl (LinearMap.range trMap)
  let proj : (Fin a₀ → ℂ) →ₗ[ℂ] LinearMap.range trMap :=
    (LinearMap.fst ℂ (LinearMap.range trMap) M_c).comp
      (Submodule.prodEquivOfIsCompl (LinearMap.range trMap) M_c hMc).symm.toLinearMap
  let ext_φ : (Fin a₀ → ℂ) →ₗ[ℂ] ℂ := ψ_rng.comp proj
  refine ⟨fun j => ext_φ (Pi.single j 1), fun Y => ?_⟩
  have hproj_Y : proj (trMap Y) = ⟨trMap Y, ⟨Y, rfl⟩⟩ := by
    have h1 : (Submodule.prodEquivOfIsCompl (LinearMap.range trMap) M_c hMc) (⟨trMap Y, ⟨Y, rfl⟩⟩, (0 : M_c)) = trMap Y := by simp
    dsimp only [proj]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    conv_lhs => rw [← h1]
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hext_Y : ext_φ (trMap Y) = φ' Y := by
    dsimp only [ext_φ]; rw [LinearMap.comp_apply, hproj_Y]
    dsimp only [ψ_rng, LinearMap.coe_mk, AddHom.coe_mk]
    have hdiff : (⟨trMap Y, ⟨Y, rfl⟩⟩ : LinearMap.range trMap).2.choose - Y ∈ LinearMap.ker trMap := by
      rw [LinearMap.mem_ker, map_sub, (⟨trMap Y, ⟨Y, rfl⟩⟩ : LinearMap.range trMap).2.choose_spec, sub_self]
    have h0 := hker_le hdiff
    rw [LinearMap.mem_ker, map_sub] at h0
    exact sub_eq_zero.mp h0
  rw [← show φ' Y = φ (G * Y * F) from rfl, ← hext_Y]
  have hexp : trMap Y = ∑ j : Fin a₀, (trMap Y j) • Pi.single j (1 : ℂ) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- Elementary factorial lower bound: `(q : ℝ)^q ≤ (3 : ℝ)^q * (q.factorial : ℝ)` (in fact `(q / e)^q ≤ q!`). -/
private lemma pow_le_exp_mul_factorial (q : ℕ) :
    (q : ℝ) ^ q ≤ (Real.exp 1) ^ q * (q.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (q : ℝ) (Nat.cast_nonneg q) q
  rw [← mul_one (q : ℝ), Real.exp_natCast_mul] at h
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have h1 := (div_le_iff₀ hfact_pos).mp h
  simpa [mul_comm] using h1

/-- Elementary binomial upper bound: `(n.choose j : ℝ) ≤ ((e * n) / j)^j` for `1 ≤ j`. -/
private lemma choose_le_exp_div_pow (n j : ℕ) (hj : 1 ≤ j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hdesc : n.choose j * j.factorial ≤ n ^ j := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n j
  have hcast : (n.choose j : ℝ) * (j.factorial : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast hdesc
  have hfac := pow_le_exp_mul_factorial j
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hj_pos j)]
  calc (n.choose j : ℝ) * (j : ℝ) ^ j
    _ ≤ (n.choose j : ℝ) * ((Real.exp 1) ^ j * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
    _ = (Real.exp 1) ^ j * ((n.choose j : ℝ) * (j.factorial : ℝ)) := by ring
    _ ≤ (Real.exp 1) ^ j * (n : ℝ) ^ j := mul_le_mul_of_nonneg_left hcast (by positivity)

private lemma choose_mono_of_two_mul_le {n a b : ℕ} (hab : a ≤ b) (h2b : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  have hstep : ∀ k, 2 * (k + 1) ≤ n → n.choose k ≤ n.choose (k + 1) := by
    intro k hk
    have hmul := Nat.choose_succ_right_eq n k
    have hle : n.choose k * (k + 1) ≤ n.choose k * (n - k) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hmul] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hgen : ∀ d, 2 * (a + d) ≤ n → n.choose a ≤ n.choose (a + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hstep (a + d) (by omega))
  exact hgen d h2b

/-- **Analytic extraction from the binomial shattering inequality**:
If `1 ≤ t`, `1 ≤ a₀`, `2 ^ t ≤ ∑_{j=0}^v (2 * a₀ * t).choose j * (2 * t).choose j`, then
`t ≤ 80 * (v + 1) * Real.log (2 + (a₀ : ℝ))`. -/
private lemma shattering_t_le_of_binom {t a₀ v : ℕ} (ht : 1 ≤ t) (ha₀ : 1 ≤ a₀)
    (hbinom : 2 ^ t ≤ ∑ j ∈ Finset.range (v + 1), (2 * a₀ * t).choose j * (2 * t).choose j) :
    (t : ℝ) ≤ 80 * ((v + 1 : ℕ) : ℝ) * Real.log (2 + (a₀ : ℝ)) := by
  have hlog_ge : (1 : ℝ) ≤ Real.log (2 + (a₀ : ℝ)) := by
    have h3 : (3 : ℝ) ≤ 2 + (a₀ : ℝ) := by
      have : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + (a₀ : ℝ)) := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  by_cases hvt : t ≤ v
  · have h1 : (t : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ v + 1 by omega)
    nlinarith
  · push Not at hvt
    -- Now `v < t`. Note `v ≥ 1` since if `v = 0` then `2^t ≤ 1` contradicts `1 ≤ t`!
    have hv1 : 1 ≤ v := by
      by_contra hv0
      have hv_eq : v = 0 := by omega
      rw [hv_eq] at hbinom
      simp at hbinom
      have : 2 ≤ 2 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht)
      omega
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have ha0_pos : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast ha₀
    -- For every `j ∈ range (v + 1)`: `(2 a₀ t).choose j * (2 t).choose j ≤ (4 e² a₀ (t/v)²)^v`!
    have hterm_le : ∀ j ∈ Finset.range (v + 1),
        ((2 * a₀ * t).choose j * (2 * t).choose j : ℝ) ≤
          (4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v := by
      intro j hj
      have hjv : j ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbase_ge1 : (1 : ℝ) ≤ 4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀
        have h2 : (1 : ℝ) ≤ ((t : ℝ) / (v : ℝ)) ^ 2 :=
          one_le_pow₀ ((one_le_div hv_pos).mpr (by exact_mod_cast hvt.le))
        have h3 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
        have h13 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 * (a₀ : ℝ) := by nlinarith
        nlinarith
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
        exact one_le_pow₀ hbase_ge1
      · -- Note `(2 a₀ t).choose j` and `(2 t).choose j` are increasing in `j` for `j ≤ v < t`!
        have hmono1 : (2 * a₀ * t).choose j ≤ (2 * a₀ * t).choose v := by
          refine choose_mono_of_two_mul_le hjv ?_
          have : 2 * t ≤ 2 * a₀ * t := by nlinarith
          omega
        have hmono2 : (2 * t).choose j ≤ (2 * t).choose v :=
          choose_mono_of_two_mul_le hjv (by omega)
        have h1 := choose_le_exp_div_pow (2 * a₀ * t) v hv1
        have h2 := choose_le_exp_div_pow (2 * t) v hv1
        calc ((2 * a₀ * t).choose j * (2 * t).choose j : ℝ)
          _ ≤ ((2 * a₀ * t).choose v * (2 * t).choose v : ℝ) := by exact_mod_cast Nat.mul_le_mul hmono1 hmono2
          _ ≤ (Real.exp 1 * ((2 * a₀ * t : ℕ) : ℝ) / (v : ℝ)) ^ v *
                (Real.exp 1 * ((2 * t : ℕ) : ℝ) / (v : ℝ)) ^ v :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = ((Real.exp 1 * ((2 * a₀ * t : ℕ) : ℝ) / (v : ℝ)) *
                (Real.exp 1 * ((2 * t : ℕ) : ℝ) / (v : ℝ))) ^ v := (mul_pow _ _ _).symm
          _ = (4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v := by
              congr 1; push_cast; ring
    have hsum_le : (2 : ℝ) ^ t ≤
        ((v + 1 : ℕ) : ℝ) * (4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v := by
      have hcast : ((2 ^ t : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (v + 1), ((2 * a₀ * t).choose j * (2 * t).choose j : ℝ) := by
        exact_mod_cast hbinom
      have h1 : ∑ j ∈ Finset.range (v + 1), ((2 * a₀ * t).choose j * (2 * t).choose j : ℝ) ≤
          ∑ _j ∈ Finset.range (v + 1), (4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v :=
        Finset.sum_le_sum hterm_le
      simpa using hcast.trans h1
    have hv1_le_2v : ((v + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ v := by
      have : v + 1 ≤ 2 ^ v := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    have hcomb : (2 : ℝ) ^ t ≤ (8 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v := by
      calc (2 : ℝ) ^ t
        _ ≤ (2 : ℝ) ^ v * (4 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v :=
            hsum_le.trans (mul_le_mul_of_nonneg_right hv1_le_2v (by positivity))
        _ = (8 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) ^ v := by
            rw [← mul_pow]; congr 1; ring
    -- Take logarithms: `t * log 2 ≤ v * (log(8 e^2 a₀) + 2 * log(t/v))`!
    -- Use `log(t/v) ≤ (t/v) / 8 + log 8`? Even simpler: `log(u) = log(u/8) + log 8 ≤ u/8 - 1 + log 8 ≤ u/8 + 2`!
    -- So `2 * v * log(t/v) ≤ t / 4 + 4 * v`, while `t * log 2 ≥ t / 2`, leaving `t / 4 ≤ v * (log(8 e^2 a₀) + 4)`!
    have hlog := Real.log_le_log (by positivity) hcomb
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog_split : Real.log (8 * (Real.exp 1) ^ 2 * (a₀ : ℝ) * ((t : ℝ) / (v : ℝ)) ^ 2) =
        Real.log (8 * (Real.exp 1) ^ 2) + Real.log (a₀ : ℝ) + 2 * Real.log ((t : ℝ) / (v : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) ha0_pos.ne',
        Real.log_pow]; ring
    rw [hlog_split] at hlog
    have hlog_tv : Real.log ((t : ℝ) / (v : ℝ)) ≤ ((t : ℝ) / (v : ℝ)) / 8 + Real.log 8 := by
      have h1 : Real.log (((t : ℝ) / (v : ℝ)) / 8) ≤ ((t : ℝ) / (v : ℝ)) / 8 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      linarith
    have hlog8 : Real.log 8 ≤ 3 := by
      have h8 : (8 : ℝ) ≤ Real.exp 3 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h8
    have hlog8e2 : Real.log (8 * (Real.exp 1) ^ 2) ≤ 5 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
      norm_num at *
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    have hloga : Real.log (a₀ : ℝ) ≤ Real.log (2 + (a₀ : ℝ)) :=
      Real.log_le_log ha0_pos (by linarith)
    have hmul_tv : (v : ℝ) * (((t : ℝ) / (v : ℝ)) / 8) = (t : ℝ) / 8 := by
      field_simp [hv_pos.ne']
    have hbound1 : (t : ℝ) / 2 ≤ (v : ℝ) * (5 + Real.log (2 + (a₀ : ℝ)) + 2 * (((t : ℝ) / (v : ℝ)) / 8 + 3)) := by
      have h1 : (t : ℝ) / 2 ≤ (t : ℝ) * Real.log 2 := by nlinarith
      have h2 : Real.log (8 * (Real.exp 1) ^ 2) + Real.log (a₀ : ℝ) + 2 * Real.log ((t : ℝ) / (v : ℝ)) ≤
          5 + Real.log (2 + (a₀ : ℝ)) + 2 * (((t : ℝ) / (v : ℝ)) / 8 + 3) := by linarith
      exact h1.trans (hlog.trans (mul_le_mul_of_nonneg_left h2 hv_pos.le))
    have hbound2 : (v : ℝ) * (5 + Real.log (2 + (a₀ : ℝ)) + 2 * (((t : ℝ) / (v : ℝ)) / 8 + 3)) =
        (v : ℝ) * (11 + Real.log (2 + (a₀ : ℝ))) + (t : ℝ) / 4 := by
      have h1 : (v : ℝ) * (2 * (((t : ℝ) / (v : ℝ)) / 8)) = (t : ℝ) / 4 := by
        field_simp [hv_pos.ne']; ring
      nlinarith
    rw [hbound2] at hbound1
    have hv_le : (v : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ v
    nlinarith

private lemma rank_map_field_eq {K : Type*} [Field K] {k : ℕ}
    (f g : K →+* ℂ) (M : Matrix (Fin k) (Fin k) K) :
    (M.map f).rank = (M.map g).rank :=
  (rank_map_field f M).trans (rank_map_field g M).symm

private lemma stableRank_map_field_eq {K : Type*} [Field K] {k : ℕ}
    (f g : K →+* ℂ) (M : Matrix (Fin k) (Fin k) K) :
    stableRank (M.map f) = stableRank (M.map g) := by
  unfold stableRank
  have hpow : ∀ (h : K →+* ℂ) (n : ℕ), (M.map h) ^ n = (M ^ n).map h := fun h n => by
    induction n with
    | zero => exact (Matrix.map_one h (map_zero h) (map_one h)).symm
    | succ n ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
  rw [hpow f k, hpow g k]
  exact rank_map_field_eq f g (M ^ k)

set_option maxHeartbeats 800000 in
/-- **Complex shattering bound** (Appendix A, `.tex:844–894`):
Given a finite complex matrix monoid `S ⊆ M_k(ℂ)` (`1 ≤ k`), parameter `Δ ≥ 1`, idempotents
`a^ω, b^ω ∈ S` with `F = 1 - a^ω`, `G = 1 - b^ω` of rank `≤ Δ`, a basis `F * A_j * G` (`j : Fin a₀`,
`1 ≤ a₀ ≤ Δ^2`) of `F * M_k(ℂ) * G` with `A_j ∈ S`, matrices `U_r ∈ S` (`r : Fin t`, `1 ≤ t`),
and `2^t` matrices `T_x ∈ S ∪ {0}` (`x : X`, `|X| = 2^t`) such that every `T_x ∈ S` has
`stableRank T_x ≥ k - Δ` and every `A_j * U_r ∈ S` has `stableRank (A_j * U_r) ≥ k - Δ`,
if every function `X → ℂ` lies in the `ℂ`-span of degree-`≤ 2t` monomials in the `2 * a₀ * t`
coordinates `z_{r, j}(x) = (F * A_j * G * U_r * T_x).trace` and their conjugates, then
`t ≤ 2 * 10^8 * Δ^2 * Real.log (2 + (Δ : ℝ))`. -/
theorem complex_shattering_bound {k Δ a₀ t : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (ha₀1 : 1 ≤ a₀) (ha₀ : a₀ ≤ Δ ^ 2) (ht : 1 ≤ t)
    (hcardX : Fintype.card X = 2 ^ t)
    (S : Set (Matrix (Fin k) (Fin k) ℂ)) (hS_fin : S.Finite)
    (hS_one : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ S)
    (hS_mul : ∀ M₁ ∈ S, ∀ M₂ ∈ S, M₁ * M₂ ∈ S)
    (eA eB : Matrix (Fin k) (Fin k) ℂ) (heA : eA ∈ S) (heB : eB ∈ S)
    (hF_rank : (1 - eA).rank ≤ Δ) (hG_rank : (1 - eB).rank ≤ Δ)
    (A_bas : Fin a₀ → Matrix (Fin k) (Fin k) ℂ) (hA_mem : ∀ j, A_bas j ∈ S)
    (U_sel : Fin t → Matrix (Fin k) (Fin k) ℂ) (hU_mem : ∀ r, U_sel r ∈ S)
    (T_pt : X → Matrix (Fin k) (Fin k) ℂ) (hT_mem : ∀ x, T_pt x ∈ S ∨ T_pt x = 0)
    (hT_srank : ∀ x, T_pt x ∈ S → T_pt x ≠ 0 → k - Δ ≤ stableRank (T_pt x))
    (hAU_srank : ∀ j r, k - Δ ≤ stableRank (A_bas j * U_sel r))
    (hspan : Submodule.span ℂ (Set.range fun α : MonLe (2 * (t * a₀)) (2 * t) =>
        fun x : X => ∏ s : Fin (2 * (t * a₀)),
          (if h : s.1 < t * a₀ then
            ((1 - eA) * A_bas ⟨s.1 % a₀, Nat.mod_lt _ ha₀1⟩ * (1 - eB) *
              U_sel ⟨s.1 / a₀, Nat.div_lt_of_lt_mul (Nat.mul_comm t a₀ ▸ h)⟩ * T_pt x).trace
          else
            star (((1 - eA) * A_bas ⟨(s.1 - t * a₀) % a₀, Nat.mod_lt _ ha₀1⟩ * (1 - eB) *
              U_sel ⟨(s.1 - t * a₀) / a₀, Nat.div_lt_of_lt_mul (by
                have hs : s.1 - t * a₀ < t * a₀ := by omega
                exact Nat.mul_comm t a₀ ▸ hs)⟩ * T_pt x).trace)) ^ (α.1 s)) = ⊤) :
    (t : ℝ) ≤ 2 * (10 : ℝ) ^ 8 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) := by
  classical
  let m : ℕ := t * a₀
  let idxR : Fin m → Fin t := fun s => ⟨s.1 / a₀, Nat.div_lt_of_lt_mul (Nat.mul_comm t a₀ ▸ s.2)⟩
  let idxJ : Fin m → Fin a₀ := fun s => ⟨s.1 % a₀, Nat.mod_lt _ ha₀1⟩
  let F : Matrix (Fin k) (Fin k) ℂ := 1 - eA
  let G : Matrix (Fin k) (Fin k) ℂ := 1 - eB
  let z : Fin m → X → ℂ := fun s x => (F * A_bas (idxJ s) * G * U_sel (idxR s) * T_pt x).trace
  -- Step 1: Apply `exists_sqfree_trace_det_ne_zero`!
  obtain ⟨v, p, ι, hbinom, hv_le_2p, hdet_ne⟩ := exists_sqfree_trace_det_ne_zero ht hcardX z hspan
  -- From `hbinom`: `t ≤ 80 * (v + 1) * log(2 + a₀ * t)`? Wait: in `exists_sqfree_trace_det_ne_zero`,
  -- `2 * m = 2 * a₀ * t`, which matches `shattering_t_le_of_binom` EXACTLY!
  have ht_le_v : (t : ℝ) ≤ 80 * ((v + 1 : ℕ) : ℝ) * Real.log (2 + (a₀ : ℝ)) := by
    apply shattering_t_le_of_binom ht ha₀1
    have h2m : 2 * m = 2 * a₀ * t := by dsimp only [m]; ring
    rwa [h2m] at hbinom
  -- Step 2: Bound `p ≤ 500000 * Δ^2` using Lemma 12 (`squarefree_trace_volume`) + conjugate embedding + John position!
  have hp_le : p ≤ 500000 * Δ ^ 2 := by
    by_cases hp4 : p < 4
    · have : 1 ≤ Δ ^ 2 := one_le_pow₀ hΔ; omega
    · push Not at hp4
      let q : ℕ := p / 4
      have hq1 : 1 ≤ q := by omega
      have h4q : 4 * q ≤ p := Nat.mul_div_le p 4
      obtain ⟨pts, hβ_ne⟩ := hdet_ne q (by omega)
      let M_ev : Matrix (SqFreeIdx p q) (SqFreeIdx p q) ℂ :=
        Matrix.of fun I J => ∏ i ∈ I.1, z (ι i) (pts J)
      let β : ℂ := M_ev.det
      -- Show `IsIntegral ℤ β`: every `z s x` is an integer linear combination of traces of elements of `S ∪ {0}`!
      have hz_int : ∀ s x, IsIntegral ℤ (z s x) := by
        intro s x
        rcases hT_mem x with hTxS | hTx0
        · -- Expand `(1 - eA) * A * (1 - eB) * U * T = A*U*T - eA*A*U*T - A*eB*U*T + eA*A*eB*U*T`!
          have hexp : F * A_bas (idxJ s) * G * U_sel (idxR s) * T_pt x =
              A_bas (idxJ s) * U_sel (idxR s) * T_pt x
              - eA * A_bas (idxJ s) * U_sel (idxR s) * T_pt x
              - A_bas (idxJ s) * eB * U_sel (idxR s) * T_pt x
              + eA * A_bas (idxJ s) * eB * U_sel (idxR s) * T_pt x := by
            dsimp only [F, G]
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            abel
          have hfin_pow : ∀ M ∈ S, (Set.range fun n : ℕ => M ^ n).Finite := by
            intro M hM
            have hsub : Set.range (fun n : ℕ => M ^ n) ⊆ S := by
              rintro _ ⟨n, rfl⟩
              dsimp only
              induction n with
              | zero => exact hS_one
              | succ n ih => rw [pow_succ]; exact hS_mul _ ih _ hM
            exact hS_fin.subset hsub
          dsimp only [z]; rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
          refine ((isIntegral_trace_of_finite_powers _ (hfin_pow _ (hS_mul _ (hS_mul _ (hA_mem _) _ (hU_mem _)) _ hTxS))).sub
            (isIntegral_trace_of_finite_powers _ (hfin_pow _ (hS_mul _ (hS_mul _ (hS_mul _ heA _ (hA_mem _)) _ (hU_mem _)) _ hTxS)))).sub
            (isIntegral_trace_of_finite_powers _ (hfin_pow _ (hS_mul _ (hS_mul _ (hS_mul _ (hA_mem _) _ heB) _ (hU_mem _)) _ hTxS))) |>.add
            (isIntegral_trace_of_finite_powers _ (hfin_pow _ (hS_mul _ (hS_mul _ (hS_mul _ (hS_mul _ heA _ (hA_mem _)) _ heB) _ (hU_mem _)) _ hTxS)))
        · simp [z, hTx0]; exact isIntegral_zero
      have hβ_int : IsIntegral ℤ β := by
        dsimp only [β]
        rw [Matrix.det_apply]
        change (∑ σ : Equiv.Perm (SqFreeIdx p q), Equiv.Perm.sign σ • ∏ J, M_ev (σ J) J) ∈ integralClosure ℤ ℂ
        refine (integralClosure ℤ ℂ).sum_mem fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        refine (integralClosure ℤ ℂ).mul_mem (isIntegral_intCast _) ?_
        refine (integralClosure ℤ ℂ).prod_mem fun J _ => ?_
        dsimp only [M_ev, Matrix.of_apply]
        exact (integralClosure ℤ ℂ).prod_mem fun i _ => hz_int (ι i) (pts J)
      -- Collect all entries of all matrices in `S` into a finite set `E : Finset ℂ`!
      let S_finset : Finset (Matrix (Fin k) (Fin k) ℂ) := hS_fin.toFinset
      let E : Finset ℂ := S_finset.biUnion fun M =>
        Finset.univ.biUnion fun r : Fin k => Finset.univ.image fun c : Fin k => M r c
      let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (E : Set ℂ)
      have hmem_L_mat : ∀ M ∈ S, ∀ r c : Fin k, M r c ∈ L := fun M hM r c => by
        apply IntermediateField.subset_adjoin ℚ (E : Set ℂ)
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨M, hS_fin.mem_toFinset.mpr hM, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩⟩
      have hmem_L_or0 : ∀ M, (M ∈ S ∨ M = 0) → ∀ r c : Fin k, M r c ∈ L := fun M hM r c => by
        rcases hM with h | rfl
        · exact hmem_L_mat M h r c
        · simp
      have hmem_L_mul : ∀ M₁ M₂ : Matrix (Fin k) (Fin k) ℂ,
          (∀ r c, M₁ r c ∈ L) → (∀ r c, M₂ r c ∈ L) → ∀ r c, (M₁ * M₂) r c ∈ L := by
        intro M₁ M₂ h1 h2 r c
        rw [Matrix.mul_apply]
        exact L.sum_mem fun j _ => L.mul_mem (h1 r j) (h2 j c)
      have hmem_L_sub : ∀ M₁ M₂ : Matrix (Fin k) (Fin k) ℂ,
          (∀ r c, M₁ r c ∈ L) → (∀ r c, M₂ r c ∈ L) → ∀ r c, (M₁ - M₂) r c ∈ L := fun M₁ M₂ h1 h2 r c =>
        L.sub_mem (h1 r c) (h2 r c)
      have hmem_L_z : ∀ s x, z s x ∈ L := by
        intro s x
        have hF_L : ∀ r c, F r c ∈ L := hmem_L_sub 1 eA (hmem_L_mat 1 hS_one) (hmem_L_mat eA heA)
        have hG_L : ∀ r c, G r c ∈ L := hmem_L_sub 1 eB (hmem_L_mat 1 hS_one) (hmem_L_mat eB heB)
        have hFA_L := hmem_L_mul F (A_bas (idxJ s)) hF_L (hmem_L_mat _ (hA_mem (idxJ s)))
        have hFAG_L := hmem_L_mul _ G hFA_L hG_L
        have hFAGU_L := hmem_L_mul _ (U_sel (idxR s)) hFAG_L (hmem_L_mat _ (hU_mem (idxR s)))
        have hprod_L := hmem_L_mul _ (T_pt x) hFAGU_L (hmem_L_or0 _ (hT_mem x))
        exact L.sum_mem fun r _ => hprod_L r r
      have hβ_mem : β ∈ L := by
        dsimp only [β]; rw [Matrix.det_apply]
        refine L.sum_mem fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]
        exact L.mul_mem (L.intCast_mem _) (L.prod_mem fun J _ => L.prod_mem fun i _ => hmem_L_z (ι i) (pts J))
      -- Step 3: Apply `exists_algHom_norm_ge_one_of_isIntegral` to get `φ : L →ₐ[ℚ] ℂ` with `1 ≤ ‖φ ⟨β, hβ_mem⟩‖`!
      obtain ⟨φ, hφ_ge1⟩ := exists_algHom_norm_ge_one_of_isIntegral E hβ_mem hβ_int hβ_ne
      -- Transport matrices with entries in `L` via `φ`!
      let mapL : Matrix (Fin k) (Fin k) L → Matrix (Fin k) (Fin k) ℂ := fun M => M.map φ.toRingHom
      let liftMat (M : Matrix (Fin k) (Fin k) ℂ) (hM : ∀ r c, M r c ∈ L) : Matrix (Fin k) (Fin k) L :=
        Matrix.of fun r c => ⟨M r c, hM r c⟩
      have hmap_mul : ∀ (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) h1 h2,
          mapL (liftMat (M₁ * M₂) (hmem_L_mul M₁ M₂ h1 h2)) =
            mapL (liftMat M₁ h1) * mapL (liftMat M₂ h2) := by
        intro M₁ M₂ h1 h2
        dsimp only [mapL]
        rw [← Matrix.map_mul]
        congr 1; ext r c; simp [liftMat, Matrix.mul_apply]
      have hmap_sub : ∀ (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) h1 h2,
          mapL (liftMat (M₁ - M₂) (hmem_L_sub M₁ M₂ h1 h2)) =
            mapL (liftMat M₁ h1) - mapL (liftMat M₂ h2) := by
        intro M₁ M₂ h1 h2; ext r c
        simp only [mapL, liftMat, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply]
        rw [← map_sub]; congr 1
      have hmap_one : mapL (liftMat 1 (hmem_L_mat 1 hS_one)) = 1 := by
        ext r c
        by_cases hrc : r = c
        · subst hrc
          simp only [mapL, liftMat, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply_eq]
          exact map_one φ.toRingHom
        · simp only [mapL, liftMat, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply_ne hrc]
          exact map_zero φ.toRingHom
      have hmap_rank : ∀ (M : Matrix (Fin k) (Fin k) ℂ) (hM : ∀ r c, M r c ∈ L),
          (mapL (liftMat M hM)).rank = M.rank := fun M hM => by
        have h1 : (liftMat M hM).map L.val.toRingHom = M := by ext r c; rfl
        conv_rhs => rw [← h1]
        exact rank_map_field_eq φ.toRingHom L.val.toRingHom (liftMat M hM)
      have hmap_srank : ∀ (M : Matrix (Fin k) (Fin k) ℂ) (hM : ∀ r c, M r c ∈ L),
          stableRank (mapL (liftMat M hM)) = stableRank M := fun M hM => by
        have h1 : (liftMat M hM).map L.val.toRingHom = M := by ext r c; rfl
        conv_rhs => rw [← h1]
        exact stableRank_map_field_eq φ.toRingHom L.val.toRingHom (liftMat M hM)
      -- Transport the finite monoid `S` to `S' := {mapL (liftMat M _) | M ∈ S}` and put `S'` in complex John position!
      let S' : Set (Matrix (Fin k) (Fin k) ℂ) :=
        {Y | ∃ (M : Matrix (Fin k) (Fin k) ℂ) (hM : M ∈ S), Y = mapL (liftMat M (hmem_L_mat M hM))}
      have hS'_fin : S'.Finite := by
        have hsub : S' ⊆ (fun M : S => mapL (liftMat M.1 (hmem_L_mat M.1 M.2))) '' Set.univ := by
          rintro Y ⟨M, hM, rfl⟩; exact ⟨⟨M, hM⟩, trivial, rfl⟩
        have : Finite S := hS_fin.to_subtype
        exact (Set.finite_univ.image _).subset hsub
      have hS'_one : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ S' := ⟨1, hS_one, hmap_one.symm⟩
      have hS'_mul : ∀ Y₁ ∈ S', ∀ Y₂ ∈ S', Y₁ * Y₂ ∈ S' := by
        rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩
        exact ⟨M₁ * M₂, hS_mul M₁ hM₁ M₂ hM₂, (hmap_mul M₁ M₂ _ _).symm⟩
      obtain ⟨Jmat, hJ_unit, hJ_frob⟩ := exists_john_conjugation_frobenius_le_complex hk S' hS'_fin hS'_one hS'_mul
      have hJJinv : Jmat * Jmat⁻¹ = 1 := Matrix.mul_nonsing_inv Jmat (Matrix.isUnit_iff_isUnit_det Jmat |>.mp hJ_unit)
      have hJinvJ : Jmat⁻¹ * Jmat = 1 := Matrix.nonsing_inv_mul Jmat (Matrix.isUnit_iff_isUnit_det Jmat |>.mp hJ_unit)
      let conjJ (Y : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ := Jmat * Y * Jmat⁻¹
      have hconj_mul : ∀ Y₁ Y₂, conjJ (Y₁ * Y₂) = conjJ Y₁ * conjJ Y₂ := fun Y₁ Y₂ => by
        dsimp only [conjJ]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Jmat⁻¹ Jmat, hJinvJ, Matrix.one_mul]
      have hconj_sub : ∀ Y₁ Y₂, conjJ (Y₁ - Y₂) = conjJ Y₁ - conjJ Y₂ := fun Y₁ Y₂ => by
        dsimp only [conjJ]; rw [Matrix.mul_sub, Matrix.sub_mul]
      have hconj_trace : ∀ Y, (conjJ Y).trace = Y.trace := fun Y => by
        dsimp only [conjJ]; rw [Matrix.trace_mul_cycle, hJinvJ, Matrix.one_mul]
      have hconj_rank : ∀ Y, (conjJ Y).rank = Y.rank := fun Y => by
        have hJ_rk : Jmat.rank = k := by
          have hinj : Function.Injective Jmat.mulVecLin := fun u v h => by
            have := congrArg Jmat⁻¹.mulVec h
            change Jmat⁻¹ *ᵥ (Jmat *ᵥ u) = Jmat⁻¹ *ᵥ (Jmat *ᵥ v) at this
            rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJinvJ, Matrix.one_mulVec, Matrix.one_mulVec] at this
          rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
        have hJi_rk : Jmat⁻¹.rank = k := by
          have hinj : Function.Injective Jmat⁻¹.mulVecLin := fun u v h => by
            have := congrArg Jmat.mulVec h
            change Jmat *ᵥ (Jmat⁻¹ *ᵥ u) = Jmat *ᵥ (Jmat⁻¹ *ᵥ v) at this
            rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJJinv, Matrix.one_mulVec, Matrix.one_mulVec] at this
          rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
        exact rank_sandwich_eq hJ_rk hJi_rk Y
      have hconj_srank : ∀ Y, stableRank (conjJ Y) = stableRank Y := fun Y => by
        unfold stableRank
        have hpow : ∀ n, (conjJ Y) ^ n = conjJ (Y ^ n) := by
          intro n; induction n with
          | zero => dsimp only [conjJ]; rw [pow_zero, pow_zero, Matrix.mul_one, hJJinv]
          | succ n ih => rw [pow_succ, pow_succ, ih, hconj_mul]
        rw [hpow k, hconj_rank]
      -- Step 4: Factor transported traces as inner products of flattened `k²`-vectors `y_i` and `x_J`!
      let eA' := mapL (liftMat eA (hmem_L_mat eA heA))
      let eB' := mapL (liftMat eB (hmem_L_mat eB heB))
      let F' := 1 - eA'
      let G' := 1 - eB'
      have hF'_eq : F' = mapL (liftMat F (hmem_L_sub 1 eA (hmem_L_mat 1 hS_one) (hmem_L_mat eA heA))) := by
        dsimp only [F', F, eA']
        rw [hmap_sub 1 eA (hmem_L_mat 1 hS_one) (hmem_L_mat eA heA), hmap_one]
      have hG'_eq : G' = mapL (liftMat G (hmem_L_sub 1 eB (hmem_L_mat 1 hS_one) (hmem_L_mat eB heB))) := by
        dsimp only [G', G, eB']
        rw [hmap_sub 1 eB (hmem_L_mat 1 hS_one) (hmem_L_mat eB heB), hmap_one]
      have hF'_rk : F'.rank ≤ Δ := by
        rw [hF'_eq, hmap_rank]; exact hF_rank
      have hG'_rk : G'.rank ≤ Δ := by
        rw [hG'_eq, hmap_rank]; exact hG_rank
      let Y_mat : Fin p → Matrix (Fin k) (Fin k) ℂ := fun i =>
        conjJ (mapL (liftMat (A_bas (idxJ (ι i))) (hmem_L_mat _ (hA_mem _))) * G' *
          mapL (liftMat (U_sel (idxR (ι i))) (hmem_L_mat _ (hU_mem _))))
      let X_mat : SqFreeIdx p q → Matrix (Fin k) (Fin k) ℂ := fun J =>
        conjJ (mapL (liftMat (T_pt (pts J)) (hmem_L_or0 _ (hT_mem _))) * F')
      -- Express `φ(z (ι i) (pts J)) = (Y_mat i * X_mat J).trace = ∑ r : Fin (k^2), y i r * x J r`!
      let e_k2 : Fin (k ^ 2) ≃ Fin k × Fin k := (Fintype.equivFinOfCardEq (by simp [sq])).symm
      let y_vec : Fin p → (Fin (k ^ 2) → ℂ) := fun i r => Y_mat i (e_k2 r).1 (e_k2 r).2
      let x_vec : SqFreeIdx p q → (Fin (k ^ 2) → ℂ) := fun J r => X_mat J (e_k2 r).2 (e_k2 r).1
      have hdot_eq : ∀ i J, (∑ r : Fin (k ^ 2), y_vec i r * x_vec J r) =
          φ ⟨z (ι i) (pts J), hmem_L_z (ι i) (pts J)⟩ := by
        intro i J
        have h1 : (∑ r : Fin (k ^ 2), y_vec i r * x_vec J r) = (Y_mat i * X_mat J).trace := by
          rw [← Equiv.sum_comp e_k2.symm]
          simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, y_vec, x_vec,
            Equiv.apply_symm_apply]
        rw [h1]
        dsimp only [Y_mat, X_mat]
        rw [← hconj_mul, hconj_trace]
        -- Cyclic trace: `(A' * G' * U' * (T' * F')).trace = (F' * A' * G' * U' * T').trace = φ(z)`!
        have hcyc : (mapL (liftMat (A_bas (idxJ (ι i))) (hmem_L_mat _ (hA_mem _))) * G' *
            mapL (liftMat (U_sel (idxR (ι i))) (hmem_L_mat _ (hU_mem _))) *
            (mapL (liftMat (T_pt (pts J)) (hmem_L_or0 _ (hT_mem _))) * F')).trace =
            (F' * mapL (liftMat (A_bas (idxJ (ι i))) (hmem_L_mat _ (hA_mem _))) * G' *
            mapL (liftMat (U_sel (idxR (ι i))) (hmem_L_mat _ (hU_mem _))) *
            mapL (liftMat (T_pt (pts J)) (hmem_L_or0 _ (hT_mem _)))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        rw [hcyc, hF'_eq, hG'_eq, ← hmap_mul, ← hmap_mul, ← hmap_mul, ← hmap_mul]
        -- Trace commutes with `mapL`: `((liftMat M _).map φ).trace = φ ⟨M.trace, _⟩`!
        simp only [Matrix.trace, Matrix.diag, mapL, liftMat, Matrix.map_apply, Matrix.of_apply, z]
        rw [← map_sum]
        exact congrArg φ (Subtype.ext (by simp))
      -- Frobenius bounds `≤ 5 * √Δ` on `y_vec i` and `x_vec J` by Lemma 7 (`difference_frobenius_le_complex`)!
      have hy_frob : ∀ i : Fin p, ∑ r : Fin (k ^ 2), ‖y_vec i r‖ ^ 2 ≤ (5 * Real.sqrt (Δ : ℝ)) ^ 2 := by
        intro i
        have hsum_eq : ∑ r : Fin (k ^ 2), ‖y_vec i r‖ ^ 2 = complexMatFrobSq (Y_mat i) := by
          rw [← Equiv.sum_comp e_k2.symm]
          simp only [Fintype.sum_prod_type, complexMatFrobSq, y_vec, Equiv.apply_symm_apply]
        rw [hsum_eq]
        let A_m := conjJ (mapL (liftMat (A_bas (idxJ (ι i)) * U_sel (idxR (ι i)))
          (hmem_L_mat _ (hS_mul _ (hA_mem _) _ (hU_mem _)))))
        let B_m := conjJ (mapL (liftMat (A_bas (idxJ (ι i)) * eB * U_sel (idxR (ι i)))
          (hmem_L_mat _ (hS_mul _ (hS_mul _ (hA_mem _) _ heB) _ (hU_mem _)))))
        have hdiff_Y : A_m - B_m = Y_mat i := by
          dsimp only [A_m, B_m, Y_mat, G', eB']
          rw [← hconj_sub]
          congr 1
          have h1 : mapL (liftMat (A_bas (idxJ (ι i)) * U_sel (idxR (ι i)))
              (hmem_L_mat _ (hS_mul _ (hA_mem _) _ (hU_mem _)))) =
              mapL (liftMat (A_bas (idxJ (ι i))) (hmem_L_mat _ (hA_mem _))) *
              mapL (liftMat (U_sel (idxR (ι i))) (hmem_L_mat _ (hU_mem _))) :=
            hmap_mul _ _ (hmem_L_mat _ (hA_mem _)) (hmem_L_mat _ (hU_mem _))
          have h2 : mapL (liftMat (A_bas (idxJ (ι i)) * eB * U_sel (idxR (ι i)))
              (hmem_L_mat _ (hS_mul _ (hS_mul _ (hA_mem _) _ heB) _ (hU_mem _)))) =
              mapL (liftMat (A_bas (idxJ (ι i))) (hmem_L_mat _ (hA_mem _))) *
              mapL (liftMat eB (hmem_L_mat eB heB)) *
              mapL (liftMat (U_sel (idxR (ι i))) (hmem_L_mat _ (hU_mem _))) := by
            rw [← hmap_mul (A_bas (idxJ (ι i))) eB (hmem_L_mat _ (hA_mem _)) (hmem_L_mat eB heB),
              ← hmap_mul _ (U_sel (idxR (ι i))) _ (hmem_L_mat _ (hU_mem _))]
          rw [h1, h2]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [← hdiff_Y]
        have hAU_L : ∀ r c, (A_bas (idxJ (ι i)) * U_sel (idxR (ι i))) r c ∈ L :=
          hmem_L_mat _ (hS_mul _ (hA_mem _) _ (hU_mem _))
        have hA_S' : mapL (liftMat (A_bas (idxJ (ι i)) * U_sel (idxR (ι i))) hAU_L) ∈ S' :=
          ⟨_, hS_mul _ (hA_mem _) _ (hU_mem _), rfl⟩
        have hB_S' : mapL (liftMat (A_bas (idxJ (ι i)) * eB * U_sel (idxR (ι i))) _) ∈ S' :=
          ⟨_, hS_mul _ (hS_mul _ (hA_mem _) _ heB) _ (hU_mem _), rfl⟩
        have hA_fin : (Set.range fun n : ℕ => A_m ^ n).Finite := by
          have hsub : Set.range (fun n : ℕ => A_m ^ n) ⊆ conjJ '' S' := by
            rintro _ ⟨n, rfl⟩
            have hpow : ∀ n, A_m ^ n = conjJ ((mapL (liftMat (A_bas (idxJ (ι i)) * U_sel (idxR (ι i))) hAU_L)) ^ n) := by
              intro n; induction n with
              | zero => dsimp only [conjJ]; rw [pow_zero, pow_zero, Matrix.mul_one, hJJinv]
              | succ n ih => rw [pow_succ, pow_succ, ih, hconj_mul]
            have hmem_n : ∀ n, (mapL (liftMat (A_bas (idxJ (ι i)) * U_sel (idxR (ι i))) hAU_L)) ^ n ∈ S' := by
              intro n; induction n with
              | zero => exact hS'_one
              | succ n ih => rw [pow_succ]; exact hS'_mul _ ih _ hA_S'
            exact ⟨_, hmem_n n, (hpow n).symm⟩
          exact (hS'_fin.image _).subset hsub
        have hA_sr : k - Δ ≤ stableRank A_m := by
          dsimp only [A_m]; rw [hconj_srank, hmap_srank]; exact hAU_srank _ _
        have hdiff_rk : (A_m - B_m).rank ≤ Δ := by
          rw [hdiff_Y]; dsimp only [Y_mat]; rw [hconj_rank]
          exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hG'_rk)
        have hlem := difference_frobenius_le_complex A_m B_m (hJ_frob _ hA_S') (hJ_frob _ hB_S')
          (eigenvalue_zero_or_norm_one_of_finite_powers A_m hA_fin) hA_sr hdiff_rk
        have h25 : 2 + Real.sqrt 5 ≤ 5 := by
          have : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (hlem.trans (mul_le_mul_of_nonneg_right h25 (Real.sqrt_nonneg _))) 2
        rwa [Real.sq_sqrt (complexMatFrobSq_nonneg _)] at hsq
      have hx_frob : ∀ J : SqFreeIdx p q, ∑ r : Fin (k ^ 2), ‖x_vec J r‖ ^ 2 ≤ (5 * Real.sqrt (Δ : ℝ)) ^ 2 := by
        intro J
        have hsum_eq : ∑ r : Fin (k ^ 2), ‖x_vec J r‖ ^ 2 = complexMatFrobSq (X_mat J) := by
          rw [← Equiv.sum_comp e_k2.symm]
          simp only [Fintype.sum_prod_type, complexMatFrobSq, x_vec, Equiv.apply_symm_apply]
          rw [Finset.sum_comm]
        rw [hsum_eq]
        by_cases hT0 : T_pt (pts J) = 0
        · have hX0 : X_mat J = 0 := by
            dsimp only [X_mat, conjJ]
            have hmap0 : mapL (liftMat (T_pt (pts J)) (hmem_L_or0 _ (hT_mem _))) = 0 := by
              ext r c; simp only [mapL, liftMat, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
              have h0 : (⟨(T_pt (pts J)) r c, hmem_L_or0 _ (hT_mem _) r c⟩ : L) = 0 := by
                apply Subtype.ext; simp [hT0]
              rw [h0, map_zero]
            rw [hmap0, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
          rw [hX0]
          have h0 : complexMatFrobSq (0 : Matrix (Fin k) (Fin k) ℂ) = 0 := by
            unfold complexMatFrobSq; simp
          rw [h0]; positivity
        · have hTS : T_pt (pts J) ∈ S := (hT_mem (pts J)).resolve_right hT0
          let A_m := conjJ (mapL (liftMat (T_pt (pts J)) (hmem_L_mat _ hTS)))
          let B_m := conjJ (mapL (liftMat (T_pt (pts J) * eA) (hmem_L_mat _ (hS_mul _ hTS _ heA))))
          have hdiff_X : A_m - B_m = X_mat J := by
            dsimp only [A_m, B_m, X_mat, F', eA']
            rw [← hconj_sub]
            congr 1
            rw [hmap_mul (T_pt (pts J)) eA (hmem_L_mat _ hTS) (hmem_L_mat eA heA)]
            simp only [Matrix.mul_sub, Matrix.mul_one]
          rw [← hdiff_X]
          have hA_S' : mapL (liftMat (T_pt (pts J)) (hmem_L_mat _ hTS)) ∈ S' := ⟨_, hTS, rfl⟩
          have hB_S' : mapL (liftMat (T_pt (pts J) * eA) (hmem_L_mat _ (hS_mul _ hTS _ heA))) ∈ S' :=
            ⟨_, hS_mul _ hTS _ heA, rfl⟩
          have hA_fin : (Set.range fun n : ℕ => A_m ^ n).Finite := by
            have hsub : Set.range (fun n : ℕ => A_m ^ n) ⊆ conjJ '' S' := by
              rintro _ ⟨n, rfl⟩
              have hpow : ∀ n, A_m ^ n = conjJ ((mapL (liftMat (T_pt (pts J)) (hmem_L_mat _ hTS))) ^ n) := by
                intro n; induction n with
                | zero => dsimp only [conjJ]; rw [pow_zero, pow_zero, Matrix.mul_one, hJJinv]
                | succ n ih => rw [pow_succ, pow_succ, ih, hconj_mul]
              have hmem_n : ∀ n, (mapL (liftMat (T_pt (pts J)) (hmem_L_mat _ hTS))) ^ n ∈ S' := by
                intro n; induction n with
                | zero => exact hS'_one
                | succ n ih => rw [pow_succ]; exact hS'_mul _ ih _ hA_S'
              exact ⟨_, hmem_n n, (hpow n).symm⟩
            exact (hS'_fin.image _).subset hsub
          have hA_sr : k - Δ ≤ stableRank A_m := by
            dsimp only [A_m]; rw [hconj_srank, hmap_srank]; exact hT_srank _ hTS hT0
          have hdiff_rk : (A_m - B_m).rank ≤ Δ := by
            rw [hdiff_X]; dsimp only [X_mat]; rw [hconj_rank]
            exact (Matrix.rank_mul_le_right _ _).trans hF'_rk
          have hlem := difference_frobenius_le_complex A_m B_m (hJ_frob _ hA_S') (hJ_frob _ hB_S')
            (eigenvalue_zero_or_norm_one_of_finite_powers A_m hA_fin) hA_sr hdiff_rk
          have h25 : 2 + Real.sqrt 5 ≤ 5 := by
            have : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (hlem.trans (mul_le_mul_of_nonneg_right h25 (Real.sqrt_nonneg _))) 2
          rwa [Real.sq_sqrt (complexMatFrobSq_nonneg _)] at hsq
      -- Step 5: Apply Lemma 12 (`squarefree_trace_volume`) to `y_vec`, `x_vec` with `B = 5 * √Δ`!
      let B_vol : ℝ := 5 * Real.sqrt (Δ : ℝ)
      have hB_pos : 0 < B_vol := by
        have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
        positivity
      have hvol := squarefree_trace_volume hq1 h4q hB_pos y_vec hy_frob x_vec
      -- Notice the determinant on the LHS of `hvol` equals `φ ⟨β, hβ_mem⟩`!
      have hdet_eq_φβ : (Matrix.of fun (I J : SqFreeIdx p q) =>
          ∏ i ∈ I.1, ∑ r : Fin (k ^ 2), y_vec i r * x_vec J r).det = φ ⟨β, hβ_mem⟩ := by
        simp_rw [hdot_eq]
        rw [Matrix.det_apply]
        have hsum_L : (⟨β, hβ_mem⟩ : L) =
            ∑ σ : Equiv.Perm (SqFreeIdx p q),
              (Equiv.Perm.sign σ : ℤ) • ∏ J : SqFreeIdx p q, ∏ i ∈ (σ J).1, ⟨z (ι i) (pts J), hmem_L_z (ι i) (pts J)⟩ := by
          apply Subtype.ext
          change M_ev.det = _
          rw [Matrix.det_apply]
          simp [M_ev, Units.smul_def]
        rw [hsum_L, map_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [map_zsmul, Units.smul_def, map_prod]
        congr 1; refine Finset.prod_congr rfl fun J _ => by
          dsimp only [Matrix.of_apply]; rw [map_prod]
      rw [hdet_eq_φβ] at hvol
      have hprod_x : ∏ J : SqFreeIdx p q, (Real.sqrt (∑ r : Fin (k ^ 2), ‖x_vec J r‖ ^ 2)) ^ q ≤
          (B_vol ^ q) ^ (p.choose q) := by
        have hcard_sq : Fintype.card (SqFreeIdx p q) = p.choose q := by
          rw [Fintype.card_subtype]
          have : Finset.univ.filter (fun I : Finset (Fin p) => I.card = q) =
              (Finset.univ : Finset (Fin p)).powersetCard q := by ext I; simp [Finset.mem_powersetCard]
          rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        calc ∏ J : SqFreeIdx p q, (Real.sqrt (∑ r : Fin (k ^ 2), ‖x_vec J r‖ ^ 2)) ^ q
          _ ≤ ∏ _J : SqFreeIdx p q, B_vol ^ q :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun J _ =>
                pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hB_pos.le, hx_frob J⟩) q
          _ = (B_vol ^ q) ^ (p.choose q) := by rw [Finset.prod_const, Finset.card_univ, hcard_sq]
      have h1_le : (1 : ℝ) ≤ ((Real.exp 2 * B_vol ^ 2) ^ q / Real.sqrt (q.factorial : ℝ)) ^ (p.choose q) := by
        calc (1 : ℝ) ≤ ‖φ ⟨β, hβ_mem⟩‖ := hφ_ge1
          _ ≤ (((Real.exp 2 * B_vol) ^ q / Real.sqrt (q.factorial : ℝ)) ^ (p.choose q)) *
                (B_vol ^ q) ^ (p.choose q) := hvol.trans (mul_le_mul_of_nonneg_left hprod_x (by positivity))
          _ = ((Real.exp 2 * B_vol ^ 2) ^ q / Real.sqrt (q.factorial : ℝ)) ^ (p.choose q) := by
              rw [← mul_pow]; congr 1
              rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
      have hN_pos : 0 < p.choose q := Nat.choose_pos (by omega)
      -- Since `a^N ≥ 1` (`N > 0`, `a ≥ 0`), `a ≥ 1`, i.e., `√(q!) ≤ (e^2 * 25 * Δ)^q`!
      have hbase_ge1 : (1 : ℝ) ≤ (Real.exp 2 * B_vol ^ 2) ^ q / Real.sqrt (q.factorial : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hpow_lt : ((Real.exp 2 * B_vol ^ 2) ^ q / Real.sqrt (q.factorial : ℝ)) ^ (p.choose q) < 1 :=
          pow_lt_one₀ (by positivity) hlt hN_pos.ne'
        linarith
      have hfact_le : Real.sqrt (q.factorial : ℝ) ≤ (Real.exp 2 * B_vol ^ 2) ^ q :=
        (one_le_div (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos q)))).mp hbase_ge1
      have hq_pow_le : (q : ℝ) ^ q ≤ (Real.exp 1 * (Real.exp 2 * B_vol ^ 2) ^ 2) ^ q := by
        have hsq : (q.factorial : ℝ) ≤ ((Real.exp 2 * B_vol ^ 2) ^ 2) ^ q := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfact_le 2
          rw [Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm q 2, pow_mul] at h1
          exact h1
        calc (q : ℝ) ^ q ≤ (Real.exp 1) ^ q * (q.factorial : ℝ) := pow_le_exp_mul_factorial q
          _ ≤ (Real.exp 1) ^ q * ((Real.exp 2 * B_vol ^ 2) ^ 2) ^ q :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (Real.exp 1 * (Real.exp 2 * B_vol ^ 2) ^ 2) ^ q := (mul_pow _ _ _).symm
      have hq_le_real : (q : ℝ) ≤ Real.exp 1 * (Real.exp 2 * B_vol ^ 2) ^ 2 := by
        by_contra hgt; push Not at hgt
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by omega : q ≠ 0)
        linarith
      have hB2 : B_vol ^ 2 = 25 * (Δ : ℝ) := by
        dsimp only [B_vol]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      rw [hB2] at hq_le_real
      -- Bound `e^1 * (e^2 * 25 * Δ)^2 = 625 * e^5 * Δ^2 ≤ 100000 * Δ^2` (since `e < 2.72`, `e^5 < 150`, `625 * 150 = 93750 < 100000`)!
      have he5 : Real.exp 1 * (Real.exp 2) ^ 2 ≤ 150 := by
        have he1 : Real.exp 1 ≤ 272 / 100 := Real.exp_one_lt_d9.le.trans (by norm_num)
        have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he2]
        calc Real.exp 1 * ((Real.exp 1) ^ 2) ^ 2 = (Real.exp 1) ^ 5 := by ring
          _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 5
          _ ≤ 150 := by norm_num
      have hq_bound : (q : ℝ) ≤ 100000 * (Δ : ℝ) ^ 2 := by
        have h1 : Real.exp 1 * (Real.exp 2 * (25 * (Δ : ℝ))) ^ 2 =
            (Real.exp 1 * (Real.exp 2) ^ 2) * (625 * (Δ : ℝ) ^ 2) := by ring
        rw [h1] at hq_le_real
        nlinarith [sq_nonneg (Δ : ℝ)]
      have hq_nat : q ≤ 100000 * Δ ^ 2 := by exact_mod_cast hq_bound
      have hp_le4 : p ≤ 4 * q + 3 := by omega
      have hΔ2 : 1 ≤ Δ ^ 2 := one_le_pow₀ hΔ
      omega
  -- Step 3: Combine `ht_le_v`, `hv_le_2p`, `hp_le`, and `log(2 + a₀) ≤ 2 * log(2 + Δ)`!
  have hlog_a : Real.log (2 + (a₀ : ℝ)) ≤ 2 * Real.log (2 + (Δ : ℝ)) := by
    have h1 : 2 + (a₀ : ℝ) ≤ (2 + (Δ : ℝ)) ^ 2 := by
      have ha' : (a₀ : ℝ) ≤ (Δ : ℝ) ^ 2 := by exact_mod_cast ha₀
      have hΔ' : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      nlinarith
    calc Real.log (2 + (a₀ : ℝ)) ≤ Real.log ((2 + (Δ : ℝ)) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (2 + (Δ : ℝ)) := by rw [Real.log_pow]; norm_num
  have hv_bound : ((v + 1 : ℕ) : ℝ) ≤ 1000001 * (Δ : ℝ) ^ 2 := by
    have hΔ2 : 1 ≤ Δ ^ 2 := one_le_pow₀ hΔ
    have : v + 1 ≤ 1000001 * Δ ^ 2 := by omega
    exact_mod_cast this
  have hlog_pos : 0 ≤ Real.log (2 + (Δ : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith)
  have hlog_a_nn : 0 ≤ Real.log (2 + (a₀ : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
    linarith)
  calc (t : ℝ) ≤ 80 * ((v + 1 : ℕ) : ℝ) * Real.log (2 + (a₀ : ℝ)) := ht_le_v
    _ ≤ 80 * (1000001 * (Δ : ℝ) ^ 2) * (2 * Real.log (2 + (Δ : ℝ))) := by gcongr
    _ ≤ 2 * (10 : ℝ) ^ 8 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) := by nlinarith [sq_nonneg (Δ : ℝ)]


/-! ## Section 4: Irreducible Complex Batch Rank-Descent Step -/

/-- Helper: product of `m` quadratic sums in `M` variables expands as a linear combination of
monomials `MonLe M (2 * m)` (over a commutative ring `R`). -/
private lemma prod_quad_mem_span_monLe {R : Type*} [CommRing R] {X : Type*} {M m : ℕ}
    (u : Fin M → X → R)
    (b : Fin m → X → R)
    (hb : ∀ r : Fin m, b r ∈ Submodule.span R (Set.range fun α : MonLe M 2 =>
        fun x : X => ∏ s : Fin M, (u s x) ^ (α.1 s))) :
    ∀ (I : Finset (Fin m)),
      (fun x : X => ∏ r ∈ I, b r x) ∈
        Submodule.span R (Set.range fun α : MonLe M (2 * I.card) =>
          fun x : X => ∏ s : Fin M, (u s x) ^ (α.1 s)) := by
  classical
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    refine Submodule.subset_span ⟨⟨0, by simp⟩, ?_⟩
    funext x; simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have hmul_span : ∀ (D₁ D₂ : ℕ) (f g : X → R),
        f ∈ Submodule.span R (Set.range fun α : MonLe M D₁ => fun x => ∏ i : Fin M, (u i x) ^ (α.1 i)) →
        g ∈ Submodule.span R (Set.range fun β : MonLe M D₂ => fun x => ∏ i : Fin M, (u i x) ^ (β.1 i)) →
        (fun x => f x * g x) ∈
          Submodule.span R (Set.range fun γ : MonLe M (D₁ + D₂) => fun x => ∏ i : Fin M, (u i x) ^ (γ.1 i)) := by
      intro D₁ D₂ f g hf hg
      let tgt := Submodule.span R (Set.range fun γ : MonLe M (D₁ + D₂) => fun x => ∏ i : Fin M, (u i x) ^ (γ.1 i))
      refine Submodule.span_induction (p := fun f _ => (fun x => f x * g x) ∈ tgt)
        (fun f₀ hf₀ => ?_) (by
          have : (fun x => (0 : X → R) x * g x) = 0 := by funext x; simp
          rw [this]; exact tgt.zero_mem)
        (fun f₁ f₂ _ _ h1 h2 => by
          have : (fun x => (f₁ + f₂) x * g x) = (fun x => f₁ x * g x) + (fun x => f₂ x * g x) := by
            funext x; simp [add_mul]
          rw [this]; exact tgt.add_mem h1 h2)
        (fun c f₁ _ h1 => by
          have : (fun x => (c • f₁) x * g x) = c • (fun x => f₁ x * g x) := by
            funext x; simp [mul_assoc]
          rw [this]; exact tgt.smul_mem c h1) hf
      rcases hf₀ with ⟨α, rfl⟩
      refine Submodule.span_induction (p := fun g _ => (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * g x) ∈ tgt)
        (fun g₀ hg₀ => ?_) (by
          have : (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * (0 : X → R) x) = 0 := by funext x; simp
          rw [this]; exact tgt.zero_mem)
        (fun g₁ g₂ _ _ h1 h2 => by
          have : (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * (g₁ + g₂) x) =
              (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * g₁ x) +
              (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * g₂ x) := by
            funext x; simp [mul_add]
          rw [this]; exact tgt.add_mem h1 h2)
        (fun c g₁ _ h1 => by
          have : (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * (c • g₁) x) =
              c • (fun x => (∏ i : Fin M, (u i x) ^ (α.1 i)) * g₁ x) := by
            funext x; simp [mul_left_comm]
          rw [this]; exact tgt.smul_mem c h1) hg
      rcases hg₀ with ⟨β, rfl⟩
      refine Submodule.subset_span ⟨⟨fun i => α.1 i + β.1 i, by
        rw [Finset.sum_add_distrib]; exact Nat.add_le_add α.2 β.2⟩, ?_⟩
      funext x; simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => pow_add _ _ _
    have hstep := hmul_span 2 (2 * s.card) (b a) (fun x => ∏ r ∈ s, b r x) (hb a) ih
    have heq_deg : 2 + 2 * s.card = 2 * (s.card + 1) := by ring
    have heq_fn : (fun x => ∏ r ∈ insert a s, b r x) = fun x => b a x * ∏ r ∈ s, b r x := by
      funext x; exact Finset.prod_insert ha
    rw [heq_fn, ← heq_deg]
    exact hstep

/-- Helper: upgrading `MonLe M D₁` span to `MonLe M D₂` span when `D₁ ≤ D₂`. -/
private lemma span_monLe_mono {R : Type*} [CommRing R] {X : Type*} {M D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) (u : Fin M → X → R) :
    Submodule.span R (Set.range fun α : MonLe M D₁ => fun x : X => ∏ s : Fin M, (u s x) ^ (α.1 s)) ≤
      Submodule.span R (Set.range fun α : MonLe M D₂ => fun x : X => ∏ s : Fin M, (u s x) ^ (α.1 s)) := by
  rw [Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  exact Submodule.subset_span ⟨⟨α.1, α.2.trans hD⟩, rfl⟩

/-- Helper: any quadratic form `x ↦ ∑ i j, c i j * u i x * u j x` lies in the `MonLe M 2` span. -/
private lemma quad_mem_span_monLe_two {R : Type*} [CommRing R] {X : Type*} {M : ℕ}
    (u : Fin M → X → R) (i j : Fin M) :
    (fun x : X => u i x * u j x) ∈
      Submodule.span R (Set.range fun α : MonLe M 2 => fun x : X => ∏ s : Fin M, (u s x) ^ (α.1 s)) := by
  classical
  let α : Fin M → ℕ := fun s => (if s = i then 1 else 0) + (if s = j then 1 else 0)
  have hα : ∑ s : Fin M, α s ≤ 2 := by
    dsimp only [α]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  refine Submodule.subset_span ⟨⟨α, hα⟩, ?_⟩
  funext x
  dsimp only [α]
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single i]
    · simp
    · intro s _ hsi; simp [hsi]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Finset.prod_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  nlinarith

set_option maxHeartbeats 2400000 in
/-- **Irreducible complex batch rank-descent step** (Appendix A, `.tex:815–920`):
For an irreducible finite mortal complex action `F : ComplexIrredFactor A` (`n = F.n ≥ 1`),
word `h` with `k = (matrixWord F.act h).rank ≥ 1`, parameter `1 ≤ Δ`, `δ = min Δ k`, and
horizon `D = ⌈exp (10^10 * Δ^2 * log (2 + Δ) * logDim n)⌉₊`, there exists a word `h'` with
`(matrixWord F.act h').rank ≤ k - δ` and `h'.length ≤ (1 + δ * (δ + 2)) * (h.length + D)`. -/
theorem exists_complex_irred_batch_step {A : Type*} (F : ComplexIrredFactor A)
    (h : List A) (hk : 1 ≤ (matrixWord F.act h).rank)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    let n := F.n
    let k := (matrixWord F.act h).rank
    let δ := min Δ k
    let D := Nat.ceil (Real.exp ((10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n))
    ∃ h' : List A,
      (matrixWord F.act h').rank ≤ k - δ ∧
      h'.length ≤ (1 + δ * (δ + 2)) * (h.length + D) := by
  classical
  intro n k δ D
  let M := F.act
  have hn1 : 1 ≤ n := F.hn
  have hδ1 : 1 ≤ δ := le_min hΔ hk
  have hδ_le_Δ : δ ≤ Δ := min_le_left Δ k
  have hδ_le_k : δ ≤ k := min_le_right Δ k
  have hL_ge : (1 / 2 : ℝ) ≤ logDim n := by
    unfold logDim
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    exact hlog2.trans (Real.log_le_log (by norm_num) h2)
  have hlogΔ_ge : (1 : ℝ) ≤ Real.log (2 + (Δ : ℝ)) := by
    have h3 : (3 : ℝ) ≤ 2 + (Δ : ℝ) := by
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + (Δ : ℝ)) := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  -- Verify `n ^ 2 ≤ D`!
  have hn2_le_D : n ^ 2 ≤ D := by
    have h1 : ((n ^ 2 : ℕ) : ℝ) ≤ Real.exp (2 * logDim n) := by
      calc ((n ^ 2 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 2 := by
            have : n ^ 2 ≤ (2 * n) ^ 2 := by nlinarith
            exact_mod_cast this
        _ = Real.exp (((2 : ℕ) : ℝ) * logDim n) := by
            unfold logDim; rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]; push_cast; ring
        _ = Real.exp (2 * logDim n) := by norm_num
    have h2 : 2 * logDim n ≤ (10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n := by
      have hΔ2 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := by exact_mod_cast (one_le_pow₀ hΔ (n := 2))
      have h3 : (2 : ℝ) ≤ (10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) := by nlinarith
      nlinarith
    exact Nat.cast_le.mp ((h1.trans (Real.exp_le_exp.mpr h2)).trans (Nat.le_ceil _))
  -- Factor `matrixWord M h = P * Q` (`P : n × k`, `Q : k × n`, full rank `k`)!
  let Hmat := matrixWord M h
  have hH_rk : Hmat.rank = k := rfl
  -- Construct full-rank factorization `Hmat = P * Q` via basis of `range Hmat.mulVecLin`!
  let bR := Module.finBasis ℂ (LinearMap.range Hmat.mulVecLin)
  have hdimR : Module.finrank ℂ (LinearMap.range Hmat.mulVecLin) = k := (Matrix.finrank_range_mulVecLin Hmat).trans hH_rk
  let eR : Fin k ≃ Fin (Module.finrank ℂ (LinearMap.range Hmat.mulVecLin)) := finCongr hdimR.symm
  let P : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun i j => (bR (eR j) : Fin n → ℂ) i
  have hP_rk : P.rank = k := by
    have hinj : Function.Injective P.mulVecLin := by
      intro u v huv
      have hsum : ∑ j : Fin k, u j • (bR (eR j) : Fin n → ℂ) = ∑ j : Fin k, v j • (bR (eR j) : Fin n → ℂ) := by
        funext i
        have hi := congrFun huv i
        simpa [Matrix.mulVec, dotProduct, P, mul_comm] using hi
      have hlin : LinearIndependent ℂ (fun j : Fin k => (bR (eR j) : Fin n → ℂ)) :=
        (LinearIndependent.map' (bR.linearIndependent.comp eR eR.injective)
          (LinearMap.range Hmat.mulVecLin).subtype (Submodule.ker_subtype _))
      have hsub : ∑ j : Fin k, (u j - v j) • (bR (eR j) : Fin n → ℂ) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
      funext j
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (fun j => u j - v j) hsub j)
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  let Q : Matrix (Fin k) (Fin n) ℂ := Matrix.of fun j c =>
    bR.repr ⟨Hmat.mulVec (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩ (eR j)
  have hPQ : P * Q = Hmat := by
    ext i c
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Fin k, P i j * Q j c =
        (∑ j : Fin (Module.finrank ℂ (LinearMap.range Hmat.mulVecLin)),
          bR.repr ⟨Hmat.mulVec (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩ j • (bR j : Fin n → ℂ)) i := by
      rw [← Equiv.sum_comp eR]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, P, Q, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsum]
    have hrepr := congrArg (fun v : LinearMap.range Hmat.mulVecLin => (v : Fin n → ℂ) i)
      (bR.sum_repr ⟨Hmat.mulVec (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply] at hrepr
    simpa [Matrix.mulVec_single] using hrepr
  have hQ_rk : Q.rank = k := by
    have hle : Q.rank ≤ k := by
      rw [← Matrix.finrank_range_mulVecLin]
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range Q.mulVecLin)
    have hge : k ≤ Q.rank := by
      calc k = Hmat.rank := hH_rk.symm
        _ = (P * Q).rank := by rw [hPQ]
        _ ≤ Q.rank := Matrix.rank_mul_le_right P Q
    omega
  -- Return map `ret w = Q * matrixWord M w * P` and finite return monoid `S_ret`!
  let ret : List A → Matrix (Fin k) (Fin k) ℂ := returnMat M P Q
  let prodR : List (List A) → Matrix (Fin k) (Fin k) ℂ := fun ws => (ws.map ret).prod
  let S_ret : Set (Matrix (Fin k) (Fin k) ℂ) := Set.range prodR
  have hS_fin : S_ret.Finite :=
    finite_return_monoid_of_finite M F.mortal.1 h P Q hPQ.symm hH_rk
  have hS_one : (1 : Matrix (Fin k) (Fin k) ℂ) ∈ S_ret := ⟨[], rfl⟩
  have hS_mul : ∀ X ∈ S_ret, ∀ Y ∈ S_ret, X * Y ∈ S_ret := by
    rintro _ ⟨ws₁, rfl⟩ _ ⟨ws₂, rfl⟩
    exact ⟨ws₁ ++ ws₂, by simp [prodR, List.map_append, List.prod_append]⟩
  -- Main dichotomy: either some product `prodR ws` (`ws.length ≤ δ + 2`, all middles `≤ D`) has `stableRank ≤ k - δ`,
  -- or EVERY such product has `k - δ < stableRank` (which we refute)!
  by_cases hgood : ∃ ws : List (List A), ws.length ≤ δ + 2 ∧ (∀ v ∈ ws, v.length ≤ D) ∧
      stableRank (prodR ws) ≤ k - δ
  · -- Good case: raise `prodR ws` to the `δ`-th power and lift via `liftReturnWords`!
    rcases hgood with ⟨ws, hws_len, hws_short, hws_sr⟩
    -- Wait: `(prodR ws) ^ δ` has rank `≤ k - δ` (since ranks strictly decrease at each power until `stableRank`!)!
    have hpow_rk : ((prodR ws) ^ δ).rank ≤ k - δ := by
      let T := (prodR ws).mulVecLin
      have hpow_lin : ∀ t, T ^ t = ((prodR ws) ^ t).mulVecLin := by
        intro t; induction t with
        | zero => ext x i; simp [T]
        | succ t ih => rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]; rfl
      -- By `range_pow_stabilizes`, if `rank (T^t) = rank (T^(t+1))`, then `rank (T^t) = rank (T^k) = stableRank`!
      have hstep : ∀ t, Module.finrank ℂ (LinearMap.range (T ^ (t + 1))) ≤
          Module.finrank ℂ (LinearMap.range (T ^ t)) := fun t => by
        refine Submodule.finrank_mono ?_
        rintro _ ⟨x, rfl⟩; exact ⟨T x, by rw [pow_succ, mul_apply_eq_comp]⟩
      have hstab_eq : ∀ t,
          Module.finrank ℂ (LinearMap.range (T ^ (t + 1))) = Module.finrank ℂ (LinearMap.range (T ^ t)) →
          ∀ j, Module.finrank ℂ (LinearMap.range (T ^ (t + j))) = Module.finrank ℂ (LinearMap.range (T ^ t)) := by
        intro t heq
        have hreq : LinearMap.range (T ^ (t + 1)) = LinearMap.range (T ^ t) :=
          Submodule.eq_of_le_of_finrank_eq
            (fun _ ⟨x, hx⟩ => ⟨T x, by rw [← hx, pow_succ, mul_apply_eq_comp]⟩) heq
        have hall : ∀ j, LinearMap.range (T ^ (t + j)) = LinearMap.range (T ^ t) := by
          intro j; induction j with
          | zero => simp
          | succ j ih =>
            have hmap : ∀ r, LinearMap.range (T ^ (r + 1)) = Submodule.map T (LinearMap.range (T ^ r)) := by
              intro r; ext y; simp only [LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
              exact ⟨fun ⟨z, hz⟩ => ⟨(T ^ r) z, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hy⟩ => ⟨z, hy⟩⟩
            rw [show t + (j + 1) = (t + j) + 1 by omega, hmap, ih, ← hmap t, hreq]
        intro j; rw [hall j]
      -- By induction on `t ≤ δ`, either `rank (T^t) ≤ k - t` or `rank (T^t) ≤ stableRank (prodR ws) ≤ k - δ`!
      have hind : ∀ t ≤ δ, Module.finrank ℂ (LinearMap.range (T ^ t)) ≤ k - t ∨
          Module.finrank ℂ (LinearMap.range (T ^ t)) ≤ k - δ := by
        intro t ht
        induction t with
        | zero =>
          left
          rw [Nat.sub_zero]
          exact (Submodule.finrank_le (LinearMap.range (T ^ 0))).trans_eq (Module.finrank_fin_fun ℂ)
        | succ t ih =>
          rcases ih (by omega) with h1 | h2
          · by_cases heq : Module.finrank ℂ (LinearMap.range (T ^ (t + 1))) =
                Module.finrank ℂ (LinearMap.range (T ^ t))
            · right
              have hle_k : t ≤ k := by omega
              have hst := hstab_eq t heq (k - t)
              rw [Nat.add_sub_cancel' hle_k] at hst
              rw [heq, ← hst, hpow_lin k, Matrix.finrank_range_mulVecLin]
              exact hws_sr
            · left
              have hlt : Module.finrank ℂ (LinearMap.range (T ^ (t + 1))) <
                  Module.finrank ℂ (LinearMap.range (T ^ t)) :=
                lt_of_le_of_ne (hstep t) heq
              omega
          · right; exact (hstep t).trans h2
      rw [← Matrix.finrank_range_mulVecLin]
      rw [← hpow_lin δ]
      rcases hind δ le_rfl with h1 | h2
      · exact h1
      · exact h2
    -- Lift `ws_pow := (List.replicate δ ws).flatten` via `liftReturnWords`!
    let ws_pow : List (List A) := (List.replicate δ ws).flatten
    have hprod_pow : prodR ws_pow = (prodR ws) ^ δ := by
      dsimp only [ws_pow, prodR]
      rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate, List.prod_replicate]
    let h' : List A := liftReturnWords h ws_pow
    refine ⟨h', ?_, ?_⟩
    · have hrk := rank_matrixWord_liftReturnWords M h P Q hPQ.symm hH_rk ws_pow
      rw [hrk]
      change (prodR ws_pow).rank ≤ k - δ
      rw [hprod_pow]; exact hpow_rk
    · have hlen_pow : ws_pow.length ≤ δ * (δ + 2) := by
        dsimp only [ws_pow]
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        exact Nat.mul_le_mul_left δ hws_len
      have hshort_pow : ∀ v ∈ ws_pow, v.length ≤ D := by
        intro v hv
        rw [List.mem_flatten] at hv
        rcases hv with ⟨l, hl, hvl⟩
        rw [List.mem_replicate] at hl
        exact hws_short v (hl.2 ▸ hvl)
      have hl := length_liftReturnWords_le h ws_pow hshort_pow
      calc h'.length ≤ (ws_pow.length + 1) * h.length + ws_pow.length * D := hl
        _ ≤ (δ * (δ + 2) + 1) * h.length + (δ * (δ + 2)) * D := by gcongr
        _ ≤ (1 + δ * (δ + 2)) * (h.length + D) := by nlinarith
  · -- Contradiction branch: every product of `≤ δ + 2` short returns (`|v| ≤ D`) has `k - δ < stableRank`!
    exfalso
    push Not at hgood
    -- Initial menu: words of length `≤ n^2` span `M_n(ℂ)`, so their returns `ret v` span `M_k(ℂ)`!
    have hinit_span_M : Submodule.span ℂ {X : Matrix (Fin n) (Fin n) ℂ |
        ∃ v : List A, v.length ≤ n ^ 2 ∧ matrixWord M v = X} = ⊤ := by
      rw [← F.span_top]
      refine le_antisymm (Submodule.span_mono (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      let actM : A → Module.End ℂ (Matrix (Fin n) (Fin n) ℂ) := fun a =>
        { toFun := fun X => M a * X
          map_add' := fun X Y => Matrix.mul_add _ _ _
          map_smul' := fun c X => Matrix.mul_smul _ _ _ }
      have hact_w : ∀ u : List A, (u.map actM).prod (1 : Matrix (Fin n) (Fin n) ℂ) = matrixWord M u := by
        intro u; induction u with
        | nil => simp [matrixWord]
        | cons a us ih => simp [actM, ih]
      have hdim : Module.finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n ^ 2 := by
        rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
      have hmem := orbit_span_stabilizes actM (1 : Matrix (Fin n) (Fin n) ℂ) w
      rw [hact_w w, hdim] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨u, hu_len, rfl⟩
      exact ⟨u, hu_len, (hact_w u).symm⟩
    have hinit_span_ret : Submodule.span ℂ {Y : Matrix (Fin k) (Fin k) ℂ |
        ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Y} = ⊤ := by
      obtain ⟨P_L, hPL⟩ := exists_left_inv_of_rank_eq P hP_rk
      obtain ⟨Q_R, hQR⟩ := exists_right_inv_of_rank_eq Q hQ_rk
      let sand : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
        { toFun := fun X => Q * X * P
          map_add' := fun X₁ X₂ => by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X => by simp [Matrix.mul_smul, Matrix.smul_mul] }
      have hsurj : Function.Surjective sand := fun Y =>
        ⟨Q_R * Y * P_L, by
          dsimp only [sand, LinearMap.coe_mk, AddHom.coe_mk]
          calc Q * (Q_R * Y * P_L) * P = (Q * Q_R) * Y * (P_L * P) := by simp [Matrix.mul_assoc]
            _ = Y := by rw [hQR, hPL, Matrix.one_mul, Matrix.mul_one]⟩
      have hmap : Submodule.map sand (Submodule.span ℂ {X | ∃ v : List A, v.length ≤ n ^ 2 ∧ matrixWord M v = X}) =
          Submodule.span ℂ {Y | ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Y} := by
        rw [Submodule.map_span]
        congr 1; ext Y; simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨matrixWord M v, ⟨v, hv, rfl⟩, rfl⟩
      rw [← hmap, hinit_span_M, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
    -- Step 1: Pick a least-positive-rank idempotent `e ∈ S_ret` (`r₀ = e.rank ≥ 1`)!
    have hpos_ne : {r : ℕ | 0 < r ∧ ∃ X ∈ S_ret, X.rank = r}.Nonempty :=
      ⟨k, hk, 1, hS_one, by simp [Matrix.rank_one]⟩
    let r₀ : ℕ := sInf {r : ℕ | 0 < r ∧ ∃ X ∈ S_ret, X.rank = r}
    have hr₀_mem : 0 < r₀ ∧ ∃ X ∈ S_ret, X.rank = r₀ := Nat.sInf_mem hpos_ne
    have hr₀_pos : 0 < r₀ := hr₀_mem.1
    have hr₀_min : ∀ X ∈ S_ret, X ≠ 0 → r₀ ≤ X.rank := by
      intro X hXS hXne
      have hpos : 0 < X.rank := by
        by_contra h0
        have hrk0 : X.rank = 0 := by omega
        apply hXne; ext i j
        have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin X).trans hrk0)
        have hmem : X *ᵥ Pi.single j (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin k → ℂ)) := hbot ▸ ⟨Pi.single j 1, rfl⟩
        rw [Submodule.mem_bot] at hmem
        simpa [Matrix.mulVec_single] using congrFun hmem i
      exact Nat.sInf_le ⟨hpos, X, hXS, rfl⟩
    obtain ⟨f₀, hf₀S, hf₀_rk⟩ := hr₀_mem.2
    have hf₀_ne : f₀ ≠ 0 := by
      intro h0; rw [h0, Matrix.rank_zero] at hf₀_rk; omega
    -- Find initial return `x₀` (`|v_x| ≤ n^2`) with `f₀ * x₀ * f₀ ≠ 0`!
    have hex_x0 : ∃ v_x : List A, v_x.length ≤ n ^ 2 ∧ f₀ * ret v_x * f₀ ≠ 0 := by
      by_contra hall; push Not at hall
      -- Then `f₀ * Y * f₀ = 0` for all `Y ∈ M_k(ℂ)`, contradicting `f₀ ≠ 0`!
      have hallY : ∀ Y : Matrix (Fin k) (Fin k) ℂ, f₀ * Y * f₀ = 0 := by
        intro Y
        have hY : Y ∈ Submodule.span ℂ {Z | ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Z} := by
          rw [hinit_span_ret]; trivial
        refine Submodule.span_induction (p := fun Z _ => f₀ * Z * f₀ = 0)
          (fun Z hZ => by rcases hZ with ⟨v, hv, rfl⟩; exact hall v hv)
          (by simp) (fun Z₁ Z₂ _ _ h1 h2 => by rw [Matrix.mul_add, Matrix.add_mul, h1, h2, add_zero])
          (fun c Z _ h => by rw [Matrix.mul_smul, Matrix.smul_mul, h, smul_zero]) hY
      have hex_ent : ∃ i j : Fin k, f₀ i j ≠ 0 := by
        by_contra h0; push Not at h0; exact hf₀_ne (Matrix.ext h0)
      rcases hex_ent with ⟨i, j, hij⟩
      have h0 := congrFun (congrFun (hallY (Matrix.single j i 1)) i) j
      have hval : (f₀ * Matrix.single j i (1 : ℂ) * f₀) i j = f₀ i j * f₀ i j := by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single i]
        · rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp
          · intro r _ hrj; simp [hrj.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro r _ hri
          rw [Matrix.mul_apply]
          have hzero : ∑ x : Fin k, f₀ i x * Matrix.single j i (1 : ℂ) x r = 0 :=
            Finset.sum_eq_zero fun x _ => by simp [hri.symm]
          rw [hzero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hval, Matrix.zero_apply] at h0
      exact mul_ne_zero hij hij h0
    rcases hex_x0 with ⟨v_x, hvx_len, hfxf_ne⟩
    have hfx_S : f₀ * ret v_x ∈ S_ret := hS_mul f₀ hf₀S (ret v_x) ⟨[v_x], by simp [prodR]⟩
    obtain ⟨ω_e, hωe_pos, he_S, he_idem⟩ := exists_idempotent_power_of_finite hS_fin hS_mul hfx_S
    let e : Matrix (Fin k) (Fin k) ℂ := (f₀ * ret v_x) ^ ω_e
    -- Show `e.rank = r₀` (because `(f₀ * ret v_x)^t * f₀ ≠ 0` for all `t`, so `e ≠ 0` and `e.rank ≤ f₀.rank = r₀`)!
    have he_ne : e ≠ 0 := by
      -- Since `f₀ * ret v_x * f₀ ≠ 0` has rank `≥ r₀ = f₀.rank`, `range (f₀ * ret v_x) = range f₀`
      -- and `(f₀ * ret v_x)` is bijective on `range f₀`!
      have hfx_rk : (f₀ * ret v_x).rank = r₀ := by
        have hne : f₀ * ret v_x ≠ 0 := fun h => hfxf_ne (by rw [h, Matrix.zero_mul])
        exact le_antisymm ((Matrix.rank_mul_le_left f₀ _).trans hf₀_rk.le) (hr₀_min _ hfx_S hne)
      have hrange_eq : LinearMap.range (f₀ * ret v_x).mulVecLin = LinearMap.range f₀.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]; exact hfx_rk.trans hf₀_rk.symm)
        rintro _ ⟨y, rfl⟩; exact ⟨ret v_x *ᵥ y, by simp [Matrix.mulVec_mulVec]⟩
      have hfxf_rk : (f₀ * ret v_x * f₀).rank = r₀ := by
        have hS' : f₀ * ret v_x * f₀ ∈ S_ret := hS_mul _ hfx_S _ hf₀S
        exact le_antisymm ((Matrix.rank_mul_le_left _ _).trans hfx_rk.le) (hr₀_min _ hS' hfxf_ne)
      have hbij : Function.Injective ((f₀ * ret v_x).mulVecLin.comp (LinearMap.range f₀.mulVecLin).subtype) := by
        let φ := (f₀ * ret v_x).mulVecLin.comp (LinearMap.range f₀.mulVecLin).subtype
        have hrng_φ : LinearMap.range φ = LinearMap.range (f₀ * ret v_x * f₀).mulVecLin := by
          ext z; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
            Matrix.mulVecLin_apply]
          constructor
          · rintro ⟨⟨_, ⟨y, rfl⟩⟩, hz⟩; exact ⟨y, by simpa [Matrix.mulVec_mulVec] using hz⟩
          · rintro ⟨y, hy⟩; exact ⟨⟨f₀ *ᵥ y, ⟨y, rfl⟩⟩, by simpa [Matrix.mulVec_mulVec] using hy⟩
        have hadd := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrng_φ] at hadd
        have h1 : Module.finrank ℂ (LinearMap.range (f₀ * ret v_x * f₀).mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans hfxf_rk
        have h2 : Module.finrank ℂ (LinearMap.range f₀.mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans hf₀_rk
        have hker0 : Module.finrank ℂ (LinearMap.ker φ) = 0 := by omega
        exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
      -- Pick nonzero `v ∈ range f₀`: by induction `((f₀ * ret v_x)^t) *ᵥ v ∈ range f₀` and `≠ 0`!
      have hv_ex : ∃ v ∈ LinearMap.range f₀.mulVecLin, v ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : LinearMap.range f₀.mulVecLin = ⊥ := by rw [eq_bot_iff]; exact h0
        have : r₀ = 0 := by rw [← hf₀_rk, ← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_eq_zero.mpr hbot
        omega
      rcases hv_ex with ⟨v, hv_mem, hv_ne⟩
      have hpow_ne : ∀ t : ℕ, ((f₀ * ret v_x) ^ t) *ᵥ v ∈ LinearMap.range f₀.mulVecLin ∧
          ((f₀ * ret v_x) ^ t) *ᵥ v ≠ 0 := by
        intro t; induction t with
        | zero => simpa using ⟨hv_mem, hv_ne⟩
        | succ t ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          refine ⟨hrange_eq ▸ ⟨_, rfl⟩, fun h0 => ih.2 ?_⟩
          have hker := hbij (a₁ := ⟨_, ih.1⟩) (a₂ := 0) (by
            change (f₀ * ret v_x) *ᵥ ((f₀ * ret v_x) ^ t *ᵥ v) = (f₀ * ret v_x) *ᵥ 0
            rw [Matrix.mulVec_zero]; exact h0)
          exact congrArg Subtype.val hker
      intro he0
      dsimp only [e] at he0
      exact (hpow_ne ω_e).2 (by rw [he0, Matrix.zero_mulVec])
    have he_rk : e.rank = r₀ := by
      have hle : e.rank ≤ r₀ := by
        have h1 : e = (f₀ * ret v_x) * (f₀ * ret v_x) ^ (ω_e - 1) := by
          dsimp only [e]; rw [← pow_succ', Nat.sub_add_cancel hωe_pos]
        rw [h1]
        exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hf₀_rk.le)
      exact le_antisymm hle (hr₀_min e he_S he_ne)
    -- Step 2: Corner group `G_fin` = nonzero elements of `e S_ret e`, invariant Hermitian inner product `innerW`, unit vector `u`!
    let G_fin : Finset (Matrix (Fin k) (Fin k) ℂ) :=
      (hS_fin.toFinset.image fun X => e * X * e).filter fun g => g ≠ 0
    have he_mem_G : e ∈ G_fin := by
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨e, hS_fin.mem_toFinset.mpr he_S, by rw [he_idem, he_idem]⟩, he_ne⟩
    have hG_props : ∀ g ∈ G_fin, g ∈ S_ret ∧ e * g = g ∧ g * e = g ∧ g.rank = r₀ ∧
        LinearMap.range g.mulVecLin = LinearMap.range e.mulVecLin := by
      intro g hg
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hg).1 with ⟨X, hXS, rfl⟩
      have hg_ne : e * X * e ≠ 0 := (Finset.mem_filter.mp hg).2
      have hgS : e * X * e ∈ S_ret := hS_mul _ (hS_mul _ he_S _ (hS_fin.mem_toFinset.mp hXS)) _ he_S
      have heg : e * (e * X * e) = e * X * e := by
        calc e * (e * X * e) = (e * e) * X * e := by simp only [Matrix.mul_assoc]
          _ = e * X * e := by rw [he_idem]
      have hge : (e * X * e) * e = e * X * e := by
        calc (e * X * e) * e = e * X * (e * e) := by simp only [Matrix.mul_assoc]
          _ = e * X * e := by rw [he_idem]
      have hgrk : (e * X * e).rank = r₀ :=
        le_antisymm ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans he_rk.le))
          (hr₀_min _ hgS hg_ne)
      have hrng : LinearMap.range (e * X * e).mulVecLin = LinearMap.range e.mulVecLin := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]; exact hgrk.trans he_rk.symm)
        rintro _ ⟨y, rfl⟩; exact ⟨(X * e) *ᵥ y, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
      exact ⟨hgS, heg, hge, hgrk, hrng⟩
    have hG_mul_mem : ∀ g₁ ∈ G_fin, ∀ g₂ ∈ G_fin, g₁ * g₂ ∈ G_fin := by
      intro g₁ hg₁ g₂ hg₂
      obtain ⟨hS1, he1, h1e, hrk1, hrng1⟩ := hG_props g₁ hg₁
      obtain ⟨hS2, he2, h2e, hrk2, hrng2⟩ := hG_props g₂ hg₂
      -- `g₁ * g₂ ≠ 0` because `g₁` is injective on `range e = range g₂`!
      have hmul_ne : g₁ * g₂ ≠ 0 := by
        -- `g₁.mulVecLin` on `range e` has range `range (g₁ * e) = range g₁` of dim `r₀ = dim (range e)`, so injective!
        let φ₁ := g₁.mulVecLin.comp (LinearMap.range e.mulVecLin).subtype
        have hrng_φ1 : LinearMap.range φ₁ = LinearMap.range g₁.mulVecLin := by
          ext z; simp only [LinearMap.mem_range, φ₁, LinearMap.comp_apply, Submodule.coe_subtype,
            Matrix.mulVecLin_apply]
          constructor
          · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩; exact ⟨e *ᵥ y, rfl⟩
          · rintro ⟨y, rfl⟩; exact ⟨⟨e *ᵥ y, ⟨y, rfl⟩⟩, by rw [Matrix.mulVec_mulVec, h1e]⟩
        have hadd := LinearMap.finrank_range_add_finrank_ker φ₁
        rw [hrng_φ1] at hadd
        have h1 : Module.finrank ℂ (LinearMap.range g₁.mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans hrk1
        have h2 : Module.finrank ℂ (LinearMap.range e.mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans he_rk
        have hinj : Function.Injective φ₁ :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        intro h0
        have hg2_ne : g₂ ≠ 0 := (Finset.mem_filter.mp hg₂).2
        have hex_y : ∃ y, g₂ *ᵥ y ≠ 0 := by
          by_contra hall; push Not at hall
          apply hg2_ne; ext i j; simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single j 1)) i
        rcases hex_y with ⟨y, hy⟩
        have hy_mem : g₂ *ᵥ y ∈ LinearMap.range e.mulVecLin := hrng2 ▸ ⟨y, rfl⟩
        have hφ0 : φ₁ ⟨g₂ *ᵥ y, hy_mem⟩ = 0 := by
          change g₁ *ᵥ (g₂ *ᵥ y) = 0; rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
        exact hy (congrArg Subtype.val (hinj (hφ0.trans (map_zero φ₁).symm)))
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨g₁ * g₂, hS_fin.mem_toFinset.mpr (hS_mul _ hS1 _ hS2),
        by rw [← Matrix.mul_assoc e g₁ g₂, he1, Matrix.mul_assoc, h2e]⟩, hmul_ne⟩
    have hG_right_cancel : ∀ g ∈ G_fin, ∀ h₁ ∈ G_fin, ∀ h₂ ∈ G_fin, h₁ * g = h₂ * g → h₁ = h₂ := by
      intro g hg h₁ hh₁ h₂ hh₂ heq
      obtain ⟨_, _, _, _, hrng_g⟩ := hG_props g hg
      obtain ⟨_, _, h1e, _, _⟩ := hG_props h₁ hh₁
      obtain ⟨_, _, h2e, _, _⟩ := hG_props h₂ hh₂
      ext i j
      have he_mem : e *ᵥ Pi.single j (1 : ℂ) ∈ LinearMap.range g.mulVecLin := hrng_g.symm ▸ ⟨Pi.single j 1, rfl⟩
      rcases he_mem with ⟨y, hy⟩
      change g *ᵥ y = e *ᵥ Pi.single j 1 at hy
      have h1 : (h₁ *ᵥ (e *ᵥ Pi.single j 1)) i = (h₂ *ᵥ (e *ᵥ Pi.single j 1)) i := by
        rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1e, h2e] at h1
      simpa [Matrix.mulVec_single] using h1
    -- `G_fin`-invariant Hermitian inner product `innerW` and unit vector `u ∈ range e`!
    let innerW : (Fin k → ℂ) → (Fin k → ℂ) → ℂ := fun x y =>
      ∑ g ∈ G_fin, star (g *ᵥ x) ⬝ᵥ (g *ᵥ y)
    have hinnerW_inv : ∀ g ∈ G_fin, ∀ x : Fin k → ℂ, innerW (g *ᵥ x) (g *ᵥ x) = innerW x x := by
      intro g hg x
      dsimp only [innerW]
      simp_rw [Matrix.mulVec_mulVec]
      refine Finset.sum_nbij (fun h => h * g) (fun h hh => hG_mul_mem h hh g hg)
        (fun h₁ hh₁ h₂ hh₂ heq => hG_right_cancel g hg h₁ hh₁ h₂ hh₂ heq) ?_ (fun _ _ => rfl)
      -- Surjectivity of `h ↦ h * g` on finite `G_fin` follows from injectivity!
      have hcard_eq : (G_fin.image (· * g)).card = G_fin.card :=
        Finset.card_image_of_injOn (fun h₁ hh₁ h₂ hh₂ heq => hG_right_cancel g hg h₁ hh₁ h₂ hh₂ heq)
      have hsub : G_fin.image (· * g) ⊆ G_fin := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩; exact hG_mul_mem h hh g hg
      have himg_eq : G_fin.image (· * g) = G_fin := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      intro y hy
      rw [← himg_eq] at hy
      rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
      exact ⟨h, hh, rfl⟩
    have hinnerW_re : ∀ x : Fin k → ℂ, (innerW x x).re = ∑ g ∈ G_fin, ∑ i : Fin k, ‖(g *ᵥ x) i‖ ^ 2 := by
      intro x
      simp only [innerW, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hinnerW_zero_iff : ∀ x : Fin k → ℂ, e *ᵥ x = x → ((innerW x x).re = 0 ↔ x = 0) := by
      intro x hx
      rw [hinnerW_re]
      constructor
      · intro h0
        have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
          Finset.sum_nonneg fun i _ => sq_nonneg ‖(g *ᵥ x) i‖).mp h0 e he_mem_G
        ext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(e *ᵥ x) i‖).mp he0 i (Finset.mem_univ i)
        rw [hx] at hi0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      · rintro rfl; simp
    -- Pick unit vector `u ∈ range e` (`e *ᵥ u = u`, `(innerW u u).re = 1`)!
    have hu_ex : ∃ u : Fin k → ℂ, e *ᵥ u = u ∧ (innerW u u).re = 1 := by
      have hex_u0 : ∃ u₀ : Fin k → ℂ, e *ᵥ u₀ = u₀ ∧ u₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply he_ne; ext i j
        have h0 := hall (e *ᵥ Pi.single j 1) (by rw [Matrix.mulVec_mulVec, he_idem])
        simpa [Matrix.mulVec_single] using congrFun h0 i
      rcases hex_u0 with ⟨u₀, hu₀_e, hu₀_ne⟩
      have hpos : 0 < (innerW u₀ u₀).re := by
        have hnn : 0 ≤ (innerW u₀ u₀).re := by
          rw [hinnerW_re]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact lt_of_le_of_ne hnn (Ne.symm (mt (hinnerW_zero_iff u₀ hu₀_e).mp hu₀_ne))
      let c : ℝ := (Real.sqrt (innerW u₀ u₀).re)⁻¹
      refine ⟨(c : ℂ) • u₀, by rw [Matrix.mulVec_smul, hu₀_e], ?_⟩
      rw [hinnerW_re]
      have hpull : ∑ g ∈ G_fin, ∑ i : Fin k, ‖(g *ᵥ ((c : ℂ) • u₀)) i‖ ^ 2 =
          c ^ 2 * (innerW u₀ u₀).re := by
        rw [hinnerW_re, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow]
      rw [hpull]
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    rcases hu_ex with ⟨u, hu_e, hu_norm⟩
    -- Step 3: Left & right killing initial returns `a, b`, idempotents `eA, eB`, `F_id = 1 - eA`, `G_id = 1 - eB`, frames `C_0, R_0`!
    -- Short returns (`|v| ≤ n^2`) generate a mortal monoid (`0 ∈ span` / `short_returns_attain_rank_le_complex`)!
    have hshort_zero : ∃ ws : List (List A), (∀ v ∈ ws, v.length ≤ n ^ 2) ∧ prodR ws = 0 := by
      rcases F.mortal.2 with ⟨w₀, hw₀⟩
      have h0 : (matrixWord M w₀).rank ≤ 0 := by rw [hw₀, Matrix.rank_zero]
      obtain ⟨ws_sub, hrk0⟩ := short_returns_attain_rank_le_complex M F.mortal.1 h P Q hPQ.symm hH_rk w₀ h0
      let ws : List (List A) := ws_sub.map Subtype.val
      have hws_len : ∀ v ∈ ws, v.length ≤ n ^ 2 := by
        intro v hv; rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact u.2
      have hprod_eq : prodR ws = matrixWord (fun v : {v : List A // v.length ≤ n ^ 2} => returnMat M P Q v.1) ws_sub := by
        simp [prodR, ws, matrixWord, ret]
      refine ⟨ws, hws_len, ?_⟩
      ext i j
      rw [hprod_eq]
      have hbot : LinearMap.range (matrixWord (fun v : {v : List A // v.length ≤ n ^ 2} => returnMat M P Q v.1) ws_sub).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin _).trans (Nat.le_zero.mp hrk0))
      have hmem : (matrixWord (fun v : {v : List A // v.length ≤ n ^ 2} => returnMat M P Q v.1) ws_sub) *ᵥ Pi.single j (1 : ℂ) ∈
          (⊥ : Submodule ℂ (Fin k → ℂ)) := hbot ▸ ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single] using congrFun hmem i
    -- Shortest left killer of `e` among products of initial returns (`|v| ≤ n^2`):
    have hL_ex : ∃ l : ℕ, ∃ ws : List (List A), ws.length = l ∧ (∀ v ∈ ws, v.length ≤ n ^ 2) ∧ prodR ws * e = 0 := by
      rcases hshort_zero with ⟨ws, hws, h0⟩
      exact ⟨ws.length, ws, rfl, hws, by rw [h0, Matrix.zero_mul]⟩
    let lL := Nat.find hL_ex
    obtain ⟨wsL, hwsL_len, hwsL_init, hwsL_kill⟩ := Nat.find_spec hL_ex
    cases wsL with
    | nil =>
      simp only [prodR, List.map_nil, List.prod_nil, Matrix.one_mul] at hwsL_kill
      exact he_ne hwsL_kill
    | cons v_a wsL' =>
      have hva_init : v_a.length ≤ n ^ 2 := hwsL_init v_a List.mem_cons_self
      have hwsL'_init : ∀ v ∈ wsL', v.length ≤ n ^ 2 := fun v hv => hwsL_init v (List.mem_cons_of_mem _ hv)
      let C₀ : Matrix (Fin k) (Fin k) ℂ := prodR wsL' * e
      have hC₀_S : C₀ ∈ S_ret := hS_mul _ ⟨wsL', rfl⟩ _ he_S
      have hC₀_ne : C₀ ≠ 0 := by
        intro h0
        have hlt : wsL'.length < lL := by dsimp only [lL]; rw [← hwsL_len]; simp
        exact Nat.find_min hL_ex hlt ⟨wsL', rfl, hwsL'_init, h0⟩
      have ha_C₀ : ret v_a * C₀ = 0 := by
        simpa [prodR, C₀, Matrix.mul_assoc] using hwsL_kill
      have hC₀_e : C₀ * e = C₀ := by dsimp only [C₀]; rw [Matrix.mul_assoc, he_idem]
      have hC₀_u_ne : C₀ *ᵥ u ≠ 0 := by
        -- `C₀.rank = r₀ = e.rank` and `C₀ = C₀ * e`, so `ker C₀ = ker e`, hence `C₀ *ᵥ u ≠ 0`!
        have hC₀_rk : C₀.rank = r₀ :=
          le_antisymm ((Matrix.rank_mul_le_right _ _).trans he_rk.le) (hr₀_min C₀ hC₀_S hC₀_ne)
        let φC := C₀.mulVecLin.comp (LinearMap.range e.mulVecLin).subtype
        have hrng_φC : LinearMap.range φC = LinearMap.range C₀.mulVecLin := by
          ext z; simp only [LinearMap.mem_range, φC, LinearMap.comp_apply, Submodule.coe_subtype, Matrix.mulVecLin_apply]
          constructor
          · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩; exact ⟨e *ᵥ y, rfl⟩
          · rintro ⟨y, rfl⟩; exact ⟨⟨e *ᵥ y, ⟨y, rfl⟩⟩, by rw [Matrix.mulVec_mulVec, hC₀_e]⟩
        have hadd := LinearMap.finrank_range_add_finrank_ker φC
        rw [hrng_φC] at hadd
        have h1 : Module.finrank ℂ (LinearMap.range C₀.mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans hC₀_rk
        have h2 : Module.finrank ℂ (LinearMap.range e.mulVecLin) = r₀ := (Matrix.finrank_range_mulVecLin _).trans he_rk
        have hinj : Function.Injective φC := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        intro h0
        have hu_mem : u ∈ LinearMap.range e.mulVecLin := ⟨u, hu_e⟩
        have hφ0 : φC ⟨u, hu_mem⟩ = φC 0 := by
          rw [map_zero]; exact h0
        have hu0 : u = 0 := congrArg Subtype.val (hinj hφ0)
        have := (hinnerW_zero_iff u hu_e).mpr hu0
        linarith
      -- Idempotent power `eA = (ret v_a)^ω_a` and `F_id = 1 - eA`!
      obtain ⟨ω_a, hωa_pos, heA_S, heA_idem⟩ :=
        exists_idempotent_power_of_finite hS_fin hS_mul (show ret v_a ∈ S_ret from ⟨[v_a], by simp [prodR]⟩)
      let eA : Matrix (Fin k) (Fin k) ℂ := (ret v_a) ^ ω_a
      have heA_C₀ : eA * C₀ = 0 := by
        have h1 : eA = (ret v_a) ^ (ω_a - 1) * ret v_a := by
          dsimp only [eA]; rw [← pow_succ, Nat.sub_add_cancel hωa_pos]
        rw [h1, Matrix.mul_assoc, ha_C₀, Matrix.mul_zero]
      let F_id : Matrix (Fin k) (Fin k) ℂ := 1 - eA
      have hF_idem : F_id * F_id = F_id := by
        dsimp only [F_id]
        calc (1 - eA) * (1 - eA) = 1 - eA - eA + eA * eA := by noncomm_ring
          _ = 1 - eA := by rw [heA_idem]; abel
      have hF_C₀ : F_id * C₀ = C₀ := by
        dsimp only [F_id]; rw [Matrix.sub_mul, Matrix.one_mul, heA_C₀, sub_zero]
      have hF_rk : F_id.rank ≤ Δ := by
        -- `eA.rank ≥ stableRank (ret v_a) > k - δ ≥ k - Δ`!
        have ha_sr : k - δ < stableRank (ret v_a) := by
          have h1 := hgood [v_a] (by simp) (by intro v hv; simp at hv; subst hv; exact hva_init.trans hn2_le_D)
          simpa [prodR] using h1
        have heA_rk : stableRank (ret v_a) ≤ eA.rank := by
          have hpow_lin : ∀ t, (ret v_a).mulVecLin ^ t = ((ret v_a) ^ t).mulVecLin := fun t => by
            induction t with
            | zero => ext x i; simp
            | succ t ih => rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]; rfl
          have hstab : ∀ t, LinearMap.range ((ret v_a).mulVecLin ^ (k + t)) =
              LinearMap.range ((ret v_a).mulVecLin ^ k) := fun t => by
            induction t with
            | zero => simp
            | succ t ih =>
              have h1 := range_pow_stabilizes (ret v_a).mulVecLin
              rw [Module.finrank_fin_fun] at h1
              have hmap : ∀ r, LinearMap.range ((ret v_a).mulVecLin ^ (r + 1)) =
                  Submodule.map (ret v_a).mulVecLin (LinearMap.range ((ret v_a).mulVecLin ^ r)) := fun r => by
                ext y; simp only [LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
                exact ⟨fun ⟨z, hz⟩ => ⟨((ret v_a).mulVecLin ^ r) z, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hy⟩ => ⟨z, hy⟩⟩
              rw [show k + (t + 1) = (k + t) + 1 by omega, hmap, ih, ← hmap k, h1]
          have heA_pow_k : eA ^ k = eA := by
            have hgen : ∀ t, 1 ≤ t → eA ^ t = eA := fun t ht => by
              induction t with
              | zero => omega
              | succ t ih => cases t with | zero => simp | succ t => rw [pow_succ, ih (by omega), heA_idem]
            exact hgen k hk
          have hge_k : k ≤ ω_a * k := Nat.le_mul_of_pos_left k hωa_pos
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge_k
          have hrng_eq : LinearMap.range eA.mulVecLin = LinearMap.range ((ret v_a) ^ k).mulVecLin := by
            rw [← heA_pow_k, show eA ^ k = (ret v_a) ^ (ω_a * k) by dsimp only [eA]; rw [← pow_mul],
              ← hpow_lin, ht, hstab t, hpow_lin]
          unfold stableRank
          rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrng_eq]
        have hker : LinearMap.range eA.mulVecLin ≤ LinearMap.ker F_id.mulVecLin := by
          rintro _ ⟨x, rfl⟩
          change (1 - eA) *ᵥ (eA *ᵥ x) = 0
          rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, heA_idem, sub_self, Matrix.zero_mulVec]
        have hadd := LinearMap.finrank_range_add_finrank_ker F_id.mulVecLin
        rw [Module.finrank_fin_fun] at hadd
        have hker_ge : eA.rank ≤ Module.finrank ℂ (LinearMap.ker F_id.mulVecLin) := by rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_mono hker
        rw [← Matrix.finrank_range_mulVecLin]
        omega
      -- Dual: shortest right killer of `e` among products of initial returns!
      have hR_ex : ∃ l : ℕ, ∃ ws : List (List A), ws.length = l ∧ (∀ v ∈ ws, v.length ≤ n ^ 2) ∧ e * prodR ws = 0 := by
        rcases hshort_zero with ⟨ws, hws, h0⟩
        exact ⟨ws.length, ws, rfl, hws, by rw [h0, Matrix.mul_zero]⟩
      let lR := Nat.find hR_ex
      obtain ⟨wsR, hwsR_len, hwsR_init, hwsR_kill⟩ := Nat.find_spec hR_ex
      have hwsR_ne : wsR ≠ [] := by
        intro h0; rw [h0] at hwsR_kill
        simp only [prodR, List.map_nil, List.prod_nil, Matrix.mul_one] at hwsR_kill
        exact he_ne hwsR_kill
      let wsR' := wsR.dropLast
      let v_b := wsR.getLast hwsR_ne
      have hwsR_eq : wsR' ++ [v_b] = wsR := List.dropLast_append_getLast hwsR_ne
      have hvb_init : v_b.length ≤ n ^ 2 := hwsR_init v_b (List.getLast_mem hwsR_ne)
      have hwsR'_init : ∀ v ∈ wsR', v.length ≤ n ^ 2 := fun v hv => hwsR_init v (List.dropLast_subset wsR hv)
      let R₀ : Matrix (Fin k) (Fin k) ℂ := e * prodR wsR'
      have hR₀_S : R₀ ∈ S_ret := hS_mul _ he_S _ ⟨wsR', rfl⟩
      have hR₀_ne : R₀ ≠ 0 := by
        intro h0
        have hlt : wsR'.length < lR := by
          dsimp only [lR]; rw [← hwsR_len, ← hwsR_eq, List.length_append, List.length_singleton]; omega
        exact Nat.find_min hR_ex hlt ⟨wsR', rfl, hwsR'_init, h0⟩
      have hR₀_b : R₀ * ret v_b = 0 := by
        rw [← hwsR_eq] at hwsR_kill
        simpa [prodR, R₀, List.map_append, List.prod_append, Matrix.mul_assoc] using hwsR_kill
      have he_R₀ : e * R₀ = R₀ := by dsimp only [R₀]; rw [← Matrix.mul_assoc, he_idem]
      -- Idempotent power `eB = (ret v_b)^ω_b` and `G_id = 1 - eB`!
      obtain ⟨ω_b, hωb_pos, heB_S, heB_idem⟩ :=
        exists_idempotent_power_of_finite hS_fin hS_mul (show ret v_b ∈ S_ret from ⟨[v_b], by simp [prodR]⟩)
      let eB : Matrix (Fin k) (Fin k) ℂ := (ret v_b) ^ ω_b
      have hR₀_eB : R₀ * eB = 0 := by
        have h1 : eB = ret v_b * (ret v_b) ^ (ω_b - 1) := by
          dsimp only [eB]; rw [← pow_succ', Nat.sub_add_cancel hωb_pos]
        rw [h1, ← Matrix.mul_assoc, hR₀_b, Matrix.zero_mul]
      let G_id : Matrix (Fin k) (Fin k) ℂ := 1 - eB
      have hG_idem : G_id * G_id = G_id := by
        dsimp only [G_id]
        calc (1 - eB) * (1 - eB) = 1 - eB - eB + eB * eB := by noncomm_ring
          _ = 1 - eB := by rw [heB_idem]; abel
      have hR₀_G : R₀ * G_id = R₀ := by
        dsimp only [G_id]; rw [Matrix.mul_sub, Matrix.mul_one, hR₀_eB, sub_zero]
      have hG_rk : G_id.rank ≤ Δ := by
        have hb_sr : k - δ < stableRank (ret v_b) := by
          have h1 := hgood [v_b] (by simp) (by intro v hv; simp at hv; subst hv; exact hvb_init.trans hn2_le_D)
          simpa [prodR] using h1
        have heB_rk : stableRank (ret v_b) ≤ eB.rank := by
          have hpow_lin : ∀ t, (ret v_b).mulVecLin ^ t = ((ret v_b) ^ t).mulVecLin := fun t => by
            induction t with
            | zero => ext x i; simp
            | succ t ih => rw [pow_succ', pow_succ', Matrix.mulVecLin_mul, ← ih]; rfl
          have hstab : ∀ t, LinearMap.range ((ret v_b).mulVecLin ^ (k + t)) =
              LinearMap.range ((ret v_b).mulVecLin ^ k) := fun t => by
            induction t with
            | zero => simp
            | succ t ih =>
              have h1 := range_pow_stabilizes (ret v_b).mulVecLin
              rw [Module.finrank_fin_fun] at h1
              have hmap : ∀ r, LinearMap.range ((ret v_b).mulVecLin ^ (r + 1)) =
                  Submodule.map (ret v_b).mulVecLin (LinearMap.range ((ret v_b).mulVecLin ^ r)) := fun r => by
                ext y; simp only [LinearMap.mem_range, Submodule.mem_map, pow_succ', mul_apply_eq_comp]
                exact ⟨fun ⟨z, hz⟩ => ⟨((ret v_b).mulVecLin ^ r) z, ⟨z, rfl⟩, hz⟩, fun ⟨_, ⟨z, rfl⟩, hy⟩ => ⟨z, hy⟩⟩
              rw [show k + (t + 1) = (k + t) + 1 by omega, hmap, ih, ← hmap k, h1]
          have heB_pow_k : eB ^ k = eB := by
            have hgen : ∀ t, 1 ≤ t → eB ^ t = eB := fun t ht => by
              induction t with
              | zero => omega
              | succ t ih => cases t with | zero => simp | succ t => rw [pow_succ, ih (by omega), heB_idem]
            exact hgen k hk
          have hge_k : k ≤ ω_b * k := Nat.le_mul_of_pos_left k hωb_pos
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge_k
          have hrng_eq : LinearMap.range eB.mulVecLin = LinearMap.range ((ret v_b) ^ k).mulVecLin := by
            rw [← heB_pow_k, show eB ^ k = (ret v_b) ^ (ω_b * k) by dsimp only [eB]; rw [← pow_mul],
              ← hpow_lin, ht, hstab t, hpow_lin]
          unfold stableRank
          rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin, hrng_eq]
        have hker : LinearMap.range eB.mulVecLin ≤ LinearMap.ker G_id.mulVecLin := by
          rintro _ ⟨x, rfl⟩
          change (1 - eB) *ᵥ (eB *ᵥ x) = 0
          rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, heB_idem, sub_self, Matrix.zero_mulVec]
        have hadd := LinearMap.finrank_range_add_finrank_ker G_id.mulVecLin
        rw [Module.finrank_fin_fun] at hadd
        have hker_ge : eB.rank ≤ Module.finrank ℂ (LinearMap.ker G_id.mulVecLin) := by rw [← Matrix.finrank_range_mulVecLin]; exact Submodule.finrank_mono hker
        rw [← Matrix.finrank_range_mulVecLin]
        omega
      -- Step 4: Basis `F_id * A_bas j * G_id` (`j : Fin a₀`, `1 ≤ a₀ ≤ Δ^2`) of `F_id * M_k(ℂ) * G_id` from initial returns!
      let FMG : Submodule ℂ (Matrix (Fin k) (Fin k) ℂ) :=
        Submodule.span ℂ {Z | ∃ v : List A, v.length ≤ n ^ 2 ∧ F_id * ret v * G_id = Z}
      have hFMG_all : ∀ X : Matrix (Fin k) (Fin k) ℂ, F_id * X * G_id ∈ FMG := by
        intro X
        have hX : X ∈ Submodule.span ℂ {Y | ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Y} := by
          rw [hinit_span_ret]; trivial
        refine Submodule.span_induction (p := fun Y _ => F_id * Y * G_id ∈ FMG)
          (fun Y hY => by rcases hY with ⟨v, hv, rfl⟩; exact Submodule.subset_span ⟨v, hv, rfl⟩)
          (by simp)
          (fun Y₁ Y₂ _ _ h1 h2 => by rw [Matrix.mul_add, Matrix.add_mul]; exact FMG.add_mem h1 h2)
          (fun c Y _ h => by rw [Matrix.mul_smul, Matrix.smul_mul]; exact FMG.smul_mem c h) hX
      have hFMG_dim : Module.finrank ℂ FMG ≤ Δ ^ 2 := by
        -- Factor `F_id = P_F * Q_F` and `G_id = P_G * Q_G` via bases of `range F_id` and `range G_idᴴ`!
        let rF := F_id.rank
        let rG := G_id.rank
        let bF := Module.finBasis ℂ (LinearMap.range F_id.mulVecLin)
        let bG := Module.finBasis ℂ (LinearMap.range G_idᵀ.mulVecLin)
        have hG_t_rk : G_idᵀ.rank = rG := Matrix.rank_transpose G_id
        let PF : Matrix (Fin k) (Fin (Module.finrank ℂ (LinearMap.range F_id.mulVecLin))) ℂ :=
          Matrix.of fun i j => (bF j : Fin k → ℂ) i
        let PG : Matrix (Fin k) (Fin (Module.finrank ℂ (LinearMap.range G_idᵀ.mulVecLin))) ℂ :=
          Matrix.of fun i j => (bG j : Fin k → ℂ) i
        -- Map `M : Matrix (Fin dimF) (Fin dimG) ℂ ↦ PF * M * PGᵀ` covers `FMG`!
        let liftFG : Matrix (Fin (Module.finrank ℂ (LinearMap.range F_id.mulVecLin)))
            (Fin (Module.finrank ℂ (LinearMap.range G_idᵀ.mulVecLin))) ℂ →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ :=
          { toFun := fun Z => PF * Z * PGᵀ
            map_add' := fun Z₁ Z₂ => by simp [Matrix.mul_add, Matrix.add_mul]
            map_smul' := fun c Z => by simp [Matrix.mul_smul, Matrix.smul_mul] }
        have hFMG_le_rng : FMG ≤ LinearMap.range liftFG := by
          rw [Submodule.span_le]
          rintro _ ⟨v, _, rfl⟩
          -- Express `F_id * ret v * G_id` as `PF * Z * PGᵀ`!
          let QF : Matrix (Fin (Module.finrank ℂ (LinearMap.range F_id.mulVecLin))) (Fin k) ℂ :=
            Matrix.of fun j c => bF.repr ⟨F_id *ᵥ Pi.single c 1, ⟨Pi.single c 1, rfl⟩⟩ j
          have hPFQF : PF * QF = F_id := by
            ext i c; rw [Matrix.mul_apply]
            have h1 := congrArg (fun x : LinearMap.range F_id.mulVecLin => (x : Fin k → ℂ) i)
              (bF.sum_repr ⟨F_id *ᵥ Pi.single c 1, ⟨Pi.single c 1, rfl⟩⟩)
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Matrix.mulVec_single] at h1
            simpa [PF, QF, mul_comm] using h1
          let QG : Matrix (Fin (Module.finrank ℂ (LinearMap.range G_idᵀ.mulVecLin))) (Fin k) ℂ :=
            Matrix.of fun j c => bG.repr ⟨G_idᵀ *ᵥ Pi.single c 1, ⟨Pi.single c 1, rfl⟩⟩ j
          have hPGQG : PG * QG = G_idᵀ := by
            ext i c; rw [Matrix.mul_apply]
            have h1 := congrArg (fun x : LinearMap.range G_idᵀ.mulVecLin => (x : Fin k → ℂ) i)
              (bG.sum_repr ⟨G_idᵀ *ᵥ Pi.single c 1, ⟨Pi.single c 1, rfl⟩⟩)
            simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Matrix.mulVec_single] at h1
            simpa [PG, QG, mul_comm] using h1
          have hG_fac : QGᵀ * PGᵀ = G_id := by
            rw [← Matrix.transpose_mul, hPGQG, Matrix.transpose_transpose]
          refine ⟨QF * ret v * QGᵀ, ?_⟩
          dsimp only [liftFG, LinearMap.coe_mk, AddHom.coe_mk]
          calc PF * (QF * ret v * QGᵀ) * PGᵀ = (PF * QF) * ret v * (QGᵀ * PGᵀ) := by simp [Matrix.mul_assoc]
            _ = F_id * ret v * G_id := by rw [hPFQF, hG_fac]
        have hle := (Submodule.finrank_mono hFMG_le_rng).trans (LinearMap.finrank_range_le liftFG)
        rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one] at hle
        have hdimF : Module.finrank ℂ (LinearMap.range F_id.mulVecLin) ≤ Δ := (Matrix.finrank_range_mulVecLin _).trans_le hF_rk
        have hdimG : Module.finrank ℂ (LinearMap.range G_idᵀ.mulVecLin) ≤ Δ := by
          rw [Matrix.finrank_range_mulVecLin, hG_t_rk]; exact hG_rk
        calc Module.finrank ℂ FMG ≤ Module.finrank ℂ (LinearMap.range F_id.mulVecLin) *
              Module.finrank ℂ (LinearMap.range G_idᵀ.mulVecLin) := hle
          _ ≤ Δ * Δ := Nat.mul_le_mul hdimF hdimG
          _ = Δ ^ 2 := (sq Δ).symm
      have hFMG_pos : 1 ≤ Module.finrank ℂ FMG := by
        have hF_ne : F_id ≠ 0 := fun h => hC₀_ne (by rw [← hF_C₀, h, Matrix.zero_mul])
        have hG_ne : G_id ≠ 0 := fun h => hR₀_ne (by rw [← hR₀_G, h, Matrix.mul_zero])
        have hexF : ∃ i a, F_id i a ≠ 0 := by by_contra h0; push Not at h0; exact hF_ne (Matrix.ext h0)
        have hexG : ∃ b j, G_id b j ≠ 0 := by by_contra h0; push Not at h0; exact hG_ne (Matrix.ext h0)
        rcases hexF with ⟨i, a, hia⟩; rcases hexG with ⟨b, j, hbj⟩
        have hne : F_id * Matrix.single a b (1 : ℂ) * G_id ≠ 0 := by
          intro h0
          have hij := congrFun (congrFun h0 i) j
          have hval : (F_id * Matrix.single a b (1 : ℂ) * G_id) i j = F_id i a * G_id b j := by
            rw [Matrix.mul_apply, Finset.sum_eq_single b]
            · rw [Matrix.mul_apply, Finset.sum_eq_single a]
              · simp
              · intro r _ hra; simp [hra.symm]
              · intro h; exact absurd (Finset.mem_univ a) h
            · intro r _ hrb
              rw [Matrix.mul_apply]
              have hzero : ∑ x : Fin k, F_id i x * Matrix.single a b (1 : ℂ) x r = 0 :=
                Finset.sum_eq_zero fun x _ => by simp [hrb.symm]
              rw [hzero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hval, Matrix.zero_apply] at hij
          exact mul_ne_zero hia hbj hij
        have hnt : FMG ≠ ⊥ := fun hbot => hne (by
          have hmem : F_id * Matrix.single a b 1 * G_id ∈ (⊥ : Submodule ℂ _) := hbot ▸ hFMG_all _
          simpa using hmem)
        exact Nat.pos_of_ne_zero fun h => hnt (Submodule.finrank_eq_zero.mp h)
      -- Extract a basis `A_bas : Fin a₀ → Matrix (Fin k) (Fin k) ℂ` of `FMG` from initial returns!
      obtain ⟨I_bas, hI_sub, hI_span, hI_lin⟩ :=
        exists_linearIndependent ℂ {Z : Matrix (Fin k) (Fin k) ℂ | ∃ v : List A, v.length ≤ n ^ 2 ∧ F_id * ret v * G_id = Z}
      have hI_fin : I_bas.Finite := by
        have hfin_src : {Z : Matrix (Fin k) (Fin k) ℂ | ∃ v : List A, v.length ≤ n ^ 2 ∧ F_id * ret v * G_id = Z}.Finite := by
          have hsub : {Z | ∃ v : List A, v.length ≤ n ^ 2 ∧ F_id * ret v * G_id = Z} ⊆
              (fun Y => F_id * Y * G_id) '' S_ret := by
            rintro _ ⟨v, _, rfl⟩; exact ⟨ret v, ⟨[v], by simp [prodR]⟩, rfl⟩
          exact (hS_fin.image _).subset hsub
        exact hfin_src.subset hI_sub
      let : Fintype I_bas := hI_fin.fintype
      let a₀ : ℕ := Fintype.card I_bas
      have ha₀_eq : a₀ = Module.finrank ℂ FMG := by
        have hlin_FMG : LinearIndependent ℂ (fun x : I_bas => (⟨x.1, Submodule.subset_span (hI_sub x.2)⟩ : FMG)) :=
          LinearIndependent.of_comp FMG.subtype hI_lin
        let tgtFMG := Submodule.span ℂ (Set.range fun x : I_bas => (⟨x.1, Submodule.subset_span (hI_sub x.2)⟩ : FMG))
        have hspan_FMG : ⊤ ≤ tgtFMG := by
          intro z _
          have hz : z.1 ∈ Submodule.span ℂ I_bas := by rw [hI_span]; exact z.2
          refine Submodule.span_induction (p := fun y _ => ∀ hy' : y ∈ FMG, (⟨y, hy'⟩ : FMG) ∈ tgtFMG)
            (fun y hy hy' => Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
            (fun _ => tgtFMG.zero_mem)
            (fun y₁ y₂ hy₁ hy₂ ih₁ ih₂ hy12 => by
              have h1 : y₁ ∈ FMG := by change y₁ ∈ Submodule.span ℂ _; rw [← hI_span]; exact hy₁
              have h2 : y₂ ∈ FMG := by change y₂ ∈ Submodule.span ℂ _; rw [← hI_span]; exact hy₂
              exact tgtFMG.add_mem (ih₁ h1) (ih₂ h2))
            (fun c y hy ih hcy => by
              have h1 : y ∈ FMG := by change y ∈ Submodule.span ℂ _; rw [← hI_span]; exact hy
              exact tgtFMG.smul_mem c (ih h1)) hz z.2
        let bas := Module.Basis.mk hlin_FMG hspan_FMG
        exact (Module.finrank_eq_card_basis bas).symm
      have ha₀1 : 1 ≤ a₀ := by omega
      have ha₀_le : a₀ ≤ Δ ^ 2 := by omega
      let eI : Fin a₀ ≃ I_bas := (Fintype.equivFin I_bas).symm
      choose vA hvA_len hvA_eq using fun j : Fin a₀ => hI_sub (eI j).2
      let A_bas : Fin a₀ → Matrix (Fin k) (Fin k) ℂ := fun j => ret (vA j)
      have hA_span : ∀ X : Matrix (Fin k) (Fin k) ℂ,
          F_id * X * G_id ∈ Submodule.span ℂ (Set.range fun j : Fin a₀ => F_id * A_bas j * G_id) := by
        intro X
        have hmem : F_id * X * G_id ∈ Submodule.span ℂ I_bas := hI_span.symm ▸ hFMG_all X
        have hrng : Set.range (fun j : Fin a₀ => F_id * A_bas j * G_id) = I_bas := by
          ext Z; simp only [Set.mem_range, A_bas, hvA_eq]
          exact ⟨fun ⟨j, hj⟩ => hj ▸ (eI j).2, fun hZ => ⟨eI.symm ⟨Z, hZ⟩, by simp⟩⟩
        rwa [hrng]
      -- Step 5: Dual-spanning initial family `U_mat : Fin m_U → Matrix (Fin k) (Fin k) ℂ`!
      -- Pick all distinct `ret v` (`|v| ≤ n^2`): it's a finite subset of `S_ret`!
      let InitSet : Finset (Matrix (Fin k) (Fin k) ℂ) :=
        hS_fin.toFinset.filter fun Y => ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Y
      let m_U : ℕ := InitSet.card
      let eU : Fin m_U ≃ InitSet := (Fintype.equivFinOfCardEq (Fintype.card_coe InitSet)).symm
      choose vU hvU_len hvU_eq using fun i : Fin m_U => (Finset.mem_filter.mp (eU i).2).2
      let U_mat : Fin m_U → Matrix (Fin k) (Fin k) ℂ := fun i => ret (vU i)
      have hU_sep : ∀ y : Fin k → ℂ, (∀ i : Fin m_U, (R₀ * U_mat i) *ᵥ y = 0) → y = 0 := by
        intro y hy
        -- Since `U_mat` enumerates all initial returns, `(R₀ * Y) *ᵥ y = 0` for all `Y ∈ M_k(ℂ)`!
        have hallY : ∀ Y : Matrix (Fin k) (Fin k) ℂ, (R₀ * Y) *ᵥ y = 0 := by
          intro Y
          have hY : Y ∈ Submodule.span ℂ {Z | ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Z} := by
            rw [hinit_span_ret]; trivial
          refine Submodule.span_induction (p := fun Z _ => (R₀ * Z) *ᵥ y = 0)
            (fun Z hZ => by
              rcases hZ with ⟨v, hv, rfl⟩
              have hmem : ret v ∈ InitSet :=
                Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr ⟨[v], by simp [prodR]⟩, v, hv, rfl⟩
              have h1 := hy (eU.symm ⟨ret v, hmem⟩)
              have hEq : U_mat (eU.symm ⟨ret v, hmem⟩) = ret v := by
                dsimp only [U_mat]; rw [hvU_eq]; simp
              rwa [hEq] at h1)
            (by simp) (fun Z₁ Z₂ _ _ h1 h2 => by rw [Matrix.mul_add, Matrix.add_mulVec, h1, h2, add_zero])
            (fun c Z _ h => by rw [Matrix.mul_smul, Matrix.smul_mulVec, h, smul_zero]) hY
        by_contra hy_ne
        have hex_j : ∃ j, y j ≠ 0 := by by_contra h0; push Not at h0; exact hy_ne (funext h0)
        have hex_R : ∃ r a, R₀ r a ≠ 0 := by by_contra h0; push Not at h0; exact hR₀_ne (Matrix.ext h0)
        rcases hex_j with ⟨j, hj⟩; rcases hex_R with ⟨r, a, hra⟩
        have h0 := congrFun (hallY (Matrix.single a j 1)) r
        have hval : ((R₀ * Matrix.single a j (1 : ℂ)) *ᵥ y) r = R₀ r a * y j := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single j]
          · congr 1
            rw [Matrix.mul_apply, Finset.sum_eq_single a]
            · simp
            · intro x _ hxa; simp [hxa.symm]
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro c _ hcj
            have hzero : (R₀ * Matrix.single a j (1 : ℂ)) r c = 0 := by
              rw [Matrix.mul_apply]
              exact Finset.sum_eq_zero fun x _ => by simp [hcj.symm]
            rw [hzero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hval, Pi.zero_apply] at h0
        exact mul_ne_zero hra hj h0
      -- Profile map `prof v i := decide ((innerW ((R₀ * U_mat i) *ᵥ v) ((R₀ * U_mat i) *ᵥ v)).re ≠ 0)`!
      let prof : (Fin k → ℂ) → (Fin m_U → Bool) := fun v i =>
        decide ((innerW ((R₀ * U_mat i) *ᵥ v) ((R₀ * U_mat i) *ᵥ v)).re ≠ 0)
      -- For every `T ∈ S_ret ∪ {0}`, `innerW` of `(R₀ * U_mat i * T * C₀) *ᵥ u` is `0` or `1`!
      have hprof_bin : ∀ T : Matrix (Fin k) (Fin k) ℂ, (T ∈ S_ret ∨ T = 0) → ∀ i : Fin m_U,
          (innerW ((R₀ * U_mat i) *ᵥ (T *ᵥ (C₀ *ᵥ u))) ((R₀ * U_mat i) *ᵥ (T *ᵥ (C₀ *ᵥ u)))).re =
            if prof (T *ᵥ (C₀ *ᵥ u)) i then 1 else 0 := by
        intro T hT i
        have heq_vec : (R₀ * U_mat i) *ᵥ (T *ᵥ (C₀ *ᵥ u)) = (R₀ * U_mat i * T * C₀) *ᵥ u := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [heq_vec]
        rcases hT with hTS | rfl
        · -- `g := R₀ * U_mat i * T * C₀ = e * (R₀ * U_mat i * T * C₀) * e ∈ e S_ret e`!
          let g := R₀ * U_mat i * T * C₀
          have hgS : g ∈ S_ret :=
            hS_mul _ (hS_mul _ (hS_mul _ hR₀_S _ ⟨[vU i], by simp [prodR, U_mat]⟩) _ hTS) _ hC₀_S
          have hege : e * g * e = g := by
            dsimp only [g]
            calc e * (R₀ * U_mat i * T * C₀) * e
              _ = (e * R₀) * U_mat i * T * (C₀ * e) := by simp only [Matrix.mul_assoc]
              _ = R₀ * U_mat i * T * C₀ := by rw [he_R₀, hC₀_e]
          by_cases hg0 : g = 0
          · have h0 : R₀ * U_mat i * T * C₀ = 0 := hg0
            simp only [prof, heq_vec, h0, Matrix.zero_mulVec, innerW, Matrix.mulVec_zero,
              dotProduct_zero, Finset.sum_const_zero, Complex.zero_re, ne_eq, not_true_eq_false,
              decide_false, Bool.false_eq_true, ↓reduceIte]
          · have hgG : g ∈ G_fin := by
              rw [Finset.mem_filter, Finset.mem_image]
              exact ⟨⟨g, hS_fin.mem_toFinset.mpr hgS, hege⟩, hg0⟩
            have h1 : (innerW (g *ᵥ u) (g *ᵥ u)).re = 1 := by
              rw [hinnerW_inv g hgG u, hu_norm]
            simp only [prof, heq_vec]
            change (innerW (g *ᵥ u) (g *ᵥ u)).re = if decide ((innerW (g *ᵥ u) (g *ᵥ u)).re ≠ 0) then 1 else 0
            rw [h1]; norm_num
        · simp [prof, innerW]
      have hprof_zero_iff : ∀ v : Fin k → ℂ, prof v = (fun _ => false) ↔ v = 0 := by
        intro v
        constructor
        · intro h0
          apply hU_sep v
          intro i
          have hi := congrFun h0 i
          simp only [prof, decide_eq_false_iff_not, not_not] at hi
          have he_v : e *ᵥ ((R₀ * U_mat i) *ᵥ v) = (R₀ * U_mat i) *ᵥ v := by
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, he_R₀]
          exact (hinnerW_zero_iff _ he_v).mp hi
        · rintro rfl; funext i; simp [prof, innerW]
      -- Step 6: VC-dimension bound `t_max` on `S_prof`!
      let t_max : ℕ := Nat.floor (2 * (10 : ℝ) ^ 8 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)))
      let ShortProds : Set (Matrix (Fin k) (Fin k) ℂ) :=
        insert 0 {T | ∃ ws : List (List A), ws.length ≤ δ + 1 ∧ (∀ v ∈ ws, v.length ≤ D) ∧ prodR ws = T}
      let S_prof : Finset (Fin m_U → Bool) :=
        Finset.univ.filter fun p => ∃ T ∈ ShortProds, prof (T *ᵥ (C₀ *ᵥ u)) = p
      have hSprof_vc : ∀ I : Finset (Fin m_U), t_max < I.card →
          ∃ pat : I → Bool, ∀ x ∈ S_prof, ∃ i : I, x i.1 ≠ pat i := by
        intro I hI_gt
        by_contra hshat
        push Not at hshat
        -- Every pattern `pat : I → Bool` is realized by some `T_pat ∈ ShortProds`!
        let t := I.card
        have ht1 : 1 ≤ t := by omega
        let eI_idx : Fin t ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        let X := Fin t → Bool
        have hcardX : Fintype.card X = 2 ^ t := by simp [X, Fintype.card_pi]
        have hex_T : ∀ x : X, ∃ T ∈ ShortProds, ∀ r : Fin t, prof (T *ᵥ (C₀ *ᵥ u)) (eI_idx r).1 = x r := by
          intro x
          obtain ⟨p_x, hp_S, hp_eq⟩ := hshat (fun i => x (eI_idx.symm i))
          rcases (Finset.mem_filter.mp hp_S).2 with ⟨T, hTS, rfl⟩
          refine ⟨T, hTS, fun r => ?_⟩
          simpa using hp_eq (eI_idx r)
        choose T_pt hT_short hT_prof using hex_T
        let U_sel : Fin t → Matrix (Fin k) (Fin k) ℂ := fun r => U_mat (eI_idx r).1
        -- Show every function `X → ℂ` lies in the `ℂ`-span of degree-`≤ 2t` monomials in `z_{r, j}(x)` and `star z_{r, j}(x)`!
        let m_tot := t * a₀
        let idxR : Fin m_tot → Fin t := fun s => ⟨s.1 / a₀, Nat.div_lt_of_lt_mul (Nat.mul_comm t a₀ ▸ s.2)⟩
        let idxJ : Fin m_tot → Fin a₀ := fun s => ⟨s.1 % a₀, Nat.mod_lt _ ha₀1⟩
        let u_var : Fin (2 * m_tot) → X → ℂ := fun s x =>
          if h : s.1 < m_tot then
            (F_id * A_bas (idxJ ⟨s.1, h⟩) * G_id * U_sel (idxR ⟨s.1, h⟩) * T_pt x).trace
          else
            star ((F_id * A_bas (idxJ ⟨s.1 - m_tot, by omega⟩) * G_id *
              U_sel (idxR ⟨s.1 - m_tot, by omega⟩) * T_pt x).trace)
        -- For each `r : Fin t`, the indicator bit `b_r(x) = if x r then 1 else 0` equals `(innerW ((R₀ * U_sel r * T_pt x * C₀) *ᵥ u) ...)`
        -- which is a quadratic polynomial in `u_var`!
        have hb_quad : ∀ r : Fin t,
            (fun x : X => if x r then (1 : ℂ) else 0) ∈
              Submodule.span ℂ (Set.range fun α : MonLe (2 * m_tot) 2 =>
                fun x : X => ∏ s : Fin (2 * m_tot), (u_var s x) ^ (α.1 s)) := by
          intro r
          -- Express each coordinate `(g * R₀ * U_sel r * T_pt x * C₀ * u) i` as a `ℂ`-linear combination of `u_var`!
          have hcoord_lin : ∀ (g : Matrix (Fin k) (Fin k) ℂ) (i : Fin k),
              ∃ c : Fin a₀ → ℂ, ∀ x : X,
                ((g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i) =
                  ∑ j : Fin a₀, c j * (F_id * A_bas j * G_id * U_sel r * T_pt x).trace := by
            intro g i
            let φ_gi : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ :=
              { toFun := fun Z => ((g * R₀ * Z * C₀) *ᵥ u) i
                map_add' := fun Z₁ Z₂ => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
                map_smul' := fun c Z => by simp [Matrix.smul_mulVec] }
            obtain ⟨c, hc⟩ := linear_functional_eq_sum_trace F_id G_id hF_idem hG_idem A_bas hA_span φ_gi
            refine ⟨c, fun x => ?_⟩
            have h1 := hc (U_sel r * T_pt x)
            have hLHS : φ_gi (G_id * (U_sel r * T_pt x) * F_id) =
                (g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i := by
              dsimp only [φ_gi, LinearMap.coe_mk, AddHom.coe_mk]
              have hmat : g * R₀ * (G_id * (U_sel r * T_pt x) * F_id) * C₀ =
                  g * (R₀ * U_sel r) * T_pt x * C₀ := by
                calc g * R₀ * (G_id * (U_sel r * T_pt x) * F_id) * C₀
                  _ = g * (R₀ * G_id) * U_sel r * T_pt x * (F_id * C₀) := by simp [Matrix.mul_assoc]
                  _ = g * (R₀ * U_sel r) * T_pt x * C₀ := by rw [hR₀_G, hF_C₀]; simp [Matrix.mul_assoc]
              rw [hmat]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            rw [← hLHS, h1]
            refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_assoc]
          have hbit_eq : ∀ x : X, (if x r then (1 : ℂ) else 0) =
              innerW ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))
                ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u))) := by
            intro x
            have hT_mem : T_pt x ∈ S_ret ∨ T_pt x = 0 := by
              rcases hT_short x with h0 | ⟨ws, _, _, hws⟩
              · exact Or.inr h0
              · exact Or.inl ⟨ws, hws⟩
            have hre := hprof_bin (T_pt x) hT_mem (eI_idx r).1
            rw [hT_prof x r] at hre
            have him : (innerW ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))
                ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))).im = 0 := by
              dsimp only [innerW]
              rw [Complex.im_sum]
              refine Finset.sum_eq_zero fun g _ => ?_
              simp only [dotProduct, Pi.star_apply, Complex.im_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
            apply Complex.ext
            · simpa only [apply_ite Complex.re, Complex.one_re, Complex.zero_re] using hre.symm
            · simp only [him, apply_ite Complex.im, Complex.one_im, Complex.zero_im, ite_self]
          have hfn_eq : (fun x : X => if x r then (1 : ℂ) else 0) =
              ∑ g ∈ G_fin, ∑ i : Fin k, fun x : X =>
                star ((g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i) *
                ((g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i) := by
            funext x; rw [hbit_eq x]; simp [innerW, dotProduct]
          rw [hfn_eq]
          refine Submodule.sum_mem _ fun g _ => Submodule.sum_mem _ fun i _ => ?_
          obtain ⟨c, hc⟩ := hcoord_lin g i
          have hexp : (fun x : X =>
              star ((g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i) *
              ((g *ᵥ ((R₀ * U_sel r) *ᵥ (T_pt x *ᵥ (C₀ *ᵥ u)))) i)) =
              ∑ j₁ : Fin a₀, ∑ j₂ : Fin a₀, (star (c j₁) * c j₂) •
                (fun x : X =>
                  u_var ⟨m_tot + (r.1 * a₀ + j₁.1), by have h1 := mul_add_lt_mul r.2 j₁.2; dsimp only [m_tot]; omega⟩ x *
                  u_var ⟨r.1 * a₀ + j₂.1, by have h2 := mul_add_lt_mul r.2 j₂.2; dsimp only [m_tot]; omega⟩ x) := by
            funext x
            rw [hc x, star_sum, Finset.sum_mul_sum]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            have hlt2 : r.1 * a₀ + j₂.1 < m_tot := mul_add_lt_mul r.2 j₂.2
            have hlt1 : r.1 * a₀ + j₁.1 < m_tot := mul_add_lt_mul r.2 j₁.2
            have hnlt1 : ¬ (m_tot + (r.1 * a₀ + j₁.1) < m_tot) := by omega
            have hsub1 : m_tot + (r.1 * a₀ + j₁.1) - m_tot = r.1 * a₀ + j₁.1 := by omega
            have hdiv1 : (r.1 * a₀ + j₁.1) / a₀ = r.1 := by
              rw [mul_comm r.1 a₀, Nat.mul_add_div ha₀1, Nat.div_eq_of_lt j₁.2, add_zero]
            have hmod1 : (r.1 * a₀ + j₁.1) % a₀ = j₁.1 := by
              rw [mul_comm r.1 a₀, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2]
            have hdiv2 : (r.1 * a₀ + j₂.1) / a₀ = r.1 := by
              rw [mul_comm r.1 a₀, Nat.mul_add_div ha₀1, Nat.div_eq_of_lt j₂.2, add_zero]
            have hmod2 : (r.1 * a₀ + j₂.1) % a₀ = j₂.1 := by
              rw [mul_comm r.1 a₀, Nat.mul_add_mod, Nat.mod_eq_of_lt j₂.2]
            have hu1 : u_var ⟨m_tot + (r.1 * a₀ + j₁.1), by omega⟩ x =
                star ((F_id * A_bas j₁ * G_id * U_sel r * T_pt x).trace) := by
              simp only [u_var, hnlt1, ↓reduceDIte, idxJ, idxR, hsub1, hdiv1, hmod1, Fin.eta]
            have hu2 : u_var ⟨r.1 * a₀ + j₂.1, by omega⟩ x =
                (F_id * A_bas j₂ * G_id * U_sel r * T_pt x).trace := by
              simp only [u_var, hlt2, ↓reduceDIte, idxJ, idxR, hdiv2, hmod2, Fin.eta]
            rw [hu1, hu2, star_mul']; ring
          rw [hexp]
          refine Submodule.sum_mem _ fun j₁ _ => Submodule.sum_mem _ fun j₂ _ =>
            Submodule.smul_mem _ _ (quad_mem_span_monLe_two u_var _ _)
        -- Every function `X → ℂ` is a linear combination of point indicators `∏ r, (if s r then b_r else 1 - b_r)`
        -- which expand into products of at most `t` quadratic bits `b_r`, hence lie in `span (MonLe (2 * m_tot) (2 * t))`!
        have hspan_top : Submodule.span ℂ (Set.range fun α : MonLe (2 * m_tot) (2 * t) =>
            fun x : X => ∏ s : Fin (2 * m_tot), (u_var s x) ^ (α.1 s)) = ⊤ := by
          rw [eq_top_iff]; intro f _
          have hf : f = ∑ x₀ : X, f x₀ • (fun x : X => if x = x₀ then (1 : ℂ) else 0) := by
            funext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single x]
            · simp
            · intro x₀ _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ x) h
          rw [hf]
          refine Submodule.sum_mem _ fun x₀ _ => Submodule.smul_mem _ _ ?_
          have hind : (fun x : X => if x = x₀ then (1 : ℂ) else 0) =
              fun x : X => ∏ r : Fin t, ((if x₀ r then (1 : ℂ) else 0) * (if x r then (1 : ℂ) else 0) +
                (if x₀ r then (0 : ℂ) else 1) * (1 - if x r then (1 : ℂ) else 0)) := by
            funext x
            by_cases hxx : x = x₀
            · subst hxx; rw [ite_eq_left rfl]
              exact (Finset.prod_eq_one fun r _ => by cases x r <;> simp).symm
            · rw [ite_eq_right hxx]
              have hex : ∃ r : Fin t, x r ≠ x₀ r := by
                by_contra h; push Not at h; exact hxx (funext h)
              rcases hex with ⟨r, hr⟩
              refine (Finset.prod_eq_zero (Finset.mem_univ r) ?_).symm
              cases hx : x r <;> cases hx0 : x₀ r
              · exact absurd (hx.trans hx0.symm) hr
              · simp
              · simp
              · exact absurd (hx.trans hx0.symm) hr
          rw [hind]
          have h1_mem : (fun _ : X => (1 : ℂ)) ∈
              Submodule.span ℂ (Set.range fun α : MonLe (2 * m_tot) 2 =>
                fun x : X => ∏ s : Fin (2 * m_tot), (u_var s x) ^ (α.1 s)) :=
            Submodule.subset_span ⟨⟨0, by simp⟩, by funext x; simp⟩
          have hfac_mem : ∀ r : Fin t,
              (fun x : X => (if x₀ r then (1 : ℂ) else 0) * (if x r then (1 : ℂ) else 0) +
                (if x₀ r then (0 : ℂ) else 1) * (1 - if x r then (1 : ℂ) else 0)) ∈
              Submodule.span ℂ (Set.range fun α : MonLe (2 * m_tot) 2 =>
                fun x : X => ∏ s : Fin (2 * m_tot), (u_var s x) ^ (α.1 s)) := by
            intro r
            cases hx0 : x₀ r
            · have heq : (fun x : X => (if false then (1 : ℂ) else 0) * (if x r then (1 : ℂ) else 0) +
                  (if false then (0 : ℂ) else 1) * (1 - if x r then (1 : ℂ) else 0)) =
                  (fun _ : X => (1 : ℂ)) - (fun x : X => if x r then (1 : ℂ) else 0) := by
                funext x; simp
              rw [heq]; exact Submodule.sub_mem _ h1_mem (hb_quad r)
            · have heq : (fun x : X => (if true then (1 : ℂ) else 0) * (if x r then (1 : ℂ) else 0) +
                  (if true then (0 : ℂ) else 1) * (1 - if x r then (1 : ℂ) else 0)) =
                  (fun x : X => if x r then (1 : ℂ) else 0) := by
                funext x; simp
              rw [heq]; exact hb_quad r
          have hprod := prod_quad_mem_span_monLe u_var _ hfac_mem Finset.univ
          have hcard : 2 * (Finset.univ : Finset (Fin t)).card = 2 * t := by
            rw [Finset.card_univ, Fintype.card_fin]
          rw [hcard] at hprod
          exact hprod
        -- Apply `complex_shattering_bound`!
        have hshat_le := complex_shattering_bound hk hΔ ha₀1 ha₀_le ht1 hcardX S_ret hS_fin hS_one hS_mul
          eA eB heA_S heB_S hF_rk hG_rk A_bas (fun j => ⟨[vA j], by simp [prodR, A_bas]⟩)
          U_sel (fun r => ⟨[vU (eI_idx r).1], by simp [prodR, U_sel, U_mat]⟩)
          T_pt (fun x => by
            rcases hT_short x with h0 | ⟨ws, _, _, hws⟩
            · exact Or.inr h0
            · exact Or.inl ⟨ws, hws⟩)
          (fun x _hTS hTne => by
            rcases hT_short x with h0 | ⟨ws, hws_len, hws_short, hws_eq⟩
            · exact absurd h0 hTne
            · have h1 := hgood ws (by omega) hws_short
              rw [hws_eq] at h1; omega)
          (fun j r => by
            have h1 := hgood [vA j, vU (eI_idx r).1] (by simp) (by
              intro v hv; simp at hv
              rcases hv with rfl | rfl
              · exact (hvA_len j).trans hn2_le_D
              · exact (hvU_len _).trans hn2_le_D)
            have h2 : prodR [vA j, vU (eI_idx r).1] = A_bas j * U_sel r := by
              simp [prodR, A_bas, U_sel, U_mat]
            rw [h2] at h1; omega)
          hspan_top
        have hle_nat : t ≤ t_max := Nat.le_floor hshat_le
        omega
      -- Step 7: Apply `binary_interpolation_real_vc` to `S_prof` and run inductive rank drop `j = 0, ..., δ`!
      obtain ⟨c_vc, hc_deg, hc_eval⟩ :=
        binary_interpolation_real_vc S_prof hSprof_vc (fun p => if p.1 = (fun _ => false) then (1 : ℝ) else 0)
      have hdrop_ind : ∀ j : ℕ, j ≤ δ →
          ∃ ws : List (List A), ws.length ≤ j ∧ (∀ v ∈ ws, v.length ≤ D) ∧
            (prodR ws).rank ≤ k - j := by
        intro j hj
        induction j with
        | zero =>
          refine ⟨[], by simp, fun _ hv => absurd hv List.not_mem_nil, ?_⟩
          simp [prodR, Matrix.rank_one]
        | succ j ih =>
          obtain ⟨wsG, hG_len, hG_short, hG_rk⟩ := ih (by omega)
          by_cases halready : (prodR wsG).rank ≤ k - (j + 1)
          · exact ⟨wsG, hG_len.trans (Nat.le_succ j), hG_short, halready⟩
          · -- `B₀ := prodR wsG` has `B₀.rank > k - (j + 1) ≥ k - δ ≥ 0`, so `B₀ ≠ 0`!
            let B₀ := prodR wsG
            have hB₀_ne : B₀ ≠ 0 := by
              intro h0
              have : (prodR wsG).rank = 0 := by rw [← show B₀ = prodR wsG from rfl, h0, Matrix.rank_zero]
              omega
            -- Pick an initial return `v₀` (`|v₀| ≤ n^2`) with `B₀ * ret v₀ * C₀ * u ≠ 0`!
            have hex_v0 : ∃ v₀ : List A, v₀.length ≤ n ^ 2 ∧ B₀ *ᵥ (ret v₀ *ᵥ (C₀ *ᵥ u)) ≠ 0 := by
              by_contra hall; push Not at hall
              have hallY : ∀ Y : Matrix (Fin k) (Fin k) ℂ, B₀ *ᵥ (Y *ᵥ (C₀ *ᵥ u)) = 0 := by
                intro Y
                have hY : Y ∈ Submodule.span ℂ {Z | ∃ v : List A, v.length ≤ n ^ 2 ∧ ret v = Z} := by
                  rw [hinit_span_ret]; trivial
                refine Submodule.span_induction (p := fun Z _ => B₀ *ᵥ (Z *ᵥ (C₀ *ᵥ u)) = 0)
                  (fun Z hZ => by rcases hZ with ⟨v, hv, rfl⟩; exact hall v hv)
                  (by simp) (fun Z₁ Z₂ _ _ h1 h2 => by rw [Matrix.add_mulVec, Matrix.mulVec_add, h1, h2, add_zero])
                  (fun c Z _ h => by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, h, smul_zero]) hY
              have hex_r : ∃ r a, B₀ r a ≠ 0 := by by_contra h0; push Not at h0; exact hB₀_ne (Matrix.ext h0)
              have hex_c : ∃ c, (C₀ *ᵥ u) c ≠ 0 := by by_contra h0; push Not at h0; exact hC₀_u_ne (funext h0)
              rcases hex_r with ⟨r, a, hra⟩; rcases hex_c with ⟨c, hc⟩
              have h0 := congrFun (hallY (Matrix.single a c 1)) r
              have hval : (B₀ *ᵥ (Matrix.single a c (1 : ℂ) *ᵥ (C₀ *ᵥ u))) r = B₀ r a * (C₀ *ᵥ u) c := by
                change ∑ x : Fin k, B₀ r x * (Matrix.single a c (1 : ℂ) *ᵥ (C₀ *ᵥ u)) x = B₀ r a * (C₀ *ᵥ u) c
                rw [Finset.sum_eq_single a]
                · congr 1
                  change ∑ y : Fin k, Matrix.single a c (1 : ℂ) a y * (C₀ *ᵥ u) y = (C₀ *ᵥ u) c
                  rw [Finset.sum_eq_single c]
                  · simp
                  · intro x _ hxc; simp [hxc.symm]
                  · intro h; exact absurd (Finset.mem_univ c) h
                · intro x _ hxa
                  have hzero : (Matrix.single a c (1 : ℂ) *ᵥ (C₀ *ᵥ u)) x = 0 := by
                    change ∑ y : Fin k, Matrix.single a c (1 : ℂ) x y * (C₀ *ᵥ u) y = 0
                    exact Finset.sum_eq_zero fun y _ => by simp [hxa.symm]
                  rw [hzero, mul_zero]
                · intro h; exact absurd (Finset.mem_univ a) h
              rw [hval, Pi.zero_apply] at h0
              exact mul_ne_zero hra hc h0
            rcases hex_v0 with ⟨v₀, hv0_len, hy_ne⟩
            let y : Fin k → ℂ := B₀ *ᵥ (ret v₀ *ᵥ (C₀ *ᵥ u))
            -- Build real linear readout `L_y : M_n(ℂ) →ₗ[ℝ] (Fin (2 * m_U * G_fin.card * k) → ℝ)`
            -- recording `(Re, Im)` of `((g * R₀ * U_mat i * Q * X * P) *ᵥ y) r`!
            let eG : Fin G_fin.card ≃ G_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe G_fin)).symm
            let M_out := 2 * (m_U * (G_fin.card * k))
            let L_y : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin M_out → ℝ) :=
              { toFun := fun X idx =>
                  let half := m_U * (G_fin.card * k)
                  let pos := idx.1 % half
                  let i_u : Fin m_U := ⟨pos / (G_fin.card * k), by
                    have hgk : 0 < G_fin.card * k := Nat.mul_pos (Finset.card_pos.mpr ⟨e, he_mem_G⟩) hk
                    have hmU : 0 < m_U := Finset.card_pos.mpr ⟨ret v₀,
                      Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr ⟨[v₀], by simp [prodR]⟩, v₀, hv0_len, rfl⟩⟩
                    have hpos : pos < half := Nat.mod_lt _ (Nat.mul_pos hmU hgk)
                    exact Nat.div_lt_of_lt_mul (Nat.mul_comm m_U (G_fin.card * k) ▸ hpos)⟩
                  let rem := pos % (G_fin.card * k)
                  let i_g : Fin G_fin.card := ⟨rem / k, Nat.div_lt_of_lt_mul (by
                    have hrem : rem < G_fin.card * k := Nat.mod_lt _ (Nat.mul_pos (Finset.card_pos.mpr ⟨e, he_mem_G⟩) hk)
                    exact Nat.mul_comm G_fin.card k ▸ hrem)⟩
                  let i_k : Fin k := ⟨rem % k, Nat.mod_lt _ hk⟩
                  let zval : ℂ := ((eG i_g).1 *ᵥ ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))) i_k
                  if idx.1 < half then zval.re else zval.im
                map_add' := fun X₁ X₂ => by
                  funext idx; dsimp only
                  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]
                  split_ifs <;> simp
                map_smul' := fun r X => by
                  funext idx; dsimp only
                  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul,
                    Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
                  split_ifs <;> simp }
            -- Express `X ↦ ∑ I, c_vc I * ∏ i ∈ I, (innerW ((R₀ * U_mat i * Q * X * P) *ᵥ y) ...).re`
            -- as a real polynomial of degree `≤ 2 * t_max` in `L_y X`!
            have hbit_quad_real : ∀ i_u : Fin m_U,
                (fun X : Matrix (Fin n) (Fin n) ℂ =>
                  (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))
                    ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))).re) ∈
                  Submodule.span ℝ (Set.range fun α : MonLe M_out 2 =>
                    fun X => ∏ s : Fin M_out, (L_y X s) ^ (α.1 s)) := by
              intro i_u
              have hre_eq : (fun X : Matrix (Fin n) (Fin n) ℂ =>
                  (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))
                    ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))).re) =
                  ∑ i_g : Fin G_fin.card, ∑ i_k : Fin k,
                    fun X =>
                      let half := m_U * (G_fin.card * k)
                      let pos := i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)
                      have hpos_lt : pos < half :=
                        mul_add_lt_mul i_u.2 (mul_add_lt_mul i_g.2 i_k.2)
                      L_y X ⟨pos, by dsimp only [M_out]; omega⟩ * L_y X ⟨pos, by dsimp only [M_out]; omega⟩ +
                      L_y X ⟨half + pos, by dsimp only [M_out]; omega⟩ * L_y X ⟨half + pos, by dsimp only [M_out]; omega⟩ := by
                funext X
                rw [hinnerW_re, ← Finset.sum_coe_sort G_fin, ← Equiv.sum_comp eG]
                simp only [Finset.sum_apply]
                refine Finset.sum_congr rfl fun i_g _ => Finset.sum_congr rfl fun i_k _ => ?_
                have hrem_lt : i_g.1 * k + i_k.1 < G_fin.card * k := mul_add_lt_mul i_g.2 i_k.2
                have hpos_lt : i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1) < m_U * (G_fin.card * k) :=
                  mul_add_lt_mul i_u.2 hrem_lt
                have hgk_pos : 0 < G_fin.card * k := Nat.mul_pos (Finset.card_pos.mpr ⟨e, he_mem_G⟩) hk
                have hdiv_u : (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)) / (G_fin.card * k) = i_u.1 := by
                  rw [mul_comm i_u.1, Nat.mul_add_div hgk_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
                have hmod_u : (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)) % (G_fin.card * k) = i_g.1 * k + i_k.1 := by
                  rw [mul_comm i_u.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
                have hdiv_g : (i_g.1 * k + i_k.1) / k = i_g.1 := by
                  rw [mul_comm i_g.1, Nat.mul_add_div hk, Nat.div_eq_of_lt i_k.2, add_zero]
                have hmod_g : (i_g.1 * k + i_k.1) % k = i_k.1 := by
                  rw [mul_comm i_g.1, Nat.mul_add_mod, Nat.mod_eq_of_lt i_k.2]
                have hmod_half1 : (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)) % (m_U * (G_fin.card * k)) =
                    i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1) := Nat.mod_eq_of_lt hpos_lt
                have hmod_half2 : (m_U * (G_fin.card * k) + (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1))) %
                    (m_U * (G_fin.card * k)) = i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1) := by
                  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hpos_lt]
                have hre_val : L_y X ⟨i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1), by dsimp only [M_out]; omega⟩ =
                    (((eG i_g).1 *ᵥ ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))) i_k).re := by
                  simp only [L_y, LinearMap.coe_mk, AddHom.coe_mk, hmod_half1, hdiv_u, hmod_u, hdiv_g, hmod_g,
                    Fin.eta, hpos_lt, ↓reduceIte]
                have him_val : L_y X ⟨m_U * (G_fin.card * k) + (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)), by dsimp only [M_out]; omega⟩ =
                    (((eG i_g).1 *ᵥ ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))) i_k).im := by
                  have hnlt : ¬ (m_U * (G_fin.card * k) + (i_u.1 * (G_fin.card * k) + (i_g.1 * k + i_k.1)) < m_U * (G_fin.card * k)) := by omega
                  simp only [L_y, LinearMap.coe_mk, AddHom.coe_mk, hmod_half2, hdiv_u, hmod_u, hdiv_g, hmod_g,
                    Fin.eta, hnlt, ↓reduceIte]
                rw [hre_val, him_val, Complex.sq_norm, Complex.normSq_apply]
              rw [hre_eq]
              refine Submodule.sum_mem _ fun i_g _ => Submodule.sum_mem _ fun i_k _ => ?_
              exact Submodule.add_mem _ (quad_mem_span_monLe_two (fun s X => L_y X s) _ _)
                (quad_mem_span_monLe_two (fun s X => L_y X s) _ _)
            -- Therefore the full zero-test polynomial lies in `span (MonLe M_out (2 * t_max))`!
            have hpoly_mem : (fun X : Matrix (Fin n) (Fin n) ℂ =>
                ∑ I : Finset (Fin m_U), c_vc I * ∏ i_u ∈ I,
                  (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))
                    ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))).re) ∈
                Submodule.span ℝ (Set.range fun α : MonLe M_out (2 * t_max) =>
                  fun X => ∏ s : Fin M_out, (L_y X s) ^ (α.1 s)) := by
              have hfn : (fun X : Matrix (Fin n) (Fin n) ℂ =>
                  ∑ I : Finset (Fin m_U), c_vc I * ∏ i_u ∈ I,
                    (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))
                      ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))).re) =
                  ∑ I : Finset (Fin m_U), c_vc I • fun X => ∏ i_u ∈ I,
                    (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))
                      ((R₀ * U_mat i_u) *ᵥ ((Q * X * P) *ᵥ y))).re := by
                funext X; simp [Finset.sum_apply]
              rw [hfn]
              refine Submodule.sum_mem _ fun I _ => ?_
              by_cases hcI : c_vc I = 0
              · rw [hcI, zero_smul]; exact Submodule.zero_mem _
              · refine Submodule.smul_mem _ _ ?_
                have hI_le : 2 * I.card ≤ 2 * t_max := by have := hc_deg I hcI; omega
                exact span_monLe_mono hI_le (fun s X => L_y X s)
                  (prod_quad_mem_span_monLe (fun s X => L_y X s) _ hbit_quad_real I)
            -- Extract coefficients `c_real : MonLe M_out (2 * t_max) → ℝ`!
            rw [Submodule.mem_span_range_iff_exists_fun] at hpoly_mem
            rcases hpoly_mem with ⟨c_real, hc_real⟩
            -- An original zero word `w_zero` passes the test (`eval = 1 ≠ 0`)!
            rcases F.mortal.2 with ⟨w_zero, hw_zero⟩
            have hpass_w0 : (∑ α : MonLe M_out (2 * t_max),
                c_real α * ∏ s : Fin M_out, (L_y (matrixWord M w_zero) s) ^ (α.1 s)) ≠ 0 := by
              have h1 := congrFun hc_real (matrixWord M w_zero)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
              rw [h1, hw_zero]
              have h0_mem : (fun _ : Fin m_U => false) ∈ S_prof := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, 0, Set.mem_insert 0 _, ?_⟩
                simp [prof, innerW]
              have hev0 := hc_eval ⟨fun _ => false, h0_mem⟩
              dsimp only at hev0
              rw [ite_eq_left rfl] at hev0
              have hmatch : (∑ I : Finset (Fin m_U), c_vc I * ∏ i_u ∈ I,
                  (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * (0 : Matrix (Fin n) (Fin n) ℂ) * P) *ᵥ y))
                    ((R₀ * U_mat i_u) *ᵥ ((Q * (0 : Matrix (Fin n) (Fin n) ℂ) * P) *ᵥ y))).re) =
                  ∑ I : Finset (Fin m_U), c_vc I * sqfreeEvalReal I (fun _ => false) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                congr 1; unfold sqfreeEvalReal
                refine Finset.prod_congr rfl fun i_u _ => by simp [innerW]
              rw [hmatch, hev0]; norm_num
            -- Apply `exists_short_word_passing_realPoly`!
            obtain ⟨u_short, hu_len, hu_pass⟩ :=
              exists_short_word_passing_realPoly M L_y c_real w_zero hpass_w0
            -- Verify `(2 * n ^ 2 + 1) ^ (2 * t_max) ≤ D`!
            have hpow_le_D : (2 * n ^ 2 + 1) ^ (2 * t_max) ≤ D := by
              have hbase : ((2 * n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (3 * logDim n) := by
                have h1 : 2 * n ^ 2 + 1 ≤ (2 * n) ^ 3 := by
                  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
                  nlinarith [pow_two n, pow_three n]
                calc ((2 * n ^ 2 + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
                  _ = Real.exp (((3 : ℕ) : ℝ) * logDim n) := by
                      unfold logDim; rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]; push_cast; ring
                  _ = Real.exp (3 * logDim n) := by norm_num
              have htm_le : (t_max : ℝ) ≤ 2 * (10 : ℝ) ^ 8 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) :=
                Nat.floor_le (by positivity)
              have hpow : (((2 * n ^ 2 + 1) ^ (2 * t_max) : ℕ) : ℝ) ≤
                  Real.exp ((10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n) := by
                calc (((2 * n ^ 2 + 1) ^ (2 * t_max) : ℕ) : ℝ)
                  _ = ((2 * n ^ 2 + 1 : ℕ) : ℝ) ^ (2 * t_max) := by push_cast; rfl
                  _ ≤ (Real.exp (3 * logDim n)) ^ (2 * t_max) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
                  _ = Real.exp (((2 * t_max : ℕ) : ℝ) * (3 * logDim n)) := by rw [← Real.exp_natCast_mul]
                  _ ≤ Real.exp ((10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n) := by
                      apply Real.exp_le_exp.mpr
                      have hLnn : 0 ≤ logDim n := by linarith
                      push_cast
                      have : (2 : ℝ) * (t_max : ℝ) * (3 * logDim n) = 6 * (t_max : ℝ) * logDim n := by ring
                      rw [this]
                      nlinarith
              exact Nat.cast_le.mp (hpow.trans (Nat.le_ceil _))
            have hu_short : u_short.length ≤ D := hu_len.trans hpow_le_D
            -- Since `u_short.length ≤ D`, `T_u := ret u_short * B₀ * ret v₀` is a product of `≤ j + 2 ≤ δ + 1` short returns!
            let ws_u : List (List A) := u_short :: (wsG ++ [v₀])
            have hTu_mem : prodR ws_u ∈ ShortProds := by
              right
              refine ⟨ws_u, ?_, ?_, rfl⟩
              · dsimp only [ws_u]; simp; omega
              · intro v hv
                dsimp only [ws_u] at hv
                rcases List.mem_cons.mp hv with rfl | hv'
                · exact hu_short
                · rcases List.mem_append.mp hv' with hv1 | hv2
                  · exact hG_short v hv1
                  · simp at hv2; subst hv2; exact hv0_len.trans hn2_le_D
            have hTu_vec : prodR ws_u *ᵥ (C₀ *ᵥ u) = ret u_short *ᵥ y := by
              dsimp only [ws_u, prodR, y, B₀]
              simp [List.map_append, List.prod_append, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            have hprof_u_mem : prof (ret u_short *ᵥ y) ∈ S_prof := by
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, prodR ws_u, hTu_mem, by rw [hTu_vec]⟩
            -- Evaluate `c_real` at `matrixWord M u_short`: agrees with `c_vc` on `prof (ret u_short *ᵥ y)`!
            have hret_u_kill : ret u_short *ᵥ y = 0 := by
              have h1 := congrFun hc_real (matrixWord M u_short)
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
              rw [h1] at hu_pass
              have hmatch : (∑ I : Finset (Fin m_U), c_vc I * ∏ i_u ∈ I,
                  (innerW ((R₀ * U_mat i_u) *ᵥ ((Q * matrixWord M u_short * P) *ᵥ y))
                    ((R₀ * U_mat i_u) *ᵥ ((Q * matrixWord M u_short * P) *ᵥ y))).re) =
                  ∑ I : Finset (Fin m_U), c_vc I * sqfreeEvalReal I (prof (ret u_short *ᵥ y)) := by
                refine Finset.sum_congr rfl fun I _ => ?_
                congr 1; unfold sqfreeEvalReal
                refine Finset.prod_congr rfl fun i_u _ => ?_
                have hbin := hprof_bin (prodR ws_u) (Or.inl ⟨ws_u, rfl⟩) i_u
                rw [hTu_vec] at hbin
                exact hbin
              rw [hmatch] at hu_pass
              have hevu := hc_eval ⟨prof (ret u_short *ᵥ y), hprof_u_mem⟩
              dsimp only at hevu
              rw [hevu] at hu_pass
              have hp0 : prof (ret u_short *ᵥ y) = (fun _ => false) := by
                by_contra hne; rw [ite_eq_right hne] at hu_pass; exact hu_pass rfl
              exact (hprof_zero_iff _).mp hp0
            -- Therefore `(prodR (u_short :: wsG)).rank < B₀.rank ≤ k - j`, so `≤ k - (j + 1)`!
            have hdrop_rk : (prodR (u_short :: wsG)).rank < B₀.rank := by
              let RG := LinearMap.range B₀.mulVecLin
              let φ : RG →ₗ[ℂ] (Fin k → ℂ) := (ret u_short).mulVecLin.comp RG.subtype
              have hrng_eq : LinearMap.range (prodR (u_short :: wsG)).mulVecLin = LinearMap.range φ := by
                ext z; simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype,
                  Matrix.mulVecLin_apply, prodR, List.map_cons, List.prod_cons]
                exact ⟨fun ⟨a, ha⟩ => ⟨⟨B₀ *ᵥ a, ⟨a, rfl⟩⟩, by simpa [B₀, prodR, Matrix.mulVec_mulVec] using ha⟩,
                  fun ⟨⟨_, ⟨a, rfl⟩⟩, ha⟩ => ⟨a, by simpa [B₀, prodR, Matrix.mulVec_mulVec] using ha⟩⟩
              rw [← Matrix.finrank_range_mulVecLin (prodR (u_short :: wsG)), ← Matrix.finrank_range_mulVecLin B₀, hrng_eq]
              change Module.finrank ℂ (LinearMap.range φ) < Module.finrank ℂ RG
              have hadd := LinearMap.finrank_range_add_finrank_ker φ
              have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
                have hy_mem : y ∈ RG := ⟨ret v₀ *ᵥ (C₀ *ᵥ u), rfl⟩
                have hne : LinearMap.ker φ ≠ ⊥ := fun hbot => by
                  have hm : (⟨y, hy_mem⟩ : RG) ∈ (⊥ : Submodule ℂ RG) := hbot ▸ hret_u_kill
                  rw [Submodule.mem_bot] at hm
                  exact hy_ne (congrArg Subtype.val hm)
                exact Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
              omega
            refine ⟨u_short :: wsG, by simp; omega, ?_, by
              change (prodR (u_short :: wsG)).rank < (prodR wsG).rank at hdrop_rk; omega⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hu_short
            · exact hG_short v hv'
      -- At `j = δ`, `ws_δ` has length `≤ δ ≤ δ + 2`, all middles `≤ D`, and `stableRank ≤ rank ≤ k - δ`, contradiction!
      obtain ⟨ws_δ, hδ_len, hδ_short, hδ_rk⟩ := hdrop_ind δ le_rfl
      have hsr_le_rk : stableRank (prodR ws_δ) ≤ (prodR ws_δ).rank := by
        unfold stableRank
        have h1 : (prodR ws_δ) ^ k = (prodR ws_δ) * (prodR ws_δ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [h1]; exact Matrix.rank_mul_le_left _ _
      have hgt := hgood ws_δ (by omega) hδ_short
      omega

/-! ## Section 5: Batch Iteration and Proof of Appendix A Equation (2) -/

set_option maxHeartbeats 600000 in
/-- **Irreducible complex mortality bound** (Appendix A, `.tex:913–926`):
For every irreducible finite mortal complex action `F : ComplexIrredFactor A` of dimension `n = F.n ≥ 1`,
`log (1 + shortestZeroLen F.act) ≤ C_irred * n^(2/3) * (logDim n)^(4/3)`. -/
theorem theorem_complex_irred_trace_volume :
    ∃ C_irred : ℝ, 0 < C_irred ∧ ∀ {A : Type*} (F : ComplexIrredFactor A),
      Real.log (1 + (shortestZeroLen F.act : ℝ)) ≤
        C_irred * (F.n : ℝ) ^ ((2 : ℝ) / 3) * (logDim F.n) ^ ((4 : ℝ) / 3) := by
  refine ⟨(10 : ℝ) ^ 12, by positivity, fun {A} F => ?_⟩
  let n := F.n
  have hn1 : 1 ≤ n := F.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hL_pos : 0 < logDim n := logDim_pos hn1
  have hL_ge : (1 / 2 : ℝ) ≤ logDim n := by
    unfold logDim
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_natCast_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
    exact hlog2.trans (Real.log_le_log (by norm_num) h2)
  -- Choose `Δ := max 1 ⌈(n / logDim n)^(1/3)⌉₊`!
  let Δ : ℕ := max 1 (Nat.ceil (((n : ℝ) / logDim n) ^ ((1 : ℝ) / 3)))
  have hΔ1 : 1 ≤ Δ := le_max_left _ _
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
  let D := Nat.ceil (Real.exp ((10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n))
  have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  -- Iterate `exists_complex_irred_batch_step` for `b` steps (`0 ≤ b ≤ n / Δ + 1`)!
  let fac : ℕ := 1 + Δ * (Δ + 2)
  have hfac_ge2 : 2 ≤ fac := by dsimp only [fac]; nlinarith
  have hiter : ∀ b : ℕ, ∃ h : List A,
      (matrixWord F.act h).rank ≤ n - b * Δ ∧
      h.length ≤ (2 * fac) ^ b * D := by
    intro b
    induction b with
    | zero =>
      refine ⟨[], by simp [matrixWord, Matrix.rank_one, n], by simp⟩
    | succ b ih =>
      rcases ih with ⟨h, hrk, hlen⟩
      by_cases hrk0 : (matrixWord F.act h).rank = 0
      · refine ⟨h, by omega, hlen.trans ?_⟩
        exact Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
      · have hk1 : 1 ≤ (matrixWord F.act h).rank := Nat.pos_of_ne_zero hrk0
        obtain ⟨h', hrk', hlen'⟩ := exists_complex_irred_batch_step F h hk1 hΔ1
        refine ⟨h', ?_, ?_⟩
        · have hmin : min Δ (matrixWord F.act h).rank = Δ ∨ min Δ (matrixWord F.act h).rank = (matrixWord F.act h).rank :=
            min_choice Δ _
          rcases hmin with hm | hm
          · rw [hm] at hrk'; rw [Nat.succ_mul]; omega
          · rw [hm, Nat.sub_self] at hrk'; omega
        · have hmul_le : 1 + min Δ (matrixWord F.act h).rank * (min Δ (matrixWord F.act h).rank + 2) ≤ fac := by
            dsimp only [fac]; have hle : min Δ (matrixWord F.act h).rank ≤ Δ := min_le_left _ _
            exact Nat.add_le_add_left (Nat.mul_le_mul hle (Nat.add_le_add_right hle 2)) 1
          have h1 : h'.length ≤ fac * (h.length + D) := hlen'.trans (Nat.mul_le_mul_right _ hmul_le)
          have hpow1 : 1 ≤ (2 * fac) ^ b := one_le_pow₀ (by omega)
          have h2 : h.length + D ≤ 2 * (2 * fac) ^ b * D := by
            calc h.length + D ≤ (2 * fac) ^ b * D + (2 * fac) ^ b * D :=
                  Nat.add_le_add hlen (Nat.le_mul_of_pos_left D (by omega))
              _ = 2 * (2 * fac) ^ b * D := by ring
          calc h'.length ≤ fac * (2 * (2 * fac) ^ b * D) := h1.trans (Nat.mul_le_mul_left fac h2)
            _ = (2 * fac) ^ (b + 1) * D := by rw [pow_succ']; ring
  -- Take `b := n / Δ + 1`: then `n - b * Δ = 0`, so `matrixWord F.act h = 0`!
  let b : ℕ := n / Δ + 1
  obtain ⟨h_zero, hrk0, hlen_zero⟩ := hiter b
  have hbΔ : n ≤ b * Δ := by
    dsimp only [b]
    have := Nat.lt_mul_div_succ n hΔ1
    linarith
  have hrk_eq0 : (matrixWord F.act h_zero).rank = 0 := by omega
  have hmat0 : matrixWord F.act h_zero = 0 := by
    have hbot : LinearMap.range (matrixWord F.act h_zero).mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin _).trans hrk_eq0)
    ext i j
    have hmem : (matrixWord F.act h_zero) *ᵥ Pi.single j (1 : ℂ) ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) :=
      hbot ▸ ⟨Pi.single j 1, rfl⟩
    rw [Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single] using congrFun hmem i
  have hshort_le : shortestZeroLen F.act ≤ (2 * fac) ^ b * D :=
    (shortestZeroLen_le_of_eq_zero hmat0).trans hlen_zero
  -- Now bound `log (1 + (2 * fac)^b * D) ≤ 10^12 * n^(2/3) * (logDim n)^(4/3)`!
  -- First note `logDim n ≤ n`, so `u := (n / logDim n)^(1/3) ≥ 1`!
  have hL_le_n : logDim n ≤ (n : ℝ) := by
    unfold logDim
    rw [Real.log_mul (by norm_num) hn_pos.ne']
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    linarith
  let u : ℝ := ((n : ℝ) / logDim n) ^ ((1 : ℝ) / 3)
  have hu_ge1 : (1 : ℝ) ≤ u := by
    dsimp only [u]
    exact Real.one_le_rpow ((one_le_div hL_pos).mpr hL_le_n) (by norm_num)
  have hu_pos : 0 < u := by linarith
  have hu_le_Δ : u ≤ (Δ : ℝ) := by
    dsimp only [Δ]
    calc u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
      _ ≤ ((max 1 (Nat.ceil u) : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil u)
  have hΔ_le_2u : (Δ : ℝ) ≤ 2 * u := by
    dsimp only [Δ]
    have hceil : (Nat.ceil u : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu_pos.le).le
    have hmax : ((max 1 (Nat.ceil u) : ℕ) : ℝ) = max (1 : ℝ) (Nat.ceil u : ℝ) := by
      rcases le_total 1 (Nat.ceil u) with h | h
      · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
      · rw [max_eq_left h, max_eq_left (by exact_mod_cast h), Nat.cast_one]
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  -- `u^3 = n / L`, `u^2 * L^2 = n^(2/3) * L^(4/3)`, `n / u = n^(2/3) * L^(1/3)`!
  have hu_sq_L2 : u ^ 2 * (logDim n) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3) := by
    dsimp only [u]
    rw [Real.div_rpow hn_pos.le hL_pos.le, div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hL_pos.le]
    have hL2 : (logDim n) ^ (2 : ℕ) = (logDim n) ^ ((2 : ℝ)) := (Real.rpow_natCast _ 2).symm
    rw [hL2, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hL_pos]
    norm_num
  have hn_div_u : (n : ℝ) / u = (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((1 : ℝ) / 3) := by
    calc (n : ℝ) / u
      _ = (n : ℝ) ^ (1 : ℝ) / ((n : ℝ) ^ ((1 : ℝ) / 3) / (logDim n) ^ ((1 : ℝ) / 3)) := by
          dsimp only [u]; rw [Real.rpow_one, Real.div_rpow hn_pos.le hL_pos.le]
      _ = ((n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) * (logDim n) ^ ((1 : ℝ) / 3) := by
          rw [div_div_eq_mul_div, mul_div_right_comm]
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_sub hn_pos]; norm_num
  have htarget_ge : (1 / 4 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3) := by
    have hn23 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hL43 : (1 / 4 : ℝ) ≤ (logDim n) ^ ((4 : ℝ) / 3) := by
      have h1 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
      have h2 : (1 / 2 : ℝ) ^ (2 : ℕ) = (1 / 2 : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      have h3 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have h4 : (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (logDim n) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hL_ge (by norm_num)
      linarith
    nlinarith
  -- Bound `Δ ≤ 4 * n`, hence `log (2 + Δ) ≤ 3 * logDim n` and `log (2 * fac) ≤ 6 * logDim n`!
  have hΔ_le_4n : (Δ : ℝ) ≤ 4 * (n : ℝ) := by
    have hu_le_2n : u ≤ 2 * (n : ℝ) := by
      have hdiv : (n : ℝ) / logDim n ≤ 2 * (n : ℝ) := by
        rw [div_le_iff₀ hL_pos]; nlinarith
      have h2n_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      calc u ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        _ ≤ (2 * (n : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2n_ge1 (by norm_num)
        _ = 2 * (n : ℝ) := Real.rpow_one _
    linarith
  have hlog2Δ : Real.log (2 + (Δ : ℝ)) ≤ 3 * logDim n := by
    have hle : 2 + (Δ : ℝ) ≤ (2 * (n : ℝ)) ^ 3 := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1
    unfold logDim; norm_num at h1; exact h1
  have hlog_2fac : Real.log ((2 * fac : ℕ) : ℝ) ≤ 6 * logDim n := by
    have hfac_le : ((2 * fac : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 6 := by
      have h2fac : ((2 * fac : ℕ) : ℝ) = 2 * (1 + (Δ : ℝ) * ((Δ : ℝ) + 2)) := by
        dsimp only [fac]; push_cast; ring
      rw [h2fac]
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h32 : 2 * (1 + (Δ : ℝ) * ((Δ : ℝ) + 2)) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
      have h64 : 64 * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ)) ^ 6 := by
        have h1 : (2 * (n : ℝ)) ^ 6 = 64 * (n : ℝ) ^ 6 := by ring
        rw [h1]
        have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1_r (by norm_num)
        linarith
      linarith
    have h1 := Real.log_le_log (by positivity) hfac_le
    rw [Real.log_pow] at h1
    have h6 : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6] at h1
    exact h1
  -- Bound `b * log(2 * fac)` and `log D`!
  have hb_le : (b : ℝ) ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((1 : ℝ) / 3) := by
    have hdiv : ((n / Δ : ℕ) : ℝ) ≤ (n : ℝ) / (Δ : ℝ) := Nat.cast_div_le
    have h1 : (b : ℝ) ≤ (n : ℝ) / (Δ : ℝ) + 1 := by dsimp only [b]; push_cast; linarith
    have h2 : (n : ℝ) / (Δ : ℝ) ≤ (n : ℝ) / u := div_le_div_of_nonneg_left hn_pos.le hu_pos hu_le_Δ
    have h3 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((1 : ℝ) / 3) := by
      have hn23 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      have hL13 : (1 / 2 : ℝ) ≤ (logDim n) ^ ((1 : ℝ) / 3) := by
        have ha : (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        have hb : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        have hc : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (logDim n) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by norm_num) hL_ge (by norm_num)
        linarith
      nlinarith
    rw [hn_div_u] at h2
    linarith
  have hE_le : (10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n ≤
      12 * (10 : ℝ) ^ 10 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) := by
    have hΔ2 : (Δ : ℝ) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
    have hlog2Δ_nn : 0 ≤ Real.log (2 + (Δ : ℝ)) := Real.log_nonneg (by linarith)
    calc (10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n
      _ ≤ (10 : ℝ) ^ 10 * (4 * u ^ 2) * (3 * logDim n) * logDim n := by
          gcongr
      _ = 12 * (10 : ℝ) ^ 10 * (u ^ 2 * (logDim n) ^ 2) := by ring
      _ = 12 * (10 : ℝ) ^ 10 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) := by rw [hu_sq_L2]
  have hlogD : Real.log (D : ℝ) ≤ 1 + 12 * (10 : ℝ) ^ 10 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) := by
    let E_arg := (10 : ℝ) ^ 10 * (Δ : ℝ) ^ 2 * Real.log (2 + (Δ : ℝ)) * logDim n
    have hE_nn : 0 ≤ E_arg := by
      have : 0 ≤ Real.log (2 + (Δ : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    have hD_le : (D : ℝ) ≤ 2 * Real.exp E_arg := by
      have h1 : (D : ℝ) ≤ Real.exp E_arg + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      have h2 : (1 : ℝ) ≤ Real.exp E_arg := Real.one_le_exp hE_nn
      linarith
    have h1 := Real.log_le_log (by exact_mod_cast hD_pos) hD_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith
  have h1_plus : 1 + (shortestZeroLen F.act : ℝ) ≤ 2 * ((2 * fac : ℕ) : ℝ) ^ b * (D : ℝ) := by
    have hcast : (shortestZeroLen F.act : ℝ) ≤ ((2 * fac : ℕ) : ℝ) ^ b * (D : ℝ) := by exact_mod_cast hshort_le
    have hge1 : (1 : ℝ) ≤ ((2 * fac : ℕ) : ℝ) ^ b * (D : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * fac : ℕ) : ℝ) ^ b := one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * fac by omega))
      have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    linarith
  have hlog_main := Real.log_le_log (by positivity) h1_plus
  rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (show 0 < D by omega)).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_main
  have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hbfac : (b : ℝ) * Real.log ((2 * fac : ℕ) : ℝ) ≤
      18 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) := by
    have hL13_L : (logDim n) ^ ((1 : ℝ) / 3) * logDim n = (logDim n) ^ ((4 : ℝ) / 3) := by
      calc (logDim n) ^ ((1 : ℝ) / 3) * logDim n
        _ = (logDim n) ^ ((1 : ℝ) / 3) * (logDim n) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (logDim n) ^ ((1 : ℝ) / 3 + 1) := (Real.rpow_add hL_pos _ _).symm
        _ = (logDim n) ^ ((4 : ℝ) / 3) := by norm_num
    have hlog_nn : 0 ≤ Real.log ((2 * fac : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * fac by omega))
    calc (b : ℝ) * Real.log ((2 * fac : ℕ) : ℝ)
      _ ≤ (3 * (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((1 : ℝ) / 3)) * (6 * logDim n) :=
          mul_le_mul hb_le hlog_2fac hlog_nn (by positivity)
      _ = 18 * ((n : ℝ) ^ ((2 : ℝ) / 3) * ((logDim n) ^ ((1 : ℝ) / 3) * logDim n)) := by ring
      _ = 18 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) := by rw [hL13_L]
  calc Real.log (1 + (shortestZeroLen F.act : ℝ))
    _ ≤ Real.log 2 + (b : ℝ) * Real.log ((2 * fac : ℕ) : ℝ) + Real.log (D : ℝ) := hlog_main
    _ ≤ 1 + 18 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3)) +
        (1 + 12 * (10 : ℝ) ^ 10 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3))) := by linarith
    _ ≤ (10 : ℝ) ^ 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * (logDim n) ^ ((4 : ℝ) / 3) := by nlinarith

/-- **Appendix A Equation (2) (`eq:complex-bound`)**:
Every finite mortal complex matrix monoid `M : A → M_d(ℂ)` (`d ≥ 1`) has a zero word of length
`≤ exp(C * d^(2/3) * (log(2d))^(4/3))`. -/
theorem theorem_complex_mortal_trace_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type*}
      (M : A → Matrix (Fin d) (Fin d) ℂ),
      IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤
        C * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3) := by
  obtain ⟨C_irred, hC_pos, hirred⟩ := theorem_complex_irred_trace_volume
  refine ⟨C_irred + 8, by linarith, ?_⟩
  intro d hd A M hm
  obtain ⟨factors, hsum, hlen, hprod0⟩ := exists_complex_composition_factors hd M hm
  -- For each composition factor `i : Fin factors.length`, pick a shortest zero word `w i`!
  have hex_w : ∀ i : Fin factors.length, ∃ w : List A,
      w.length = shortestZeroLen (factors.get i).act ∧ matrixWord (factors.get i).act w = 0 := by
    intro i
    obtain ⟨w₀, hw₀⟩ := (factors.get i).mortal.2
    exact Nat.sInf_mem (s := {k : ℕ | ∃ w : List A, w.length = k ∧ matrixWord (factors.get i).act w = 0})
      ⟨w₀.length, w₀, rfl, hw₀⟩
  choose wf hwf_len hwf_zero using hex_w
  let ws : List (List A) := List.ofFn wf
  have hws_len : ws.length = factors.length := List.length_ofFn
  have hkill : matrixWord M ws.flatten = 0 := by
    refine hprod0 ws hws_len fun i => ?_
    have hget : ws.get (Fin.cast hws_len.symm i) = wf i := by simp [ws]
    rw [hget]; exact hwf_zero i
  have hshort_le : shortestZeroLen M ≤ ws.flatten.length := shortestZeroLen_le_of_eq_zero hkill
  have hflat_len : ws.flatten.length = ∑ i : Fin factors.length, shortestZeroLen (factors.get i).act := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => hwf_len i
  -- Each factor has `f_i.n ≤ d`, so `1 + shortestZeroLen (f_i.act) ≤ exp(C_irred * d^(2/3) * (logDim d)^(4/3))`!
  have hfi_le : ∀ i : Fin factors.length, (factors.get i).n ≤ d := by
    intro i
    rw [← hsum]
    have hmem : (factors.get i).n ∈ factors.map (fun f => f.n) :=
      List.mem_map.mpr ⟨factors.get i, List.get_mem factors i, rfl⟩
    exact List.le_sum_of_mem hmem
  have hwf_exp : ∀ i : Fin factors.length,
      1 + (shortestZeroLen (factors.get i).act : ℝ) ≤
        Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) := by
    intro i
    have h1 := hirred (factors.get i)
    have hni_le : ((factors.get i).n : ℝ) ≤ (d : ℝ) := by exact_mod_cast hfi_le i
    have hni_rpow : ((factors.get i).n : ℝ) ^ ((2 : ℝ) / 3) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hni_le (by norm_num)
    have hL_le : logDim (factors.get i).n ≤ logDim d := logDim_mono (factors.get i).hn (hfi_le i)
    have hL_rpow : (logDim (factors.get i).n) ^ ((4 : ℝ) / 3) ≤ (logDim d) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (logDim_pos (factors.get i).hn).le hL_le (by norm_num)
    have hL_nn : 0 ≤ (logDim (factors.get i).n) ^ ((4 : ℝ) / 3) :=
      Real.rpow_nonneg (logDim_pos (factors.get i).hn).le _
    have h2 : C_irred * ((factors.get i).n : ℝ) ^ ((2 : ℝ) / 3) * (logDim (factors.get i).n) ^ ((4 : ℝ) / 3) ≤
        C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hni_rpow hC_pos.le) hL_rpow hL_nn (by positivity)
    calc 1 + (shortestZeroLen (factors.get i).act : ℝ)
      _ = Real.exp (Real.log (1 + (shortestZeroLen (factors.get i).act : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) :=
          Real.exp_le_exp.mpr (h1.trans h2)
  have hfl_pos : 1 ≤ factors.length := by
    by_contra h0; push Not at h0
    have hnil : factors = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hsum; simp at hsum; omega
  have hsum_le : 1 + (shortestZeroLen M : ℝ) ≤
      (d : ℝ) * Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) := by
    have hcast : (shortestZeroLen M : ℝ) ≤ ∑ i : Fin factors.length, (shortestZeroLen (factors.get i).act : ℝ) := by
      rw [← Nat.cast_sum, ← hflat_len]; exact_mod_cast hshort_le
    have hfl1 : (1 : ℝ) ≤ (factors.length : ℝ) := by exact_mod_cast hfl_pos
    have hfld : (factors.length : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlen
    calc 1 + (shortestZeroLen M : ℝ)
      _ ≤ (factors.length : ℝ) + ∑ i : Fin factors.length, (shortestZeroLen (factors.get i).act : ℝ) := by linarith
      _ = ∑ i : Fin factors.length, (1 + (shortestZeroLen (factors.get i).act : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _i : Fin factors.length, Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) :=
          Finset.sum_le_sum fun i _ => hwf_exp i
      _ = (factors.length : ℝ) * Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * Real.exp (C_irred * (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hfld (Real.exp_pos _).le
  have hlog_main := Real.log_le_log (by positivity) hsum_le
  rw [Real.log_mul (Nat.cast_pos.mpr (show 0 < d by omega)).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_main
  have hlogd_le : Real.log (d : ℝ) ≤ 8 * ((d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((4 : ℝ) / 3)) := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : Real.log (d : ℝ) ≤ logDim d :=
      Real.log_le_log (by exact_mod_cast hd) (by linarith)
    have hL_ge : (1 / 2 : ℝ) ≤ logDim d := by
      unfold logDim
      have h2 : (2 : ℝ) ≤ 2 * (d : ℝ) := by linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
      exact hlog2.trans (Real.log_le_log (by norm_num) h2)
    have hL13 : (1 / 2 : ℝ) ≤ (logDim d) ^ ((1 : ℝ) / 3) := by
      have ha : (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      have hb : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      have hc : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (logDim d) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by norm_num) hL_ge (by norm_num)
      linarith
    have hL_split : (logDim d) ^ ((4 : ℝ) / 3) = (logDim d) ^ ((1 : ℝ) / 3) * logDim d := by
      calc (logDim d) ^ ((4 : ℝ) / 3)
        _ = (logDim d) ^ ((1 : ℝ) / 3 + 1) := by norm_num
        _ = (logDim d) ^ ((1 : ℝ) / 3) * (logDim d) ^ (1 : ℝ) := Real.rpow_add (logDim_pos hd) _ _
        _ = (logDim d) ^ ((1 : ℝ) / 3) * logDim d := by rw [Real.rpow_one]
    have hd23 : (1 : ℝ) ≤ (d : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
    have hL_pos : 0 < logDim d := logDim_pos hd
    rw [hL_split]
    have hmul1 : (1 / 2 : ℝ) * logDim d ≤ (logDim d) ^ ((1 : ℝ) / 3) * logDim d := by nlinarith
    have hmul2 : (1 / 2 : ℝ) * logDim d ≤ (d : ℝ) ^ ((2 : ℝ) / 3) * ((logDim d) ^ ((1 : ℝ) / 3) * logDim d) := by nlinarith
    linarith
  linarith

end ShorterSubexpMortality

module

public import RealCorankOneMonoids.TreeAndClassification
public import Mathlib.LinearAlgebra.Trace

@[expose] public section


/-!
# Section 4 Reducible Actions, Theorem 1 Part 1, and Concrete Examples

This module formalizes the reducible composition-series analysis (Section 4, p. 6),
**Theorem 1 Part 1** (Section 2, p. 1), and the concrete manuscript examples (Sections 4–5):
- **Composition series** (`exists_composition_series`): every finite-dimensional space `V`
  admits a finite `G`-invariant flag `⊥ = U₀ < U₁ < ... < U_m = ⊤` with irreducible quotients
  `U_{i+1} ⧸ U_i` (trivial when `V` is trivial, else `m ≥ 1`).
- **Active factor & trace lemma** (`corankOne_active_unique_factor`): on a composition series,
  each rank-one idempotent `1 - P` is active (`≠ 0`) on a unique composition factor and induces
  `0` on all others (since diagonal restrictions are idempotents whose ranks equal traces and
  sum to `1`). At a split with invariant subspace `U`, letters active above `U` fix `U` pointwise.
- **Reducible optimal word length** (`reducible_optimal_word_length`): factor words using
  their active letters concatenated in application order from top factor to bottom realize
  `d - minRank G` as total length, and every word has rank at least the sum of factor minima.
- **Prefix idempotence & Theorem 1 Part 1** (`prefix_idempotent_of_rank_drop`,
  `theorem_1_part_1_optimal_length_and_idempotents`):
  A shortest supplied word attaining `s = minRank G` has length `d - s`, and for every
  `s ≤ t ≤ d`, there exists a supplied word `w` of length `d - t` such that `evalWord w` is an
  idempotent of rank `t` (and no shorter word has rank `≤ t`).
- **Manuscript examples**:
  - `example_cyclic_A2`: Section 4 Fig. 1 cyclic transfers `1 → 2, 2 → 3, 3 → 1` in `ModelA 2`
    with optimal word `[1 → 2, 2 → 3]` of length `2` reaching rank `0`.
  - `example_reducible_B2`: Section 4 p. 6 reducible example in `ModelB2 2` (`e₂ ↦ -e₁`, `e₁ ↦ 0`),
    shortest zero word of length `2`.
  - `counterexample_3d_reducible_infinite`: Section 5 p. 7 3D reducible counterexample
    `P = diag(1, 0, 1)`, `Q = I - (e₁ + e₂)(e₂* + e₃*)`, where composition-factor actions are
    finite yet `(P Q P)^n e₃ = e₃ - n e₁`, so the generated monoid is infinite!
-/

set_option autoImplicit false

namespace RealCorankOneMonoids

section QuotientAndRestriction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Induced endomorphism on a quotient `V ⧸ U` for a `U`-invariant map `M : Module.End ℝ V`. -/
def quotientEnd (U : Submodule ℝ V) (M : Module.End ℝ V)
    (hU : ∀ x ∈ U, M x ∈ U) : Module.End ℝ (V ⧸ U) :=
  U.mapQ U M (fun x hx => hU x hx)

@[simp]
lemma quotientEnd_mk (U : Submodule ℝ V) (M : Module.End ℝ V) (hU : ∀ x ∈ U, M x ∈ U) (x : V) :
    quotientEnd U M hU (Submodule.Quotient.mk x) = Submodule.Quotient.mk (M x) := rfl

lemma quotientEnd_one (U : Submodule ℝ V) (hU : ∀ x ∈ U, (1 : Module.End ℝ V) x ∈ U) :
    quotientEnd U 1 hU = 1 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x => rfl

lemma quotientEnd_mul (U : Submodule ℝ V) (A B : Module.End ℝ V)
    (hA : ∀ x ∈ U, A x ∈ U) (hB : ∀ x ∈ U, B x ∈ U)
    (hAB : ∀ x ∈ U, (A * B) x ∈ U := fun x hx => hA _ (hB x hx)) :
    quotientEnd U (A * B) hAB = quotientEnd U A hA * quotientEnd U B hB := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ x => rfl

lemma quotientEnd_evalWord (U : Submodule ℝ V) (w : List (Module.End ℝ V))
    (hw : ∀ P ∈ w, ∀ x ∈ U, P x ∈ U)
    (hwe : ∀ x ∈ U, evalWord w x ∈ U) :
    quotientEnd U (evalWord w) hwe =
      evalWord (w.attach.map fun ⟨P, hP⟩ => quotientEnd U P (hw P hP)) := by
  induction w with
  | nil =>
    simp [quotientEnd_one]
  | cons P w ih =>
    have hP : ∀ x ∈ U, P x ∈ U := hw P List.mem_cons_self
    have hw' : ∀ Q ∈ w, ∀ x ∈ U, Q x ∈ U := fun Q hQ => hw Q (List.mem_cons_of_mem P hQ)
    have hwe' : ∀ x ∈ U, evalWord w x ∈ U := by
      clear ih hwe hw hP P
      induction w with
      | nil => intro x hx; simpa using hx
      | cons Q w' ihw =>
        intro x hx
        simp only [evalWord_cons, Module.End.mul_apply]
        exact ihw (fun R hR => hw' R (List.mem_cons_of_mem Q hR)) _
          (hw' Q List.mem_cons_self x hx)
    have hmul : quotientEnd U (evalWord (P :: w)) hwe =
        quotientEnd U (evalWord w) hwe' * quotientEnd U P hP :=
      quotientEnd_mul U (evalWord w) P hwe' hP hwe
    rw [hmul, ih hw' hwe']
    have hmap : ((P :: w).attach.map fun ⟨Q, hQ⟩ => quotientEnd U Q (hw Q hQ)) =
        quotientEnd U P hP :: (w.attach.map fun ⟨Q, hQ⟩ => quotientEnd U Q (hw' Q hQ)) := by
      simp [List.attach_cons, List.map_map, Function.comp_def]
    rw [hmap, evalWord_cons]

/-- Subquotient action on `W ⧸ (U.comap W.subtype)` when `U ≤ W` are `M`-invariant subspaces. -/
def subquotientEnd {U W : Submodule ℝ V} (_hUW : U ≤ W) (M : Module.End ℝ V)
    (hU : ∀ x ∈ U, M x ∈ U) (hW : ∀ x ∈ W, M x ∈ W) :
    Module.End ℝ (W ⧸ U.comap W.subtype) :=
  quotientEnd (U.comap W.subtype) (M.restrict hW) (fun x hx => hU x.1 hx)

@[simp]
lemma subquotientEnd_mk {U W : Submodule ℝ V} (hUW : U ≤ W) (M : Module.End ℝ V)
    (hU : ∀ x ∈ U, M x ∈ U) (hW : ∀ x ∈ W, M x ∈ W) (x : W) :
    subquotientEnd hUW M hU hW (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((M.restrict hW) x) := rfl

end QuotientAndRestriction

section CompositionSeries

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A finite `G`-composition series on `V`: a strictly increasing chain of `G`-invariant
subspaces `flag 0 = ⊥ < flag 1 < ... < flag len = ⊤` whose consecutive subquotients
`flag (i + 1) ⧸ (flag i).comap (flag (i + 1)).subtype` have irreducible `G`-action. -/
structure GCompositionSeries (G : Set (Module.End ℝ V)) where
  len : ℕ
  flag : Fin (len + 1) → Submodule ℝ V
  bot_eq : flag 0 = ⊥
  top_eq : flag (Fin.last len) = ⊤
  strictMono : StrictMono flag
  inv : ∀ i : Fin (len + 1), ∀ P ∈ G, ∀ x ∈ flag i, P x ∈ flag i
  factor_irred : ∀ i : Fin len,
    let U := flag i.castSucc
    let W := flag i.succ
    let factorAct : Set (Module.End ℝ (W ⧸ U.comap W.subtype)) :=
      {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G),
        Q = subquotientEnd (strictMono (Fin.castSucc_lt_succ (i := i))).le P
          (inv i.castSucc P hP) (inv i.succ P hP)}
    IsIrreducibleAct factorAct

private lemma exists_composition_series_aux :
    ∀ n : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ (G : Set (Module.End ℝ V)), Nonempty (GCompositionSeries G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim G
    by_cases hnt : Nontrivial V
    swap
    · have htop : (⊥ : Submodule ℝ V) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        rw [Submodule.mem_bot]
        exact @Subsingleton.elim V (not_nontrivial_iff_subsingleton.mp hnt) x 0
      refine ⟨⟨0, fun _ => ⊥, rfl, htop, fun i j hij => absurd hij (by omega), ?_, ?_⟩⟩
      · intro i P hP x hx
        rw [Submodule.mem_bot] at hx ⊢
        rw [hx, map_zero]
      · intro i
        exact Fin.elim0 i
    · by_cases hirr : IsIrreducibleAct G
      · let flag2 : Fin 2 → Submodule ℝ V := fun k => if k = 0 then ⊥ else ⊤
        have hlt : (⊥ : Submodule ℝ V) < ⊤ := bot_lt_top
        refine ⟨⟨1, flag2, rfl, rfl, ?_, ?_, ?_⟩⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [flag2]
        · intro i P hP x hx
          fin_cases i
          · change x ∈ (⊥ : Submodule ℝ V) at hx
            change P x ∈ (⊥ : Submodule ℝ V)
            rw [Submodule.mem_bot] at hx ⊢
            rw [hx, map_zero]
          · trivial
        · intro i
          fin_cases i
          dsimp only
          let e : ((⊤ : Submodule ℝ V) ⧸ (⊥ : Submodule ℝ V).comap (⊤ : Submodule ℝ V).subtype) ≃ₗ[ℝ] V :=
            (Submodule.quotEquivOfEqBot _ (by ext x; simp)).trans Submodule.topEquiv
          have he_apply : ∀ x : V, e (Submodule.Quotient.mk ⟨x, trivial⟩) = x := fun _ => rfl
          have hnt_q : Nontrivial (↥(flag2 (Fin.succ 0)) ⧸
              Submodule.comap (flag2 (Fin.succ 0)).subtype (flag2 (Fin.castSucc 0))) :=
            @Equiv.nontrivial _ _ e.toEquiv hirr.1
          refine ⟨hnt_q, fun K hKinv => ?_⟩
          let K' : Submodule ℝ V := K.map e.toLinearMap
          have hK_inv_V : ∀ P ∈ G, Submodule.map P K' ≤ K' := by
            intro P hP
            rw [Submodule.map_le_iff_le_comap]
            rintro _ ⟨q, hq, rfl⟩
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              change P (e (Submodule.Quotient.mk x)) ∈ K'
              rw [he_apply]
              have hq1 : subquotientEnd (bot_le : (⊥ : Submodule ℝ V) ≤ ⊤) P
                  (fun y hy => by rw [Submodule.mem_bot] at hy; simp [hy])
                  (fun _ _ => trivial) (Submodule.Quotient.mk x) ∈ K :=
                hKinv _ ⟨P, hP, rfl⟩ (Submodule.mem_map_of_mem hq)
              have hq2 : e (subquotientEnd (bot_le : (⊥ : Submodule ℝ V) ≤ ⊤) P
                  (fun y hy => by rw [Submodule.mem_bot] at hy; simp [hy])
                  (fun _ _ => trivial) (Submodule.Quotient.mk x)) ∈ K' :=
                ⟨_, hq1, rfl⟩
              have heq : e (subquotientEnd (bot_le : (⊥ : Submodule ℝ V) ≤ ⊤) P
                  (fun y hy => by rw [Submodule.mem_bot] at hy; simp [hy])
                  (fun _ _ => trivial) (Submodule.Quotient.mk x)) = P x.1 := rfl
              rwa [heq] at hq2
          rcases hirr.2 K' hK_inv_V with hbot | htop
          · left
            rw [eq_bot_iff]
            intro q hq
            have h0 : e q ∈ K' := ⟨q, hq, rfl⟩
            rw [hbot, Submodule.mem_bot] at h0
            have hzero : q = 0 := e.injective (h0.trans (map_zero e).symm)
            rw [hzero]
            exact Submodule.zero_mem _
          · right
            rw [eq_top_iff]
            intro q _
            have h0 : e q ∈ K' := by rw [htop]; exact Submodule.mem_top
            rcases h0 with ⟨q', hq', hqq'⟩
            rwa [← e.injective hqq']
      · have hex : ∃ U : Submodule ℝ V,
            (∀ P ∈ G, ∀ x ∈ U, P x ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
          unfold IsIrreducibleAct at hirr
          push Not at hirr
          rcases hirr hnt with ⟨U, hUinv, hUbot, hUtop⟩
          exact ⟨U, fun P hP x hx => hUinv P hP (Submodule.mem_map_of_mem hx), hUbot, hUtop⟩
        obtain ⟨U, hUinv, hUbot, hUtop⟩ := hex
        have hU_dim_pos : 0 < Module.finrank ℝ U := by
          rw [Module.finrank_pos_iff]
          exact Submodule.nontrivial_iff_ne_bot.mpr hUbot
        have hQ_dim_pos : 0 < Module.finrank ℝ (V ⧸ U) := by
          rw [Module.finrank_pos_iff]
          exact Submodule.Quotient.nontrivial_iff.mpr hUtop
        have hrn := U.finrank_quotient_add_finrank
        have hU_lt : Module.finrank ℝ U < n := by omega
        have hQ_lt : Module.finrank ℝ (V ⧸ U) < n := by omega
        let G_U : Set (Module.End ℝ U) :=
          {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G), Q = P.restrict (hUinv P hP)}
        let G_Q : Set (Module.End ℝ (V ⧸ U)) :=
          {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G), Q = quotientEnd U P (hUinv P hP)}
        obtain ⟨csU⟩ := ih (Module.finrank ℝ U) hU_lt U rfl G_U
        obtain ⟨csQ⟩ := ih (Module.finrank ℝ (V ⧸ U)) hQ_lt (V ⧸ U) rfl G_Q
        let liftFlag : Fin (csU.len + csQ.len + 1) → Submodule ℝ V := fun k =>
          if hk : k.1 ≤ csU.len then
            (csU.flag ⟨k.1, by omega⟩).map U.subtype
          else
            (csQ.flag ⟨k.1 - csU.len, by omega⟩).comap U.mkQ
        have hflag_U : ∀ j : Fin (csU.len + 1),
            liftFlag ⟨j.1, by omega⟩ = (csU.flag j).map U.subtype := by
          intro j
          simp only [liftFlag, dif_pos (Nat.lt_succ_iff.mp j.2)]
        have hflag_Q : ∀ j : Fin (csQ.len + 1),
            liftFlag ⟨csU.len + j.1, by omega⟩ = (csQ.flag j).comap U.mkQ := by
          intro j
          by_cases hj0 : j.1 = 0
          · have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq
            change liftFlag ⟨csU.len, by omega⟩ = (csQ.flag 0).comap U.mkQ
            rw [show liftFlag ⟨csU.len, by omega⟩ = (csU.flag (Fin.last csU.len)).map U.subtype from
              dif_pos le_rfl]
            rw [csU.top_eq, Submodule.map_top, Submodule.range_subtype, csQ.bot_eq,
              Submodule.comap_bot, Submodule.ker_mkQ]
          · have hgt : ¬ (csU.len + j.1 ≤ csU.len) := by omega
            simp only [liftFlag, dif_neg hgt]
            have hsub : csU.len + j.1 - csU.len = j.1 := by omega
            congr 2
            exact Fin.ext hsub
        have hstrict : StrictMono liftFlag := by
          intro a b hab
          by_cases ha : a.1 ≤ csU.len <;> by_cases hb : b.1 ≤ csU.len
          · rw [show liftFlag a = (csU.flag ⟨a.1, by omega⟩).map U.subtype from dif_pos ha,
                show liftFlag b = (csU.flag ⟨b.1, by omega⟩).map U.subtype from dif_pos hb]
            have hsub_lt : csU.flag ⟨a.1, by omega⟩ < csU.flag ⟨b.1, by omega⟩ :=
              csU.strictMono (show (⟨a.1, by omega⟩ : Fin (csU.len + 1)) < ⟨b.1, by omega⟩ from hab)
            exact (Submodule.map_strictMono_of_injective U.injective_subtype) hsub_lt
          · have hb_gt : csU.len < b.1 := Nat.lt_of_not_ge hb
            have hle_U : liftFlag a ≤ U := by
              rw [show liftFlag a = (csU.flag ⟨a.1, by omega⟩).map U.subtype from dif_pos ha]
              rintro _ ⟨y, _, rfl⟩
              exact y.2
            have hU_lt_b : U < liftFlag b := by
              rw [show liftFlag b = (csQ.flag ⟨b.1 - csU.len, by omega⟩).comap U.mkQ from dif_neg hb]
              have hq_lt : (csQ.flag 0) < csQ.flag ⟨b.1 - csU.len, by omega⟩ :=
                csQ.strictMono (Fin.mk_lt_mk.mpr (show (0 : ℕ) < b.1 - csU.len by omega))
              rw [csQ.bot_eq] at hq_lt
              have hcomap_lt : (⊥ : Submodule ℝ (V ⧸ U)).comap U.mkQ <
                  (csQ.flag ⟨b.1 - csU.len, by omega⟩).comap U.mkQ :=
                (Submodule.comap_strictMono_of_surjective U.mkQ_surjective) hq_lt
              rwa [Submodule.comap_bot, Submodule.ker_mkQ] at hcomap_lt
            exact lt_of_le_of_lt hle_U hU_lt_b
          · omega
          · rw [show liftFlag a = (csQ.flag ⟨a.1 - csU.len, by omega⟩).comap U.mkQ from dif_neg ha,
                show liftFlag b = (csQ.flag ⟨b.1 - csU.len, by omega⟩).comap U.mkQ from dif_neg hb]
            have hq_lt : csQ.flag ⟨a.1 - csU.len, by omega⟩ < csQ.flag ⟨b.1 - csU.len, by omega⟩ :=
              csQ.strictMono (Fin.mk_lt_mk.mpr (by omega))
            exact (Submodule.comap_strictMono_of_surjective U.mkQ_surjective) hq_lt
        have hbot_eq : liftFlag 0 = ⊥ := by
          have h0 := hflag_U 0
          rw [csU.bot_eq, Submodule.map_bot] at h0
          exact h0
        have htop_eq : liftFlag (Fin.last (csU.len + csQ.len)) = ⊤ := by
          have hlast := hflag_Q (Fin.last csQ.len)
          rw [csQ.top_eq, Submodule.comap_top] at hlast
          exact hlast
        have hinv : ∀ i : Fin (csU.len + csQ.len + 1), ∀ P ∈ G, ∀ x ∈ liftFlag i, P x ∈ liftFlag i := by
          intro i P hP x hx
          by_cases hi : i.1 ≤ csU.len
          · rw [show liftFlag i = (csU.flag ⟨i.1, by omega⟩).map U.subtype from dif_pos hi] at hx ⊢
            rcases hx with ⟨y, hy, rfl⟩
            refine ⟨P.restrict (hUinv P hP) y, csU.inv ⟨i.1, by omega⟩ _ ⟨P, hP, rfl⟩ y hy, rfl⟩
          · rw [show liftFlag i = (csQ.flag ⟨i.1 - csU.len, by omega⟩).comap U.mkQ from dif_neg hi] at hx ⊢
            rw [Submodule.mem_comap, Submodule.mkQ_apply] at hx ⊢
            have hq := csQ.inv ⟨i.1 - csU.len, by omega⟩ (quotientEnd U P (hUinv P hP))
              ⟨P, hP, rfl⟩ (Submodule.Quotient.mk x) hx
            simpa [quotientEnd_mk] using hq
        have hirred_factors : ∀ i : Fin (csU.len + csQ.len),
            let U' := liftFlag i.castSucc
            let W' := liftFlag i.succ
            let factorAct : Set (Module.End ℝ (W' ⧸ U'.comap W'.subtype)) :=
              {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G),
                Q = subquotientEnd (hstrict (Fin.castSucc_lt_succ (i := i))).le P
                  (hinv i.castSucc P hP) (hinv i.succ P hP)}
            IsIrreducibleAct factorAct := by
          intro i
          dsimp only
          by_cases hi : i.1 < csU.len
          · let iU : Fin csU.len := ⟨i.1, hi⟩
            let AU := csU.flag iU.castSucc
            let BU := csU.flag iU.succ
            have hAU_eq : liftFlag i.castSucc = AU.map U.subtype := hflag_U iU.castSucc
            have hBU_eq : liftFlag i.succ = BU.map U.subtype := hflag_U iU.succ
            have hBU_le_U : liftFlag i.succ ≤ U := by
              rw [hBU_eq]
              rintro _ ⟨y, _, rfl⟩
              exact y.2
            let eB : BU ≃ₗ[ℝ] (liftFlag i.succ) :=
              { toFun := fun x => ⟨x.1.1, by rw [hBU_eq]; exact ⟨x.1, x.2, rfl⟩⟩
                invFun := fun x => ⟨⟨x.1, hBU_le_U x.2⟩, by
                  have hx' : x.1 ∈ BU.map U.subtype := by
                    have h1 := x.2
                    rwa [← hBU_eq]
                  rcases hx' with ⟨y, hy, hyx⟩
                  have hy_eq : y = ⟨x.1, hBU_le_U x.2⟩ := Subtype.ext hyx
                  exact hy_eq ▸ hy⟩
                left_inv := fun _ => by ext; rfl
                right_inv := fun _ => by ext; rfl
                map_add' := fun _ _ => by ext; rfl
                map_smul' := fun _ _ => by ext; rfl }
            have he_map : (AU.comap BU.subtype).map (eB : BU →ₗ[ℝ] (liftFlag i.succ)) =
                (liftFlag i.castSucc).comap (liftFlag i.succ).subtype := by
              ext x
              simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eB]
              constructor
              · rintro ⟨y, hy, hyx⟩
                have hval : y.1.1 = x.1 := congrArg Subtype.val hyx
                rw [← hval, hAU_eq]
                exact ⟨y.1, hy, rfl⟩
              · intro hx
                have hx' : x.1 ∈ liftFlag i.castSucc := hx
                rw [hAU_eq] at hx'
                rcases hx' with ⟨y, hy, hyx⟩
                have hyB : y ∈ BU := (csU.strictMono (Fin.castSucc_lt_succ (i := iU))).le hy
                refine ⟨⟨y, hyB⟩, hy, ?_⟩
                ext1
                exact hyx
            let eQ : (BU ⧸ AU.comap BU.subtype) ≃ₗ[ℝ]
                ((liftFlag i.succ) ⧸ (liftFlag i.castSucc).comap (liftFlag i.succ).subtype) :=
              Submodule.Quotient.equiv _ _ eB he_map
            have hirrU := csU.factor_irred iU
            dsimp only at hirrU
            have hnt_U : Nontrivial ((liftFlag i.succ) ⧸ (liftFlag i.castSucc).comap (liftFlag i.succ).subtype) :=
              @Equiv.nontrivial _ _ eQ.symm.toEquiv hirrU.1
            refine ⟨hnt_U, fun K hKinv => ?_⟩
            have hcomm : ∀ (P : Module.End ℝ V) (hPG : P ∈ G) (y : BU),
                eQ (subquotientEnd (csU.strictMono (Fin.castSucc_lt_succ (i := iU))).le
                  (P.restrict (hUinv P hPG)) (csU.inv iU.castSucc _ ⟨P, hPG, rfl⟩)
                  (csU.inv iU.succ _ ⟨P, hPG, rfl⟩) (Submodule.Quotient.mk y)) =
                subquotientEnd (hstrict (Fin.castSucc_lt_succ (i := i))).le P
                  (hinv i.castSucc P hPG) (hinv i.succ P hPG) (eQ (Submodule.Quotient.mk y)) := by
              intro P hPG y
              have heQ_mk : ∀ z : BU,
                  eQ (Submodule.Quotient.mk z) = Submodule.Quotient.mk (eB z) := fun _ => rfl
              rw [subquotientEnd_mk, heQ_mk, heQ_mk, subquotientEnd_mk]
              rfl
            let K' : Submodule ℝ (BU ⧸ AU.comap BU.subtype) := K.comap eQ.toLinearMap
            have hK_inv_U : ∀ Q ∈ ({Q | ∃ (P : Module.End ℝ U) (hP : P ∈ G_U),
                Q = subquotientEnd (csU.strictMono (Fin.castSucc_lt_succ (i := iU))).le P
                  (csU.inv iU.castSucc P hP) (csU.inv iU.succ P hP)} :
                Set (Module.End ℝ (BU ⧸ AU.comap BU.subtype))),
                Submodule.map Q K' ≤ K' := by
              rintro Q ⟨PU, ⟨P, hPG, rfl⟩, rfl⟩
              rw [Submodule.map_le_iff_le_comap]
              rintro q hq
              induction q using Submodule.Quotient.induction_on with
              | _ y =>
                change subquotientEnd (csU.strictMono (Fin.castSucc_lt_succ (i := iU))).le
                    (P.restrict (hUinv P hPG)) (csU.inv iU.castSucc _ ⟨P, hPG, rfl⟩)
                    (csU.inv iU.succ _ ⟨P, hPG, rfl⟩) (Submodule.Quotient.mk y) ∈ K'
                change eQ (subquotientEnd (csU.strictMono (Fin.castSucc_lt_succ (i := iU))).le
                    (P.restrict (hUinv P hPG)) (csU.inv iU.castSucc _ ⟨P, hPG, rfl⟩)
                    (csU.inv iU.succ _ ⟨P, hPG, rfl⟩) (Submodule.Quotient.mk y)) ∈ K
                rw [hcomm P hPG y]
                have hq' : eQ (Submodule.Quotient.mk y) ∈ K := hq
                exact hKinv _ ⟨P, hPG, rfl⟩ (Submodule.mem_map_of_mem hq')
            rcases hirrU.2 K' hK_inv_U with hbot | htop
            · left
              rw [eq_bot_iff]
              intro q hq
              obtain ⟨q', rfl⟩ := eQ.surjective q
              have hq' : q' ∈ K' := hq
              rw [hbot, Submodule.mem_bot] at hq'
              rw [hq', map_zero]
              exact Submodule.zero_mem _
            · right
              rw [eq_top_iff]
              intro q _
              obtain ⟨q', rfl⟩ := eQ.surjective q
              have hq' : q' ∈ K' := by rw [htop]; exact Submodule.mem_top
              exact hq'
          · have hi_ge : csU.len ≤ i.1 := Nat.le_of_not_lt hi
            let iQ : Fin csQ.len := ⟨i.1 - csU.len, by omega⟩
            let AQ := csQ.flag iQ.castSucc
            let BQ := csQ.flag iQ.succ
            have hAQ_eq : liftFlag i.castSucc = AQ.comap U.mkQ := by
              have h1 := hflag_Q iQ.castSucc
              have hidx : (⟨csU.len + iQ.castSucc.1, by omega⟩ : Fin (csU.len + csQ.len + 1)) = i.castSucc := by
                ext; dsimp [iQ]; omega
              rwa [hidx] at h1
            have hBQ_eq : liftFlag i.succ = BQ.comap U.mkQ := by
              have h1 := hflag_Q iQ.succ
              have hidx : (⟨csU.len + iQ.succ.1, by omega⟩ : Fin (csU.len + csQ.len + 1)) = i.succ := by
                ext; dsimp [iQ]; omega
              rwa [hidx] at h1
            let phi : (liftFlag i.succ) →ₗ[ℝ] BQ :=
              { toFun := fun x => ⟨U.mkQ x.1, by
                  have hx' : x.1 ∈ BQ.comap U.mkQ := by
                    have h1 := x.2
                    rwa [← hBQ_eq]
                  exact hx'⟩
                map_add' := fun _ _ => by ext; simp
                map_smul' := fun _ _ => by ext; simp }
            have hphi_surj : Function.Surjective phi := by
              rintro ⟨q, hq⟩
              induction q using Submodule.Quotient.induction_on with
              | _ x =>
                have hx : x ∈ liftFlag i.succ := by
                  rw [hBQ_eq]; exact hq
                exact ⟨⟨x, hx⟩, rfl⟩
            let psi : (liftFlag i.succ) →ₗ[ℝ] (BQ ⧸ AQ.comap BQ.subtype) :=
              (AQ.comap BQ.subtype).mkQ.comp phi
            have hpsi_surj : Function.Surjective psi :=
              (Submodule.mkQ_surjective _).comp hphi_surj
            have hpsi_ker : LinearMap.ker psi = (liftFlag i.castSucc).comap (liftFlag i.succ).subtype := by
              ext ⟨x, hx⟩
              simp only [psi, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype, phi,
                LinearMap.coe_mk, AddHom.coe_mk, hAQ_eq]
            let eQ : ((liftFlag i.succ) ⧸ (liftFlag i.castSucc).comap (liftFlag i.succ).subtype) ≃ₗ[ℝ]
                (BQ ⧸ AQ.comap BQ.subtype) :=
              (Submodule.quotEquivOfEq _ _ hpsi_ker.symm).trans (psi.quotKerEquivOfSurjective hpsi_surj)
            have hirrQ := csQ.factor_irred iQ
            dsimp only at hirrQ
            have hnt_Q : Nontrivial ((liftFlag i.succ) ⧸ (liftFlag i.castSucc).comap (liftFlag i.succ).subtype) :=
              @Equiv.nontrivial _ _ eQ.toEquiv hirrQ.1
            refine ⟨hnt_Q, fun K hKinv => ?_⟩
            have hcomm : ∀ (P : Module.End ℝ V) (hPG : P ∈ G) (x : liftFlag i.succ),
                eQ (subquotientEnd (hstrict (Fin.castSucc_lt_succ (i := i))).le P
                  (hinv i.castSucc P hPG) (hinv i.succ P hPG) (Submodule.Quotient.mk x)) =
                subquotientEnd (csQ.strictMono (Fin.castSucc_lt_succ (i := iQ))).le
                  (quotientEnd U P (hUinv P hPG))
                  (csQ.inv iQ.castSucc _ ⟨P, hPG, rfl⟩)
                  (csQ.inv iQ.succ _ ⟨P, hPG, rfl⟩) (eQ (Submodule.Quotient.mk x)) := by
              intro P hPG x
              have heQ_mk : ∀ y : liftFlag i.succ,
                  eQ (Submodule.Quotient.mk y) = Submodule.Quotient.mk (phi y) := by
                intro y
                simp only [eQ, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
                exact LinearMap.quotKerEquivOfSurjective_apply_mk psi hpsi_surj y
              rw [subquotientEnd_mk, heQ_mk, heQ_mk, subquotientEnd_mk]
              rfl
            let K' : Submodule ℝ (BQ ⧸ AQ.comap BQ.subtype) := K.map eQ.toLinearMap
            have hK_inv_Q : ∀ R ∈ ({Q | ∃ (P : Module.End ℝ (V ⧸ U)) (hP : P ∈ G_Q),
                Q = subquotientEnd (csQ.strictMono (Fin.castSucc_lt_succ (i := iQ))).le P
                  (csQ.inv iQ.castSucc P hP) (csQ.inv iQ.succ P hP)} :
                Set (Module.End ℝ (BQ ⧸ AQ.comap BQ.subtype))),
                Submodule.map R K' ≤ K' := by
              rintro R ⟨PQ, ⟨P, hPG, rfl⟩, rfl⟩
              rw [Submodule.map_le_iff_le_comap]
              rintro _ ⟨q, hq, rfl⟩
              induction q using Submodule.Quotient.induction_on with
              | _ x =>
                change (subquotientEnd (csQ.strictMono (Fin.castSucc_lt_succ (i := iQ))).le
                    (quotientEnd U P (hUinv P hPG))
                    (csQ.inv iQ.castSucc _ ⟨P, hPG, rfl⟩)
                    (csQ.inv iQ.succ _ ⟨P, hPG, rfl⟩) (eQ (Submodule.Quotient.mk x))) ∈ K'
                have hact := hKinv _ ⟨P, hPG, rfl⟩ (Submodule.mem_map_of_mem hq)
                have hmem : eQ (subquotientEnd (hstrict (Fin.castSucc_lt_succ (i := i))).le P
                    (hinv i.castSucc P hPG) (hinv i.succ P hPG) (Submodule.Quotient.mk x)) ∈ K' :=
                  ⟨_, hact, rfl⟩
                rwa [hcomm P hPG x] at hmem
            rcases hirrQ.2 K' hK_inv_Q with hbot | htop
            · left
              rw [eq_bot_iff]
              intro q hq
              have h0 : eQ q ∈ K' := ⟨q, hq, rfl⟩
              rw [hbot, Submodule.mem_bot] at h0
              have hzero : q = 0 := eQ.injective (h0.trans (map_zero eQ).symm)
              rw [hzero]
              exact Submodule.zero_mem _
            · right
              rw [eq_top_iff]
              intro q _
              have h0 : eQ q ∈ K' := by rw [htop]; exact Submodule.mem_top
              rcases h0 with ⟨q', hq', hqq'⟩
              rwa [← eQ.injective hqq']
        exact ⟨⟨csU.len + csQ.len, liftFlag, hbot_eq, htop_eq, hstrict, hinv, hirred_factors⟩⟩

theorem exists_composition_series (G : Set (Module.End ℝ V)) :
    Nonempty (GCompositionSeries G) :=
  exists_composition_series_aux (Module.finrank ℝ V) V rfl G

/-- **Trace / active-factor lemma** (Section 4, p. 6):
For a `G`-composition series and any corank-one projection `P ∈ G`, the rank-one idempotent
`1 - P` induces a nonzero map on a unique composition factor `i₀ : Fin cs.len` (where `P`
acts as a corank-one projection), and acts as `1` (identity) on every factor `i ≠ i₀`. -/
lemma corankOne_active_unique_factor {G : Set (Module.End ℝ V)} (cs : GCompositionSeries G)
    {P : Module.End ℝ V} (hP_mem : P ∈ G) (hP : IsCorankOneProj P) :
    ∃! i₀ : Fin cs.len,
      let hle := (cs.strictMono (Fin.castSucc_lt_succ (i := i₀))).le
      let Q := subquotientEnd hle P (cs.inv i₀.castSucc P hP_mem) (cs.inv i₀.succ P hP_mem)
      IsCorankOneProj Q ∧
      ∀ j : Fin cs.len, j ≠ i₀ →
        subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := j))).le P
          (cs.inv j.castSucc P hP_mem) (cs.inv j.succ P hP_mem) = 1 := by
  classical
  obtain ⟨u, f, hfu, _, hsub⟩ := exists_rankOneProj_of_corankOne hP
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hfu; exact zero_ne_one hfu
  have hP_apply : ∀ x : V, P x = x - f x • u := by
    intro x
    have h1 := LinearMap.congr_fun hsub x
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smulRight_apply] at h1
    rw [← h1]
    abel
  have hmem_top : u ∈ cs.flag (Fin.last cs.len) := by
    rw [cs.top_eq]; exact Submodule.mem_top
  have hnot_bot : u ∉ cs.flag 0 := by
    rw [cs.bot_eq, Submodule.mem_bot]; exact hu0
  have hex_step : ∃ i₀ : Fin cs.len, u ∉ cs.flag i₀.castSucc ∧ u ∈ cs.flag i₀.succ := by
    let S : Finset (Fin (cs.len + 1)) := Finset.univ.filter (fun k => u ∈ cs.flag k)
    have hSne : S.Nonempty := ⟨Fin.last cs.len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_top⟩⟩
    let k₀ := S.min' hSne
    have hk₀_mem : u ∈ cs.flag k₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hk₀_ne : k₀ ≠ 0 := fun h => hnot_bot (h ▸ hk₀_mem)
    have hk₀_pos : 0 < k₀.1 := Fin.pos_iff_ne_zero.mpr hk₀_ne
    let i₀ : Fin cs.len := ⟨k₀.1 - 1, by omega⟩
    have hi₀_succ : i₀.succ = k₀ := Fin.ext (by dsimp [i₀]; omega)
    have hi₀_cast_lt : i₀.castSucc < k₀ := by
      rw [← hi₀_succ]
      exact Fin.castSucc_lt_succ
    have hi₀_notin : u ∉ cs.flag i₀.castSucc := by
      intro hmem
      have hmin := S.min'_le i₀.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact absurd hmin (not_le.mpr hi₀_cast_lt)
    exact ⟨i₀, hi₀_notin, hi₀_succ ▸ hk₀_mem⟩
  obtain ⟨i₀, hi₀_notin, hi₀_mem⟩ := hex_step
  have hsubquot_eq_one : ∀ j : Fin cs.len,
      (u ∈ cs.flag j.castSucc ∨ (∀ x ∈ cs.flag j.succ, f x = 0)) →
      subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := j))).le P
        (cs.inv j.castSucc P hP_mem) (cs.inv j.succ P hP_mem) = 1 := by
    intro j hj
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [subquotientEnd_mk, Module.End.one_apply, Submodule.Quotient.eq]
      change (P x.1 - x.1) ∈ cs.flag j.castSucc
      have hdiff : P x.1 - x.1 = -(f x.1 • u) := by
        rw [hP_apply x.1]; abel
      rw [hdiff]
      rcases hj with hu_in | hf0
      · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hu_in)
      · rw [hf0 x.1 x.2, zero_smul, neg_zero]
        exact Submodule.zero_mem _
  have hf_zero_below : ∀ j : Fin cs.len, j < i₀ → ∀ x ∈ cs.flag j.succ, f x = 0 := by
    intro j hj x hx
    by_contra hne
    have hdiff : x - P x ∈ cs.flag j.succ :=
      Submodule.sub_mem _ hx (cs.inv j.succ P hP_mem x hx)
    have h1 : x - P x = f x • u := by rw [hP_apply x]; abel
    rw [h1] at hdiff
    have hu_in_j : u ∈ cs.flag j.succ := by
      simpa [hne] using Submodule.smul_mem _ (f x)⁻¹ hdiff
    have hj_le_i₀ : j.succ ≤ i₀.castSucc := by
      change j.1 + 1 ≤ i₀.1
      exact hj
    have hu_in_i₀ : u ∈ cs.flag i₀.castSucc := (cs.strictMono.monotone hj_le_i₀) hu_in_j
    exact hi₀_notin hu_in_i₀
  have hu_in_above : ∀ j : Fin cs.len, i₀ < j → u ∈ cs.flag j.castSucc := by
    intro j hj
    have hi₀_le_j : i₀.succ ≤ j.castSucc := by
      change i₀.1 + 1 ≤ j.1
      exact hj
    exact (cs.strictMono.monotone hi₀_le_j) hi₀_mem
  have hother_one : ∀ j : Fin cs.len, j ≠ i₀ →
      subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := j))).le P
        (cs.inv j.castSucc P hP_mem) (cs.inv j.succ P hP_mem) = 1 := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact hsubquot_eq_one j (Or.inr (hf_zero_below j hlt))
    · exact hsubquot_eq_one j (Or.inl (hu_in_above j hgt))
  have hi₀_proj : IsCorankOneProj
      (subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := i₀))).le P
        (cs.inv i₀.castSucc P hP_mem) (cs.inv i₀.succ P hP_mem)) := by
    set Q := subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := i₀))).le P
      (cs.inv i₀.castSucc P hP_mem) (cs.inv i₀.succ P hP_mem)
    let U := cs.flag i₀.castSucc
    let W := cs.flag i₀.succ
    let uW : W := ⟨u, hi₀_mem⟩
    let uq : W ⧸ U.comap W.subtype := Submodule.Quotient.mk uW
    let fW : Module.Dual ℝ W := f.comp W.subtype
    have hU_le_ker_fW : U.comap W.subtype ≤ LinearMap.ker fW := by
      intro y hy
      rw [LinearMap.mem_ker]
      change f y.1 = 0
      by_contra hne
      have hdiff : y.1 - P y.1 ∈ U :=
        Submodule.sub_mem _ hy (cs.inv i₀.castSucc P hP_mem y.1 hy)
      have h1 : y.1 - P y.1 = f y.1 • u := by rw [hP_apply y.1]; abel
      rw [h1] at hdiff
      exact hi₀_notin (by simpa [hne] using Submodule.smul_mem _ (f y.1)⁻¹ hdiff)
    let fq : Module.Dual ℝ (W ⧸ U.comap W.subtype) :=
      (U.comap W.subtype).liftQ fW hU_le_ker_fW
    have hfq_uq : fq uq = 1 := by
      change f u = 1
      exact hfu
    have hfq_ne : fq uq ≠ 0 := by rw [hfq_uq]; exact one_ne_zero
    have hQ_eq : Q = rankOneProj uq fq hfq_ne := by
      apply LinearMap.ext
      intro q
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        rw [subquotientEnd_mk, rankOneProj_apply, hfq_uq, div_one]
        change Submodule.Quotient.mk (⟨P x.1, cs.inv i₀.succ P hP_mem x.1 x.2⟩ : W) =
          Submodule.Quotient.mk x - (f x.1) • Submodule.Quotient.mk uW
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
        congr 1
        apply Subtype.ext
        exact hP_apply x.1
    rw [hQ_eq]
    exact rankOneProj_isCorankOneProj uq fq hfq_ne
  refine ⟨i₀, ⟨hi₀_proj, hother_one⟩, ?_⟩
  intro j ⟨hj_proj, _⟩
  by_contra hne
  have hj1 := hother_one j hne
  rw [hj1] at hj_proj
  let Wj := cs.flag j.succ ⧸ (cs.flag j.castSucc).comap (cs.flag j.succ).subtype
  have hker0 : Module.finrank ℝ (LinearMap.ker (1 : Module.End ℝ Wj)) = 0 := by
    rw [Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
  have hker1 : Module.finrank ℝ (LinearMap.ker (1 : Module.End ℝ Wj)) = 1 := hj_proj.2
  rw [hker0] at hker1
  exact zero_ne_one hker1

/-- **Split pointwise-fixing lemma** (Section 4, p. 6):
If `U` is a `G`-invariant subspace and `P ∈ G` is a corank-one projection that acts as identity on
some quotient factor above `U`—wait: rather, if `P` acts as identity on `U` (equivalently
is active on `V ⧸ U`, i.e., `quotientEnd U P hU ≠ 1`), then `P` fixes `U` pointwise! -/
lemma corankOne_fixes_invariant_of_active_above (U : Submodule ℝ V)
    {P : Module.End ℝ V} (hP : IsCorankOneProj P)
    (hU : ∀ x ∈ U, P x ∈ U)
    (hactive : quotientEnd U P hU ≠ 1) :
    ∀ x ∈ U, P x = x := by
  obtain ⟨u, f, hfu, _, hsub⟩ := exists_rankOneProj_of_corankOne hP
  have hu_notin : u ∉ U := by
    intro huU
    apply hactive
    apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      rw [Module.End.one_apply, quotientEnd_mk, Submodule.Quotient.eq]
      have h1 : P x - x = -(f x • u) := by
        have := LinearMap.congr_fun hsub x
        simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smulRight_apply] at this
        rw [← neg_sub x (P x), this]
      rw [h1]
      exact U.neg_mem (U.smul_mem (f x) huU)
  intro x hx
  have hfx : f x = 0 := by
    by_contra hne
    have hdiff : x - P x ∈ U := U.sub_mem hx (hU x hx)
    have h1 : x - P x = f x • u := by
      have := LinearMap.congr_fun hsub x
      simpa [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smulRight_apply] using this
    rw [h1] at hdiff
    exact hu_notin (by simpa [hne] using U.smul_mem (f x)⁻¹ hdiff)
  have h1 : (1 - P) x = 0 := by
    have := LinearMap.congr_fun hsub x
    rw [this, LinearMap.smulRight_apply, hfx, zero_smul]
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h1
  exact h1.symm

private lemma evalWord_restrict (U : Submodule ℝ V) (w : List (Module.End ℝ V))
    (hw : ∀ P ∈ w, ∀ x ∈ U, P x ∈ U)
    (hwe : ∀ x ∈ U, evalWord w x ∈ U) :
    (evalWord w).restrict hwe =
      evalWord (w.attach.map fun ⟨P, hP⟩ => P.restrict (hw P hP)) := by
  induction w with
  | nil =>
    ext x
    simp
  | cons P w ih =>
    have hP : ∀ x ∈ U, P x ∈ U := hw P List.mem_cons_self
    have hw' : ∀ Q ∈ w, ∀ x ∈ U, Q x ∈ U := fun Q hQ => hw Q (List.mem_cons_of_mem P hQ)
    have hwe' : ∀ x ∈ U, evalWord w x ∈ U := by
      clear ih hwe hw hP P
      induction w with
      | nil => intro x hx; simpa using hx
      | cons Q w' ihw =>
        intro x hx
        simp only [evalWord_cons, Module.End.mul_apply]
        exact ihw (fun R hR => hw' R (List.mem_cons_of_mem Q hR)) _
          (hw' Q List.mem_cons_self x hx)
    have hmul : (evalWord (P :: w)).restrict hwe =
        (evalWord w).restrict hwe' * P.restrict hP := by
      ext x
      simp [evalWord_cons, Module.End.mul_apply]
    rw [hmul, ih hw' hwe']
    have hmap : ((P :: w).attach.map fun ⟨Q, hQ⟩ => Q.restrict (hw Q hQ)) =
        P.restrict hP :: (w.attach.map fun ⟨Q, hQ⟩ => Q.restrict (hw' Q hQ)) := by
      simp [List.attach_cons, List.map_map, Function.comp_def]
    rw [hmap, evalWord_cons]

private lemma isAllowedGen_restrict {U : Submodule ℝ V} {P : Module.End ℝ V}
    (hP : IsAllowedGen P) (hU : ∀ x ∈ U, P x ∈ U) :
    IsAllowedGen (P.restrict hU) := by
  rcases hP with rfl | hPproj
  · left
    ext x
    simp
  · by_cases hres : P.restrict hU = 1
    · exact Or.inl hres
    · right
      refine ⟨?_, ?_⟩
      · rw [isProjection_iff_idem]
        intro x
        apply Subtype.ext
        exact (isProjection_iff_idem P).mp hPproj.1 x.1
      · have hker_le : Module.finrank ℝ (LinearMap.ker (P.restrict hU)) ≤ 1 := by
          let inc : LinearMap.ker (P.restrict hU) →ₗ[ℝ] LinearMap.ker P :=
            { toFun := fun x => ⟨x.1.1, by
                have hx := LinearMap.mem_ker.mp x.2
                exact LinearMap.mem_ker.mpr (congrArg Subtype.val hx)⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hinj : Function.Injective inc := by
            intro x y hxy
            ext1; ext1
            exact congrArg (fun z : LinearMap.ker P => (z : V)) hxy
          exact (inc.finrank_le_finrank_of_injective hinj).trans_eq hPproj.2
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (P.restrict hU)) := by
          rw [Module.finrank_pos_iff]
          by_contra hsub
          have hbot : LinearMap.ker (P.restrict hU) = ⊥ := by
            rw [eq_bot_iff]
            intro y hy
            rw [Submodule.mem_bot]
            have hsub2 : Subsingleton (LinearMap.ker (P.restrict hU)) :=
              not_nontrivial_iff_subsingleton.mp hsub
            exact congrArg Subtype.val (@Subsingleton.elim _ hsub2 ⟨y, hy⟩ 0)
          apply hres
          ext x
          have hmem : (P.restrict hU) x - x ∈ LinearMap.ker (P.restrict hU) := by
            rw [LinearMap.mem_ker, map_sub]
            have hidem : (P.restrict hU) ((P.restrict hU) x) = (P.restrict hU) x := by
              apply Subtype.ext
              exact (isProjection_iff_idem P).mp hPproj.1 x.1
            rw [hidem, sub_self]
          rw [hbot, Submodule.mem_bot] at hmem
          have hmem' : (P.restrict hU) x - x = 0 := hmem
          exact congrArg Subtype.val (sub_eq_zero.mp hmem')
        omega

private lemma isAllowedGen_quotientEnd {U : Submodule ℝ V} {P : Module.End ℝ V}
    (hP : IsAllowedGen P) (hU : ∀ x ∈ U, P x ∈ U) :
    IsAllowedGen (quotientEnd U P hU) := by
  rcases hP with rfl | hPproj
  · left
    exact quotientEnd_one U hU
  · by_cases hq : quotientEnd U P hU = 1
    · exact Or.inl hq
    · right
      refine ⟨?_, ?_⟩
      · rw [isProjection_iff_idem]
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [quotientEnd_mk, quotientEnd_mk]
          congr 1
          exact (isProjection_iff_idem P).mp hPproj.1 x
      · obtain ⟨u, f, hfu, _, hsub⟩ := exists_rankOneProj_of_corankOne hPproj
        have hP_apply : ∀ x : V, P x = x - f x • u := by
          intro x
          have h1 := LinearMap.congr_fun hsub x
          simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smulRight_apply] at h1
          rw [← h1]
          abel
        have hfx_zero_on_U : ∀ x ∈ U, f x = 0 := by
          intro x hx
          have hfix := corankOne_fixes_invariant_of_active_above U hPproj hU hq x hx
          have h1 := LinearMap.congr_fun hsub x
          rw [LinearMap.sub_apply, Module.End.one_apply, hfix, sub_self,
            LinearMap.smulRight_apply] at h1
          by_contra hne
          have hu0 : u = 0 := by
            have := congrArg (fun v => (f x)⁻¹ • v) h1.symm
            simpa [hne] using this
          rw [hu0, map_zero] at hfu
          exact zero_ne_one hfu
        have hU_le_ker_f : U ≤ LinearMap.ker f := fun x hx => LinearMap.mem_ker.mpr (hfx_zero_on_U x hx)
        let fq : Module.Dual ℝ (V ⧸ U) := U.liftQ f hU_le_ker_f
        let uq : V ⧸ U := Submodule.Quotient.mk u
        have hfq_uq : fq uq = 1 := hfu
        have hfq_ne : fq uq ≠ 0 := by rw [hfq_uq]; exact one_ne_zero
        have hq_eq : quotientEnd U P hU = rankOneProj uq fq hfq_ne := by
          apply LinearMap.ext
          intro q
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            rw [quotientEnd_mk, rankOneProj_apply, hfq_uq, div_one]
            change Submodule.Quotient.mk (P x) = Submodule.Quotient.mk x - (f x) • Submodule.Quotient.mk u
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, hP_apply x]
        rw [hq_eq]
        exact (rankOneProj_isCorankOneProj uq fq hfq_ne).2

private lemma reducible_split_optimal_word_aux :
    ∀ n : ℕ, ∀ (V : Type _) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = n →
      ∀ {G : Set (Module.End ℝ V)},
        (∀ P ∈ G, IsAllowedGen P) →
        Set.Finite (GenMonoid G : Set (Module.End ℝ V)) →
        ∃ w : List (Module.End ℝ V),
          (∀ P ∈ w, P ∈ G) ∧
          w.length + minRank G = Module.finrank ℝ V ∧
          linRank (evalWord w) = minRank G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim G hG hfin
    by_cases hnt : Nontrivial V
    swap
    · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      have hdim0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
      have hmin0 : minRank G = 0 := by
        have hle := minRank_le_dim G
        omega
      refine ⟨[], fun _ h => by simp at h, ?_, ?_⟩
      · simp [hdim0, hmin0]
      · have hle : linRank (evalWord ([] : List (Module.End ℝ V))) ≤ 0 := by
          rw [← hdim0]; exact linRank_le_dim _
        omega
    · by_cases hirr : IsIrreducibleAct G
      · exact irreducible_optimal_word_length hG hfin hirr
      · have hex : ∃ U : Submodule ℝ V,
            (∀ P ∈ G, ∀ x ∈ U, P x ∈ U) ∧ U ≠ ⊥ ∧ U ≠ ⊤ := by
          unfold IsIrreducibleAct at hirr
          push Not at hirr
          rcases hirr hnt with ⟨U, hUinv, hUbot, hUtop⟩
          exact ⟨U, fun P hP x hx => hUinv P hP (Submodule.mem_map_of_mem hx), hUbot, hUtop⟩
        obtain ⟨U, hUinv, hUbot, hUtop⟩ := hex
        have hU_dim_pos : 0 < Module.finrank ℝ U := by
          rw [Module.finrank_pos_iff]
          exact Submodule.nontrivial_iff_ne_bot.mpr hUbot
        have hQ_dim_pos : 0 < Module.finrank ℝ (V ⧸ U) := by
          rw [Module.finrank_pos_iff]
          exact Submodule.Quotient.nontrivial_iff.mpr hUtop
        have hrn := U.finrank_quotient_add_finrank
        have hU_lt : Module.finrank ℝ U < n := by omega
        have hQ_lt : Module.finrank ℝ (V ⧸ U) < n := by omega
        let G_Q : Set (Module.End ℝ (V ⧸ U)) :=
          {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G), Q = quotientEnd U P (hUinv P hP)}
        let G_U : Set (Module.End ℝ U) :=
          {Q | ∃ (P : Module.End ℝ V) (hP : P ∈ G),
            quotientEnd U P (hUinv P hP) = 1 ∧ Q = P.restrict (hUinv P hP)}
        have hGQ_allowed : ∀ Q ∈ G_Q, IsAllowedGen Q := by
          rintro Q ⟨P, hPG, rfl⟩
          exact isAllowedGen_quotientEnd (hG P hPG) (hUinv P hPG)
        have hGU_allowed : ∀ Q ∈ G_U, IsAllowedGen Q := by
          rintro Q ⟨P, hPG, _, rfl⟩
          exact isAllowedGen_restrict (hG P hPG) (hUinv P hPG)
        have hgen_inv : ∀ M ∈ GenMonoid G, ∀ x ∈ U, M x ∈ U := by
          intro M hM
          induction hM using Submonoid.closure_induction with
          | mem P hP => exact hUinv P hP
          | one => intro x hx; simpa using hx
          | mul A B _ _ ihA ihB => intro x hx; exact ihA _ (ihB x hx)
        let Sinv : Set (Module.End ℝ V) := (GenMonoid G : Set (Module.End ℝ V))
        have hGQ_fin : Set.Finite (GenMonoid G_Q : Set (Module.End ℝ (V ⧸ U))) := by
          have himg : (GenMonoid G_Q : Set (Module.End ℝ (V ⧸ U))) ⊆
              (fun M : Sinv => quotientEnd U M.1 (hgen_inv M.1 M.2)) '' Set.univ := by
            intro R hR
            obtain ⟨wR, hwR, rfl⟩ := exists_word_of_mem_genMonoid hR
            clear hR
            have hlift : ∃ w : List (Module.End ℝ V),
                (∀ P ∈ w, P ∈ G) ∧ (∀ x ∈ U, evalWord w x ∈ U) ∧
                ∀ (hwe : ∀ x ∈ U, evalWord w x ∈ U),
                  quotientEnd U (evalWord w) hwe = evalWord wR := by
              induction wR with
              | nil =>
                refine ⟨[], fun _ h => by simp at h, fun x hx => by simpa using hx, fun hwe => ?_⟩
                exact quotientEnd_one U hwe
              | cons Q wR' ihw =>
                have hQ : Q ∈ G_Q := hwR Q List.mem_cons_self
                obtain ⟨P, hPG, rfl⟩ := hQ
                obtain ⟨w', hw', hwe', hwe'_eq⟩ := ihw (fun R hR => hwR R (List.mem_cons_of_mem _ hR))
                refine ⟨P :: w', fun R hR => ?_, fun x hx => ?_, fun hwe => ?_⟩
                · rcases List.mem_cons.mp hR with rfl | hR'
                  · exact hPG
                  · exact hw' R hR'
                · simp only [evalWord_cons, Module.End.mul_apply]
                  exact hwe' _ (hUinv P hPG x hx)
                · apply LinearMap.ext
                  intro q
                  induction q using Submodule.Quotient.induction_on with
                  | _ x =>
                    have h1 := LinearMap.congr_fun (hwe'_eq hwe') (Submodule.Quotient.mk (P x))
                    simpa [evalWord_cons, quotientEnd_mk] using h1
            obtain ⟨w, hwG, hwe, hwe_eq⟩ := hlift
            refine ⟨⟨evalWord w, evalWord_mem_genMonoid hwG⟩, Set.mem_univ _, ?_⟩
            exact hwe_eq hwe
          have hfinS : Finite Sinv := hfin.to_subtype
          exact (Set.Finite.image _ Set.finite_univ).subset himg
        have hGU_fin : Set.Finite (GenMonoid G_U : Set (Module.End ℝ U)) := by
          have himg : (GenMonoid G_U : Set (Module.End ℝ U)) ⊆
              (fun M : Sinv => M.1.restrict (hgen_inv M.1 M.2)) '' Set.univ := by
            intro R hR
            obtain ⟨wR, hwR, rfl⟩ := exists_word_of_mem_genMonoid hR
            clear hR
            have hlift : ∃ w : List (Module.End ℝ V),
                (∀ P ∈ w, P ∈ G) ∧ (∀ x ∈ U, evalWord w x ∈ U) ∧
                ∀ (hwe : ∀ x ∈ U, evalWord w x ∈ U),
                  (evalWord w).restrict hwe = evalWord wR := by
              induction wR with
              | nil =>
                refine ⟨[], fun _ h => by simp at h, fun x hx => by simpa using hx, fun hwe => ?_⟩
                ext x; simp
              | cons Q wR' ihw =>
                have hQ : Q ∈ G_U := hwR Q List.mem_cons_self
                obtain ⟨P, hPG, _, rfl⟩ := hQ
                obtain ⟨w', hw', hwe', hwe'_eq⟩ := ihw (fun R hR => hwR R (List.mem_cons_of_mem _ hR))
                refine ⟨P :: w', fun R hR => ?_, fun x hx => ?_, fun hwe => ?_⟩
                · rcases List.mem_cons.mp hR with rfl | hR'
                  · exact hPG
                  · exact hw' R hR'
                · simp only [evalWord_cons, Module.End.mul_apply]
                  exact hwe' _ (hUinv P hPG x hx)
                · ext x
                  have h1 := congrArg Subtype.val
                    (LinearMap.congr_fun (hwe'_eq hwe') ⟨P x.1, hUinv P hPG x.1 x.2⟩)
                  simpa [evalWord_cons, LinearMap.restrict_apply] using h1
            obtain ⟨w, hwG, hwe, hwe_eq⟩ := hlift
            refine ⟨⟨evalWord w, evalWord_mem_genMonoid hwG⟩, Set.mem_univ _, ?_⟩
            exact hwe_eq hwe
          have hfinS : Finite Sinv := hfin.to_subtype
          exact (Set.Finite.image _ Set.finite_univ).subset himg
        obtain ⟨wQ, hwQ_mem, hwQ_len, hwQ_rank⟩ :=
          ih (Module.finrank ℝ (V ⧸ U)) hQ_lt (V ⧸ U) rfl hGQ_allowed hGQ_fin
        obtain ⟨wU, hwU_mem, hwU_len, hwU_rank⟩ :=
          ih (Module.finrank ℝ U) hU_lt U rfl hGU_allowed hGU_fin
        have hwQ_lift : ∃ lQ : List (Module.End ℝ V),
            (∀ P ∈ lQ, P ∈ G) ∧ lQ.length = wQ.length ∧
            (∀ x ∈ U, evalWord lQ x ∈ U) ∧
            ∀ (hlQ_we : ∀ x ∈ U, evalWord lQ x ∈ U),
              quotientEnd U (evalWord lQ) hlQ_we = evalWord wQ := by
          clear hwQ_len hwQ_rank
          induction wQ with
          | nil =>
            refine ⟨[], fun _ h => by simp at h, rfl, fun x hx => by simpa using hx, fun hwe => ?_⟩
            exact quotientEnd_one U hwe
          | cons Q wQ' ihw =>
            have hQ : Q ∈ G_Q := hwQ_mem Q List.mem_cons_self
            obtain ⟨P, hPG, rfl⟩ := hQ
            obtain ⟨lQ', hlQ', hlen', hlQ'_we, hlQ'_eq⟩ :=
              ihw (fun R hR => hwQ_mem R (List.mem_cons_of_mem _ hR))
            refine ⟨P :: lQ', fun R hR => ?_, by simp [hlen'], fun x hx => ?_, fun hwe => ?_⟩
            · rcases List.mem_cons.mp hR with rfl | hR'
              · exact hPG
              · exact hlQ' R hR'
            · simp only [evalWord_cons]
              exact hlQ'_we _ (hUinv P hPG x hx)
            · apply LinearMap.ext
              intro q
              induction q using Submodule.Quotient.induction_on with
              | _ x =>
                have h1 := LinearMap.congr_fun (hlQ'_eq hlQ'_we) (Submodule.Quotient.mk (P x))
                simpa [evalWord_cons, quotientEnd_mk] using h1
        obtain ⟨lQ, hlQ_mem, hlQ_len, hlQ_we, hlQ_eq'⟩ := hwQ_lift
        have hlQ_eq : quotientEnd U (evalWord lQ) hlQ_we = evalWord wQ := hlQ_eq' hlQ_we
        have hwU_lift : ∃ lU : List (Module.End ℝ V),
            (∀ P ∈ lU, ∃ (hPG : P ∈ G), quotientEnd U P (hUinv P hPG) = 1) ∧
            lU.length = wU.length ∧
            (∀ x ∈ U, evalWord lU x ∈ U) ∧
            ∀ (hlU_we : ∀ x ∈ U, evalWord lU x ∈ U),
              (evalWord lU).restrict hlU_we = evalWord wU := by
          clear hwU_len hwU_rank
          induction wU with
          | nil =>
            refine ⟨[], fun _ h => by simp at h, rfl, fun x hx => by simpa using hx, fun _ => ?_⟩
            ext x; simp
          | cons Q wU' ihw =>
            have hQ : Q ∈ G_U := hwU_mem Q List.mem_cons_self
            obtain ⟨P, hPG, hPq1, rfl⟩ := hQ
            obtain ⟨lU', hlU', hlen', hlU'_we, hlU'_eq⟩ :=
              ihw (fun R hR => hwU_mem R (List.mem_cons_of_mem _ hR))
            refine ⟨P :: lU', fun R hR => ?_, by simp [hlen'], fun x hx => ?_, fun hwe => ?_⟩
            · rcases List.mem_cons.mp hR with rfl | hR'
              · exact ⟨hPG, hPq1⟩
              · exact hlU' R hR'
            · simp only [evalWord_cons]
              exact hlU'_we _ (hUinv P hPG x hx)
            · ext x
              have h1 := congrArg Subtype.val
                (LinearMap.congr_fun (hlU'_eq hlU'_we) ⟨P x.1, hUinv P hPG x.1 x.2⟩)
              simpa [evalWord_cons, LinearMap.restrict_apply] using h1
        obtain ⟨lU, hlU_mem, hlU_len, hlU_we, hlU_eq'⟩ := hwU_lift
        have hlU_eq : (evalWord lU).restrict hlU_we = evalWord wU := hlU_eq' hlU_we
        have hmin_ge : minRank G_Q + minRank G_U ≤ minRank G := by
          obtain ⟨M, hM, hMrank⟩ := exists_mem_genMonoid_linRank_eq_minRank G
          have hM_inv : ∀ x ∈ U, M x ∈ U := hgen_inv M hM
          let MQ : Module.End ℝ (V ⧸ U) := quotientEnd U M hM_inv
          let MU : Module.End ℝ U := M.restrict hM_inv
          have hMQ_mem : MQ ∈ GenMonoid G_Q := by
            obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_genMonoid hM
            have hw_inv : ∀ P ∈ w, ∀ x ∈ U, P x ∈ U := fun P hP => hUinv P (hw P hP)
            change quotientEnd U (evalWord w) hM_inv ∈ GenMonoid G_Q
            rw [quotientEnd_evalWord U w hw_inv hM_inv]
            apply evalWord_mem_genMonoid
            intro Q hQ
            rw [List.mem_map] at hQ
            obtain ⟨⟨P, hPw⟩, _, rfl⟩ := hQ
            exact ⟨P, hw P hPw, rfl⟩
          have hMU_mem : MU ∈ GenMonoid G_U := by
            obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_genMonoid hM
            have hw_inv : ∀ P ∈ w, ∀ x ∈ U, P x ∈ U := fun P hP => hUinv P (hw P hP)
            change (evalWord w).restrict hM_inv ∈ GenMonoid G_U
            rw [evalWord_restrict U w hw_inv hM_inv]
            have hact : ∀ (P : Module.End ℝ V) (hPG : P ∈ G),
                ∃ Q : Module.End ℝ U, Q ∈ GenMonoid G_U ∧ Q = P.restrict (hUinv P hPG) := by
              intro P hPG
              by_cases hq : quotientEnd U P (hUinv P hPG) = 1
              · exact ⟨P.restrict (hUinv P hPG), Submonoid.subset_closure ⟨P, hPG, hq, rfl⟩, rfl⟩
              · rcases hG P hPG with rfl | hPproj
                · exact absurd (quotientEnd_one U (hUinv 1 hPG)) hq
                · have hfix := corankOne_fixes_invariant_of_active_above U hPproj (hUinv P hPG) hq
                  have hres1 : P.restrict (hUinv P hPG) = 1 := by
                    ext x
                    exact hfix x.1 x.2
                  exact ⟨1, (GenMonoid G_U).one_mem, hres1.symm⟩
            have hprod_mem : ∀ l : List (Module.End ℝ V), (hl : ∀ P ∈ l, P ∈ G) →
                (hli : ∀ P ∈ l, ∀ x ∈ U, P x ∈ U) →
                evalWord (l.attach.map fun ⟨P, hP⟩ => P.restrict (hli P hP)) ∈ GenMonoid G_U := by
              intro l hl hli
              induction l with
              | nil => simp [(GenMonoid G_U).one_mem]
              | cons P l' ihl =>
                have hP : P ∈ G := hl P List.mem_cons_self
                have hl' : ∀ Q ∈ l', Q ∈ G := fun Q hQ => hl Q (List.mem_cons_of_mem P hQ)
                have hli' : ∀ Q ∈ l', ∀ x ∈ U, Q x ∈ U := fun Q hQ => hli Q (List.mem_cons_of_mem P hQ)
                have hmap : ((P :: l').attach.map fun ⟨Q, hQ⟩ => Q.restrict (hli Q hQ)) =
                    P.restrict (hli P List.mem_cons_self) ::
                      (l'.attach.map fun ⟨Q, hQ⟩ => Q.restrict (hli' Q hQ)) := by
                  simp [List.attach_cons, List.map_map, Function.comp_def]
                rw [hmap, evalWord_cons]
                apply (GenMonoid G_U).mul_mem (ihl hl' hli')
                obtain ⟨Q, hQmem, hQeq⟩ := hact P hP
                convert hQmem using 1
                exact hQeq.symm
            exact hprod_mem w hw hw_inv
          have hMQ_lb : minRank G_Q ≤ linRank MQ := minRank_le hMQ_mem
          have hMU_lb : minRank G_U ≤ linRank MU := minRank_le hMU_mem
          have hrank_add : linRank MQ + linRank MU ≤ linRank M := by
            let compM : LinearMap.range M →ₗ[ℝ] V ⧸ U := U.mkQ.comp (LinearMap.range M).subtype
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
                  | _ z =>
                    exact ⟨⟨M z, z, rfl⟩, hq'⟩
            have hker_fin : Module.finrank ℝ (LinearMap.range MU) ≤ Module.finrank ℝ (LinearMap.ker compM) := by
              let incU : LinearMap.range MU →ₗ[ℝ] LinearMap.ker compM :=
                { toFun := fun v =>
                    ⟨⟨v.1.1, by
                        obtain ⟨x, hx⟩ := v.2
                        have hxv : (MU x).1 = v.1.1 := congrArg Subtype.val hx
                        rw [← hxv]
                        exact ⟨x.1, rfl⟩⟩,
                      by
                        rw [LinearMap.mem_ker]
                        change U.mkQ v.1.1 = 0
                        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                        exact v.1.2⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              have hinj : Function.Injective incU := by
                intro a b hab
                ext1; ext1
                exact congrArg (fun z : LinearMap.ker compM => (z.1 : V)) hab
              exact incU.finrank_le_finrank_of_injective hinj
            have hrn_comp := LinearMap.finrank_range_add_finrank_ker compM
            rw [hcomp_range] at hrn_comp
            change linRank MQ + Module.finrank ℝ (LinearMap.ker compM) = linRank M at hrn_comp
            change linRank MU ≤ Module.finrank ℝ (LinearMap.ker compM) at hker_fin
            omega
          omega
        let w := lQ ++ lU
        have hw_mem : ∀ P ∈ w, P ∈ G := by
          intro P hP
          rcases List.mem_append.mp hP with h | h
          · exact hlQ_mem P h
          · exact (hlU_mem P h).1
        have hw_inv : ∀ P ∈ w, ∀ x ∈ U, P x ∈ U := fun P hP => hUinv P (hw_mem P hP)
        have hwe : ∀ x ∈ U, evalWord w x ∈ U := hgen_inv _ (evalWord_mem_genMonoid hw_mem)
        have hev_Q : quotientEnd U (evalWord w) hwe = evalWord wQ := by
          have hw_eq : evalWord w = evalWord lU * evalWord lQ := evalWord_append lQ lU
          have h1 : quotientEnd U (evalWord w) hwe =
              quotientEnd U (evalWord lU * evalWord lQ) (fun x hx => hlU_we _ (hlQ_we x hx)) := by
            apply LinearMap.ext
            intro q
            induction q using Submodule.Quotient.induction_on with
            | _ x =>
              rw [quotientEnd_mk, quotientEnd_mk, hw_eq]
          rw [h1, quotientEnd_mul U (evalWord lU) (evalWord lQ) hlU_we hlQ_we, hlQ_eq]
          have hlU_q1 : quotientEnd U (evalWord lU) hlU_we = 1 := by
            have hlU_inv : ∀ P ∈ lU, ∀ x ∈ U, P x ∈ U := fun P hP => hUinv P (hlU_mem P hP).1
            rw [quotientEnd_evalWord U lU hlU_inv hlU_we]
            have hmap1 : ∀ P ∈ (lU.attach.map fun ⟨P, hP⟩ => quotientEnd U P (hlU_inv P hP)), P = 1 := by
              intro R hR
              rw [List.mem_map] at hR
              obtain ⟨⟨P, hP⟩, _, rfl⟩ := hR
              exact (hlU_mem P hP).2
            clear hlU_eq hlQ_eq hlQ_we hlU_we hwe hw_eq h1
            generalize hl_eq : (lU.attach.map fun ⟨P, hP⟩ => quotientEnd U P (hlU_inv P hP)) = l1 at hmap1 ⊢
            clear hl_eq
            induction l1 with
            | nil => simp
            | cons R l1' ih1 =>
              rw [evalWord_cons, ih1 (fun S hS => hmap1 S (List.mem_cons_of_mem R hS)),
                hmap1 R List.mem_cons_self, one_mul]
          rw [hlU_q1, one_mul]
        have hmin_le : minRank G ≤ linRank (evalWord w) :=
          minRank_le (evalWord_mem_genMonoid hw_mem)
        have hrank_ub : linRank (evalWord w) ≤ minRank G_Q + minRank G_U := by
          let E_Q : Module.End ℝ V := evalWord lQ
          let E_U : Module.End ℝ V := evalWord lU
          have hE_eq : evalWord w = E_U * E_Q := by
            rw [show w = lQ ++ lU from rfl, evalWord_append]
          let W := LinearMap.range E_Q
          let qW : W →ₗ[ℝ] V ⧸ U := U.mkQ.comp W.subtype
          have hqW_range : LinearMap.range qW ≤ LinearMap.range (evalWord wQ) := by
            rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
            change U.mkQ (E_Q y) ∈ LinearMap.range (evalWord wQ)
            have h1 : U.mkQ (E_Q y) = quotientEnd U E_Q hlQ_we (Submodule.Quotient.mk y) := rfl
            rw [h1, hlQ_eq]
            exact ⟨Submodule.Quotient.mk y, rfl⟩
          have hqW_range_dim : Module.finrank ℝ (LinearMap.range qW) ≤ minRank G_Q := by
            rw [← hwQ_rank]
            exact Submodule.finrank_mono hqW_range
          let rEU : W →ₗ[ℝ] V := E_U.comp W.subtype
          have hrEU_range : LinearMap.range rEU = LinearMap.range (evalWord w) := by
            ext z
            simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype, rEU]
            constructor
            · rintro ⟨⟨_, y, rfl⟩, rfl⟩
              exact ⟨y, by rw [hE_eq]; rfl⟩
            · rintro ⟨y, rfl⟩
              exact ⟨⟨E_Q y, y, rfl⟩, by rw [hE_eq]; rfl⟩
          let K : Submodule ℝ W := LinearMap.ker qW
          let phi : W →ₗ[ℝ] (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) :=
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
          let psi : (W ⧸ K) →ₗ[ℝ] (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) :=
            K.liftQ phi hK_le_ker_phi
          have hpsi_surj : Function.Surjective psi := by
            intro y
            obtain ⟨v, rfl⟩ := hphi_surj y
            exact ⟨Submodule.Quotient.mk v, rfl⟩
          have hdim_quot_le : Module.finrank ℝ (LinearMap.range rEU ⧸ (K.map rEU).comap (LinearMap.range rEU).subtype) ≤
              Module.finrank ℝ (W ⧸ K) :=
            LinearMap.finrank_le_finrank_of_surjective hpsi_surj
          have hdim_WK : Module.finrank ℝ (W ⧸ K) = Module.finrank ℝ (LinearMap.range qW) := by
            exact (LinearEquiv.finrank_eq qW.quotKerEquivRange)
          have hKmap_le : K.map rEU ≤ (LinearMap.range (evalWord wU)).map U.subtype := by
            rintro _ ⟨v, hv, rfl⟩
            have hvU : v.1 ∈ U := by
              have h0 : qW v = 0 := LinearMap.mem_ker.mp hv
              change U.mkQ v.1 = 0 at h0
              rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
            change E_U v.1 ∈ (LinearMap.range (evalWord wU)).map U.subtype
            rw [← hlU_eq]
            refine ⟨(E_U.restrict hlU_we) ⟨v.1, hvU⟩, ⟨⟨v.1, hvU⟩, rfl⟩, rfl⟩
          have hKmap_dim : Module.finrank ℝ ((K.map rEU).comap (LinearMap.range rEU).subtype) ≤ minRank G_U := by
            have h1 : Module.finrank ℝ ((K.map rEU).comap (LinearMap.range rEU).subtype) =
                Module.finrank ℝ (K.map rEU) := by
              have hle : K.map rEU ≤ LinearMap.range rEU := by
                rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
              exact LinearEquiv.finrank_eq
                ((Submodule.comapSubtypeEquivOfLe hle))
            have h2 : Module.finrank ℝ (K.map rEU) ≤
                Module.finrank ℝ ((LinearMap.range (evalWord wU)).map U.subtype) :=
              Submodule.finrank_mono hKmap_le
            have h3 : Module.finrank ℝ ((LinearMap.range (evalWord wU)).map U.subtype) =
                Module.finrank ℝ (LinearMap.range (evalWord wU)) :=
              Submodule.finrank_map_subtype_eq U (LinearMap.range (evalWord wU))
            rw [h1]
            have h4 : Module.finrank ℝ (LinearMap.range (evalWord wU)) = minRank G_U := hwU_rank
            omega
          have hrn_rEU := ((K.map rEU).comap (LinearMap.range rEU).subtype).finrank_quotient_add_finrank
          unfold linRank
          rw [← hrEU_range]
          omega
        have hrank_eq : linRank (evalWord w) = minRank G := by
          omega
        have hw_len_lb : Module.finrank ℝ V ≤ linRank (evalWord w) + w.length :=
          evalWord_rank_lower_bound (fun P hP => hG P (hw_mem P hP))
        have hw_len_ub : w.length + minRank G ≤ Module.finrank ℝ V := by
          have hlen_w : w.length = lQ.length + lU.length := List.length_append
          omega
        refine ⟨w, hw_mem, ?_, hrank_eq⟩
        omega

lemma reducible_split_optimal_word
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V))) :
    ∃ w : List (Module.End ℝ V),
      (∀ P ∈ w, P ∈ G) ∧
      w.length + minRank G = Module.finrank ℝ V ∧
      linRank (evalWord w) = minRank G :=
  reducible_split_optimal_word_aux (Module.finrank ℝ V) V rfl hG hfin

end CompositionSeries

section Theorem1Part1

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **Prefix idempotence at rank-dropping steps** (Section 4, p. 6 last paragraph):
If `w` is a list of allowed generators whose length realizes the full rank drop
`w.length + linRank (evalWord w) = Module.finrank ℝ V`, then every step lowers rank by `1`
and every prefix `w.take t'` (`t' ≤ w.length`) evaluates to an **idempotent** of rank
`Module.finrank ℝ V - t'`! -/
theorem prefix_idempotent_of_rank_drop
    {w : List (Module.End ℝ V)}
    (hw : ∀ P ∈ w, IsAllowedGen P)
    (hopt : w.length + linRank (evalWord w) = Module.finrank ℝ V) :
    ∀ k : ℕ, k ≤ w.length →
      IsProjection (evalWord (w.take k)) ∧
      linRank (evalWord (w.take k)) + k = Module.finrank ℝ V := by
  have heval_nil : evalWord ([] : List (Module.End ℝ V)) = 1 := rfl
  have heval_append : ∀ u v : List (Module.End ℝ V),
      evalWord (u ++ v) = evalWord v * evalWord u := by
    intro u v
    induction u with
    | nil =>
      simp only [List.nil_append]
      change evalWord v = evalWord v * evalWord []
      rw [heval_nil, mul_one]
    | cons P u' ih =>
      simp only [List.cons_append, evalWord_cons, ih, mul_assoc]
  have hfin_congr : ∀ {A B : Module.End ℝ V}, A = B →
      Module.finrank ℝ (LinearMap.range A) = Module.finrank ℝ (LinearMap.range B) := by
    rintro A _ rfl
    rfl
  have hrank_step : ∀ (P M : Module.End ℝ V), IsAllowedGen P →
      Module.finrank ℝ (LinearMap.range M) ≤ Module.finrank ℝ (LinearMap.range (P * M)) + 1 := by
    intro P M hP
    rcases hP with hP1 | hPproj
    · change P = 1 at hP1
      have hPM := hfin_congr (by rw [hP1, one_mul] : P * M = M)
      omega
    · let Q : LinearMap.range M →ₗ[ℝ] V := P.comp (LinearMap.range M).subtype
      have hQrange : LinearMap.range Q = LinearMap.range (P * M) := by
        ext y
        simp only [LinearMap.mem_range, Q, LinearMap.comp_apply, Submodule.coe_subtype,
          Module.End.mul_apply]
        constructor
        · rintro ⟨⟨_, x, rfl⟩, rfl⟩
          exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩
          exact ⟨⟨M x, x, rfl⟩, rfl⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker Q
      let inc : LinearMap.ker Q →ₗ[ℝ] LinearMap.ker P :=
        { toFun := fun v => ⟨v.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective inc := by
        intro x y hxy
        ext1; ext1
        exact congrArg (fun z : LinearMap.ker P => (z : V)) hxy
      have hkerQ : Module.finrank ℝ (LinearMap.ker Q) ≤ 1 :=
        (inc.finrank_le_finrank_of_injective hinj).trans_eq hPproj.2
      rw [hQrange] at hrn
      omega
  have hrank_word : ∀ (u : List (Module.End ℝ V)) (M : Module.End ℝ V),
      (∀ P ∈ u, IsAllowedGen P) →
      Module.finrank ℝ (LinearMap.range M) ≤
        Module.finrank ℝ (LinearMap.range (evalWord u * M)) + u.length := by
    intro u M hu
    induction u generalizing M with
    | nil =>
      have heq := hfin_congr (by rw [heval_nil, one_mul] : evalWord ([] : List (Module.End ℝ V)) * M = M)
      rw [heq, List.length_nil, add_zero]
    | cons P u' ih =>
      have hP := hu P List.mem_cons_self
      have hu' : ∀ Q ∈ u', IsAllowedGen Q := fun Q hQ => hu Q (List.mem_cons_of_mem _ hQ)
      have h1 := hrank_step P M hP
      have h2 := ih (P * M) hu'
      have heq := hfin_congr (by rw [evalWord_cons, mul_assoc] : evalWord (P :: u') * M = evalWord u' * (P * M))
      rw [heq, List.length_cons]
      omega
  have hrank_take : ∀ k : ℕ, k ≤ w.length →
      Module.finrank ℝ (LinearMap.range (evalWord (w.take k))) + k = Module.finrank ℝ V := by
    intro k hk
    have htake_mem : ∀ P ∈ w.take k, IsAllowedGen P :=
      fun P hP => hw P (List.mem_of_mem_take hP)
    have hdrop_mem : ∀ P ∈ w.drop k, IsAllowedGen P :=
      fun P hP => hw P (List.mem_of_mem_drop hP)
    have hlo := hrank_word (w.take k) 1 htake_mem
    have hlo_eq := hfin_congr (mul_one (evalWord (w.take k)))
    have hr1 : Module.finrank ℝ (LinearMap.range (1 : Module.End ℝ V)) = Module.finrank ℝ V := by
      have hid : LinearMap.range (1 : Module.End ℝ V) = ⊤ :=
        LinearMap.range_eq_top.mpr (fun x => ⟨x, rfl⟩)
      rw [hid, finrank_top]
    rw [hr1, hlo_eq, List.length_take_of_le hk] at hlo
    have hhi := hrank_word (w.drop k) (evalWord (w.take k)) hdrop_mem
    have hsplit : evalWord w = evalWord (w.drop k) * evalWord (w.take k) := by
      conv_lhs => rw [← List.take_append_drop k w]
      exact heval_append (w.take k) (w.drop k)
    have hhi_eq := hfin_congr hsplit.symm
    rw [hhi_eq, List.length_drop] at hhi
    change w.length + Module.finrank ℝ (LinearMap.range (evalWord w)) = Module.finrank ℝ V at hopt
    omega
  intro k hk
  refine ⟨?_, ?_⟩
  · induction k with
    | zero =>
      rw [List.take_zero, heval_nil, isProjection_iff_idem]
      intro x
      rfl
    | succ k ih =>
      have hk_le : k ≤ w.length := Nat.le_of_succ_le hk
      have hMidem : IsProjection (evalWord (w.take k)) := ih hk_le
      let P : Module.End ℝ V := w[k]'hk
      let M : Module.End ℝ V := evalWord (w.take k)
      have hP : IsAllowedGen P := hw P (List.getElem_mem hk)
      have htake : w.take (k + 1) = w.take k ++ [P] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk]
        rfl
      have heval_succ : evalWord (w.take (k + 1)) = P * M := by
        rw [htake, heval_append]
        have hsing : evalWord [P] = P := by
          rw [evalWord_cons, heval_nil, one_mul]
        rw [hsing]
      rw [heval_succ]
      have hrM : Module.finrank ℝ (LinearMap.range M) + k = Module.finrank ℝ V :=
        hrank_take k hk_le
      have hrPM : Module.finrank ℝ (LinearMap.range (P * M)) + (k + 1) = Module.finrank ℝ V := by
        have heq := hfin_congr heval_succ.symm
        rw [heq]
        exact hrank_take (k + 1) hk
      rcases hP with hP1 | hPproj
      · exfalso
        change P = 1 at hP1
        have hPM_eq := hfin_congr (by rw [hP1, one_mul] : P * M = M)
        rw [hPM_eq] at hrPM
        omega
      · let Q : LinearMap.range M →ₗ[ℝ] V := P.comp (LinearMap.range M).subtype
        have hQrange : LinearMap.range Q = LinearMap.range (P * M) := by
          ext y
          simp only [LinearMap.mem_range, Q, LinearMap.comp_apply, Submodule.coe_subtype,
            Module.End.mul_apply]
          constructor
          · rintro ⟨⟨_, x, rfl⟩, rfl⟩
            exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩
            exact ⟨⟨M x, x, rfl⟩, rfl⟩
        have hrn := LinearMap.finrank_range_add_finrank_ker Q
        rw [hQrange] at hrn
        have hkerQ_eq : Module.finrank ℝ (LinearMap.ker Q) = 1 := by omega
        let inc : LinearMap.ker Q →ₗ[ℝ] LinearMap.ker P :=
          { toFun := fun v => ⟨v.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2)⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective inc := by
          intro x y hxy
          ext1; ext1
          exact congrArg (fun z : LinearMap.ker P => (z : V)) hxy
        have hker_inc : LinearMap.ker inc = ⊥ := LinearMap.ker_eq_bot.mpr hinj
        have hrn_inc := LinearMap.finrank_range_add_finrank_ker inc
        rw [hker_inc, finrank_bot, add_zero] at hrn_inc
        have hinc_top : LinearMap.range inc = ⊤ :=
          Submodule.eq_of_le_of_finrank_eq le_top
            (hrn_inc.trans (hkerQ_eq.trans (hPproj.2.symm.trans (finrank_top ℝ (LinearMap.ker P)).symm)))
        have hker_le_range : ∀ z ∈ LinearMap.ker P, z ∈ LinearMap.range M := by
          intro z hz
          have hz_top : (⟨z, hz⟩ : LinearMap.ker P) ∈ LinearMap.range inc := by
            rw [hinc_top]
            trivial
          obtain ⟨v, hv⟩ := hz_top
          have hvz : v.1.1 = z := congrArg (fun u : LinearMap.ker P => (u : V)) hv
          rw [← hvz]
          exact v.1.2
        rw [isProjection_iff_idem]
        intro x
        have hdiff_ker : M x - P (M x) ∈ LinearMap.ker P := by
          rw [LinearMap.mem_ker, map_sub, (isProjection_iff_idem P).mp hPproj.1 (M x), sub_self]
        have hPMx_mem : P (M x) ∈ LinearMap.range M := by
          have h1 : M x ∈ LinearMap.range M := ⟨x, rfl⟩
          have h2 : M x - P (M x) ∈ LinearMap.range M := hker_le_range _ hdiff_ker
          have heq : M x - (M x - P (M x)) = P (M x) := sub_sub_cancel _ _
          rw [← heq]
          exact Submodule.sub_mem _ h1 h2
        obtain ⟨y, hy⟩ := hPMx_mem
        have hMPMx : M (P (M x)) = P (M x) := by
          rw [← hy]
          exact (isProjection_iff_idem M).mp hMidem y
        simp only [Module.End.mul_apply]
        rw [hMPMx]
        exact (isProjection_iff_idem P).mp hPproj.1 (M x)
  · change Module.finrank ℝ (LinearMap.range (evalWord (w.take k))) + k = Module.finrank ℝ V
    exact hrank_take k hk

/-- **Theorem 1 Part 1** (Section 2, p. 1):
Let `S = GenMonoid G` be a finite monoid on `V` (`dim V ≥ 1`) generated by corank-one
projections (with identities allowed in `G`). Put `s = minRank G`.
1. There exists a word `w` in `G` attaining rank `s` of length `dim V - s`, and every word in `G`
   attaining rank `s` (or rank `≤ s`) has length at least `dim V - s`.
2. For every `t` with `s ≤ t ≤ dim V`, there exists a word `w` in `G` of length `dim V - t`
   such that `evalWord w` is an idempotent of rank `t`, and no shorter word in `G` has rank `≤ t`. -/
theorem theorem_1_part_1_optimal_length_and_idempotents
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (_hdim : 1 ≤ Module.finrank ℝ V) :
    (∃ w : List (Module.End ℝ V),
      (∀ P ∈ w, P ∈ G) ∧
      linRank (evalWord w) = minRank G ∧
      w.length + minRank G = Module.finrank ℝ V) ∧
    (∀ w : List (Module.End ℝ V),
      (∀ P ∈ w, P ∈ G) → linRank (evalWord w) = minRank G →
      Module.finrank ℝ V - minRank G ≤ w.length) ∧
    (∀ t : ℕ, minRank G ≤ t → t ≤ Module.finrank ℝ V →
      ∃ w : List (Module.End ℝ V),
        (∀ P ∈ w, P ∈ G) ∧
        w.length + t = Module.finrank ℝ V ∧
        IsProjection (evalWord w) ∧
        linRank (evalWord w) = t ∧
        ∀ w' : List (Module.End ℝ V),
          (∀ P ∈ w', P ∈ G) → linRank (evalWord w') ≤ t → w.length ≤ w'.length) := by
  obtain ⟨w₀, hw₀_mem, hw₀_len, hw₀_rank⟩ := reducible_split_optimal_word hG hfin
  refine ⟨⟨w₀, hw₀_mem, hw₀_rank, hw₀_len⟩,
    fun w hw hmin => minRank_word_length_lower_bound hG hw hmin, ?_⟩
  intro t ht_min ht_dim
  have hpref := prefix_idempotent_of_rank_drop
    (fun P hP => hG P (hw₀_mem P hP))
    (by rw [hw₀_rank]; exact hw₀_len)
  have hk_le : Module.finrank ℝ V - t ≤ w₀.length := by omega
  obtain ⟨hproj, hrank⟩ := hpref (Module.finrank ℝ V - t) hk_le
  refine ⟨w₀.take (Module.finrank ℝ V - t),
    fun P hP => hw₀_mem P (List.mem_of_mem_take hP),
    by rw [List.length_take_of_le hk_le]; omega,
    hproj,
    by omega, ?_⟩
  intro w' hw' hr'
  have hlb := evalWord_rank_lower_bound (fun P hP => hG P (hw' P hP))
  rw [List.length_take_of_le hk_le]
  omega

end Theorem1Part1

section ManuscriptExamples

/-- **Section 4 Fig. 1 Example (`The cyclic alphabet in 𝒜₂`)**:
In `ModelA 2` (acting on the 2-dimensional sum-zero hyperplane of `ℝ³`), supply the cyclic
transfers `1 → 2` (`0 ↦ 1`), `2 → 3` (`1 ↦ 2`), and `3 → 1` (`2 ↦ 0`).
The spanning-tree word `[0 ↦ 1, 1 ↦ 2]` has length `2` and evaluates to `0` (`linRank = 0`),
which is optimal (`minRank = 0`). -/
theorem example_cyclic_A2 :
    let P01 := modelAGen 2 0 1 (by decide)
    let P12 := modelAGen 2 1 2 (by decide)
    let P20 := modelAGen 2 2 0 (by decide)
    let G : Set (Module.End ℝ (SumZero 2)) := {P01, P12, P20}
    IsIrreducibleAct G ∧
    Set.Finite (GenMonoid G : Set (Module.End ℝ (SumZero 2))) ∧
    minRank G = 0 ∧
    evalWord [P01, P12] = 0 ∧
    linRank (evalWord [P01, P12]) = 0 := by
  dsimp only
  set P01 := modelAGen 2 0 1 (by decide)
  set P12 := modelAGen 2 1 2 (by decide)
  set P20 := modelAGen 2 2 0 (by decide)
  set G : Set (Module.End ℝ (SumZero 2)) := {P01, P12, P20}
  have heval0 : evalWord [P01, P12] = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext k
    have hx : x.1 0 + x.1 1 + x.1 2 = 0 := by
      have h := x.2
      change ∑ i : Fin 3, x.1 i = 0 at h
      rw [Fin.sum_univ_three] at h
      linarith
    simp only [evalWord_cons, evalWord_singleton, Module.End.mul_apply, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    fin_cases k <;>
      simp [P01, P12, modelAGen, coordTransferAmb] <;>
      linarith
  have hrank0 : linRank (evalWord [P01, P12]) = 0 := by
    rw [heval0, linRank, LinearMap.range_zero, finrank_bot]
  have hmin0 : minRank G = 0 := by
    have hmem : evalWord [P01, P12] ∈ GenMonoid G := by
      apply evalWord_mem_genMonoid
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> simp [G]
    have hle := minRank_le hmem
    rw [hrank0] at hle
    omega
  have hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ (SumZero 2))) := by
    have hsub : G ⊆ ModelA 2 := by
      rintro P (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
      · exact ⟨2, 0, by decide, rfl⟩
    exact (ModelA_finite 2).subset (Submonoid.closure_mono hsub)
  have hirr : IsIrreducibleAct G := by
    have hdim2 : Module.finrank ℝ (SumZero 2) = 2 := finrank_sumZero 2
    have hnt : Nontrivial (SumZero 2) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
    refine ⟨hnt, fun U hinv => ?_⟩
    by_cases hU0 : U = ⊥
    · exact Or.inl hU0
    right
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    have hmem_v : ∀ P ∈ G, P v ∈ U := fun P hP => hinv P hP (Submodule.mem_map_of_mem hvU)
    have hsum : v.1 0 + v.1 1 + v.1 2 = 0 := by
      have h := v.2
      change ∑ i : Fin 3, v.1 i = 0 at h
      rw [Fin.sum_univ_three] at h
      linarith
    have hvne : v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 ∨ v.1 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      apply Subtype.ext
      ext k
      fin_cases k <;> simp [hall]
    let eDiff : Fin 3 → Fin 3 → SumZero 2 := fun a b =>
      ⟨Pi.single (M := fun _ => ℝ) a 1 - Pi.single (M := fun _ => ℝ) b 1, by
        change ∑ k : Fin 3, (Pi.single (M := fun _ => ℝ) a 1 - Pi.single (M := fun _ => ℝ) b 1) k = 0
        simp [Finset.sum_sub_distrib]⟩
    have hex_single : ∃ (a b : Fin 3), a ≠ b ∧ eDiff a b ∈ U := by
      have h0 : v - P01 v ∈ U := U.sub_mem hvU (hmem_v P01 (by simp [G]))
      have h1 : v - P12 v ∈ U := U.sub_mem hvU (hmem_v P12 (by simp [G]))
      have h2 : v - P20 v ∈ U := U.sub_mem hvU (hmem_v P20 (by simp [G]))
      rcases hvne with hne0 | hne1 | hne2
      · refine ⟨0, 1, by decide, ?_⟩
        convert U.smul_mem (v.1 0)⁻¹ h0 using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P01, modelAGen, coordTransferAmb, hne0]
      · refine ⟨1, 2, by decide, ?_⟩
        convert U.smul_mem (v.1 1)⁻¹ h1 using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P12, modelAGen, coordTransferAmb, hne1]
      · refine ⟨2, 0, by decide, ?_⟩
        convert U.smul_mem (v.1 2)⁻¹ h2 using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P20, modelAGen, coordTransferAmb, hne2]
    have h01 : eDiff 0 1 ∈ U := by
      rcases hex_single with ⟨a, b, hab, hw⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hw
      · have hstep := U.sub_mem hw (hinv P01 (by simp [G]) (Submodule.mem_map_of_mem hw))
        convert hstep using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P01, modelAGen, coordTransferAmb]
      · convert U.neg_mem hw using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff]
      · exact absurd rfl hab
      · have hw' := hinv P20 (by simp [G]) (Submodule.mem_map_of_mem hw)
        convert U.neg_mem hw' using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P20, modelAGen, coordTransferAmb]
      · have hw1 := U.neg_mem hw
        have hstep := U.sub_mem hw1 (hinv P01 (by simp [G]) (Submodule.mem_map_of_mem hw1))
        convert hstep using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P01, modelAGen, coordTransferAmb]
      · have hw1 := U.neg_mem hw
        have hw' := hinv P20 (by simp [G]) (Submodule.mem_map_of_mem hw1)
        convert U.neg_mem hw' using 1
        apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P20, modelAGen, coordTransferAmb]
      · exact absurd rfl hab
    have h12 : eDiff 1 2 ∈ U := by
      have h02 := hinv P12 (by simp [G]) (Submodule.mem_map_of_mem h01)
      convert U.sub_mem h02 h01 using 1
      apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff, P12, modelAGen, coordTransferAmb]
    rw [eq_top_iff]
    intro x _
    have hx : x.1 0 + x.1 1 + x.1 2 = 0 := by
      have h := x.2
      change ∑ i : Fin 3, x.1 i = 0 at h
      rw [Fin.sum_univ_three] at h
      linarith
    have hx_lin : x = x.1 0 • eDiff 0 1 + (-x.1 2) • eDiff 1 2 := by
      apply Subtype.ext; ext k; fin_cases k <;> simp [eDiff] <;> linarith
    rw [hx_lin]
    exact U.add_mem (U.smul_mem _ h01) (U.smul_mem _ h12)
  exact ⟨hirr, hfin, hmin0, heval0, hrank0⟩

/-- **Section 4 p. 6 Reducible Example in `ℬ₂²`**:
Supply the signed transfer `e₂ ↦ -e₁` (`modelB2Transfer 2 1 0 _ (-1)`) and deletion
`e₁ ↦ 0` (`modelB2Deletion 2 0`). They generate a finite monoid with invariant `e₁`-line,
and the application-order word `[e₂ ↦ -e₁, e₁ ↦ 0]` (length `2`) evaluates to `0` (`minRank = 0`). -/
theorem example_reducible_B2 :
    let T21 := modelB2Transfer 2 1 0 (by decide) (-1)
    let D1 := modelB2Deletion 2 0
    let G : Set (Module.End ℝ (Fin 2 → ℝ)) := {T21, D1}
    ¬ IsIrreducibleAct G ∧
    Set.Finite (GenMonoid G : Set (Module.End ℝ (Fin 2 → ℝ))) ∧
    minRank G = 0 ∧
    evalWord [T21, D1] = 0 ∧
    linRank (evalWord [T21, D1]) = 0 := by
  dsimp only
  set T21 := modelB2Transfer 2 1 0 (by decide) (-1)
  set D1 := modelB2Deletion 2 0
  set G : Set (Module.End ℝ (Fin 2 → ℝ)) := {T21, D1}
  have heval0 : evalWord [T21, D1] = 0 := by
    apply LinearMap.ext
    intro x
    ext k
    simp only [evalWord_cons, evalWord_singleton, Module.End.mul_apply, LinearMap.zero_apply,
      Pi.zero_apply]
    fin_cases k <;> simp [T21, D1, modelB2Transfer, modelB2Deletion]
  have hrank0 : linRank (evalWord [T21, D1]) = 0 := by
    rw [heval0, linRank, LinearMap.range_zero, finrank_bot]
  have hmin0 : minRank G = 0 := by
    have hmem : evalWord [T21, D1] ∈ GenMonoid G := by
      apply evalWord_mem_genMonoid
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl <;> simp [G]
    have hle := minRank_le hmem
    rw [hrank0] at hle
    omega
  have hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ (Fin 2 → ℝ))) := by
    have hsub : G ⊆ ModelB2 2 := by
      rintro P (rfl | rfl)
      · exact Or.inr ⟨1, 0, by decide, -1, Or.inr rfl, rfl⟩
      · exact Or.inl ⟨0, rfl⟩
    exact (ModelB2_finite 2).subset (Submonoid.closure_mono hsub)
  have hred : ¬ IsIrreducibleAct G := by
    intro ⟨_, hU⟩
    let L : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {Pi.single 0 1}
    have hLinv : ∀ P ∈ G, Submodule.map P L ≤ L := by
      rintro P hP _ ⟨x, hx, rfl⟩
      change x ∈ L at hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
      rcases hP with rfl | rfl
      · have hT : T21 (c • Pi.single 0 1) = c • Pi.single 0 1 := by
          ext k; fin_cases k <;> simp [T21, modelB2Transfer]
        rw [hT]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
      · have hD : D1 (c • Pi.single 0 1) = 0 := by
          ext k; fin_cases k <;> simp [D1, modelB2Deletion]
        rw [hD]
        exact L.zero_mem
    rcases hU L hLinv with hbot | htop
    · have hmem : (Pi.single 0 1 : Fin 2 → ℝ) ∈ L := Submodule.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := congrFun hmem 0
      simp at h1
    · have hmem : (Pi.single 1 1 : Fin 2 → ℝ) ∈ L := by rw [htop]; trivial
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      have h1 := congrFun hc 1
      simp at h1
  exact ⟨hred, hfin, hmin0, heval0, hrank0⟩

/-- **Section 5 p. 7 Counterexample (3D reducible finite-factors, infinite monoid)**:
In dimension `3`, take
`P = diag(1, 0, 1)` (`1 - (e₂*).smulRight e₂`) and `Q = I - (e₁ + e₂)(e₂* + e₃*)`.
Both are upper-triangular corank-one projections with diagonal `(1, 0, 1)` on the standard
coordinate flag `0 < span{e₀} < span{e₀, e₁} < ℝ³`, so their actions on all three composition
factors are finite, yet `(P * Q * P) ^ n e₃ = e₃ - n • e₁` for all `n : ℕ`, so the generated
monoid `GenMonoid {P, Q}` is infinite! -/
noncomputable def counterexampleP : Module.End ℝ (Fin 3 → ℝ) :=
  1 - (LinearMap.proj 1).smulRight (Pi.single 1 1)

noncomputable def counterexampleQ : Module.End ℝ (Fin 3 → ℝ) :=
  1 - LinearMap.smulRight ((LinearMap.proj 1 : Module.Dual ℝ (Fin 3 → ℝ)) + LinearMap.proj 2)
    (Pi.single 0 1 + Pi.single 1 1)

theorem counterexample_3d_reducible_infinite :
    let G : Set (Module.End ℝ (Fin 3 → ℝ)) := {counterexampleP, counterexampleQ}
    (∀ M ∈ G, IsCorankOneProj M) ∧
    (∃ cs : GCompositionSeries G,
      ∀ i : Fin cs.len,
        let hle := (cs.strictMono (Fin.castSucc_lt_succ (i := i))).le
        let G_i : Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype)) :=
          {R | ∃ (M : Module.End ℝ (Fin 3 → ℝ)) (hM : M ∈ G),
            R = subquotientEnd hle M (cs.inv i.castSucc M hM) (cs.inv i.succ M hM)}
        Set.Finite (GenMonoid G_i : Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype)))) ∧
    (∀ n : ℕ, ((counterexampleP * counterexampleQ * counterexampleP) ^ n) (Pi.single 2 1) =
      Pi.single 2 1 - (n : ℝ) • Pi.single 0 1) ∧
    Set.Infinite (GenMonoid G : Set (Module.End ℝ (Fin 3 → ℝ))) := by
  intro G
  have hP_apply : ∀ x : Fin 3 → ℝ,
      counterexampleP x = fun k => if k = 1 then 0 else x k := by
    intro x
    ext k
    fin_cases k <;> simp [counterexampleP] <;> ring
  have hQ_apply : ∀ x : Fin 3 → ℝ,
      counterexampleQ x = ![x 0 - (x 1 + x 2), -x 2, x 2] := by
    intro x
    ext k
    fin_cases k <;> simp [counterexampleQ] <;> ring
  have hP_proj : IsCorankOneProj counterexampleP := by
    refine ⟨?_, ?_⟩
    · rw [isProjection_iff_idem]
      intro x
      ext k
      fin_cases k <;> simp [hP_apply]
    · have hkerP' : LinearMap.ker counterexampleP = Submodule.span ℝ {Pi.single (1 : Fin 3) (1 : ℝ)} := by
        ext x
        rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
        constructor
        · intro hx
          refine ⟨x 1, ?_⟩
          ext k
          have hk := congrFun hx k
          rw [hP_apply] at hk
          fin_cases k <;> simp at hk ⊢ <;> linarith
        · rintro ⟨c, rfl⟩
          ext k
          rw [hP_apply]
          fin_cases k <;> simp
      rw [hkerP']
      exact finrank_span_singleton (by
        intro h0
        have h1 := congrFun h0 1
        simp at h1)
  have hQ_proj : IsCorankOneProj counterexampleQ := by
    refine ⟨?_, ?_⟩
    · rw [isProjection_iff_idem]
      intro x
      ext k
      fin_cases k <;> simp [hQ_apply] <;> ring
    · have hkerQ : LinearMap.ker counterexampleQ =
          Submodule.span ℝ {Pi.single (0 : Fin 3) (1 : ℝ) + Pi.single 1 1} := by
        ext x
        rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
        constructor
        · intro hx
          have h0 := congrFun hx 0
          have h1 := congrFun hx 1
          have h2 := congrFun hx 2
          rw [hQ_apply] at h0 h1 h2
          simp at h0 h1 h2
          refine ⟨x 1, ?_⟩
          ext k
          fin_cases k <;> simp <;> linarith
        · rintro ⟨c, rfl⟩
          ext k
          rw [hQ_apply]
          fin_cases k <;> simp <;> ring
      rw [hkerQ]
      exact finrank_span_singleton (by
        intro h0
        have h1 := congrFun h0 0
        simp at h1)
  have hG_corank : ∀ M ∈ G, IsCorankOneProj M := by
    intro M hM
    rcases Set.mem_insert_iff.mp hM with rfl | hM'
    · exact hP_proj
    · rw [Set.mem_singleton_iff.mp hM']
      exact hQ_proj
  let U0 : Submodule ℝ (Fin 3 → ℝ) := ⊥
  let U1 : Submodule ℝ (Fin 3 → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) ⊓
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  let U2 : Submodule ℝ (Fin 3 → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
  let U3 : Submodule ℝ (Fin 3 → ℝ) := ⊤
  let flagFn : Fin 4 → Submodule ℝ (Fin 3 → ℝ) := fun k =>
    match k with
    | ⟨0, _⟩ => U0
    | ⟨1, _⟩ => U1
    | ⟨2, _⟩ => U2
    | ⟨3, _⟩ => U3
  have hU01 : U0 < U1 := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, fun h => ?_⟩
    have he0 : (Pi.single 0 1 : Fin 3 → ℝ) ∈ U1 := by simp [U1, LinearMap.mem_ker]
    rw [← h, Submodule.mem_bot] at he0
    have h0 := congrFun he0 0
    simp at h0
  have hU12 : U1 < U2 := by
    rw [lt_iff_le_and_ne]
    refine ⟨inf_le_right, fun h => ?_⟩
    have he1 : (Pi.single 1 1 : Fin 3 → ℝ) ∈ U2 := by simp [U2, LinearMap.mem_ker]
    rw [← h] at he1
    have hmem : (Pi.single 1 1 : Fin 3 → ℝ) ∈ LinearMap.ker (LinearMap.proj 1) := he1.1
    rw [LinearMap.mem_ker] at hmem
    simp at hmem
  have hU23 : U2 < U3 := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_top, fun h => ?_⟩
    have he2 : (Pi.single 2 1 : Fin 3 → ℝ) ∈ U2 := by rw [h]; trivial
    rw [LinearMap.mem_ker] at he2
    simp at he2
  have hstrict : StrictMono flagFn := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · exact hU01
    · exact hU01.trans hU12
    · exact (hU01.trans hU12).trans hU23
    · exact hU12
    · exact hU12.trans hU23
    · exact hU23
  have hinv : ∀ i : Fin 4, ∀ M ∈ G, ∀ x ∈ flagFn i, M x ∈ flagFn i := by
    intro i M hM x hx
    have hMcases : M = counterexampleP ∨ M = counterexampleQ := by
      rcases Set.mem_insert_iff.mp hM with rfl | hM'
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_singleton_iff.mp hM')
    fin_cases i
    · change x ∈ U0 at hx
      rw [Submodule.mem_bot] at hx
      subst hx
      simp [flagFn, U0]
    · change x ∈ U1 at hx
      have hx1 : x 1 = 0 := by simpa [U1, LinearMap.mem_ker] using hx.1
      have hx2 : x 2 = 0 := by simpa [U1, LinearMap.mem_ker] using hx.2
      change M x ∈ U1
      rcases hMcases with rfl | rfl
      · exact ⟨by simp [LinearMap.mem_ker, hP_apply], by simp [LinearMap.mem_ker, hP_apply, hx2]⟩
      · exact ⟨by simp [LinearMap.mem_ker, hQ_apply, hx2], by simp [LinearMap.mem_ker, hQ_apply, hx2]⟩
    · change x ∈ U2 at hx
      have hx2 : x 2 = 0 := by simpa [U2, LinearMap.mem_ker] using hx
      change M x ∈ U2
      rcases hMcases with rfl | rfl
      · simp [U2, LinearMap.mem_ker, hP_apply, hx2]
      · simp [U2, LinearMap.mem_ker, hQ_apply, hx2]
    · trivial
  have hfactor_prop : ∀ i : Fin 3,
      (Module.finrank ℝ (flagFn i.succ ⧸ (flagFn i.castSucc).comap (flagFn i.succ).subtype) = 1 ∧
        Nontrivial (flagFn i.succ ⧸ (flagFn i.castSucc).comap (flagFn i.succ).subtype)) ∧
      (∀ (M : Module.End ℝ (Fin 3 → ℝ)) (hM : M ∈ G),
        subquotientEnd (hstrict (Fin.castSucc_lt_succ (i := i))).le M
          (hinv i.castSucc M hM) (hinv i.succ M hM) =
          if i = 1 then
            (0 : Module.End ℝ (flagFn i.succ ⧸ (flagFn i.castSucc).comap (flagFn i.succ).subtype))
          else 1) := by
    intro i
    fin_cases i
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · let e : flagFn 1 ⧸ (flagFn 0).comap (flagFn 1).subtype →ₗ[ℝ] ℝ :=
          Submodule.liftQ _ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp (flagFn 1).subtype) (by
            intro x hx
            rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
            change x.1 ∈ U0 at hx
            rw [Submodule.mem_bot] at hx
            simp [hx])
        have hinj : Function.Injective e := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro q hq
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            rw [LinearMap.mem_ker] at hq
            simp only [e, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.proj_apply] at hq
            have hx12 : x.1 ∈ U1 := x.2
            have hx1 : x.1 1 = 0 := LinearMap.mem_ker.mp hx12.1
            have hx2 : x.1 2 = 0 := LinearMap.mem_ker.mp hx12.2
            have hx0 : x.1 = 0 := by
              ext k
              fin_cases k <;> simp [hq, hx1, hx2]
            rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
              Submodule.coe_subtype, hx0]
            exact Submodule.zero_mem _
        have hsurj : Function.Surjective e := by
          intro r
          refine ⟨Submodule.Quotient.mk ⟨Pi.single 0 r, by simp [flagFn, U1, LinearMap.mem_ker]⟩, ?_⟩
          simp [e]
        exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq.trans (Module.finrank_self ℝ)
      · refine ⟨⟨Submodule.Quotient.mk ⟨(Pi.single 0 1 : Fin 3 → ℝ), by simp [flagFn, U1, LinearMap.mem_ker]⟩, 0, fun h => ?_⟩⟩
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h
        change (Pi.single 0 1 : Fin 3 → ℝ) ∈ U0 at h
        rw [Submodule.mem_bot] at h
        have h0 := congrFun h 0
        simp at h0
      · intro M hM
        rw [if_neg (by decide)]
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [subquotientEnd_mk, Module.End.one_apply, Submodule.Quotient.eq,
            Submodule.mem_comap, Submodule.coe_subtype]
          have hx12 : x.1 ∈ U1 := x.2
          have hx1 : x.1 1 = 0 := LinearMap.mem_ker.mp hx12.1
          have hx2 : x.1 2 = 0 := LinearMap.mem_ker.mp hx12.2
          change (M x.1 - x.1) ∈ U0
          rw [Submodule.mem_bot, sub_eq_zero]
          rcases Set.mem_insert_iff.mp hM with rfl | hM'
          · ext k; fin_cases k <;> simp [hP_apply, hx1, hx2]
          · rw [Set.mem_singleton_iff.mp hM']
            ext k; fin_cases k <;> simp [hQ_apply, hx1, hx2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · let e : flagFn 2 ⧸ (flagFn 1).comap (flagFn 2).subtype →ₗ[ℝ] ℝ :=
          Submodule.liftQ _ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).comp (flagFn 2).subtype) (by
            intro x hx
            rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
            change x.1 ∈ U1 at hx
            exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx.1))
        have hinj : Function.Injective e := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro q hq
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            rw [LinearMap.mem_ker] at hq
            simp only [e, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.proj_apply] at hq
            have hx2 : x.1 ∈ U2 := x.2
            have hx2' : x.1 2 = 0 := LinearMap.mem_ker.mp hx2
            rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
              Submodule.coe_subtype]
            change x.1 ∈ U1
            exact ⟨LinearMap.mem_ker.mpr hq, LinearMap.mem_ker.mpr hx2'⟩
        have hsurj : Function.Surjective e := by
          intro r
          refine ⟨Submodule.Quotient.mk ⟨Pi.single 1 r, by simp [flagFn, U2, LinearMap.mem_ker]⟩, ?_⟩
          simp [e]
        exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq.trans (Module.finrank_self ℝ)
      · refine ⟨⟨Submodule.Quotient.mk ⟨(Pi.single 1 1 : Fin 3 → ℝ), by simp [flagFn, U2, LinearMap.mem_ker]⟩, 0, fun h => ?_⟩⟩
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h
        change (Pi.single 1 1 : Fin 3 → ℝ) ∈ U1 at h
        have h1 : (Pi.single 1 1 : Fin 3 → ℝ) 1 = 0 := LinearMap.mem_ker.mp h.1
        simp at h1
      · intro M hM
        simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [subquotientEnd_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
            Submodule.mem_comap, Submodule.coe_subtype]
          have hx2m : x.1 ∈ U2 := x.2
          have hx2 : x.1 2 = 0 := LinearMap.mem_ker.mp hx2m
          change M x.1 ∈ U1
          rcases Set.mem_insert_iff.mp hM with rfl | hM'
          · exact ⟨by simp [LinearMap.mem_ker, hP_apply], by simp [LinearMap.mem_ker, hP_apply, hx2]⟩
          · rw [Set.mem_singleton_iff.mp hM']
            exact ⟨by simp [LinearMap.mem_ker, hQ_apply, hx2], by simp [LinearMap.mem_ker, hQ_apply, hx2]⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · let e : flagFn 3 ⧸ (flagFn 2).comap (flagFn 3).subtype →ₗ[ℝ] ℝ :=
          Submodule.liftQ _ ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp (flagFn 3).subtype) (by
            intro x hx
            rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
            change x.1 ∈ U2 at hx
            exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hx))
        have hinj : Function.Injective e := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro q hq
          induction q using Submodule.Quotient.induction_on with
          | _ x =>
            rw [LinearMap.mem_ker] at hq
            simp only [e, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.coe_subtype,
              LinearMap.proj_apply] at hq
            rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
              Submodule.coe_subtype]
            change x.1 ∈ U2
            exact LinearMap.mem_ker.mpr hq
        have hsurj : Function.Surjective e := by
          intro r
          refine ⟨Submodule.Quotient.mk ⟨Pi.single 2 r, trivial⟩, ?_⟩
          simp [e]
        exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq.trans (Module.finrank_self ℝ)
      · refine ⟨⟨Submodule.Quotient.mk ⟨(Pi.single 2 1 : Fin 3 → ℝ), trivial⟩, 0, fun h => ?_⟩⟩
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at h
        change (Pi.single 2 1 : Fin 3 → ℝ) ∈ U2 at h
        have h2 : (Pi.single 2 1 : Fin 3 → ℝ) 2 = 0 := LinearMap.mem_ker.mp h
        simp at h2
      · intro M hM
        rw [if_neg (by decide)]
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | _ x =>
          rw [subquotientEnd_mk, Module.End.one_apply, Submodule.Quotient.eq,
            Submodule.mem_comap, Submodule.coe_subtype]
          change (M x.1 - x.1) ∈ U2
          rw [LinearMap.mem_ker, map_sub, LinearMap.proj_apply, LinearMap.proj_apply]
          rcases Set.mem_insert_iff.mp hM with rfl | hM'
          · rw [hP_apply]
            simp
          · rw [Set.mem_singleton_iff.mp hM']
            have h2 : counterexampleQ x.1 2 = x.1 2 := by rw [hQ_apply]; rfl
            rw [h2, sub_self]
  let cs : GCompositionSeries G :=
    { len := 3
      flag := flagFn
      bot_eq := rfl
      top_eq := rfl
      strictMono := hstrict
      inv := hinv
      factor_irred := fun i => by
        have hprop := hfactor_prop i
        have : Nontrivial (flagFn i.succ ⧸ (flagFn i.castSucc).comap (flagFn i.succ).subtype) :=
          hprop.1.2
        exact isIrreducibleAct_dim_one hprop.1.1 _ }
  have hcs_fin : ∀ i : Fin cs.len,
      let hle := (cs.strictMono (Fin.castSucc_lt_succ (i := i))).le
      let G_i : Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype)) :=
        {R | ∃ (M : Module.End ℝ (Fin 3 → ℝ)) (hM : M ∈ G),
          R = subquotientEnd hle M (cs.inv i.castSucc M hM) (cs.inv i.succ M hM)}
      Set.Finite (GenMonoid G_i : Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype))) := by
    intro i
    dsimp only
    have hprop := hfactor_prop i
    have hsub : (GenMonoid {R | ∃ (M : Module.End ℝ (Fin 3 → ℝ)) (hM : M ∈ G),
        R = subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := i))).le M
          (cs.inv i.castSucc M hM) (cs.inv i.succ M hM)} :
        Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype))) ⊆
        ({0, 1} : Set (Module.End ℝ (cs.flag i.succ ⧸ (cs.flag i.castSucc).comap (cs.flag i.succ).subtype))) := by
      intro R hR
      obtain ⟨w, hw, rfl⟩ := exists_word_of_mem_genMonoid hR
      clear hR
      induction w with
      | nil =>
        right; rfl
      | cons A w' ih =>
        have hA := hw A List.mem_cons_self
        have hw' := ih (fun B hB => hw B (List.mem_cons_of_mem _ hB))
        obtain ⟨M, hM, rfl⟩ := hA
        have hA_val := hprop.2 M hM
        rw [evalWord_cons]
        by_cases hi : i = 1
        · simp only [hi, ↓reduceIte] at hA_val
          change subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := i))).le M
            (cs.inv i.castSucc M hM) (cs.inv i.succ M hM) = 0 at hA_val
          rw [hA_val, mul_zero]
          left; rfl
        · simp only [hi, ↓reduceIte] at hA_val
          change subquotientEnd (cs.strictMono (Fin.castSucc_lt_succ (i := i))).le M
            (cs.inv i.castSucc M hM) (cs.inv i.succ M hM) = 1 at hA_val
          rw [hA_val, mul_one]
          exact hw'
    exact (Set.Finite.insert 0 (Set.finite_singleton 1)).subset hsub
  have hPQP_step : ∀ a b : ℝ,
      (counterexampleP * counterexampleQ * counterexampleP)
        (a • Pi.single 0 1 + b • Pi.single 2 1) =
        (a - b) • Pi.single 0 1 + b • Pi.single 2 1 := by
    intro a b
    ext k
    simp only [Module.End.mul_apply, hP_apply, hQ_apply]
    fin_cases k <;> simp <;> ring
  have hPQP_pow : ∀ n : ℕ,
      ((counterexampleP * counterexampleQ * counterexampleP) ^ n) (Pi.single 2 1) =
        Pi.single 2 1 - (n : ℝ) • Pi.single 0 1 := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      have heq1 : Pi.single (2 : Fin 3) (1 : ℝ) - (n : ℝ) • Pi.single 0 1 =
          (-(n : ℝ)) • Pi.single 0 1 + (1 : ℝ) • Pi.single 2 1 := by
        ext k; fin_cases k <;> simp <;> ring
      rw [heq1, hPQP_step]
      ext k
      fin_cases k <;> simp <;> ring
  have hinf : Set.Infinite (GenMonoid G : Set (Module.End ℝ (Fin 3 → ℝ))) := by
    have hP_mem : counterexampleP ∈ GenMonoid G := by
      rw [← evalWord_singleton counterexampleP]
      exact evalWord_mem_genMonoid (fun M hM => by rw [List.mem_singleton.mp hM]; exact Set.mem_insert _ _)
    have hQ_mem : counterexampleQ ∈ GenMonoid G := by
      rw [← evalWord_singleton counterexampleQ]
      exact evalWord_mem_genMonoid (fun M hM => by
        rw [List.mem_singleton.mp hM]; exact Set.mem_insert_of_mem _ rfl)
    have hPQP_mem : counterexampleP * counterexampleQ * counterexampleP ∈ GenMonoid G :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hP_mem hQ_mem) hP_mem
    have hrange_sub : Set.range (fun n : ℕ => (counterexampleP * counterexampleQ * counterexampleP) ^ n) ⊆
        (GenMonoid G : Set (Module.End ℝ (Fin 3 → ℝ))) := by
      rintro _ ⟨n, rfl⟩
      exact Submonoid.pow_mem (GenMonoid G) hPQP_mem n
    have hinj : Function.Injective (fun n : ℕ => (counterexampleP * counterexampleQ * counterexampleP) ^ n) := by
      intro m n hmn
      have hv := congrArg (fun M : Module.End ℝ (Fin 3 → ℝ) => (M (Pi.single 2 1)) 0) hmn
      rw [hPQP_pow m, hPQP_pow n] at hv
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2), zero_sub, neg_inj, mul_one] at hv
      exact Nat.cast_injective hv
    exact (Set.infinite_range_of_injective hinj).mono hrange_sub
  exact ⟨hG_corank, ⟨cs, hcs_fin⟩, hPQP_pow, hinf⟩

end ManuscriptExamples

end RealCorankOneMonoids

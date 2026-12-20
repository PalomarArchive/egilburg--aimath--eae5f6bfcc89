module

public import RealCorankOneMonoids.NC2ParamGen

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

@[reducible] def sptW (n : ℕ) : ℕ := Nat.log 2 (n + 2) + 1

@[reducible] def sparseSptOut (m : ℕ) : ℕ :=
  m * sptW m + m * sptW m + m * m

/-! ### Private Logspace & Graph Helpers -/

private lemma ls_ifLt {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p < b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifLt a b f g ha hb hf hg

private lemma ls_ifEq {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p = b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifEq a b f g ha hb hf hg

private lemma ls_bitTest {k : ℕ} {t s : ℕ → (Fin k → ℕ) → ℕ}
    (ht : IsLogspaceComputableFn k t) (hs : IsLogspaceComputableFn k s) :
    IsLogspaceComputableFn k (fun n p => (t n p / 2 ^ s n p) % 2) :=
  isLogspaceComputableFn_bitTest t s ht hs

private lemma sptW_le (n : ℕ) : sptW n ≤ n + 2 := by
  dsimp only [sptW]
  have h1 : Nat.log 2 (n + 2) < 2 ^ Nat.log 2 (n + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  omega

private lemma scArray_eval_1 {ni k : ℕ} (f : Fin k → SC ni 1)
    (x : Fin (scCastOut (mul_one k) (scArray ni 1 k f)).c.numInputs → Bool)
    (o : Fin (scCastOut (mul_one k) (scArray ni 1 k f)).c.numOutputs)
    (ho : o.1 < k) :
    (scCastOut (mul_one k) (scArray ni 1 k f)).c.eval x o =
      (f ⟨o.1, ho⟩).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (f ⟨o.1, ho⟩).hIn) (scArray ni 1 k f).hIn.symm⟩)
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (f ⟨o.1, ho⟩).hOut.symm⟩ := by
  refine (scCastOut_eval _ _ _ _).trans ((scArray_eval _ _ _ _ _ _).trans ?_)
  have hlt : o.1 < k * 1 := Nat.lt_of_lt_of_eq o.2 (scArray ni 1 k f).hOut
  have hidx : (⟨o.1 / 1, div_lt_of_lt_mul_left hlt⟩ : Fin k) = ⟨o.1, ho⟩ := Fin.ext (Nat.div_one o.1)
  exact boolCircuit_eval_congr (congrArg (fun idx => (f idx).c) hidx) _ _
    (fun _ _ _ => rfl) _ _ (Nat.mod_one o.1)

private lemma scArray_eval_w {ni w k : ℕ} (hw : 0 < w) (f : Fin k → SC ni w)
    (x : Fin (scArray ni w k f).c.numInputs → Bool) (y : Fin k) (b : Fin w) :
    (scArray ni w k f).c.eval x
      ⟨y.1 * w + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (scArray ni w k f).hOut.symm⟩ =
      (f y).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (f y).hIn) (scArray ni w k f).hIn.symm⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (f y).hOut.symm⟩ := by
  refine (scArray_eval _ _ _ _ _ _).trans ?_
  have hdiv : (y.1 * w + b.1) / w = y.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt b.2, zero_add]
  have hmod : (y.1 * w + b.1) % w = b.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have hidx : (⟨(y.1 * w + b.1) / w, div_lt_of_lt_mul_left (mul_add_lt_mul_left y.2 b.2)⟩ : Fin k) = y :=
    Fin.ext hdiv
  exact boolCircuit_eval_congr (congrArg (fun idx => (f idx).c) hidx) _ _
    (fun _ _ _ => rfl) _ _ hmod

private lemma scShare_eval_left {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin (scShare a b).c.numInputs → Bool) (o : Fin (scShare a b).c.numOutputs)
    (ho : o.1 < no₁) :
    (scShare a b).c.eval x o =
      a.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 a.hIn) (scShare a b).hIn.symm⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq ho a.hOut.symm⟩ := by
  refine (scShare_eval a b x o).trans ?_
  rw [dif_pos ho]

private lemma scShare_eval_right {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin (scShare a b).c.numInputs → Bool) (o : Fin (scShare a b).c.numOutputs)
    (ho : ¬ o.1 < no₁) :
    (scShare a b).c.eval x o =
      b.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 b.hIn) (scShare a b).hIn.symm⟩)
        ⟨o.1 - no₁, by
          have hlt : o.1 < no₁ + no₂ := Nat.lt_of_lt_of_eq o.2 (scShare a b).hOut
          rw [b.hOut]; omega⟩ := by
  refine (scShare_eval a b x o).trans ?_
  rw [dif_neg ho]

private lemma scTripleAnd_eval {ni : ℕ} (a b c : SC ni 1)
    (x : Fin ni → Bool) :
    let triple := scCastOut (by decide : 1 + (1 + 1) = 3) (scShare a (scShare b c))
    let all := scPipeDirect triple
      (scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))
    all.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 all.hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one all.hOut.symm⟩ = true ↔
    a.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 a.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one a.hOut.symm⟩ = true ∧
    b.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one b.hOut.symm⟩ = true ∧
    c.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 c.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one c.hOut.symm⟩ = true := by
  intro triple all
  refine (Iff.of_eq (congrArg (· = true) (scPipeDirect_eval triple _ _ _))).trans ?_
  refine (balancedBoolTreeCircuit_eval 3 false _ _).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hev0 : ∀ (i : Fin (balancedBoolTreeCircuit 3 false).numInputs), i.1 = 0 →
      triple.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 all.hIn⟩)
        ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs 3 false)) triple.hOut.symm⟩ =
      a.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 a.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one a.hOut.symm⟩ := by
    intro i hi
    refine (scCastOut_eval _ _ _ _).trans ((scShare_eval_left a (scShare b c) _ _ (by dsimp only; omega)).trans ?_)
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)
  have hev1 : ∀ (i : Fin (balancedBoolTreeCircuit 3 false).numInputs), i.1 = 1 →
      triple.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 all.hIn⟩)
        ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs 3 false)) triple.hOut.symm⟩ =
      b.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 b.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one b.hOut.symm⟩ := by
    intro i hi
    refine (scCastOut_eval _ _ _ _).trans ((scShare_eval_right a (scShare b c) _ _ (by dsimp only; omega)).trans ?_)
    refine (scShare_eval_left b c _ _ (by dsimp only; omega)).trans ?_
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)
  have hev2 : ∀ (i : Fin (balancedBoolTreeCircuit 3 false).numInputs), i.1 = 2 →
      triple.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 all.hIn⟩)
        ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs 3 false)) triple.hOut.symm⟩ =
      c.c.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 c.hIn⟩) ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one c.hOut.symm⟩ := by
    intro i hi
    refine (scCastOut_eval _ _ _ _).trans ((scShare_eval_right a (scShare b c) _ _ (by dsimp only; omega)).trans ?_)
    refine (scShare_eval_right b c _ _ (by dsimp only; omega)).trans ?_
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)
  constructor
  · intro hall
    exact ⟨(hev0 _ rfl).symm.trans (hall ⟨0, by rw [balancedBoolTreeCircuit_numInputs]; decide⟩),
      (hev1 _ rfl).symm.trans (hall ⟨1, by rw [balancedBoolTreeCircuit_numInputs]; decide⟩),
      (hev2 _ rfl).symm.trans (hall ⟨2, by rw [balancedBoolTreeCircuit_numInputs]; decide⟩)⟩
  · rintro ⟨ha, hb, hc⟩ i
    have hi3 : i.1 < 3 := Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs 3 false)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi3) with hlt | h2
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt0 | h1
      · exact (hev0 i (Nat.lt_one_iff.mp hlt0)).trans ha
      · exact (hev1 i h1).trans hb
    · exact (hev2 i h2).trans hc

private lemma boolMatPow_succ_right {n : ℕ} (A : Fin n → Fin n → Bool) (t : ℕ) (x y : Fin n) :
    boolMatPow A (t + 1) x y = true ↔ ∃ p : Fin n, boolMatPow A t x p = true ∧ A p y = true := by
  induction t generalizing x with
  | zero =>
    simp only [boolMatPow, boolMatMul, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hxk, rfl⟩; exact ⟨x, rfl, hxk⟩
    · rintro ⟨p, rfl, hpy⟩; exact ⟨y, hpy, rfl⟩
  | succ t ih =>
    have hstep : boolMatPow A (t + 2) x y = true ↔ ∃ k : Fin n, A x k = true ∧ boolMatPow A (t + 1) k y = true := by
      conv_lhs => rw [show t + 2 = (t + 1) + 1 from rfl, boolMatPow]
      simp only [boolMatMul, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
    rw [hstep]
    constructor
    · rintro ⟨k, hxk, hky⟩
      obtain ⟨p, hkp, hpy⟩ := (ih k).mp hky
      refine ⟨p, ?_, hpy⟩
      conv_lhs => rw [boolMatPow]
      simp only [boolMatMul, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
      exact ⟨k, hxk, hkp⟩
    · rintro ⟨p, hxp, hpy⟩
      conv_lhs at hxp => rw [boolMatPow]
      simp only [boolMatMul, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hxp
      obtain ⟨k, hxk, hkp⟩ := hxp
      exact ⟨k, hxk, (ih k).mpr ⟨p, hkp, hpy⟩⟩

private lemma diReach_iff_exists_boolMatPow_lt {n : ℕ} (A : Fin n → Fin n → Bool) (x y : Fin n) :
    DiReach (fun a b => A a b = true) x y ↔ ∃ t : Fin n, boolMatPow A t.1 x y = true := by
  constructor
  · intro h
    have hex : ∃ t : ℕ, boolMatPow A t x y = true := by
      induction h with
      | refl => exact ⟨0, by simp [boolMatPow]⟩
      | @tail b c _ hbc ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, (boolMatPow_succ_right A t x c).mpr ⟨b, ht, hbc⟩⟩
    classical
    let t0 := Nat.find hex
    have ht0 : boolMatPow A t0 x y = true := Nat.find_spec hex
    have hmin : ∀ s < t0, boolMatPow A s x y = false := fun s hs => by
      cases h : boolMatPow A s x y
      · rfl
      · exact absurd h (by intro h'; exact Nat.find_min hex hs h')
    have ht0_lt : t0 < n := by
      have hwalk : ∀ m (u v : Fin n), boolMatPow A m u v = true →
          ∃ f : Fin (m + 1) → Fin n, f 0 = u ∧ f ⟨m, Nat.lt_succ_self m⟩ = v ∧
            ∀ k : Fin m, A (f ⟨k.1, by omega⟩) (f ⟨k.1 + 1, by omega⟩) = true := by
        intro m
        induction m with
        | zero =>
          intro u v huv
          simp only [boolMatPow, decide_eq_true_eq] at huv
          subst huv
          exact ⟨fun _ => u, rfl, rfl, fun k => Fin.elim0 k⟩
        | succ m ih =>
          intro u v huv
          obtain ⟨p, hup, hpv⟩ := (boolMatPow_succ_right A m u v).mp huv
          obtain ⟨f, hf0, hfm, hstep⟩ := ih u p hup
          refine ⟨fun i => if hi : i.1 ≤ m then f ⟨i.1, by omega⟩ else v, ?_, ?_, ?_⟩
          · simp [hf0]
          · simp
          · intro k
            by_cases hk : k.1 < m
            · have hk1 : k.1 + 1 ≤ m := by omega
              simp only [show k.1 ≤ m by omega, ↓reduceDIte, hk1]
              exact hstep ⟨k.1, hk⟩
            · have hkm : k.1 = m := by omega
              simp only [show k.1 ≤ m by omega, ↓reduceDIte, show ¬ k.1 + 1 ≤ m by omega]
              have hfk : f ⟨k.1, by omega⟩ = p := by
                convert hfm using 2; ext; exact hkm
              rw [hfk]; exact hpv
      have hsubwalk : ∀ (f : Fin (t0 + 1) → Fin n),
          (∀ k : Fin t0, A (f ⟨k.1, by omega⟩) (f ⟨k.1 + 1, by omega⟩) = true) →
          ∀ i j : Fin (t0 + 1), i.1 ≤ j.1 → boolMatPow A (j.1 - i.1) (f i) (f j) = true := by
        intro f hf i j hij
        have hlen : ∀ d (i : Fin (t0 + 1)) (hd : i.1 + d < t0 + 1),
            boolMatPow A d (f i) (f ⟨i.1 + d, hd⟩) = true := by
          intro d
          induction d with
          | zero => intro i hd; simp [boolMatPow]
          | succ d ih =>
            intro i hd
            exact (boolMatPow_succ_right A d _ _).mpr
              ⟨f ⟨i.1 + d, by omega⟩, ih i (by omega), hf ⟨i.1 + d, by omega⟩⟩
        have h := hlen (j.1 - i.1) i (by omega)
        have hfj : f ⟨i.1 + (j.1 - i.1), by omega⟩ = f j := congrArg f (Fin.ext (by dsimp only; omega))
        rw [← hfj]; exact h
      have hmul_pow : ∀ s1 s2 (u v w : Fin n),
          boolMatPow A s1 u v = true → boolMatPow A s2 v w = true → boolMatPow A (s1 + s2) u w = true := by
        intro s1 s2; induction s2 with
        | zero => intro u v w h1 h2; simp only [boolMatPow, decide_eq_true_eq] at h2; subst h2; simpa using h1
        | succ s2 ih =>
          intro u v w h1 h2
          obtain ⟨p, hvp, hpw⟩ := (boolMatPow_succ_right A s2 v w).mp h2
          exact (boolMatPow_succ_right A (s1 + s2) u w).mpr ⟨p, ih u v p h1 hvp, hpw⟩
      obtain ⟨f, hf0, hft, hstep⟩ := hwalk t0 x y ht0
      have hno_lt : ∀ i j : Fin (t0 + 1), i.1 < j.1 → f i = f j → False := by
        intro i j hlt hij
        have h1 : boolMatPow A i.1 x (f i) = true := by
          have := hsubwalk f hstep 0 i (Nat.zero_le _); simpa [hf0] using this
        have h2 : boolMatPow A (t0 - j.1) (f j) y = true := by
          have := hsubwalk f hstep j ⟨t0, Nat.lt_succ_self t0⟩ (Nat.le_of_lt_succ j.2)
          simpa [hft] using this
        rw [← hij] at h2
        have hshort := hmul_pow i.1 (t0 - j.1) x (f i) y h1 h2
        have hlt_t0 : i.1 + (t0 - j.1) < t0 := by omega
        rw [hmin _ hlt_t0] at hshort; cases hshort
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hno_lt i j hlt hij
        · exact hno_lt j i hgt hij.symm
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hcard
      omega
    exact ⟨⟨t0, ht0_lt⟩, ht0⟩
  · rintro ⟨t, ht⟩
    have hto : ∀ m u v, boolMatPow A m u v = true → DiReach (fun a b => A a b = true) u v := by
      intro m; induction m with
      | zero => intro u v h; simp only [boolMatPow, decide_eq_true_eq] at h; subst h; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro u v h
        obtain ⟨p, hup, hpv⟩ := (boolMatPow_succ_right A m u v).mp h
        exact Relation.ReflTransGen.tail (ih u p hup) hpv
    exact hto t.1 x y ht

/-! ### Stage 1: BFS Distance Circuit (`sptDistSC`) -/

def sptPowsSC (n : ℕ) : SC (n * n + n) ((n + 1) * (n * n)) :=
  scPipeDirect
    (scWire (n * n + n) (n * n) fun i => ⟨i.1, by omega⟩)
    (scOf (boolMatPowBatchCircuit n) (boolMatPowBatchCircuit_numInputs n) (boolMatPowBatchCircuit_numOutputs n))

private lemma sptPowsSC_size (n : ℕ) :
    (sptPowsSC n).c.size = n * n + (boolMatPowBatchCircuit n).size := by
  dsimp only [sptPowsSC]; rw [scPipeDirect_size, scWire_size]; rfl

private lemma sptPowsSC_depth (n : ℕ) :
    (sptPowsSC n).c.circuitDepth ≤ 1 + (boolMatPowBatchCircuit n).circuitDepth := by
  dsimp only [sptPowsSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scWire_depth]; dsimp only [scOf]; omega

private lemma sptPowsSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (t r y : Fin n) :
    (sptPowsSC n).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptPowsSC n).hIn⟩)
      ⟨t.1 * (n * n) + (r.1 * n + y.1), Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_le (mul_add_lt_mul_left t.2 (mul_add_lt_mul_left r.2 y.2))
          (Nat.mul_le_mul_right (n * n) (Nat.le_add_right n 1)))
        (sptPowsSC n).hOut.symm⟩ = boolMatPow adj t.1 r y := by
  dsimp only [sptPowsSC]
  refine (scPipeDirect_eval _ _ _ _).trans ?_
  have hbmp := (boolMatPowBatchCircuit_correct_and_uniform.1 n adj
    (fun u => x ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.le_add_right _ n)⟩) hadj).1 t r y
  refine (boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ (by dsimp only; omega)).trans hbmp
  exact scWire_eval _ _ _

private lemma sptPowsSC_gen {k : ℕ} (m : ℕ → (Fin k → ℕ) → ℕ) (hm : IsLogspaceComputableFn k m) :
    HasParamDirectCircuitGen k (fun n p => (sptPowsSC (m n p)).c) := by
  dsimp only [sptPowsSC]
  refine scPipeDirect_hasParamDirectGen
    (fun n p => scWire (m n p * m n p + m n p) (m n p * m n p) fun i => ⟨i.1, by omega⟩)
    (fun n p => scOf (boolMatPowBatchCircuit (m n p)) (boolMatPowBatchCircuit_numInputs _) (boolMatPowBatchCircuit_numOutputs _))
    ?_ (boolMatPowBatchCircuit_hasParamDirectGen_param m hm)
  refine wirePermCircuit_hasParamDirectGen (fun n p => m n p * m n p + m n p) (fun n p => m n p * m n p) _
    (ls_add (ls_mul hm hm) hm) (ls_mul hm hm) ?_
  have hi := ls_proj (k := k + 1) (Fin.last k)
  have hnn := isLogspaceComputableFn_weakenLast (ls_mul hm hm)
  refine isLogspaceComputableFn_congr (fun n a => ?_) (ls_ifLt hi hnn hi (ls_const 0))
  dsimp only; split_ifs <;> rfl

def sptPerRCellSC (n : ℕ) (y t r : Fin n) : SC (n * n + n) 1 :=
  scPipe
    (scShare (scWire (n * n + n) 1 fun _ => ⟨n * n + r.1, by omega⟩) (sptPowsSC n))
    (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    (fun i =>
      if i.1 = 0 then ⟨0, by omega⟩
      else ⟨1 + (t.1 * (n * n) + (r.1 * n + y.1)), by
        have hlt := Nat.lt_of_lt_of_le (mul_add_lt_mul_left t.2 (mul_add_lt_mul_left r.2 y.2))
          (Nat.mul_le_mul_right (n * n) (Nat.le_add_right n 1))
        omega⟩)

private lemma sptPerRCellSC_size (n : ℕ) (y t r : Fin n) :
    (sptPerRCellSC n y t r).c.size = 1 + (sptPowsSC n).c.size + 3 := by
  dsimp only [sptPerRCellSC]
  rw [scPipe_size, scShare_size, scWire_size]; exact rfl

private lemma sptPerRCellSC_depth (n : ℕ) (y t r : Fin n) :
    (sptPerRCellSC n y t r).c.circuitDepth ≤ (sptPowsSC n).c.circuitDepth + 2 := by
  dsimp only [sptPerRCellSC]
  refine le_trans (scPipe_depth _ _ _) ?_
  dsimp only [scOf]
  have h2 := scShare_depth (scWire (n * n + n) 1 fun _ => ⟨n * n + r.1, by omega⟩) (sptPowsSC n)
  rw [scWire_depth, Nat.zero_max] at h2
  have h3 := bitwiseOpCircuit_circuitDepth 1 true
  omega

private lemma sptPerRCellSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y t r : Fin n) :
    (sptPerRCellSC n y t r).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptPerRCellSC n y t r).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptPerRCellSC n y t r).hOut.symm⟩ =
      (decide (r = root) && boolMatPow adj t.1 r y) := by
  dsimp only [sptPerRCellSC]
  refine (scPipe_eval _ _ _ _ _).trans ?_
  refine (bitwiseOpCircuit_eval 1 true _ _).trans ?_
  simp only [↓reduceIte, Nat.add_zero]
  congr 1
  · refine (scShare_eval _ _ _ _).trans ?_
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    refine (scWire_eval _ _ _).trans ?_
    exact hroot r
  · refine (scShare_eval _ _ _ _).trans ?_
    simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte,
      show ¬ (1 + (t.1 * (n * n) + (r.1 * n + y.1)) < 1) by omega, ↓reduceDIte]
    have hp := sptPowsSC_eval n adj x hadj t r y
    exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)).trans hp

private lemma sptPerRCellSC_gen {k : ℕ} (m y t r : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y)
    (ht : IsLogspaceComputableFn k t) (hr : IsLogspaceComputableFn k r)
    (hy_lt : ∀ n p, y n p < m n p) (ht_lt : ∀ n p, t n p < m n p) (hr_lt : ∀ n p, r n p < m n p) :
    HasParamDirectCircuitGen k (fun n p =>
      (sptPerRCellSC (m n p) ⟨y n p, hy_lt n p⟩ ⟨t n p, ht_lt n p⟩ ⟨r n p, hr_lt n p⟩).c) := by
  dsimp only [sptPerRCellSC]
  have hrootR : HasParamDirectCircuitGen k (fun n p =>
      (scWire (m n p * m n p + m n p) 1 fun _ => ⟨m n p * m n p + r n p, by have := hr_lt n p; omega⟩).c) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => m n p * m n p + m n p) (fun _ _ => 1) _
      (ls_add (ls_mul hm hm) hm) (ls_const 1) ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    have hnn := isLogspaceComputableFn_weakenLast (ls_mul hm hm)
    have hr_w := isLogspaceComputableFn_weakenLast hr
    refine isLogspaceComputableFn_congr (fun n a => ?_) (ls_ifLt hi (ls_const 1) (ls_add hnn hr_w) (ls_const 0))
    dsimp only; split_ifs <;> rfl
  refine scPipe_hasParamDirectGen
    (fun n p => scShare (scWire (m n p * m n p + m n p) 1 fun _ => ⟨m n p * m n p + r n p, by have := hr_lt n p; omega⟩) (sptPowsSC (m n p)))
    (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    _
    (scShare_hasParamDirectGen _ _ hrootR (sptPowsSC_gen m hm))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hi := ls_proj (k := k + 1) (Fin.last k)
  have hm_w := isLogspaceComputableFn_weakenLast hm
  have hy_w := isLogspaceComputableFn_weakenLast hy
  have ht_w := isLogspaceComputableFn_weakenLast ht
  have hr_w := isLogspaceComputableFn_weakenLast hr
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ls_ifLt hi (ls_const 2)
      (ls_ifEq hi (ls_const 0) (ls_const 0)
        (ls_add (ls_const 1) (ls_add (ls_mul ht_w (ls_mul hm_w hm_w)) (ls_add (ls_mul hr_w hm_w) hy_w))))
      (ls_const 0))
  dsimp only; split_ifs <;> rfl

def sptReachTSC (n : ℕ) (y t : Fin n) : SC (n * n + n) 1 :=
  scPipeDirect
    (scCastOut (mul_one n) (scArray (n * n + n) 1 n fun r => sptPerRCellSC n y t r))
    (scOf (balancedBoolTreeCircuit n true) (balancedBoolTreeCircuit_numInputs n true) (balancedBoolTreeCircuit_numOutputs n true))

private lemma sptReachTSC_size (n : ℕ) (y t : Fin n) :
    (sptReachTSC n y t).c.size ≤ n * (1 + (sptPowsSC n).c.size + 3 + 1) + 4 * (n + 1) := by
  dsimp only [sptReachTSC]
  rw [scPipeDirect_size, scCastOut_size]
  have h1 := scArray_size_le (n * n + n) 1 n (fun r => sptPerRCellSC n y t r)
    (1 + (sptPowsSC n).c.size + 3) (fun r => le_of_eq (sptPerRCellSC_size n y t r))
  have h2 := balancedBoolTreeCircuit_size n true
  dsimp only [scOf]; omega

private lemma sptReachTSC_depth (n : ℕ) (y t : Fin n) :
    (sptReachTSC n y t).c.circuitDepth ≤ (sptPowsSC n).c.circuitDepth + Nat.log 2 (n + 1) + 5 := by
  dsimp only [sptReachTSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  have h2 := scArray_depth_le (n * n + n) 1 n (fun r => sptPerRCellSC n y t r)
    ((sptPowsSC n).c.circuitDepth + 2) (fun r => sptPerRCellSC_depth n y t r)
  have h3 := balancedBoolTreeCircuit_circuitDepth n true
  omega

private lemma sptReachTSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y t : Fin n) :
    (sptReachTSC n y t).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptReachTSC n y t).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptReachTSC n y t).hOut.symm⟩ =
      boolMatPow adj t.1 root y := by
  dsimp only [sptReachTSC]
  refine (scPipeDirect_eval _ _ _ _).trans ?_
  rw [Bool.eq_iff_iff]
  refine (balancedBoolTreeCircuit_eval n true _ _).trans ?_
  simp only [↓reduceIte]
  constructor
  · rintro ⟨r, hr⟩
    have hr_lt : r.1 < n := Nat.lt_of_lt_of_eq r.2 (balancedBoolTreeCircuit_numInputs n true)
    have hr1 := (scArray_eval_1 (fun r => sptPerRCellSC n y t r) _ _ hr_lt).symm.trans hr
    have hr' := (sptPerRCellSC_eval n adj root x hadj hroot y t ⟨r.1, hr_lt⟩).symm.trans hr1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
    rw [← hr'.1]; exact hr'.2
  · intro hbm
    refine ⟨⟨root.1, by rw [balancedBoolTreeCircuit_numInputs]; exact root.2⟩, ?_⟩
    refine (scArray_eval_1 (fun r => sptPerRCellSC n y t r) _ _ root.2).trans ?_
    refine (sptPerRCellSC_eval n adj root x hadj hroot y t root).trans ?_
    simp [hbm]

private lemma sptReachTSC_gen {k : ℕ} (m y t : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y) (ht : IsLogspaceComputableFn k t)
    (hy_lt : ∀ n p, y n p < m n p) (ht_lt : ∀ n p, t n p < m n p) :
    HasParamDirectCircuitGen k (fun n p =>
      (sptReachTSC (m n p) ⟨y n p, hy_lt n p⟩ ⟨t n p, ht_lt n p⟩).c) := by
  dsimp only [sptReachTSC]
  have hm_w := isLogspaceComputableFn_weakenLast hm
  have hy_w := isLogspaceComputableFn_weakenLast hy
  have ht_w := isLogspaceComputableFn_weakenLast ht
  have hi := ls_proj (k := k + 1) (Fin.last k)
  let rSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if a (Fin.last k) < m n (fun i => a i.castSucc) then a (Fin.last k) else 0
  have hrSafe : IsLogspaceComputableFn (k + 1) rSafe := ls_ifLt hi hm_w hi (ls_const 0)
  have hr_lt : ∀ n a, rSafe n a < m n (fun i => a i.castSucc) := fun n a => by
    dsimp only [rSafe]; have hpos := Nat.zero_lt_of_lt (hy_lt n (fun i => a i.castSucc))
    split_ifs with h <;> omega
  have hcell := sptPerRCellSC_gen (fun n a => m n (fun i => a i.castSucc))
    (fun n a => y n (fun i => a i.castSucc)) (fun n a => t n (fun i => a i.castSucc)) rSafe
    hm_w hy_w ht_w hrSafe (fun n a => hy_lt n _) (fun n a => ht_lt n _) hr_lt
  have harr := scArray_hasParamDirectGen (fun n p => m n p * m n p + m n p) (fun _ _ => 1) m
    (fun n p r => sptPerRCellSC (m n p) ⟨y n p, hy_lt n p⟩ ⟨t n p, ht_lt n p⟩ r) _
    (ls_add (ls_mul hm hm) hm) (ls_const 1) hm hcell (fun n p r => by
      have hcast : (fun i : Fin k => (Fin.snoc p r.1 : Fin (k + 1) → ℕ) i.castSucc) = p := funext fun i => by simp
      have hlast : (Fin.snoc p r.1 : Fin (k + 1) → ℕ) (Fin.last k) = r.1 := by simp
      have hrEq : rSafe n (Fin.snoc p r.1) = r.1 := by dsimp only [rSafe]; rw [hcast, hlast, if_pos r.2]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (y1 : Fin m1) (y2 : Fin m2) (t1 : Fin m1) (t2 : Fin m2)
          (r1 : Fin m1) (r2 : Fin m2), y1.1 = y2.1 → t1.1 = t2.1 → r1.1 = r2.1 →
          (sptPerRCellSC m1 y1 t1 r1).c = (sptPerRCellSC m2 y2 t2 r2).c := by
        rintro m1 _ rfl ⟨y1, _⟩ ⟨y2, _⟩ ⟨t1, _⟩ ⟨t2, _⟩ ⟨r1, _⟩ ⟨r2, _⟩ hy' ht' hr'
        simp only at hy' ht' hr'; subst hy'; subst ht'; subst hr'; rfl
      exact hcongr (by rw [hcast]) _ _ _ _ _ _ (by rw [hcast]) (by rw [hcast]) hrEq)
  exact scPipeDirect_hasParamDirectGen
    (fun n p => scCastOut (mul_one (m n p)) (scArray (m n p * m n p + m n p) 1 (m n p) fun r =>
      sptPerRCellSC (m n p) ⟨y n p, hy_lt n p⟩ ⟨t n p, ht_lt n p⟩ r))
    (fun n p => scOf (balancedBoolTreeCircuit (m n p) true) (balancedBoolTreeCircuit_numInputs _ true) (balancedBoolTreeCircuit_numOutputs _ true))
    harr (balancedBoolTreeCircuit_hasParamDirectGen m true hm)

def sptDistYSC (n : ℕ) (y : Fin n) : SC (n * n + n) (sptW n) :=
  scPipeDirect
    (scCastOut (mul_one n) (scArray (n * n + n) 1 n fun t => sptReachTSC n y t))
    (scOf (encodeFirstIndexCircuit n (sptW n)) (encodeFirstIndexCircuit_numInputs n (sptW n)) (encodeFirstIndexCircuit_numOutputs n (sptW n)))

private lemma sptDistYSC_size (n : ℕ) (y : Fin n) :
    (sptDistYSC n y).c.size ≤
      n * (n * (1 + (sptPowsSC n).c.size + 3 + 1) + 4 * (n + 1) + 1) +
        (sptW n * (6 * n * n + 14 * n + 10) + sptW n) := by
  dsimp only [sptDistYSC]
  rw [scPipeDirect_size, scCastOut_size]
  have h1 := scArray_size_le (n * n + n) 1 n (fun t => sptReachTSC n y t)
    (n * (1 + (sptPowsSC n).c.size + 3 + 1) + 4 * (n + 1)) (fun t => sptReachTSC_size n y t)
  have h2 := encodeFirstIndexCircuit_size n (sptW n)
  dsimp only [scOf]; omega

private lemma sptDistYSC_depth (n : ℕ) (y : Fin n) :
    (sptDistYSC n y).c.circuitDepth ≤ (sptPowsSC n).c.circuitDepth + 3 * Nat.log 2 (n + 1) + 17 := by
  dsimp only [sptDistYSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  have h2 := scArray_depth_le (n * n + n) 1 n (fun t => sptReachTSC n y t)
    ((sptPowsSC n).c.circuitDepth + Nat.log 2 (n + 1) + 5) (fun t => sptReachTSC_depth n y t)
  have h3 := encodeFirstIndexCircuit_circuitDepth n (sptW n)
  omega

private lemma sptDistYSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y : Fin n) :
    bitsToNat (fun b : Fin (sptW n) => (sptDistYSC n y).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistYSC n y).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistYSC n y).hOut.symm⟩) =
    ((List.range n).find? fun t => boolMatPow adj t root y).getD 0 := by
  have hout_eq : (fun b : Fin (sptW n) => (sptDistYSC n y).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistYSC n y).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistYSC n y).hOut.symm⟩) =
      fun b : Fin (sptW n) => (encodeFirstIndexCircuit n (sptW n)).eval
        (fun t => boolMatPow adj t.1 root y)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n (sptW n)).symm⟩ := by
    funext b
    dsimp only [sptDistYSC]
    refine (scPipeDirect_eval _ _ _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun t ht1 ht2 => ?_) _ _ rfl
    have ht_lt : t < n := Nat.lt_of_lt_of_eq ht1 (encodeFirstIndexCircuit_numInputs n (sptW n))
    refine (scArray_eval_1 (fun t => sptReachTSC n y t) _ _ ht_lt).trans ?_
    exact sptReachTSC_eval n adj root x hadj hroot y ⟨t, ht_lt⟩
  rw [hout_eq]
  have hn_lt : n < 2 ^ sptW n := by
    dsimp only [sptW]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    omega
  by_cases hex : ∃ t : Fin n, boolMatPow adj t.1 root y = true
  · classical
    have hex' : ∃ t : ℕ, t < n ∧ boolMatPow adj t root y = true := by
      obtain ⟨t, ht⟩ := hex; exact ⟨t.1, t.2, ht⟩
    let t0 := Nat.find hex'
    have ht0_spec := Nat.find_spec hex'
    have ht0_min : ∀ s < t0, boolMatPow adj s root y = false := fun s hs => by
      cases h : boolMatPow adj s root y
      · rfl
      · exact absurd ⟨lt_trans hs ht0_spec.1, h⟩ (Nat.find_min hex' hs)
    have hfind : ((List.range n).find? fun t => boolMatPow adj t root y) = some t0 := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨ht0_spec.2, List.range t0, (List.range (n - t0 - 1)).map (· + (t0 + 1)), ?_, ?_⟩
      · have hsplit : n = t0 + 1 + (n - t0 - 1) := by omega
        conv_lhs => rw [hsplit, List.range_add, List.range_succ]
        simp [List.append_assoc, Nat.add_comm]
      · intro s hs; rw [List.mem_range] at hs; simp [ht0_min s hs]
    rw [hfind, Option.getD_some]
    exact encodeFirstIndexCircuit_eval_eq n (sptW n) (fun t : Fin n => boolMatPow adj t.1 root y)
      ⟨t0, ht0_spec.1⟩ (lt_trans ht0_spec.1 hn_lt)
      ⟨ht0_spec.2, fun j hj => ht0_min j.1 hj⟩
  · push Not at hex
    have hnone : ∀ t : Fin n, boolMatPow adj t.1 root y = false := fun t => by
      cases h : boolMatPow adj t.1 root y
      · rfl
      · exact absurd h (hex t)
    have hfind : ((List.range n).find? fun t => boolMatPow adj t root y) = none := by
      rw [List.find?_eq_none]
      intro t ht; rw [List.mem_range] at ht; simp [hnone ⟨t, ht⟩]
    rw [hfind, Option.getD_none]
    exact encodeFirstIndexCircuit_eval_none n (sptW n) (fun t : Fin n => boolMatPow adj t.1 root y) hnone

private lemma sptDistYSC_gen {k : ℕ} (m y : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y)
    (hy_lt : ∀ n p, y n p < m n p) :
    HasParamDirectCircuitGen k (fun n p => (sptDistYSC (m n p) ⟨y n p, hy_lt n p⟩).c) := by
  dsimp only [sptDistYSC]
  have hm_w := isLogspaceComputableFn_weakenLast hm
  have hy_w := isLogspaceComputableFn_weakenLast hy
  have hi := ls_proj (k := k + 1) (Fin.last k)
  let tSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if a (Fin.last k) < m n (fun i => a i.castSucc) then a (Fin.last k) else 0
  have htSafe : IsLogspaceComputableFn (k + 1) tSafe := ls_ifLt hi hm_w hi (ls_const 0)
  have ht_lt : ∀ n a, tSafe n a < m n (fun i => a i.castSucc) := fun n a => by
    dsimp only [tSafe]; have hpos := Nat.zero_lt_of_lt (hy_lt n (fun i => a i.castSucc))
    split_ifs with h <;> omega
  have hreach := sptReachTSC_gen (fun n a => m n (fun i => a i.castSucc))
    (fun n a => y n (fun i => a i.castSucc)) tSafe
    hm_w hy_w htSafe (fun n a => hy_lt n _) ht_lt
  have harr := scArray_hasParamDirectGen (fun n p => m n p * m n p + m n p) (fun _ _ => 1) m
    (fun n p t => sptReachTSC (m n p) ⟨y n p, hy_lt n p⟩ t) _
    (ls_add (ls_mul hm hm) hm) (ls_const 1) hm hreach (fun n p t => by
      have hcast : (fun i : Fin k => (Fin.snoc p t.1 : Fin (k + 1) → ℕ) i.castSucc) = p := funext fun i => by simp
      have hlast : (Fin.snoc p t.1 : Fin (k + 1) → ℕ) (Fin.last k) = t.1 := by simp
      have htEq : tSafe n (Fin.snoc p t.1) = t.1 := by dsimp only [tSafe]; rw [hcast, hlast, if_pos t.2]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (y1 : Fin m1) (y2 : Fin m2) (t1 : Fin m1) (t2 : Fin m2),
          y1.1 = y2.1 → t1.1 = t2.1 → (sptReachTSC m1 y1 t1).c = (sptReachTSC m2 y2 t2).c := by
        rintro m1 _ rfl ⟨y1, _⟩ ⟨y2, _⟩ ⟨t1, _⟩ ⟨t2, _⟩ hy' ht'
        simp only at hy' ht'; subst hy'; subst ht'; rfl
      exact hcongr (by rw [hcast]) _ _ _ _ (by rw [hcast]) htEq)
  have hw : IsLogspaceComputableFn k (fun n p => sptW (m n p)) :=
    ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  exact scPipeDirect_hasParamDirectGen
    (fun n p => scCastOut (mul_one (m n p)) (scArray (m n p * m n p + m n p) 1 (m n p) fun t =>
      sptReachTSC (m n p) ⟨y n p, hy_lt n p⟩ t))
    (fun n p => scOf (encodeFirstIndexCircuit (m n p) (sptW (m n p)))
      (encodeFirstIndexCircuit_numInputs _ _) (encodeFirstIndexCircuit_numOutputs _ _))
    harr (encodeFirstIndexCircuit_hasParamDirectGen m (fun n p => sptW (m n p)) hm hw)

def sptDistSC (n : ℕ) : SC (n * n + n) (n * sptW n) :=
  scArray (n * n + n) (sptW n) n fun y => sptDistYSC n y

private lemma sptDistSC_size :
    ∃ p : Polynomial ℕ, ∀ n, (sptDistSC n).c.size ≤ p.eval n := by
  obtain ⟨pb, hpb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.1
  let powsP : Polynomial ℕ := Polynomial.X ^ 2 + pb
  let distYP : Polynomial ℕ :=
    Polynomial.X * (Polynomial.X * (powsP + Polynomial.C 5) + Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) +
    (Polynomial.X + Polynomial.C 2) * (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 11)
  refine ⟨Polynomial.X * (distYP + Polynomial.C 1), fun n => ?_⟩
  dsimp only [sptDistSC]
  have hpb_n := hpb n
  have hpows_le : (sptPowsSC n).c.size ≤ powsP.eval n := by
    rw [sptPowsSC_size]
    simp only [powsP, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sq]; omega
  have hw_le : sptW n ≤ n + 2 := sptW_le n
  have h1 := scArray_size_le (n * n + n) (sptW n) n (fun y => sptDistYSC n y) (distYP.eval n) fun y => by
    have hy := sptDistYSC_size n y
    have hmul1 : sptW n * (6 * n * n + 14 * n + 10) + sptW n = sptW n * (6 * n * n + 14 * n + 11) := by ring
    rw [hmul1] at hy
    have hmul2 : sptW n * (6 * n * n + 14 * n + 11) ≤ (n + 2) * (6 * n * n + 14 * n + 11) :=
      Nat.mul_le_mul_right _ hw_le
    have hmul3 : n * (1 + (sptPowsSC n).c.size + 3 + 1) ≤ n * (powsP.eval n + 5) :=
      Nat.mul_le_mul_left n (by omega)
    have hmul4 : n * (n * (1 + (sptPowsSC n).c.size + 3 + 1) + 4 * (n + 1) + 1) ≤
        n * (n * (powsP.eval n + 5) + 4 * (n + 1) + 1) :=
      Nat.mul_le_mul_left n (by omega)
    have heval : distYP.eval n =
        n * (n * (powsP.eval n + 5) + 4 * (n + 1) + 1) + (n + 2) * (6 * n * n + 14 * n + 11) := by
      simp only [distYP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [heval]; omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact h1

private lemma sptDistSC_depth :
    ∃ c : ℕ, ∀ n, (sptDistSC n).c.circuitDepth ≤ c * (Nat.log 2 (n + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.2
  refine ⟨cb + 22, fun n => ?_⟩
  dsimp only [sptDistSC]
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have h1sq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.one_le_pow 2 _ hlog1
  have hlog_sq : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_left (Nat.log 2 (n + 2)) hlog1
  have hlog_mono : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hcb_n := hcb n
  have hpows_d := sptPowsSC_depth n
  refine scArray_depth_le (n * n + n) (sptW n) n (fun y => sptDistYSC n y)
    ((cb + 22) * (Nat.log 2 (n + 2)) ^ 2) fun y => ?_
  have hd := sptDistYSC_depth n y
  rw [Nat.add_mul]; omega

private lemma sptDistSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y : Fin n) :
    bitsToNat (fun b : Fin (sptW n) => (sptDistSC n).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistSC n).hIn⟩)
      ⟨y.1 * sptW n + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (sptDistSC n).hOut.symm⟩) =
    ((List.range n).find? fun t => boolMatPow adj t root y).getD 0 := by
  have hw_pos : 0 < sptW n := by dsimp only [sptW]; omega
  have heq : (fun b : Fin (sptW n) => (sptDistSC n).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistSC n).hIn⟩)
      ⟨y.1 * sptW n + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (sptDistSC n).hOut.symm⟩) =
      fun b : Fin (sptW n) => (sptDistYSC n y).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistYSC n y).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistYSC n y).hOut.symm⟩ := by
    funext b
    dsimp only [sptDistSC]
    exact scArray_eval_w hw_pos (fun y => sptDistYSC n y) _ y b
  rw [heq]
  exact sptDistYSC_eval n adj root x hadj hroot y

private lemma sptDistSC_gen :
    HasParamDirectCircuitGen 0 (fun n _ => (sptDistSC n).c) := by
  dsimp only [sptDistSC]
  let nNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => if n = 0 then 1 else n
  have hnNZ : IsLogspaceComputableFn 1 nNZ := ls_ite0 ls_n ls_n (ls_const 1)
  let ySafe : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => if a 0 < nNZ n a then a 0 else 0
  have hySafe : IsLogspaceComputableFn 1 ySafe := ls_ifLt (ls_proj 0) hnNZ (ls_proj 0) (ls_const 0)
  have hy_lt : ∀ n a, ySafe n a < nNZ n a := fun n a => by
    dsimp only [ySafe, nNZ]; split_ifs <;> omega
  have hY := sptDistYSC_gen nNZ ySafe hnNZ hySafe hy_lt
  have hw0 : IsLogspaceComputableFn 0 (fun n _ => sptW n) :=
    ls_add (ls_log2 (ls_add ls_n (ls_const 2))) (ls_const 1)
  exact scArray_hasParamDirectGen (fun n _ => n * n + n) (fun n _ => sptW n) (fun n _ => n)
    (fun n _ y => sptDistYSC n y) _
    (ls_add (ls_mul ls_n ls_n) ls_n) hw0 ls_n hY (fun n p y => by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt y.2)
      have hmEq : nNZ n (Fin.snoc p y.1) = n := if_neg hn0
      have h0 : (Fin.snoc p y.1 : Fin 1 → ℕ) 0 = y.1 := by rw [Fin.snoc_zero]
      have hyEq : ySafe n (Fin.snoc p y.1) = y.1 := by dsimp only [ySafe]; rw [hmEq, h0, if_pos y.2]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (y1 : Fin m1) (y2 : Fin m2),
          y1.1 = y2.1 → (sptDistYSC m1 y1).c = (sptDistYSC m2 y2).c := by
        rintro m1 _ rfl ⟨y1, _⟩ ⟨y2, _⟩ hy'; simp only at hy'; subst hy'; rfl
      exact hcongr hmEq _ _ hyEq)

/-! ### Stage 2: BFS Parent Circuit (`sptParentSC`) -/

def sptWithDistSC (n : ℕ) : SC (n * n + n) ((n * n + n) + n * sptW n) :=
  scShare (scWire (n * n + n) (n * n + n) id) (sptDistSC n)

private lemma sptWithDistSC_size (n : ℕ) :
    (sptWithDistSC n).c.size = (n * n + n) + (sptDistSC n).c.size := by
  dsimp only [sptWithDistSC]; rw [scShare_size, scWire_size]

private lemma sptWithDistSC_depth (n : ℕ) :
    (sptWithDistSC n).c.circuitDepth ≤ (sptDistSC n).c.circuitDepth := by
  dsimp only [sptWithDistSC]
  have h := scShare_depth (scWire (n * n + n) (n * n + n) id) (sptDistSC n)
  rw [scWire_depth, Nat.zero_max] at h; exact h

private lemma sptWithDistSC_gen {k : ℕ} (m : ℕ → (Fin k → ℕ) → ℕ) (hm : IsLogspaceComputableFn k m) :
    HasParamDirectCircuitGen k (fun n p => (sptWithDistSC (m n p)).c) := by
  dsimp only [sptWithDistSC]
  have hni := ls_add (ls_mul hm hm) hm
  have hid : HasParamDirectCircuitGen k (fun n p => (scWire (m n p * m n p + m n p) (m n p * m n p + m n p) id).c) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ hni hni ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    have hni_w := isLogspaceComputableFn_weakenLast hni
    refine isLogspaceComputableFn_congr (fun n a => ?_) (ls_ifLt hi hni_w hi (ls_const 0))
    dsimp only; split_ifs <;> rfl
  exact scShare_hasParamDirectGen _ _ hid
    (hasParamDirectCircuitGen_substN_zero (fun n _ => (sptDistSC n).c) sptDistSC_gen m hm)

def sptDistPlusOneOpSC (w : ℕ) : SC w (w + 1) :=
  scPipeDirect
    (scCastOut (two_mul w).symm (scShare (scWire w w id) (scConst w w fun b => decide (b.1 = 0))))
    (scOf (claAddCircuit w) (claAddCircuit_numInputs w) (claAddCircuit_numOutputs w))

private lemma sptDistPlusOneOpSC_size (w : ℕ) :
    (sptDistPlusOneOpSC w).c.size ≤ 2 * w + (6 * w ^ 3 + 22 * w ^ 2 + 46 * w + 7) := by
  dsimp only [sptDistPlusOneOpSC]
  rw [scPipeDirect_size, scCastOut_size, scShare_size, scWire_size, scConst_size]
  have h := claAddCircuit_size w
  dsimp only [scOf]; omega

private lemma sptDistPlusOneOpSC_depth (w : ℕ) :
    (sptDistPlusOneOpSC w).c.circuitDepth ≤ 20 * Nat.log 2 (w + 2) + 1 := by
  dsimp only [sptDistPlusOneOpSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  have h2 := scShare_depth (scWire w w id) (scConst w w fun b => decide (b.1 = 0))
  rw [scWire_depth, scConst_depth] at h2
  have h3 := claAddCircuit_circuitDepth w
  have hmax : max 0 0 = 0 := rfl
  rw [hmax] at h2
  omega

private lemma sptDistPlusOneOpSC_eval (w : ℕ) (hw : 0 < w) (v : Fin w → Bool) :
    bitsToNat (fun b : Fin (w + 1) => (sptDistPlusOneOpSC w).c.eval
      (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistPlusOneOpSC w).hOut.symm⟩) =
    bitsToNat v + 1 := by
  let oneV : Fin w → Bool := fun b => decide (b.1 = 0)
  let xAdd : Fin (2 * w) → Bool := fun i =>
    if hi : i.1 < w then v ⟨i.1, hi⟩ else oneV ⟨i.1 - w, by omega⟩
  have hcla := claAddCircuit_correct_and_uniform.1 w xAdd
  have hbit : ∀ b : Fin (w + 1),
      (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistPlusOneOpSC w).hOut.symm⟩ =
      (claAddCircuit w).eval
        (fun i => xAdd ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (claAddCircuit_numOutputs w).symm⟩ := by
    intro b
    dsimp only [sptDistPlusOneOpSC]
    refine (scPipeDirect_eval _ _ _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    refine (scCastOut_eval _ _ _ _).trans ((scShare_eval _ _ _ _).trans ?_)
    by_cases hi : i < w
    · rw [dif_pos hi]; dsimp only [xAdd]; rw [dif_pos hi]; exact scWire_eval _ _ _
    · rw [dif_neg hi]; dsimp only [xAdd, oneV]; rw [dif_neg hi]; exact scConst_eval _ _ _
  have hsplit : bitsToNat (fun b : Fin (w + 1) => (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistPlusOneOpSC w).hOut.symm⟩) =
      bitsToNat (fun b : Fin w => (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩) +
      if (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨w, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩ then 2 ^ w else 0 := by
    unfold bitsToNat; rw [Fin.sum_univ_castSucc]; rfl
  rw [hsplit]
  have h1 : bitsToNat (fun b : Fin w => (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩) +
      (if (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨w, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩ then 2 ^ w else 0) =
      bitsToNat (fun i : Fin w => xAdd ⟨i.1, by omega⟩) + bitsToNat (fun i : Fin w => xAdd ⟨w + i.1, by omega⟩) := by
    have hL' : (fun b : Fin w => (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩) =
      fun b : Fin w => (claAddCircuit w).eval
        (fun i => xAdd ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)⟩)
        ⟨b.1, by simp⟩ := funext fun b => hbit ⟨b.1, by omega⟩
    have hR' : (sptDistPlusOneOpSC w).c.eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC w).hIn⟩)
        ⟨w, Nat.lt_of_lt_of_eq (by omega) (sptDistPlusOneOpSC w).hOut.symm⟩ =
      (claAddCircuit w).eval
        (fun i => xAdd ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)⟩)
        ⟨w, by simp⟩ := hbit ⟨w, by omega⟩
    rw [hL', hR']; exact hcla
  rw [h1]
  have hL : bitsToNat (fun i : Fin w => xAdd ⟨i.1, by omega⟩) = bitsToNat v := by
    congr 1; funext i; dsimp only [xAdd]; rw [dif_pos i.2]
  have hR : bitsToNat (fun i : Fin w => xAdd ⟨w + i.1, by omega⟩) = 1 := by
    have hseq : (fun i : Fin w => xAdd ⟨w + i.1, by omega⟩) = oneV := by
      funext i; dsimp only [xAdd]; rw [dif_neg (by omega)]; congr 1; ext; dsimp only; omega
    rw [hseq]
    have h1lt : 1 < 2 ^ w := by
      have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
      omega
    have hone : oneV = fun b : Fin w => decide ((1 / 2 ^ b.1) % 2 = 1) := by
      funext b; dsimp only [oneV]
      by_cases hb0 : b.1 = 0
      · simp [hb0]
      · have h2 : 2 ≤ 2 ^ b.1 := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have hdiv : 1 / 2 ^ b.1 = 0 := Nat.div_eq_of_lt (by omega)
        simp [hb0, hdiv]
    rw [hone, bitsToNat_encode 1 h1lt]
  rw [hL, hR]

private lemma sptDistPlusOneOpSC_gen {k : ℕ} (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => (sptDistPlusOneOpSC (w n p)).c) := by
  dsimp only [sptDistPlusOneOpSC]
  have hid : HasParamDirectCircuitGen k (fun n p => (scWire (w n p) (w n p) id).c) := by
    refine wirePermCircuit_hasParamDirectGen w w (fun _ _ => id) hw hw ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    have hw_w := isLogspaceComputableFn_weakenLast hw
    refine isLogspaceComputableFn_congr (fun n a => ?_) (ls_ifLt hi hw_w hi (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hone : HasParamDirectCircuitGen k (fun n p => (scConst (w n p) (w n p) fun b => decide (b.1 = 0)).c) := by
    refine constCircuit_hasParamDirectGen w w _ hw hw ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    have hw_w := isLogspaceComputableFn_weakenLast hw
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi hw_w (ls_ifEq hi (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
    dsimp only
    by_cases hlt : a (Fin.last k) < w n fun i => a i.castSucc
    · by_cases h0 : a (Fin.last k) = 0 <;> simp [hlt, h0]
    · simp [hlt]
  exact scPipeDirect_hasParamDirectGen
    (fun n p => scCastOut (two_mul (w n p)).symm (scShare (scWire (w n p) (w n p) id) (scConst (w n p) (w n p) fun b => decide (b.1 = 0))))
    (fun n p => scOf (claAddCircuit (w n p)) (claAddCircuit_numInputs _) (claAddCircuit_numOutputs _))
    (scShare_hasParamDirectGen _ _ hid hone)
    (claAddCircuit_hasParamDirectGen_param w hw)

def sptDistP1SC (n : ℕ) (p : Fin n) : SC (n * n + n) (sptW n + 1) :=
  scPipe (sptWithDistSC n) (sptDistPlusOneOpSC (sptW n))
    (fun i => ⟨(n * n + n) + (p.1 * sptW n + i.1), Nat.add_lt_add_left (mul_add_lt_mul_left p.2 i.2) _⟩)

private lemma sptDistP1SC_size (n : ℕ) (p : Fin n) :
    (sptDistP1SC n p).c.size ≤
      (sptWithDistSC n).c.size + (2 * sptW n + (6 * sptW n ^ 3 + 22 * sptW n ^ 2 + 46 * sptW n + 7)) := by
  dsimp only [sptDistP1SC]; rw [scPipe_size]
  have h := sptDistPlusOneOpSC_size (sptW n); omega

private lemma sptDistP1SC_depth (n : ℕ) (p : Fin n) :
    (sptDistP1SC n p).c.circuitDepth ≤ (sptDistSC n).c.circuitDepth + 20 * Nat.log 2 (sptW n + 2) + 2 := by
  dsimp only [sptDistP1SC]
  refine le_trans (scPipe_depth _ _ _) ?_
  have h2 := sptWithDistSC_depth n
  have h3 := sptDistPlusOneOpSC_depth (sptW n)
  omega

private lemma sptDistP1SC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (p : Fin n) :
    bitsToNat (fun b : Fin (sptW n + 1) => (sptDistP1SC n p).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistP1SC n p).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistP1SC n p).hOut.symm⟩) =
    ((List.range n).find? fun t => boolMatPow adj t root p).getD 0 + 1 := by
  let pDistV : Fin (sptW n) → Bool := fun b => (sptDistSC n).c.eval
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistSC n).hIn⟩)
    ⟨p.1 * sptW n + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left p.2 b.2) (sptDistSC n).hOut.symm⟩
  have hbit : (fun b : Fin (sptW n + 1) => (sptDistP1SC n p).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistP1SC n p).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistP1SC n p).hOut.symm⟩) =
      fun b : Fin (sptW n + 1) => (sptDistPlusOneOpSC (sptW n)).c.eval
        (fun i => pDistV ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistPlusOneOpSC (sptW n)).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistPlusOneOpSC (sptW n)).hOut.symm⟩ := by
    funext b
    dsimp only [sptDistP1SC]
    refine (scPipe_eval _ _ _ _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    dsimp only [sptWithDistSC]
    refine (scShare_eval_right _ _ _ _ (by dsimp only; omega)).trans ?_
    dsimp only [pDistV]
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)
  rw [hbit, sptDistPlusOneOpSC_eval (sptW n) (by dsimp only [sptW]; omega) pDistV]
  rw [sptDistSC_eval n adj root x hadj hroot p]

private lemma sptDistP1SC_gen {k : ℕ} (m p : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hp : IsLogspaceComputableFn k p)
    (hp_lt : ∀ n a, p n a < m n a) :
    HasParamDirectCircuitGen k (fun n a => (sptDistP1SC (m n a) ⟨p n a, hp_lt n a⟩).c) := by
  dsimp only [sptDistP1SC]
  have hw : IsLogspaceComputableFn k (fun n a => sptW (m n a)) :=
    ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  refine scPipe_hasParamDirectGen (fun n a => sptWithDistSC (m n a))
    (fun n a => sptDistPlusOneOpSC (sptW (m n a))) _
    (sptWithDistSC_gen m hm) (sptDistPlusOneOpSC_gen (fun n a => sptW (m n a)) hw) ?_
  have hi := ls_proj (k := k + 1) (Fin.last k)
  have hni_w := isLogspaceComputableFn_weakenLast (ls_add (ls_mul hm hm) hm)
  have hw_w := isLogspaceComputableFn_weakenLast hw
  have hp_w := isLogspaceComputableFn_weakenLast hp
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ls_ifLt hi hw_w (ls_add hni_w (ls_add (ls_mul hp_w hw_w) hi)) (ls_const 0))
  dsimp only; split_ifs <;> rfl

def sptEqDistSC (n : ℕ) (y p : Fin n) : SC (n * n + n) 1 :=
  let w := sptW n
  let leftPair := scShare (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p)
  let wzd := scShare leftPair (sptWithDistSC n)
  scPipe wzd
    (scOf (eqBitsCircuit (w + 1)) (eqBitsCircuit_numInputs (w + 1)) (eqBitsCircuit_numOutputs (w + 1)))
    (fun i =>
      if hi : i.1 < w + 1 then
        ⟨1 + i.1, by omega⟩
      else
        let bit := i.1 - (w + 1)
        if hbw : bit < w then
          ⟨1 + (w + 1) + (n * n + n) + (y.1 * w + bit), by
            have hyw := mul_add_lt_mul_left y.2 hbw
            dsimp only [w] at hyw ⊢; omega⟩
        else ⟨0, by omega⟩)

private lemma sptEqDistSC_size (n : ℕ) (y p : Fin n) :
    (sptEqDistSC n y p).c.size ≤
      1 + (sptDistP1SC n p).c.size + (sptWithDistSC n).c.size + (16 * (sptW n + 1) + 6) := by
  dsimp only [sptEqDistSC]
  rw [scPipe_size, scShare_size, scShare_size, scConst_size]
  have h := eqBitsCircuit_size (sptW n + 1)
  dsimp only [scOf]; omega

private lemma sptEqDistSC_depth (n : ℕ) (y p : Fin n) :
    (sptEqDistSC n y p).c.circuitDepth ≤
      (sptDistSC n).c.circuitDepth + 21 * Nat.log 2 (sptW n + 2) + 13 := by
  dsimp only [sptEqDistSC]
  refine le_trans (scPipe_depth _ _ _) ?_
  dsimp only [scOf]
  have h2 := scShare_depth (scShare (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p)) (sptWithDistSC n)
  have h3 := scShare_depth (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p)
  rw [scConst_depth, Nat.zero_max] at h3
  have h4 := sptDistP1SC_depth n p
  have h5 := sptWithDistSC_depth n
  have h6 := eqBitsCircuit_circuitDepth (sptW n + 1)
  have hmax : max (scShare (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p)).c.circuitDepth (sptWithDistSC n).c.circuitDepth ≤
      (sptDistSC n).c.circuitDepth + 20 * Nat.log 2 (sptW n + 2) + 2 :=
    max_le (by omega) (by omega)
  have hlog_eq : Nat.log 2 (sptW n + 1 + 1) = Nat.log 2 (sptW n + 2) := rfl
  omega

private lemma sptEqDistSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y p : Fin n) :
    let bfsDist (z : Fin n) : ℕ := ((List.range n).find? fun t => boolMatPow adj t root z).getD 0
    (sptEqDistSC n y p).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptEqDistSC n y p).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptEqDistSC n y p).hOut.symm⟩ = true ↔
    bfsDist p + 1 = bfsDist y := by
  intro bfsDist
  let w := sptW n
  let dp1Bits : Fin (w + 1) → Bool := fun b => (sptDistP1SC n p).c.eval
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistP1SC n p).hIn⟩)
    ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptDistP1SC n p).hOut.symm⟩
  let yDistV : Fin w → Bool := fun b => (sptDistSC n).c.eval
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptDistSC n).hIn⟩)
    ⟨y.1 * w + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (sptDistSC n).hOut.symm⟩
  let yDistExt : Fin (w + 1) → Bool := fun b =>
    if h : b.1 < w then yDistV ⟨b.1, h⟩ else false
  let xEq : Fin (2 * (w + 1)) → Bool := fun i =>
    if hi : i.1 < w + 1 then dp1Bits ⟨i.1, hi⟩ else yDistExt ⟨i.1 - (w + 1), by omega⟩
  have hdp1_nat : bitsToNat dp1Bits = bfsDist p + 1 := sptDistP1SC_eval n adj root x hadj hroot p
  have hyExt_nat : bitsToNat yDistExt = bfsDist y := by
    dsimp only [yDistExt]; rw [bitsToNat_ext_zero]; exact sptDistSC_eval n adj root x hadj hroot y
  let leftPair := scShare (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p)
  let wzd := scShare leftPair (sptWithDistSC n)
  let wireMap : Fin (2 * (w + 1)) → Fin (1 + (w + 1) + ((n * n + n) + n * w)) := fun i =>
    if hi : i.1 < w + 1 then ⟨1 + i.1, by omega⟩
    else
      let bit := i.1 - (w + 1)
      if hbw : bit < w then
        ⟨1 + (w + 1) + (n * n + n) + (y.1 * w + bit), by
          have hyw := mul_add_lt_mul_left y.2 hbw; dsimp only [w] at hyw ⊢; omega⟩
      else ⟨0, by omega⟩
  have hpipe : (sptEqDistSC n y p).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptEqDistSC n y p).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptEqDistSC n y p).hOut.symm⟩ =
      (eqBitsCircuit (w + 1)).eval
        (fun i => xEq ⟨i.1, Nat.lt_of_lt_of_eq i.2 (eqBitsCircuit_numInputs (w + 1))⟩)
        ⟨0, by simp⟩ := by
    dsimp only [sptEqDistSC]
    refine (scPipe_eval wzd
      (scOf (eqBitsCircuit (w + 1)) (eqBitsCircuit_numInputs (w + 1)) (eqBitsCircuit_numOutputs (w + 1)))
      wireMap _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    have hi2' : i < 2 * (w + 1) := Nat.lt_of_lt_of_eq hi1 (eqBitsCircuit_numInputs (w + 1))
    by_cases hi : i < w + 1
    · have hw1 : (wireMap ⟨i, hi2'⟩).1 = 1 + i := by dsimp only [wireMap]; rw [dif_pos hi]
      refine (scShare_eval_left leftPair (sptWithDistSC n) _ _ (by dsimp only; rw [hw1]; omega)).trans ?_
      refine (scShare_eval_right (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p) _ _
        (by dsimp only; rw [hw1]; omega)).trans ?_
      dsimp only [xEq]; rw [dif_pos hi]; dsimp only [dp1Bits]
      exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; rw [hw1]; omega)
    · by_cases hbw : i - (w + 1) < w
      · have hw2 : (wireMap ⟨i, hi2'⟩).1 = 1 + (w + 1) + (n * n + n) + (y.1 * w + (i - (w + 1))) := by
          dsimp only [wireMap]; rw [dif_neg hi, dif_pos hbw]
        refine (scShare_eval_right leftPair (sptWithDistSC n) _ _ (by dsimp only; rw [hw2]; omega)).trans ?_
        dsimp only [sptWithDistSC]
        refine (scShare_eval_right (scWire (n * n + n) (n * n + n) id) (sptDistSC n) _ _
          (by dsimp only; rw [hw2]; omega)).trans ?_
        dsimp only [xEq]; rw [dif_neg hi]; dsimp only [yDistExt]; rw [dif_pos hbw]; dsimp only [yDistV]
        exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; rw [hw2]; omega)
      · have hw3 : (wireMap ⟨i, hi2'⟩).1 = 0 := by dsimp only [wireMap]; rw [dif_neg hi, dif_neg hbw]
        refine (scShare_eval_left leftPair (sptWithDistSC n) _ _ (by dsimp only; rw [hw3]; omega)).trans ?_
        refine (scShare_eval_left (scConst (n * n + n) 1 fun _ => false) (sptDistP1SC n p) _ _
          (by dsimp only; rw [hw3]; omega)).trans ?_
        refine (scConst_eval _ _ _).trans ?_
        dsimp only [xEq]; rw [dif_neg hi]; dsimp only [yDistExt]; rw [dif_neg hbw]
  refine (Iff.of_eq (congrArg (· = true) hpipe)).trans ?_
  refine (eqBitsCircuit_eval (w + 1) xEq).trans ?_
  have hiff : (∀ i : Fin (w + 1), dp1Bits i = yDistExt i) ↔ bfsDist p + 1 = bfsDist y := by
    rw [← hdp1_nat, ← hyExt_nat, bitsToNat_eq_iff]; exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  refine Iff.trans ⟨fun h i => ?_, fun h i => ?_⟩ hiff
  · have := h i; dsimp only [xEq] at this
    simp only [i.2, ↓reduceDIte, show ¬ w + 1 + i.1 < w + 1 by omega, Nat.add_sub_cancel_left] at this; exact this
  · dsimp only [xEq]
    simp only [i.2, ↓reduceDIte, show ¬ w + 1 + i.1 < w + 1 by omega, Nat.add_sub_cancel_left]; exact h i

private lemma sptEqDistSC_gen {k : ℕ} (m y p : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y) (hp : IsLogspaceComputableFn k p)
    (hy_lt : ∀ n a, y n a < m n a) (hp_lt : ∀ n a, p n a < m n a) :
    HasParamDirectCircuitGen k (fun n a => (sptEqDistSC (m n a) ⟨y n a, hy_lt n a⟩ ⟨p n a, hp_lt n a⟩).c) := by
  dsimp only [sptEqDistSC]
  have hni := ls_add (ls_mul hm hm) hm
  have hw : IsLogspaceComputableFn k (fun n a => sptW (m n a)) :=
    ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  have hc0 : HasParamDirectCircuitGen k (fun n a => (scConst (m n a * m n a + m n a) 1 fun _ => false).c) :=
    constCircuit_hasParamDirectGen _ (fun _ _ => 1) (fun _ _ _ => false) hni (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> simp_all) (ls_const 0))
  have hleft := scShare_hasParamDirectGen
    (fun n a => scConst (m n a * m n a + m n a) 1 fun _ => false)
    (fun n a => sptDistP1SC (m n a) ⟨p n a, hp_lt n a⟩)
    hc0 (sptDistP1SC_gen m p hm hp hp_lt)
  have hwzd := scShare_hasParamDirectGen _ (fun n a => sptWithDistSC (m n a)) hleft (sptWithDistSC_gen m hm)
  refine scPipe_hasParamDirectGen _
    (fun n a => scOf (eqBitsCircuit (sptW (m n a) + 1)) (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
    _ hwzd (eqBitsCircuit_hasParamDirectGen (fun n a => sptW (m n a) + 1) (ls_add hw (ls_const 1))) ?_
  have hi := ls_proj (k := k + 1) (Fin.last k)
  have hni_w := isLogspaceComputableFn_weakenLast hni
  have hw_w := isLogspaceComputableFn_weakenLast hw
  have hy_w := isLogspaceComputableFn_weakenLast hy
  have hwp1 := ls_add hw_w (ls_const 1)
  have hbit := ls_sub hi hwp1
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ls_ifLt hi (ls_mul (ls_const 2) hwp1)
      (ls_ifLt hi hwp1 (ls_add (ls_const 1) hi)
        (ls_ifLt hbit hw_w
          (ls_add (ls_add (ls_add (ls_const 1) hwp1) hni_w) (ls_add (ls_mul hy_w hw_w) hbit))
          (ls_const 0)))
      (ls_const 0))
  dsimp only; split_ifs <;> rfl

def sptValidPCellSC (n : ℕ) (y p : Fin n) : SC (n * n + n) 1 :=
  let notRootY := scPipeDirect
    (scWire (n * n + n) 1 fun _ => ⟨n * n + y.1, by omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  let adjPY := scWire (n * n + n) 1 fun _ =>
    ⟨p.1 * n + y.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left p.2 y.2) (Nat.le_add_right _ _)⟩
  let triple := scCastOut (by decide : 1 + (1 + 1) = 3) (scShare notRootY (scShare adjPY (sptEqDistSC n y p)))
  scPipeDirect triple
    (scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))

private lemma sptValidPCellSC_size (n : ℕ) (y p : Fin n) :
    (sptValidPCellSC n y p).c.size ≤ (sptEqDistSC n y p).c.size + 20 := by
  dsimp only [sptValidPCellSC]
  rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scWire_size,
    scShare_size, scWire_size]
  have hnot := bitwiseNotCircuit_size 1
  have hbt := balancedBoolTreeCircuit_size 3 false
  dsimp only [scOf]; omega

private lemma sptValidPCellSC_depth (n : ℕ) (y p : Fin n) :
    (sptValidPCellSC n y p).c.circuitDepth ≤
      (sptDistSC n).c.circuitDepth + 21 * Nat.log 2 (sptW n + 2) + 18 := by
  dsimp only [sptValidPCellSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  have h2 := scShare_depth
    (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + y.1, by omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)))
    (scShare (scWire (n * n + n) 1 fun _ => ⟨p.1 * n + y.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left p.2 y.2) (Nat.le_add_right _ _)⟩)
      (sptEqDistSC n y p))
  have h3 := scPipeDirect_depth (scWire (n * n + n) 1 fun _ => ⟨n * n + y.1, by omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  rw [scWire_depth] at h3
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have h4 := scShare_depth
    (scWire (n * n + n) 1 fun _ => ⟨p.1 * n + y.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left p.2 y.2) (Nat.le_add_right _ _)⟩)
    (sptEqDistSC n y p)
  rw [scWire_depth, Nat.zero_max] at h4
  have h5 := sptEqDistSC_depth n y p
  have h6 := balancedBoolTreeCircuit_circuitDepth 3 false
  have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
  dsimp only [scOf] at *
  have hmax : max _ _ ≤ (sptDistSC n).c.circuitDepth + 21 * Nat.log 2 (sptW n + 2) + 13 :=
    max_le (by omega) (by omega)
  omega

private lemma sptValidPCellSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y p : Fin n) :
    let bfsDist (z : Fin n) : ℕ := ((List.range n).find? fun t => boolMatPow adj t root z).getD 0
    (sptValidPCellSC n y p).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptValidPCellSC n y p).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptValidPCellSC n y p).hOut.symm⟩ = true ↔
    (y ≠ root ∧ adj p y = true ∧ bfsDist p + 1 = bfsDist y) := by
  intro bfsDist
  dsimp only [sptValidPCellSC]
  refine (scTripleAnd_eval _ _ _ x).trans ?_
  have h0 : (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + y.1, by omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scPipeDirect _ _).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scPipeDirect _ _).hOut.symm⟩ = true ↔ y ≠ root := by
    have hev : (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + y.1, by omega⟩)
        (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scPipeDirect _ _).hIn⟩)
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scPipeDirect _ _).hOut.symm⟩ = !decide (y = root) := by
      refine (scPipeDirect_eval _ _ _ _).trans ((bitwiseNotCircuit_eval 1 _ _).trans ?_)
      congr 1; exact (scWire_eval _ _ _).trans (hroot y)
    refine (Iff.of_eq (congrArg (· = true) hev)).trans ?_
    simp
  have h1 : (scWire (n * n + n) 1 fun _ =>
      ⟨p.1 * n + y.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left p.2 y.2) (Nat.le_add_right _ _)⟩).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scWire _ _ _).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scWire _ _ _).hOut.symm⟩ = adj p y :=
    (scWire_eval _ _ _).trans (hadj p y)
  have h2 := sptEqDistSC_eval n adj root x hadj hroot y p
  exact and_congr h0 (and_congr (Iff.of_eq (congrArg (· = true) h1)) h2)

private lemma sptValidPCellSC_gen {k : ℕ} (m y p : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y) (hp : IsLogspaceComputableFn k p)
    (hy_lt : ∀ n a, y n a < m n a) (hp_lt : ∀ n a, p n a < m n a) :
    HasParamDirectCircuitGen k (fun n a => (sptValidPCellSC (m n a) ⟨y n a, hy_lt n a⟩ ⟨p n a, hp_lt n a⟩).c) := by
  dsimp only [sptValidPCellSC]
  have hni := ls_add (ls_mul hm hm) hm
  let notRootY := fun n a => scPipeDirect
    (scWire (m n a * m n a + m n a) 1 fun _ => ⟨m n a * m n a + y n a, by have := hy_lt n a; omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  let adjPY := fun n a => scWire (m n a * m n a + m n a) 1 fun _ =>
    ⟨p n a * m n a + y n a, Nat.lt_of_lt_of_le (mul_add_lt_mul_left (hp_lt n a) (hy_lt n a)) (Nat.le_add_right _ _)⟩
  let triple := fun n a => scCastOut (by decide : 1 + (1 + 1) = 3)
    (scShare (notRootY n a) (scShare (adjPY n a) (sptEqDistSC (m n a) ⟨y n a, hy_lt n a⟩ ⟨p n a, hp_lt n a⟩)))
  have hrootY : HasParamDirectCircuitGen k (fun n a =>
      (scWire (m n a * m n a + m n a) 1 fun _ => ⟨m n a * m n a + y n a, by have := hy_lt n a; omega⟩).c) := by
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hni (ls_const 1) ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi (ls_const 1) (ls_add (isLogspaceComputableFn_weakenLast (ls_mul hm hm)) (isLogspaceComputableFn_weakenLast hy)) (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnotRootY : HasParamDirectCircuitGen k (fun n a => (notRootY n a).c) :=
    scPipeDirect_hasParamDirectGen
      (fun n a => scWire (m n a * m n a + m n a) 1 fun _ => ⟨m n a * m n a + y n a, by have := hy_lt n a; omega⟩)
      (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
      hrootY (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  have hadjPY : HasParamDirectCircuitGen k (fun n a => (adjPY n a).c) := by
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hni (ls_const 1) ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi (ls_const 1)
        (ls_add (ls_mul (isLogspaceComputableFn_weakenLast hp) (isLogspaceComputableFn_weakenLast hm))
          (isLogspaceComputableFn_weakenLast hy))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hadjEq := scShare_hasParamDirectGen adjPY
    (fun n a => sptEqDistSC (m n a) ⟨y n a, hy_lt n a⟩ ⟨p n a, hp_lt n a⟩)
    hadjPY (sptEqDistSC_gen m y p hm hy hp hy_lt hp_lt)
  have htriple : HasParamDirectCircuitGen k (fun n a => (triple n a).c) :=
    scShare_hasParamDirectGen notRootY _ hnotRootY hadjEq
  exact scPipeDirect_hasParamDirectGen triple
    (fun _ _ => scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))
    htriple (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3))

def sptParentYSC (n : ℕ) (y : Fin n) : SC (n * n + n) (sptW n) :=
  scPipeDirect
    (scCastOut (mul_one n) (scArray (n * n + n) 1 n fun p => sptValidPCellSC n y p))
    (scOf (encodeFirstIndexCircuit n (sptW n)) (encodeFirstIndexCircuit_numInputs n (sptW n)) (encodeFirstIndexCircuit_numOutputs n (sptW n)))

private lemma sptParentYSC_size (n : ℕ) (y : Fin n) :
    (sptParentYSC n y).c.size ≤
      n * (1 + ((sptWithDistSC n).c.size + (2 * sptW n + (6 * sptW n ^ 3 + 22 * sptW n ^ 2 + 46 * sptW n + 7))) +
        (sptWithDistSC n).c.size + (16 * (sptW n + 1) + 6) + 20 + 1) +
      (sptW n * (6 * n * n + 14 * n + 10) + sptW n) := by
  dsimp only [sptParentYSC]
  rw [scPipeDirect_size, scCastOut_size]
  have h1 := scArray_size_le (n * n + n) 1 n (fun p => sptValidPCellSC n y p)
    (1 + ((sptWithDistSC n).c.size + (2 * sptW n + (6 * sptW n ^ 3 + 22 * sptW n ^ 2 + 46 * sptW n + 7))) +
      (sptWithDistSC n).c.size + (16 * (sptW n + 1) + 6) + 20) fun p => by
    have a := sptValidPCellSC_size n y p
    have b := sptEqDistSC_size n y p
    have c := sptDistP1SC_size n p
    omega
  have h2 := encodeFirstIndexCircuit_size n (sptW n)
  dsimp only [scOf]; omega

private lemma sptParentYSC_depth (n : ℕ) (y : Fin n) :
    (sptParentYSC n y).c.circuitDepth ≤
      (sptDistSC n).c.circuitDepth + 21 * Nat.log 2 (sptW n + 2) + 2 * Nat.log 2 (n + 1) + 30 := by
  dsimp only [sptParentYSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  have h2 := scArray_depth_le (n * n + n) 1 n (fun p => sptValidPCellSC n y p)
    ((sptDistSC n).c.circuitDepth + 21 * Nat.log 2 (sptW n + 2) + 18)
    (fun p => sptValidPCellSC_depth n y p)
  have h3 := encodeFirstIndexCircuit_circuitDepth n (sptW n)
  omega

private lemma sptParentYSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y : Fin n) (hy_ne : y ≠ root) (hreach : DiReach (fun a b => adj a b = true) root y) :
    let w := sptW n
    let bfsDist (z : Fin n) : ℕ := ((List.range n).find? fun t => boolMatPow adj t root z).getD 0
    ∃ p : Fin n, adj p y = true ∧ bfsDist p + 1 = bfsDist y ∧
      (∀ q : Fin n, q.1 < p.1 → ¬ (adj q y = true ∧ bfsDist q + 1 = bfsDist y)) ∧
      bitsToNat (fun b : Fin w => (sptParentYSC n y).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentYSC n y).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptParentYSC n y).hOut.symm⟩) = p.1 := by
  intro w bfsDist
  have hn_lt : n < 2 ^ w := by
    dsimp only [w, sptW]; have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2); omega
  have hex_pred : ∃ p : Fin n, adj p y = true ∧ bfsDist p + 1 = bfsDist y := by
    obtain ⟨t, ht⟩ := (diReach_iff_exists_boolMatPow_lt adj root y).mp hreach
    have hex' : ∃ t' : ℕ, t' < n ∧ boolMatPow adj t' root y = true := ⟨t.1, t.2, ht⟩
    classical
    let t0 := Nat.find hex'
    have ht0_spec : t0 < n ∧ boolMatPow adj t0 root y = true := Nat.find_spec hex'
    have ht0_min : ∀ s < t0, boolMatPow adj s root y = false := fun s hs => by
      cases h : boolMatPow adj s root y
      · rfl
      · exact absurd ⟨lt_trans hs ht0_spec.1, h⟩ (Nat.find_min hex' hs)
    have hbfsy : bfsDist y = t0 := by
      have hfind : ((List.range n).find? fun t => boolMatPow adj t root y) = some t0 := by
        rw [List.find?_eq_some_iff_append]
        refine ⟨ht0_spec.2, List.range t0, (List.range (n - t0 - 1)).map (· + (t0 + 1)), ?_, ?_⟩
        · have hsplit : n = t0 + 1 + (n - t0 - 1) := by omega
          conv_lhs => rw [hsplit, List.range_add, List.range_succ]
          simp [List.append_assoc, Nat.add_comm]
        · intro s hs; rw [List.mem_range] at hs; simp [ht0_min s hs]
      simp [bfsDist, hfind]
    have ht0_pos : 0 < t0 := by
      by_contra h0; push Not at h0
      have ht00 : t0 = 0 := by omega
      have hbm := ht0_spec.2; rw [ht00] at hbm
      simp only [boolMatPow, decide_eq_true_eq] at hbm
      exact hy_ne hbm.symm
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht0_pos)
    have hbm_succ : boolMatPow adj (k + 1) root y = true := by
      have hk' : k + 1 = t0 := hk.symm
      rw [hk']; exact ht0_spec.2
    obtain ⟨p, hkp, hpy⟩ := (boolMatPow_succ_right adj k root y).mp hbm_succ
    have hbfsp : bfsDist p = k := by
      have hmin_p : ∀ s < k, boolMatPow adj s root p = false := fun s hs => by
        cases h : boolMatPow adj s root p
        · rfl
        · have hsy := (boolMatPow_succ_right adj s root y).mpr ⟨p, h, hpy⟩
          rw [ht0_min (s + 1) (by omega)] at hsy; cases hsy
      have hfind : ((List.range n).find? fun t => boolMatPow adj t root p) = some k := by
        rw [List.find?_eq_some_iff_append]
        refine ⟨hkp, List.range k, (List.range (n - k - 1)).map (· + (k + 1)), ?_, ?_⟩
        · have hsplit : n = k + 1 + (n - k - 1) := by omega
          conv_lhs => rw [hsplit, List.range_add, List.range_succ]
          simp [List.append_assoc, Nat.add_comm]
        · intro s hs; rw [List.mem_range] at hs; simp [hmin_p s hs]
      simp [bfsDist, hfind]
    exact ⟨p, hpy, by omega⟩
  classical
  let predFlag : Fin n → Bool := fun p => adj p y && decide (bfsDist p + 1 = bfsDist y)
  have hex_nat : ∃ p : ℕ, ∃ hp : p < n, predFlag ⟨p, hp⟩ = true := by
    obtain ⟨p, hp1, hp2⟩ := hex_pred; exact ⟨p.1, p.2, by simp [predFlag, hp1, hp2]⟩
  let p0Val := Nat.find hex_nat
  obtain ⟨hp0_lt, hp0_flag⟩ := Nat.find_spec hex_nat
  let p0 : Fin n := ⟨p0Val, hp0_lt⟩
  have hp0_props : adj p0 y = true ∧ bfsDist p0 + 1 = bfsDist y := by
    simpa [p0, p0Val, predFlag, Bool.and_eq_true] using hp0_flag
  have hp0_min : ∀ j : Fin n, j.1 < p0.1 → predFlag j = false := fun j hj => by
    cases h : predFlag j
    · rfl
    · exact absurd ⟨j.2, h⟩ (Nat.find_min hex_nat hj)
  have hp0_min_prop : ∀ q : Fin n, q.1 < p0.1 → ¬ (adj q y = true ∧ bfsDist q + 1 = bfsDist y) := by
    intro q hq ⟨h1, h2⟩
    have hf := hp0_min q hq
    simp [predFlag, h1, h2] at hf
  refine ⟨p0, hp0_props.1, hp0_props.2, hp0_min_prop, ?_⟩
  have hout_eq : (fun b : Fin w => (sptParentYSC n y).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentYSC n y).hIn⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptParentYSC n y).hOut.symm⟩) =
      fun b : Fin w => (encodeFirstIndexCircuit n w).eval
        (fun i => predFlag ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩ := by
    funext b
    dsimp only [sptParentYSC]
    refine (scPipeDirect_eval _ _ _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    have hi_lt : i < n := Nat.lt_of_lt_of_eq hi1 (encodeFirstIndexCircuit_numInputs n w)
    refine (scArray_eval_1 (fun p => sptValidPCellSC n y p) _ _ hi_lt).trans ?_
    rw [Bool.eq_iff_iff]
    refine (sptValidPCellSC_eval n adj root x hadj hroot y ⟨i, hi_lt⟩).trans ?_
    simp [predFlag, bfsDist, Bool.and_eq_true, hy_ne]
  rw [hout_eq]
  exact encodeFirstIndexCircuit_eval_eq n w predFlag p0 (lt_trans p0.2 hn_lt) ⟨hp0_flag, hp0_min⟩

private lemma sptParentYSC_gen {k : ℕ} (m y : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hy : IsLogspaceComputableFn k y)
    (hy_lt : ∀ n a, y n a < m n a) :
    HasParamDirectCircuitGen k (fun n a => (sptParentYSC (m n a) ⟨y n a, hy_lt n a⟩).c) := by
  dsimp only [sptParentYSC]
  have hm_w := isLogspaceComputableFn_weakenLast hm
  have hy_w := isLogspaceComputableFn_weakenLast hy
  have hi := ls_proj (k := k + 1) (Fin.last k)
  let pSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if a (Fin.last k) < m n (fun i => a i.castSucc) then a (Fin.last k) else 0
  have hpSafe : IsLogspaceComputableFn (k + 1) pSafe := ls_ifLt hi hm_w hi (ls_const 0)
  have hp_lt : ∀ n a, pSafe n a < m n (fun i => a i.castSucc) := fun n a => by
    dsimp only [pSafe]; have hpos := Nat.zero_lt_of_lt (hy_lt n (fun i => a i.castSucc))
    split_ifs with h <;> omega
  have hcell := sptValidPCellSC_gen (fun n a => m n (fun i => a i.castSucc))
    (fun n a => y n (fun i => a i.castSucc)) pSafe
    hm_w hy_w hpSafe (fun n a => hy_lt n _) hp_lt
  have harr := scArray_hasParamDirectGen (fun n a => m n a * m n a + m n a) (fun _ _ => 1) m
    (fun n a p => sptValidPCellSC (m n a) ⟨y n a, hy_lt n a⟩ p) _
    (ls_add (ls_mul hm hm) hm) (ls_const 1) hm hcell (fun n a p => by
      have hcast : (fun i : Fin k => (Fin.snoc a p.1 : Fin (k + 1) → ℕ) i.castSucc) = a := funext fun i => by simp
      have hlast : (Fin.snoc a p.1 : Fin (k + 1) → ℕ) (Fin.last k) = p.1 := by simp
      have hpEq : pSafe n (Fin.snoc a p.1) = p.1 := by dsimp only [pSafe]; rw [hcast, hlast, if_pos p.2]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (y1 : Fin m1) (y2 : Fin m2) (p1 : Fin m1) (p2 : Fin m2),
          y1.1 = y2.1 → p1.1 = p2.1 → (sptValidPCellSC m1 y1 p1).c = (sptValidPCellSC m2 y2 p2).c := by
        rintro m1 _ rfl ⟨y1, _⟩ ⟨y2, _⟩ ⟨p1, _⟩ ⟨p2, _⟩ hy' hp'
        simp only at hy' hp'; subst hy'; subst hp'; rfl
      exact hcongr (by rw [hcast]) _ _ _ _ (by rw [hcast]) hpEq)
  have hw : IsLogspaceComputableFn k (fun n a => sptW (m n a)) :=
    ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  exact scPipeDirect_hasParamDirectGen
    (fun n a => scCastOut (mul_one (m n a)) (scArray (m n a * m n a + m n a) 1 (m n a) fun p =>
      sptValidPCellSC (m n a) ⟨y n a, hy_lt n a⟩ p))
    (fun n a => scOf (encodeFirstIndexCircuit (m n a) (sptW (m n a)))
      (encodeFirstIndexCircuit_numInputs _ _) (encodeFirstIndexCircuit_numOutputs _ _))
    harr (encodeFirstIndexCircuit_hasParamDirectGen m (fun n a => sptW (m n a)) hm hw)

def sptParentSC (n : ℕ) : SC (n * n + n) (n * sptW n) :=
  scArray (n * n + n) (sptW n) n fun y => sptParentYSC n y

private lemma sptParentSC_size :
    ∃ p : Polynomial ℕ, ∀ n, (sptParentSC n).c.size ≤ p.eval n := by
  obtain ⟨pd, hpd⟩ := sptDistSC_size
  let wB : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  let wdB : Polynomial ℕ := Polynomial.X ^ 2 + Polynomial.X + pd
  let claB : Polynomial ℕ := Polynomial.C 6 * wB ^ 3 + Polynomial.C 22 * wB ^ 2 + Polynomial.C 48 * wB + Polynomial.C 7
  let eqB : Polynomial ℕ := Polynomial.C 16 * (wB + Polynomial.C 1) + Polynomial.C 6
  let perP : Polynomial ℕ := Polynomial.C 1 + (wdB + claB) + wdB + eqB + Polynomial.C 21
  let encB : Polynomial ℕ := wB * (Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 11)
  refine ⟨Polynomial.X * (Polynomial.X * perP + encB + Polynomial.C 1), fun n => ?_⟩
  dsimp only [sptParentSC]
  have hpd_n := hpd n
  have hw_le : sptW n ≤ n + 2 := sptW_le n
  have hwd_le : (sptWithDistSC n).c.size ≤ wdB.eval n := by
    rw [sptWithDistSC_size]
    simp only [wdB, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sq]; omega
  have h1 := scArray_size_le (n * n + n) (sptW n) n (fun y => sptParentYSC n y)
    (n * perP.eval n + encB.eval n) fun y => by
    have hy := sptParentYSC_size n y
    have hmul1 : sptW n * (6 * n * n + 14 * n + 10) + sptW n = sptW n * (6 * n * n + 14 * n + 11) := by ring
    rw [hmul1] at hy
    have hmul2 : sptW n * (6 * n * n + 14 * n + 11) ≤ encB.eval n := by
      have henc : encB.eval n = (n + 2) * (6 * n * n + 14 * n + 11) := by
        simp only [encB, wB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]; ring
      rw [henc]; exact Nat.mul_le_mul_right _ hw_le
    have hpow2 : sptW n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hw_le 2
    have hpow3 : sptW n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hw_le 3
    have hcla_le : 2 * sptW n + (6 * sptW n ^ 3 + 22 * sptW n ^ 2 + 46 * sptW n + 7) ≤ claB.eval n := by
      have hcla : claB.eval n = 6 * (n + 2) ^ 3 + 22 * (n + 2) ^ 2 + 48 * (n + 2) + 7 := by
        simp only [claB, wB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      rw [hcla]; omega
    have heq_le : 16 * (sptW n + 1) + 6 ≤ eqB.eval n := by
      have heq : eqB.eval n = 16 * (n + 2 + 1) + 6 := by
        simp only [eqB, wB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [heq]; omega
    have hperP_eval : perP.eval n = 1 + (wdB.eval n + claB.eval n) + wdB.eval n + eqB.eval n + 21 := by
      simp only [perP, Polynomial.eval_add, Polynomial.eval_C]
    have hmul3 : n * (1 + ((sptWithDistSC n).c.size + (2 * sptW n + (6 * sptW n ^ 3 + 22 * sptW n ^ 2 + 46 * sptW n + 7))) +
        (sptWithDistSC n).c.size + (16 * (sptW n + 1) + 6) + 20 + 1) ≤ n * perP.eval n :=
      Nat.mul_le_mul_left n (by rw [hperP_eval]; omega)
    omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact h1

private lemma sptParentSC_depth :
    ∃ c : ℕ, ∀ n, (sptParentSC n).c.circuitDepth ≤ c * (Nat.log 2 (n + 2)) ^ 2 := by
  obtain ⟨cd, hcd⟩ := sptDistSC_depth
  refine ⟨cd + 95, fun n => ?_⟩
  dsimp only [sptParentSC]
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have h1sq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.one_le_pow 2 _ hlog1
  have hlog_sq : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_left (Nat.log 2 (n + 2)) hlog1
  have hlog_n1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have hw_le : sptW n ≤ n + 2 := sptW_le n
  have hlog_w2 : Nat.log 2 (sptW n + 2) ≤ Nat.log 2 (n + 2) + 2 := by
    have h1 : sptW n + 2 ≤ 2 * (n + 2) := by omega
    calc Nat.log 2 (sptW n + 2) ≤ Nat.log 2 (2 * (n + 2)) := Nat.log_mono_right h1
      _ = Nat.log 2 (n + 2) + 1 := by rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
      _ ≤ Nat.log 2 (n + 2) + 2 := by omega
  have hcd_n := hcd n
  refine scArray_depth_le (n * n + n) (sptW n) n (fun y => sptParentYSC n y)
    ((cd + 95) * (Nat.log 2 (n + 2)) ^ 2) fun y => ?_
  have hd := sptParentYSC_depth n y
  rw [Nat.add_mul]; omega

private lemma sptParentSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y : Fin n) (hy_ne : y ≠ root) (hreach : DiReach (fun a b => adj a b = true) root y) :
    let w := sptW n
    let bfsDist (z : Fin n) : ℕ := ((List.range n).find? fun t => boolMatPow adj t root z).getD 0
    ∃ p : Fin n, adj p y = true ∧ bfsDist p + 1 = bfsDist y ∧
      (∀ q : Fin n, q.1 < p.1 → ¬ (adj q y = true ∧ bfsDist q + 1 = bfsDist y)) ∧
      bitsToNat (fun b : Fin w => (sptParentSC n).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
        ⟨y.1 * w + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (sptParentSC n).hOut.symm⟩) = p.1 := by
  intro w bfsDist
  have hw_pos : 0 < w := by dsimp only [w, sptW]; omega
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := sptParentYSC_eval n adj root x hadj hroot y hy_ne hreach
  refine ⟨p, hp1, hp2, hp3, ?_⟩
  have heq : (fun b : Fin w => (sptParentSC n).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
      ⟨y.1 * w + b.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left y.2 b.2) (sptParentSC n).hOut.symm⟩) =
      fun b : Fin w => (sptParentYSC n y).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentYSC n y).hIn⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (sptParentYSC n y).hOut.symm⟩ := by
    funext b
    dsimp only [sptParentSC]
    exact scArray_eval_w hw_pos (fun y => sptParentYSC n y) _ y b
  rw [heq]; exact hp4

private lemma sptParentSC_gen :
    HasParamDirectCircuitGen 0 (fun n _ => (sptParentSC n).c) := by
  dsimp only [sptParentSC]
  let nNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => if n = 0 then 1 else n
  have hnNZ : IsLogspaceComputableFn 1 nNZ := ls_ite0 ls_n ls_n (ls_const 1)
  let ySafe : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => if a 0 < nNZ n a then a 0 else 0
  have hySafe : IsLogspaceComputableFn 1 ySafe := ls_ifLt (ls_proj 0) hnNZ (ls_proj 0) (ls_const 0)
  have hy_lt : ∀ n a, ySafe n a < nNZ n a := fun n a => by
    dsimp only [ySafe, nNZ]; split_ifs <;> omega
  have hY := sptParentYSC_gen nNZ ySafe hnNZ hySafe hy_lt
  have hw0 : IsLogspaceComputableFn 0 (fun n _ => sptW n) :=
    ls_add (ls_log2 (ls_add ls_n (ls_const 2))) (ls_const 1)
  exact scArray_hasParamDirectGen (fun n _ => n * n + n) (fun n _ => sptW n) (fun n _ => n)
    (fun n _ y => sptParentYSC n y) _
    (ls_add (ls_mul ls_n ls_n) ls_n) hw0 ls_n hY (fun n p y => by
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt y.2)
      have hmEq : nNZ n (Fin.snoc p y.1) = n := if_neg hn0
      have h0 : (Fin.snoc p y.1 : Fin 1 → ℕ) 0 = y.1 := by rw [Fin.snoc_zero]
      have hyEq : ySafe n (Fin.snoc p y.1) = y.1 := by dsimp only [ySafe]; rw [hmEq, h0, if_pos y.2]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (y1 : Fin m1) (y2 : Fin m2),
          y1.1 = y2.1 → (sptParentYSC m1 y1).c = (sptParentYSC m2 y2).c := by
        rintro m1 _ rfl ⟨y1, _⟩ ⟨y2, _⟩ hy'; simp only at hy'; subst hy'; rfl
      exact hcongr hmEq _ _ hyEq)

/-! ### Stage 3: Tree Reachability Circuit (`sptTreeReachSC`) -/

def sptParentEqASC (n : ℕ) (a b : Fin n) : SC (n * n + n) 1 :=
  let w := sptW n
  let constA := scConst (n * n + n) w fun bit => decide ((a.1 / 2 ^ bit.1) % 2 = 1)
  let pAndA := scShare (sptParentSC n) constA
  scPipe pAndA
    (scOf (eqBitsCircuit w) (eqBitsCircuit_numInputs w) (eqBitsCircuit_numOutputs w))
    (fun i =>
      if hi : i.1 < w then
        ⟨b.1 * w + i.1, by have hProd := mul_add_lt_mul_left b.2 hi; dsimp only [w] at hProd ⊢; omega⟩
      else
        ⟨n * w + (i.1 - w), by dsimp only [w] at *; omega⟩)

private lemma sptParentEqASC_size (n : ℕ) (a b : Fin n) :
    (sptParentEqASC n a b).c.size ≤ (sptParentSC n).c.size + sptW n + (16 * sptW n + 6) := by
  dsimp only [sptParentEqASC]
  rw [scPipe_size, scShare_size, scConst_size]
  have h := eqBitsCircuit_size (sptW n)
  dsimp only [scOf]; omega

private lemma sptParentEqASC_depth (n : ℕ) (a b : Fin n) :
    (sptParentEqASC n a b).c.circuitDepth ≤ (sptParentSC n).c.circuitDepth + Nat.log 2 (sptW n + 1) + 11 := by
  dsimp only [sptParentEqASC]
  refine le_trans (scPipe_depth _ _ _) ?_
  dsimp only [scOf]
  have h2 := scShare_depth (sptParentSC n) (scConst (n * n + n) (sptW n) fun bit => decide ((a.1 / 2 ^ bit.1) % 2 = 1))
  rw [scConst_depth, Nat.max_zero] at h2
  have h3 := eqBitsCircuit_circuitDepth (sptW n)
  omega

private lemma sptParentEqASC_eval (n : ℕ) (x : Fin (n * n + n) → Bool) (a b : Fin n) :
    let w := sptW n
    let parentVal (v : Fin n) : ℕ :=
      bitsToNat (fun bit : Fin w => (sptParentSC n).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
        ⟨v.1 * w + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left v.2 bit.2) (sptParentSC n).hOut.symm⟩)
    (sptParentEqASC n a b).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentEqASC n a b).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptParentEqASC n a b).hOut.symm⟩ = true ↔
    parentVal b = a.1 := by
  intro w parentVal
  have hn_lt : n < 2 ^ w := by
    dsimp only [w, sptW]; have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2); omega
  let pBits : Fin w → Bool := fun bit => (sptParentSC n).c.eval
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
    ⟨b.1 * w + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left b.2 bit.2) (sptParentSC n).hOut.symm⟩
  let aBits : Fin w → Bool := fun bit => decide ((a.1 / 2 ^ bit.1) % 2 = 1)
  let xEq : Fin (2 * w) → Bool := fun i =>
    if hi : i.1 < w then pBits ⟨i.1, hi⟩ else aBits ⟨i.1 - w, by omega⟩
  let constA := scConst (n * n + n) w fun bit => decide ((a.1 / 2 ^ bit.1) % 2 = 1)
  let pAndA := scShare (sptParentSC n) constA
  let wireMap : Fin (2 * w) → Fin (n * w + w) := fun i =>
    if hi : i.1 < w then ⟨b.1 * w + i.1, by have := mul_add_lt_mul_left b.2 hi; omega⟩
    else ⟨n * w + (i.1 - w), by omega⟩
  have hpipe : (sptParentEqASC n a b).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentEqASC n a b).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptParentEqASC n a b).hOut.symm⟩ =
      (eqBitsCircuit w).eval
        (fun i => xEq ⟨i.1, Nat.lt_of_lt_of_eq i.2 (eqBitsCircuit_numInputs w)⟩)
        ⟨0, by simp⟩ := by
    dsimp only [sptParentEqASC]
    refine (scPipe_eval pAndA
      (scOf (eqBitsCircuit w) (eqBitsCircuit_numInputs w) (eqBitsCircuit_numOutputs w))
      wireMap _ _).trans ?_
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    have hi2' : i < 2 * w := Nat.lt_of_lt_of_eq hi1 (eqBitsCircuit_numInputs w)
    by_cases hi : i < w
    · have hw1 : (wireMap ⟨i, hi2'⟩).1 = b.1 * w + i := by dsimp only [wireMap]; rw [dif_pos hi]
      refine (scShare_eval_left (sptParentSC n) constA _ _
        (by dsimp only; rw [hw1]; exact mul_add_lt_mul_left b.2 hi)).trans ?_
      dsimp only [xEq]; rw [dif_pos hi]; dsimp only [pBits]
      exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; exact hw1)
    · have hw2 : (wireMap ⟨i, hi2'⟩).1 = n * w + (i - w) := by dsimp only [wireMap]; rw [dif_neg hi]
      refine (scShare_eval_right (sptParentSC n) constA _ _ (by dsimp only; rw [hw2]; dsimp only [w]; omega)).trans ?_
      refine (scConst_eval _ _ _).trans ?_
      have hidx : (wireMap ⟨i, hi2'⟩).1 - n * sptW n = i - w := by rw [hw2]; dsimp only [w]; omega
      dsimp only [xEq]; rw [dif_neg hi]; dsimp only [aBits]
      exact congrArg (fun k => decide ((a.1 / 2 ^ k) % 2 = 1)) hidx
  refine (Iff.of_eq (congrArg (· = true) hpipe)).trans ?_
  refine (eqBitsCircuit_eval w xEq).trans ?_
  have hiff : (∀ bit : Fin w, pBits bit = aBits bit) ↔ parentVal b = a.1 := by
    rw [← bitsToNat_encode a.1 (lt_trans a.2 hn_lt)]
    change (∀ bit : Fin w, pBits bit = aBits bit) ↔ bitsToNat pBits = bitsToNat aBits
    rw [bitsToNat_eq_iff]; exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  refine Iff.trans ⟨fun h bit => ?_, fun h bit => ?_⟩ hiff
  · have := h bit; dsimp only [xEq] at this
    simp only [bit.2, ↓reduceDIte, show ¬ w + bit.1 < w by omega, Nat.add_sub_cancel_left] at this; exact this
  · dsimp only [xEq]
    simp only [bit.2, ↓reduceDIte, show ¬ w + bit.1 < w by omega, Nat.add_sub_cancel_left]; exact h bit

private lemma sptParentEqASC_gen {k : ℕ} (m a b : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (ha_lt : ∀ n p, a n p < m n p) (hb_lt : ∀ n p, b n p < m n p) :
    HasParamDirectCircuitGen k (fun n p => (sptParentEqASC (m n p) ⟨a n p, ha_lt n p⟩ ⟨b n p, hb_lt n p⟩).c) := by
  dsimp only [sptParentEqASC]
  have hni := ls_add (ls_mul hm hm) hm
  have hw : IsLogspaceComputableFn k (fun n p => sptW (m n p)) :=
    ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  have hpar : HasParamDirectCircuitGen k (fun n p => (sptParentSC (m n p)).c) :=
    hasParamDirectCircuitGen_substN_zero (fun n _ => (sptParentSC n).c) sptParentSC_gen m hm
  have hconstA : HasParamDirectCircuitGen k (fun n p =>
      (scConst (m n p * m n p + m n p) (sptW (m n p)) fun bit => decide ((a n p / 2 ^ bit.1) % 2 = 1)).c) := by
    refine constCircuit_hasParamDirectGen _ (fun n p => sptW (m n p)) _ hni hw ?_
    have hw_w := isLogspaceComputableFn_weakenLast hw
    have ha_w := isLogspaceComputableFn_weakenLast ha
    have hbit := ls_proj (k := k + 1) (Fin.last k)
    have hbt := ls_bitTest ha_w hbit
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ls_ifLt hbit hw_w (ls_ifEq hbt (ls_const 1) (ls_const 1) (ls_const 0)) (ls_const 0))
    dsimp only
    by_cases hlt : q (Fin.last k) < sptW (m n fun i => q i.castSucc)
    · rw [dif_pos hlt, if_pos hlt]
      rcases Nat.mod_two_eq_zero_or_one (a n (fun i => q i.castSucc) / 2 ^ q (Fin.last k)) with hm | hm <;> simp [hm]
    · rw [dif_neg hlt, if_neg hlt]
  have hpAndA := scShare_hasParamDirectGen (fun n p => sptParentSC (m n p)) _ hpar hconstA
  refine scPipe_hasParamDirectGen _
    (fun n p => scOf (eqBitsCircuit (sptW (m n p))) (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
    _ hpAndA (eqBitsCircuit_hasParamDirectGen (fun n p => sptW (m n p)) hw) ?_
  have hi := ls_proj (k := k + 1) (Fin.last k)
  have hm_w := isLogspaceComputableFn_weakenLast hm
  have hw_w := isLogspaceComputableFn_weakenLast hw
  have hb_w := isLogspaceComputableFn_weakenLast hb
  refine isLogspaceComputableFn_congr (fun n q => ?_)
    (ls_ifLt hi (ls_mul (ls_const 2) hw_w)
      (ls_ifLt hi hw_w
        (ls_add (ls_mul hb_w hw_w) hi)
        (ls_add (ls_mul hm_w hw_w) (ls_sub hi hw_w)))
      (ls_const 0))
  dsimp only; split_ifs <;> rfl

def sptTreeAdjCellSC (n : ℕ) (a b : Fin n) : SC (n * n + n) 1 :=
  let notRootB := scPipeDirect
    (scWire (n * n + n) 1 fun _ => ⟨n * n + b.1, by omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  let adjAB := scWire (n * n + n) 1 fun _ =>
    ⟨a.1 * n + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ _)⟩
  let triple := scCastOut (by decide : 1 + (1 + 1) = 3) (scShare notRootB (scShare adjAB (sptParentEqASC n a b)))
  scPipeDirect triple
    (scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))

private lemma sptTreeAdjCellSC_size (n : ℕ) (a b : Fin n) :
    (sptTreeAdjCellSC n a b).c.size ≤ (sptParentSC n).c.size + 17 * sptW n + 26 := by
  dsimp only [sptTreeAdjCellSC]
  rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scWire_size,
    scShare_size, scWire_size]
  have hnot := bitwiseNotCircuit_size 1
  have hbt := balancedBoolTreeCircuit_size 3 false
  have heq := sptParentEqASC_size n a b
  dsimp only [scOf]; omega

private lemma sptTreeAdjCellSC_depth (n : ℕ) (a b : Fin n) :
    (sptTreeAdjCellSC n a b).c.circuitDepth ≤ (sptParentSC n).c.circuitDepth + Nat.log 2 (sptW n + 1) + 16 := by
  dsimp only [sptTreeAdjCellSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  have h2 := scShare_depth
    (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + b.1, by omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)))
    (scShare (scWire (n * n + n) 1 fun _ => ⟨a.1 * n + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ _)⟩)
      (sptParentEqASC n a b))
  have h3 := scPipeDirect_depth (scWire (n * n + n) 1 fun _ => ⟨n * n + b.1, by omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  rw [scWire_depth] at h3
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have h4 := scShare_depth
    (scWire (n * n + n) 1 fun _ => ⟨a.1 * n + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ _)⟩)
    (sptParentEqASC n a b)
  rw [scWire_depth, Nat.zero_max] at h4
  have h5 := sptParentEqASC_depth n a b
  have h6 := balancedBoolTreeCircuit_circuitDepth 3 false
  have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
  dsimp only [scOf] at *
  have hmax : max _ _ ≤ (sptParentSC n).c.circuitDepth + Nat.log 2 (sptW n + 1) + 11 :=
    max_le (by omega) (by omega)
  omega

private lemma sptTreeAdjCellSC_eval (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (a b : Fin n) :
    let w := sptW n
    let parentVal (v : Fin n) : ℕ :=
      bitsToNat (fun bit : Fin w => (sptParentSC n).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
        ⟨v.1 * w + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left v.2 bit.2) (sptParentSC n).hOut.symm⟩)
    (sptTreeAdjCellSC n a b).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptTreeAdjCellSC n a b).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptTreeAdjCellSC n a b).hOut.symm⟩ =
    (decide (b ≠ root) && adj a b && decide (parentVal b = a.1)) := by
  intro w parentVal
  dsimp only [sptTreeAdjCellSC]
  rw [Bool.eq_iff_iff]
  refine (scTripleAnd_eval _ _ _ x).trans ?_
  have h0 : (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + b.1, by omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scPipeDirect _ _).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scPipeDirect _ _).hOut.symm⟩ = true ↔ b ≠ root := by
    have hev : (scPipeDirect (scWire (n * n + n) 1 fun _ => ⟨n * n + b.1, by omega⟩)
        (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scPipeDirect _ _).hIn⟩)
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scPipeDirect _ _).hOut.symm⟩ = !decide (b = root) := by
      refine (scPipeDirect_eval _ _ _ _).trans ((bitwiseNotCircuit_eval 1 _ _).trans ?_)
      congr 1; exact (scWire_eval _ _ _).trans (hroot b)
    refine (Iff.of_eq (congrArg (· = true) hev)).trans ?_
    simp
  have h1 : (scWire (n * n + n) 1 fun _ =>
      ⟨a.1 * n + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ _)⟩).c.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (scWire _ _ _).hIn⟩)
      ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (scWire _ _ _).hOut.symm⟩ = adj a b :=
    (scWire_eval _ _ _).trans (hadj a b)
  have h2 := sptParentEqASC_eval n x a b
  refine (and_congr h0 (and_congr (Iff.of_eq (congrArg (· = true) h1)) h2)).trans ?_
  simp [parentVal, w, Bool.and_eq_true, and_assoc]

private lemma sptTreeAdjCellSC_gen {k : ℕ} (m a b : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (ha_lt : ∀ n p, a n p < m n p) (hb_lt : ∀ n p, b n p < m n p) :
    HasParamDirectCircuitGen k (fun n p => (sptTreeAdjCellSC (m n p) ⟨a n p, ha_lt n p⟩ ⟨b n p, hb_lt n p⟩).c) := by
  dsimp only [sptTreeAdjCellSC]
  have hni := ls_add (ls_mul hm hm) hm
  let notRootB := fun n p => scPipeDirect
    (scWire (m n p * m n p + m n p) 1 fun _ => ⟨m n p * m n p + b n p, by have := hb_lt n p; omega⟩)
    (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  let adjAB := fun n p => scWire (m n p * m n p + m n p) 1 fun _ =>
    ⟨a n p * m n p + b n p, Nat.lt_of_lt_of_le (mul_add_lt_mul_left (ha_lt n p) (hb_lt n p)) (Nat.le_add_right _ _)⟩
  let triple := fun n p => scCastOut (by decide : 1 + (1 + 1) = 3)
    (scShare (notRootB n p) (scShare (adjAB n p) (sptParentEqASC (m n p) ⟨a n p, ha_lt n p⟩ ⟨b n p, hb_lt n p⟩)))
  have hrootB : HasParamDirectCircuitGen k (fun n p =>
      (scWire (m n p * m n p + m n p) 1 fun _ => ⟨m n p * m n p + b n p, by have := hb_lt n p; omega⟩).c) := by
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hni (ls_const 1) ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ls_ifLt hi (ls_const 1) (ls_add (isLogspaceComputableFn_weakenLast (ls_mul hm hm)) (isLogspaceComputableFn_weakenLast hb)) (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnotRootB : HasParamDirectCircuitGen k (fun n p => (notRootB n p).c) :=
    scPipeDirect_hasParamDirectGen
      (fun n p => scWire (m n p * m n p + m n p) 1 fun _ => ⟨m n p * m n p + b n p, by have := hb_lt n p; omega⟩)
      (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
      hrootB (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  have hadjAB : HasParamDirectCircuitGen k (fun n p => (adjAB n p).c) := by
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hni (ls_const 1) ?_
    have hi := ls_proj (k := k + 1) (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ls_ifLt hi (ls_const 1)
        (ls_add (ls_mul (isLogspaceComputableFn_weakenLast ha) (isLogspaceComputableFn_weakenLast hm))
          (isLogspaceComputableFn_weakenLast hb))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hadjEq := scShare_hasParamDirectGen adjAB
    (fun n p => sptParentEqASC (m n p) ⟨a n p, ha_lt n p⟩ ⟨b n p, hb_lt n p⟩)
    hadjAB (sptParentEqASC_gen m a b hm ha hb ha_lt hb_lt)
  have htriple : HasParamDirectCircuitGen k (fun n p => (triple n p).c) :=
    scShare_hasParamDirectGen notRootB _ hnotRootB hadjEq
  exact scPipeDirect_hasParamDirectGen triple
    (fun _ _ => scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))
    htriple (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3))

def sptTreeAdjCellAtSC (n : ℕ) (ab : Fin (n * n)) : SC (n * n + n) 1 :=
  have hn_pos : 0 < n := by
    by_contra h; push Not at h
    have h0 : n = 0 := by omega
    subst h0; exact Nat.not_lt_zero _ ab.2
  sptTreeAdjCellSC n ⟨ab.1 / n, div_lt_of_lt_mul_left ab.2⟩ ⟨ab.1 % n, Nat.mod_lt _ hn_pos⟩

def sptTreeAdjSC (n : ℕ) : SC (n * n + n) (n * n) :=
  scCastOut (mul_one (n * n))
    (scArray (n * n + n) 1 (n * n) (sptTreeAdjCellAtSC n))

private lemma sptTreeAdjSC_size (n : ℕ) :
    (sptTreeAdjSC n).c.size ≤ (n * n) * ((sptParentSC n).c.size + 17 * sptW n + 27) := by
  dsimp only [sptTreeAdjSC]; rw [scCastOut_size]
  exact scArray_size_le (n * n + n) 1 (n * n) (sptTreeAdjCellAtSC n)
    ((sptParentSC n).c.size + 17 * sptW n + 26)
    (fun ab => sptTreeAdjCellSC_size n _ _)

private lemma sptTreeAdjSC_depth (n : ℕ) :
    (sptTreeAdjSC n).c.circuitDepth ≤ (sptParentSC n).c.circuitDepth + Nat.log 2 (sptW n + 1) + 16 := by
  dsimp only [sptTreeAdjSC]; rw [scCastOut_depth]
  exact scArray_depth_le (n * n + n) 1 (n * n) (sptTreeAdjCellAtSC n)
    ((sptParentSC n).c.circuitDepth + Nat.log 2 (sptW n + 1) + 16)
    (fun ab => sptTreeAdjCellSC_depth n _ _)

private lemma sptTreeAdjSC_gen :
    HasParamDirectCircuitGen 0 (fun n _ => (sptTreeAdjSC n).c) := by
  dsimp only [sptTreeAdjSC, scCastOut]
  let nNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => if n = 0 then 1 else n
  have hnNZ : IsLogspaceComputableFn 1 nNZ := ls_ite0 ls_n ls_n (ls_const 1)
  have hnNZ_pos : ∀ n a, 0 < nNZ n a := fun n a => by dsimp only [nNZ]; split_ifs <;> omega
  let abSafe : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => if a 0 < nNZ n a * nNZ n a then a 0 else 0
  have habSafe : IsLogspaceComputableFn 1 abSafe :=
    ls_ifLt (ls_proj 0) (ls_mul hnNZ hnNZ) (ls_proj 0) (ls_const 0)
  have hab_lt : ∀ n a, abSafe n a < nNZ n a * nNZ n a := fun n a => by
    dsimp only [abSafe]; split_ifs with h
    · exact h
    · exact Nat.mul_pos (hnNZ_pos n a) (hnNZ_pos n a)
  let a1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => abSafe n a / nNZ n a
  let b1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => abSafe n a % nNZ n a
  have ha1 : IsLogspaceComputableFn 1 a1 := ls_div habSafe hnNZ
  have hb1 : IsLogspaceComputableFn 1 b1 := ls_mod habSafe hnNZ
  have ha1_lt : ∀ n a, a1 n a < nNZ n a := fun n a => div_lt_of_lt_mul_left (hab_lt n a)
  have hb1_lt : ∀ n a, b1 n a < nNZ n a := fun n a => Nat.mod_lt _ (hnNZ_pos n a)
  have hcell := sptTreeAdjCellSC_gen nNZ a1 b1 hnNZ ha1 hb1 ha1_lt hb1_lt
  exact scArray_hasParamDirectGen (fun n _ => n * n + n) (fun _ _ => 1) (fun n _ => n * n)
    (fun n _ ab => sptTreeAdjCellAtSC n ab)
    _ (ls_add (ls_mul ls_n ls_n) ls_n) (ls_const 1) (ls_mul ls_n ls_n) hcell (fun n p ab => by
      dsimp only [sptTreeAdjCellAtSC]
      have hn0 : n ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ ab.2
      have hmEq : nNZ n (Fin.snoc p ab.1) = n := if_neg hn0
      have h0 : (Fin.snoc p ab.1 : Fin 1 → ℕ) 0 = ab.1 := by rw [Fin.snoc_zero]
      have habEq : abSafe n (Fin.snoc p ab.1) = ab.1 := by dsimp only [abSafe]; rw [hmEq, h0, if_pos ab.2]
      have haEq : a1 n (Fin.snoc p ab.1) = ab.1 / n := by dsimp only [a1]; rw [habEq, hmEq]
      have hbEq : b1 n (Fin.snoc p ab.1) = ab.1 % n := by dsimp only [b1]; rw [habEq, hmEq]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (u1 : Fin m1) (u2 : Fin m2) (v1 : Fin m1) (v2 : Fin m2),
          u1.1 = u2.1 → v1.1 = v2.1 → (sptTreeAdjCellSC m1 u1 v1).c = (sptTreeAdjCellSC m2 u2 v2).c := by
        rintro m1 _ rfl ⟨u1, _⟩ ⟨u2, _⟩ ⟨v1, _⟩ ⟨v2, _⟩ hu hv
        simp only at hu hv; subst hu; subst hv; rfl
      exact hcongr hmEq _ _ _ _ haEq hbEq)

def sptTreeReachSC (n : ℕ) : SC (n * n + n) (n * n) :=
  let treePow := scPipeDirect (sptTreeAdjSC n)
    (scOf (boolMatPowBatchCircuit n) (boolMatPowBatchCircuit_numInputs n) (boolMatPowBatchCircuit_numOutputs n))
  scPipe treePow (scWire (n * n) (n * n) id) fun i =>
    ⟨n * (n * n) + i.1, by
      have h1 : i.1 < n * n := i.2
      calc n * (n * n) + i.1 < n * (n * n) + n * n := Nat.add_lt_add_left h1 _
        _ = (n + 1) * (n * n) := by ring⟩

private lemma sptTreeReachSC_size :
    ∃ p : Polynomial ℕ, ∀ n, (sptTreeReachSC n).c.size ≤ p.eval n := by
  obtain ⟨pp, hpp⟩ := sptParentSC_size
  obtain ⟨pb, hpb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.1
  let wB : Polynomial ℕ := Polynomial.X + Polynomial.C 2
  refine ⟨Polynomial.X ^ 2 * (pp + Polynomial.C 17 * wB + Polynomial.C 27) + pb + Polynomial.X ^ 2, fun n => ?_⟩
  dsimp only [sptTreeReachSC]
  rw [scPipe_size, scPipeDirect_size, scWire_size]; dsimp only [scOf]
  have hpp_n := hpp n; have hpb_n := hpb n
  have hw_le : sptW n ≤ n + 2 := sptW_le n
  have hta := sptTreeAdjSC_size n
  have hmul : (n * n) * ((sptParentSC n).c.size + 17 * sptW n + 27) ≤
      (n * n) * (pp.eval n + 17 * (n + 2) + 27) :=
    Nat.mul_le_mul_left (n * n) (by omega)
  simp only [wB, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [sq]; omega

private lemma sptTreeReachSC_depth :
    ∃ c : ℕ, ∀ n, (sptTreeReachSC n).c.circuitDepth ≤ c * (Nat.log 2 (n + 2)) ^ 2 := by
  obtain ⟨cp, hcp⟩ := sptParentSC_depth
  obtain ⟨cb, hcb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.2
  refine ⟨cp + cb + 25, fun n => ?_⟩
  dsimp only [sptTreeReachSC]
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have h1sq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.one_le_pow 2 _ hlog1
  have hlog_sq : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
    simpa [sq] using Nat.mul_le_mul_left (Nat.log 2 (n + 2)) hlog1
  have hw_le : sptW n ≤ n + 2 := sptW_le n
  have hlog_w1 : Nat.log 2 (sptW n + 1) ≤ Nat.log 2 (n + 2) + 1 := by
    have h1 : sptW n + 1 ≤ 2 * (n + 2) := by omega
    calc Nat.log 2 (sptW n + 1) ≤ Nat.log 2 (2 * (n + 2)) := Nat.log_mono_right h1
      _ = Nat.log 2 (n + 2) + 1 := by rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
  refine le_trans (scPipe_depth _ _ _) ?_
  rw [scWire_depth]
  have h2 := scPipeDirect_depth (sptTreeAdjSC n)
    (scOf (boolMatPowBatchCircuit n) (boolMatPowBatchCircuit_numInputs n) (boolMatPowBatchCircuit_numOutputs n))
  dsimp only [scOf] at h2 ⊢
  have h3 := sptTreeAdjSC_depth n
  have hcp_n := hcp n; have hcb_n := hcb n
  have hmul : (cp + cb + 25) * (Nat.log 2 (n + 2)) ^ 2 =
      cp * (Nat.log 2 (n + 2)) ^ 2 + cb * (Nat.log 2 (n + 2)) ^ 2 + 25 * (Nat.log 2 (n + 2)) ^ 2 := by ring
  omega

private lemma sptTreeReachSC_gen :
    HasParamDirectCircuitGen 0 (fun n _ => (sptTreeReachSC n).c) := by
  dsimp only [sptTreeReachSC]
  have htp := scPipeDirect_hasParamDirectGen (fun n _ => sptTreeAdjSC n)
    (fun n _ => scOf (boolMatPowBatchCircuit n) (boolMatPowBatchCircuit_numInputs n) (boolMatPowBatchCircuit_numOutputs n))
    sptTreeAdjSC_gen (boolMatPowBatchCircuit_hasParamDirectGen_param (fun n _ => n) ls_n)
  have hnn : IsLogspaceComputableFn 0 (fun n _ => n * n) := ls_mul ls_n ls_n
  have hid : HasParamDirectCircuitGen 0 (fun n _ => (scWire (n * n) (n * n) id).c) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ hnn hnn ?_
    have hi := ls_proj (k := 1) (Fin.last 0)
    have hnn_w := isLogspaceComputableFn_weakenLast hnn
    refine isLogspaceComputableFn_congr (fun n a => ?_) (ls_ifLt hi hnn_w hi (ls_const 0))
    dsimp only; split_ifs <;> rfl
  refine scPipe_hasParamDirectGen _ (fun n _ => scWire (n * n) (n * n) id) _ htp hid ?_
  have hi := ls_proj (k := 1) (Fin.last 0)
  have hn_w := isLogspaceComputableFn_weakenLast (ls_n (k := 0))
  have hnn_w := ls_mul hn_w hn_w
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ls_ifLt hi hnn_w (ls_add (ls_mul hn_w hnn_w) hi) (ls_const 0))
  dsimp only; split_ifs <;> rfl

/-! ### Public `shortestPathTreeCircuit` Definition and Specification -/

def shortestPathTreeSC (n : ℕ) :
    SC (n * n + n) (n * sptW n + n * sptW n + n * n) :=
  scShare (scShare (sptDistSC n) (sptParentSC n)) (sptTreeReachSC n)

/-- Boolean graph shortest-path tree circuit on `n` vertices given `(adj : Fin (n*n) → Bool, root : Fin n)`:
computes `dist` (`n * wDist` bits), `parent` (`n * wDist` bits), and `treeReach` (`n * n` bits)
in `O(log² n)` depth (`wDist = Nat.log 2 (n + 2) + 1`). -/
def shortestPathTreeCircuit (n : ℕ) : BoolCircuit :=
  (shortestPathTreeSC n).c

@[simp] lemma shortestPathTreeCircuit_numInputs (n : ℕ) :
    (shortestPathTreeCircuit n).numInputs = n * n + n :=
  (shortestPathTreeSC n).hIn

@[simp] lemma shortestPathTreeCircuit_numOutputs (n : ℕ) :
    (shortestPathTreeCircuit n).numOutputs =
      n * (Nat.log 2 (n + 2) + 1) + n * (Nat.log 2 (n + 2) + 1) + n * n :=
  (shortestPathTreeSC n).hOut

/-- Exact evaluation of the `treeReach` output block of `shortestPathTreeCircuit n`:
entry `(a, b)` is `true` iff `b` is reachable from `a` along the BFS parent tree edges
`treeAdj u v := (v ≠ root) && adj u v && (parentBits v == u)`. -/
lemma shortestPathTreeCircuit_eval_treeReach (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (a b : Fin n) :
    let w := sptW n
    let out := (shortestPathTreeCircuit n).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs n)⟩)
    let parentVal (v : Fin n) : ℕ :=
      bitsToNat (fun bit : Fin w => out ⟨n * w + v.1 * w + bit.1, by
        have hProd := mul_add_lt_mul_left v.2 bit.2
        have hOut := shortestPathTreeCircuit_numOutputs n
        dsimp only [w, sptW] at hProd ⊢; omega⟩)
    let treeAdj (u v : Fin n) : Bool :=
      decide (v ≠ root) && adj u v && decide (parentVal v = u.1)
    out ⟨n * w + n * w + a.1 * n + b.1, by
      have hProd := mul_add_lt_mul_left a.2 b.2
      have hOut := shortestPathTreeCircuit_numOutputs n
      dsimp only [w, sptW] at hProd ⊢; omega⟩ = true ↔
    DiReach (fun u v => treeAdj u v = true) a b := by
  intro w out parentVal treeAdj
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.2)
  have hpar_eq : ∀ v : Fin n, parentVal v =
      bitsToNat (fun bit : Fin w => (sptParentSC n).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptParentSC n).hIn⟩)
        ⟨v.1 * w + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left v.2 bit.2) (sptParentSC n).hOut.symm⟩) := by
    intro v; dsimp only [parentVal, out, shortestPathTreeCircuit, shortestPathTreeSC]
    congr 1; funext bit
    have hProd := mul_add_lt_mul_left v.2 bit.2
    refine (scShare_eval_left _ _ _ _ (by dsimp only [w] at hProd ⊢; omega)).trans ?_
    refine (scShare_eval_right _ _ _ _ (by dsimp only [w] at hProd ⊢; omega)).trans ?_
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only [w]; omega)
  have htreeAdj_eq : ∀ u v : Fin n,
      (sptTreeAdjCellSC n u v).c.eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (sptTreeAdjCellSC n u v).hIn⟩)
        ⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one (sptTreeAdjCellSC n u v).hOut.symm⟩ = treeAdj u v := by
    intro u v
    refine (sptTreeAdjCellSC_eval n adj root x hadj hroot u v).trans ?_
    dsimp only [treeAdj]; rw [hpar_eq v]
  have hbmp := (boolMatPowBatchCircuit_correct_and_uniform.1 n treeAdj
    (fun k => treeAdj ⟨k.1 / n, div_lt_of_lt_mul_left k.2⟩ ⟨k.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩)
    (fun i j => by
      have hdiv : (i.1 * n + j.1) / n = i.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hn0), Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (i.1 * n + j.1) % n = j.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
      congr 1 <;> ext <;> assumption)).2 a b
  have hev : out ⟨n * w + n * w + a.1 * n + b.1, by
      have hProd := mul_add_lt_mul_left a.2 b.2
      have hOut := shortestPathTreeCircuit_numOutputs n
      dsimp only [w, sptW] at hProd ⊢; omega⟩ =
      boolMatPow (fun u v => decide (u = v) || treeAdj u v) n a b := by
    dsimp only [out, shortestPathTreeCircuit, shortestPathTreeSC]
    refine (scShare_eval_right _ _ _ _ (by dsimp only [w]; omega)).trans ?_
    dsimp only [sptTreeReachSC]
    refine (scPipe_eval _ _ _ _ _).trans ((scWire_eval _ _ _).trans ((scPipeDirect_eval _ _ _ _).trans ?_))
    refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ (by dsimp only [id, w]; omega)).trans hbmp
    have hk_lt : k < n * n := Nat.lt_of_lt_of_eq hk1 (boolMatPowBatchCircuit_numInputs n)
    dsimp only [sptTreeAdjSC]
    refine (scArray_eval_1 _ _ _ hk_lt).trans ?_
    dsimp only [sptTreeAdjCellAtSC]
    exact htreeAdj_eq ⟨k / n, div_lt_of_lt_mul_left hk_lt⟩ ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
  refine (Iff.of_eq (congrArg (· = true) hev)).trans ?_
  exact boolMatPow_reach_iff_diReach treeAdj a b

/-- `shortestPathTreeCircuit n` computes BFS distances `dist`, BFS parents `parent`, and tree
reachability `treeReach` in polynomial size, `O(log² n)` depth, and `HasParamDirectCircuitGen 0`. -/
lemma shortestPathTreeCircuit_correct_and_uniform :
    (∀ n (adj : Fin n → Fin n → Bool) (root : Fin n) (x : Fin (n * n + n) → Bool),
      (∀ a b : Fin n, x ⟨a.1 * n + b.1,
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b) →
      (∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root)) →
      let w := Nat.log 2 (n + 2) + 1
      let out := (shortestPathTreeCircuit n).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs n)⟩)
      let bfsDist (y : Fin n) : ℕ :=
        ((List.range n).find? fun t => boolMatPow adj t root y).getD 0
      (∀ y : Fin n, DiReach (fun a b => adj a b = true) root y →
        bitsToNat (fun b : Fin w => out ⟨y.1 * w + b.1, by
          have hProd := mul_add_lt_mul_left y.2 b.2
          have hOut := shortestPathTreeCircuit_numOutputs n
          dsimp only [w] at hProd ⊢
          omega⟩) = bfsDist y) ∧
      (∀ y : Fin n, y ≠ root → DiReach (fun a b => adj a b = true) root y →
        ∃ p : Fin n, adj p y = true ∧ bfsDist p + 1 = bfsDist y ∧
          bitsToNat (fun b : Fin w => out ⟨n * w + y.1 * w + b.1, by
            have hProd := mul_add_lt_mul_left y.2 b.2
            have hOut := shortestPathTreeCircuit_numOutputs n
            dsimp only [w] at hProd ⊢
            omega⟩) = p.1)) ∧
    HasParamDirectCircuitGen 0 (fun n _ => shortestPathTreeCircuit n) ∧
    (∃ p : Polynomial ℕ, ∀ n, (shortestPathTreeCircuit n).size ≤ p.eval n) ∧
    (∃ c : ℕ, ∀ n, (shortestPathTreeCircuit n).circuitDepth ≤ c * (Nat.log 2 (n + 2)) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n adj root x hadj hroot
    refine ⟨fun y _ => ?_, fun y hy_ne hreach => ?_⟩
    · have hd := sptDistSC_eval n adj root x hadj hroot y
      refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) hd
      dsimp only [shortestPathTreeCircuit, shortestPathTreeSC]
      have hProd := mul_add_lt_mul_left y.2 b.2
      refine (scShare_eval_left _ _ _ _ (by dsimp only [sptW] at hProd ⊢; omega)).trans ?_
      refine (scShare_eval_left _ _ _ _ (by dsimp only [sptW] at hProd ⊢; omega)).trans ?_
      exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    · obtain ⟨p, hp1, hp2, _, hp4⟩ := sptParentSC_eval n adj root x hadj hroot y hy_ne hreach
      refine ⟨p, hp1, hp2, ?_⟩
      refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) hp4
      dsimp only [shortestPathTreeCircuit, shortestPathTreeSC]
      have hProd := mul_add_lt_mul_left y.2 b.2
      refine (scShare_eval_left _ _ _ _ (by dsimp only [sptW] at hProd ⊢; omega)).trans ?_
      refine (scShare_eval_right _ _ _ _ (by dsimp only [sptW] at hProd ⊢; omega)).trans ?_
      exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only [sptW]; omega)
  · dsimp only [shortestPathTreeCircuit, shortestPathTreeSC]
    exact scShare_hasParamDirectGen _ _
      (scShare_hasParamDirectGen (fun n _ => sptDistSC n) (fun n _ => sptParentSC n)
        sptDistSC_gen sptParentSC_gen)
      sptTreeReachSC_gen
  · obtain ⟨pd, hpd⟩ := sptDistSC_size
    obtain ⟨pp, hpp⟩ := sptParentSC_size
    obtain ⟨pt, hpt⟩ := sptTreeReachSC_size
    refine ⟨pd + pp + pt, fun n => ?_⟩
    dsimp only [shortestPathTreeCircuit, shortestPathTreeSC]
    rw [scShare_size, scShare_size]
    have h1 := hpd n; have h2 := hpp n; have h3 := hpt n
    simp only [Polynomial.eval_add]; omega
  · obtain ⟨cd, hcd⟩ := sptDistSC_depth
    obtain ⟨cp, hcp⟩ := sptParentSC_depth
    obtain ⟨ct, hct⟩ := sptTreeReachSC_depth
    refine ⟨max (max cd cp) ct, fun n => ?_⟩
    dsimp only [shortestPathTreeCircuit, shortestPathTreeSC]
    refine le_trans (scShare_depth _ _) (max_le (le_trans (scShare_depth _ _)
      (max_le (le_trans (hcd n) (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _))))
        (le_trans (hcp n) (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _))))))
      (le_trans (hct n) (Nat.mul_le_mul_right _ (le_max_right _ _))))

/-- The BFS parent decoded by `shortestPathTreeCircuit n` for any reachable `y ≠ root` is the
minimum-index vertex `p : Fin n` with `adj p y = true` and `bfsDist p + 1 = bfsDist y`. -/
lemma shortestPathTreeCircuit_eval_parent_min (n : ℕ) (adj : Fin n → Fin n → Bool) (root : Fin n)
    (x : Fin (n * n + n) → Bool)
    (hadj : ∀ a b : Fin n, x ⟨a.1 * n + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ n)⟩ = adj a b)
    (hroot : ∀ r : Fin n, x ⟨n * n + r.1, by omega⟩ = decide (r = root))
    (y : Fin n) (hy_ne : y ≠ root) (hreach : DiReach (fun a b => adj a b = true) root y) :
    let w := Nat.log 2 (n + 2) + 1
    let out := (shortestPathTreeCircuit n).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs n)⟩)
    let bfsDist (z : Fin n) : ℕ :=
      ((List.range n).find? fun t => boolMatPow adj t root z).getD 0
    ∃ p : Fin n, adj p y = true ∧ bfsDist p + 1 = bfsDist y ∧
      (∀ q : Fin n, q.1 < p.1 → ¬ (adj q y = true ∧ bfsDist q + 1 = bfsDist y)) ∧
      bitsToNat (fun b : Fin w => out ⟨n * w + y.1 * w + b.1, by
        have hProd := mul_add_lt_mul_left y.2 b.2
        have hOut := shortestPathTreeCircuit_numOutputs n
        dsimp only [w] at hProd ⊢
        omega⟩) = p.1 := by
  intro w out bfsDist
  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := sptParentSC_eval n adj root x hadj hroot y hy_ne hreach
  refine ⟨p, hp1, hp2, hp3, ?_⟩
  refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) hp4
  dsimp only [out, shortestPathTreeCircuit, shortestPathTreeSC]
  have hProd := mul_add_lt_mul_left y.2 b.2
  refine (scShare_eval_left _ _ _ _ (by dsimp only [w, sptW] at hProd ⊢; omega)).trans ?_
  refine (scShare_eval_right _ _ _ _ (by dsimp only [w, sptW] at hProd ⊢; omega)).trans ?_
  exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only [w, sptW]; omega)

lemma shortestPathTreeCircuit_hasParamDirectGen_param {k : ℕ}
    (m : ℕ → (Fin k → ℕ) → ℕ) (hm : IsLogspaceComputableFn k m) :
    HasParamDirectCircuitGen k (fun N p => shortestPathTreeCircuit (m N p)) :=
  hasParamDirectCircuitGen_substN_zero (fun n _ => shortestPathTreeCircuit n)
    shortestPathTreeCircuit_correct_and_uniform.2.1 m hm

end RealCorankOneMonoids

module

public import RealCorankOneMonoids.NC2ShortestPathTree
public import RealCorankOneMonoids.NC2ClearDenom
public import RealCorankOneMonoids.NC2PropEquiv

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-! ### Stage 0: Lightweight `SC`, Logspace, and Sorting Helpers -/

def optNZ (n : ℕ) : ℕ := if n = 0 then 1 else n

lemma optNZ_pos (n : ℕ) : 0 < optNZ n := by dsimp only [optNZ]; split_ifs <;> omega

private lemma optNZ_ne_zero (n : ℕ) : optNZ n ≠ 0 := Nat.ne_of_gt (optNZ_pos n)

lemma optNZ_eq_self {n : ℕ} (hn : n ≠ 0) : optNZ n = n := if_neg hn

def optFin (i bound : ℕ) (hb : 0 < bound) : Fin bound :=
  ⟨if i < bound then i else 0, by split_ifs <;> omega⟩

private lemma optFin_of_lt {i bound : ℕ} (hb : 0 < bound) (hi : i < bound) :
    optFin i bound hb = ⟨i, hi⟩ := Fin.ext (if_pos hi)

lemma ls_ifLt {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p < b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifLt a b f g ha hb hf hg

lemma ls_ifEq {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p = b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifEq a b f g ha hb hf hg

lemma ls_bitTest {k : ℕ} {t s : ℕ → (Fin k → ℕ) → ℕ}
    (ht : IsLogspaceComputableFn k t) (hs : IsLogspaceComputableFn k s) :
    IsLogspaceComputableFn k (fun n p => (t n p / 2 ^ s n p) % 2) :=
  isLogspaceComputableFn_bitTest t s ht hs

lemma ls_optNZ {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n p => optNZ (f n p)) :=
  ls_ite0 hf hf (ls_const 1)

lemma ls_optFin {k : ℕ} {i bound : ℕ → (Fin k → ℕ) → ℕ}
    (hb : ∀ n p, 0 < bound n p)
    (hi : IsLogspaceComputableFn k i) (hbound : IsLogspaceComputableFn k bound) :
    IsLogspaceComputableFn k (fun n p => (optFin (i n p) (bound n p) (hb n p)).1) :=
  isLogspaceComputableFn_congr (fun _ _ => rfl) (ls_ifLt hi hbound hi (ls_const 0))

private lemma hasParamDirectCircuitGen_weakenLast {k : ℕ} {C : ℕ → (Fin k → ℕ) → BoolCircuit}
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen (k + 1) (fun n q => C n (fun j => q j.castSucc)) :=
  hasParamDirectCircuitGen_compVec C hC (fun j _ q => q j.castSucc) (fun j => ls_proj j.castSucc)

private lemma scCompose_size {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin ni ⊕ Fin no₁) :
    (scCompose a b w).c.size = a.c.size + b.c.size := rfl

private lemma scCompose_depth {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin ni ⊕ Fin no₁) :
    (scCompose a b w).c.circuitDepth ≤ a.c.circuitDepth + 1 + b.c.circuitDepth :=
  composeCircuit_circuitDepth_le a.c b.c _

private lemma scPar_size {ni₁ ni₂ no₁ no₂ : ℕ} (a : SC ni₁ no₁) (b : SC ni₂ no₂) :
    (scPar a b).c.size = a.c.size + b.c.size := rfl

private lemma scPar_depth {ni₁ ni₂ no₁ no₂ : ℕ} (a : SC ni₁ no₁) (b : SC ni₂ no₂) :
    (scPar a b).c.circuitDepth ≤ max a.c.circuitDepth b.c.circuitDepth :=
  parCircuit_circuitDepth a.c b.c

lemma scCastOut_gen {k : ℕ} {ni no no' : ℕ → (Fin k → ℕ) → ℕ}
    (ho : ∀ n p, no n p = no' n p) (a : ∀ n p, SC (ni n p) (no n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scCastOut (ho n p) (a n p)).c) := ha

private lemma scWire_gen {k : ℕ} (ni no : ℕ → (Fin k → ℕ) → ℕ)
    (w : ∀ n p, Fin (no n p) → Fin (ni n p))
    (hni : IsLogspaceComputableFn k ni) (hno : IsLogspaceComputableFn k no)
    (hw : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < no n p then (w n p ⟨idx, h⟩).1 else 0)) :
    HasParamDirectCircuitGen k (fun n p => (scWire (ni n p) (no n p) (w n p)).c) :=
  wirePermCircuit_hasParamDirectGen ni no w hni hno hw

lemma scWireId_gen {k : ℕ} (w : ℕ → (Fin k → ℕ) → ℕ)
    (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => (scWire (w n p) (w n p) id).c) :=
  scWire_gen w w (fun _ _ => id) hw hw
    (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast hw)
        (ls_proj (Fin.last k)) (ls_const 0)))

lemma scConst_gen {k : ℕ} (ni no : ℕ → (Fin k → ℕ) → ℕ)
    (v : ∀ n p, Fin (no n p) → Bool)
    (hni : IsLogspaceComputableFn k ni) (hno : IsLogspaceComputableFn k no)
    (hv : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < no n p then (if v n p ⟨idx, h⟩ then 1 else 0) else 0)) :
    HasParamDirectCircuitGen k (fun n p => (scConst (ni n p) (no n p) (v n p)).c) :=
  constCircuit_hasParamDirectGen ni no v hni hno hv

lemma scConstBits_gen {k : ℕ} (ni w val : ℕ → (Fin k → ℕ) → ℕ)
    (hni : IsLogspaceComputableFn k ni) (hw : IsLogspaceComputableFn k w)
    (hval : IsLogspaceComputableFn k val) :
    HasParamDirectCircuitGen k (fun n p =>
      (scConst (ni n p) (w n p) (fun b => decide ((val n p / 2 ^ b.1) % 2 = 1))).c) := by
  refine scConst_gen ni w _ hni hw ?_
  have hw' := isLogspaceComputableFn_weakenLast hw
  have hval' := isLogspaceComputableFn_weakenLast hval
  have hb := ls_proj (Fin.last k)
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ls_ifLt hb hw' (ls_bitTest hval' hb) (ls_const 0))
  dsimp only
  split_ifs with h1 h2
  · exact (of_decide_eq_true h2).symm
  · have hmod := Nat.mod_two_eq_zero_or_one (val n (fun i => a i.castSucc) / 2 ^ a (Fin.last k))
    have hne : (val n (fun i => a i.castSucc) / 2 ^ a (Fin.last k)) % 2 ≠ 1 := by
      intro heq; exact h2 (decide_eq_true heq)
    omega
  · rfl

private lemma scPar_gen {k : ℕ} {ni₁ ni₂ no₁ no₂ : ℕ → (Fin k → ℕ) → ℕ}
    (a : ∀ n p, SC (ni₁ n p) (no₁ n p)) (b : ∀ n p, SC (ni₂ n p) (no₂ n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c))
    (hb : HasParamDirectCircuitGen k (fun n p => (b n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scPar (a n p) (b n p)).c) :=
  parCircuit_preserve_paramDirectGen _ _ ha hb

private lemma scCompose_gen {k : ℕ} {ni no₁ ni₂ no₂ : ℕ → (Fin k → ℕ) → ℕ}
    (a : ∀ n p, SC (ni n p) (no₁ n p)) (b : ∀ n p, SC (ni₂ n p) (no₂ n p))
    (w : ∀ n p, Fin (ni₂ n p) → Fin (ni n p) ⊕ Fin (no₁ n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c))
    (hb : HasParamDirectCircuitGen k (fun n p => (b n p).c))
    (hwKind : IsLogspaceComputableFn (k + 1) (fun n x =>
      let p : Fin k → ℕ := fun i => x i.castSucc
      let idx := x (Fin.last k)
      if h : idx < ni₂ n p then match w n p ⟨idx, h⟩ with | Sum.inl _ => 0 | Sum.inr _ => 1 else 0))
    (hwIdx : IsLogspaceComputableFn (k + 1) (fun n x =>
      let p : Fin k → ℕ := fun i => x i.castSucc
      let idx := x (Fin.last k)
      if h : idx < ni₂ n p then match w n p ⟨idx, h⟩ with | Sum.inl j => j.1 | Sum.inr o => o.1 else 0)) :
    HasParamDirectCircuitGen k (fun n p => (scCompose (a n p) (b n p) (w n p)).c) := by
  dsimp only [scCompose]
  refine composeCircuit_preserve_paramDirectGen _ _ _ ha hb ?_ ?_
  · refine isLogspaceComputableFn_congr (fun n x => ?_) hwKind
    dsimp only
    by_cases h : x (Fin.last k) < (b n fun i => x i.castSucc).c.numInputs
    · have h' : x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := (b n _).hIn ▸ h
      rw [dif_pos h, dif_pos h']
      cases w n (fun i => x i.castSucc) ⟨x (Fin.last k), h'⟩ <;> rfl
    · have h' : ¬ x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := fun hh => h ((b n _).hIn.symm ▸ hh)
      rw [dif_neg h, dif_neg h']
  · refine isLogspaceComputableFn_congr (fun n x => ?_) hwIdx
    dsimp only
    by_cases h : x (Fin.last k) < (b n fun i => x i.castSucc).c.numInputs
    · have h' : x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := (b n _).hIn ▸ h
      rw [dif_pos h, dif_pos h']
      cases w n (fun i => x i.castSucc) ⟨x (Fin.last k), h'⟩ <;> rfl
    · have h' : ¬ x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := fun hh => h ((b n _).hIn.symm ▸ hh)
      rw [dif_neg h, dif_neg h']

lemma scArray_gen_clamped {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (hcnt_pos : ∀ n p, 0 < cnt n p)
    (f : ∀ n p, Fin (cnt n p) → SC (ni n p) (ho n p))
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hf : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p : Fin k → ℕ := fun j => q j.castSucc
      (f n p (optFin (q (Fin.last k)) (cnt n p) (hcnt_pos n p))).c)) :
    HasParamDirectCircuitGen k (fun n p => (scArray (ni n p) (ho n p) (cnt n p) (f n p)).c) := by
  refine scArray_hasParamDirectGen ni ho cnt f _ hni hho hcnt hf fun n p i => ?_
  have hgen : ∀ (p' : Fin k → ℕ) (_ : p' = p) (x' : ℕ) (_ : x' = i.1),
      (f n p' (optFin x' (cnt n p') (hcnt_pos n p'))).c = (f n p i).c := by
    rintro _ rfl _ rfl
    rw [optFin_of_lt (hcnt_pos n _) i.2]
  exact hgen _ (funext fun j => Fin.snoc_castSucc _ _ j) _ (Fin.snoc_last _ _)

/-! #### Lightweight `scEval` and Primitive Evaluation Helpers -/

def scEval {ni no : ℕ} (s : SC ni no) (x : Fin ni → Bool) (o : Fin no) : Bool :=
  s.c.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 s.hIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 s.hOut.symm⟩

lemma scEval_scCastOut {ni no no' : ℕ} (ho : no = no') (a : SC ni no)
    (x : Fin ni → Bool) (o : Fin no') :
    scEval (scCastOut ho a) x o = scEval a x ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

lemma scEval_scWire {ni no : ℕ} (w : Fin no → Fin ni) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scWire ni no w) x o = x (w o) := by
  dsimp only [scEval]; rw [scWire_eval]

lemma scEval_scConst {ni no : ℕ} (v : Fin no → Bool) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scConst ni no v) x o = v o := by
  dsimp only [scEval]; rw [scConst_eval]

private lemma scEval_scShare {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scShare a b) x o =
      if ho : o.1 < no₁ then scEval a x ⟨o.1, ho⟩
      else scEval b x ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval]; rw [scShare_eval]

private lemma scEval_scPar {ni₁ ni₂ no₁ no₂ : ℕ} (a : SC ni₁ no₁) (b : SC ni₂ no₂)
    (x : Fin (ni₁ + ni₂) → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scPar a b) x o =
      if ho : o.1 < no₁ then
        scEval a (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) ⟨o.1, ho⟩
      else
        scEval b (fun i => x ⟨ni₁ + i.1, Nat.add_lt_add_left i.2 ni₁⟩) ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval, scPar]
  rw [parCircuit_eval]
  by_cases ho : o.1 < a.c.numOutputs
  · have ho' : o.1 < no₁ := Nat.lt_of_lt_of_eq ho a.hOut
    rw [dif_pos ho, dif_pos ho']
  · have ho' : ¬ o.1 < no₁ := fun h => ho (Nat.lt_of_lt_of_eq h a.hOut.symm)
    rw [dif_neg ho, dif_neg ho']
    refine boolCircuit_eval_congr rfl _ _ (fun i h1 h2 => ?_) _ _ (by simp [a.hOut])
    congr 1; ext; simp [a.hIn]

private lemma scEval_scCompose {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin ni ⊕ Fin no₁) (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scCompose a b w) x o =
      scEval b (fun i => match w i with | Sum.inl j => x j | Sum.inr j => scEval a x j) o := by
  dsimp only [scEval, scCompose]
  refine (composeCircuit_eval a.c b.c _ _ _).trans ?_
  refine boolCircuit_eval_congr rfl _ _ (fun i h1 h2 => ?_) _ _ rfl
  cases w ⟨i, Nat.lt_of_lt_of_eq h1 b.hIn⟩ <;> rfl

lemma scEval_scShare_left {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (k : ℕ) (hk : k < no₁) (h : k < no₁ + no₂) :
    scEval (scShare a b) x ⟨k, h⟩ = scEval a x ⟨k, hk⟩ := by
  rw [scEval_scShare, dif_pos hk]

lemma scEval_scShare_right {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (k : ℕ) (hk : no₁ ≤ k) (h : k < no₁ + no₂) :
    scEval (scShare a b) x ⟨k, h⟩ = scEval b x ⟨k - no₁, by omega⟩ := by
  rw [scEval_scShare, dif_neg (by dsimp only; omega)]

lemma scEval_scPipe {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin no₁) (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipe a b w) x o = scEval b (fun i => scEval a x (w i)) o := by
  dsimp only [scEval]; rw [scPipe_eval]; rfl

lemma scEval_scPipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipeDirect a b) x o = scEval b (fun i => scEval a x i) o :=
  scEval_scPipe a b id x o

lemma scEval_scArray_w {ni w k : ℕ} (hw : 0 < w) (f : Fin k → SC ni w)
    (x : Fin ni → Bool) (y : Fin k) (b : Fin w) :
    scEval (scArray ni w k f) x ⟨y.1 * w + b.1, mul_add_lt_mul_left y.2 b.2⟩ =
      scEval (f y) x b := by
  dsimp only [scEval]
  refine (scArray_eval ni w k f _ _).trans ?_
  have hdiv : (y.1 * w + b.1) / w = y.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt b.2, zero_add]
  have hmod : (y.1 * w + b.1) % w = b.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have hidx : (⟨(y.1 * w + b.1) / w, div_lt_of_lt_mul_left (mul_add_lt_mul_left y.2 b.2)⟩ : Fin k) = y :=
    Fin.ext hdiv
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ hmod

lemma scEval_scArray_one {ni k : ℕ} (f : Fin k → SC ni 1)
    (x : Fin ni → Bool) (o : Fin (k * 1)) :
    scEval (scArray ni 1 k f) x o = scEval (f ⟨o.1, by omega⟩) x ⟨0, by decide⟩ := by
  dsimp only [scEval]
  refine (scArray_eval ni 1 k f _ _).trans ?_
  have hidx : (⟨o.1 / 1, div_lt_of_lt_mul_left (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq o.2 (scArray ni 1 k f).hOut.symm)
      (scArray ni 1 k f).hOut)⟩ : Fin k) = ⟨o.1, by omega⟩ := Fin.ext (Nat.div_one _)
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ (Nat.mod_one _)

lemma scEval_and1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true)
      (bitwiseOpCircuit_numOutputs 1 true)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

lemma scEval_or1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false)
      (bitwiseOpCircuit_numOutputs 1 false)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ || x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

lemma scEval_not1 (x : Fin 1 → Bool) :
    scEval (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1)
      (bitwiseNotCircuit_numOutputs 1)) x ⟨0, by decide⟩ = !(x ⟨0, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseNotCircuit_eval]

private lemma scEval_notW (w : ℕ) (x : Fin w → Bool) (o : Fin w) :
    scEval (scOf (bitwiseNotCircuit w) (bitwiseNotCircuit_numInputs w)
      (bitwiseNotCircuit_numOutputs w)) x o = !(x o) := by
  dsimp only [scEval, scOf]; rw [bitwiseNotCircuit_eval]

private lemma scEval_andW (w : ℕ) (x : Fin (2 * w) → Bool) (o : Fin w) :
    scEval (scOf (bitwiseOpCircuit w true) (bitwiseOpCircuit_numInputs w true)
      (bitwiseOpCircuit_numOutputs w true)) x o =
      (x ⟨o.1, by omega⟩ && x ⟨w + o.1, by omega⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

private lemma scEval_treeOr (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k true)
      (balancedBoolTreeCircuit_numInputs k true) (balancedBoolTreeCircuit_numOutputs k true)) x ⟨0, by decide⟩ = true ↔
      ∃ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]; rw [balancedBoolTreeCircuit_eval]
  simp only [↓reduceIte]
  exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k true)⟩, hj⟩,
         fun ⟨j, hj⟩ => ⟨⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩, hj⟩⟩

lemma scEval_treeAnd (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k false)
      (balancedBoolTreeCircuit_numInputs k false) (balancedBoolTreeCircuit_numOutputs k false)) x ⟨0, by decide⟩ = true ↔
      ∀ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]; rw [balancedBoolTreeCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h j => h ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩,
         fun h j => h ⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k false)⟩⟩

private lemma scEval_isZero (b : ℕ) (x : Fin b → Bool) :
    scEval (scOf (isZeroCircuit b) (isZeroCircuit_numInputs b) (isZeroCircuit_numOutputs b)) x ⟨0, by decide⟩ = true ↔
      ∀ i : Fin b, x i = false := by
  dsimp only [scEval, scOf]; exact isZeroCircuit_eval b x

lemma scEval_eqBits_nat (b : ℕ) (x : Fin (2 * b) → Bool) :
    scEval (scOf (eqBitsCircuit b) (eqBitsCircuit_numInputs b) (eqBitsCircuit_numOutputs b)) x ⟨0, by decide⟩ = true ↔
      bitsToNat (fun k : Fin b => x ⟨k.1, by omega⟩) = bitsToNat (fun k : Fin b => x ⟨b + k.1, by omega⟩) := by
  dsimp only [scEval, scOf]
  refine (eqBitsCircuit_eval b x).trans ?_
  rw [bitsToNat_eq_iff]
  exact ⟨fun h => funext h, fun h k => congrFun h k⟩

lemma scEval_ltNat (w : ℕ) (x : Fin (2 * w) → Bool) :
    scEval (scOf (ltNatCircuit w) (ltNatCircuit_numInputs w) (ltNatCircuit_numOutputs w)) x ⟨0, by decide⟩ =
      decide (bitsToNat (fun i : Fin w => x ⟨i.1, by omega⟩) < bitsToNat (fun i : Fin w => x ⟨w + i.1, by omega⟩)) := by
  dsimp only [scEval, scOf]; exact ltNatCircuit_eval w x

lemma scEval_mask (w : ℕ) (x : Fin (1 + w) → Bool) (o : Fin w) :
    scEval (scOf (maskCircuit w) (maskCircuit_numInputs w) (maskCircuit_numOutputs w)) x o =
      (x ⟨0, by omega⟩ && x ⟨1 + o.1, by omega⟩) := by
  dsimp only [scEval, scOf]; exact maskCircuit_eval w x o

private lemma scEval_mux (w : ℕ) (x : Fin (1 + 2 * w) → Bool) (o : Fin w) :
    scEval (scOf (muxCircuit w) (muxCircuit_numInputs w) (muxCircuit_numOutputs w)) x o =
      if x ⟨0, by omega⟩ then x ⟨1 + o.1, by omega⟩ else x ⟨1 + w + o.1, by omega⟩ := by
  dsimp only [scEval, scOf]; exact muxCircuit_eval w x o

lemma scEval_prio (n : ℕ) (x : Fin n → Bool) (t : Fin n) :
    scEval (scOf (priorityFirstCircuit n) (priorityFirstCircuit_numInputs n)
      (priorityFirstCircuit_numOutputs n)) x t = true ↔
      x t = true ∧ ∀ j : Fin n, j.1 < t.1 → x j = false := by
  dsimp only [scEval, scOf]; exact priorityFirstCircuit_eval n x t

private lemma scEval_firstIdx_eq (n w : ℕ) (x : Fin n → Bool) (t : Fin n)
    (ht : t.1 < 2 ^ w) (hfirst : x t = true ∧ ∀ j : Fin n, j.1 < t.1 → x j = false) :
    bitsToNat (fun b : Fin w => scEval (scOf (encodeFirstIndexCircuit n w)
      (encodeFirstIndexCircuit_numInputs n w) (encodeFirstIndexCircuit_numOutputs n w)) x b) = t.1 :=
  encodeFirstIndexCircuit_eval_eq n w x t ht hfirst

private lemma scEval_firstIdx_none (n w : ℕ) (x : Fin n → Bool) (hnone : ∀ t : Fin n, x t = false) :
    bitsToNat (fun b : Fin w => scEval (scOf (encodeFirstIndexCircuit n w)
      (encodeFirstIndexCircuit_numInputs n w) (encodeFirstIndexCircuit_numOutputs n w)) x b) = 0 :=
  encodeFirstIndexCircuit_eval_none n w x hnone

lemma scEval_popcount (n w : ℕ) (x : Fin n → Bool) (hfit : n < 2 ^ w) :
    bitsToNat (fun b : Fin w => scEval (scOf (popcountCircuit n w)
      (popcountCircuit_numInputs n w) (popcountCircuit_numOutputs n w)) x b) =
      ∑ i : Fin n, if x i then 1 else 0 :=
  popcountCircuit_eval n w x hfit

private lemma scEval_selOH (k w : ℕ) (x : Fin (k + k * w) → Bool) (o : Fin w) :
    scEval (scOf (selectOneHotCircuit k w) (selectOneHotCircuit_numInputs k w)
      (selectOneHotCircuit_numOutputs k w)) x o = true ↔
      ∃ j : Fin k, x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩ = true ∧
        x ⟨k + j.1 * w + o.1, by rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 o.2) k⟩ = true :=
  selectOneHotCircuit_eval k w x o

lemma scEval_selOH_unique (k w : ℕ) (x : Fin (k + k * w) → Bool) (j₀ : Fin k)
    (h1 : x ⟨j₀.1, Nat.lt_of_lt_of_le j₀.2 (Nat.le_add_right _ _)⟩ = true)
    (huniq : ∀ j : Fin k, x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩ = true → j = j₀)
    (o : Fin w) :
    scEval (scOf (selectOneHotCircuit k w) (selectOneHotCircuit_numInputs k w)
      (selectOneHotCircuit_numOutputs k w)) x o =
      x ⟨k + j₀.1 * w + o.1, by rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j₀.2 o.2) k⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [scEval_selOH]
  constructor
  · rintro ⟨j, hj, hval⟩
    have := huniq j hj; subst this; exact hval
  · intro hval; exact ⟨j₀, h1, hval⟩

lemma scEval_claAdd (b : ℕ) (x : Fin (2 * b) → Bool) :
    bitsToNat (fun i : Fin (b + 1) => scEval (scOf (claAddCircuit b)
      (claAddCircuit_numInputs b) (claAddCircuit_numOutputs b)) x i) =
      bitsToNat (fun i : Fin b => x ⟨i.1, by omega⟩) + bitsToNat (fun i : Fin b => x ⟨b + i.1, by omega⟩) := by
  have h := claAddCircuit_correct_and_uniform.1 b x
  dsimp only at h
  unfold bitsToNat at h ⊢
  rw [Fin.sum_univ_castSucc]
  exact h

lemma scEval_subTwos_nat (b : ℕ) (hb : 1 ≤ b) (x : Fin (2 * b) → Bool)
    (hle : bitsToNat (fun i : Fin b => x ⟨b + i.1, by omega⟩) ≤ bitsToNat (fun i : Fin b => x ⟨i.1, by omega⟩)) :
    bitsToNat (fun o : Fin b => scEval (scOf (subTwosCircuit b)
      (subTwosCircuit_numInputs b) (subTwosCircuit_numOutputs b)) x o) =
      bitsToNat (fun i : Fin b => x ⟨i.1, by omega⟩) - bitsToNat (fun i : Fin b => x ⟨b + i.1, by omega⟩) := by
  let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
  let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
  let r : Fin b → Bool := fun o => scEval (scOf (subTwosCircuit b)
    (subTwosCircuit_numInputs b) (subTwosCircuit_numOutputs b)) x o
  have hz : (bitsToNat r : ZMod (2 ^ b)) = (bitsToInt a : ZMod (2 ^ b)) - (bitsToInt y : ZMod (2 ^ b)) :=
    subTwosCircuit_eval_zmod b hb x
  have ha_z : (bitsToInt a : ZMod (2 ^ b)) = (bitsToNat a : ZMod (2 ^ b)) := by
    have hmod := bitsToInt_emod_eq_bitsToNat hb a
    rw [← ZMod.intCast_mod]; push_cast; rw [hmod, Int.cast_natCast]
  have hy_z : (bitsToInt y : ZMod (2 ^ b)) = (bitsToNat y : ZMod (2 ^ b)) := by
    have hmod := bitsToInt_emod_eq_bitsToNat hb y
    rw [← ZMod.intCast_mod]; push_cast; rw [hmod, Int.cast_natCast]
  rw [ha_z, hy_z] at hz
  have hsub_z : (bitsToNat r : ZMod (2 ^ b)) = ((bitsToNat a - bitsToNat y : ℕ) : ZMod (2 ^ b)) := by
    rw [hz, Nat.cast_sub hle]
  have hval := congrArg ZMod.val hsub_z
  have hr_lt : bitsToNat r < 2 ^ b := bitsToNat_lt_two_pow r
  have ha_lt : bitsToNat a < 2 ^ b := bitsToNat_lt_two_pow a
  have hdiff_lt : bitsToNat a - bitsToNat y < 2 ^ b := by omega
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_natCast_of_lt hdiff_lt] at hval
  exact hval

private lemma bitsToInt_eq_bitsToNat_of_lt {b : ℕ} (hb : 1 ≤ b) (v : Fin b → Bool)
    (hlt : bitsToNat v < 2 ^ (b - 1)) :
    bitsToInt v = (bitsToNat v : ℤ) := by
  have hmsb : v ⟨b - 1, by omega⟩ = false := by
    by_contra h
    have ht : v ⟨b - 1, by omega⟩ = true := by cases hv : v ⟨b - 1, by omega⟩ <;> simp_all
    have hge : 2 ^ (b - 1) ≤ bitsToNat v := by
      unfold bitsToNat
      have hmem : (⟨b - 1, by omega⟩ : Fin b) ∈ Finset.univ := Finset.mem_univ _
      have hle := Finset.single_le_sum (f := fun i : Fin b => if v i then 2 ^ i.1 else 0)
        (fun _ _ => Nat.zero_le _) hmem
      simpa [ht] using hle
    omega
  exact bitsToInt_msb_false (by omega) v hmsb

lemma scEval_iterAdd_nat (m b : ℕ) (hb : 1 ≤ b) (x : Fin (m * b) → Bool)
    (hitem : ∀ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩) < 2 ^ (b - 1))
    (hsum_lt : (∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) < 2 ^ b) :
    bitsToNat (fun o : Fin b => scEval (scOf (iterAddCircuit m b)
      (iterAddCircuit_numInputs m b) (iterAddCircuit_numOutputs m b)) x ⟨o.1, by omega⟩) =
      ∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩) := by
  let wOut := b + Nat.log 2 (m + 1) + 2
  let out : Fin wOut → Bool := fun o =>
    scEval (scOf (iterAddCircuit m b) (iterAddCircuit_numInputs m b) (iterAddCircuit_numOutputs m b)) x o
  have hia := iterAddCircuit_correct_and_uniform.1 m b x hb
  have hout_int : bitsToInt out =
      ∑ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩) := by
    refine Eq.trans ?_ hia
    exact bitsToInt_congr (iterAddCircuit_numOutputs m b).symm out _ fun _ _ _ => rfl
  have hsum_int : bitsToInt out =
      ((∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩) : ℕ) : ℤ) := by
    rw [hout_int, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => bitsToInt_eq_bitsToNat_of_lt hb _ (hitem k)
  have hmod := bitsToInt_emod_eq_bitsToNat (by dsimp only [wOut]; omega : 0 < wOut) out
  rw [hsum_int] at hmod
  have hlt_wOut : (∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) < 2 ^ wOut :=
    lt_of_lt_of_le hsum_lt (Nat.pow_le_pow_right (by decide) (by dsimp only [wOut]; omega))
  have hnat : bitsToNat out =
      ∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩) := by
    have h1 : (((∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) : ℕ) : ℤ) %
        (2 ^ wOut : ℤ) =
        ((∑ k : Fin m, bitsToNat (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) : ℤ) := by
      exact_mod_cast Nat.mod_eq_of_lt hlt_wOut
    rw [h1] at hmod
    exact_mod_cast hmod.symm
  have htrunc := bitsToNat_trunc (by dsimp only [wOut]; omega : b ≤ wOut) out
  rw [hnat, Nat.mod_eq_of_lt hsum_lt] at htrunc
  exact htrunc

/-! #### Pure List, Find, and Sorting Helpers -/

lemma find?_finRange_eq_some_iff {m : ℕ} (p : Fin m → Bool) (t : Fin m) :
    (List.finRange m).find? p = some t ↔ p t = true ∧ ∀ j : Fin m, j.1 < t.1 → p j = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hpt, i, hi_lt, hi_eq, hmin⟩
    have him : i < m := by simpa using hi_lt
    have hi_val : i = t.1 := by
      have := congrArg Fin.val hi_eq; simpa [List.getElem_finRange] using this
    refine ⟨hpt, fun j hj => ?_⟩
    have hnot := hmin j.1 (by omega)
    simp only [List.getElem_finRange] at hnot
    cases hp : p j
    · rfl
    · exfalso; simp [hp] at hnot
  · rintro ⟨hpt, hmin⟩
    refine ⟨hpt, t.1, by simp, by simp [List.getElem_finRange], fun j hj => ?_⟩
    have hj_lt : j < m := lt_trans hj t.2
    simp only [List.getElem_finRange]
    have hfalse := hmin ⟨j, hj_lt⟩ hj
    simp [hfalse]

lemma find?_finRange_eq_none_iff {m : ℕ} (p : Fin m → Bool) :
    (List.finRange m).find? p = none ↔ ∀ j : Fin m, p j = false := by
  rw [List.find?_eq_none]
  exact ⟨fun h j => by cases hp : p j; rfl; exact absurd hp (h j (List.mem_finRange j)),
         fun h j _ hj => by rw [h j] at hj; exact Bool.false_ne_true hj⟩

lemma filter_finRange_length_eq_sum {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).length = ∑ i : Fin m, if p i then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  have hset : ((List.finRange m).filter p).toFinset = Finset.univ.filter fun i : Fin m => p i = true := by
    ext i; simp
  rw [hset, Finset.card_filter]

private lemma insertionSort_getElem_iff_rank {α : Type*} [DecidableEq α]
    (lt : α → α → Prop) [DecidableRel lt]
    (hirr : ∀ a, ¬ lt a a)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (htot : ∀ a b, a ≠ b → lt a b ∨ lt b a)
    (L : List α) (hnd : L.Nodup) :
    let le : α → α → Bool := fun a b => decide (lt a b ∨ a = b)
    let S := L.insertionSort (fun a b => le a b = true)
    S.length = L.length ∧
    (∀ y ∈ L, (L.filter fun a => decide (lt a y)).length < S.length) ∧
    (∀ (t : ℕ) (ht : t < S.length) (y : α),
      S[t]'ht = y ↔ y ∈ L ∧ (L.filter fun a => decide (lt a y)).length = t) := by
  intro le S
  have hperm : S.Perm L := List.perm_insertionSort _ L
  have hS_len : S.length = L.length := hperm.length_eq
  have hS_nd : S.Nodup := hperm.nodup_iff.mpr hnd
  have hle_trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab | rfl <;> rcases hbc with hbc | rfl
    · exact Or.inl (htrans a b c hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr rfl
  have hle_total : ∀ a b, le a b = true ∨ le b a = true := by
    intro a b
    simp only [le, decide_eq_true_eq]
    by_cases hab : a = b
    · exact Or.inl (Or.inr hab)
    · rcases htot a b hab with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have : IsTrans α (fun a b => le a b = true) := ⟨hle_trans⟩
  have : Std.Total (fun a b : α => le a b = true) := ⟨hle_total⟩
  have hS_pw : S.Pairwise (fun a b => le a b = true) :=
    List.pairwise_insertionSort (fun a b => le a b = true) L
  have hrank : ∀ (t : ℕ) (ht : t < S.length),
      (L.filter fun a => decide (lt a (S[t]'ht))).length = t := by
    intro t ht
    let y : α := S[t]'ht
    change (L.filter fun a => decide (lt a y)).length = t
    rw [← (hperm.filter (fun a => decide (lt a y))).length_eq]
    have hlt_iff : ∀ (j : ℕ) (hj : j < S.length), lt (S[j]'hj) y ↔ j < t := by
      intro j hj
      constructor
      · intro hlt_jt
        by_contra hge
        have hle_tj : t ≤ j := by omega
        rcases eq_or_lt_of_le hle_tj with rfl | hlt_tj
        · exact hirr _ hlt_jt
        · have hp := (List.pairwise_iff_getElem.mp hS_pw) t j ht hj hlt_tj
          simp only [le, decide_eq_true_eq] at hp
          rcases hp with h | h
          · exact hirr _ (htrans _ _ _ h hlt_jt)
          · change y = S[j]'hj at h; rw [← h] at hlt_jt; exact hirr _ hlt_jt
      · intro hj_lt
        have hp := (List.pairwise_iff_getElem.mp hS_pw) j t hj ht hj_lt
        simp only [le, decide_eq_true_eq] at hp
        rcases hp with h | h
        · exact h
        · exfalso
          have hinj := (List.nodup_iff_injective_getElem.mp hS_nd) (a₁ := ⟨j, hj⟩) (a₂ := ⟨t, ht⟩) h
          have : j = t := congrArg Fin.val hinj
          omega
    have hfilt : (S.filter fun a => decide (lt a y)) = S.take t := by
      have htake_drop : S = S.take t ++ S.drop t := (List.take_append_drop t S).symm
      conv_lhs => rw [htake_drop, List.filter_append]
      have h1 : (S.take t).filter (fun a => decide (lt a y)) = S.take t := by
        rw [List.filter_eq_self]
        intro a ha
        rw [List.mem_iff_getElem] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        have hj_t : j < t := by rw [List.length_take] at hj; omega
        have hj_S : j < S.length := lt_trans hj_t ht
        simp only [List.getElem_take, decide_eq_true_eq]
        exact (hlt_iff j hj_S).mpr hj_t
      have h2 : (S.drop t).filter (fun a => decide (lt a y)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        rw [List.mem_iff_getElem] at ha
        obtain ⟨j, hj, rfl⟩ := ha
        have hj_S : t + j < S.length := by rw [List.length_drop] at hj; omega
        simp only [List.getElem_drop, decide_eq_true_eq]
        intro hlt_a
        have := (hlt_iff (t + j) hj_S).mp hlt_a
        omega
      rw [h1, h2, List.append_nil]
    rw [hfilt, List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]
  refine ⟨hS_len, ?_, ?_⟩
  · intro y hy
    have hyS : y ∈ S := hperm.mem_iff.mpr hy
    rw [List.mem_iff_getElem] at hyS
    obtain ⟨t, ht, rfl⟩ := hyS
    rw [hrank t ht]; exact ht
  · intro t ht y
    constructor
    · rintro rfl
      exact ⟨hperm.mem_iff.mp (List.getElem_mem ht), hrank t ht⟩
    · rintro ⟨hyL, hlen⟩
      have hyS : y ∈ S := hperm.mem_iff.mpr hyL
      rw [List.mem_iff_getElem] at hyS
      obtain ⟨t', ht', rfl⟩ := hyS
      have hteq : t' = t := (hrank t' ht').symm.trans hlen
      subst hteq; rfl

lemma decodeNatBits_range_eq_bitsToNat {w : ℕ} (f : Fin w → Bool) :
    decodeNatBits ((List.range w).map fun b => if h : b < w then f ⟨b, h⟩ else false) = bitsToNat f := by
  have hfold : ∀ (l : List Bool) (k acc : ℕ),
      (l.zipIdx k).foldl (fun a (b, i) => if b then a + 2 ^ i else a) acc =
      acc + ∑ i : Fin l.length, if l[i.1]'i.2 then 2 ^ (k + i.1) else 0 := by
    intro l
    induction l with
    | nil => intro k acc; simp
    | cons x xs ih =>
      intro k acc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      rw [ih (k + 1) _, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      have hshift : (∑ i : Fin xs.length, if xs[i.1]'i.2 then 2 ^ (k + 1 + i.1) else 0) =
          ∑ i : Fin xs.length, if xs[i.1]'i.2 then 2 ^ (k + (i.1 + 1)) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : k + 1 + i.1 = k + (i.1 + 1) := by omega
        rw [this]
      rw [hshift]
      cases x <;> simp <;> omega
  dsimp only [decodeNatBits]
  rw [hfold _ 0 0, Nat.zero_add]
  unfold bitsToNat
  let L := (List.range w).map fun b => if h : b < w then f ⟨b, h⟩ else false
  have hL : L.length = w := by simp [L]
  refine Finset.sum_bij (fun (i : Fin L.length) _ => ⟨i.1, hL ▸ i.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin w → ℕ) h))
    (fun b _ => ⟨⟨b.1, hL.symm ▸ b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => ?_)
  have hi : i.1 < w := Nat.lt_of_lt_of_eq i.2 hL
  simp [L, hi]

private lemma nat_log2_mul_le (a b : ℕ) :
    Nat.log 2 (a * b + 2) ≤ Nat.log 2 (a + 2) + Nat.log 2 (b + 2) + 2 := by
  have ha : a + 2 < 2 ^ (Nat.log 2 (a + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : b + 2 < 2 ^ (Nat.log 2 (b + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have h1 : a * b + 2 < (a + 2) * (b + 2) := by nlinarith
  have h2 : (a + 2) * (b + 2) < 2 ^ (Nat.log 2 (a + 2) + 1) * 2 ^ (Nat.log 2 (b + 2) + 1) :=
    Nat.mul_lt_mul'' ha hb
  rw [← pow_add] at h2
  have h3 : a * b + 2 < 2 ^ (Nat.log 2 (a + 2) + Nat.log 2 (b + 2) + 2 + 1) := by
    have : Nat.log 2 (a + 2) + 1 + (Nat.log 2 (b + 2) + 1) ≤ Nat.log 2 (a + 2) + Nat.log 2 (b + 2) + 2 + 1 := by omega
    exact lt_of_lt_of_le (lt_trans h1 h2) (Nat.pow_le_pow_right (by decide) this)
  have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : a * b + 2 ≠ 0)).mpr h3
  omega

private lemma nat_log2_sq_le (n : ℕ) :
    Nat.log 2 (n * n + 2) ≤ 4 * Nat.log 2 (n + 2) := by
  have h1 := nat_log2_mul_le n n
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  omega

/-! ### Stage 1: `sparseBaseInfoSC` (`tNz`, `deg1`, `deg2`, `supplied`) -/

@[reducible] def sparseNi (m wT : ℕ) : ℕ :=
  m + m + m + m * m + m * m + m * m * wT

@[reducible] def sparseBaseOut (m wOut : ℕ) : ℕ :=
  m * m + m + m + m * m * (1 + wOut)

@[reducible] def sparseTreeOut (m wOut : ℕ) : ℕ :=
  sparseBaseOut m wOut + m * m + (1 + wOut) + m * sptW m + m + wOut

def sparseTNzSC (m wT : ℕ) : SC (sparseNi m wT) (m * m) :=
  let ni := sparseNi m wT
  let offT := m + m + m + m * m + m * m
  let isZeroTSC := scOf (isZeroCircuit wT) (isZeroCircuit_numInputs wT) (isZeroCircuit_numOutputs wT)
  let notMM := scOf (bitwiseNotCircuit (m * m))
    (bitwiseNotCircuit_numInputs (m * m)) (bitwiseNotCircuit_numOutputs (m * m))
  let tZero := scCastOut (mul_one (m * m)) (scArray ni 1 (m * m) fun ij =>
    let wp := scWire ni wT fun b =>
      ⟨offT + ij.1 * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.add_lt_add_left (mul_add_lt_mul_left ij.2 b.2) offT)⟩
    scPipeDirect wp isZeroTSC)
  scPipeDirect tZero notMM

def sparseKerDegSC (m wT wOut : ℕ) : SC (sparseNi m wT) (m * wOut) :=
  let ni := sparseNi m wT
  let offIsRow := m + m
  let tNz := sparseTNzSC m wT
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let popSC := scOf (popcountCircuit m wOut)
    (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)
  scArray ni wOut m fun j =>
    let rowHits := scCastOut (mul_one m) (scArray ni 1 m fun i =>
      let entry := scPipe tNz (scWire 1 1 id) fun _ =>
        ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩
      scCompose entry and1SC fun k =>
        if k.1 = 0 then
          Sum.inl ⟨offIsRow + i.1, by dsimp only [offIsRow, ni, sparseNi]; omega⟩
        else Sum.inr ⟨0, by omega⟩)
    scPipeDirect rowHits popSC

def sparseDegEqSC (m wT wOut val : ℕ) : SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let kerDeg := sparseKerDegSC m wT wOut
  let eqWOutSC := scOf (eqBitsCircuit wOut)
    (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)
  scCastOut (mul_one m) (scArray ni 1 m fun j =>
    let cVal := scConst ni wOut (fun b => decide ((val / 2 ^ b.1) % 2 = 1))
    let pairKC := scShare kerDeg cVal
    scPipe pairKC eqWOutSC fun b =>
      if hb : b.1 < wOut then
        ⟨j.1 * wOut + b.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left j.2 hb) (Nat.le_add_right _ wOut)⟩
      else ⟨m * wOut + (b.1 - wOut), Nat.add_lt_add_left (by omega) (m * wOut)⟩)

def sparseSuppliedCellSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (jy : Fin (m * m)) :
    SC (sparseNi m wT) (1 + wOut) :=
  let ni := sparseNi m wT
  let offColRep := m + m + m
  let offRowRep := m + m + m + m * m
  let j := jy.1 / m
  let y := jy.1 % m
  have hj : j < m := div_lt_of_lt_mul_left jy.2
  have hy : y < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let and3SC := scOf (balancedBoolTreeCircuit 3 false)
    (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false)
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let firstIdxSC := scOf (encodeFirstIndexCircuit m wOut)
    (encodeFirstIndexCircuit_numInputs m wOut) (encodeFirstIndexCircuit_numOutputs m wOut)
  let matchK := scCastOut (mul_one m) (scArray ni 1 m fun k =>
    let wp := scWire ni 3 fun b =>
      if b.1 = 0 then ⟨k.1, by dsimp only [ni, sparseNi]; omega⟩
      else if b.1 = 1 then
        ⟨offColRep + k.1 * m + j,
          lt_of_eq_of_lt (Nat.add_assoc _ _ _)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 hj) offColRep)
              (by dsimp only [offColRep, ni, sparseNi]; omega))⟩
      else
        ⟨offRowRep + k.1 * m + y,
          lt_of_eq_of_lt (Nat.add_assoc _ _ _)
            (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 hy) offRowRep)
              (by dsimp only [offRowRep, ni, sparseNi]; omega))⟩
    scPipeDirect wp and3SC)
  scShare (scPipeDirect matchK orMSC) (scPipeDirect matchK firstIdxSC)

def sparseSuppliedSC (m wT wOut : ℕ) (hm0 : m ≠ 0) :
    SC (sparseNi m wT) (m * m * (1 + wOut)) :=
  scArray (sparseNi m wT) (1 + wOut) (m * m) (sparseSuppliedCellSC m wT wOut hm0)

def sparseBaseInfoSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (_hwT0 : wT ≠ 0)
    (_hwOut0 : wOut ≠ 0) : SC (sparseNi m wT) (sparseBaseOut m wOut) :=
  scShare (scShare (scShare (sparseTNzSC m wT) (sparseDegEqSC m wT wOut 1))
    (sparseDegEqSC m wT wOut 2)) (sparseSuppliedSC m wT wOut hm0)

private lemma sparseTNzSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (sparseTNzSC m wT).c.size ≤ p.eval (m + wT) := by
  refine ⟨Polynomial.X ^ 2 * (Polynomial.C 5 * Polynomial.X + Polynomial.C 12) +
    Polynomial.C 2 * Polynomial.X ^ 2, fun m wT => ?_⟩
  dsimp only [sparseTNzSC]
  rw [scPipeDirect_size, scCastOut_size]
  have hnot : (bitwiseNotCircuit (m * m)).size = 2 * (m * m) := rfl
  refine le_trans (Nat.add_le_add_right
    (scArray_size_le (sparseNi m wT) 1 (m * m) _ (5 * wT + 7) fun ij => by
      rw [scPipeDirect_size, scWire_size]
      have hiz := isZeroCircuit_size wT
      change wT + (isZeroCircuit wT).size ≤ 5 * wT + 7; omega) _) ?_
  have hsq : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hmul : (m * m) * (5 * wT + 8) ≤ (m + wT) ^ 2 * (5 * (m + wT) + 12) :=
    Nat.mul_le_mul hsq (by omega)
  change (m * m) * (5 * wT + 7 + 1) + (bitwiseNotCircuit (m * m)).size ≤ _
  rw [show 5 * wT + 7 + 1 = 5 * wT + 8 by omega]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private lemma sparseTNzSC_depth :
    ∃ c : ℕ, ∀ m wT, (sparseTNzSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  refine ⟨10, fun m wT => ?_⟩
  dsimp only [sparseTNzSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogW : Nat.log 2 (wT + 1) ≤ Nat.log 2 (m + wT + 2) := Nat.log_mono_right (by omega)
  have hnot := bitwiseNotCircuit_circuitDepth (m * m)
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scArray_depth_le (sparseNi m wT) 1 (m * m) _ (Nat.log 2 (wT + 1) + 5) fun ij => by
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scWire_depth]
      have hiz := isZeroCircuit_circuitDepth wT
      change 0 + 1 + (isZeroCircuit wT).circuitDepth ≤ _; omega) 1) _) ?_
  change _ + 1 + (bitwiseNotCircuit (m * m)).circuitDepth ≤ _; omega

private lemma sparseTNzSC_eval (m wT : ℕ) (x : Fin (sparseNi m wT) → Bool) (i j : Fin m) :
    scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩ = true ↔
      ∃ b : Fin wT, x ⟨m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) _)⟩ = true := by
  dsimp only [sparseTNzSC]
  rw [scEval_scPipeDirect, scEval_notW, Bool.not_eq_true', scEval_scCastOut, scEval_scArray_one,
    scEval_scPipeDirect]
  have hiff := scEval_isZero wT (fun b : Fin wT =>
    scEval (scWire (sparseNi m wT) wT fun b =>
      ⟨m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) _)⟩) x b)
  rw [Bool.eq_false_iff]
  constructor
  · intro hne
    by_contra hno; push Not at hno
    apply hne; rw [hiff]; intro b
    rw [scEval_scWire]
    cases hb : x _
    · rfl
    · exact absurd hb (hno b)
  · rintro ⟨b, hb⟩ htrue
    have hall := hiff.mp htrue b
    rw [scEval_scWire] at hall
    rw [hb] at hall; exact Bool.noConfusion hall

private lemma sparseTNzSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (sparseTNzSC (m n p) (wT n p)).c) := by
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  dsimp only [sparseTNzSC]
  refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_)
    (bitwiseNotCircuit_hasParamDirectGen mm hmm)
  refine scArray_gen_clamped ni (fun _ _ => 1) mm (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _
    hni (ls_const 1) hmm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun j => q j.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun j => q j.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun j => q j.castSucc
  let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun j => q j.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
  have hij1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
  refine scPipeDirect_hasParamDirectGen _ _ (scWire_gen ni1 wT1 _ hni1 hwT1 ?_)
    (isZeroCircuit_hasParamDirectGen_param wT1 hwT1)
  have hm2 := isLogspaceComputableFn_weakenLast hm1
  have hwT2 := isLogspaceComputableFn_weakenLast hwT1
  have hmm2 := isLogspaceComputableFn_weakenLast hmm1
  have hij2 := isLogspaceComputableFn_weakenLast hij1
  have hb := ls_proj (Fin.last (k + 1))
  have hoff := ls_add (ls_add (ls_add (ls_add hm2 hm2) hm2) hmm2) hmm2
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb hwT2 (ls_add (ls_add hoff (ls_mul hij2 hwT2)) hb) (ls_const 0))

private lemma sparseKerDegSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut, (sparseKerDegSC m wT wOut).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTNzSC_size
  obtain ⟨pp, hpp⟩ := popcountCircuit_size
  let B : Polynomial ℕ := Polynomial.X * (pt + Polynomial.C 6) + pp + Polynomial.C 4
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT wOut => ?_⟩
  dsimp only [sparseKerDegSC]
  have hpt' : (sparseTNzSC m wT).c.size ≤ pt.eval (m + wT + wOut) :=
    le_trans (hpt m wT) (nat_poly_eval_mono pt (by omega))
  have hpp' : (popcountCircuit m wOut).size ≤ pp.eval (m + wT + wOut) :=
    le_trans (hpp m wOut) (nat_poly_eval_mono pp (by omega))
  refine le_trans (scArray_size_le (sparseNi m wT) wOut m _ (B.eval (m + wT + wOut)) fun j => by
    rw [scPipeDirect_size, scCastOut_size]
    refine le_trans (Nat.add_le_add_right
      (scArray_size_le (sparseNi m wT) 1 m _ ((sparseTNzSC m wT).c.size + 4) fun i => by
        rw [scCompose_size, scPipe_size, scWire_size]
        have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
        change (sparseTNzSC m wT).c.size + 1 + (bitwiseOpCircuit 1 true).size ≤ _; omega) _) ?_
    have hmul : m * ((sparseTNzSC m wT).c.size + 5) ≤ (m + wT + wOut) * (pt.eval (m + wT + wOut) + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    change m * ((sparseTNzSC m wT).c.size + 4 + 1) + (popcountCircuit m wOut).size ≤ _
    rw [show (sparseTNzSC m wT).c.size + 4 + 1 = (sparseTNzSC m wT).c.size + 5 by omega]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega) ?_
  have hmul : m * (B.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (B.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact hmul

private lemma sparseKerDegSC_depth :
    ∃ c : ℕ, ∀ m wT wOut, (sparseKerDegSC m wT wOut).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨ct, hct⟩ := sparseTNzSC_depth
  obtain ⟨cp, hcp⟩ := popcountCircuit_circuitDepth
  refine ⟨ct + 2 * cp + 15, fun m wT wOut => ?_⟩
  dsimp only [sparseKerDegSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogT : Nat.log 2 (m + wT + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM4 : Nat.log 2 (m + 4) ≤ 2 * Nat.log 2 (m + wT + wOut + 2) := by
    have hlt : m + wT + wOut + 2 < 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : m + 4 < 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2) + 1) := by
      have : 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, mul_comm]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : m + 4 ≠ 0)).mpr h2
    omega
  refine scArray_depth_le _ _ _ _ _ fun j => ?_
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  have hpop := hcp m wOut
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scArray_depth_le (sparseNi m wT) 1 m _ (ct * Nat.log 2 (m + wT + 2) + 6) fun i => by
      refine le_trans (scCompose_depth _ _ _) ?_
      have hp := scPipe_depth (sparseTNzSC m wT) (scWire 1 1 id)
        (fun _ => ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩)
      rw [scWire_depth] at hp
      have ht := hct m wT
      have ha := bitwiseOpCircuit_circuitDepth 1 true
      change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; omega) 1) _) ?_
  change _ + 1 + (popcountCircuit m wOut).circuitDepth ≤ _; nlinarith

private lemma sparseKerDegSC_eval (m wT wOut : ℕ) (hwOut : m < 2 ^ wOut)
    (x : Fin (sparseNi m wT) → Bool) (j : Fin m) :
    bitsToNat (fun b : Fin wOut =>
      scEval (sparseKerDegSC m wT wOut) x ⟨j.1 * wOut + b.1, mul_add_lt_mul_left j.2 b.2⟩) =
      ∑ i : Fin m, if (x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ &&
        scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) then 1 else 0 := by
  have hwOut_pos : 0 < wOut := by
    by_contra h0; have hw0 : wOut = 0 := by omega
    subst hw0; simp at hwOut; have := j.2; omega
  have heq : (fun b : Fin wOut =>
      scEval (sparseKerDegSC m wT wOut) x ⟨j.1 * wOut + b.1, mul_add_lt_mul_left j.2 b.2⟩) =
      fun b : Fin wOut => scEval (scOf (popcountCircuit m wOut)
        (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut))
        (fun i : Fin m => x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ &&
          scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) b := by
    funext b
    dsimp only [sparseKerDegSC]
    rw [scEval_scArray_w hwOut_pos, scEval_scPipeDirect]
    congr 1; funext i
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_and1]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, scEval_scPipe, scEval_scWire]
  rw [heq]
  exact scEval_popcount m wOut _ hwOut

private lemma sparseKerDegSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => (sparseKerDegSC (m n p) (wT n p) (wOut n p)).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseKerDegSC]
  refine scArray_gen_clamped ni wOut m hm_pos _ hni hwOut hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hj1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_)
    (popcountCircuit_hasParamDirectGen m1 wOut1 hm1 hwOut1)
  refine scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _ hni1 (ls_const 1) hm1 ?_
  let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
  let wT2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wT1 n fun a => q a.castSucc
  have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
  have hwT2 : IsLogspaceComputableFn (k + 2) wT2 := isLogspaceComputableFn_weakenLast hwT1
  have hj2 := isLogspaceComputableFn_weakenLast hj1
  have hi2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
  have hentry : HasParamDirectCircuitGen (k + 2) (fun n q =>
      (scPipe (sparseTNzSC (m2 n q) (wT2 n q)) (scWire 1 1 id) fun _ =>
        ⟨(optFin (q (Fin.last (k + 1))) (m2 n q) (hm_pos n _)).1 * m2 n q +
          (optFin (q (Fin.last k).castSucc) (m2 n q) (hm_pos n _)).1,
          mul_add_lt_mul_left (optFin _ _ _).2 (optFin _ _ _).2⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ (sparseTNzSC_gen m2 wT2 (fun n q => hm_pos n _) hm2 hwT2)
      (scWireId_gen (fun _ _ => 1) (ls_const 1)) ?_
    have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hi3 := isLogspaceComputableFn_weakenLast hi2
    have hj3 := isLogspaceComputableFn_weakenLast hj2
    have hk := ls_proj (Fin.last (k + 2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hk (ls_const 1) (ls_add (ls_mul hi3 hm3) hj3) (ls_const 0))
  refine scCompose_gen _ _ _ hentry (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_ ?_
  · have hk := ls_proj (Fin.last (k + 2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hk (ls_const 2) (ls_ifEq hk (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
  · have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hi3 := isLogspaceComputableFn_weakenLast hi2
    have hk := ls_proj (Fin.last (k + 2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hk (ls_const 2) (ls_ifEq hk (ls_const 0) (ls_add (ls_add hm3 hm3) hi3) (ls_const 0)) (ls_const 0))

private lemma sparseDegEqSC_size (val : ℕ) :
    ∃ p : Polynomial ℕ, ∀ m wT wOut, (sparseDegEqSC m wT wOut val).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pk, hpk⟩ := sparseKerDegSC_size
  refine ⟨Polynomial.X * (pk + Polynomial.C 17 * Polynomial.X + Polynomial.C 8), fun m wT wOut => ?_⟩
  dsimp only [sparseDegEqSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (sparseNi m wT) 1 m _
    (pk.eval (m + wT + wOut) + 17 * (m + wT + wOut) + 7) fun j => by
    rw [scPipe_size, scShare_size, scConst_size]
    have hk := hpk m wT wOut
    have heq := eqBitsCircuit_size wOut
    change (sparseKerDegSC m wT wOut).c.size + wOut + (eqBitsCircuit wOut).size ≤ _; omega) ?_
  have hmul := Nat.mul_le_mul_right (pk.eval (m + wT + wOut) + 17 * (m + wT + wOut) + 8)
    (by omega : m ≤ m + wT + wOut)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma sparseDegEqSC_depth (val : ℕ) :
    ∃ c : ℕ, ∀ m wT wOut, (sparseDegEqSC m wT wOut val).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨ck, hck⟩ := sparseKerDegSC_depth
  refine ⟨ck + 15, fun m wT wOut => ?_⟩
  dsimp only [sparseDegEqSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogW : Nat.log 2 (wOut + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  refine scArray_depth_le _ _ _ _ _ fun j => ?_
  refine le_trans (scPipe_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
  rw [scConst_depth, max_eq_left (Nat.zero_le _)]
  have hk := hck m wT wOut
  have heq := eqBitsCircuit_circuitDepth wOut
  change _ + 1 + (eqBitsCircuit wOut).circuitDepth ≤ _; nlinarith

private lemma sparseDegEqSC_eval (m wT wOut val : ℕ) (hwOut : m < 2 ^ wOut) (hval : val < 2 ^ wOut)
    (x : Fin (sparseNi m wT) → Bool) (j : Fin m) :
    scEval (sparseDegEqSC m wT wOut val) x j = true ↔
      (∑ i : Fin m, if (x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ &&
        scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) then 1 else 0) = val := by
  dsimp only [sparseDegEqSC]
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipe, scEval_eqBits_nat]
  let cVal : SC (sparseNi m wT) wOut := scConst (sparseNi m wT) wOut (fun b => decide ((val / 2 ^ b.1) % 2 = 1))
  have hleft : bitsToNat (fun b : Fin wOut =>
      scEval (scShare (sparseKerDegSC m wT wOut) cVal) x
        (if hb : b.1 < wOut then
          ⟨j.1 * wOut + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left j.2 hb) (Nat.le_add_right _ wOut)⟩
        else ⟨m * wOut + (b.1 - wOut), Nat.add_lt_add_left (by omega) (m * wOut)⟩)) =
      ∑ i : Fin m, if (x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ &&
        scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) then 1 else 0 := by
    rw [← sparseKerDegSC_eval m wT wOut hwOut x j]
    congr 1; funext b
    simp only [Fin.is_lt, ↓reduceDIte, scEval_scShare]
    rw [dif_pos (mul_add_lt_mul_left j.2 b.2)]
  have hright : bitsToNat (fun b : Fin wOut =>
      scEval (scShare (sparseKerDegSC m wT wOut) cVal) x
        (if hb : wOut + b.1 < wOut then
          ⟨j.1 * wOut + (wOut + b.1), Nat.lt_of_lt_of_le (mul_add_lt_mul_left j.2 hb) (Nat.le_add_right _ wOut)⟩
        else ⟨m * wOut + (wOut + b.1 - wOut), Nat.add_lt_add_left (by omega) (m * wOut)⟩)) = val := by
    have heq : (fun b : Fin wOut =>
        scEval (scShare (sparseKerDegSC m wT wOut) cVal) x
          (if hb : wOut + b.1 < wOut then
            ⟨j.1 * wOut + (wOut + b.1), Nat.lt_of_lt_of_le (mul_add_lt_mul_left j.2 hb) (Nat.le_add_right _ wOut)⟩
          else ⟨m * wOut + (wOut + b.1 - wOut), Nat.add_lt_add_left (by omega) (m * wOut)⟩)) =
        fun b : Fin wOut => decide ((val / 2 ^ b.1) % 2 = 1) := by
      funext b
      simp only [show ¬ (wOut + b.1 < wOut) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        scEval_scShare, show ¬ (m * wOut + b.1 < m * wOut) by omega, cVal, scEval_scConst]
    rw [heq]; exact bitsToNat_encode val hval
  change bitsToNat _ = bitsToNat _ ↔ _
  rw [hleft, hright]

private lemma sparseDegEqSC_gen {k : ℕ} (val : ℕ) (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => (sparseDegEqSC (m n p) (wT n p) (wOut n p) val).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseDegEqSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hj1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ (sparseKerDegSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) hm1 hwT1 hwOut1)
      (scConstBits_gen ni1 wOut1 (fun _ _ => val) hni1 hwOut1 (ls_const val)))
    (eqBitsCircuit_hasParamDirectGen wOut1 hwOut1) ?_
  have hm2 := isLogspaceComputableFn_weakenLast hm1
  have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
  have hj2 := isLogspaceComputableFn_weakenLast hj1
  have hb := ls_proj (Fin.last (k + 1))
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_mul (ls_const 2) hwOut2)
      (ls_ifLt hb hwOut2 (ls_add (ls_mul hj2 hwOut2) hb)
        (ls_add (ls_mul hm2 hwOut2) (ls_sub hb hwOut2)))
      (ls_const 0))

private lemma sparseSuppliedSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0),
      (sparseSuppliedSC m wT wOut hm0).c.size ≤ p.eval (m + wT + wOut) := by
  let B : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 14 * Polynomial.X ^ 2 +
    Polynomial.C 75 * Polynomial.X + Polynomial.C 25
  refine ⟨Polynomial.X ^ 2 * (B + Polynomial.C 1), fun m wT wOut hm0 => ?_⟩
  dsimp only [sparseSuppliedSC]
  refine le_trans (scArray_size_le (sparseNi m wT) (1 + wOut) (m * m) _ (B.eval (m + wT + wOut)) fun jy => by
    dsimp only [sparseSuppliedCellSC]
    rw [scShare_size, scPipeDirect_size, scPipeDirect_size, scCastOut_size]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      (scArray_size_le (sparseNi m wT) 1 m _ 21 fun k => by
        rw [scPipeDirect_size, scWire_size]
        have h3 := balancedBoolTreeCircuit_size 3 false
        change 3 + (balancedBoolTreeCircuit 3 false).size ≤ 21; omega) _)
      (Nat.add_le_add_right
        (scArray_size_le (sparseNi m wT) 1 m _ 21 fun k => by
          rw [scPipeDirect_size, scWire_size]
          have h3 := balancedBoolTreeCircuit_size 3 false
          change 3 + (balancedBoolTreeCircuit 3 false).size ≤ 21; omega) _)) ?_
    have hor := balancedBoolTreeCircuit_size m true
    have hfi := encodeFirstIndexCircuit_size m wOut
    have h1 : wOut * (6 * m * m + 14 * m + 10) + wOut ≤
        6 * (m + wT + wOut) ^ 3 + 14 * (m + wT + wOut) ^ 2 + 11 * (m + wT + wOut) := by
      have h1a : wOut * (6 * m * m) ≤ 6 * (m + wT + wOut) ^ 3 := by
        have hle : wOut * (m * m) ≤ (m + wT + wOut) ^ 3 := by
          rw [pow_succ, sq]
          calc wOut * (m * m) = (m * m) * wOut := mul_comm _ _
            _ ≤ (m + wT + wOut) * (m + wT + wOut) * (m + wT + wOut) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        linarith
      have h1b : wOut * (14 * m) ≤ 14 * (m + wT + wOut) ^ 2 := by
        have hle : wOut * m ≤ (m + wT + wOut) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        linarith
      nlinarith
    change m * 22 + (balancedBoolTreeCircuit m true).size + (m * 22 + (encodeFirstIndexCircuit m wOut).size) ≤ _
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    omega) ?_
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ hsq

private lemma sparseSuppliedSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0),
      (sparseSuppliedSC m wT wOut hm0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  refine ⟨25, fun m wT wOut hm0 => ?_⟩
  dsimp only [sparseSuppliedSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  refine scArray_depth_le _ _ _ _ _ fun jy => ?_
  dsimp only [sparseSuppliedCellSC]
  have h3 := balancedBoolTreeCircuit_circuitDepth 3 false
  have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
  refine le_trans (scShare_depth _ _) (max_le ?_ ?_)
  · refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (scArray_depth_le (sparseNi m wT) 1 m _ 6 fun k => by
        refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scWire_depth]; change 0 + 1 + (balancedBoolTreeCircuit 3 false).circuitDepth ≤ 6; omega) 1) _) ?_
    have hor := balancedBoolTreeCircuit_circuitDepth m true
    change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _; omega
  · refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (scArray_depth_le (sparseNi m wT) 1 m _ 6 fun k => by
        refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scWire_depth]; change 0 + 1 + (balancedBoolTreeCircuit 3 false).circuitDepth ≤ 6; omega) 1) _) ?_
    have hfi := encodeFirstIndexCircuit_circuitDepth m wOut
    change _ + 1 + (encodeFirstIndexCircuit m wOut).circuitDepth ≤ _; omega

private lemma sparseSuppliedSC_eval (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwOut : m < 2 ^ wOut)
    (x : Fin (sparseNi m wT) → Bool) (j y : Fin m) :
    let supStride := 1 + wOut
    let pred (k : Fin m) : Bool :=
      x ⟨k.1, by dsimp only [sparseNi]; omega⟩ &&
      x ⟨m + m + m + k.1 * m + j.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 j.2) _) (by dsimp only [sparseNi]; omega))⟩ &&
      x ⟨m + m + m + m * m + k.1 * m + y.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 y.2) _) (by dsimp only [sparseNi]; omega))⟩
    (scEval (sparseSuppliedSC m wT wOut hm0) x
      ⟨(j.1 * m + y.1) * supStride,
        mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 0 < supStride)⟩ =
      ((List.finRange m).find? pred).isSome) ∧
    (∀ k : Fin m, (List.finRange m).find? pred = some k →
      bitsToNat (fun b : Fin wOut =>
        scEval (sparseSuppliedSC m wT wOut hm0) x
          ⟨(j.1 * m + y.1) * supStride + (1 + b.1),
            mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 1 + b.1 < supStride)⟩) = k.1) ∧
    ((List.finRange m).find? pred = none →
      bitsToNat (fun b : Fin wOut =>
        scEval (sparseSuppliedSC m wT wOut hm0) x
          ⟨(j.1 * m + y.1) * supStride + (1 + b.1),
            mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 1 + b.1 < supStride)⟩) = 0) := by
  intro supStride pred
  have hdiv : (j.1 * m + y.1) / m = j.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
      Nat.div_eq_of_lt y.2, zero_add]
  have hmod : (j.1 * m + y.1) % m = y.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
  let jy : Fin (m * m) := ⟨j.1 * m + y.1, mul_add_lt_mul_left j.2 y.2⟩
  have hmatch : ∀ k : Fin m,
      scEval (scCastOut (mul_one m) (scArray (sparseNi m wT) 1 m fun k : Fin m =>
        scPipeDirect (scWire (sparseNi m wT) 3 fun b =>
          if b.1 = 0 then ⟨k.1, by dsimp only [sparseNi]; omega⟩
          else if b.1 = 1 then
            ⟨m + m + m + k.1 * m + jy.1 / m,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 (div_lt_of_lt_mul_left jy.2)) _)
                  (by dsimp only [sparseNi]; omega))⟩
          else
            ⟨m + m + m + m * m + k.1 * m + jy.1 % m,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0))) _)
                  (by dsimp only [sparseNi]; omega))⟩)
          (scOf (balancedBoolTreeCircuit 3 false)
            (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false)))) x k = pred k := by
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_treeAnd]
    simp only [scEval_scWire]
    have hx1 : ∀ h, x ⟨m + m + m + k.1 * m + jy.1 / m, h⟩ =
        x ⟨m + m + m + k.1 * m + j.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 j.2) _) (by dsimp only [sparseNi]; omega))⟩ :=
      fun _ => congrArg x (Fin.ext (by dsimp only [jy]; rw [hdiv]))
    have hx2 : ∀ h, x ⟨m + m + m + m * m + k.1 * m + jy.1 % m, h⟩ =
        x ⟨m + m + m + m * m + k.1 * m + y.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 y.2) _) (by dsimp only [sparseNi]; omega))⟩ :=
      fun _ => congrArg x (Fin.ext (by dsimp only [jy]; rw [hmod]))
    constructor
    · intro hall
      have h0 := hall ⟨0, by decide⟩; have h1 := hall ⟨1, by decide⟩; have h2 := hall ⟨2, by decide⟩
      simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
        show ¬ (2 : ℕ) = 1 by decide] at h0 h1 h2
      rw [hx1] at h1; rw [hx2] at h2
      simp [pred, h0, h1, h2]
    · intro hp b
      simp only [pred, Bool.and_eq_true] at hp
      fin_cases b
      · exact hp.1.1
      · simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]; rw [hx1]; exact hp.1.2
      · simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]; rw [hx2]; exact hp.2
  have hbit0 : scEval (sparseSuppliedSC m wT wOut hm0) x
      ⟨jy.1 * supStride + 0, mul_add_lt_mul_left jy.2 (by dsimp only [supStride]; omega : 0 < supStride)⟩ =
      scEval (scOf (balancedBoolTreeCircuit m true)
        (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)) pred ⟨0, by decide⟩ := by
    dsimp only [sparseSuppliedSC]
    rw [scEval_scArray_w (by omega : 0 < 1 + wOut) _ x jy ⟨0, by omega⟩]
    dsimp only [sparseSuppliedCellSC]
    rw [scEval_scShare, dif_pos (by decide : 0 < 1), scEval_scPipeDirect]
    congr 1; funext k; exact hmatch k
  have hbitVal : ∀ b : Fin wOut,
      scEval (sparseSuppliedSC m wT wOut hm0) x
        ⟨jy.1 * supStride + (1 + b.1), mul_add_lt_mul_left jy.2 (by dsimp only [supStride]; omega : 1 + b.1 < supStride)⟩ =
      scEval (scOf (encodeFirstIndexCircuit m wOut)
        (encodeFirstIndexCircuit_numInputs m wOut) (encodeFirstIndexCircuit_numOutputs m wOut)) pred b := by
    intro b
    dsimp only [sparseSuppliedSC]
    rw [scEval_scArray_w (by omega : 0 < 1 + wOut) _ x jy ⟨1 + b.1, by omega⟩]
    dsimp only [sparseSuppliedCellSC]
    rw [scEval_scShare, dif_neg (by omega : ¬ (1 + b.1 < 1)), scEval_scPipeDirect]
    have hsub : (⟨1 + b.1 - 1, by omega⟩ : Fin wOut) = b := Fin.ext (Nat.add_sub_cancel_left 1 b.1)
    rw [hsub]; congr 1; funext k; exact hmatch k
  refine ⟨?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    have h0' : (⟨(j.1 * m + y.1) * supStride,
        mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 0 < supStride)⟩ :
        Fin (m * m * supStride)) =
        ⟨jy.1 * supStride + 0, mul_add_lt_mul_left jy.2 (by dsimp only [supStride]; omega : 0 < supStride)⟩ :=
      Fin.ext (by simp [jy])
    rw [h0', hbit0, scEval_treeOr, List.find?_isSome]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, List.mem_finRange k, hk⟩, fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  · intro k hk
    have hmin := (find?_finRange_eq_some_iff pred k).mp hk
    have heq : (fun b : Fin wOut => scEval (sparseSuppliedSC m wT wOut hm0) x
        ⟨(j.1 * m + y.1) * supStride + (1 + b.1),
          mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 1 + b.1 < supStride)⟩) =
        fun b : Fin wOut => scEval (scOf (encodeFirstIndexCircuit m wOut)
          (encodeFirstIndexCircuit_numInputs m wOut) (encodeFirstIndexCircuit_numOutputs m wOut)) pred b :=
      funext hbitVal
    rw [heq]
    exact scEval_firstIdx_eq m wOut pred k (lt_trans k.2 hwOut) hmin
  · intro hnone
    have hall := (find?_finRange_eq_none_iff pred).mp hnone
    have heq : (fun b : Fin wOut => scEval (sparseSuppliedSC m wT wOut hm0) x
        ⟨(j.1 * m + y.1) * supStride + (1 + b.1),
          mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by dsimp only [supStride]; omega : 1 + b.1 < supStride)⟩) =
        fun b : Fin wOut => scEval (scOf (encodeFirstIndexCircuit m wOut)
          (encodeFirstIndexCircuit_numInputs m wOut) (encodeFirstIndexCircuit_numOutputs m wOut)) pred b :=
      funext hbitVal
    rw [heq]
    exact scEval_firstIdx_none m wOut pred hall

private lemma sparseSuppliedSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseSuppliedSC (m n p) (wT n p) (wOut n p) (Nat.ne_of_gt (hm_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  let sup : ℕ → (Fin k → ℕ) → ℕ := fun n p => 1 + wOut n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hsup : IsLogspaceComputableFn k sup := ls_add (ls_const 1) hwOut
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  dsimp only [sparseSuppliedSC]
  refine scArray_gen_clamped ni sup mm (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _
    hni hsup hmm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
  have hjy1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
  have hmatchK : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scCastOut (mul_one (m1 n q)) (scArray (ni1 n q) 1 (m1 n q) fun kk =>
        let jy := optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))
        let j := jy.1 / m1 n q
        let y := jy.1 % m1 n q
        have hj : j < m1 n q := div_lt_of_lt_mul_left jy.2
        have hy : y < m1 n q := Nat.mod_lt _ (hm_pos n _)
        let wp := scWire (ni1 n q) 3 fun b =>
          if b.1 = 0 then ⟨kk.1, by dsimp only [ni1, ni, sparseNi, m1]; omega⟩
          else if b.1 = 1 then
            ⟨m1 n q + m1 n q + m1 n q + kk.1 * m1 n q + j,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left kk.2 hj) _)
                  (by dsimp only [ni1, ni, sparseNi, m1]; omega))⟩
          else
            ⟨m1 n q + m1 n q + m1 n q + m1 n q * m1 n q + kk.1 * m1 n q + y,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left kk.2 hy) _)
                  (by dsimp only [ni1, ni, sparseNi, m1]; omega))⟩
        scPipeDirect wp (scOf (balancedBoolTreeCircuit 3 false)
          (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false)))).c) := by
    refine scCastOut_gen _ _ (scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _
      hni1 (ls_const 1) hm1 ?_)
    let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
    let ni2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => ni1 n fun a => q a.castSucc
    have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
    have hni2 : IsLogspaceComputableFn (k + 2) ni2 := isLogspaceComputableFn_weakenLast hni1
    have hjy2 := isLogspaceComputableFn_weakenLast hjy1
    have hkk2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
    refine scPipeDirect_hasParamDirectGen _ _ (scWire_gen ni2 (fun _ _ => 3) _ hni2 (ls_const 3) ?_)
      (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3))
    have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hjy3 := isLogspaceComputableFn_weakenLast hjy2
    have hkk3 := isLogspaceComputableFn_weakenLast hkk2
    have hb := ls_proj (Fin.last (k + 2))
    have hj3 := ls_div hjy3 hm3
    have hy3 := ls_mod hjy3 hm3
    have h3m := ls_add (ls_add hm3 hm3) hm3
    have h1 := ls_add (ls_add h3m (ls_mul hkk3 hm3)) hj3
    have h2 := ls_add (ls_add (ls_add h3m (ls_mul hm3 hm3)) (ls_mul hkk3 hm3)) hy3
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 3) (ls_ifEq hb (ls_const 0) hkk3 (ls_ifEq hb (ls_const 1) h1 h2)) (ls_const 0))
  dsimp only [sparseSuppliedCellSC]
  exact scShare_hasParamDirectGen _ _
    (scPipeDirect_hasParamDirectGen _ _ hmatchK (balancedBoolTreeCircuit_hasParamDirectGen m1 true hm1))
    (scPipeDirect_hasParamDirectGen _ _ hmatchK (encodeFirstIndexCircuit_hasParamDirectGen m1 wOut1 hm1 hwOut1))

private lemma sparseBaseInfoSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTNzSC_size
  obtain ⟨pd1, hpd1⟩ := sparseDegEqSC_size 1
  obtain ⟨pd2, hpd2⟩ := sparseDegEqSC_size 2
  obtain ⟨ps, hps⟩ := sparseSuppliedSC_size
  refine ⟨pt + pd1 + pd2 + ps, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseBaseInfoSC]
  rw [scShare_size, scShare_size, scShare_size]
  have h1 := le_trans (hpt m wT) (nat_poly_eval_mono pt (by omega : m + wT ≤ m + wT + wOut))
  have h2 := hpd1 m wT wOut
  have h3 := hpd2 m wT wOut
  have h4 := hps m wT wOut hm0
  simp only [Polynomial.eval_add]; omega

private lemma sparseBaseInfoSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨ct, hct⟩ := sparseTNzSC_depth
  obtain ⟨cd1, hcd1⟩ := sparseDegEqSC_depth 1
  obtain ⟨cd2, hcd2⟩ := sparseDegEqSC_depth 2
  obtain ⟨cs, hcs⟩ := sparseSuppliedSC_depth
  refine ⟨max (max (max ct cd1) cd2) cs, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseBaseInfoSC]
  have h1 : (sparseTNzSC m wT).c.circuitDepth ≤ ct * Nat.log 2 (m + wT + wOut + 2) :=
    le_trans (hct m wT) (Nat.mul_le_mul_left _ (Nat.log_mono_right (by omega)))
  have h2 := hcd1 m wT wOut
  have h3 := hcd2 m wT wOut
  have h4 := hcs m wT wOut hm0
  refine le_trans (scShare_depth _ _) (max_le (le_trans (scShare_depth _ _)
    (max_le (le_trans (scShare_depth _ _) (max_le ?_ ?_)) ?_)) ?_)
  · exact le_trans h1 (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  · exact le_trans h2 (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  · exact le_trans h3 (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _)))
  · exact le_trans h4 (Nat.mul_le_mul_right _ (le_max_right _ _))

private lemma sparseBaseInfoSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseBaseInfoSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  dsimp only [sparseBaseInfoSC]
  exact scShare_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _
        (sparseTNzSC_gen m wT hm_pos hm hwT)
        (sparseDegEqSC_gen 1 m wT wOut hm_pos hm hwT hwOut))
      (sparseDegEqSC_gen 2 m wT wOut hm_pos hm hwT hwOut))
    (sparseSuppliedSC_gen m wT wOut hm_pos hm hwT hwOut)

private def sparseBaseInfoCircuit (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : BoolCircuit :=
  (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c

@[simp] private lemma sparseBaseInfoCircuit_numInputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseBaseInfoCircuit m wT wOut hm0 hwT0 hwOut0).numInputs = sparseNi m wT :=
  (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).hIn

@[simp] private lemma sparseBaseInfoCircuit_numOutputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseBaseInfoCircuit m wT wOut hm0 hwT0 hwOut0).numOutputs = sparseBaseOut m wOut :=
  (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).hOut

/-! ### Stage 2: `sparseTreeInfoSC` (`adj`, `rootOneHot`, `rootWitPair`, `dist`, `nonRootRow`, `numNonRoot`) -/

def sparseDistFromPowsSC (m : ℕ) : SC (m + (m + 1) * (m * m)) (m * sptW m) :=
  let niD := m + (m + 1) * (m * m)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let firstIdxSC := scOf (encodeFirstIndexCircuit m (sptW m))
    (encodeFirstIndexCircuit_numInputs m (sptW m)) (encodeFirstIndexCircuit_numOutputs m (sptW m))
  scArray niD (sptW m) m fun y =>
    let hits := scCastOut (mul_one m) (scArray niD 1 m fun t =>
      let byRoot := scCastOut (mul_one m) (scArray niD 1 m fun r =>
        let wp := scCastOut (by decide : 2 = 2 * 1) (scWire niD 2 fun b =>
          if b.1 = 0 then ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
          else
            have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left r.2 y.2)
            have h2 : m * (m * m) ≤ (m + 1) * (m * m) := Nat.mul_le_mul_right _ (Nat.le_succ m)
            ⟨m + (t.1 * (m * m) + (r.1 * m + y.1)),
              Nat.add_lt_add_left (lt_of_lt_of_le h1 h2) m⟩)
        scPipeDirect wp and1SC)
      scPipeDirect byRoot orMSC)
    scPipeDirect hits firstIdxSC

def sparseDistSC (m : ℕ) : SC (m * m + m) (m * sptW m) :=
  let rootW := scWire (m * m + m) m fun r => ⟨m * m + r.1, Nat.add_lt_add_left r.2 (m * m)⟩
  let adjW := scWire (m * m + m) (m * m) fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ m)⟩
  let powBatchSC := scOf (boolMatPowBatchCircuit m)
    (boolMatPowBatchCircuit_numInputs m) (boolMatPowBatchCircuit_numOutputs m)
  let pows := scPipeDirect adjW powBatchSC
  scPipeDirect (scShare rootW pows) (sparseDistFromPowsSC m)

private lemma sptW_le_add2 (m : ℕ) : sptW m ≤ m + 2 := by
  dsimp only [sptW]
  have h1 : Nat.log 2 (m + 2) < 2 ^ Nat.log 2 (m + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 (m + 2) ≤ m + 2 := Nat.pow_log_le_self 2 (by omega)
  omega

private lemma sparseDistSC_size :
    ∃ p : Polynomial ℕ, ∀ m, (sparseDistSC m).c.size ≤ p.eval m := by
  obtain ⟨pb, hpb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.1
  let B : Polynomial ℕ :=
    Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 40 * Polynomial.X ^ 2 +
    Polynomial.C 120 * Polynomial.X + Polynomial.C 80
  refine ⟨pb + Polynomial.X * (B + Polynomial.C 1) + Polynomial.X ^ 2 + Polynomial.X + Polynomial.C 10, fun m => ?_⟩
  dsimp only [sparseDistSC]
  rw [scPipeDirect_size, scShare_size, scWire_size, scPipeDirect_size, scWire_size]
  dsimp only [sparseDistFromPowsSC]
  have hsw : sptW m ≤ m + 2 := sptW_le_add2 m
  refine le_trans (Nat.add_le_add_left
    (scArray_size_le (m + (m + 1) * (m * m)) (sptW m) m _ (B.eval m) fun y => by
      rw [scPipeDirect_size, scCastOut_size]
      refine le_trans (Nat.add_le_add_right
        (scArray_size_le (m + (m + 1) * (m * m)) 1 m _ (10 * m + 6) fun t => by
          rw [scPipeDirect_size, scCastOut_size]
          refine le_trans (Nat.add_le_add_right
            (scArray_size_le (m + (m + 1) * (m * m)) 1 m _ 5 fun r => by
              rw [scPipeDirect_size, scCastOut_size, scWire_size]
              have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
              change 2 + (bitwiseOpCircuit 1 true).size ≤ 5; omega) _) ?_
          have hor := balancedBoolTreeCircuit_size m true
          change m * (5 + 1) + (balancedBoolTreeCircuit m true).size ≤ 10 * m + 6; omega) _) ?_
      have hfi := encodeFirstIndexCircuit_size m (sptW m)
      have hfi_le : sptW m * (6 * m * m + 14 * m + 10) + sptW m ≤
          (m + 2) * (6 * m * m + 14 * m + 10) + (m + 2) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hsw) hsw
      change m * (10 * m + 6 + 1) + (encodeFirstIndexCircuit m (sptW m)).size ≤ _
      dsimp only [B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      nlinarith) _) ?_
  have hbp := hpb m
  change m + (m * m + (boolMatPowBatchCircuit m).size) + m * (B.eval m + 1) ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  nlinarith

private lemma sparseDistSC_depth :
    ∃ c : ℕ, ∀ m, (sparseDistSC m).c.circuitDepth ≤ c * (Nat.log 2 (m + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.2
  refine ⟨cb + 25, fun m => ?_⟩
  dsimp only [sparseDistSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + 2) := Nat.log_mono_right (by omega)
  have hsq : Nat.log 2 (m + 2) ≤ (Nat.log 2 (m + 2)) ^ 2 := by nlinarith
  have hfp : (sparseDistFromPowsSC m).c.circuitDepth ≤ 3 * Nat.log 2 (m + 2) + 20 := by
    dsimp only [sparseDistFromPowsSC]
    refine scArray_depth_le _ _ _ _ _ fun y => ?_
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (scArray_depth_le (m + (m + 1) * (m * m)) 1 m _ (Nat.log 2 (m + 1) + 7) fun t => by
        refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (scArray_depth_le (m + (m + 1) * (m * m)) 1 m _ 4 fun r => by
            refine le_trans (scPipeDirect_depth _ _) ?_
            rw [scCastOut_depth, scWire_depth]
            have ha := bitwiseOpCircuit_circuitDepth 1 true
            change 0 + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ 4; omega) 1) _) ?_
        have hor := balancedBoolTreeCircuit_circuitDepth m true
        change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _; omega) 1) _) ?_
    have hfi := encodeFirstIndexCircuit_circuitDepth m (sptW m)
    change _ + 1 + (encodeFirstIndexCircuit m (sptW m)).circuitDepth ≤ _; omega
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le (c := cb * (Nat.log 2 (m + 2)) ^ 2 + 1)
      (by rw [scWire_depth]; exact Nat.zero_le _)
      (by refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]
          have hb := hcb m; change 0 + 1 + (boolMatPowBatchCircuit m).circuitDepth ≤ _; omega))) 1) _) ?_
  nlinarith

private lemma sparseDistSC_eval (m : ℕ) (adj : Fin m → Fin m → Bool) (root : Fin m)
    (x : Fin (m * m + m) → Bool)
    (hadj : ∀ a b : Fin m, x ⟨a.1 * m + b.1,
      Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ m)⟩ = adj a b)
    (hroot : ∀ r : Fin m, x ⟨m * m + r.1, Nat.add_lt_add_left r.2 (m * m)⟩ = decide (r = root))
    (y : Fin m) :
    bitsToNat (fun b : Fin (sptW m) =>
      scEval (sparseDistSC m) x ⟨y.1 * sptW m + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      rowDist adj root y := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt y.2)
  have hsw_pos : 0 < sptW m := by dsimp only [sptW]; omega
  have hfit : m < 2 ^ sptW m := by
    dsimp only [sptW]
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
    omega
  have hpow := (boolMatPowBatchCircuit_correct_and_uniform.1 m adj
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ m)⟩) hadj).1
  have hhit : ∀ t : Fin m,
      scEval (scCastOut (mul_one m) (scArray (m + (m + 1) * (m * m)) 1 m fun t : Fin m =>
        scPipeDirect (scCastOut (mul_one m) (scArray (m + (m + 1) * (m * m)) 1 m fun r : Fin m =>
          scPipeDirect (scCastOut (by decide : 2 = 2 * 1) (scWire (m + (m + 1) * (m * m)) 2 fun b =>
            if b.1 = 0 then ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
            else
              have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left r.2 y.2)
              have h2 : m * (m * m) ≤ (m + 1) * (m * m) := Nat.mul_le_mul_right _ (Nat.le_succ m)
              ⟨m + (t.1 * (m * m) + (r.1 * m + y.1)), Nat.add_lt_add_left (lt_of_lt_of_le h1 h2) m⟩))
            (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))))
          (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
            (balancedBoolTreeCircuit_numOutputs m true))))
        (fun i => scEval (scShare (scWire (m * m + m) m fun r => ⟨m * m + r.1, Nat.add_lt_add_left r.2 (m * m)⟩)
          (scPipeDirect (scWire (m * m + m) (m * m) fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ m)⟩)
            (scOf (boolMatPowBatchCircuit m) (boolMatPowBatchCircuit_numInputs m) (boolMatPowBatchCircuit_numOutputs m)))) x i)
        t = boolMatPow adj t.1 root y := by
    intro t
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_treeOr]
    constructor
    · rintro ⟨r, hr⟩
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_and1, Bool.and_eq_true] at hr
      simp only [scEval_scCastOut, scEval_scWire, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide,
        scEval_scShare, Fin.is_lt, ↓reduceDIte, show ¬ (m + (t.1 * (m * m) + (r.1 * m + y.1)) < m) by omega,
        Nat.add_sub_cancel_left] at hr
      have hr_eq : r = root := by
        have h1 := hr.1
        rw [hroot r, decide_eq_true_eq] at h1; exact h1
      subst hr_eq
      have h2 := hr.2
      rw [scEval_scPipeDirect] at h2
      have hpow_eq : scEval (scOf (boolMatPowBatchCircuit m) (boolMatPowBatchCircuit_numInputs m)
          (boolMatPowBatchCircuit_numOutputs m))
          (fun i => scEval (scWire (m * m + m) (m * m) fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ m)⟩) x i)
          ⟨t.1 * (m * m) + (r.1 * m + y.1),
            mul_add_lt_mul_left (Nat.lt_succ_of_lt t.2) (mul_add_lt_mul_left r.2 y.2)⟩ = boolMatPow adj t.1 r y := by
        dsimp only [scEval, scOf]
        refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => by
          dsimp only; exact scWire_eval _ _ _) _ _ (by simp [Nat.add_assoc])).trans (hpow t r y)
      rw [hpow_eq] at h2; exact h2
    · intro hbm
      refine ⟨root, ?_⟩
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_and1, Bool.and_eq_true]
      simp only [scEval_scCastOut, scEval_scWire, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide,
        scEval_scShare, Fin.is_lt, ↓reduceDIte, show ¬ (m + (t.1 * (m * m) + (root.1 * m + y.1)) < m) by omega,
        Nat.add_sub_cancel_left]
      refine ⟨by rw [hroot root, decide_eq_true_eq], ?_⟩
      rw [scEval_scPipeDirect]
      have hpow_eq : scEval (scOf (boolMatPowBatchCircuit m) (boolMatPowBatchCircuit_numInputs m)
          (boolMatPowBatchCircuit_numOutputs m))
          (fun i => scEval (scWire (m * m + m) (m * m) fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ m)⟩) x i)
          ⟨t.1 * (m * m) + (root.1 * m + y.1),
            mul_add_lt_mul_left (Nat.lt_succ_of_lt t.2) (mul_add_lt_mul_left root.2 y.2)⟩ = boolMatPow adj t.1 root y := by
        dsimp only [scEval, scOf]
        refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => by
          dsimp only; exact scWire_eval _ _ _) _ _ (by simp [Nat.add_assoc])).trans (hpow t root y)
      rw [hpow_eq]; exact hbm
  have hbits : (fun b : Fin (sptW m) =>
      scEval (sparseDistSC m) x ⟨y.1 * sptW m + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      fun b : Fin (sptW m) => scEval (scOf (encodeFirstIndexCircuit m (sptW m))
        (encodeFirstIndexCircuit_numInputs m (sptW m)) (encodeFirstIndexCircuit_numOutputs m (sptW m)))
        (fun t : Fin m => boolMatPow adj t.1 root y) b := by
    funext b
    dsimp only [sparseDistSC]
    rw [scEval_scPipeDirect]
    dsimp only [sparseDistFromPowsSC]
    rw [scEval_scArray_w hsw_pos, scEval_scPipeDirect]
    congr 1; funext t; exact hhit t
  rw [hbits]
  dsimp only [rowDist]
  have hrange_eq : ((List.range m).find? fun t => boolMatPow adj t root y) =
      ((List.finRange m).find? fun t : Fin m => boolMatPow adj t.1 root y).map Fin.val := by
    have hmap : List.range m = (List.finRange m).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    rw [hmap, List.find?_map]
    rfl
  rw [hrange_eq]
  cases hfind : (List.finRange m).find? fun t : Fin m => boolMatPow adj t.1 root y with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact scEval_firstIdx_none m (sptW m) _ ((find?_finRange_eq_none_iff _).mp hfind)
  | some t =>
    simp only [Option.map_some, Option.getD_some]
    exact scEval_firstIdx_eq m (sptW m) _ t (lt_trans t.2 hfit) ((find?_finRange_eq_some_iff _ t).mp hfind)

private lemma sparseDistSC_gen {k : ℕ} (m : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hm : IsLogspaceComputableFn k m) :
    HasParamDirectCircuitGen k (fun n p => (sparseDistSC (m n p)).c) := by
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => mm n p + m n p
  let niD : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p + (m n p + 1) * mm n p
  let wD : ℕ → (Fin k → ℕ) → ℕ := fun n p => sptW (m n p)
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hni : IsLogspaceComputableFn k ni := ls_add hmm hm
  have hniD : IsLogspaceComputableFn k niD := ls_add hm (ls_mul (ls_add hm (ls_const 1)) hmm)
  have hwD : IsLogspaceComputableFn k wD := ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  have hrootW : HasParamDirectCircuitGen k (fun n p =>
      (scWire (ni n p) (m n p) fun r => ⟨mm n p + r.1, Nat.add_lt_add_left r.2 (mm n p)⟩).c) := by
    refine scWire_gen ni m _ hni hm ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hmm1 := isLogspaceComputableFn_weakenLast hmm
    have hr := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hr hm1 (ls_add hmm1 hr) (ls_const 0))
  have hadjW : HasParamDirectCircuitGen k (fun n p =>
      (scWire (ni n p) (mm n p) fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ (m n p))⟩).c) := by
    refine scWire_gen ni mm _ hni hmm ?_
    have hmm1 := isLogspaceComputableFn_weakenLast hmm
    have hi := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hi hmm1 hi (ls_const 0))
  have hfp : HasParamDirectCircuitGen k (fun n p => (sparseDistFromPowsSC (m n p)).c) := by
    dsimp only [sparseDistFromPowsSC]
    refine scArray_gen_clamped niD wD m hm_pos _ hniD hwD hm ?_
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
    let niD1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => niD n fun a => q a.castSucc
    let wD1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wD n fun a => q a.castSucc
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
    have hniD1 : IsLogspaceComputableFn (k + 1) niD1 := isLogspaceComputableFn_weakenLast hniD
    have hwD1 : IsLogspaceComputableFn (k + 1) wD1 := isLogspaceComputableFn_weakenLast hwD
    have hy1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
    refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_)
      (encodeFirstIndexCircuit_hasParamDirectGen m1 wD1 hm1 hwD1)
    refine scArray_gen_clamped niD1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _ hniD1 (ls_const 1) hm1 ?_
    let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
    let niD2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => niD1 n fun a => q a.castSucc
    have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
    have hniD2 : IsLogspaceComputableFn (k + 2) niD2 := isLogspaceComputableFn_weakenLast hniD1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have ht2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
    refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_)
      (balancedBoolTreeCircuit_hasParamDirectGen m2 true hm2)
    refine scArray_gen_clamped niD2 (fun _ _ => 1) m2 (fun n q => hm_pos n _) _ hniD2 (ls_const 1) hm2 ?_
    let m3 : ℕ → (Fin (k + 3) → ℕ) → ℕ := fun n q => m2 n fun a => q a.castSucc
    let niD3 : ℕ → (Fin (k + 3) → ℕ) → ℕ := fun n q => niD2 n fun a => q a.castSucc
    have hm3 : IsLogspaceComputableFn (k + 3) m3 := isLogspaceComputableFn_weakenLast hm2
    have hniD3 : IsLogspaceComputableFn (k + 3) niD3 := isLogspaceComputableFn_weakenLast hniD2
    have hy3 := isLogspaceComputableFn_weakenLast hy2
    have ht3 := isLogspaceComputableFn_weakenLast ht2
    have hr3 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 2))) hm3
    refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ (scWire_gen niD3 (fun _ _ => 2) _ hniD3 (ls_const 2) ?_))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
    have hm4 := isLogspaceComputableFn_weakenLast hm3
    have hy4 := isLogspaceComputableFn_weakenLast hy3
    have ht4 := isLogspaceComputableFn_weakenLast ht3
    have hr4 := isLogspaceComputableFn_weakenLast hr3
    have hb := ls_proj (Fin.last (k + 3))
    have hidx := ls_add hm4 (ls_add (ls_mul ht4 (ls_mul hm4 hm4)) (ls_add (ls_mul hr4 hm4) hy4))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) hr4 hidx) (ls_const 0))
  dsimp only [sparseDistSC]
  exact scPipeDirect_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _ hrootW
      (scPipeDirect_hasParamDirectGen _ _ hadjW (boolMatPowBatchCircuit_hasParamDirectGen_param m hm)))
    hfp

def sparseAdjCellSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (xy : Fin (m * m)) : SC (sparseNi m wT) 1 :=
  let ni := sparseNi m wT
  let offIsCol := m
  let offIsRow := m + m
  let supStride := 1 + wOut
  let baseOut := sparseBaseOut m wOut
  let baseInfo : SC ni baseOut := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
  let and6SC := scOf (balancedBoolTreeCircuit 6 false)
    (balancedBoolTreeCircuit_numInputs 6 false) (balancedBoolTreeCircuit_numOutputs 6 false)
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let x := xy.1 / m
  let y := xy.1 % m
  have hx : x < m := div_lt_of_lt_mul_left xy.2
  have hy : y < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  if x = y then scConst ni 1 (fun _ => false)
  else
    let anyJ := scCastOut (mul_one m) (scArray ni 1 m fun j =>
      scCompose baseInfo and6SC fun b =>
        if b.1 = 0 then
          Sum.inl ⟨offIsCol + j.1, by dsimp only [offIsCol, ni, sparseNi]; omega⟩
        else if b.1 = 1 then Sum.inr ⟨m * m + m + j.1, by dsimp only [baseOut, sparseBaseOut, supStride]; omega⟩
        else if b.1 = 2 then
          have hProd := mul_add_lt_mul_left hx j.2
          Sum.inr ⟨x * m + j.1, by dsimp only [baseOut, sparseBaseOut, supStride]; omega⟩
        else if b.1 = 3 then
          have hProd := mul_add_lt_mul_left hy j.2
          Sum.inr ⟨y * m + j.1, by dsimp only [baseOut, sparseBaseOut, supStride]; omega⟩
        else if b.1 = 4 then
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 hy)
            (by dsimp only [supStride]; omega : 0 < supStride)
          Sum.inr ⟨m * m + m + m + (j.1 * m + y) * supStride,
            by dsimp only [baseOut, sparseBaseOut, supStride] at hProd ⊢; omega⟩
        else
          Sum.inl ⟨offIsRow + x, by dsimp only [offIsRow, ni, sparseNi]; omega⟩)
    let orJ := scPipeDirect anyJ orMSC
    scCompose orJ and1SC fun b =>
      if b.1 = 0 then
        Sum.inl ⟨offIsRow + y, by dsimp only [offIsRow, ni, sparseNi]; omega⟩
      else Sum.inr ⟨0, by omega⟩

def sparseAdjSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) (m * m) :=
  scCastOut (mul_one (m * m)) (scArray (sparseNi m wT) 1 (m * m) (sparseAdjCellSC m wT wOut hm0 hwT0 hwOut0))

def sparseDeg1ColSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let baseInfo := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
  let andMSC := scOf (bitwiseOpCircuit m true)
    (bitwiseOpCircuit_numInputs m true) (bitwiseOpCircuit_numOutputs m true)
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  let deg1Slice := scPipe baseInfo (scWire m m id) fun j =>
    ⟨m * m + j.1, by dsimp only [sparseBaseOut]; omega⟩
  let andCol := scCompose deg1Slice andMSC fun k =>
    if hk : k.1 < m then Sum.inr ⟨k.1, hk⟩
    else Sum.inl ⟨m + (k.1 - m), by dsimp only [ni, sparseNi]; omega⟩
  scPipeDirect andCol prioMSC

def sparseDeg1RootSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let offIsRow := m + m
  let baseInfo := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
  let deg1Col := sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0
  let and3SC := scOf (balancedBoolTreeCircuit 3 false)
    (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false)
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  let deg1RootMask := scCastOut (mul_one m) (scArray ni 1 m fun i =>
    let pairCB := scShare deg1Col baseInfo
    let anyJ0 := scCastOut (mul_one m) (scArray ni 1 m fun j0 =>
      scCompose pairCB and3SC fun b =>
        if b.1 = 0 then Sum.inr ⟨j0.1, by dsimp only [sparseBaseOut]; omega⟩
        else if b.1 = 1 then
          have hProd := mul_add_lt_mul_left i.2 j0.2
          Sum.inr ⟨m + (i.1 * m + j0.1), by dsimp only [sparseBaseOut]; omega⟩
        else Sum.inl ⟨offIsRow + i.1, by dsimp only [offIsRow, ni, sparseNi]; omega⟩)
    scPipeDirect anyJ0 orMSC)
  scPipeDirect deg1RootMask prioMSC

def sparseRootOneHotSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let offIsRow := m + m
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  let muxMSC := scOf (muxCircuit m) (muxCircuit_numInputs m) (muxCircuit_numOutputs m)
  let deg1Root := sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0
  let hasDeg1Root := scPipeDirect deg1Root orMSC
  let fallbackRoot := scPipeDirect (scWire ni m fun i =>
    ⟨offIsRow + i.1, by dsimp only [offIsRow, ni, sparseNi]; omega⟩) prioMSC
  let rootMuxIn := scCastOut (by ring : 1 + (m + m) = 1 + 2 * m)
    (scShare hasDeg1Root (scShare deg1Root fallbackRoot))
  scPipeDirect rootMuxIn muxMSC

def sparseRootWitSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) (1 + wOut) :=
  let ni := sparseNi m wT
  let supStride := 1 + wOut
  let baseInfo := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
  let deg1Col := sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0
  let deg1Root := sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let maskSupSC := scOf (maskCircuit supStride)
    (maskCircuit_numInputs supStride) (maskCircuit_numOutputs supStride)
  let hasDeg1Root := scPipeDirect deg1Root orMSC
  let cands := scArray ni supStride (m * m) fun j0r =>
    let j0 := j0r.1 / m
    let r := j0r.1 % m
    have hj0 : j0 < m := div_lt_of_lt_mul_left j0r.2
    have hr : r < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    let crPair := scShare deg1Col deg1Root
    let both := scPipe crPair and1SC fun b =>
      if b.1 = 0 then ⟨j0, by omega⟩ else ⟨m + r, by omega⟩
    scPipe (scShare both baseInfo) maskSupSC fun b =>
      if b.1 = 0 then ⟨0, by omega⟩
      else
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj0 hr) (by omega : b.1 - 1 < supStride)
        ⟨1 + m * m + m + m + (j0 * m + r) * supStride + (b.1 - 1),
          by dsimp only [sparseBaseOut, supStride] at hProd ⊢; omega⟩
  let orTree := scOf (parReplicateCircuit supStride (balancedBoolTreeCircuit (m * m) true))
    ((parReplicateCircuit_numInputs supStride (balancedBoolTreeCircuit (m * m) true)).trans
      (congrArg (supStride * ·) (balancedBoolTreeCircuit_numInputs (m * m) true)))
    ((parReplicateCircuit_numOutputs supStride (balancedBoolTreeCircuit (m * m) true)).trans
      ((congrArg (supStride * ·) (balancedBoolTreeCircuit_numOutputs (m * m) true)).trans
        (mul_one supStride)))
  let orW := scPipe cands orTree fun i =>
    let bit := i.1 / (m * m)
    let idx := i.1 % (m * m)
    have hbit : bit < supStride := div_lt_of_lt_mul_left i.2
    have hidx : idx < m * m :=
      Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hm0))
    ⟨idx * supStride + bit, mul_add_lt_mul_left hidx hbit⟩
  scPipeDirect (scShare hasDeg1Root orW) maskSupSC

def sparseNonRootSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let offIsRow := m + m
  let rootOneHot := sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scCastOut (mul_one m) (scArray ni 1 m fun y =>
    let rootY := scPipe rootOneHot (scWire 1 1 id) fun _ => y
    let notR := scPipeDirect rootY not1SC
    scCompose notR and1SC fun b =>
      if b.1 = 0 then Sum.inl ⟨offIsRow + y.1, by dsimp only [offIsRow, ni, sparseNi]; omega⟩
      else Sum.inr ⟨0, by omega⟩)

def sparseTreeInfoSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : SC (sparseNi m wT) (sparseTreeOut m wOut) :=
  let baseInfo := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
  let adj := sparseAdjSC m wT wOut hm0 hwT0 hwOut0
  let rootOneHot := sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0
  let rootWitPair := sparseRootWitSC m wT wOut hm0 hwT0 hwOut0
  let dists := scPipeDirect (scShare adj rootOneHot) (sparseDistSC m)
  let nonRootRow := sparseNonRootSC m wT wOut hm0 hwT0 hwOut0
  let popSC := scOf (popcountCircuit m wOut)
    (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)
  let numNonRoot := scPipeDirect nonRootRow popSC
  scShare (scShare (scShare (scShare (scShare baseInfo adj) rootWitPair) dists) nonRootRow) numNonRoot

private lemma sparseAdjSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseAdjSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseBaseInfoSC_size
  let B : Polynomial ℕ := Polynomial.X * (pb + Polynomial.C 40) + Polynomial.C 5 * Polynomial.X + Polynomial.C 20
  refine ⟨Polynomial.X ^ 2 * (B + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseAdjSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (sparseNi m wT) 1 (m * m) _ (B.eval (m + wT + wOut)) fun xy => by
    dsimp only [sparseAdjCellSC]
    split_ifs
    · rw [scConst_size]
      simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; omega
    · rw [scCompose_size, scPipeDirect_size, scCastOut_size]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (scArray_size_le (sparseNi m wT) 1 m _ ((sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 30) fun j => by
          rw [scCompose_size]
          have h6 := balancedBoolTreeCircuit_size 6 false
          change (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + (balancedBoolTreeCircuit 6 false).size ≤ _; omega) _) _) ?_
      have hor := balancedBoolTreeCircuit_size m true
      have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
      have hbi := hpb m wT wOut hm0 hwT0 hwOut0
      have hmul : m * ((sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 31) ≤
          (m + wT + wOut) * (pb.eval (m + wT + wOut) + 40) :=
        Nat.mul_le_mul (by omega) (by omega)
      change m * ((sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 30 + 1) +
        (balancedBoolTreeCircuit m true).size + (bitwiseOpCircuit 1 true).size ≤ _
      rw [show (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 30 + 1 =
        (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 31 by omega]
      dsimp only [B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega) ?_
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ hsq

private lemma sparseAdjSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseAdjSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cb, hcb⟩ := sparseBaseInfoSC_depth
  refine ⟨cb + 20, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseAdjSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  refine scArray_depth_le _ _ _ _ _ fun xy => ?_
  dsimp only [sparseAdjCellSC]
  split_ifs
  · rw [scConst_depth]; exact Nat.zero_le _
  · refine le_trans (scCompose_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (scArray_depth_le (sparseNi m wT) 1 m _ (cb * Nat.log 2 (m + wT + wOut + 2) + 8) fun j => by
        refine le_trans (scCompose_depth _ _ _) ?_
        have hbi := hcb m wT wOut hm0 hwT0 hwOut0
        have h6 := balancedBoolTreeCircuit_circuitDepth 6 false
        have hlog7 : Nat.log 2 (6 + 1) = 2 := by decide
        change _ + 1 + (balancedBoolTreeCircuit 6 false).circuitDepth ≤ _; omega) 1) _) 1) _) ?_
    have hor := balancedBoolTreeCircuit_circuitDepth m true
    have ha := bitwiseOpCircuit_circuitDepth 1 true
    change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _
    nlinarith

private lemma sparseAdjSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseAdjSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  dsimp only [sparseAdjSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) mm
    (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _ hni (ls_const 1) hmm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
  have hxy1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
  have hx1 := ls_div hxy1 hm1
  have hy1 := ls_mod hxy1 hm1
  have hzero : HasParamDirectCircuitGen (k + 1) (fun n q => (scConst (ni1 n q) 1 (fun _ => false)).c) :=
    scConst_gen ni1 (fun _ _ => 1) _ hni1 (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | contradiction) (ls_const 0))
  have helse : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let xy := optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))
      let x := xy.1 / m1 n q; let y := xy.1 % m1 n q
      have hx : x < m1 n q := div_lt_of_lt_mul_left xy.2
      have hy : y < m1 n q := Nat.mod_lt _ (hm_pos n _)
      let baseInfo := sparseBaseInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
        (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _))
      let anyJ := scCastOut (mul_one (m1 n q)) (scArray (ni1 n q) 1 (m1 n q) fun j =>
        scCompose baseInfo (scOf (balancedBoolTreeCircuit 6 false)
          (balancedBoolTreeCircuit_numInputs 6 false) (balancedBoolTreeCircuit_numOutputs 6 false)) fun b =>
          if b.1 = 0 then Sum.inl ⟨m1 n q + j.1, by dsimp only [ni1, ni, sparseNi, m1]; omega⟩
          else if b.1 = 1 then Sum.inr ⟨m1 n q * m1 n q + m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
          else if b.1 = 2 then
            have := mul_add_lt_mul_left hx j.2
            Sum.inr ⟨x * m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
          else if b.1 = 3 then
            have := mul_add_lt_mul_left hy j.2
            Sum.inr ⟨y * m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
          else if b.1 = 4 then
            have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 hy) (by omega : 0 < 1 + wOut1 n q)
            Sum.inr ⟨m1 n q * m1 n q + m1 n q + m1 n q + (j.1 * m1 n q + y) * (1 + wOut1 n q),
              by dsimp only [sparseBaseOut]; omega⟩
          else Sum.inl ⟨m1 n q + m1 n q + x, by dsimp only [ni1, ni, sparseNi, m1] at hx ⊢; omega⟩)
      let orJ := scPipeDirect anyJ (scOf (balancedBoolTreeCircuit (m1 n q) true)
        (balancedBoolTreeCircuit_numInputs (m1 n q) true) (balancedBoolTreeCircuit_numOutputs (m1 n q) true))
      (scCompose orJ (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true)
        (bitwiseOpCircuit_numOutputs 1 true)) fun b =>
        if b.1 = 0 then Sum.inl ⟨m1 n q + m1 n q + y, by dsimp only [ni1, ni, sparseNi, m1] at hy ⊢; omega⟩
        else Sum.inr ⟨0, by omega⟩).c) := by
    have hanyJ : HasParamDirectCircuitGen (k + 1) (fun n q =>
        (scCastOut (mul_one (m1 n q)) (scArray (ni1 n q) 1 (m1 n q) fun j =>
          let xy := optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))
          let x := xy.1 / m1 n q; let y := xy.1 % m1 n q
          have hx : x < m1 n q := div_lt_of_lt_mul_left xy.2
          have hy : y < m1 n q := Nat.mod_lt _ (hm_pos n _)
          let baseInfo := sparseBaseInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _))
          scCompose baseInfo (scOf (balancedBoolTreeCircuit 6 false)
            (balancedBoolTreeCircuit_numInputs 6 false) (balancedBoolTreeCircuit_numOutputs 6 false)) fun b =>
            if b.1 = 0 then Sum.inl ⟨m1 n q + j.1, by dsimp only [ni1, ni, sparseNi, m1]; omega⟩
            else if b.1 = 1 then Sum.inr ⟨m1 n q * m1 n q + m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
            else if b.1 = 2 then
              have := mul_add_lt_mul_left hx j.2
              Sum.inr ⟨x * m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
            else if b.1 = 3 then
              have := mul_add_lt_mul_left hy j.2
              Sum.inr ⟨y * m1 n q + j.1, by dsimp only [sparseBaseOut]; omega⟩
            else if b.1 = 4 then
              have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 hy) (by omega : 0 < 1 + wOut1 n q)
              Sum.inr ⟨m1 n q * m1 n q + m1 n q + m1 n q + (j.1 * m1 n q + y) * (1 + wOut1 n q),
                by dsimp only [sparseBaseOut]; omega⟩
            else Sum.inl ⟨m1 n q + m1 n q + x, by dsimp only [ni1, ni, sparseNi, m1] at hx ⊢; omega⟩)).c) := by
      refine scCastOut_gen _ _ (scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _
        hni1 (ls_const 1) hm1 ?_)
      let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
      let wT2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wT1 n fun a => q a.castSucc
      let wOut2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wOut1 n fun a => q a.castSucc
      have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
      have hwT2 : IsLogspaceComputableFn (k + 2) wT2 := isLogspaceComputableFn_weakenLast hwT1
      have hwOut2 : IsLogspaceComputableFn (k + 2) wOut2 := isLogspaceComputableFn_weakenLast hwOut1
      have hx2 := isLogspaceComputableFn_weakenLast hx1
      have hy2 := isLogspaceComputableFn_weakenLast hy1
      have hj2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
      refine scCompose_gen _ _ _
        (sparseBaseInfoSC_gen m2 wT2 wOut2 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
          (fun n q => hwOut_pos n _) hm2 hwT2 hwOut2)
        (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 6) false (ls_const 6)) ?_ ?_
      · have hb := ls_proj (Fin.last (k + 2))
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hb (ls_const 6)
            (ls_ifEq hb (ls_const 0) (ls_const 0)
              (ls_ifEq hb (ls_const 1) (ls_const 1)
                (ls_ifEq hb (ls_const 2) (ls_const 1)
                  (ls_ifEq hb (ls_const 3) (ls_const 1)
                    (ls_ifEq hb (ls_const 4) (ls_const 1) (ls_const 0))))))
            (ls_const 0))
      · have hm3 := isLogspaceComputableFn_weakenLast hm2
        have hwOut3 := isLogspaceComputableFn_weakenLast hwOut2
        have hx3 := isLogspaceComputableFn_weakenLast hx2
        have hy3 := isLogspaceComputableFn_weakenLast hy2
        have hj3 := isLogspaceComputableFn_weakenLast hj2
        have hb := ls_proj (Fin.last (k + 2))
        have hmm3 := ls_mul hm3 hm3
        have h0 := ls_add hm3 hj3
        have h1 := ls_add (ls_add hmm3 hm3) hj3
        have h2 := ls_add (ls_mul hx3 hm3) hj3
        have h3 := ls_add (ls_mul hy3 hm3) hj3
        have h4 := ls_add (ls_add (ls_add hmm3 hm3) hm3)
          (ls_mul (ls_add (ls_mul hj3 hm3) hy3) (ls_add (ls_const 1) hwOut3))
        have h5 := ls_add (ls_add hm3 hm3) hx3
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hb (ls_const 6)
            (ls_ifEq hb (ls_const 0) h0
              (ls_ifEq hb (ls_const 1) h1
                (ls_ifEq hb (ls_const 2) h2
                  (ls_ifEq hb (ls_const 3) h3
                    (ls_ifEq hb (ls_const 4) h4 h5)))))
            (ls_const 0))
    have horJ := scPipeDirect_hasParamDirectGen _
      (fun n q => scOf (balancedBoolTreeCircuit (m1 n q) true)
        (balancedBoolTreeCircuit_numInputs (m1 n q) true) (balancedBoolTreeCircuit_numOutputs (m1 n q) true))
      hanyJ (balancedBoolTreeCircuit_hasParamDirectGen m1 true hm1)
    refine scCompose_gen _ _ _ horJ (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_ ?_
    · have hb := ls_proj (Fin.last (k + 1))
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
    · have hm2 := isLogspaceComputableFn_weakenLast hm1
      have hy2 := isLogspaceComputableFn_weakenLast hy1
      have hb := ls_proj (Fin.last (k + 1))
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_add (ls_add hm2 hm2) hy2) (ls_const 0)) (ls_const 0))
  have hite := hasParamDirectCircuitGen_ite
    (fun n q => if (optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1 / m1 n q =
        (optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1 % m1 n q then 0 else 1)
    _ _ (ls_ifEq hx1 hy1 (ls_const 0) (ls_const 1)) hzero helse
  refine hasParamDirectCircuitGen_congr (fun n q => ?_) hite
  dsimp only [sparseAdjCellSC]
  by_cases hxy : (optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1 / m1 n q =
      (optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1 % m1 n q
  · simp [hxy, m1, ni1, ni, mm1, mm]
  · simp [hxy, m1, wT1, wOut1, ni1, ni, mm1, mm]

private lemma sparseDeg1ColSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseBaseInfoSC_size
  refine ⟨pb + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 4,
    fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseDeg1ColSC]
  rw [scPipeDirect_size, scCompose_size, scPipe_size, scWire_size]
  have hbi := hpb m wT wOut hm0 hwT0 hwOut0
  have hand : (bitwiseOpCircuit m true).size = 3 * m := rfl
  have hpr := priorityFirstCircuit_size m
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  change (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + m + (bitwiseOpCircuit m true).size +
    (priorityFirstCircuit m).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseDeg1ColSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cb, hcb⟩ := sparseBaseInfoSC_depth
  refine ⟨cb + 15, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseDeg1ColSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scCompose_depth _ _ _) 1) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (scPipe_depth _ _ _) 1) _) 1) _) ?_
  rw [scWire_depth]
  have hbi := hcb m wT wOut hm0 hwT0 hwOut0
  have ha := bitwiseOpCircuit_circuitDepth m true
  have hpr := priorityFirstCircuit_circuitDepth m
  change _ + 1 + 0 + 1 + (bitwiseOpCircuit m true).circuitDepth + 1 + (priorityFirstCircuit m).circuitDepth ≤ _
  nlinarith

private lemma sparseDeg1ColSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseDeg1ColSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  dsimp only [sparseDeg1ColSC]
  have hslice : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (sparseBaseInfoSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
        (scWire (m n p) (m n p) id) fun j => ⟨m n p * m n p + j.1, by dsimp only [sparseBaseOut]; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _
      (sparseBaseInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut)
      (scWireId_gen m hm) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hj := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hj hm1 (ls_add (ls_mul hm1 hm1) hj) (ls_const 0))
  refine scPipeDirect_hasParamDirectGen _ _ ?_ (priorityFirstCircuit_hasParamDirectGen m hm)
  refine scCompose_gen _ _ _ hslice (bitwiseOpCircuit_hasParamDirectGen m true hm) ?_ ?_
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hk := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hk (ls_mul (ls_const 2) hm1) (ls_ifLt hk hm1 (ls_const 1) (ls_const 0)) (ls_const 0))
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hk := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hk (ls_mul (ls_const 2) hm1) (ls_ifLt hk hm1 hk (ls_add hm1 (ls_sub hk hm1))) (ls_const 0))

private lemma sparseDeg1RootSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseBaseInfoSC_size
  obtain ⟨pc, hpc⟩ := sparseDeg1ColSC_size
  let B : Polynomial ℕ := Polynomial.X * (pc + pb + Polynomial.C 25) + Polynomial.C 5 * Polynomial.X + Polynomial.C 10
  refine ⟨Polynomial.X * (B + Polynomial.C 1) + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X,
    fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseDeg1RootSC]
  rw [scPipeDirect_size, scCastOut_size]
  have hbi := hpb m wT wOut hm0 hwT0 hwOut0
  have hdc := hpc m wT wOut hm0 hwT0 hwOut0
  have hpr := priorityFirstCircuit_size m
  refine le_trans (Nat.add_le_add_right
    (scArray_size_le (sparseNi m wT) 1 m _ (B.eval (m + wT + wOut)) fun i => by
      rw [scPipeDirect_size, scCastOut_size]
      refine le_trans (Nat.add_le_add_right
        (scArray_size_le (sparseNi m wT) 1 m _
          ((sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.size +
            (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 18) fun j0 => by
          rw [scCompose_size, scShare_size]
          have h3 := balancedBoolTreeCircuit_size 3 false
          change _ + _ + (balancedBoolTreeCircuit 3 false).size ≤ _; omega) _) ?_
      have hor := balancedBoolTreeCircuit_size m true
      have hmul : m * ((sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.size +
          (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 19) ≤
          (m + wT + wOut) * (pc.eval (m + wT + wOut) + pb.eval (m + wT + wOut) + 25) :=
        Nat.mul_le_mul (by omega) (by omega)
      change m * (_ + 18 + 1) + (balancedBoolTreeCircuit m true).size ≤ _
      rw [show (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.size +
        (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 18 + 1 =
        (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.size +
        (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.size + 19 by omega]
      dsimp only [B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega) _) ?_
  have hmul1 : m * (B.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (B.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  change m * (B.eval (m + wT + wOut) + 1) + (priorityFirstCircuit m).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseDeg1RootSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cb, hcb⟩ := sparseBaseInfoSC_depth
  obtain ⟨cc, hcc⟩ := sparseDeg1ColSC_depth
  refine ⟨max cb cc + 20, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseDeg1RootSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hbi := hcb m wT wOut hm0 hwT0 hwOut0
  have hdc := hcc m wT wOut hm0 hwT0 hwOut0
  have hpr := priorityFirstCircuit_circuitDepth m
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scArray_depth_le (sparseNi m wT) 1 m _
      (max cb cc * Nat.log 2 (m + wT + wOut + 2) + Nat.log 2 (m + 1) + 9) fun i => by
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (scArray_depth_le (sparseNi m wT) 1 m _ (max cb cc * Nat.log 2 (m + wT + wOut + 2) + 6) fun j0 => by
          refine le_trans (scCompose_depth _ _ _) ?_
          have hs := scShare_depth (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0)
            (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0)
          have h3 := balancedBoolTreeCircuit_circuitDepth 3 false
          have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
          have h1 : (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
              max cb cc * Nat.log 2 (m + wT + wOut + 2) :=
            le_trans hdc (Nat.mul_le_mul_right _ (le_max_right _ _))
          have h2 : (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
              max cb cc * Nat.log 2 (m + wT + wOut + 2) :=
            le_trans hbi (Nat.mul_le_mul_right _ (le_max_left _ _))
          change _ + 1 + (balancedBoolTreeCircuit 3 false).circuitDepth ≤ _; omega) 1) _) ?_
      have hor := balancedBoolTreeCircuit_circuitDepth m true
      change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _; omega) 1) _) ?_
  change _ + 1 + (priorityFirstCircuit m).circuitDepth ≤ _; nlinarith

private lemma sparseDeg1RootSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseDeg1RootSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseDeg1RootSC]
  refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_) (priorityFirstCircuit_hasParamDirectGen m hm)
  refine scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hi1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _ ?_)
    (balancedBoolTreeCircuit_hasParamDirectGen m1 true hm1)
  refine scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _ hni1 (ls_const 1) hm1 ?_
  let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
  let wT2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wT1 n fun a => q a.castSucc
  let wOut2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wOut1 n fun a => q a.castSucc
  have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
  have hwT2 : IsLogspaceComputableFn (k + 2) wT2 := isLogspaceComputableFn_weakenLast hwT1
  have hwOut2 : IsLogspaceComputableFn (k + 2) wOut2 := isLogspaceComputableFn_weakenLast hwOut1
  have hi2 := isLogspaceComputableFn_weakenLast hi1
  have hj2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
  refine scCompose_gen _ _ _
    (scShare_hasParamDirectGen _ _
      (sparseDeg1ColSC_gen m2 wT2 wOut2 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
        (fun n q => hwOut_pos n _) hm2 hwT2 hwOut2)
      (sparseBaseInfoSC_gen m2 wT2 wOut2 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
        (fun n q => hwOut_pos n _) hm2 hwT2 hwOut2))
    (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3)) ?_ ?_
  · have hb := ls_proj (Fin.last (k + 2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 3) (ls_ifEq hb (ls_const 0) (ls_const 1) (ls_ifEq hb (ls_const 1) (ls_const 1) (ls_const 0)))
        (ls_const 0))
  · have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hi3 := isLogspaceComputableFn_weakenLast hi2
    have hj3 := isLogspaceComputableFn_weakenLast hj2
    have hb := ls_proj (Fin.last (k + 2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 3)
        (ls_ifEq hb (ls_const 0) hj3
          (ls_ifEq hb (ls_const 1) (ls_add hm3 (ls_add (ls_mul hi3 hm3) hj3)) (ls_add (ls_add hm3 hm3) hi3)))
        (ls_const 0))

private lemma sparseRootOneHotSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pr, hpr⟩ := sparseDeg1RootSC_size
  refine ⟨Polynomial.C 2 * pr + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 20,
    fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRootOneHotSC]
  rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scShare_size, scPipeDirect_size, scWire_size]
  have hdr := hpr m wT wOut hm0 hwT0 hwOut0
  have hor := balancedBoolTreeCircuit_size m true
  have hpf := priorityFirstCircuit_size m
  have hmx := muxCircuit_size m
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  change _ + (balancedBoolTreeCircuit m true).size + (_ + (m + (priorityFirstCircuit m).size)) + (muxCircuit m).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseRootOneHotSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cr, hcr⟩ := sparseDeg1RootSC_depth
  refine ⟨cr + 20, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRootOneHotSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hdr := hcr m wT wOut hm0 hwT0 hwOut0
  have hor := balancedBoolTreeCircuit_circuitDepth m true
  have hpf := priorityFirstCircuit_circuitDepth m
  have hmx := muxCircuit_circuitDepth m
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le (c := cr * Nat.log 2 (m + wT + wOut + 2) + Nat.log 2 (m + 1) + 10)
      (by refine le_trans (scPipeDirect_depth _ _) ?_
          change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _; omega)
      (le_trans (scShare_depth _ _) (max_le (by omega)
        (by refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]
            change 0 + 1 + (priorityFirstCircuit m).circuitDepth ≤ _; omega))))) 1) _) ?_
  change _ + 1 + (muxCircuit m).circuitDepth ≤ _; nlinarith

private lemma sparseRootOneHotSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseRootOneHotSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  have hdr := sparseDeg1RootSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hfb : HasParamDirectCircuitGen k (fun n p =>
      (scPipeDirect (scWire (ni n p) (m n p) fun i => ⟨m n p + m n p + i.1, by dsimp only [ni, sparseNi]; omega⟩)
        (scOf (priorityFirstCircuit (m n p)) (priorityFirstCircuit_numInputs (m n p))
          (priorityFirstCircuit_numOutputs (m n p)))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (scWire_gen ni m _ hni hm ?_) (priorityFirstCircuit_hasParamDirectGen m hm)
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hi := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hi hm1 (ls_add (ls_add hm1 hm1) hi) (ls_const 0))
  dsimp only [sparseRootOneHotSC]
  exact scPipeDirect_hasParamDirectGen _ _
    (scCastOut_gen _ _
      (scShare_hasParamDirectGen _ _
        (scPipeDirect_hasParamDirectGen _ _ hdr (balancedBoolTreeCircuit_hasParamDirectGen m true hm))
        (scShare_hasParamDirectGen _ _ hdr hfb)))
    (muxCircuit_hasParamDirectGen m hm)

private lemma sparseRootWitSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseBaseInfoSC_size
  obtain ⟨pc, hpc⟩ := sparseDeg1ColSC_size
  obtain ⟨pr, hpr⟩ := sparseDeg1RootSC_size
  let B : Polynomial ℕ := pc + pr + pb + Polynomial.C 6 * Polynomial.X + Polynomial.C 20
  refine ⟨pr + Polynomial.C 5 * Polynomial.X + Polynomial.X ^ 2 * (B + Polynomial.C 1) +
    Polynomial.C 5 * Polynomial.X ^ 3 + Polynomial.C 10 * Polynomial.X ^ 2 +
    Polynomial.C 20 * Polynomial.X + Polynomial.C 30, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRootWitSC]
  rw [scPipeDirect_size, scShare_size, scPipeDirect_size, scPipe_size]
  have hbi := hpb m wT wOut hm0 hwT0 hwOut0
  have hdc := hpc m wT wOut hm0 hwT0 hwOut0
  have hdr := hpr m wT wOut hm0 hwT0 hwOut0
  have horM := balancedBoolTreeCircuit_size m true
  have hmSup := maskCircuit_size (1 + wOut)
  have hpar : (parReplicateCircuit (1 + wOut) (balancedBoolTreeCircuit (m * m) true)).size ≤
      (1 + wOut) * (4 * (m * m + 1) + 1) := by
    rw [parReplicateCircuit_size]
    have hbt := balancedBoolTreeCircuit_size (m * m) true
    have hng : (balancedBoolTreeCircuit (m * m) true).numGates ≤ (balancedBoolTreeCircuit (m * m) true).size := by
      unfold BoolCircuit.size; omega
    exact Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (scArray_size_le (sparseNi m wT) (1 + wOut) (m * m) _ (B.eval (m + wT + wOut)) fun j0r => by
      rw [scPipe_size, scShare_size, scPipe_size, scShare_size]
      have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
      change (_ + _ + (bitwiseOpCircuit 1 true).size + _) + (maskCircuit (1 + wOut)).size ≤ _
      dsimp only [B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega) _) _) _) ?_
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hcube : (1 + wOut) * (4 * (m * m + 1) + 1) ≤
      4 * (m + wT + wOut) ^ 3 + 5 * (m + wT + wOut) ^ 2 + 5 * (m + wT + wOut) + 5 := by
    have h1 : wOut * (m * m) ≤ (m + wT + wOut) ^ 3 := by
      rw [pow_succ, sq]
      calc wOut * (m * m) = m * m * wOut := by ring
        _ ≤ (m + wT + wOut) * (m + wT + wOut) * (m + wT + wOut) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    nlinarith
  have hmul : m * m * (B.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) ^ 2 * (B.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ hsq
  change _ + (balancedBoolTreeCircuit m true).size +
    (m * m * (B.eval (m + wT + wOut) + 1) + (parReplicateCircuit (1 + wOut) (balancedBoolTreeCircuit (m * m) true)).size) +
    (maskCircuit (1 + wOut)).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma sparseRootWitSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cb, hcb⟩ := sparseBaseInfoSC_depth
  obtain ⟨cc, hcc⟩ := sparseDeg1ColSC_depth
  obtain ⟨cr, hcr⟩ := sparseDeg1RootSC_depth
  refine ⟨max (max cb cc) cr + 25, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRootWitSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogMM : Nat.log 2 (m * m + 1) ≤ 4 * Nat.log 2 (m + wT + wOut + 2) :=
    le_trans (Nat.log_mono_right (by omega : m * m + 1 ≤ m * m + 2))
      (le_trans (nat_log2_sq_le m) (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega))))
  have hbi := hcb m wT wOut hm0 hwT0 hwOut0
  have hdc := hcc m wT wOut hm0 hwT0 hwOut0
  have hdr := hcr m wT wOut hm0 hwT0 hwOut0
  have hM : max (max cb cc) cr * Nat.log 2 (m + wT + wOut + 2) ≥
      max (max (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth
        (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth)
        (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth := by
    refine max_le (max_le ?_ ?_) ?_
    · exact le_trans hbi (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans hdc (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact le_trans hdr (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hmSup := maskCircuit_circuitDepth (1 + wOut)
  have horM := balancedBoolTreeCircuit_circuitDepth m true
  have horMM := balancedBoolTreeCircuit_circuitDepth (m * m) true
  have hpar := parReplicateCircuit_circuitDepth (1 + wOut) (balancedBoolTreeCircuit (m * m) true)
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le
      (c := max (max cb cc) cr * Nat.log 2 (m + wT + wOut + 2) + Nat.log 2 (m * m + 1) + 12)
      (by refine le_trans (scPipeDirect_depth _ _) ?_
          change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _
          have hdr' : (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
              max (max cb cc) cr * Nat.log 2 (m + wT + wOut + 2) :=
            le_trans hdr (Nat.mul_le_mul_right _ (le_max_right _ _))
          have hlogMM' : Nat.log 2 (m + 1) ≤ Nat.log 2 (m * m + 1) :=
            Nat.log_mono_right (by nlinarith)
          omega)
      (by refine le_trans (scPipe_depth _ _ _) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (scArray_depth_le (sparseNi m wT) (1 + wOut) (m * m) _
              (max (max cb cc) cr * Nat.log 2 (m + wT + wOut + 2) + 8) fun j0r => by
              refine le_trans (scPipe_depth _ _ _) ?_
              refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
                (le_trans (scShare_depth _ _) (max_le
                  (c := max (max cb cc) cr * Nat.log 2 (m + wT + wOut + 2) + 4)
                  (by refine le_trans (scPipe_depth _ _ _) ?_
                      have hsh2 := scShare_depth (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0)
                        (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0)
                      change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; omega)
                  (by omega))) 1) _) ?_
              change _ + 1 + (maskCircuit (1 + wOut)).circuitDepth ≤ _; omega) 1) _) ?_
          change _ + 1 + (parReplicateCircuit (1 + wOut) (balancedBoolTreeCircuit (m * m) true)).circuitDepth ≤ _
          omega))) 1) _) ?_
  change _ + 1 + (maskCircuit (1 + wOut)).circuitDepth ≤ _; nlinarith

private lemma sparseRootWitSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseRootWitSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  let sup : ℕ → (Fin k → ℕ) → ℕ := fun n p => 1 + wOut n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hsup : IsLogspaceComputableFn k sup := ls_add (ls_const 1) hwOut
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  have hdr := sparseDeg1RootSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hhas := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (balancedBoolTreeCircuit (m n p) true)
      (balancedBoolTreeCircuit_numInputs (m n p) true) (balancedBoolTreeCircuit_numOutputs (m n p) true))
    hdr (balancedBoolTreeCircuit_hasParamDirectGen m true hm)
  have hcands : HasParamDirectCircuitGen k (fun n p =>
      (scArray (ni n p) (sup n p) (mm n p) fun j0r =>
        let j0 := j0r.1 / m n p; let r := j0r.1 % m n p
        have hj0 : j0 < m n p := div_lt_of_lt_mul_left j0r.2
        have hr : r < m n p := Nat.mod_lt _ (hm_pos n p)
        let baseInfo := sparseBaseInfoSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        let deg1Col := sparseDeg1ColSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        let deg1Root := sparseDeg1RootSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        let both := scPipe (scShare deg1Col deg1Root)
          (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
          fun b => if b.1 = 0 then ⟨j0, Nat.lt_of_lt_of_le hj0 (Nat.le_add_right _ _)⟩
            else ⟨m n p + r, Nat.add_lt_add_left hr _⟩
        scPipe (scShare both baseInfo)
          (scOf (maskCircuit (sup n p)) (maskCircuit_numInputs (sup n p)) (maskCircuit_numOutputs (sup n p)))
          fun b =>
            if hb0 : b.1 = 0 then ⟨0, by omega⟩
            else
              have hb' : b.1 - 1 < sup n p := by have := b.2; omega
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj0 hr) hb'
              ⟨1 + m n p * m n p + m n p + m n p + (j0 * m n p + r) * sup n p + (b.1 - 1),
                by dsimp only [sparseBaseOut, sup] at hProd ⊢; omega⟩).c) := by
    refine scArray_gen_clamped ni sup mm (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _ hni hsup hmm ?_
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
    let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
    let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
    let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun a => q a.castSucc
    let sup1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => sup n fun a => q a.castSucc
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
    have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
    have hsup1 : IsLogspaceComputableFn (k + 1) sup1 := isLogspaceComputableFn_weakenLast hsup
    have hj0r1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
    have hj0_1 := ls_div hj0r1 hm1
    have hr_1 := ls_mod hj0r1 hm1
    have hboth : HasParamDirectCircuitGen (k + 1) (fun n q =>
        let j0r := optFin (q (Fin.last k)) (mm1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))
        (scPipe (scShare
            (sparseDeg1ColSC (m1 n q) (wT1 n q) (wOut1 n q)
              (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
            (sparseDeg1RootSC (m1 n q) (wT1 n q) (wOut1 n q)
              (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _))))
          (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
          fun b => if b.1 = 0 then ⟨j0r.1 / m1 n q, by have := div_lt_of_lt_mul_left j0r.2; dsimp only [m1] at *; omega⟩
            else ⟨m1 n q + j0r.1 % m1 n q, by have := Nat.mod_lt j0r.1 (hm_pos n (fun a => q a.castSucc)); dsimp only [m1] at *; omega⟩).c) := by
      refine scPipe_hasParamDirectGen _ _ _
        (scShare_hasParamDirectGen _ _
          (sparseDeg1ColSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
            (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1)
          (sparseDeg1RootSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
            (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1))
        (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
      have hm2 := isLogspaceComputableFn_weakenLast hm1
      have hj0_2 := isLogspaceComputableFn_weakenLast hj0_1
      have hr_2 := isLogspaceComputableFn_weakenLast hr_1
      have hb := ls_proj (Fin.last (k + 1))
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) hj0_2 (ls_add hm2 hr_2)) (ls_const 0))
    refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _ hboth
        (sparseBaseInfoSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
          (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1))
      (maskCircuit_hasParamDirectGen sup1 hsup1) ?_
    have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hsup2 := isLogspaceComputableFn_weakenLast hsup1
    have hj0_2 := isLogspaceComputableFn_weakenLast hj0_1
    have hr_2 := isLogspaceComputableFn_weakenLast hr_1
    have hb := ls_proj (Fin.last (k + 1))
    have hval := ls_add (ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hm2 hm2)) hm2) hm2)
      (ls_mul (ls_add (ls_mul hj0_2 hm2) hr_2) hsup2)) (ls_sub hb (ls_const 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_add (ls_const 1) hsup2) (ls_ifEq hb (ls_const 0) (ls_const 0) hval) (ls_const 0))
  have horW := scPipe_hasParamDirectGen _
    (fun n p => scOf (parReplicateCircuit (sup n p) (balancedBoolTreeCircuit (mm n p) true))
      ((parReplicateCircuit_numInputs (sup n p) (balancedBoolTreeCircuit (mm n p) true)).trans
        (congrArg (sup n p * ·) (balancedBoolTreeCircuit_numInputs (mm n p) true)))
      ((parReplicateCircuit_numOutputs (sup n p) (balancedBoolTreeCircuit (mm n p) true)).trans
        ((congrArg (sup n p * ·) (balancedBoolTreeCircuit_numOutputs (mm n p) true)).trans (mul_one (sup n p)))))
    (fun n p i =>
      let bit := i.1 / mm n p; let idx := i.1 % mm n p
      ⟨idx * sup n p + bit,
        mul_add_lt_mul_left (Nat.mod_lt _ (Nat.mul_pos (hm_pos n p) (hm_pos n p))) (div_lt_of_lt_mul_left i.2)⟩)
    hcands
    (parReplicateCircuit_preserve_paramDirectGen sup _ hsup
      (balancedBoolTreeCircuit_hasParamDirectGen mm true hmm)) (by
      have hmm1 := isLogspaceComputableFn_weakenLast hmm
      have hsup1 := isLogspaceComputableFn_weakenLast hsup
      have hi := ls_proj (Fin.last k)
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hi (ls_mul hsup1 hmm1) (ls_add (ls_mul (ls_mod hi hmm1) hsup1) (ls_div hi hmm1)) (ls_const 0)))
  dsimp only [sparseRootWitSC]
  exact scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (maskCircuit (sup n p)) (maskCircuit_numInputs (sup n p)) (maskCircuit_numOutputs (sup n p)))
    (scShare_hasParamDirectGen _ _ hhas horW)
    (maskCircuit_hasParamDirectGen sup hsup)

private lemma sparseNonRootSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseNonRootSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pr, hpr⟩ := sparseRootOneHotSC_size
  refine ⟨Polynomial.X * (pr + Polynomial.C 10), fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseNonRootSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (sparseNi m wT) 1 m _ (pr.eval (m + wT + wOut) + 9) fun y => by
    rw [scCompose_size, scPipeDirect_size, scPipe_size, scWire_size]
    have hr := hpr m wT wOut hm0 hwT0 hwOut0
    have h1 : (bitwiseNotCircuit 1).size = 2 := rfl
    have h2 : (bitwiseOpCircuit 1 true).size = 3 := rfl
    change _ + 1 + (bitwiseNotCircuit 1).size + (bitwiseOpCircuit 1 true).size ≤ _; omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma sparseNonRootSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseNonRootSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + wOut + 2) := by
  obtain ⟨cr, hcr⟩ := sparseRootOneHotSC_depth
  refine ⟨cr + 12, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseNonRootSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  refine scArray_depth_le _ _ _ _ _ fun y => ?_
  refine le_trans (scCompose_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (scPipe_depth _ _ _) 1) _) 1) _) ?_
  rw [scWire_depth]
  have hr := hcr m wT wOut hm0 hwT0 hwOut0
  have hn := bitwiseNotCircuit_circuitDepth 1
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  change _ + 1 + 0 + 1 + (bitwiseNotCircuit 1).circuitDepth + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _
  nlinarith

private lemma sparseNonRootSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseNonRootSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseNonRootSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hy1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hrootY : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipe (sparseRootOneHotSC (m1 n q) (wT1 n q) (wOut1 n q)
          (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
        (scWire 1 1 id) fun _ => optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).c) := by
    refine scPipe_hasParamDirectGen _ _ _
      (sparseRootOneHotSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
        (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1)
      (scWireId_gen (fun _ _ => 1) (ls_const 1)) ?_
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 1) hy2 (ls_const 0))
  refine scCompose_gen _ _ _
    (scPipeDirect_hasParamDirectGen _ _ hrootY (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1)))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_ ?_
  · have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
  · have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_add (ls_add hm2 hm2) hy2) (ls_const 0)) (ls_const 0))

private lemma sparseTreeInfoSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseBaseInfoSC_size
  obtain ⟨pa, hpa⟩ := sparseAdjSC_size
  obtain ⟨pr, hpr⟩ := sparseRootOneHotSC_size
  obtain ⟨pw, hpw⟩ := sparseRootWitSC_size
  obtain ⟨pd, hpd⟩ := sparseDistSC_size
  obtain ⟨pn, hpn⟩ := sparseNonRootSC_size
  obtain ⟨pp, hpp⟩ := popcountCircuit_size
  refine ⟨pb + Polynomial.C 2 * pa + pr + pw + pd + Polynomial.C 2 * pn + pp,
    fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseTreeInfoSC]
  rw [scShare_size, scShare_size, scShare_size, scShare_size, scShare_size,
    scPipeDirect_size, scShare_size, scPipeDirect_size]
  have h1 := hpb m wT wOut hm0 hwT0 hwOut0
  have h2 := hpa m wT wOut hm0 hwT0 hwOut0
  have h3 := hpr m wT wOut hm0 hwT0 hwOut0
  have h4 := hpw m wT wOut hm0 hwT0 hwOut0
  have h5 := le_trans (hpd m) (nat_poly_eval_mono pd (by omega : m ≤ m + wT + wOut))
  have h6 := hpn m wT wOut hm0 hwT0 hwOut0
  have h7 := le_trans (hpp m wOut) (nat_poly_eval_mono pp (by omega : m + wOut ≤ m + wT + wOut))
  dsimp only [scOf]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

private lemma sparseTreeInfoSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := sparseBaseInfoSC_depth
  obtain ⟨ca, hca⟩ := sparseAdjSC_depth
  obtain ⟨cr, hcr⟩ := sparseRootOneHotSC_depth
  obtain ⟨cw, hcw⟩ := sparseRootWitSC_depth
  obtain ⟨cd, hcd⟩ := sparseDistSC_depth
  obtain ⟨cn, hcn⟩ := sparseNonRootSC_depth
  obtain ⟨cp, hcp⟩ := popcountCircuit_circuitDepth
  refine ⟨cb + ca + cr + cw + cd + cn + 2 * cp + 15, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseTreeInfoSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogM : Nat.log 2 (m + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM4 : Nat.log 2 (m + 4) ≤ 2 * Nat.log 2 (m + wT + wOut + 2) := by
    have hlt : m + wT + wOut + 2 < 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : m + 4 < 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2) + 1) := by
      have : 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, mul_comm]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : m + 4 ≠ 0)).mpr h2
    omega
  have h1 := hcb m wT wOut hm0 hwT0 hwOut0
  have h2 := hca m wT wOut hm0 hwT0 hwOut0
  have h3 := hcr m wT wOut hm0 hwT0 hwOut0
  have h4 := hcw m wT wOut hm0 hwT0 hwOut0
  have h5 : (sparseDistSC m).c.circuitDepth ≤ cd * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
    le_trans (hcd m) (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hlogM 2))
  have h6 := hcn m wT wOut hm0 hwT0 hwOut0
  have h7 := hcp m wOut
  refine le_trans (scShare_depth _ _) (max_le
    (le_trans (scShare_depth _ _) (max_le
      (le_trans (scShare_depth _ _) (max_le
        (le_trans (scShare_depth _ _) (max_le
          (le_trans (scShare_depth _ _) (max_le ?_ ?_)) ?_)) ?_)) ?_)) ?_)
  · nlinarith
  · nlinarith
  · nlinarith
  · refine le_trans (scPipeDirect_depth _ _) ?_
    have hsh : (scShare (sparseAdjSC m wT wOut hm0 hwT0 hwOut0)
        (sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0)).c.circuitDepth ≤
        (ca + cr) * Nat.log 2 (m + wT + wOut + 2) :=
      le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
    nlinarith
  · nlinarith
  · refine le_trans (scPipeDirect_depth _ _) ?_
    dsimp only [scOf]; nlinarith

private lemma sparseTreeInfoSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  dsimp only [sparseTreeInfoSC]
  have hbi := sparseBaseInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hadj := sparseAdjSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hroot := sparseRootOneHotSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hwit := sparseRootWitSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hdist := scPipeDirect_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hadj hroot)
    (sparseDistSC_gen m hm_pos hm)
  have hnr := sparseNonRootSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hnum := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (popcountCircuit (m n p) (wOut n p))
      (popcountCircuit_numInputs (m n p) (wOut n p)) (popcountCircuit_numOutputs (m n p) (wOut n p)))
    hnr (popcountCircuit_hasParamDirectGen m wOut hm hwOut)
  exact scShare_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _
        (scShare_hasParamDirectGen _ _
          (scShare_hasParamDirectGen _ _ hbi hadj) hwit) hdist) hnr) hnum

private structure SparseInputSpec {m wT : ℕ} (T : Fin m → Fin m → ℚ)
    (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool) : Prop where
  hinC : ∀ k : Fin m, x ⟨k.1, by dsimp only [sparseNi]; omega⟩ = inC k
  hisCol : ∀ j : Fin m, x ⟨m + j.1, by dsimp only [sparseNi]; omega⟩ = isCol j
  hisRow : ∀ i : Fin m, x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ = isRow i
  hcolRep : ∀ k j : Fin m, inC k = true →
    x ⟨m + m + m + k.1 * m + j.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 j.2) _)
        (by dsimp only [sparseNi]; omega))⟩ = decide (colRep k = j)
  hrowRep : ∀ k i : Fin m, inC k = true →
    x ⟨m + m + m + m * m + k.1 * m + i.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 i.2) _)
        (by dsimp only [sparseNi]; omega))⟩ = decide (rowRep k = i)
  hTNz : ∀ i j : Fin m,
    (∃ b : Fin wT, x ⟨m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1,
      lt_of_eq_of_lt (Nat.add_assoc _ _ _)
        (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) _)⟩ = true) ↔
    T i j ≠ 0

private lemma sparseBaseInfoSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x) :
    let kerDeg (j : Fin m) : ℕ :=
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
    let bi := sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0
    (∀ i j : Fin m,
      scEval bi x ⟨i.1 * m + j.1, by have := mul_add_lt_mul_left i.2 j.2; dsimp only [sparseBaseOut]; omega⟩ =
        decide (T i j ≠ 0)) ∧
    (∀ j : Fin m,
      scEval bi x ⟨m * m + j.1, by dsimp only [sparseBaseOut]; omega⟩ = decide (kerDeg j = 1)) ∧
    (∀ j : Fin m,
      scEval bi x ⟨m * m + m + j.1, by dsimp only [sparseBaseOut]; omega⟩ = decide (kerDeg j = 2)) ∧
    (∀ j y : Fin m,
      scEval bi x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut),
        by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
           dsimp only [sparseBaseOut]; omega⟩ =
        (suppliedWitness colRep rowRep inC j y).isSome) ∧
    (∀ j y : Fin m,
      bitsToNat (fun b : Fin wOut =>
        scEval bi x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
             dsimp only [sparseBaseOut]; omega⟩) =
        (suppliedWitness colRep rowRep inC j y).elim 0 Fin.val) := by
  intro kerDeg bi
  have htnz : ∀ i j : Fin m, scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩ =
      decide (T i j ≠ 0) := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    rw [sparseTNzSC_eval, decide_eq_true_eq]
    exact hs.hTNz i j
  have hdeg_eq : ∀ j : Fin m,
      (∑ i : Fin m, if (x ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩ &&
        scEval (sparseTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) then 1 else 0) = kerDeg j := by
    intro j
    dsimp only [kerDeg]
    rw [filter_finRange_length_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs.hisRow i, htnz i j]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hlt := mul_add_lt_mul_left i.2 j.2
    dsimp only [bi, sparseBaseInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ hlt]
    exact htnz i j
  · intro j
    dsimp only [bi, sparseBaseInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m * m + j.1 - m * m, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]
    apply Bool.eq_iff_iff.mpr
    rw [sparseDegEqSC_eval m wT wOut 1 hwOut (by omega) x j, hdeg_eq j, decide_eq_true_eq]
  · intro j
    dsimp only [bi, sparseBaseInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m * m + m + j.1 - (m * m + m), by omega⟩ : Fin m) = j :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]
    apply Bool.eq_iff_iff.mpr
    rw [sparseDegEqSC_eval m wT wOut 2 hwOut hwOut2 x j, hdeg_eq j, decide_eq_true_eq]
  · intro j y
    dsimp only [bi, sparseBaseInfoSC]
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) - (m * m + m + m), by
        have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut); omega⟩ :
        Fin (m * m * (1 + wOut))) =
        ⟨(j.1 * m + y.1) * (1 + wOut),
          mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)⟩ :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]
    have hsup := (sparseSuppliedSC_eval m wT wOut hm0 hwOut x j y).1
    refine hsup.trans ?_
    congr 1; congr 1; funext k
    rw [hs.hinC k]
    cases hink : inC k with
    | false => simp
    | true =>
      rw [hs.hcolRep k j hink, hs.hrowRep k y hink]
      simp only [Bool.true_and]
      cases h1 : decide (colRep k = j) <;> cases h2 : decide (rowRep k = y) <;> simp_all
  · intro j y
    have hbits : (fun b : Fin wOut =>
        scEval bi x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
             dsimp only [sparseBaseOut]; omega⟩) =
        fun b : Fin wOut => scEval (sparseSuppliedSC m wT wOut hm0) x
          ⟨(j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
            mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)⟩ := by
      funext b
      dsimp only [bi, sparseBaseInfoSC]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      congr 1; ext; dsimp only; omega
    rw [hbits]
    have hsup := sparseSuppliedSC_eval m wT wOut hm0 hwOut x j y
    have hpred : (fun k : Fin m =>
        x ⟨k.1, by dsimp only [sparseNi]; omega⟩ &&
        x ⟨m + m + m + k.1 * m + j.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 j.2) _) (by dsimp only [sparseNi]; omega))⟩ &&
        x ⟨m + m + m + m * m + k.1 * m + y.1, lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 y.2) _) (by dsimp only [sparseNi]; omega))⟩) =
        fun k : Fin m => inC k && decide (colRep k = j && rowRep k = y) := by
      funext k
      rw [hs.hinC k]
      cases hink : inC k with
      | false => simp
      | true =>
        rw [hs.hcolRep k j hink, hs.hrowRep k y hink]
        simp only [Bool.true_and]
        cases h1 : decide (colRep k = j) <;> cases h2 : decide (rowRep k = y) <;> simp_all
    cases hw : suppliedWitness colRep rowRep inC j y with
    | none =>
      simp only [Option.elim_none]
      apply hsup.2.2
      rw [hpred]; exact hw
    | some k =>
      simp only [Option.elim_some]
      apply hsup.2.1 k
      rw [hpred]; exact hw

private lemma sparseAdjSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x) (a b : Fin m) :
    scEval (sparseAdjSC m wT wOut hm0 hwT0 hwOut0) x ⟨a.1 * m + b.1, mul_add_lt_mul_left a.2 b.2⟩ =
      rowDigraphAdj T colRep rowRep isCol isRow inC a b := by
  have hbi := sparseBaseInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hdiv : (a.1 * m + b.1) / m = a.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
      Nat.div_eq_of_lt b.2, zero_add]
  have hmod : (a.1 * m + b.1) % m = b.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  dsimp only [sparseAdjSC]
  rw [scEval_scCastOut, scEval_scArray_one]
  dsimp only [sparseAdjCellSC]
  simp only [hdiv, hmod]
  by_cases hab : a.1 = b.1
  · rw [if_pos hab, scEval_scConst]
    have : a = b := Fin.ext hab
    subst this; simp [rowDigraphAdj]
  · rw [if_neg hab]
    have hne : a ≠ b := fun h => hab (congrArg Fin.val h)
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scCompose, scEval_and1, Bool.and_eq_true]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    rw [hs.hisRow b, scEval_scPipeDirect, scEval_treeOr]
    simp only [rowDigraphAdj, hne, ne_eq, not_false_eq_true, decide_true, Bool.and_true,
      Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨hrb, j, hj⟩
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_treeAnd] at hj
      have h0 := hj ⟨0, by decide⟩; have h1 := hj ⟨1, by decide⟩; have h2 := hj ⟨2, by decide⟩
      have h3 := hj ⟨3, by decide⟩; have h4 := hj ⟨4, by decide⟩; have h5 := hj ⟨5, by decide⟩
      simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
        show ¬ (2 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 0 by decide, show ¬ (4 : ℕ) = 1 by decide,
        show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide, show ¬ (5 : ℕ) = 0 by decide,
        show ¬ (5 : ℕ) = 1 by decide, show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide,
        show ¬ (5 : ℕ) = 4 by decide] at h0 h1 h2 h3 h4 h5
      rw [hs.hisCol j] at h0
      rw [hbi.2.2.1 j] at h1
      rw [hbi.1 a j] at h2
      rw [hbi.1 b j] at h3
      rw [hbi.2.2.2.1 j b] at h4
      rw [hs.hisRow a] at h5
      exact ⟨⟨h5, hrb⟩, j, ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩⟩
    · rintro ⟨⟨hra, hrb⟩, j, ⟨⟨⟨⟨hcj, hd2⟩, hTaj⟩, hTbj⟩, hsup⟩⟩
      refine ⟨hrb, j, ?_⟩
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_treeAnd]
      intro idx
      fin_cases idx
      · simpa only [↓reduceIte] using (hs.hisCol j).trans hcj
      · simpa only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte] using (hbi.2.2.1 j).trans hd2
      · simpa only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] using
          (hbi.1 a j).trans hTaj
      · simpa only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
          show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte] using (hbi.1 b j).trans hTbj
      · simpa only [show ¬ (4 : ℕ) = 0 by decide, show ¬ (4 : ℕ) = 1 by decide,
          show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide, ↓reduceIte] using
          (hbi.2.2.2.1 j b).trans hsup
      · simpa only [show ¬ (5 : ℕ) = 0 by decide, show ¬ (5 : ℕ) = 1 by decide,
          show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide,
          show ¬ (5 : ℕ) = 4 by decide, ↓reduceIte] using (hs.hisRow a).trans hra

private lemma sparseDeg1ColSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x) (j : Fin m) :
    let kerDeg (j : Fin m) : ℕ :=
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
    let deg1Col? := (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)
    scEval (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0) x j = decide (deg1Col? = some j) := by
  intro kerDeg deg1Col?
  have hbi := sparseBaseInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  apply Bool.eq_iff_iff.mpr
  dsimp only [sparseDeg1ColSC]
  rw [scEval_scPipeDirect, scEval_prio, decide_eq_true_eq, find?_finRange_eq_some_iff]
  have helem : ∀ k : Fin m,
      scEval (scCompose (scPipe (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) (scWire m m id) fun j =>
          ⟨m * m + j.1, by dsimp only [sparseBaseOut]; omega⟩)
        (scOf (bitwiseOpCircuit m true) (bitwiseOpCircuit_numInputs m true) (bitwiseOpCircuit_numOutputs m true))
        fun k => if hk : k.1 < m then Sum.inr ⟨k.1, hk⟩
          else Sum.inl ⟨m + (k.1 - m), by dsimp only [sparseNi]; omega⟩) x k =
        (isCol k && decide (kerDeg k = 1)) := by
    intro k
    rw [scEval_scCompose, scEval_andW]
    simp only [Fin.is_lt, ↓reduceDIte, show ¬ (m + k.1 < m) by omega, Nat.add_sub_cancel_left,
      scEval_scPipe, scEval_scWire, id_eq]
    rw [hs.hisCol k, hbi.2.1 k, Bool.and_comm]
  simp_rw [helem]

private lemma sparseDeg1RootSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x) (i : Fin m) :
    let kerDeg (j : Fin m) : ℕ :=
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
    let deg1Col? := (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)
    let deg1Root? : Option (Fin m) :=
      match deg1Col? with
      | none => none
      | some j0 => (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0)
    scEval (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0) x i = decide (deg1Root? = some i) := by
  intro kerDeg deg1Col? deg1Root?
  have hbi := sparseBaseInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hdc := sparseDeg1ColSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hmask : ∀ r : Fin m,
      scEval (scCastOut (mul_one m) (scArray (sparseNi m wT) 1 m fun r : Fin m =>
        scPipeDirect (scCastOut (mul_one m) (scArray (sparseNi m wT) 1 m fun j0 : Fin m =>
          scCompose (scShare (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0)
              (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (balancedBoolTreeCircuit 3 false)
              (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))
            fun b => if b.1 = 0 then Sum.inr ⟨j0.1, by dsimp only [sparseBaseOut]; omega⟩
              else if b.1 = 1 then Sum.inr ⟨m + (r.1 * m + j0.1),
                by have := mul_add_lt_mul_left r.2 j0.2; dsimp only [sparseBaseOut]; omega⟩
              else Sum.inl ⟨m + m + r.1, by dsimp only [sparseNi]; omega⟩))
          (scOf (balancedBoolTreeCircuit m true)
            (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)))) x r =
        match deg1Col? with
        | none => false
        | some j0 => isRow r && decide (T r j0 ≠ 0) := by
    intro r
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_treeOr]
    have hcell : ∀ j0 : Fin m,
        scEval (scCastOut (mul_one m) (scArray (sparseNi m wT) 1 m fun j0 : Fin m =>
          scCompose (scShare (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0)
              (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (balancedBoolTreeCircuit 3 false)
              (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false))
            fun b => if b.1 = 0 then Sum.inr ⟨j0.1, by dsimp only [sparseBaseOut]; omega⟩
              else if b.1 = 1 then Sum.inr ⟨m + (r.1 * m + j0.1),
                by have := mul_add_lt_mul_left r.2 j0.2; dsimp only [sparseBaseOut]; omega⟩
              else Sum.inl ⟨m + m + r.1, by dsimp only [sparseNi]; omega⟩)) x j0 = true ↔
          deg1Col? = some j0 ∧ isRow r = true ∧ T r j0 ≠ 0 := by
      intro j0
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_treeAnd]
      constructor
      · intro hall
        have h0 := hall ⟨0, by decide⟩; have h1 := hall ⟨1, by decide⟩; have h2 := hall ⟨2, by decide⟩
        simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
          show ¬ (2 : ℕ) = 1 by decide, scEval_scShare, Fin.is_lt, ↓reduceDIte,
          show ¬ (m + (r.1 * m + j0.1) < m) by omega, Nat.add_sub_cancel_left] at h0 h1 h2
        rw [hdc j0, decide_eq_true_eq] at h0
        rw [hbi.1 r j0, decide_eq_true_eq] at h1
        rw [hs.hisRow r] at h2
        exact ⟨h0, h2, h1⟩
      · rintro ⟨h0, h2, h1⟩ b
        fin_cases b
        · simp only [↓reduceIte, scEval_scShare, Fin.is_lt, ↓reduceDIte]
          rw [hdc j0, decide_eq_true_eq]; exact h0
        · simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, scEval_scShare,
            show ¬ (m + (r.1 * m + j0.1) < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          rw [hbi.1 r j0, decide_eq_true_eq]; exact h1
        · simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
          rw [hs.hisRow r]; exact h2
    simp_rw [hcell]
    cases hc : deg1Col? with
    | none => simp
    | some j0 =>
      simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, decide_eq_true_eq]
  apply Bool.eq_iff_iff.mpr
  dsimp only [sparseDeg1RootSC]
  rw [scEval_scPipeDirect, scEval_prio, decide_eq_true_eq]
  simp_rw [hmask]
  cases hc : deg1Col? with
  | none =>
    simp [deg1Root?, hc]
  | some j0 =>
    simp only [deg1Root?, hc]
    exact (find?_finRange_eq_some_iff (fun i => isRow i && decide (T i j0 ≠ 0)) i).symm

private def sparseRootInfo {m : ℕ} (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m)
    (isCol isRow inC : Fin m → Bool) (fb : Fin m) : Fin m × Option (Fin m) :=
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  match (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1) with
  | none => (fb, none)
  | some j0 =>
    match (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0) with
    | none => (fb, none)
    | some r => (r, suppliedWitness colRep rowRep inC j0 r)

private lemma sparseRootOneHotSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (i : Fin m) :
    scEval (sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0) x i =
      decide (i = (sparseRootInfo T colRep rowRep isCol isRow inC fb).1) := by
  have hdr := sparseDeg1RootSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let deg1Col? := (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)
  let deg1Root? : Option (Fin m) :=
    match deg1Col? with
    | none => none
    | some j0 => (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0)
  have hfb_prio : ∀ k : Fin m,
      scEval (scPipeDirect (scWire (sparseNi m wT) m fun i => ⟨m + m + i.1, by dsimp only [sparseNi]; omega⟩)
        (scOf (priorityFirstCircuit m) (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m))) x k =
        decide (k = fb) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scPipeDirect, scEval_prio, decide_eq_true_eq]
    simp_rw [scEval_scWire, hs.hisRow]
    constructor
    · intro h
      have h1 := (find?_finRange_eq_some_iff isRow k).mpr h
      rw [hfb] at h1; exact (Option.some.inj h1).symm
    · rintro rfl; exact (find?_finRange_eq_some_iff isRow k).mp hfb
  dsimp only [sparseRootOneHotSC]
  rw [scEval_scPipeDirect, scEval_mux]
  simp only [scEval_scCastOut, scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
    show ¬ (1 + i.1 < 1) by omega, Nat.add_sub_cancel_left, Fin.is_lt,
    show ¬ (1 + m + i.1 < 1) by omega, show (1 + m + i.1 - 1) = m + i.1 by omega,
    show ¬ (m + i.1 < m) by omega]
  have hhas : scEval (scPipeDirect (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0)
      (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
        (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ = deg1Root?.isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scPipeDirect, scEval_treeOr]
    have hdr' : ∀ j : Fin m, scEval (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0) x j = decide (deg1Root? = some j) := hdr
    simp_rw [hdr', decide_eq_true_eq]
    cases deg1Root? <;> simp
  rw [hhas, hdr i, hfb_prio i]
  dsimp only [sparseRootInfo]
  change (if deg1Root?.isSome then decide (deg1Root? = some i) else decide (i = fb)) =
    decide (i = (match deg1Col? with
      | none => (fb, none)
      | some j0 =>
        match (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0) with
        | none => (fb, none)
        | some r => (r, suppliedWitness colRep rowRep inC j0 r)).1)
  cases hc : deg1Col? with
  | none =>
    have hnone : deg1Root? = none := by dsimp only [deg1Root?]; rw [hc]
    simp [hnone]
  | some j0 =>
    dsimp only
    rcases Option.eq_none_or_eq_some ((List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0)) with hr | ⟨r, hr⟩
    · have hnone : deg1Root? = none := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
      simp only [hnone, hr]; simp
    · have hsome : deg1Root? = some r := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
      simp only [hsome, hr]; simp [eq_comm]

private lemma scEval_parRep_treeOr (w k : ℕ) (x : Fin (w * k) → Bool) (o : Fin w) :
    scEval (scOf (parReplicateCircuit w (balancedBoolTreeCircuit k true))
      ((parReplicateCircuit_numInputs w (balancedBoolTreeCircuit k true)).trans
        (congrArg (w * ·) (balancedBoolTreeCircuit_numInputs k true)))
      ((parReplicateCircuit_numOutputs w (balancedBoolTreeCircuit k true)).trans
        ((congrArg (w * ·) (balancedBoolTreeCircuit_numOutputs k true)).trans (mul_one w)))) x o = true ↔
      ∃ j : Fin k, x ⟨o.1 * k + j.1, mul_add_lt_mul_left o.2 j.2⟩ = true := by
  dsimp only [scEval, scOf]
  rw [parReplicateCircuit_eval, balancedBoolTreeCircuit_eval]
  simp only [↓reduceIte, balancedBoolTreeCircuit_numOutputs, Nat.div_one, balancedBoolTreeCircuit_numInputs]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k true)⟩, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩, hj⟩

private lemma sparseRootWitSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x) (fb : Fin m) :
    let rw? := (sparseRootInfo T colRep rowRep isCol isRow inC fb).2
    (scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨0, by omega⟩ = rw?.isSome) ∧
    (bitsToNat (fun b : Fin wOut =>
      scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨1 + b.1, by omega⟩) = rw?.elim 0 Fin.val) := by
  intro rw?
  have hbi := sparseBaseInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hdc := sparseDeg1ColSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hdr := sparseDeg1RootSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let deg1Col? := (List.finRange m).find? fun j => isCol j && decide (kerDeg j = 1)
  let deg1Root? : Option (Fin m) :=
    match deg1Col? with
    | none => none
    | some j0 => (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0)
  have hbit : ∀ (bit : Fin (1 + wOut)),
      scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x bit = true ↔
        ∃ j0 r : Fin m, deg1Col? = some j0 ∧ deg1Root? = some r ∧
          scEval (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) + bit.1,
              by have := mul_add_lt_mul_left (mul_add_lt_mul_left j0.2 r.2) bit.2
                 dsimp only [sparseBaseOut]; omega⟩ = true := by
    intro bit
    dsimp only [sparseRootWitSC]
    rw [scEval_scPipeDirect, scEval_mask, Bool.and_eq_true]
    simp only [scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
      show ¬ (1 + bit.1 < 1) by omega, Nat.add_sub_cancel_left]
    rw [scEval_scPipeDirect, scEval_treeOr, scEval_scPipe, scEval_parRep_treeOr]
    have hhas : (∃ j : Fin m, scEval (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0) x j = true) ↔
        deg1Root?.isSome = true := by
      have hdr' : ∀ j : Fin m, scEval (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0) x j = decide (deg1Root? = some j) := hdr
      simp_rw [hdr', decide_eq_true_eq]
      cases deg1Root? <;> simp
    rw [hhas]
    have hex : (∃ idx : Fin (m * m),
        scEval (scArray (sparseNi m wT) (1 + wOut) (m * m) fun j0r : Fin (m * m) =>
          scPipe (scShare (scPipe (scShare (sparseDeg1ColSC m wT wOut hm0 hwT0 hwOut0)
              (sparseDeg1RootSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
            fun b => if b.1 = 0 then ⟨j0r.1 / m, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left j0r.2) (Nat.le_add_right _ _)⟩
              else ⟨m + j0r.1 % m, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)) _⟩)
            (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (maskCircuit (1 + wOut)) (maskCircuit_numInputs (1 + wOut)) (maskCircuit_numOutputs (1 + wOut)))
            fun b => if hb0 : b.1 = 0 then ⟨0, by omega⟩
              else ⟨1 + m * m + m + m + (j0r.1 / m * m + j0r.1 % m) * (1 + wOut) + (b.1 - 1),
                by have := mul_add_lt_mul_left (mul_add_lt_mul_left (div_lt_of_lt_mul_left j0r.2)
                     (Nat.mod_lt j0r.1 (Nat.pos_of_ne_zero hm0))) (by have := b.2; omega : b.1 - 1 < 1 + wOut)
                   dsimp only [sparseBaseOut]; omega⟩) x
          ⟨(bit.1 * (m * m) + idx.1) % (m * m) * (1 + wOut) + (bit.1 * (m * m) + idx.1) / (m * m),
            mul_add_lt_mul_left (Nat.mod_lt _ (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hm0)))
              (div_lt_of_lt_mul_left (mul_add_lt_mul_left bit.2 idx.2))⟩ = true) ↔
        ∃ j0 r : Fin m, deg1Col? = some j0 ∧ deg1Root? = some r ∧
          scEval (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) + bit.1,
              by have := mul_add_lt_mul_left (mul_add_lt_mul_left j0.2 r.2) bit.2
                 dsimp only [sparseBaseOut]; omega⟩ = true := by
      have hm2pos : 0 < m * m := Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hm0)
      constructor
      · rintro ⟨idx, hidx⟩
        have hmod_eq : (bit.1 * (m * m) + idx.1) % (m * m) = idx.1 := by
          rw [Nat.add_comm, Nat.mul_comm bit.1 (m * m), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx.2]
        have hdiv_eq : (bit.1 * (m * m) + idx.1) / (m * m) = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm bit.1 (m * m), Nat.add_mul_div_left _ _ hm2pos, Nat.div_eq_of_lt idx.2, zero_add]
        have heq_fin : (⟨(bit.1 * (m * m) + idx.1) % (m * m) * (1 + wOut) + (bit.1 * (m * m) + idx.1) / (m * m),
            mul_add_lt_mul_left (Nat.mod_lt _ hm2pos) (div_lt_of_lt_mul_left (mul_add_lt_mul_left bit.2 idx.2))⟩ :
            Fin (m * m * (1 + wOut))) = ⟨idx.1 * (1 + wOut) + bit.1, mul_add_lt_mul_left idx.2 bit.2⟩ :=
          Fin.ext (by simp only [hmod_eq, hdiv_eq])
        rw [heq_fin, scEval_scArray_w (by omega : 0 < 1 + wOut), scEval_scPipe, scEval_mask, Bool.and_eq_true] at hidx
        simp only [↓reduceDIte, show ¬ (1 + bit.1 = 0) by omega, Nat.add_sub_cancel_left,
          scEval_scShare, show (0 : ℕ) < 1 by decide,
          show ¬ (1 + m * m + m + m + (idx.1 / m * m + idx.1 % m) * (1 + wOut) + bit.1 < 1) by omega] at hidx
        rw [scEval_scPipe, scEval_and1, Bool.and_eq_true] at hidx
        simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, scEval_scShare,
          div_lt_of_lt_mul_left idx.2, ↓reduceDIte, show ¬ (m + idx.1 % m < m) by omega,
          Nat.add_sub_cancel_left] at hidx
        let j0 : Fin m := ⟨idx.1 / m, div_lt_of_lt_mul_left idx.2⟩
        let r : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
        have h1 := hidx.1.1; rw [hdc j0, decide_eq_true_eq] at h1
        have h2 := hidx.1.2; rw [hdr r, decide_eq_true_eq] at h2
        refine ⟨j0, r, h1, h2, ?_⟩
        convert hidx.2 using 2; ext; dsimp only [j0, r]; omega
      · rintro ⟨j0, r, h1, h2, hval⟩
        let idx : Fin (m * m) := ⟨j0.1 * m + r.1, mul_add_lt_mul_left j0.2 r.2⟩
        refine ⟨idx, ?_⟩
        have hmod_eq : (bit.1 * (m * m) + idx.1) % (m * m) = idx.1 := by
          rw [Nat.add_comm, Nat.mul_comm bit.1 (m * m), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt idx.2]
        have hdiv_eq : (bit.1 * (m * m) + idx.1) / (m * m) = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm bit.1 (m * m), Nat.add_mul_div_left _ _ hm2pos, Nat.div_eq_of_lt idx.2, zero_add]
        have heq_fin : (⟨(bit.1 * (m * m) + idx.1) % (m * m) * (1 + wOut) + (bit.1 * (m * m) + idx.1) / (m * m),
            mul_add_lt_mul_left (Nat.mod_lt _ hm2pos) (div_lt_of_lt_mul_left (mul_add_lt_mul_left bit.2 idx.2))⟩ :
            Fin (m * m * (1 + wOut))) = ⟨idx.1 * (1 + wOut) + bit.1, mul_add_lt_mul_left idx.2 bit.2⟩ :=
          Fin.ext (by simp only [hmod_eq, hdiv_eq])
        rw [heq_fin, scEval_scArray_w (by omega : 0 < 1 + wOut), scEval_scPipe, scEval_mask, Bool.and_eq_true]
        simp only [↓reduceDIte, show ¬ (1 + bit.1 = 0) by omega, Nat.add_sub_cancel_left,
          scEval_scShare, show (0 : ℕ) < 1 by decide,
          show ¬ (1 + m * m + m + m + (idx.1 / m * m + idx.1 % m) * (1 + wOut) + bit.1 < 1) by omega]
        rw [scEval_scPipe, scEval_and1, Bool.and_eq_true]
        simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, scEval_scShare,
          div_lt_of_lt_mul_left idx.2, ↓reduceDIte, show ¬ (m + idx.1 % m < m) by omega,
          Nat.add_sub_cancel_left]
        have hdiv_idx : idx.1 / m = j0.1 := by
          dsimp only [idx]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
            Nat.div_eq_of_lt r.2, zero_add]
        have hmod_idx : idx.1 % m = r.1 := by
          dsimp only [idx]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hj0' : (⟨idx.1 / m, div_lt_of_lt_mul_left idx.2⟩ : Fin m) = j0 := Fin.ext hdiv_idx
          rw [hj0', hdc j0, decide_eq_true_eq]; exact h1
        · have hr' : (⟨idx.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩ : Fin m) = r := Fin.ext hmod_idx
          rw [hr', hdr r, decide_eq_true_eq]; exact h2
        · convert hval using 2; ext; dsimp only; rw [hdiv_idx, hmod_idx]; omega
    dsimp only
    refine (and_congr_right fun _ => hex).trans ?_
    constructor
    · exact And.right
    · rintro ⟨j0, r, h1, h2, hval⟩
      exact ⟨by rw [h2]; rfl, j0, r, h1, h2, hval⟩
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [hbit ⟨0, by omega⟩]
    dsimp only [rw?, sparseRootInfo]
    change _ ↔ (match deg1Col? with | none => (fb, none) | some j0 => match (List.finRange m).find? (fun i => isRow i && decide (T i j0 ≠ 0)) with | none => (fb, none) | some r => (r, suppliedWitness colRep rowRep inC j0 r)).2.isSome = true
    cases hc : deg1Col? with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, iff_false]
      rintro ⟨j0, _, h1, _, _⟩; exact absurd h1 (by simp)
    | some j0 =>
      dsimp only
      cases hr : (List.finRange m).find? (fun i => isRow i && decide (T i j0 ≠ 0)) with
      | none =>
        have hr' : deg1Root? = none := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
        dsimp only
        simp only [hr', Option.isSome_none, Bool.false_eq_true, iff_false]
        rintro ⟨_, r, _, h2, _⟩; exact absurd h2 (by simp)
      | some r =>
        have hr' : deg1Root? = some r := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
        dsimp only
        simp only [hr', Option.some.injEq]
        constructor
        · rintro ⟨a, b, ha, hb, hval⟩
          subst ha; subst hb
          have hlt0 : m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) < sparseBaseOut m wOut := by
            have := mul_add_lt_mul_left (mul_add_lt_mul_left j0.2 r.2) (by omega : 0 < 1 + wOut)
            dsimp only [sparseBaseOut]; omega
          have h0 : (⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) + 0, by omega⟩ : Fin (sparseBaseOut m wOut)) =
              ⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut), hlt0⟩ := Fin.ext (Nat.add_zero _)
          rw [h0, hbi.2.2.2.1 j0 r] at hval; exact hval
        · intro hval
          refine ⟨j0, r, rfl, rfl, ?_⟩
          have hlt0 : m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) < sparseBaseOut m wOut := by
            have := mul_add_lt_mul_left (mul_add_lt_mul_left j0.2 r.2) (by omega : 0 < 1 + wOut)
            dsimp only [sparseBaseOut]; omega
          have h0 : (⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) + 0, by omega⟩ : Fin (sparseBaseOut m wOut)) =
              ⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut), hlt0⟩ := Fin.ext (Nat.add_zero _)
          rw [h0, hbi.2.2.2.1 j0 r]; exact hval
  · dsimp only [rw?, sparseRootInfo]
    change _ = (match deg1Col? with | none => (fb, none) | some j0 => match (List.finRange m).find? (fun i => isRow i && decide (T i j0 ≠ 0)) with | none => (fb, none) | some r => (r, suppliedWitness colRep rowRep inC j0 r)).2.elim 0 Fin.val
    cases hc : deg1Col? with
    | none =>
      have hzero : (fun b : Fin wOut => scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨1 + b.1, by omega⟩) =
          fun _ => false := by
        funext b; apply Bool.eq_false_iff.mpr; intro ht
        obtain ⟨j0, _, h1, _, _⟩ := (hbit ⟨1 + b.1, by omega⟩).mp ht
        rw [hc] at h1; exact absurd h1 (by simp)
      rw [hzero]; simp [bitsToNat]
    | some j0 =>
      dsimp only
      cases hr : (List.finRange m).find? (fun i => isRow i && decide (T i j0 ≠ 0)) with
      | none =>
        have hr' : deg1Root? = none := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
        have hzero : (fun b : Fin wOut => scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨1 + b.1, by omega⟩) =
            fun _ => false := by
          funext b; apply Bool.eq_false_iff.mpr; intro ht
          obtain ⟨_, r, _, h2, _⟩ := (hbit ⟨1 + b.1, by omega⟩).mp ht
          rw [hr'] at h2; exact absurd h2 (by simp)
        dsimp only
        rw [hzero]; simp [bitsToNat]
      | some r =>
        have hr' : deg1Root? = some r := by dsimp only [deg1Root?]; rw [hc]; dsimp only; rw [hr]
        have heq : (fun b : Fin wOut => scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨1 + b.1, by omega⟩) =
            fun b : Fin wOut => scEval (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) x
              ⟨m * m + m + m + (j0.1 * m + r.1) * (1 + wOut) + (1 + b.1),
                by have := mul_add_lt_mul_left (mul_add_lt_mul_left j0.2 r.2) (by omega : 1 + b.1 < 1 + wOut)
                   dsimp only [sparseBaseOut]; omega⟩ := by
          funext b; apply Bool.eq_iff_iff.mpr
          rw [hbit ⟨1 + b.1, by omega⟩, hc, hr']
          simp only [Option.some.injEq]
          exact ⟨fun ⟨_, _, h1, h2, hv⟩ => by subst h1; subst h2; exact hv,
            fun hv => ⟨j0, r, rfl, rfl, hv⟩⟩
        dsimp only
        rw [heq]; exact hbi.2.2.2.2 j0 r

private lemma sparseNonRootSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y : Fin m) :
    scEval (sparseNonRootSC m wT wOut hm0 hwT0 hwOut0) x y =
      (isRow y && decide (y ≠ (sparseRootInfo T colRep rowRep isCol isRow inC fb).1)) := by
  dsimp only [sparseNonRootSC]
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_and1]
  simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
  rw [hs.hisRow y, scEval_scPipeDirect, scEval_not1, scEval_scPipe, scEval_scWire]
  have hy_eq : (⟨y.1, by omega⟩ : Fin m) = y := Fin.ext rfl
  rw [hy_eq, sparseRootOneHotSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y]
  by_cases h : y = (sparseRootInfo T colRep rowRep isCol isRow inC fb).1 <;> simp [h]

private lemma sparseTreeInfoSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) :
    let kerDeg (j : Fin m) : ℕ :=
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let rInfo := sparseRootInfo T colRep rowRep isCol isRow inC fb
    let r := rInfo.1
    let rw? := rInfo.2
    let baseOut := sparseBaseOut m wOut
    let offAdj := baseOut
    let offRW := baseOut + m * m
    let offSpt := offRW + (1 + wOut)
    let offNR := offSpt + m * sptW m
    let offNumNR := offNR + m
    let ts := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
    (∀ i j : Fin m,
      scEval ts x ⟨i.1 * m + j.1, by have := mul_add_lt_mul_left i.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ =
        decide (T i j ≠ 0)) ∧
    (∀ j : Fin m,
      scEval ts x ⟨m * m + m + j.1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ =
        decide (kerDeg j = 2)) ∧
    (∀ j y : Fin m,
      scEval ts x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut),
        by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
           dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ =
        (suppliedWitness colRep rowRep inC j y).isSome) ∧
    (∀ j y : Fin m,
      bitsToNat (fun b : Fin wOut =>
        scEval ts x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) =
        (suppliedWitness colRep rowRep inC j y).elim 0 Fin.val) ∧
    (∀ a b : Fin m,
      scEval ts x ⟨offAdj + a.1 * m + b.1,
        by have := mul_add_lt_mul_left a.2 b.2; dsimp only [offAdj, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩ =
        adj a b) ∧
    (scEval ts x ⟨offRW, by dsimp only [offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩ = rw?.isSome) ∧
    (bitsToNat (fun b : Fin wOut =>
      scEval ts x ⟨offRW + (1 + b.1),
        by dsimp only [offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) = rw?.elim 0 Fin.val) ∧
    (∀ y : Fin m,
      bitsToNat (fun b : Fin (sptW m) =>
        scEval ts x ⟨offSpt + y.1 * sptW m + b.1,
          by have := mul_add_lt_mul_left y.2 b.2
             dsimp only [offSpt, offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) =
        rowDist adj r y) ∧
    (∀ y : Fin m,
      scEval ts x ⟨offNR + y.1,
        by dsimp only [offNR, offSpt, offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩ =
        (isRow y && decide (y ≠ r))) ∧
    (bitsToNat (fun b : Fin wOut =>
      scEval ts x ⟨offNumNR + b.1,
        by dsimp only [offNumNR, offNR, offSpt, offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) =
      ((List.finRange m).filter fun y => isRow y && decide (y ≠ r)).length) := by
  intro kerDeg adj rInfo r rw? baseOut offAdj offRW offSpt offNR offNumNR ts
  have hbi := sparseBaseInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hadj := sparseAdjSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs
  have hroot := sparseRootOneHotSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hrw := sparseRootWitSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb
  have hnr := sparseNonRootSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hts_bi : ∀ (idx : Fin baseOut),
      scEval ts x ⟨idx.1, by have := idx.2; dsimp only [baseOut, sparseTreeOut, sparseBaseOut] at *; omega⟩ =
        scEval (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) x idx := by
    intro idx
    have hi : idx.1 < sparseBaseOut m wOut := idx.2
    dsimp only [ts, sparseTreeInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact (hts_bi ⟨i.1 * m + j.1, by have := mul_add_lt_mul_left i.2 j.2; dsimp only [baseOut, sparseBaseOut]; omega⟩).trans (hbi.1 i j)
  · intro j
    exact (hts_bi ⟨m * m + m + j.1, by dsimp only [baseOut, sparseBaseOut]; omega⟩).trans (hbi.2.2.1 j)
  · intro j y
    exact (hts_bi ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut),
      by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
         dsimp only [baseOut, sparseBaseOut]; omega⟩).trans (hbi.2.2.2.1 j y)
  · intro j y
    have heq : (fun b : Fin wOut =>
        scEval ts x ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) =
        fun b : Fin wOut => scEval (sparseBaseInfoSC m wT wOut hm0 hwT0 hwOut0) x
          ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
            by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
               dsimp only [sparseBaseOut]; omega⟩ := by
      funext b
      exact hts_bi ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
        by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
           dsimp only [baseOut, sparseBaseOut]; omega⟩
    rw [heq]; exact hbi.2.2.2.2 j y
  · intro a b
    have hab := mul_add_lt_mul_left a.2 b.2
    dsimp only [ts, sparseTreeInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by dsimp only [offAdj, baseOut]; omega),
      scEval_scShare_left _ _ _ _ (by dsimp only [offAdj, baseOut]; omega),
      scEval_scShare_left _ _ _ _ (by dsimp only [offAdj, baseOut]; omega),
      scEval_scShare_left _ _ _ _ (by dsimp only [offAdj, baseOut]; omega),
      scEval_scShare_right _ _ _ _ (by dsimp only [offAdj, baseOut]; omega)]
    have hsub : (⟨offAdj + a.1 * m + b.1 - sparseBaseOut m wOut, by dsimp only [offAdj, baseOut]; omega⟩ : Fin (m * m)) =
        ⟨a.1 * m + b.1, hab⟩ := Fin.ext (by dsimp only [offAdj, baseOut]; omega)
    rw [hsub]; exact hadj a b
  · dsimp only [ts, sparseTreeInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
      scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
      scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
      scEval_scShare_right _ _ _ _ (by dsimp only [offRW, baseOut]; omega)]
    have hsub : (⟨offRW - (sparseBaseOut m wOut + m * m), by dsimp only [offRW, baseOut]; omega⟩ : Fin (1 + wOut)) =
        ⟨0, by omega⟩ := Fin.ext (by dsimp only [offRW, baseOut]; omega)
    rw [hsub]; exact hrw.1
  · have heq : (fun b : Fin wOut => scEval ts x ⟨offRW + (1 + b.1),
        by dsimp only [offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) =
        fun b : Fin wOut => scEval (sparseRootWitSC m wT wOut hm0 hwT0 hwOut0) x ⟨1 + b.1, by omega⟩ := by
      funext b
      dsimp only [ts, sparseTreeInfoSC]
      rw [scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
        scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
        scEval_scShare_left _ _ _ _ (by dsimp only [offRW, baseOut]; omega),
        scEval_scShare_right _ _ _ _ (by dsimp only [offRW, baseOut]; omega)]
      congr 1; ext; dsimp only [offRW, baseOut]; omega
    rw [heq]; exact hrw.2
  · intro y
    have heq : (fun b : Fin (sptW m) =>
        scEval ts x ⟨offSpt + y.1 * sptW m + b.1,
          by have := mul_add_lt_mul_left y.2 b.2
             dsimp only [offSpt, offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) =
        fun b : Fin (sptW m) => scEval (sparseDistSC m)
          (fun i => scEval (scShare (sparseAdjSC m wT wOut hm0 hwT0 hwOut0)
            (sparseRootOneHotSC m wT wOut hm0 hwT0 hwOut0)) x i)
          ⟨y.1 * sptW m + b.1, mul_add_lt_mul_left y.2 b.2⟩ := by
      funext b
      have hb := mul_add_lt_mul_left y.2 b.2
      dsimp only [ts, sparseTreeInfoSC]
      rw [scEval_scShare_left _ _ _ _ (by dsimp only [offSpt, offRW, baseOut]; omega),
        scEval_scShare_left _ _ _ _ (by dsimp only [offSpt, offRW, baseOut]; omega),
        scEval_scShare_right _ _ _ _ (by dsimp only [offSpt, offRW, baseOut]; omega),
        scEval_scPipeDirect]
      congr 1; ext; dsimp only [offSpt, offRW, baseOut]; omega
    rw [heq]
    refine sparseDistSC_eval m adj r _ (fun a b => ?_) (fun k => ?_) y
    · rw [scEval_scShare_left _ _ _ _ (mul_add_lt_mul_left a.2 b.2)]; exact hadj a b
    · rw [scEval_scShare_right _ _ _ _ (by omega)]
      have hsub : (⟨m * m + k.1 - m * m, by omega⟩ : Fin m) = k := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub]; exact hroot k
  · intro y
    dsimp only [ts, sparseTreeInfoSC]
    rw [scEval_scShare_left _ _ _ _ (by dsimp only [offNR, offSpt, offRW, baseOut]; omega),
      scEval_scShare_right _ _ _ _ (by dsimp only [offNR, offSpt, offRW, baseOut]; omega)]
    have hsub : (⟨offNR + y.1 - (sparseBaseOut m wOut + m * m + (1 + wOut) + m * sptW m),
        by dsimp only [offNR, offSpt, offRW, baseOut]; omega⟩ : Fin m) = y :=
      Fin.ext (by dsimp only [offNR, offSpt, offRW, baseOut]; omega)
    rw [hsub]; exact hnr y
  · have heq : (fun b : Fin wOut => scEval ts x ⟨offNumNR + b.1,
        by dsimp only [offNumNR, offNR, offSpt, offRW, baseOut, sparseTreeOut, sparseBaseOut]; omega⟩) =
        fun b : Fin wOut => scEval (scOf (popcountCircuit m wOut)
          (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut))
          (fun y => scEval (sparseNonRootSC m wT wOut hm0 hwT0 hwOut0) x y) b := by
      funext b
      dsimp only [ts, sparseTreeInfoSC]
      rw [scEval_scShare_right _ _ _ _ (by dsimp only [offNumNR, offNR, offSpt, offRW, baseOut]; omega),
        scEval_scPipeDirect]
      congr 1; ext; dsimp only [offNumNR, offNR, offSpt, offRW, baseOut]; omega
    rw [heq, scEval_popcount m wOut _ hwOut, filter_finRange_length_eq_sum]
    refine Finset.sum_congr rfl fun y _ => by rw [hnr y]

private def sparseTreeInfoCircuit (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : BoolCircuit :=
  (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0).c

@[simp] private lemma sparseTreeInfoCircuit_numInputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseTreeInfoCircuit m wT wOut hm0 hwT0 hwOut0).numInputs = sparseNi m wT :=
  (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0).hIn

@[simp] private lemma sparseTreeInfoCircuit_numOutputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseTreeInfoCircuit m wT wOut hm0 hwT0 hwOut0).numOutputs = sparseTreeOut m wOut :=
  (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0).hOut

/-! ### Stage 3: `sparseStepLettersSC`, `sparseRankInCSC`, and `sparseSideWordSC` -/

def sparseValidPSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (y : Fin m) : SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let offIsRow := m + m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offAdj := baseOut
  let offSpt := baseOut + m * m + supStride
  let sptOut := m * wDist
  let tsOut := offSpt + sptOut + m + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let oneZero := scConst ni 1 (fun _ => false)
  let plusOneL := scCastOut (two_mul wDist).symm
    (scPar (scWire wDist wDist id) (scConst 0 wDist (fun b => decide (b.1 = 0))))
  let claSC := scOf (claAddCircuit wDist)
    (claAddCircuit_numInputs wDist) (claAddCircuit_numOutputs wDist)
  let plusOneOp := scPipeDirect plusOneL claSC
  let eqWD1SC := scOf (eqBitsCircuit (wDist + 1))
    (eqBitsCircuit_numInputs (wDist + 1)) (eqBitsCircuit_numOutputs (wDist + 1))
  let and3SC := scOf (balancedBoolTreeCircuit 3 false)
    (balancedBoolTreeCircuit_numInputs 3 false) (balancedBoolTreeCircuit_numOutputs 3 false)
  scCastOut (mul_one m) (scArray ni 1 m fun p =>
    let adjPY := scPipe ts (scWire 1 1 id) fun _ =>
      have hProd := mul_add_lt_mul_left p.2 y.2
      ⟨offAdj + p.1 * m + y.1, by dsimp only [tsOut, offSpt, sptOut, offAdj, baseOut, supStride]; omega⟩
    let distP1 := scPipe ts plusOneOp fun k =>
      have hk : k.1 < wDist := k.2
      have hProd := mul_add_lt_mul_left p.2 hk
      ⟨offSpt + p.1 * wDist + k.1, by dsimp only [tsOut, offSpt, sptOut]; omega⟩
    let eqDIn := scShare (scShare oneZero distP1) ts
    let eqD := scPipe eqDIn eqWD1SC fun k =>
      if hk : k.1 < wDist + 1 then ⟨1 + k.1, by omega⟩
      else
        let bit := k.1 - (wDist + 1)
        if hbw : bit < wDist then
          have hProd := mul_add_lt_mul_left y.2 hbw
          ⟨1 + (wDist + 1) + offSpt + y.1 * wDist + bit,
            by dsimp only [tsOut, offSpt, sptOut]; omega⟩
        else ⟨0, by omega⟩
    let bothAE := scShare adjPY eqD
    scCompose bothAE and3SC fun b =>
      if b.1 = 0 then Sum.inl ⟨offIsRow + p.1, by dsimp only [offIsRow, ni, sparseNi]; omega⟩
      else if b.1 = 1 then Sum.inr ⟨0, by omega⟩
      else Sum.inr ⟨1, by omega⟩)

def sparseFirstPSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (y : Fin m) : SC (sparseNi m wT) m :=
  scPipeDirect (sparseValidPSC m wT wOut hm0 hwT0 hwOut0 y)
    (scOf (priorityFirstCircuit m) (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m))

def sparsePJMaskSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (y : Fin m) : SC (sparseNi m wT) (m * m) :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let offIsCol := m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offSpt := baseOut + m * m + supStride
  let sptOut := m * wDist
  let tsOut := offSpt + sptOut + m + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let firstP := sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y
  let and7SC := scOf (balancedBoolTreeCircuit 7 false)
    (balancedBoolTreeCircuit_numInputs 7 false) (balancedBoolTreeCircuit_numOutputs 7 false)
  scCastOut (mul_one (m * m)) (scArray ni 1 (m * m) fun pj =>
    let p := pj.1 / m
    let j := pj.1 % m
    have hp : p < m := div_lt_of_lt_mul_left pj.2
    have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    let pftIn := scShare firstP ts
    scCompose pftIn and7SC fun b =>
      if b.1 = 0 then Sum.inr ⟨p, by dsimp only [tsOut, offSpt, sptOut, baseOut, supStride]; omega⟩
      else if b.1 = 1 then
        Sum.inl ⟨offIsCol + j, by dsimp only [offIsCol, ni, sparseNi]; omega⟩
      else if b.1 = 2 then
        Sum.inr ⟨m + m * m + m + j, by dsimp only [tsOut, offSpt, sptOut, baseOut, supStride]; omega⟩
      else if b.1 = 3 then
        have hProd := mul_add_lt_mul_left hp hj
        Sum.inr ⟨m + (p * m + j), by dsimp only [tsOut, offSpt, sptOut, baseOut, supStride]; omega⟩
      else if b.1 = 4 then
        have hProd := mul_add_lt_mul_left y.2 hj
        Sum.inr ⟨m + (y.1 * m + j), by dsimp only [tsOut, offSpt, sptOut, baseOut, supStride]; omega⟩
      else if b.1 = 5 then
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj y.2)
          (by dsimp only [supStride]; omega : 0 < supStride)
        Sum.inr ⟨m + m * m + m + m + (j * m + y.1) * supStride,
          by dsimp only [tsOut, offSpt, sptOut, baseOut]; omega⟩
      else Sum.inr ⟨p, by dsimp only [tsOut, offSpt, sptOut, baseOut, supStride]; omega⟩)

def sparseStepLetterYSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (y : Fin m) : SC (sparseNi m wT) wOut :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offSpt := baseOut + m * m + supStride
  let sptOut := m * wDist
  let tsOut := offSpt + sptOut + m + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let firstP := sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y
  let pjMask := sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y
  let orMSC := scOf (balancedBoolTreeCircuit m true)
    (balancedBoolTreeCircuit_numInputs m true) (balancedBoolTreeCircuit_numOutputs m true)
  let prioMMSC := scOf (priorityFirstCircuit (m * m))
    (priorityFirstCircuit_numInputs (m * m)) (priorityFirstCircuit_numOutputs (m * m))
  let orMMSC := scOf (balancedBoolTreeCircuit (m * m) true)
    (balancedBoolTreeCircuit_numInputs (m * m) true) (balancedBoolTreeCircuit_numOutputs (m * m) true)
  let selOHSC := scOf (selectOneHotCircuit (m * m) wOut)
    (selectOneHotCircuit_numInputs (m * m) wOut) (selectOneHotCircuit_numOutputs (m * m) wOut)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let muxWOutSC := scOf (muxCircuit wOut)
    (muxCircuit_numInputs wOut) (muxCircuit_numOutputs wOut)
  let yConst := scConst ni wOut (fun b => decide ((y.1 / 2 ^ b.1) % 2 = 1))
  let hasP := scPipeDirect firstP orMSC
  let pickedPJ := scPipeDirect pjMask prioMMSC
  let hasPJ := scPipeDirect pickedPJ orMMSC
  let witSel := scPipe (scShare pickedPJ ts) selOHSC fun b =>
    if hb : b.1 < m * m then ⟨b.1, by omega⟩
    else
      let rest := b.1 - m * m
      let pj := rest / wOut
      let bit := rest % wOut
      let j := pj % m
      have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
      have hbit : bit < wOut := Nat.mod_lt _ (Nat.pos_of_ne_zero hwOut0)
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj y.2) (by omega : 1 + bit < supStride)
      ⟨m * m + m * m + m + m + (j * m + y.1) * supStride + 1 + bit,
        by dsimp only [tsOut, offSpt, sptOut, baseOut]; omega⟩
  let validOut := scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare hasP hasPJ)) and1SC
  let muxIn := scCastOut (by ring : 1 + (wOut + wOut) = 1 + 2 * wOut)
    (scShare validOut (scShare witSel yConst))
  scPipeDirect muxIn muxWOutSC

def sparseStepLettersSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : SC (sparseNi m wT) (m * wOut) :=
  scArray (sparseNi m wT) wOut m (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0)

private lemma sparseValidPSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseValidPSC m wT wOut hm0 hwT0 hwOut0 y).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  obtain ⟨pc, hpc⟩ := claAddCircuit_correct_and_uniform.2.2.1
  let B : Polynomial ℕ := Polynomial.C 3 * pt + pc + Polynomial.C 30 * Polynomial.X + Polynomial.C 120
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  have hts := hpt m wT wOut hm0 hwT0 hwOut0
  have hsw : sptW m ≤ m + 2 := sptW_le_add2 m
  have hcla : (claAddCircuit (sptW m)).size ≤ pc.eval (m + wT + wOut) :=
    le_trans (hpc (sptW m)) (nat_poly_eval_mono pc (by omega : sptW m ≤ m + wT + wOut))
  have h3 := balancedBoolTreeCircuit_size 3 false
  have heq := eqBitsCircuit_size (sptW m + 1)
  dsimp only [sparseValidPSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (sparseNi m wT) 1 m _ (B.eval (m + wT + wOut)) fun p => by
    simp only [scCompose_size, scShare_size, scPipe_size, scPipeDirect_size, scCastOut_size,
      scPar_size, scWire_size, scConst_size, scOf]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma sparseValidPSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseValidPSC m wT wOut hm0 hwT0 hwOut0 y).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  obtain ⟨cc, hcc⟩ := claAddCircuit_correct_and_uniform.2.2.2
  refine ⟨ct + cc + 35, fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hsw : sptW m ≤ m + 2 := sptW_le_add2 m
  have hlogSW : Nat.log 2 (sptW m + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogSW2 : Nat.log 2 (sptW m + 1 + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hts := hct m wT wOut hm0 hwT0 hwOut0
  have hcla := hcc (sptW m)
  have heq := eqBitsCircuit_circuitDepth (sptW m + 1)
  have h3 := balancedBoolTreeCircuit_circuitDepth 3 false
  have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
  dsimp only [sparseValidPSC]
  rw [scCastOut_depth]
  refine scArray_depth_le _ _ _ _ _ fun p => ?_
  have hplus1_d : (scPipeDirect (scCastOut (two_mul (sptW m)).symm
      (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
      (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m))
        (claAddCircuit_numOutputs (sptW m)))).c.circuitDepth ≤
      (cc + 4) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    have hp := scPar_depth (scWire (sptW m) (sptW m) id)
      (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))
    rw [scWire_depth, scConst_depth, max_self] at hp
    simp only [scOf]
    nlinarith
  have hadj_d : (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) (scWire 1 1 id) fun _ =>
      ⟨m * m + m + m + m * m * (1 + wOut) + p.1 * m + y.1,
        by have := mul_add_lt_mul_left p.2 y.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩).c.circuitDepth ≤
      (ct + 2) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; nlinarith
  have hdistP1_d : (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
      (scPipeDirect (scCastOut (two_mul (sptW m)).symm
        (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
        (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m))
          (claAddCircuit_numOutputs (sptW m))))
      fun k => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + k.1,
        by have := mul_add_lt_mul_left p.2 (by have := k.2; omega : k.1 < sptW m)
           dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩).c.circuitDepth ≤
      (ct + cc + 6) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    refine le_trans (scPipe_depth _ _ _) ?_; nlinarith
  have heqD_d : ∀ w, (scPipe (scShare (scShare (scConst (sparseNi m wT) 1 fun _ => false)
        (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
          (scPipeDirect (scCastOut (two_mul (sptW m)).symm
            (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
            (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m))
              (claAddCircuit_numOutputs (sptW m))))
          fun k => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + k.1,
            by have := mul_add_lt_mul_left p.2 (by have := k.2; omega : k.1 < sptW m)
               dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩))
        (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
      (scOf (eqBitsCircuit (sptW m + 1)) (eqBitsCircuit_numInputs (sptW m + 1))
        (eqBitsCircuit_numOutputs (sptW m + 1))) w).c.circuitDepth ≤
      (ct + cc + 20) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    intro w
    refine le_trans (scPipe_depth _ _ _) ?_
    have hsh1 : (scShare (scConst (sparseNi m wT) 1 fun _ => false) _).c.circuitDepth ≤
        (ct + cc + 6) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
      le_trans (scShare_depth _ _) (max_le (by rw [scConst_depth]; exact Nat.zero_le _) hdistP1_d)
    have hsh2 : (scShare (scShare (scConst (sparseNi m wT) 1 fun _ => false) _)
        (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)).c.circuitDepth ≤
        (ct + cc + 6) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
      le_trans (scShare_depth _ _) (max_le hsh1 (by nlinarith))
    have hsh2' := hsh2; dsimp only [scOf] at hsh2' ⊢
    nlinarith
  refine le_trans (scCompose_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le (by nlinarith) (heqD_d _))) 1) _) ?_
  simp only [scOf]
  nlinarith

private lemma sparseValidPSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y p : Fin m) :
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
    scEval (sparseValidPSC m wT wOut hm0 hwT0 hwOut0 y) x p =
      (isRow p && adj p y && decide (rowDist adj r p + 1 = rowDist adj r y)) := by
  intro adj r
  have hts := sparseTreeInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hsw_pos : 0 < sptW m := by dsimp only [sptW]; omega
  apply Bool.eq_iff_iff.mpr
  dsimp only [sparseValidPSC]
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_treeAnd]
  have hbits_one : bitsToNat (fun b : Fin (sptW m) => decide (b.1 = 0)) = 1 := by
    have : (fun b : Fin (sptW m) => decide (b.1 = 0)) = fun b : Fin (sptW m) => decide ((1 / 2 ^ b.1) % 2 = 1) := by
      funext b
      cases hb : b.1 with
      | zero => simp
      | succ k =>
        have h2 : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          rw [pow_succ]; omega
        simp [Nat.div_eq_of_lt (by omega : 1 < 2 ^ (k + 1))]
    rw [this]; exact bitsToNat_encode 1 (by
      have : 2 ^ 1 ≤ 2 ^ sptW m := Nat.pow_le_pow_right (by decide) (by omega)
      omega)
  have hdistP1 : bitsToNat (fun k : Fin (sptW m + 1) =>
      scEval (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
        (scPipeDirect (scCastOut (two_mul (sptW m)).symm
          (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
          (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m)) (claAddCircuit_numOutputs (sptW m))))
        fun j => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
          by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) x k) =
      rowDist adj r p + 1 := by
    simp_rw [scEval_scPipe, scEval_scPipeDirect]
    rw [scEval_claAdd]
    have hL : bitsToNat (fun i : Fin (sptW m) =>
        scEval (scCastOut (two_mul (sptW m)).symm
          (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
          (fun j => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
              by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
                 dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩)
          ⟨i.1, by omega⟩) = rowDist adj r p := by
      have heq : (fun i : Fin (sptW m) =>
          scEval (scCastOut (two_mul (sptW m)).symm
            (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
            (fun j => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
              ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
                by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
                   dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩)
            ⟨i.1, by omega⟩) =
          fun i : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + i.1,
              by have := mul_add_lt_mul_left p.2 i.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
        funext i
        rw [scEval_scCastOut, scEval_scPar, dif_pos i.2, scEval_scWire]
        rfl
      rw [heq]; exact hts.2.2.2.2.2.2.2.1 p
    have hR : bitsToNat (fun i : Fin (sptW m) =>
        scEval (scCastOut (two_mul (sptW m)).symm
          (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
          (fun j => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
              by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
                 dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩)
          ⟨sptW m + i.1, by omega⟩) = 1 := by
      have heq : (fun i : Fin (sptW m) =>
          scEval (scCastOut (two_mul (sptW m)).symm
            (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
            (fun j => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
              ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
                by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
                   dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩)
            ⟨sptW m + i.1, by omega⟩) = fun i : Fin (sptW m) => decide (i.1 = 0) := by
        funext i
        rw [scEval_scCastOut, scEval_scPar, dif_neg (by dsimp only; omega), scEval_scConst]
        simp
      rw [heq]; exact hbits_one
    rw [hL, hR]
  have heqD : scEval (scPipe (scShare (scShare (scConst (sparseNi m wT) 1 fun _ => false)
      (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
        (scPipeDirect (scCastOut (two_mul (sptW m)).symm
          (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
          (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m)) (claAddCircuit_numOutputs (sptW m))))
        fun j => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
          by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩))
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
      (scOf (eqBitsCircuit (sptW m + 1)) (eqBitsCircuit_numInputs (sptW m + 1)) (eqBitsCircuit_numOutputs (sptW m + 1)))
      fun k => if hk : k.1 < sptW m + 1 then ⟨1 + k.1, by omega⟩
        else if hbw : k.1 - (sptW m + 1) < sptW m then
          ⟨1 + (sptW m + 1) + (m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut)) +
            y.1 * sptW m + (k.1 - (sptW m + 1)),
            by have := mul_add_lt_mul_left y.2 hbw; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else ⟨0, by omega⟩) x ⟨0, by decide⟩ = true ↔ rowDist adj r p + 1 = rowDist adj r y := by
    rw [scEval_scPipe, scEval_eqBits_nat]
    have hL : bitsToNat (fun k : Fin (sptW m + 1) =>
        scEval (scShare (scShare (scConst (sparseNi m wT) 1 fun _ => false)
          (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
            (scPipeDirect (scCastOut (two_mul (sptW m)).symm
              (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
              (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m)) (claAddCircuit_numOutputs (sptW m))))
            fun j => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
              by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
                 dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩))
          (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)) x
          (if hk : k.1 < sptW m + 1 then ⟨1 + k.1, by omega⟩
           else if hbw : k.1 - (sptW m + 1) < sptW m then
             ⟨1 + (sptW m + 1) + (m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut)) +
               y.1 * sptW m + (k.1 - (sptW m + 1)),
               by have := mul_add_lt_mul_left y.2 hbw; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
           else ⟨0, by omega⟩)) = rowDist adj r p + 1 := by
      rw [← hdistP1]
      congr 1; funext k
      rw [dif_pos k.2]
      rw [scEval_scShare_left _ _ _ _ (by have := k.2; omega)]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      congr 1; ext; dsimp only; omega
    let shY := scShare (scShare (scConst (sparseNi m wT) 1 fun _ => false)
      (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
        (scPipeDirect (scCastOut (two_mul (sptW m)).symm
          (scPar (scWire (sptW m) (sptW m) id) (scConst 0 (sptW m) (fun b => decide (b.1 = 0)))))
          (scOf (claAddCircuit (sptW m)) (claAddCircuit_numInputs (sptW m)) (claAddCircuit_numOutputs (sptW m))))
        fun j => ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + p.1 * sptW m + j.1,
          by have := mul_add_lt_mul_left p.2 (by have := j.2; omega : j.1 < sptW m)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩))
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
    let wY : Fin (2 * (sptW m + 1)) → Fin (1 + (sptW m + 1) + sparseTreeOut m wOut) := fun k =>
      if hk : k.1 < sptW m + 1 then ⟨1 + k.1, by omega⟩
      else if hbw : k.1 - (sptW m + 1) < sptW m then
        ⟨1 + (sptW m + 1) + (m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut)) +
          y.1 * sptW m + (k.1 - (sptW m + 1)),
          by have := mul_add_lt_mul_left y.2 hbw; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
      else ⟨0, by omega⟩
    have hR : bitsToNat (fun k : Fin (sptW m + 1) => scEval shY x (wY ⟨sptW m + 1 + k.1, by omega⟩)) =
        rowDist adj r y := by
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have hlast : scEval shY x (wY ⟨sptW m + 1 + (Fin.last (sptW m)).1, by omega⟩) = false := by
        dsimp only [wY]
        rw [dif_neg (by simp), dif_neg (by simp)]
        dsimp only [shY]
        rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by decide), scEval_scConst]
      dsimp only
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [← hts.2.2.2.2.2.2.2.1 y]
      unfold bitsToNat
      refine Finset.sum_congr rfl fun k _ => ?_
      have hbi : scEval shY x (wY ⟨sptW m + 1 + k.castSucc.1, by omega⟩) =
          scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨sparseBaseOut m wOut + m * m + (1 + wOut) + y.1 * sptW m + k.1,
              by have := mul_add_lt_mul_left y.2 k.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
        dsimp only [wY]
        have hk1 : ¬ (sptW m + 1 + k.1 < sptW m + 1) := by omega
        have hk2 : sptW m + 1 + k.1 - (sptW m + 1) < sptW m := by rw [Nat.add_sub_cancel_left]; exact k.2
        simp only [Fin.val_castSucc, hk1, ↓reduceDIte, hk2]
        dsimp only [shY]
        rw [scEval_scShare_right _ _ _ _ (by omega)]
        congr 1; ext; dsimp only [sparseBaseOut]; omega
      dsimp only; simp only [hbi]; simp only [Fin.val_castSucc]
    change (bitsToNat _ = bitsToNat (fun k : Fin (sptW m + 1) => scEval shY x (wY ⟨sptW m + 1 + k.1, by omega⟩))) ↔ _
    rw [hL, hR]
  have hadjPY : scEval (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) (scWire 1 1 id) fun _ =>
      ⟨m * m + m + m + m * m * (1 + wOut) + p.1 * m + y.1,
        by have := mul_add_lt_mul_left p.2 y.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) x ⟨0, by decide⟩ =
      adj p y := by
    rw [scEval_scPipe, scEval_scWire]
    exact hts.2.2.2.2.1 p y
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    have h0 := hall ⟨0, by decide⟩; have h1 := hall ⟨1, by decide⟩; have h2 := hall ⟨2, by decide⟩
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
      show ¬ (2 : ℕ) = 1 by decide] at h0 h1 h2
    rw [hs.hisRow p] at h0
    rw [scEval_scShare_left _ _ _ _ (by decide)] at h1
    rw [hadjPY] at h1
    rw [scEval_scShare_right _ _ _ _ (by decide)] at h2
    exact ⟨⟨h0, h1⟩, heqD.mp h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩ b
    fin_cases b
    · simpa only [↓reduceIte] using (hs.hisRow p).trans h0
    · simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]
      rw [scEval_scShare_left _ _ _ _ (by decide), hadjPY]; exact h1
    · simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      rw [scEval_scShare_right _ _ _ _ (by decide)]; exact heqD.mpr h2

private lemma sparseValidPSC_gen {k : ℕ} (m wT wOut y : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hy_lt : ∀ n p, y n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (hy : IsLogspaceComputableFn k y) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseValidPSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨y n p, hy_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseValidPSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let y1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => y n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  let wD1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => sptW (m1 n q)
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hy1 : IsLogspaceComputableFn (k + 1) y1 := isLogspaceComputableFn_weakenLast hy
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hwD1 : IsLogspaceComputableFn (k + 1) wD1 := ls_add (ls_log2 (ls_add hm1 (ls_const 2))) (ls_const 1)
  have hp1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hts1 := sparseTreeInfoSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
    (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1
  have hadjPY : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p := optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)
      (scPipe (sparseTreeInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
          (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
        (scWire 1 1 id) fun _ =>
        ⟨m1 n q * m1 n q + m1 n q + m1 n q + m1 n q * m1 n q * (1 + wOut1 n q) + p.1 * m1 n q + y1 n q,
          by have := mul_add_lt_mul_left p.2 (hy_lt n (fun a => q a.castSucc)); dsimp only [sparseTreeOut, sparseBaseOut, m1, y1] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hts1 (scWireId_gen (fun _ _ => 1) (ls_const 1)) ?_
    have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hp2 := isLogspaceComputableFn_weakenLast hp1
    have hb := ls_proj (Fin.last (k + 1))
    have hmm2 := ls_mul hm2 hm2
    have hbase := ls_add (ls_add (ls_add hmm2 hm2) hm2) (ls_mul hmm2 (ls_add (ls_const 1) hwOut2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 1) (ls_add (ls_add hbase (ls_mul hp2 hm2)) hy2) (ls_const 0))
  have hplus1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipeDirect (scCastOut (two_mul (wD1 n q)).symm
          (scPar (scWire (wD1 n q) (wD1 n q) id) (scConst 0 (wD1 n q) (fun b => decide (b.1 = 0)))))
        (scOf (claAddCircuit (wD1 n q)) (claAddCircuit_numInputs (wD1 n q)) (claAddCircuit_numOutputs (wD1 n q)))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (scCastOut_gen _ _
      (scPar_gen _ _ (scWireId_gen wD1 hwD1) (scConst_gen (fun _ _ => 0) wD1 _ (ls_const 0) hwD1 ?_)))
      (claAddCircuit_hasParamDirectGen_param wD1 hwD1)
    have hwD2 := isLogspaceComputableFn_weakenLast hwD1
    have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> simp_all)
      (ls_ifLt hb hwD2 (ls_ifEq hb (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
  have hdistP1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p := optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)
      (scPipe (sparseTreeInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
          (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
        (scPipeDirect (scCastOut (two_mul (wD1 n q)).symm
          (scPar (scWire (wD1 n q) (wD1 n q) id) (scConst 0 (wD1 n q) (fun b => decide (b.1 = 0)))))
          (scOf (claAddCircuit (wD1 n q)) (claAddCircuit_numInputs (wD1 n q)) (claAddCircuit_numOutputs (wD1 n q))))
        fun b => ⟨m1 n q * m1 n q + m1 n q + m1 n q + m1 n q * m1 n q * (1 + wOut1 n q) + m1 n q * m1 n q + (1 + wOut1 n q) +
          p.1 * wD1 n q + b.1,
          by have := mul_add_lt_mul_left p.2 (by have := b.2; omega : b.1 < wD1 n q)
             dsimp only [sparseTreeOut, sparseBaseOut, wD1, m1] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hts1 hplus1 ?_
    have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
    have hwD2 := isLogspaceComputableFn_weakenLast hwD1
    have hp2 := isLogspaceComputableFn_weakenLast hp1
    have hb := ls_proj (Fin.last (k + 1))
    have hmm2 := ls_mul hm2 hm2
    have hsup := ls_add (ls_const 1) hwOut2
    have hoff := ls_add (ls_add (ls_add (ls_add (ls_add hmm2 hm2) hm2) (ls_mul hmm2 hsup)) hmm2) hsup
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hwD2 (ls_add (ls_add hoff (ls_mul hp2 hwD2)) hb) (ls_const 0))
  have hzero1 : HasParamDirectCircuitGen (k + 1) (fun n q => (scConst (ni1 n q) 1 (fun _ => false)).c) :=
    scConst_gen ni1 (fun _ _ => 1) _ hni1 (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | contradiction) (ls_const 0))
  have heqD : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p := optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)
      (scPipe (scShare (scShare (scConst (ni1 n q) 1 (fun _ => false))
          (scPipe (sparseTreeInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
          (scPipeDirect (scCastOut (two_mul (wD1 n q)).symm
            (scPar (scWire (wD1 n q) (wD1 n q) id) (scConst 0 (wD1 n q) (fun b => decide (b.1 = 0)))))
            (scOf (claAddCircuit (wD1 n q)) (claAddCircuit_numInputs (wD1 n q)) (claAddCircuit_numOutputs (wD1 n q))))
          fun b => ⟨m1 n q * m1 n q + m1 n q + m1 n q + m1 n q * m1 n q * (1 + wOut1 n q) + m1 n q * m1 n q + (1 + wOut1 n q) +
            p.1 * wD1 n q + b.1,
            by have := mul_add_lt_mul_left p.2 (by have := b.2; omega : b.1 < wD1 n q)
               dsimp only [sparseTreeOut, sparseBaseOut, wD1, m1] at *; omega⟩))
        (sparseTreeInfoSC (m1 n q) (wT1 n q) (wOut1 n q)
          (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _))))
        (scOf (eqBitsCircuit (wD1 n q + 1)) (eqBitsCircuit_numInputs (wD1 n q + 1)) (eqBitsCircuit_numOutputs (wD1 n q + 1)))
        fun b => if hb : b.1 < wD1 n q + 1 then ⟨1 + b.1, by omega⟩
          else if hbw : b.1 - (wD1 n q + 1) < wD1 n q then
            ⟨1 + (wD1 n q + 1) + (m1 n q * m1 n q + m1 n q + m1 n q + m1 n q * m1 n q * (1 + wOut1 n q) +
              m1 n q * m1 n q + (1 + wOut1 n q)) + y1 n q * wD1 n q + (b.1 - (wD1 n q + 1)),
              by have := mul_add_lt_mul_left (hy_lt n (fun a => q a.castSucc)) hbw
                 dsimp only [sparseTreeOut, sparseBaseOut, wD1, m1, y1] at *; omega⟩
          else ⟨0, by omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hzero1 hdistP1) hts1)
      (eqBitsCircuit_hasParamDirectGen (fun n q => wD1 n q + 1) (ls_add hwD1 (ls_const 1))) ?_
    have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hwD2 := isLogspaceComputableFn_weakenLast hwD1
    have hb := ls_proj (Fin.last (k + 1))
    have hwD2p1 := ls_add hwD2 (ls_const 1)
    have hmm2 := ls_mul hm2 hm2
    have hsup := ls_add (ls_const 1) hwOut2
    have hoff := ls_add (ls_add (ls_add (ls_add (ls_add hmm2 hm2) hm2) (ls_mul hmm2 hsup)) hmm2) hsup
    have hbit := ls_sub hb hwD2p1
    have hcase2 := ls_ifLt hbit hwD2
      (ls_add (ls_add (ls_add (ls_add (ls_const 1) hwD2p1) hoff) (ls_mul hy2 hwD2)) hbit)
      (ls_const 0)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwD2p1) (ls_ifLt hb hwD2p1 (ls_add (ls_const 1) hb) hcase2) (ls_const 0))
  refine scCompose_gen _ _ _ (scShare_hasParamDirectGen _ _ hadjPY heqD)
    (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3)) ?_ ?_
  · have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 3) (ls_ifEq hb (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
  · have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hp2 := isLogspaceComputableFn_weakenLast hp1
    have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 3)
        (ls_ifEq hb (ls_const 0) (ls_add (ls_add hm2 hm2) hp2)
          (ls_ifEq hb (ls_const 1) (ls_const 0) (ls_const 1))) (ls_const 0))

private lemma sparseFirstPSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pv, hpv⟩ := sparseValidPSC_size
  refine ⟨pv + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X,
    fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  dsimp only [sparseFirstPSC]
  rw [scPipeDirect_size]
  have hv := hpv m wT wOut hm0 hwT0 hwOut0 y
  have hpr := priorityFirstCircuit_size m
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  change _ + (priorityFirstCircuit m).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseFirstPSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cv, hcv⟩ := sparseValidPSC_depth
  refine ⟨cv + 10, fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  dsimp only [sparseFirstPSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hv := hcv m wT wOut hm0 hwT0 hwOut0 y
  have hpr := priorityFirstCircuit_circuitDepth m
  refine le_trans (scPipeDirect_depth _ _) ?_
  change _ + 1 + (priorityFirstCircuit m).circuitDepth ≤ _; nlinarith

private lemma sparseFirstPSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y p : Fin m) :
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
    let par? := (List.finRange m).find? fun q => isRow q && adj q y && decide (rowDist adj r q + 1 = rowDist adj r y)
    scEval (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y) x p = decide (par? = some p) := by
  intro adj r par?
  apply Bool.eq_iff_iff.mpr
  dsimp only [sparseFirstPSC]
  rw [scEval_scPipeDirect, scEval_prio, decide_eq_true_eq, find?_finRange_eq_some_iff]
  simp_rw [sparseValidPSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y]
  rfl

private lemma sparseFirstPSC_gen {k : ℕ} (m wT wOut y : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hy_lt : ∀ n p, y n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (hy : IsLogspaceComputableFn k y) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseFirstPSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨y n p, hy_lt n p⟩).c) := by
  dsimp only [sparseFirstPSC]
  exact scPipeDirect_hasParamDirectGen _ _
    (sparseValidPSC_gen m wT wOut y hm_pos hwT_pos hwOut_pos hy_lt hm hwT hwOut hy)
    (priorityFirstCircuit_hasParamDirectGen m hm)

private lemma sparsePJMaskSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pf, hpf⟩ := sparseFirstPSC_size
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  let B : Polynomial ℕ := pf + pt + Polynomial.C 40
  refine ⟨Polynomial.X ^ 2 * (B + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  dsimp only [sparsePJMaskSC]
  rw [scCastOut_size]
  have hf := hpf m wT wOut hm0 hwT0 hwOut0 y
  have ht := hpt m wT wOut hm0 hwT0 hwOut0
  have h7 := balancedBoolTreeCircuit_size 7 false
  refine le_trans (scArray_size_le (sparseNi m wT) 1 (m * m) _ (B.eval (m + wT + wOut)) fun pj => by
    rw [scCompose_size, scShare_size]
    change _ + _ + (balancedBoolTreeCircuit 7 false).size ≤ _
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega) ?_
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ hsq

private lemma sparsePJMaskSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cf, hcf⟩ := sparseFirstPSC_depth
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  refine ⟨cf + ct + 10, fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  dsimp only [sparsePJMaskSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : 1 ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hf := hcf m wT wOut hm0 hwT0 hwOut0 y
  have ht := hct m wT wOut hm0 hwT0 hwOut0
  have h7 := balancedBoolTreeCircuit_circuitDepth 7 false
  have hlog8 : Nat.log 2 (7 + 1) = 3 := by decide
  refine scArray_depth_le _ _ _ _ _ fun pj => ?_
  refine le_trans (scCompose_depth _ _ _) ?_
  have hsh : (scShare (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)).c.circuitDepth ≤
      (cf + ct) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
    le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
  change _ + 1 + (balancedBoolTreeCircuit 7 false).circuitDepth ≤ _; nlinarith

private lemma sparsePJMaskSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y p j : Fin m) :
    let kerDeg (j : Fin m) : ℕ :=
      ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
    let par? := (List.finRange m).find? fun q => isRow q && adj q y && decide (rowDist adj r q + 1 = rowDist adj r y)
    scEval (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y) x ⟨p.1 * m + j.1, mul_add_lt_mul_left p.2 j.2⟩ = true ↔
      par? = some p ∧ isCol j = true ∧ kerDeg j = 2 ∧ T p j ≠ 0 ∧ T y j ≠ 0 ∧
        (suppliedWitness colRep rowRep inC j y).isSome = true := by
  intro kerDeg adj r par?
  have hts := sparseTreeInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hfp := sparseFirstPSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y
  have hdiv : (p.1 * m + j.1) / m = p.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
      Nat.div_eq_of_lt j.2, zero_add]
  have hmod : (p.1 * m + j.1) % m = j.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  dsimp only [sparsePJMaskSC]
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_treeAnd]
  simp only [hdiv, hmod]
  constructor
  · intro hall
    have h0 := hall ⟨0, by decide⟩; have h1 := hall ⟨1, by decide⟩; have h2 := hall ⟨2, by decide⟩
    have h3 := hall ⟨3, by decide⟩; have h4 := hall ⟨4, by decide⟩; have h5 := hall ⟨5, by decide⟩
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide,
      show ¬ (2 : ℕ) = 1 by decide, show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
      show ¬ (3 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 0 by decide, show ¬ (4 : ℕ) = 1 by decide,
      show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide, show ¬ (5 : ℕ) = 0 by decide,
      show ¬ (5 : ℕ) = 1 by decide, show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide,
      show ¬ (5 : ℕ) = 4 by decide] at h0 h1 h2 h3 h4 h5
    rw [scEval_scShare_left _ _ _ _ p.2] at h0; rw [hfp p, decide_eq_true_eq] at h0
    rw [hs.hisCol j] at h1
    rw [scEval_scShare_right _ _ _ _ (by omega)] at h2 h3 h4 h5
    have h2' : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨m * m + m + j.1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = true := by
      convert h2 using 2; ext; dsimp only; omega
    have h3' : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨p.1 * m + j.1, by have := mul_add_lt_mul_left p.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = true := by
      convert h3 using 2; ext; dsimp only; omega
    have h4' : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨y.1 * m + j.1, by have := mul_add_lt_mul_left y.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = true := by
      convert h4 using 2; ext; dsimp only; omega
    have h5' : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut),
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = true := by
      convert h5 using 2; ext; dsimp only; omega
    rw [hts.2.1 j, decide_eq_true_eq] at h2'
    rw [hts.1 p j, decide_eq_true_eq] at h3'
    rw [hts.1 y j, decide_eq_true_eq] at h4'
    rw [hts.2.2.1 j y] at h5'
    exact ⟨h0, h1, h2', h3', h4', h5'⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ idx
    fin_cases idx
    · simp only [↓reduceIte]; rw [scEval_scShare_left _ _ _ _ p.2, hfp p, decide_eq_true_eq]; exact h0
    · simp only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte]; rw [hs.hisCol j]; exact h1
    · simp only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      have : (⟨m + m * m + m + j.1 - m, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ : Fin (sparseTreeOut m wOut)) =
          ⟨m * m + m + j.1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, hts.2.1 j, decide_eq_true_eq]; exact h2
    · simp only [show ¬ (3 : ℕ) = 0 by decide, show ¬ (3 : ℕ) = 1 by decide,
        show ¬ (3 : ℕ) = 2 by decide, ↓reduceIte]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      have : (⟨m + (p.1 * m + j.1) - m, by have := mul_add_lt_mul_left p.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ :
          Fin (sparseTreeOut m wOut)) = ⟨p.1 * m + j.1, by have := mul_add_lt_mul_left p.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this, hts.1 p j, decide_eq_true_eq]; exact h3
    · simp only [show ¬ (4 : ℕ) = 0 by decide, show ¬ (4 : ℕ) = 1 by decide,
        show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide, ↓reduceIte]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      have : (⟨m + (y.1 * m + j.1) - m, by have := mul_add_lt_mul_left y.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ :
          Fin (sparseTreeOut m wOut)) = ⟨y.1 * m + j.1, by have := mul_add_lt_mul_left y.2 j.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [this, hts.1 y j, decide_eq_true_eq]; exact h4
    · simp only [show ¬ (5 : ℕ) = 0 by decide, show ¬ (5 : ℕ) = 1 by decide,
        show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide, show ¬ (5 : ℕ) = 4 by decide, ↓reduceIte]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      have : (⟨m + m * m + m + m + (j.1 * m + y.1) * (1 + wOut) - m,
          by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ : Fin (sparseTreeOut m wOut)) =
          ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut),
            by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 0 < 1 + wOut)
               dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this, hts.2.2.1 j y]; exact h5
    · simp only [show ¬ (6 : ℕ) = 0 by decide, show ¬ (6 : ℕ) = 1 by decide,
        show ¬ (6 : ℕ) = 2 by decide, show ¬ (6 : ℕ) = 3 by decide, show ¬ (6 : ℕ) = 4 by decide,
        show ¬ (6 : ℕ) = 5 by decide, ↓reduceIte]
      rw [scEval_scShare_left _ _ _ _ p.2, hfp p, decide_eq_true_eq]; exact h0

private lemma sparsePJMaskSC_gen {k : ℕ} (m wT wOut y : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hy_lt : ∀ n p, y n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (hy : IsLogspaceComputableFn k y) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparsePJMaskSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨y n p, hy_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  dsimp only [sparsePJMaskSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) mm
    (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _ hni (ls_const 1) hmm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let y1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => y n fun a => q a.castSucc
  let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hy1 : IsLogspaceComputableFn (k + 1) y1 := isLogspaceComputableFn_weakenLast hy
  have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
  have hpj1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
  have hp1 := ls_div hpj1 hm1
  have hj1 := ls_mod hpj1 hm1
  refine scCompose_gen _ _ _
    (scShare_hasParamDirectGen _ _
      (sparseFirstPSC_gen m1 wT1 wOut1 y1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
        (fun n q => hwOut_pos n _) (fun n q => hy_lt n _) hm1 hwT1 hwOut1 hy1)
      (sparseTreeInfoSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
        (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1))
    (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 7) false (ls_const 7)) ?_ ?_
  · have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb (ls_const 7) (ls_ifEq hb (ls_const 1) (ls_const 0) (ls_const 1)) (ls_const 0))
  · have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hp2 := isLogspaceComputableFn_weakenLast hp1
    have hj2 := isLogspaceComputableFn_weakenLast hj1
    have hb := ls_proj (Fin.last (k + 1))
    have hmm2 := ls_mul hm2 hm2
    have h0 := hp2
    have h1 := ls_add hm2 hj2
    have h2 := ls_add (ls_add (ls_add hm2 hmm2) hm2) hj2
    have h3 := ls_add hm2 (ls_add (ls_mul hp2 hm2) hj2)
    have h4 := ls_add hm2 (ls_add (ls_mul hy2 hm2) hj2)
    have h5 := ls_add (ls_add (ls_add (ls_add hm2 hmm2) hm2) hm2)
      (ls_mul (ls_add (ls_mul hj2 hm2) hy2) (ls_add (ls_const 1) hwOut2))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb (ls_const 7)
        (ls_ifEq hb (ls_const 0) h0
          (ls_ifEq hb (ls_const 1) h1
            (ls_ifEq hb (ls_const 2) h2
              (ls_ifEq hb (ls_const 3) h3
                (ls_ifEq hb (ls_const 4) h4
                  (ls_ifEq hb (ls_const 5) h5 h0)))))) (ls_const 0))

private def sparseStepLetter {m : ℕ} (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m)
    (isCol isRow inC : Fin m → Bool) (fb y : Fin m) : Fin m :=
  let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
  let dist (z : Fin m) : ℕ := rowDist adj r z
  match (List.finRange m).find? fun p => isRow p && adj p y && decide (dist p + 1 = dist y) with
  | none => y
  | some p =>
    match (List.finRange m).find? fun j =>
        isCol j && decide (kerDeg j = 2) && decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
        (suppliedWitness colRep rowRep inC j y).isSome with
    | none => y
    | some j => (suppliedWitness colRep rowRep inC j y).getD y

private lemma sparseStepLetterYSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pf, hpf⟩ := sparseFirstPSC_size
  obtain ⟨pm, hpm⟩ := sparsePJMaskSC_size
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  refine ⟨pf + Polynomial.C 2 * pm + pt + Polynomial.C 14 * Polynomial.X ^ 4 +
    Polynomial.C 12 * Polynomial.X ^ 3 + Polynomial.C 30 * Polynomial.X ^ 2 +
    Polynomial.C 30 * Polynomial.X + Polynomial.C 30,
    fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  have hf := hpf m wT wOut hm0 hwT0 hwOut0 y
  have hm_ := hpm m wT wOut hm0 hwT0 hwOut0 y
  have ht := hpt m wT wOut hm0 hwT0 hwOut0
  have horM := balancedBoolTreeCircuit_size m true
  have hprMM := priorityFirstCircuit_size (m * m)
  have horMM := balancedBoolTreeCircuit_size (m * m) true
  have hsel := selectOneHotCircuit_size (m * m) wOut
  have hmux := muxCircuit_size wOut
  have hand1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
  have hsq : m * m ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h4 : m * m * (m * m) ≤ (m + wT + wOut) ^ 4 := by
    have : (m + wT + wOut) ^ 4 = (m + wT + wOut) ^ 2 * (m + wT + wOut) ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul hsq hsq
  have h3 : m * m * wOut ≤ (m + wT + wOut) ^ 3 := by
    have : (m + wT + wOut) ^ 3 = (m + wT + wOut) ^ 2 * (m + wT + wOut) := by ring
    rw [this]; exact Nat.mul_le_mul hsq (by omega)
  dsimp only [sparseStepLetterYSC]
  simp only [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scConst_size, scOf]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseStepLetterYSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y : Fin m),
      (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cf, hcf⟩ := sparseFirstPSC_depth
  obtain ⟨cm, hcm⟩ := sparsePJMaskSC_depth
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  refine ⟨cf + cm + ct + 35, fun m wT wOut hm0 hwT0 hwOut0 y => ?_⟩
  dsimp only [sparseStepLetterYSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogMM : Nat.log 2 (m * m + 1) ≤ 4 * Nat.log 2 (m + wT + wOut + 2) :=
    le_trans (Nat.log_mono_right (by omega : m * m + 1 ≤ m * m + 2))
      (le_trans (nat_log2_sq_le m) (Nat.mul_le_mul_left 4 (Nat.log_mono_right (by omega))))
  have hf := hcf m wT wOut hm0 hwT0 hwOut0 y
  have hm_ := hcm m wT wOut hm0 hwT0 hwOut0 y
  have ht := hct m wT wOut hm0 hwT0 hwOut0
  have horM := balancedBoolTreeCircuit_circuitDepth m true
  have hprMM := priorityFirstCircuit_circuitDepth (m * m)
  have horMM := balancedBoolTreeCircuit_circuitDepth (m * m) true
  have hsel := selectOneHotCircuit_circuitDepth (m * m) wOut
  have hmux := muxCircuit_circuitDepth wOut
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  have hpicked : (scPipeDirect (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y)
      (scOf (priorityFirstCircuit (m * m)) (priorityFirstCircuit_numInputs (m * m))
        (priorityFirstCircuit_numOutputs (m * m)))).c.circuitDepth ≤
      (cm + 12) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    refine le_trans (scPipeDirect_depth _ _) ?_
    change _ + 1 + (priorityFirstCircuit (m * m)).circuitDepth ≤ _; nlinarith
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le
      (c := (cf + cm + ct + 25) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
      (by refine le_trans (scPipeDirect_depth _ _) ?_; rw [scCastOut_depth]
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (le_trans (scShare_depth _ _) (max_le
              (c := (cf + cm + 20) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
              (by refine le_trans (scPipeDirect_depth _ _) ?_
                  change _ + 1 + (balancedBoolTreeCircuit m true).circuitDepth ≤ _; nlinarith)
              (by refine le_trans (scPipeDirect_depth _ _) ?_
                  change _ + 1 + (balancedBoolTreeCircuit (m * m) true).circuitDepth ≤ _; nlinarith))) 1) _) ?_
          change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; nlinarith)
      (le_trans (scShare_depth _ _) (max_le
        (by refine le_trans (scPipe_depth _ _ _) ?_
            have hsh : (scShare (scPipeDirect (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y)
                (scOf (priorityFirstCircuit (m * m)) (priorityFirstCircuit_numInputs (m * m))
                  (priorityFirstCircuit_numOutputs (m * m))))
                (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)).c.circuitDepth ≤
                (cm + ct + 12) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
              le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
            change _ + 1 + (selectOneHotCircuit (m * m) wOut).circuitDepth ≤ _; nlinarith)
        (by rw [scConst_depth]; exact Nat.zero_le _))))) 1) _) ?_
  change _ + 1 + (muxCircuit wOut).circuitDepth ≤ _; nlinarith

private lemma sparseStepLetterYSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y : Fin m) :
    bitsToNat (fun b : Fin wOut => scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b) =
      (sparseStepLetter T colRep rowRep isCol isRow inC fb y).1 := by
  have hts := sparseTreeInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hfp := sparseFirstPSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y
  have hpj := sparsePJMaskSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y
  dsimp only at hfp hpj
  let kerDeg (j : Fin m) : ℕ :=
    ((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length
  let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
  let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
  let par? := (List.finRange m).find? fun q => isRow q && adj q y && decide (rowDist adj r q + 1 = rowDist adj r y)
  let pickedPJ := scPipeDirect (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y)
    (scOf (priorityFirstCircuit (m * m)) (priorityFirstCircuit_numInputs (m * m))
      (priorityFirstCircuit_numOutputs (m * m)))
  have hpicked_iff : ∀ (p j : Fin m),
      scEval pickedPJ x ⟨p.1 * m + j.1, mul_add_lt_mul_left p.2 j.2⟩ = true ↔
        par? = some p ∧
        ((List.finRange m).find? fun j' =>
          isCol j' && decide (kerDeg j' = 2) && decide (T p j' ≠ 0) && decide (T y j' ≠ 0) &&
          (suppliedWitness colRep rowRep inC j' y).isSome) = some j := by
    intro p j
    dsimp only [pickedPJ]
    rw [scEval_scPipeDirect, scEval_prio, hpj p j]
    constructor
    · rintro ⟨⟨hpar, hcj, hd2, hTpj, hTyj, hsup⟩, hmin⟩
      refine ⟨hpar, (find?_finRange_eq_some_iff _ j).mpr ⟨by
        dsimp only [kerDeg]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hcj, hd2⟩, hTpj⟩, hTyj⟩, hsup⟩, fun j' hj' => ?_⟩⟩
      apply Bool.eq_false_iff.mpr
      intro htrue
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
      have hlt : p.1 * m + j'.1 < p.1 * m + j.1 := by omega
      have hfalse := hmin ⟨p.1 * m + j'.1, mul_add_lt_mul_left p.2 j'.2⟩ hlt
      have htrue' : scEval (sparsePJMaskSC m wT wOut hm0 hwT0 hwOut0 y) x
          ⟨p.1 * m + j'.1, mul_add_lt_mul_left p.2 j'.2⟩ = true :=
        (hpj p j').mpr ⟨hpar, htrue.1.1.1.1, htrue.1.1.1.2, htrue.1.1.2, htrue.1.2, htrue.2⟩
      rw [hfalse] at htrue'; exact Bool.noConfusion htrue'
    · rintro ⟨hpar, hj_find⟩
      obtain ⟨hjsome, hmin⟩ := (find?_finRange_eq_some_iff _ j).mp hj_find
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hjsome
      refine ⟨⟨hpar, hjsome.1.1.1.1, hjsome.1.1.1.2, hjsome.1.1.2, hjsome.1.2, hjsome.2⟩, fun idx hidx => ?_⟩
      apply Bool.eq_false_iff.mpr; intro ht
      let p' : Fin m := ⟨idx.1 / m, div_lt_of_lt_mul_left idx.2⟩
      let j' : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
      have hidx_eq : idx = ⟨p'.1 * m + j'.1, mul_add_lt_mul_left p'.2 j'.2⟩ :=
        Fin.ext (by dsimp only [p', j']; exact (Nat.div_add_mod' idx.1 m).symm)
      rw [hidx_eq] at ht
      obtain ⟨hpar', hcj', hd2', hTpj', hTyj', hsup'⟩ := (hpj p' j').mp ht
      have hp_eq : p' = p := Option.some.inj (hpar'.symm.trans hpar)
      have hj'_lt : j'.1 < j.1 := by
        have hval := congrArg Fin.val hidx_eq
        have hpval := congrArg Fin.val hp_eq
        dsimp only at hval hidx
        rw [hpval] at hval
        omega
      have hf := hmin j' hj'_lt
      have : (isCol j' && decide (kerDeg j' = 2) && decide (T p j' ≠ 0) && decide (T y j' ≠ 0) &&
          (suppliedWitness colRep rowRep inC j' y).isSome) = true := by
        rw [← hp_eq]; dsimp only [kerDeg]; simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨hcj', hd2'⟩, hTpj'⟩, hTyj'⟩, hsup'⟩
      rw [hf] at this; exact Bool.noConfusion this
  have hhasP : scEval (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
      (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
        (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ = true ↔ par?.isSome = true := by
    rw [scEval_scPipeDirect, scEval_treeOr]
    have hfp' : ∀ q : Fin m, scEval (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y) x q = decide (par? = some q) := hfp
    simp_rw [hfp', decide_eq_true_eq]
    cases par? <;> simp
  have hhasPJ : scEval (scPipeDirect pickedPJ
      (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
        (balancedBoolTreeCircuit_numOutputs (m * m) true))) x ⟨0, by decide⟩ = true ↔
      ∃ p j : Fin m, par? = some p ∧
        ((List.finRange m).find? fun j' =>
          isCol j' && decide (kerDeg j' = 2) && decide (T p j' ≠ 0) && decide (T y j' ≠ 0) &&
          (suppliedWitness colRep rowRep inC j' y).isSome) = some j := by
    rw [scEval_scPipeDirect, scEval_treeOr]
    constructor
    · rintro ⟨idx, hidx⟩
      let p : Fin m := ⟨idx.1 / m, div_lt_of_lt_mul_left idx.2⟩
      let j : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
      have hidx_eq : idx = ⟨p.1 * m + j.1, mul_add_lt_mul_left p.2 j.2⟩ :=
        Fin.ext (by dsimp only [p, j]; exact (Nat.div_add_mod' idx.1 m).symm)
      rw [hidx_eq] at hidx
      exact ⟨p, j, (hpicked_iff p j).mp hidx⟩
    · rintro ⟨p, j, hp, hj⟩
      exact ⟨⟨p.1 * m + j.1, mul_add_lt_mul_left p.2 j.2⟩, (hpicked_iff p j).mpr ⟨hp, hj⟩⟩
  have hmux_eval : ∀ b : Fin wOut,
      scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b =
        if (scEval (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
            (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
              (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ &&
            scEval (scPipeDirect pickedPJ
            (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
              (balancedBoolTreeCircuit_numOutputs (m * m) true))) x ⟨0, by decide⟩) then
          scEval (scPipe (scShare pickedPJ (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (selectOneHotCircuit (m * m) wOut) (selectOneHotCircuit_numInputs (m * m) wOut)
              (selectOneHotCircuit_numOutputs (m * m) wOut))
            fun k => if hk : k.1 < m * m then ⟨k.1, by omega⟩
              else
                let rest := k.1 - m * m; let pj := rest / wOut; let bit := rest % wOut; let j := pj % m
                ⟨m * m + m * m + m + m + (j * m + y.1) * (1 + wOut) + 1 + bit,
                  by have := mul_add_lt_mul_left (mul_add_lt_mul_left (Nat.mod_lt pj (Nat.pos_of_ne_zero hm0)) y.2)
                       (by have := Nat.mod_lt rest (Nat.pos_of_ne_zero hwOut0); omega : 1 + bit < 1 + wOut)
                     dsimp only [j, bit, sparseTreeOut, sparseBaseOut] at *; omega⟩) x b
        else decide ((y.1 / 2 ^ b.1) % 2 = 1) := by
    intro b
    dsimp only [sparseStepLetterYSC]
    rw [scEval_scPipeDirect, scEval_mux]
    let muxIn : SC (sparseNi m wT) (1 + 2 * wOut) :=
      scCastOut (by ring : 1 + (wOut + wOut) = 1 + 2 * wOut)
        (scShare (scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1)
          (scShare
            (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
              (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
                (balancedBoolTreeCircuit_numOutputs m true)))
            (scPipeDirect pickedPJ
              (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
                (balancedBoolTreeCircuit_numOutputs (m * m) true)))))
          (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)))
          (scShare (scPipe (scShare pickedPJ (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
            (scOf (selectOneHotCircuit (m * m) wOut) (selectOneHotCircuit_numInputs (m * m) wOut)
              (selectOneHotCircuit_numOutputs (m * m) wOut))
            fun k => if hk : k.1 < m * m then ⟨k.1, by omega⟩
              else
                let rest := k.1 - m * m; let pj := rest / wOut; let bit := rest % wOut; let j := pj % m
                ⟨m * m + m * m + m + m + (j * m + y.1) * (1 + wOut) + 1 + bit,
                  by have := mul_add_lt_mul_left (mul_add_lt_mul_left (Nat.mod_lt pj (Nat.pos_of_ne_zero hm0)) y.2)
                       (by have := Nat.mod_lt rest (Nat.pos_of_ne_zero hwOut0); omega : 1 + bit < 1 + wOut)
                     dsimp only [j, bit, sparseTreeOut, sparseBaseOut] at *; omega⟩)
            (scConst (sparseNi m wT) wOut fun k => decide ((y.1 / 2 ^ k.1) % 2 = 1))))
    have hc_eq : scEval muxIn x ⟨0, by omega⟩ =
        (scEval (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
            (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
              (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ &&
            scEval (scPipeDirect pickedPJ
            (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
              (balancedBoolTreeCircuit_numOutputs (m * m) true))) x ⟨0, by decide⟩) := by
      dsimp only [muxIn]
      rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ (by dsimp only; omega), scEval_scPipeDirect, scEval_and1]
      rw [scEval_scCastOut, scEval_scCastOut, scEval_scShare_left _ _ _ _ (by dsimp only; omega),
        scEval_scShare_right _ _ _ _ (by dsimp only; omega)]
      rfl
    have ht_eq : scEval muxIn x ⟨1 + b.1, by omega⟩ =
        scEval (scPipe (scShare pickedPJ (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
          (scOf (selectOneHotCircuit (m * m) wOut) (selectOneHotCircuit_numInputs (m * m) wOut)
            (selectOneHotCircuit_numOutputs (m * m) wOut))
          fun k => if hk : k.1 < m * m then ⟨k.1, by omega⟩
            else
              let rest := k.1 - m * m; let pj := rest / wOut; let bit := rest % wOut; let j := pj % m
              ⟨m * m + m * m + m + m + (j * m + y.1) * (1 + wOut) + 1 + bit,
                by have := mul_add_lt_mul_left (mul_add_lt_mul_left (Nat.mod_lt pj (Nat.pos_of_ne_zero hm0)) y.2)
                     (by have := Nat.mod_lt rest (Nat.pos_of_ne_zero hwOut0); omega : 1 + bit < 1 + wOut)
                   dsimp only [j, bit, sparseTreeOut, sparseBaseOut] at *; omega⟩) x b := by
      dsimp only [muxIn]
      rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega)]
      have hb1 : (⟨1 + b.1 - 1, by omega⟩ : Fin (wOut + wOut)) = ⟨b.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb1, scEval_scShare_left _ _ _ _ b.2]
    have hf_eq : scEval muxIn x ⟨1 + wOut + b.1, by omega⟩ =
        decide ((y.1 / 2 ^ b.1) % 2 = 1) := by
      dsimp only [muxIn]
      rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega)]
      have hb2 : (⟨1 + wOut + b.1 - 1, by omega⟩ : Fin (wOut + wOut)) = ⟨wOut + b.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb2, scEval_scShare_right _ _ _ _ (by omega), scEval_scConst]
      have hb3 : (⟨wOut + b.1 - wOut, by omega⟩ : Fin wOut) = b := Fin.ext (by dsimp only; omega)
      rw [hb3]
    change (if scEval muxIn x ⟨0, by omega⟩ = true then scEval muxIn x ⟨1 + b.1, by omega⟩ else scEval muxIn x ⟨1 + wOut + b.1, by omega⟩) = _
    simp only [hc_eq, ht_eq, hf_eq]
  dsimp only [sparseStepLetter]
  change _ = (match par? with | none => y | some p => match ((List.finRange m).find? fun j =>
      isCol j && decide (kerDeg j = 2) && decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
      (suppliedWitness colRep rowRep inC j y).isSome) with | none => y | some j => (suppliedWitness colRep rowRep inC j y).getD y).1
  cases hpar : par? with
  | none =>
    have hf1 : scEval (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
        (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
          (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ = false := by
      apply Bool.eq_false_iff.mpr; intro ht; have := hhasP.mp ht; rw [hpar] at this; exact Bool.noConfusion this
    have heq : (fun b : Fin wOut => scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b) =
        fun b : Fin wOut => decide ((y.1 / 2 ^ b.1) % 2 = 1) := by
      funext b; rw [hmux_eval b, hf1]; rfl
    rw [heq]; exact bitsToNat_encode y.1 (lt_trans y.2 hwOut)
  | some p =>
    dsimp only
    cases hj : (List.finRange m).find? (fun j =>
        isCol j && decide (kerDeg j = 2) && decide (T p j ≠ 0) && decide (T y j ≠ 0) &&
        (suppliedWitness colRep rowRep inC j y).isSome) with
    | none =>
      have hf2 : scEval (scPipeDirect pickedPJ
          (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
            (balancedBoolTreeCircuit_numOutputs (m * m) true))) x ⟨0, by decide⟩ = false := by
        apply Bool.eq_false_iff.mpr; intro ht
        obtain ⟨p', j', hp', hj'⟩ := hhasPJ.mp ht
        have := Option.some.inj (hp'.symm.trans hpar); subst this
        rw [hj] at hj'; exact absurd hj' (by simp)
      have heq : (fun b : Fin wOut => scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b) =
          fun b : Fin wOut => decide ((y.1 / 2 ^ b.1) % 2 = 1) := by
        funext b; rw [hmux_eval b, hf2, Bool.and_false]; rfl
      rw [heq]; exact bitsToNat_encode y.1 (lt_trans y.2 hwOut)
    | some j =>
      have ht1 : scEval (scPipeDirect (sparseFirstPSC m wT wOut hm0 hwT0 hwOut0 y)
          (scOf (balancedBoolTreeCircuit m true) (balancedBoolTreeCircuit_numInputs m true)
            (balancedBoolTreeCircuit_numOutputs m true))) x ⟨0, by decide⟩ = true :=
        hhasP.mpr (by rw [hpar]; rfl)
      have ht2 : scEval (scPipeDirect pickedPJ
          (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
            (balancedBoolTreeCircuit_numOutputs (m * m) true))) x ⟨0, by decide⟩ = true :=
        hhasPJ.mpr ⟨p, j, hpar, hj⟩
      let idx0 : Fin (m * m) := ⟨p.1 * m + j.1, mul_add_lt_mul_left p.2 j.2⟩
      have hsel_eq : ∀ b : Fin wOut,
          scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b =
            scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
              ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
                by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
                   dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
        intro b
        rw [hmux_eval b, ht1, ht2, Bool.and_true, if_pos rfl, scEval_scPipe]
        rw [scEval_selOH_unique (m * m) wOut _ idx0
          (by rw [dif_pos idx0.2, scEval_scShare_left _ _ _ _ idx0.2]; exact (hpicked_iff p j).mpr ⟨hpar, hj⟩)
          (fun idx hidx => by
            rw [dif_pos idx.2, scEval_scShare_left _ _ _ _ idx.2] at hidx
            let p' : Fin m := ⟨idx.1 / m, div_lt_of_lt_mul_left idx.2⟩
            let j' : Fin m := ⟨idx.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
            have heq_idx : idx = ⟨p'.1 * m + j'.1, mul_add_lt_mul_left p'.2 j'.2⟩ :=
              Fin.ext (by dsimp only [p', j']; exact (Nat.div_add_mod' idx.1 m).symm)
            rw [heq_idx] at hidx
            obtain ⟨hp', hj'⟩ := (hpicked_iff p' j').mp hidx
            have hp_eq : p' = p := Option.some.inj (hp'.symm.trans hpar); subst hp_eq
            have hj_eq : j' = j := Option.some.inj (hj'.symm.trans hj); subst hj_eq
            exact heq_idx) b]
        rw [dif_neg (by dsimp only; omega), scEval_scShare_right _ _ _ _ (by omega)]
        have hrest : m * m + idx0.1 * wOut + b.1 - m * m = idx0.1 * wOut + b.1 := by omega
        have hdiv_w : (idx0.1 * wOut + b.1) / wOut = idx0.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hwOut0),
            Nat.div_eq_of_lt b.2, zero_add]
        have hmod_w : (idx0.1 * wOut + b.1) % wOut = b.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        have hmod_m : idx0.1 % m = j.1 := by
          dsimp only [idx0]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
        congr 1; ext; dsimp only; rw [hrest, hdiv_w, hmod_w, hmod_m]; omega
      have hbits_eq : (fun b : Fin wOut => scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b) =
          fun b : Fin wOut => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
            ⟨m * m + m + m + (j.1 * m + y.1) * (1 + wOut) + (1 + b.1),
              by have := mul_add_lt_mul_left (mul_add_lt_mul_left j.2 y.2) (by omega : 1 + b.1 < 1 + wOut)
                 dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := funext hsel_eq
      rw [hbits_eq, hts.2.2.2.1 j y]
      have hsup_some : (suppliedWitness colRep rowRep inC j y).isSome = true := by
        have hjsome := ((find?_finRange_eq_some_iff _ j).mp hj).1
        simp only [Bool.and_eq_true] at hjsome; exact hjsome.2
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsup_some
      simp [hk]

private lemma sparseStepLetterYSC_gen {k : ℕ} (m wT wOut y : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hy_lt : ∀ n p, y n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (hy : IsLogspaceComputableFn k y) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseStepLetterYSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨y n p, hy_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) hmm) hmm) (ls_mul hmm hwT)
  have hts := sparseTreeInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hfp := sparseFirstPSC_gen m wT wOut y hm_pos hwT_pos hwOut_pos hy_lt hm hwT hwOut hy
  have hpj := sparsePJMaskSC_gen m wT wOut y hm_pos hwT_pos hwOut_pos hy_lt hm hwT hwOut hy
  have hhasP := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (balancedBoolTreeCircuit (m n p) true)
      (balancedBoolTreeCircuit_numInputs (m n p) true) (balancedBoolTreeCircuit_numOutputs (m n p) true))
    hfp (balancedBoolTreeCircuit_hasParamDirectGen m true hm)
  have hpicked := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (priorityFirstCircuit (mm n p))
      (priorityFirstCircuit_numInputs (mm n p)) (priorityFirstCircuit_numOutputs (mm n p)))
    hpj (priorityFirstCircuit_hasParamDirectGen mm hmm)
  have hhasPJ := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (balancedBoolTreeCircuit (mm n p) true)
      (balancedBoolTreeCircuit_numInputs (mm n p) true) (balancedBoolTreeCircuit_numOutputs (mm n p) true))
    hpicked (balancedBoolTreeCircuit_hasParamDirectGen mm true hmm)
  have hwitSel : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (scShare (scPipeDirect (sparsePJMaskSC (m n p) (wT n p) (wOut n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)) ⟨y n p, hy_lt n p⟩)
          (scOf (priorityFirstCircuit (mm n p)) (priorityFirstCircuit_numInputs (mm n p)) (priorityFirstCircuit_numOutputs (mm n p))))
        (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))))
        (scOf (selectOneHotCircuit (mm n p) (wOut n p))
          (selectOneHotCircuit_numInputs (mm n p) (wOut n p)) (selectOneHotCircuit_numOutputs (mm n p) (wOut n p)))
        fun b => if hb : b.1 < mm n p then ⟨b.1, by omega⟩
          else
            let rest := b.1 - mm n p; let pj := rest / wOut n p; let bit := rest % wOut n p; let j := pj % m n p
            ⟨mm n p + mm n p + m n p + m n p + (j * m n p + y n p) * (1 + wOut n p) + 1 + bit,
              by have := mul_add_lt_mul_left (mul_add_lt_mul_left (Nat.mod_lt pj (hm_pos n p)) (hy_lt n p))
                   (by have := Nat.mod_lt rest (hwOut_pos n p); omega : 1 + bit < 1 + wOut n p)
                 dsimp only [j, bit, sparseTreeOut, sparseBaseOut, mm] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _ hpicked hts)
      (selectOneHotCircuit_hasParamDirectGen mm wOut hmm hwOut) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hy1 := isLogspaceComputableFn_weakenLast hy
    have hmm1 := isLogspaceComputableFn_weakenLast hmm
    have hb := ls_proj (Fin.last k)
    have hrest := ls_sub hb hmm1
    have hpj1 := ls_div hrest hwOut1
    have hbit := ls_mod hrest hwOut1
    have hj1 := ls_mod hpj1 hm1
    have hval := ls_add (ls_add (ls_add (ls_add (ls_add (ls_add hmm1 hmm1) hm1) hm1)
      (ls_mul (ls_add (ls_mul hj1 hm1) hy1) (ls_add (ls_const 1) hwOut1))) (ls_const 1)) hbit
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_add hmm1 (ls_mul hmm1 hwOut1)) (ls_ifLt hb hmm1 hb hval) (ls_const 0))
  have hvalid := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hhasP hhasPJ))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
  have hyC := scConstBits_gen ni wOut y hni hwOut hy
  dsimp only [sparseStepLetterYSC]
  exact scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (muxCircuit (wOut n p)) (muxCircuit_numInputs (wOut n p)) (muxCircuit_numOutputs (wOut n p)))
    (scCastOut_gen (fun n p => (by ring : 1 + (wOut n p + wOut n p) = 1 + 2 * wOut n p)) _
      (scShare_hasParamDirectGen _ _ hvalid (scShare_hasParamDirectGen _ _ hwitSel hyC)))
    (muxCircuit_hasParamDirectGen wOut hwOut)

private lemma sparseStepLettersSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨py, hpy⟩ := sparseStepLetterYSC_size
  refine ⟨Polynomial.X * (py + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseStepLettersSC]
  refine le_trans (scArray_size_le (sparseNi m wT) wOut m _ (py.eval (m + wT + wOut))
    (fun y => hpy m wT wOut hm0 hwT0 hwOut0 y)) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma sparseStepLettersSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cy, hcy⟩ := sparseStepLetterYSC_depth
  refine ⟨cy, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseStepLettersSC]
  exact scArray_depth_le _ _ _ _ _ (fun y => hcy m wT wOut hm0 hwT0 hwOut0 y)

private lemma sparseStepLettersSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y : Fin m) :
    bitsToNat (fun b : Fin wOut =>
      scEval (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0) x ⟨y.1 * wOut + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      (sparseStepLetter T colRep rowRep isCol isRow inC fb y).1 := by
  have heq : (fun b : Fin wOut =>
      scEval (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0) x ⟨y.1 * wOut + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      fun b : Fin wOut => scEval (sparseStepLetterYSC m wT wOut hm0 hwT0 hwOut0 y) x b := by
    funext b; dsimp only [sparseStepLettersSC]; rw [scEval_scArray_w (Nat.pos_of_ne_zero hwOut0)]
  rw [heq]
  exact sparseStepLetterYSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y

private lemma sparseStepLettersSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseStepLettersSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseStepLettersSC]
  refine scArray_gen_clamped ni wOut m hm_pos _ hni hwOut hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hy1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  exact sparseStepLetterYSC_gen m1 wT1 wOut1
    (fun n q => (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1)
    (fun n q => hm_pos n _) (fun n q => hwT_pos n _) (fun n q => hwOut_pos n _)
    (fun n q => (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).2)
    hm1 hwT1 hwOut1 hy1

private def sparseStepLettersCircuit (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : BoolCircuit :=
  (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0).c

@[simp] private lemma sparseStepLettersCircuit_numInputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseStepLettersCircuit m wT wOut hm0 hwT0 hwOut0).numInputs = sparseNi m wT :=
  (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0).hIn

@[simp] private lemma sparseStepLettersCircuit_numOutputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseStepLettersCircuit m wT wOut hm0 hwT0 hwOut0).numOutputs = m * wOut :=
  (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0).hOut

def sparseRankBeforeSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (y a : Fin m) : SC (sparseNi m wT) 1 :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let baseOut := m * m + m + m + m * m * (1 + wOut)
  let offSpt := baseOut + m * m + (1 + wOut)
  let offNonRoot := offSpt + m * wDist
  let tsOut := offNonRoot + m + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let ltSC := scOf (ltNatCircuit wDist) (ltNatCircuit_numInputs wDist) (ltNatCircuit_numOutputs wDist)
  let eqSC := scOf (eqBitsCircuit wDist) (eqBitsCircuit_numInputs wDist) (eqBitsCircuit_numOutputs wDist)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let or1SC := scOf (bitwiseOpCircuit 1 false)
    (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)
  let cmpGt := scPipe ts ltSC fun b =>
    if hb : b.1 < wDist then
      have hProd := mul_add_lt_mul_left y.2 hb
      ⟨offSpt + y.1 * wDist + b.1, by dsimp only [tsOut, offNonRoot, offSpt]; omega⟩
    else
      have hProd := mul_add_lt_mul_left a.2 (by omega : b.1 - wDist < wDist)
      ⟨offSpt + a.1 * wDist + (b.1 - wDist), by dsimp only [tsOut, offNonRoot, offSpt]; omega⟩
  let cmpEq := scPipe ts eqSC fun b =>
    if hb : b.1 < wDist then
      have hProd := mul_add_lt_mul_left a.2 hb
      ⟨offSpt + a.1 * wDist + b.1, by dsimp only [tsOut, offNonRoot, offSpt]; omega⟩
    else
      have hProd := mul_add_lt_mul_left y.2 (by omega : b.1 - wDist < wDist)
      ⟨offSpt + y.1 * wDist + (b.1 - wDist), by dsimp only [tsOut, offNonRoot, offSpt]; omega⟩
  let idxOk := scConst ni 1 (fun _ => decide (a.1 < y.1))
  let tieOk := scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare cmpEq idxOk)) and1SC
  let ordOk := scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare cmpGt tieOk)) or1SC
  scPipe (scShare ts ordOk) and1SC fun b =>
    if b.1 = 0 then ⟨offNonRoot + a.1, by dsimp only [tsOut, offNonRoot]; omega⟩
    else ⟨tsOut, by omega⟩

def sparseRankInCSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : SC (sparseNi m wT) (m * wOut) :=
  let ni := sparseNi m wT
  let popSC := scOf (popcountCircuit m wOut)
    (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)
  scArray ni wOut m fun y =>
    let beforeFlags := scCastOut (mul_one m) (scArray ni 1 m fun a =>
      sparseRankBeforeSC m wT wOut hm0 hwT0 hwOut0 y a)
    scPipeDirect beforeFlags popSC

private lemma sparseRankBeforeSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y a : Fin m),
      (sparseRankBeforeSC m wT wOut hm0 hwT0 hwOut0 y a).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  obtain ⟨pl, hpl⟩ := ltNatCircuit_size
  refine ⟨Polynomial.C 3 * pt + pl + Polynomial.C 20 * Polynomial.X + Polynomial.C 60,
    fun m wT wOut hm0 hwT0 hwOut0 y a => ?_⟩
  dsimp only [sparseRankBeforeSC]
  rw [scPipe_size, scShare_size, scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size,
    scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scConst_size]
  have hts := hpt m wT wOut hm0 hwT0 hwOut0
  have hsw : sptW m ≤ m + 2 := sptW_le_add2 m
  have hlt : (ltNatCircuit (sptW m)).size ≤ pl.eval (m + wT + wOut) :=
    le_trans (hpl (sptW m)) (nat_poly_eval_mono pl (by omega))
  have heq := eqBitsCircuit_size (sptW m)
  have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
  have h2 : (bitwiseOpCircuit 1 false).size = 3 := rfl
  change _ + (_ + (ltNatCircuit (sptW m)).size + (_ + (eqBitsCircuit (sptW m)).size + 1 +
    (bitwiseOpCircuit 1 true).size) + (bitwiseOpCircuit 1 false).size) + (bitwiseOpCircuit 1 true).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma sparseRankBeforeSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (y a : Fin m),
      (sparseRankBeforeSC m wT wOut hm0 hwT0 hwOut0 y a).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  obtain ⟨cl, hcl⟩ := ltNatCircuit_circuitDepth
  refine ⟨ct + cl + 25, fun m wT wOut hm0 hwT0 hwOut0 y a => ?_⟩
  dsimp only [sparseRankBeforeSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hsw : sptW m ≤ m + 2 := sptW_le_add2 m
  have hlogSW : Nat.log 2 (sptW m + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogSW1 : Nat.log 2 (sptW m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hts := hct m wT wOut hm0 hwT0 hwOut0
  have hlt := hcl (sptW m)
  have heq := eqBitsCircuit_circuitDepth (sptW m)
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  have ho := bitwiseOpCircuit_circuitDepth 1 false
  refine le_trans (scPipe_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le
      (c := (ct + cl + 20) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
      (by nlinarith)
      (by refine le_trans (scPipeDirect_depth _ _) ?_; rw [scCastOut_depth]
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (le_trans (scShare_depth _ _) (max_le
              (c := (ct + cl + 16) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
              (by refine le_trans (scPipe_depth _ _ _) ?_
                  change _ + 1 + (ltNatCircuit (sptW m)).circuitDepth ≤ _; nlinarith)
              (by refine le_trans (scPipeDirect_depth _ _) ?_; rw [scCastOut_depth]
                  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
                    (le_trans (scShare_depth _ _) (max_le
                      (c := (ct + 12) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
                      (by refine le_trans (scPipe_depth _ _ _) ?_
                          change _ + 1 + (eqBitsCircuit (sptW m)).circuitDepth ≤ _; nlinarith)
                      (by rw [scConst_depth]; exact Nat.zero_le _))) 1) _) ?_
                  change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; nlinarith))) 1) _) ?_
          change _ + 1 + (bitwiseOpCircuit 1 false).circuitDepth ≤ _; nlinarith))) 1) _) ?_
  change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; nlinarith

private lemma sparseRankBeforeSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y a : Fin m) :
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
    scEval (sparseRankBeforeSC m wT wOut hm0 hwT0 hwOut0 y a) x ⟨0, by decide⟩ =
      (isRow a && decide (a ≠ r) &&
        (decide (rowDist adj r y < rowDist adj r a) ||
          (decide (rowDist adj r a = rowDist adj r y) && decide (a.1 < y.1)))) := by
  intro adj r
  have hts := sparseTreeInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  dsimp only [sparseRankBeforeSC]
  rw [scEval_scPipe, scEval_and1]
  simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
  rw [scEval_scShare_left _ _ _ _ (by omega),
    scEval_scShare_right _ _ _ _ (by omega)]
  have hnr_a : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
      ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + a.1,
        by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = (isRow a && decide (a ≠ r)) :=
    hts.2.2.2.2.2.2.2.2.1 a
  rw [hnr_a]
  congr 1
  have h0 : (⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + m + wOut -
      (m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + m + wOut), by omega⟩ : Fin 1) =
      ⟨0, by decide⟩ := Fin.ext (by dsimp only; omega)
  rw [h0]
  rw [scEval_scPipeDirect, scEval_or1]
  simp only [scEval_scCastOut]
  rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide)]
  rw [scEval_scPipeDirect, scEval_and1]
  simp only [scEval_scCastOut]
  rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide), scEval_scConst]
  have hcmpGt : scEval (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
      (scOf (ltNatCircuit (sptW m)) (ltNatCircuit_numInputs (sptW m)) (ltNatCircuit_numOutputs (sptW m)))
      fun b => if hb : b.1 < sptW m then
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + y.1 * sptW m + b.1,
            by have := mul_add_lt_mul_left y.2 hb; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + a.1 * sptW m + (b.1 - sptW m),
            by have := mul_add_lt_mul_left a.2 (by omega : b.1 - sptW m < sptW m)
               dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) x ⟨0, by decide⟩ =
      decide (rowDist adj r y < rowDist adj r a) := by
    rw [scEval_scPipe, scEval_ltNat]
    congr 1; congr 1
    · rw [← hts.2.2.2.2.2.2.2.1 y]; congr 1; funext i; rw [dif_pos i.2]
    · rw [← hts.2.2.2.2.2.2.2.1 a]; congr 1; funext i
      rw [dif_neg (by dsimp only; omega)]; congr 1; ext; dsimp only [sparseBaseOut]; omega
  have hcmpEq : scEval (scPipe (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
      (scOf (eqBitsCircuit (sptW m)) (eqBitsCircuit_numInputs (sptW m)) (eqBitsCircuit_numOutputs (sptW m)))
      fun b => if hb : b.1 < sptW m then
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + a.1 * sptW m + b.1,
            by have := mul_add_lt_mul_left a.2 hb; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + y.1 * sptW m + (b.1 - sptW m),
            by have := mul_add_lt_mul_left y.2 (by omega : b.1 - sptW m < sptW m)
               dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) x ⟨0, by decide⟩ =
      decide (rowDist adj r a = rowDist adj r y) := by
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scPipe, scEval_eqBits_nat, decide_eq_true_eq]
    rw [← hts.2.2.2.2.2.2.2.1 a, ← hts.2.2.2.2.2.2.2.1 y]
    let wEq : Fin (2 * sptW m) → Fin (sparseTreeOut m wOut) := fun b =>
      if hb : b.1 < sptW m then
        ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + a.1 * sptW m + b.1,
          by have := mul_add_lt_mul_left a.2 hb; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
      else ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + y.1 * sptW m + (b.1 - sptW m),
          by have := mul_add_lt_mul_left y.2 (by omega : b.1 - sptW m < sptW m)
             dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
    have hL : (fun k : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x (wEq ⟨k.1, by omega⟩)) =
        fun b : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
          ⟨sparseBaseOut m wOut + m * m + (1 + wOut) + a.1 * sptW m + b.1,
            by have := mul_add_lt_mul_left a.2 b.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
      funext i; dsimp only [wEq]; rw [dif_pos i.2]
    have hR : (fun k : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x (wEq ⟨sptW m + k.1, by omega⟩)) =
        fun b : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
          ⟨sparseBaseOut m wOut + m * m + (1 + wOut) + y.1 * sptW m + b.1,
            by have := mul_add_lt_mul_left y.2 b.2; dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
      funext i; dsimp only [wEq]; rw [dif_neg (by omega)]; congr 1; ext; dsimp only [sparseBaseOut]; omega
    change (bitsToNat (fun k : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x (wEq ⟨k.1, by omega⟩)) =
        bitsToNat (fun k : Fin (sptW m) => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x (wEq ⟨sptW m + k.1, by omega⟩))) ↔ _
    rw [hL, hR]
  rw [hcmpGt, hcmpEq]

private lemma sparseRankBeforeSC_gen {k : ℕ} (m wT wOut y a : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hy_lt : ∀ n p, y n p < m n p) (ha_lt : ∀ n p, a n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (hy : IsLogspaceComputableFn k y)
    (ha : IsLogspaceComputableFn k a) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseRankBeforeSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨y n p, hy_lt n p⟩ ⟨a n p, ha_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let wD : ℕ → (Fin k → ℕ) → ℕ := fun n p => sptW (m n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  have hwD : IsLogspaceComputableFn k wD := ls_add (ls_log2 (ls_add hm (ls_const 2))) (ls_const 1)
  have hts := sparseTreeInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hcmpGt : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
        (scOf (ltNatCircuit (wD n p)) (ltNatCircuit_numInputs (wD n p)) (ltNatCircuit_numOutputs (wD n p)))
        fun b => if hb : b.1 < wD n p then
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              y n p * wD n p + b.1,
              by have := mul_add_lt_mul_left (hy_lt n p) hb; dsimp only [sparseTreeOut, sparseBaseOut, wD] at *; omega⟩
          else
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              a n p * wD n p + (b.1 - wD n p),
              by have := mul_add_lt_mul_left (ha_lt n p) (by omega : b.1 - wD n p < wD n p)
                 dsimp only [sparseTreeOut, sparseBaseOut, wD] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hts (ltNatCircuit_hasParamDirectGen wD hwD) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hy1 := isLogspaceComputableFn_weakenLast hy
    have ha1 := isLogspaceComputableFn_weakenLast ha
    have hwD1 := isLogspaceComputableFn_weakenLast hwD
    have hb := ls_proj (Fin.last k)
    have hmm1 := ls_mul hm1 hm1
    have hsup := ls_add (ls_const 1) hwOut1
    have hoff := ls_add (ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1) hsup
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwD1)
        (ls_ifLt hb hwD1 (ls_add (ls_add hoff (ls_mul hy1 hwD1)) hb)
          (ls_add (ls_add hoff (ls_mul ha1 hwD1)) (ls_sub hb hwD1))) (ls_const 0))
  have hcmpEq : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
          (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
        (scOf (eqBitsCircuit (wD n p)) (eqBitsCircuit_numInputs (wD n p)) (eqBitsCircuit_numOutputs (wD n p)))
        fun b => if hb : b.1 < wD n p then
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              a n p * wD n p + b.1,
              by have := mul_add_lt_mul_left (ha_lt n p) hb; dsimp only [sparseTreeOut, sparseBaseOut, wD] at *; omega⟩
          else
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              y n p * wD n p + (b.1 - wD n p),
              by have := mul_add_lt_mul_left (hy_lt n p) (by omega : b.1 - wD n p < wD n p)
                 dsimp only [sparseTreeOut, sparseBaseOut, wD] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hts (eqBitsCircuit_hasParamDirectGen wD hwD) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hy1 := isLogspaceComputableFn_weakenLast hy
    have ha1 := isLogspaceComputableFn_weakenLast ha
    have hwD1 := isLogspaceComputableFn_weakenLast hwD
    have hb := ls_proj (Fin.last k)
    have hmm1 := ls_mul hm1 hm1
    have hsup := ls_add (ls_const 1) hwOut1
    have hoff := ls_add (ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1) hsup
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwD1)
        (ls_ifLt hb hwD1 (ls_add (ls_add hoff (ls_mul ha1 hwD1)) hb)
          (ls_add (ls_add hoff (ls_mul hy1 hwD1)) (ls_sub hb hwD1))) (ls_const 0))
  have hidxOk : HasParamDirectCircuitGen k (fun n p =>
      (scConst (ni n p) 1 (fun _ => decide (a n p < y n p))).c) := by
    refine scConst_gen ni (fun _ _ => 1) _ hni (ls_const 1) ?_
    have hy1 := isLogspaceComputableFn_weakenLast hy
    have ha1 := isLogspaceComputableFn_weakenLast ha
    have hb := ls_proj (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> simp_all)
      (ls_ifLt hb (ls_const 1) (ls_ifLt ha1 hy1 (ls_const 1) (ls_const 0)) (ls_const 0))
  have htie := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hcmpEq hidxOk))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
  have hord := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))
    (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hcmpGt htie))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))
  dsimp only [sparseRankBeforeSC]
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ hts hord)
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm1 := isLogspaceComputableFn_weakenLast hm
  have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
  have ha1 := isLogspaceComputableFn_weakenLast ha
  have hwD1 := isLogspaceComputableFn_weakenLast hwD
  have hb := ls_proj (Fin.last k)
  have hmm1 := ls_mul hm1 hm1
  have hsup := ls_add (ls_const 1) hwOut1
  have hoffNR := ls_add (ls_add (ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1) hsup)
    (ls_mul hm1 hwD1)
  have htsOut := ls_add (ls_add hoffNR hm1) hwOut1
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_add hoffNR ha1) htsOut) (ls_const 0))

private lemma sparseRankInCSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pb, hpb⟩ := sparseRankBeforeSC_size
  obtain ⟨pp, hpp⟩ := popcountCircuit_size
  let B : Polynomial ℕ := Polynomial.X * (pb + Polynomial.C 1) + pp
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRankInCSC]
  have hpp' : (popcountCircuit m wOut).size ≤ pp.eval (m + wT + wOut) :=
    le_trans (hpp m wOut) (nat_poly_eval_mono pp (by omega))
  refine le_trans (scArray_size_le (sparseNi m wT) wOut m _ (B.eval (m + wT + wOut)) fun y => by
    rw [scPipeDirect_size, scCastOut_size]
    refine le_trans (Nat.add_le_add_right
      (scArray_size_le (sparseNi m wT) 1 m _ (pb.eval (m + wT + wOut)) fun a =>
        hpb m wT wOut hm0 hwT0 hwOut0 y a) _) ?_
    have hmul : m * (pb.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (pb.eval (m + wT + wOut) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    change m * (pb.eval (m + wT + wOut) + 1) + (popcountCircuit m wOut).size ≤ _
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma sparseRankInCSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := sparseRankBeforeSC_depth
  obtain ⟨cp, hcp⟩ := popcountCircuit_circuitDepth
  refine ⟨cb + 2 * cp + 8, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseRankInCSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogM4 : Nat.log 2 (m + 4) ≤ 2 * Nat.log 2 (m + wT + wOut + 2) := by
    have hlt : m + wT + wOut + 2 < 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : m + 4 < 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2) + 1) := by
      have : 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, mul_comm]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : m + 4 ≠ 0)).mpr h2
    omega
  have hpop := hcp m wOut
  refine scArray_depth_le _ _ _ _ _ fun y => ?_
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (scArray_depth_le (sparseNi m wT) 1 m _ (cb * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
      (fun a => hcb m wT wOut hm0 hwT0 hwOut0 y a)) 1) _) ?_
  change _ + 1 + (popcountCircuit m wOut).circuitDepth ≤ _; nlinarith

private lemma sparseRankInCSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (fb : Fin m) (hfb : (List.finRange m).find? (fun i => isRow i) = some fb) (y : Fin m) :
    let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
    let r := (sparseRootInfo T colRep rowRep isCol isRow inC fb).1
    let nonRootRows := (List.finRange m).filter fun a => isRow a && decide (a ≠ r)
    bitsToNat (fun b : Fin wOut =>
      scEval (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0) x ⟨y.1 * wOut + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      (nonRootRows.filter fun a =>
        decide (rowDist adj r y < rowDist adj r a ∨ (rowDist adj r a = rowDist adj r y ∧ a.1 < y.1))).length := by
  intro adj r nonRootRows
  have heq : (fun b : Fin wOut =>
      scEval (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0) x ⟨y.1 * wOut + b.1, mul_add_lt_mul_left y.2 b.2⟩) =
      fun b : Fin wOut => scEval (scOf (popcountCircuit m wOut)
        (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut))
        (fun a => scEval (sparseRankBeforeSC m wT wOut hm0 hwT0 hwOut0 y a) x ⟨0, by decide⟩) b := by
    funext b
    dsimp only [sparseRankInCSC]
    rw [scEval_scArray_w (Nat.pos_of_ne_zero hwOut0), scEval_scPipeDirect]
    congr 1; funext a; rw [scEval_scCastOut, scEval_scArray_one]
  rw [heq, scEval_popcount m wOut _ hwOut]
  dsimp only [nonRootRows]
  rw [List.filter_filter, filter_finRange_length_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sparseRankBeforeSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb y a]
  congr 1; apply propext
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  tauto

private lemma sparseRankInCSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseRankInCSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseRankInCSC]
  refine scArray_gen_clamped ni wOut m hm_pos _ hni hwOut hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hy1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (popcountCircuit (m1 n q) (wOut1 n q))
      (popcountCircuit_numInputs (m1 n q) (wOut1 n q)) (popcountCircuit_numOutputs (m1 n q) (wOut1 n q)))
    (scCastOut_gen _ _ (scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _ hni1 (ls_const 1) hm1 ?_))
    (popcountCircuit_hasParamDirectGen m1 wOut1 hm1 hwOut1)
  let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
  let wT2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wT1 n fun a => q a.castSucc
  let wOut2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wOut1 n fun a => q a.castSucc
  have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
  have hwT2 : IsLogspaceComputableFn (k + 2) wT2 := isLogspaceComputableFn_weakenLast hwT1
  have hwOut2 : IsLogspaceComputableFn (k + 2) wOut2 := isLogspaceComputableFn_weakenLast hwOut1
  have hy2 := isLogspaceComputableFn_weakenLast hy1
  have ha2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
  exact sparseRankBeforeSC_gen m2 wT2 wOut2
    (fun n q => (optFin (q (Fin.last k).castSucc) (m1 n (fun a => q a.castSucc)) (hm_pos n _)).1)
    (fun n q => (optFin (q (Fin.last (k + 1))) (m2 n q) (hm_pos n _)).1)
    (fun n q => hm_pos n _) (fun n q => hwT_pos n _) (fun n q => hwOut_pos n _)
    (fun n q => (optFin (q (Fin.last k).castSucc) (m1 n (fun a => q a.castSucc)) (hm_pos n _)).2)
    (fun n q => (optFin (q (Fin.last (k + 1))) (m2 n q) (hm_pos n _)).2)
    hm2 hwT2 hwOut2 hy2 ha2

private def sparseRankInCCircuit (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : BoolCircuit :=
  (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0).c

@[simp] private lemma sparseRankInCCircuit_numInputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseRankInCCircuit m wT wOut hm0 hwT0 hwOut0).numInputs = sparseNi m wT :=
  (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0).hIn

@[simp] private lemma sparseRankInCCircuit_numOutputs (m wT wOut : ℕ) (hm0 : m ≠ 0)
    (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    (sparseRankInCCircuit m wT wOut hm0 hwT0 hwOut0).numOutputs = m * wOut :=
  (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0).hOut

def sparseSideSelYSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (t : Fin m) : SC (sparseNi m wT) m :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offRootWit := baseOut + m * m
  let offNonRoot := offRootWit + supStride + m * wDist
  let offNumNonRoot := offNonRoot + m
  let tsOut := offNumNonRoot + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let rankInC := sparseRankInCSC m wT wOut hm0 hwT0 hwOut0
  let eqWOutSC := scOf (eqBitsCircuit wOut)
    (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let tConst := scConst ni wOut (fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))
  scCastOut (mul_one m) (scArray ni 1 m fun y =>
    let ricPair := scShare rankInC tConst
    let eqRank := scPipe ricPair eqWOutSC fun b =>
      if hb : b.1 < wOut then
        ⟨y.1 * wOut + b.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left y.2 hb) (Nat.le_add_right _ wOut)⟩
      else ⟨m * wOut + (b.1 - wOut), Nat.add_lt_add_left (by omega) (m * wOut)⟩
    scPipe (scShare ts eqRank) and1SC fun b =>
      if b.1 = 0 then ⟨offNonRoot + y.1, by dsimp only [tsOut, offNumNonRoot, offNonRoot]; omega⟩
      else ⟨tsOut, by omega⟩)

def sparseSideLetterTSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (t : Fin m) : SC (sparseNi m wT) wOut :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offRootWit := baseOut + m * m
  let offNonRoot := offRootWit + supStride + m * wDist
  let offNumNonRoot := offNonRoot + m
  let tsOut := offNumNonRoot + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let stepLetters := sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0
  let selY := sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t
  let eqWOutSC := scOf (eqBitsCircuit wOut)
    (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let selMWSC := scOf (selectOneHotCircuit m wOut)
    (selectOneHotCircuit_numInputs m wOut) (selectOneHotCircuit_numOutputs m wOut)
  let muxWOutSC := scOf (muxCircuit wOut)
    (muxCircuit_numInputs wOut) (muxCircuit_numOutputs wOut)
  let tConst := scConst ni wOut (fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))
  let fromY := scPipeDirect (scShare selY stepLetters) selMWSC
  let numPair := scShare ts tConst
  let eqNumT := scPipe numPair eqWOutSC fun b =>
    if hb : b.1 < wOut then ⟨offNumNonRoot + b.1, by dsimp only [tsOut, offNumNonRoot]; omega⟩
    else ⟨tsOut + (b.1 - wOut), by omega⟩
  let isRootPos := scPipe (scShare eqNumT ts) and1SC fun b =>
    if b.1 = 0 then ⟨0, by omega⟩
    else ⟨1 + offRootWit, by dsimp only [tsOut, offNumNonRoot, offNonRoot, offRootWit]; omega⟩
  let muxIn := scShare isRootPos (scShare ts fromY)
  scPipe muxIn muxWOutSC fun b =>
    if b.1 = 0 then ⟨0, by omega⟩
    else if hb : b.1 - 1 < wOut then
      ⟨1 + offRootWit + 1 + (b.1 - 1),
        by dsimp only [tsOut, offNumNonRoot, offNonRoot, offRootWit, supStride]; omega⟩
    else ⟨1 + tsOut + (b.1 - 1 - wOut), by omega⟩

def sparseSideLenSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) :
    SC (sparseNi m wT) wOut :=
  let ni := sparseNi m wT
  let wDist := sptW m
  let supStride := 1 + wOut
  let baseOut := m * m + m + m + m * m * supStride
  let offRootWit := baseOut + m * m
  let offNonRoot := offRootWit + supStride + m * wDist
  let offNumNonRoot := offNonRoot + m
  let tsOut := offNumNonRoot + wOut
  let ts : SC ni tsOut := sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0
  let claWOutSC := scOf (claAddCircuit wOut)
    (claAddCircuit_numInputs wOut) (claAddCircuit_numOutputs wOut)
  let zeroPad := scConst ni 1 (fun _ => false)
  let addLen := scPipe (scShare ts zeroPad) claWOutSC fun b =>
    if hb : b.1 < wOut then ⟨offNumNonRoot + b.1, by dsimp only [tsOut, offNumNonRoot]; omega⟩
    else if hbEq : b.1 = wOut then
      ⟨offRootWit, by dsimp only [tsOut, offNumNonRoot, offNonRoot, offRootWit]; omega⟩
    else ⟨tsOut, by omega⟩
  scPipe addLen (scWire wOut wOut id) fun b => ⟨b.1, by omega⟩

def sparseSideWordNonDegSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0)
    (hwOut0 : wOut ≠ 0) : SC (sparseNi m wT) (wOut + m * wOut) :=
  scShare (sparseSideLenSC m wT wOut hm0 hwT0 hwOut0)
    (scArray (sparseNi m wT) wOut m (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0))

def sparseSideWordSC (m wT wOut : ℕ) : SC (sparseNi m wT) (wOut + m * wOut) :=
  let ni := sparseNi m wT
  if hdeg : m = 0 ∨ wT = 0 ∨ wOut = 0 then scConst ni (wOut + m * wOut) (fun _ => false)
  else
    sparseSideWordNonDegSC m wT wOut (fun h => hdeg (Or.inl h))
      (fun h => hdeg (Or.inr (Or.inl h))) (fun h => hdeg (Or.inr (Or.inr h)))

private lemma sparseSideSelYSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (t : Fin m),
      (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  obtain ⟨pr, hpr⟩ := sparseRankInCSC_size
  let B : Polynomial ℕ := pt + pr + Polynomial.C 20 * Polynomial.X + Polynomial.C 20
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT wOut hm0 hwT0 hwOut0 t => ?_⟩
  dsimp only [sparseSideSelYSC]
  rw [scCastOut_size]
  have hts := hpt m wT wOut hm0 hwT0 hwOut0
  have hric := hpr m wT wOut hm0 hwT0 hwOut0
  have heq := eqBitsCircuit_size wOut
  have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
  refine le_trans (scArray_size_le (sparseNi m wT) 1 m _ (B.eval (m + wT + wOut)) fun y => by
    rw [scPipe_size, scShare_size, scPipe_size, scShare_size, scConst_size]
    change _ + (_ + wOut + (eqBitsCircuit wOut).size) + (bitwiseOpCircuit 1 true).size ≤ _
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma sparseSideSelYSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (t : Fin m),
      (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  obtain ⟨cr, hcr⟩ := sparseRankInCSC_depth
  refine ⟨ct + cr + 20, fun m wT wOut hm0 hwT0 hwOut0 t => ?_⟩
  dsimp only [sparseSideSelYSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogW : Nat.log 2 (wOut + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hts := hct m wT wOut hm0 hwT0 hwOut0
  have hric := hcr m wT wOut hm0 hwT0 hwOut0
  have heq := eqBitsCircuit_circuitDepth wOut
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  refine scArray_depth_le _ _ _ _ _ fun y => ?_
  refine le_trans (scPipe_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le
      (c := (ct + cr + 15) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
      (by nlinarith)
      (by refine le_trans (scPipe_depth _ _ _) ?_
          have hsh : (scShare (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0)
              (scConst (sparseNi m wT) wOut fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))).c.circuitDepth ≤
              cr * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
            le_trans (scShare_depth _ _) (max_le hric (by rw [scConst_depth]; exact Nat.zero_le _))
          change _ + 1 + (eqBitsCircuit wOut).circuitDepth ≤ _; nlinarith))) 1) _) ?_
  change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; nlinarith

private lemma sparseSideSelYSC_gen {k : ℕ} (m wT wOut t : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (ht_lt : ∀ n p, t n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (ht : IsLogspaceComputableFn k t) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseSideSelYSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨t n p, ht_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  dsimp only [sparseSideSelYSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let t1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => t n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have ht1 : IsLogspaceComputableFn (k + 1) t1 := isLogspaceComputableFn_weakenLast ht
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hy1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hts1 := sparseTreeInfoSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
    (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1
  have hric1 := sparseRankInCSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
    (fun n q => hwOut_pos n _) hm1 hwT1 hwOut1
  have heqR : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let y := optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)
      (scPipe (scShare (sparseRankInCSC (m1 n q) (wT1 n q) (wOut1 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)) (Nat.ne_of_gt (hwOut_pos n _)))
          (scConst (ni1 n q) (wOut1 n q) (fun b => decide ((t1 n q / 2 ^ b.1) % 2 = 1))))
        (scOf (eqBitsCircuit (wOut1 n q)) (eqBitsCircuit_numInputs (wOut1 n q)) (eqBitsCircuit_numOutputs (wOut1 n q)))
        fun b => if hb : b.1 < wOut1 n q then
            ⟨y.1 * wOut1 n q + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left y.2 hb) (Nat.le_add_right _ (wOut1 n q))⟩
          else ⟨m1 n q * wOut1 n q + (b.1 - wOut1 n q), Nat.add_lt_add_left (by omega) (m1 n q * wOut1 n q)⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _ hric1 (scConstBits_gen ni1 wOut1 t1 hni1 hwOut1 ht1))
      (eqBitsCircuit_hasParamDirectGen wOut1 hwOut1) ?_
    have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
    have hy2 := isLogspaceComputableFn_weakenLast hy1
    have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwOut2)
        (ls_ifLt hb hwOut2 (ls_add (ls_mul hy2 hwOut2) hb)
          (ls_add (ls_mul hm2 hwOut2) (ls_sub hb hwOut2))) (ls_const 0))
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ hts1 heqR)
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm2 := isLogspaceComputableFn_weakenLast hm1
  have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
  have hy2 := isLogspaceComputableFn_weakenLast hy1
  have hb := ls_proj (Fin.last (k + 1))
  have hmm2 := ls_mul hm2 hm2
  have hsup := ls_add (ls_const 1) hwOut2
  have hwD2 := ls_add (ls_log2 (ls_add hm2 (ls_const 2))) (ls_const 1)
  have hoffNR := ls_add (ls_add (ls_add (ls_add (ls_add (ls_add hmm2 hm2) hm2) (ls_mul hmm2 hsup)) hmm2) hsup)
    (ls_mul hm2 hwD2)
  have htsOut := ls_add (ls_add hoffNR hm2) hwOut2
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_add hoffNR hy2) htsOut) (ls_const 0))

private lemma sparseSideLetterTSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (t : Fin m),
      (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0 t).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  obtain ⟨ps, hps⟩ := sparseStepLettersSC_size
  obtain ⟨py, hpy⟩ := sparseSideSelYSC_size
  refine ⟨Polynomial.C 3 * pt + ps + py + Polynomial.C 12 * Polynomial.X ^ 2 +
    Polynomial.C 40 * Polynomial.X + Polynomial.C 30,
    fun m wT wOut hm0 hwT0 hwOut0 t => ?_⟩
  dsimp only [sparseSideLetterTSC]
  rw [scPipe_size, scShare_size, scPipe_size, scShare_size, scPipe_size, scShare_size,
    scConst_size, scShare_size, scPipeDirect_size, scShare_size]
  have hts := hpt m wT wOut hm0 hwT0 hwOut0
  have hsl := hps m wT wOut hm0 hwT0 hwOut0
  have hsy := hpy m wT wOut hm0 hwT0 hwOut0 t
  have heq := eqBitsCircuit_size wOut
  have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
  have hsel := selectOneHotCircuit_size m wOut
  have hmux := muxCircuit_size wOut
  have hsq : m * wOut ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  change _ + wOut + (eqBitsCircuit wOut).size + _ + (bitwiseOpCircuit 1 true).size +
    (_ + (_ + _ + (selectOneHotCircuit m wOut).size)) + (muxCircuit wOut).size ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma sparseSideLetterTSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0) (t : Fin m),
      (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0 t).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  obtain ⟨cs, hcs⟩ := sparseStepLettersSC_depth
  obtain ⟨cy, hcy⟩ := sparseSideSelYSC_depth
  refine ⟨ct + cs + cy + 25, fun m wT wOut hm0 hwT0 hwOut0 t => ?_⟩
  dsimp only [sparseSideLetterTSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogW : Nat.log 2 (wOut + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hts := hct m wT wOut hm0 hwT0 hwOut0
  have hsl := hcs m wT wOut hm0 hwT0 hwOut0
  have hsy := hcy m wT wOut hm0 hwT0 hwOut0 t
  have heq := eqBitsCircuit_circuitDepth wOut
  have ha := bitwiseOpCircuit_circuitDepth 1 true
  have hsel := selectOneHotCircuit_circuitDepth m wOut
  have hmux := muxCircuit_circuitDepth wOut
  refine le_trans (scPipe_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le
      (c := (ct + cs + cy + 16) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
      (by refine le_trans (scPipe_depth _ _ _) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (le_trans (scShare_depth _ _) (max_le
              (c := (ct + 12) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2)
              (by refine le_trans (scPipe_depth _ _ _) ?_
                  have hsh : (scShare (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
                      (scConst (sparseNi m wT) wOut fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))).c.circuitDepth ≤
                      ct * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
                    le_trans (scShare_depth _ _) (max_le hts (by rw [scConst_depth]; exact Nat.zero_le _))
                  change _ + 1 + (eqBitsCircuit wOut).circuitDepth ≤ _; nlinarith)
              (by nlinarith))) 1) _) ?_
          change _ + 1 + (bitwiseOpCircuit 1 true).circuitDepth ≤ _; nlinarith)
      (le_trans (scShare_depth _ _) (max_le (by nlinarith)
        (by refine le_trans (scPipeDirect_depth _ _) ?_
            have hsh : (scShare (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t)
                (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0)).c.circuitDepth ≤
                (cs + cy) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
              le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
            change _ + 1 + (selectOneHotCircuit m wOut).circuitDepth ≤ _; nlinarith))))) 1) _) ?_
  change _ + 1 + (muxCircuit wOut).circuitDepth ≤ _; nlinarith

private lemma sparseSideLetterTSC_gen {k : ℕ} (m wT wOut t : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (ht_lt : ∀ n p, t n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (ht : IsLogspaceComputableFn k t) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseSideLetterTSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))
        ⟨t n p, ht_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  have hts := sparseTreeInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hsl := sparseStepLettersSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hsy := sparseSideSelYSC_gen m wT wOut t hm_pos hwT_pos hwOut_pos ht_lt hm hwT hwOut ht
  have hfromY := scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (selectOneHotCircuit (m n p) (wOut n p))
      (selectOneHotCircuit_numInputs (m n p) (wOut n p)) (selectOneHotCircuit_numOutputs (m n p) (wOut n p)))
    (scShare_hasParamDirectGen _ _ hsy hsl)
    (selectOneHotCircuit_hasParamDirectGen m wOut hm hwOut)
  have htC := scConstBits_gen ni wOut t hni hwOut ht
  have heqNumT : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (scShare (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
          (scConst (ni n p) (wOut n p) (fun b => decide ((t n p / 2 ^ b.1) % 2 = 1))))
        (scOf (eqBitsCircuit (wOut n p)) (eqBitsCircuit_numInputs (wOut n p)) (eqBitsCircuit_numOutputs (wOut n p)))
        fun b => if hb : b.1 < wOut n p then
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              m n p * sptW (m n p) + m n p + b.1,
              by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
          else ⟨sparseTreeOut (m n p) (wOut n p) + (b.1 - wOut n p), by omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hts htC)
      (eqBitsCircuit_hasParamDirectGen wOut hwOut) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hb := ls_proj (Fin.last k)
    have hmm1 := ls_mul hm1 hm1
    have hsup := ls_add (ls_const 1) hwOut1
    have hwD1 := ls_add (ls_log2 (ls_add hm1 (ls_const 2))) (ls_const 1)
    have hoffNum := ls_add (ls_add (ls_add (ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1) hsup)
      (ls_mul hm1 hwD1)) hm1
    have htsOut := ls_add hoffNum hwOut1
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwOut1)
        (ls_ifLt hb hwOut1 (ls_add hoffNum hb) (ls_add htsOut (ls_sub hb hwOut1))) (ls_const 0))
  have hisRoot : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (scShare (scPipe (scShare (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
              (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
            (scConst (ni n p) (wOut n p) (fun b => decide ((t n p / 2 ^ b.1) % 2 = 1))))
          (scOf (eqBitsCircuit (wOut n p)) (eqBitsCircuit_numInputs (wOut n p)) (eqBitsCircuit_numOutputs (wOut n p)))
          fun b => if hb : b.1 < wOut n p then
              ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
                m n p * sptW (m n p) + m n p + b.1,
                by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
            else ⟨sparseTreeOut (m n p) (wOut n p) + (b.1 - wOut n p), by omega⟩)
          (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))))
        (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
        fun b => if b.1 = 0 then ⟨0, by omega⟩
          else ⟨1 + (m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p),
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ heqNumT hts)
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hb := ls_proj (Fin.last k)
    have hmm1 := ls_mul hm1 hm1
    have hsup := ls_add (ls_const 1) hwOut1
    have hoffRW := ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_const 0) (ls_add (ls_const 1) hoffRW)) (ls_const 0))
  dsimp only [sparseSideLetterTSC]
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ hisRoot (scShare_hasParamDirectGen _ _ hts hfromY))
    (muxCircuit_hasParamDirectGen wOut hwOut) ?_
  have hm1 := isLogspaceComputableFn_weakenLast hm
  have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hb := ls_proj (Fin.last k)
  have hmm1 := ls_mul hm1 hm1
  have hsup := ls_add (ls_const 1) hwOut1
  have hwD1 := ls_add (ls_log2 (ls_add hm1 (ls_const 2))) (ls_const 1)
  have hoffRW := ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1
  have htsOut := ls_add (ls_add (ls_add (ls_add hoffRW hsup) (ls_mul hm1 hwD1)) hm1) hwOut1
  have hbm1 := ls_sub hb (ls_const 1)
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_add (ls_const 1) (ls_mul (ls_const 2) hwOut1))
      (ls_ifEq hb (ls_const 0) (ls_const 0)
        (ls_ifLt hbm1 hwOut1
          (ls_add (ls_add (ls_add (ls_const 1) hoffRW) (ls_const 1)) hbm1)
          (ls_add (ls_add (ls_const 1) htsOut) (ls_sub hbm1 hwOut1))))
      (ls_const 0))

private lemma sparseSideLenSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseSideLenSC m wT wOut hm0 hwT0 hwOut0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pt, hpt⟩ := sparseTreeInfoSC_size
  obtain ⟨pc, hpc⟩ := claAddCircuit_correct_and_uniform.2.2.1
  refine ⟨pt + pc + Polynomial.X + Polynomial.C 4, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseSideLenSC]
  rw [scPipe_size, scWire_size, scPipe_size, scShare_size, scConst_size]
  have hts := hpt m wT wOut hm0 hwT0 hwOut0
  have hcla : (claAddCircuit wOut).size ≤ pc.eval (m + wT + wOut) :=
    le_trans (hpc wOut) (nat_poly_eval_mono pc (by omega))
  change _ + 1 + (claAddCircuit wOut).size + wOut ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega

private lemma sparseSideLenSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0),
      (sparseSideLenSC m wT wOut hm0 hwT0 hwOut0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ct, hct⟩ := sparseTreeInfoSC_depth
  obtain ⟨cc, hcc⟩ := claAddCircuit_correct_and_uniform.2.2.2
  refine ⟨ct + cc + 6, fun m wT wOut hm0 hwT0 hwOut0 => ?_⟩
  dsimp only [sparseSideLenSC]
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogW : Nat.log 2 (wOut + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hts := hct m wT wOut hm0 hwT0 hwOut0
  have hcla := hcc wOut
  refine le_trans (scPipe_depth _ _ _) ?_
  rw [scWire_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) 0) ?_
  have hsh : (scShare (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
      (scConst (sparseNi m wT) 1 fun _ => false)).c.circuitDepth ≤
      ct * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
    le_trans (scShare_depth _ _) (max_le hts (by rw [scConst_depth]; exact Nat.zero_le _))
  change _ + 1 + (claAddCircuit wOut).circuitDepth + 1 + 0 ≤ _; nlinarith

private lemma sparseSideLenSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (hwOut_pos : ∀ n p, 0 < wOut n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (sparseSideLenSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  have hts := sparseTreeInfoSC_gen m wT wOut hm_pos hwT_pos hwOut_pos hm hwT hwOut
  have hzero : HasParamDirectCircuitGen k (fun n p => (scConst (ni n p) 1 (fun _ => false)).c) :=
    scConst_gen ni (fun _ _ => 1) _ hni (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | contradiction) (ls_const 0))
  have hadd : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (scShare (sparseTreeInfoSC (m n p) (wT n p) (wOut n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) (Nat.ne_of_gt (hwOut_pos n p)))
          (scConst (ni n p) 1 (fun _ => false)))
        (scOf (claAddCircuit (wOut n p)) (claAddCircuit_numInputs (wOut n p)) (claAddCircuit_numOutputs (wOut n p)))
        fun b => if hb : b.1 < wOut n p then
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p + (1 + wOut n p) +
              m n p * sptW (m n p) + m n p + b.1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
          else if hbEq : b.1 = wOut n p then
            ⟨m n p * m n p + m n p + m n p + m n p * m n p * (1 + wOut n p) + m n p * m n p,
              by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
          else ⟨sparseTreeOut (m n p) (wOut n p), by omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hts hzero)
      (claAddCircuit_hasParamDirectGen_param wOut hwOut) ?_
    have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
    have hb := ls_proj (Fin.last k)
    have hmm1 := ls_mul hm1 hm1
    have hsup := ls_add (ls_const 1) hwOut1
    have hwD1 := ls_add (ls_log2 (ls_add hm1 (ls_const 2))) (ls_const 1)
    have hoffRW := ls_add (ls_add (ls_add (ls_add hmm1 hm1) hm1) (ls_mul hmm1 hsup)) hmm1
    have hoffNum := ls_add (ls_add (ls_add hoffRW hsup) (ls_mul hm1 hwD1)) hm1
    have htsOut := ls_add hoffNum hwOut1
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_mul (ls_const 2) hwOut1)
        (ls_ifLt hb hwOut1 (ls_add hoffNum hb) (ls_ifEq hb hwOut1 hoffRW htsOut)) (ls_const 0))
  dsimp only [sparseSideLenSC]
  refine scPipe_hasParamDirectGen _ _ _ hadd (scWireId_gen wOut hwOut) ?_
  have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hb := ls_proj (Fin.last k)
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb hwOut1 hb (ls_const 0))

/-- Circuit realization of `buildSparsePrimalWord`:
inputs (`inC : m`, `isCol : m`, `isRow : m`, `colRepMat : m*m`, `rowRepMat : m*m`, `T : m*m*wT`),
outputs `(wordLen : wOut bits, letters : m * wOut bits)`. -/
def sparseSideWordCircuit (m wT wOut : ℕ) : BoolCircuit :=
  (sparseSideWordSC m wT wOut).c

@[simp] lemma sparseSideWordCircuit_numInputs (m wT wOut : ℕ) :
    (sparseSideWordCircuit m wT wOut).numInputs =
      m + m + m + m * m + m * m + m * m * wT :=
  (sparseSideWordSC m wT wOut).hIn

@[simp] lemma sparseSideWordCircuit_numOutputs (m wT wOut : ℕ) :
    (sparseSideWordCircuit m wT wOut).numOutputs = wOut + m * wOut :=
  (sparseSideWordSC m wT wOut).hOut

private lemma sparseSideWordCircuit_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut,
      (sparseSideWordCircuit m wT wOut).size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pl, hpl⟩ := sparseSideLenSC_size
  obtain ⟨pt, hpt⟩ := sparseSideLetterTSC_size
  refine ⟨pl + Polynomial.X * (pt + Polynomial.C 1) + Polynomial.X ^ 2 + Polynomial.X, fun m wT wOut => ?_⟩
  dsimp only [sparseSideWordCircuit, sparseSideWordSC]
  split_ifs with hdeg
  · rw [scConst_size]
    have hsq : m * wOut ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    omega
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    dsimp only [sparseSideWordNonDegSC]
    rw [scShare_size]
    have h1 := hpl m wT wOut hm0 hwT0 hwOut0
    refine le_trans (Nat.add_le_add_left
      (scArray_size_le (sparseNi m wT) wOut m _ (pt.eval (m + wT + wOut))
        (fun t => hpt m wT wOut hm0 hwT0 hwOut0 t)) _) ?_
    have hmul : m * (pt.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (pt.eval (m + wT + wOut) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    omega

private lemma sparseSideWordCircuit_depth :
    ∃ c : ℕ, ∀ m wT wOut,
      (sparseSideWordCircuit m wT wOut).circuitDepth ≤ c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cl, hcl⟩ := sparseSideLenSC_depth
  obtain ⟨ct, hct⟩ := sparseSideLetterTSC_depth
  refine ⟨max cl ct, fun m wT wOut => ?_⟩
  dsimp only [sparseSideWordCircuit, sparseSideWordSC]
  split_ifs with hdeg
  · rw [scConst_depth]; exact Nat.zero_le _
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    dsimp only [sparseSideWordNonDegSC]
    refine le_trans (scShare_depth _ _) (max_le ?_ ?_)
    · exact le_trans (hcl m wT wOut hm0 hwT0 hwOut0) (Nat.mul_le_mul_right _ (le_max_left _ _))
    · refine scArray_depth_le _ _ _ _ _ fun t => ?_
      exact le_trans (hct m wT wOut hm0 hwT0 hwOut0 t) (Nat.mul_le_mul_right _ (le_max_right _ _))

private lemma sparseSideWordSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut2 : 2 < 2 ^ wOut)
    (T : Fin m → Fin m → ℚ) (colRep rowRep : Fin m → Fin m) (isCol isRow inC : Fin m → Bool)
    (x : Fin (sparseNi m wT) → Bool)
    (hs : SparseInputSpec T colRep rowRep isCol isRow inC x)
    (hrow : ∃ i : Fin m, isRow i = true) :
    let w := buildSparsePrimalWord T colRep rowRep isCol isRow inC
    w.length ≤ m ∧
    bitsToNat (fun b : Fin wOut => scEval (sparseSideWordSC m wT wOut) x ⟨b.1, by omega⟩) = w.length ∧
    ∀ (t : Fin m) (ht : t.1 < w.length),
      bitsToNat (fun b : Fin wOut => scEval (sparseSideWordSC m wT wOut) x
        ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) = (w[t.1]'ht).1 := by
  intro w
  have hfb_some : ((List.finRange m).find? fun i => isRow i).isSome := by
    rw [List.find?_isSome]; obtain ⟨i, hi⟩ := hrow; exact ⟨i, List.mem_finRange i, hi⟩
  obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp hfb_some
  have hndeg : ¬ (m = 0 ∨ wT = 0 ∨ wOut = 0) := by omega
  have hts := sparseTreeInfoSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hsl := sparseStepLettersSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  have hric := sparseRankInCSC_eval hm0 hwT0 hwOut0 hwOut hwOut2 T colRep rowRep isCol isRow inC x hs fb hfb
  let adj := rowDigraphAdj T colRep rowRep isCol isRow inC
  let rInfo := sparseRootInfo T colRep rowRep isCol isRow inC fb
  let r := rInfo.1
  let rw? := rInfo.2
  let nonRootRows := (List.finRange m).filter fun y => isRow y && decide (y ≠ r)
  let lt (a b : Fin m) : Prop :=
    rowDist adj r b < rowDist adj r a ∨ (rowDist adj r a = rowDist adj r b ∧ a.1 < b.1)
  let sortedRows := nonRootRows.insertionSort fun a b =>
    rowDist adj r b < rowDist adj r a || (rowDist adj r a = rowDist adj r b && a.1 ≤ b.1)
  have hsort_eq : sortedRows = nonRootRows.insertionSort (fun a b => decide (lt a b ∨ a = b)) := by
    dsimp only [sortedRows, lt]
    congr 1; funext a b; apply propext
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨heq, hle⟩)
      · exact Or.inl (Or.inl h)
      · rcases eq_or_lt_of_le hle with hval | hlt
        · exact Or.inr (Fin.ext hval)
        · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · rintro ((h | ⟨heq, hlt⟩) | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨heq, Nat.le_of_lt hlt⟩
      · exact Or.inr ⟨rfl, le_rfl⟩
  have hsort := insertionSort_getElem_iff_rank lt
    (fun a h => by rcases h with h | ⟨_, h⟩ <;> omega)
    (fun a b c h1 h2 => by rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩ <;>
      first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩)
    (fun a b hab => by
      rcases lt_trichotomy (rowDist adj r a) (rowDist adj r b) with h1 | h1 | h1
      · exact Or.inr (Or.inl h1)
      · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        rcases lt_or_gt_of_ne hne with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inl (Or.inl h1))
    nonRootRows ((List.nodup_finRange m).filter _)
  dsimp only at hsort
  rw [← hsort_eq] at hsort
  have hw_eq : w = sortedRows.map (sparseStepLetter T colRep rowRep isCol isRow inC fb) ++ rw?.toList := by
    dsimp only [w, buildSparsePrimalWord]
    rw [hfb]; rfl
  have hisRow_r : isRow r = true := by
    dsimp only [r, rInfo, sparseRootInfo]
    cases hc : (List.finRange m).find? fun j => isCol j && decide (((List.finRange m).filter fun i => isRow i && decide (T i j ≠ 0)).length = 1) with
    | none => exact ((find?_finRange_eq_some_iff isRow fb).mp hfb).1
    | some j0 =>
      dsimp only
      cases hr : (List.finRange m).find? fun i => isRow i && decide (T i j0 ≠ 0) with
      | none => exact ((find?_finRange_eq_some_iff isRow fb).mp hfb).1
      | some r0 =>
        have := ((find?_finRange_eq_some_iff _ r0).mp hr).1
        simp only [Bool.and_eq_true] at this; exact this.1
  have hnr_lt_m : nonRootRows.length < m := by
    have hcard : nonRootRows.length = (Finset.univ.filter fun y : Fin m => isRow y = true ∧ y ≠ r).card := by
      dsimp only [nonRootRows]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1; ext y; simp
    rw [hcard]
    have hss : (Finset.univ.filter fun y : Fin m => isRow y = true ∧ y ≠ r) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have : r ∈ Finset.univ.filter fun y : Fin m => isRow y = true ∧ y ≠ r := by rw [heq]; exact Finset.mem_univ r
      simp at this
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  have hrw_len : rw?.toList.length ≤ 1 := by cases rw? <;> simp
  have hw_len_eq : w.length = nonRootRows.length + rw?.toList.length := by
    rw [hw_eq, List.length_append, List.length_map, hsort.1]
  have hw_le_m : w.length ≤ m := by omega
  have hlen_eval : bitsToNat (fun b : Fin wOut => scEval (sparseSideWordSC m wT wOut) x ⟨b.1, by omega⟩) = w.length := by
    have hbits : (fun b : Fin wOut => scEval (sparseSideWordSC m wT wOut) x ⟨b.1, by omega⟩) =
        fun b : Fin wOut => scEval (sparseSideLenSC m wT wOut hm0 hwT0 hwOut0) x b := by
      funext b
      dsimp only [sparseSideWordSC]
      rw [dif_neg hndeg]
      dsimp only [sparseSideWordNonDegSC]
      rw [scEval_scShare_left _ _ _ _ b.2]
    rw [hbits]
    dsimp only [sparseSideLenSC]
    simp_rw [scEval_scPipe, scEval_scWire, id_eq]
    let xAdd : Fin (2 * wOut) → Bool := fun b =>
      scEval (scShare (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) (scConst (sparseNi m wT) 1 fun _ => false)) x
        (if hb : b.1 < wOut then
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + m + b.1,
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else if hb0 : b.1 = wOut then
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m,
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else ⟨sparseTreeOut m wOut, by omega⟩)
    have htrunc := bitsToNat_trunc (Nat.le_succ wOut)
      (fun i : Fin (wOut + 1) => scEval (scOf (claAddCircuit wOut)
        (claAddCircuit_numInputs wOut) (claAddCircuit_numOutputs wOut)) xAdd i)
    rw [scEval_claAdd] at htrunc
    have hL : bitsToNat (fun i : Fin wOut => xAdd ⟨i.1, by omega⟩) = nonRootRows.length := by
      rw [← hts.2.2.2.2.2.2.2.2.2]
      congr 1; funext i
      dsimp only [xAdd]
      rw [dif_pos i.2, scEval_scShare_left _ _ _ _ (by dsimp only [sparseTreeOut, sparseBaseOut]; omega)]
    have hR : bitsToNat (fun i : Fin wOut => xAdd ⟨wOut + i.1, by omega⟩) = rw?.toList.length := by
      have hbitR : (fun i : Fin wOut => xAdd ⟨wOut + i.1, by omega⟩) =
          fun i : Fin wOut => if i.1 = 0 then rw?.isSome else false := by
        funext i
        dsimp only [xAdd]
        rw [dif_neg (by omega)]
        by_cases hi0 : i.1 = 0
        · rw [dif_pos (by omega), if_pos hi0,
            scEval_scShare_left _ _ _ _ (by dsimp only [sparseTreeOut, sparseBaseOut]; omega)]
          exact hts.2.2.2.2.2.1
        · rw [dif_neg (by omega), if_neg hi0,
            scEval_scShare_right _ _ _ _ (by omega), scEval_scConst]
      rw [hbitR]
      cases hrw : rw? with
      | none => simp [bitsToNat]
      | some k =>
        simp only [Option.isSome_some, Option.toList_some, List.length_singleton]
        have h1 : (fun i : Fin wOut => if i.1 = 0 then true else false) = fun i : Fin wOut => decide ((1 / 2 ^ i.1) % 2 = 1) := by
          funext i; cases hi : i.1 with
          | zero => simp
          | succ j =>
            have : 1 < 2 ^ (j + 1) := by have := Nat.one_le_pow j 2 (by decide); rw [pow_succ]; omega
            simp [Nat.div_eq_of_lt this]
        rw [h1]; exact bitsToNat_encode 1 (by omega)
    rw [hL, hR, ← hw_len_eq, Nat.mod_eq_of_lt (lt_of_le_of_lt hw_le_m hwOut)] at htrunc
    exact htrunc
  refine ⟨hw_le_m, hlen_eval, fun t ht => ?_⟩
  have hbits : (fun b : Fin wOut => scEval (sparseSideWordSC m wT wOut) x
      ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) =
      fun b : Fin wOut => scEval (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0 t) x b := by
    funext b
    dsimp only [sparseSideWordSC]
    rw [dif_neg hndeg]
    dsimp only [sparseSideWordNonDegSC]
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨wOut + t.1 * wOut + b.1 - wOut, by have := mul_add_lt_mul_left t.2 b.2; omega⟩ : Fin (m * wOut)) =
        ⟨t.1 * wOut + b.1, mul_add_lt_mul_left t.2 b.2⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub, scEval_scArray_w (Nat.pos_of_ne_zero hwOut0)]
  rw [hbits]
  have hisRoot_iff : scEval (scPipe (scShare (scPipe (scShare (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
        (scConst (sparseNi m wT) wOut fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1)))
      (scOf (eqBitsCircuit wOut) (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut))
      fun b => if hb : b.1 < wOut then
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + m + b.1,
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
        else ⟨sparseTreeOut m wOut + (b.1 - wOut), by omega⟩)
      (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0))
      (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      fun b => if b.1 = 0 then ⟨0, by omega⟩
        else ⟨1 + (m * m + m + m + m * m * (1 + wOut) + m * m),
          by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩) x ⟨0, by decide⟩ = true ↔
      nonRootRows.length = t.1 ∧ rw?.isSome = true := by
    rw [scEval_scPipe, scEval_and1, Bool.and_eq_true]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by omega)]
    rw [scEval_scPipe, scEval_eqBits_nat]
    let xEq0 := scShare (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0)
      (scConst (sparseNi m wT) wOut fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))
    let wEq0 : Fin (2 * wOut) → Fin (sparseTreeOut m wOut + wOut) := fun b =>
      if hb : b.1 < wOut then
        ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + wOut) + m * sptW m + m + b.1,
          by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩
      else ⟨sparseTreeOut m wOut + (b.1 - wOut), by omega⟩
    have hL : bitsToNat (fun b : Fin wOut => scEval xEq0 x (wEq0 ⟨b.1, by omega⟩)) = nonRootRows.length := by
      rw [← hts.2.2.2.2.2.2.2.2.2]; congr 1; funext b
      dsimp only [xEq0, wEq0]
      rw [dif_pos b.2, scEval_scShare_left _ _ _ _ (by dsimp only [sparseTreeOut, sparseBaseOut]; omega)]
    have hR : bitsToNat (fun b : Fin wOut => scEval xEq0 x (wEq0 ⟨wOut + b.1, by omega⟩)) = t.1 := by
      have heq : (fun b : Fin wOut => scEval xEq0 x (wEq0 ⟨wOut + b.1, by omega⟩)) =
          fun b : Fin wOut => decide ((t.1 / 2 ^ b.1) % 2 = 1) := by
        funext b; dsimp only [xEq0, wEq0]
        rw [dif_neg (by omega), scEval_scShare_right _ _ _ _ (by omega), scEval_scConst]
        congr 1; simp [Nat.add_sub_cancel_left]
      rw [heq]; exact bitsToNat_encode t.1 (lt_trans t.2 hwOut)
    have hrw0 : scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨1 + (m * m + m + m + m * m * (1 + wOut) + m * m) - 1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ =
        rw?.isSome := by
      have : (⟨1 + (m * m + m + m + m * m * (1 + wOut) + m * m) - 1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ :
          Fin (sparseTreeOut m wOut)) = ⟨m * m + m + m + m * m * (1 + wOut) + m * m,
          by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this]; exact hts.2.2.2.2.2.1
    change (bitsToNat (fun b : Fin wOut => scEval xEq0 x (wEq0 ⟨b.1, by omega⟩)) =
      bitsToNat (fun b : Fin wOut => scEval xEq0 x (wEq0 ⟨wOut + b.1, by omega⟩)) ∧
      scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
        ⟨1 + (m * m + m + m + m * m * (1 + wOut) + m * m) - 1, by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ = true) ↔ _
    rw [hL, hR, hrw0]
  have hselY_iff : ∀ y : Fin m, scEval (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t) x y = true ↔
      y ∈ nonRootRows ∧
        (nonRootRows.filter fun a => decide (lt a y)).length = t.1 := by
    intro y
    dsimp only [sparseSideSelYSC]
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipe, scEval_and1, Bool.and_eq_true]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    rw [scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_right _ _ _ _ (by omega)]
    rw [hts.2.2.2.2.2.2.2.2.1 y]
    have h0sub : (⟨sparseTreeOut m wOut - sparseTreeOut m wOut, by omega⟩ : Fin 1) = ⟨0, by decide⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h0sub]
    rw [scEval_scPipe, scEval_eqBits_nat]
    let xEq := scShare (sparseRankInCSC m wT wOut hm0 hwT0 hwOut0)
      (scConst (sparseNi m wT) wOut fun b => decide ((t.1 / 2 ^ b.1) % 2 = 1))
    let wEq : Fin (2 * wOut) → Fin (m * wOut + wOut) := fun b =>
      if hb : b.1 < wOut then ⟨y.1 * wOut + b.1, by have := mul_add_lt_mul_left y.2 hb; omega⟩
      else ⟨m * wOut + (b.1 - wOut), by omega⟩
    have hL : bitsToNat (fun b : Fin wOut => scEval xEq x (wEq ⟨b.1, by omega⟩)) =
        (nonRootRows.filter fun a => decide (lt a y)).length := by
      rw [← hric y]; congr 1; funext b
      dsimp only [xEq, wEq]
      rw [dif_pos b.2, scEval_scShare_left _ _ _ _ (mul_add_lt_mul_left y.2 b.2)]
    have hR : bitsToNat (fun b : Fin wOut => scEval xEq x (wEq ⟨wOut + b.1, by omega⟩)) = t.1 := by
      have heq : (fun b : Fin wOut => scEval xEq x (wEq ⟨wOut + b.1, by omega⟩)) =
          fun b : Fin wOut => decide ((t.1 / 2 ^ b.1) % 2 = 1) := by
        funext b; dsimp only [xEq, wEq]
        rw [dif_neg (by omega), scEval_scShare_right _ _ _ _ (by omega), scEval_scConst]
        congr 1; simp
      rw [heq]; exact bitsToNat_encode t.1 (lt_trans t.2 hwOut)
    change ((isRow y && decide (y ≠ r)) = true ∧
      bitsToNat (fun b : Fin wOut => scEval xEq x (wEq ⟨b.1, by omega⟩)) =
        bitsToNat (fun b : Fin wOut => scEval xEq x (wEq ⟨wOut + b.1, by omega⟩))) ↔ _
    rw [hL, hR]
    simp [nonRootRows]
  by_cases hlt_s : t.1 < sortedRows.length
  · have hlt_nr : t.1 < nonRootRows.length := hsort.1 ▸ hlt_s
    have hisR_f := Bool.eq_false_iff.mpr fun htR => by have := (hisRoot_iff.mp htR).1; omega
    let y0 : Fin m := sortedRows[t.1]'hlt_s
    have hy0_sel : scEval (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t) x y0 = true :=
      (hselY_iff y0).mpr ((hsort.2.2 t.1 hlt_s y0).mp rfl)
    have hy0_uniq : ∀ y : Fin m, scEval (sparseSideSelYSC m wT wOut hm0 hwT0 hwOut0 t) x y = true → y = y0 :=
      fun y hy => ((hsort.2.2 t.1 hlt_s y).mpr ((hselY_iff y).mp hy)).symm
    have hletter_bits : (fun b : Fin wOut => scEval (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0 t) x b) =
        fun b : Fin wOut => scEval (sparseStepLettersSC m wT wOut hm0 hwT0 hwOut0) x
          ⟨y0.1 * wOut + b.1, mul_add_lt_mul_left y0.2 b.2⟩ := by
      funext b
      dsimp only [sparseSideLetterTSC]
      rw [scEval_scPipe, scEval_mux]
      simp only [↓reduceIte, ↓reduceDIte, show ¬ (1 + wOut + b.1 = 0) by omega,
        show ¬ (1 + wOut + b.1 - 1 < wOut) by omega, show (1 + wOut + b.1 - 1 - wOut) = b.1 by omega]
      rw [scEval_scShare_left _ _ _ _ (by decide), hisR_f, if_neg Bool.false_ne_true]
      have hge1 : 1 ≤ 1 + sparseTreeOut m wOut + b.1 := by omega
      change scEval _ x ⟨1 + sparseTreeOut m wOut + b.1, _⟩ = _
      rw [scEval_scShare_right _ _ _ _ hge1]
      rw [show (⟨1 + sparseTreeOut m wOut + b.1 - 1, by omega⟩ : Fin (sparseTreeOut m wOut + wOut)) =
          ⟨sparseTreeOut m wOut + b.1, by omega⟩ from Fin.ext (by dsimp only; omega)]
      have hge2 : sparseTreeOut m wOut ≤ sparseTreeOut m wOut + b.1 := by omega
      rw [scEval_scShare_right _ _ _ _ hge2]
      rw [show (⟨sparseTreeOut m wOut + b.1 - sparseTreeOut m wOut, by omega⟩ : Fin wOut) = b from
        Fin.ext (by dsimp only; omega)]
      rw [scEval_scPipeDirect]
      rw [scEval_selOH_unique m wOut _ y0
        (by rw [scEval_scShare_left _ _ _ _ y0.2]; exact hy0_sel)
        (fun y hy => by rw [scEval_scShare_left _ _ _ _ y.2] at hy; exact hy0_uniq y hy) b]
      have hge3 : m ≤ m + y0.1 * wOut + b.1 := by omega
      rw [scEval_scShare_right _ _ _ _ hge3]
      congr 1; ext; dsimp only; omega
    rw [hletter_bits, hsl y0]
    have hget : (w[t.1]'ht) = sparseStepLetter T colRep rowRep isCol isRow inC fb y0 := by
      have hw_get : (w[t.1]'ht) =
          (sortedRows.map (sparseStepLetter T colRep rowRep isCol isRow inC fb) ++ rw?.toList)[t.1]'(by rw [← hw_eq]; exact ht) := by
        congr 1
      rw [hw_get, List.getElem_append_left (by simp [hlt_s]), List.getElem_map]
    rw [hget]
  · have ht_eq : t.1 = nonRootRows.length := by rw [hw_len_eq] at ht; omega
    have hrw_some : rw?.isSome = true := by
      cases hrw : rw? with
      | none => rw [hw_len_eq, hrw] at ht; simp at ht; omega
      | some _ => rfl
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hrw_some
    have hisR_t := hisRoot_iff.mpr ⟨ht_eq.symm, hrw_some⟩
    have hletter_bits : (fun b : Fin wOut => scEval (sparseSideLetterTSC m wT wOut hm0 hwT0 hwOut0 t) x b) =
        fun b : Fin wOut => scEval (sparseTreeInfoSC m wT wOut hm0 hwT0 hwOut0) x
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + b.1),
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := by
      funext b
      dsimp only [sparseSideLetterTSC]
      rw [scEval_scPipe, scEval_mux]
      simp only [↓reduceIte, show ¬ (1 + b.1 = 0) by omega, show 1 + b.1 - 1 = b.1 by omega, b.2, ↓reduceDIte]
      rw [scEval_scShare_left _ _ _ _ (by decide), hisR_t, if_pos rfl]
      rw [scEval_scShare_right _ _ _ _ (by omega)]
      have hidx1 : (⟨1 + (m * m + m + m + m * m * (1 + wOut) + m * m) + 1 + b.1 - 1,
          by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ : Fin (sparseTreeOut m wOut + wOut)) =
          ⟨m * m + m + m + m * m * (1 + wOut) + m * m + (1 + b.1),
            by dsimp only [sparseTreeOut, sparseBaseOut]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hlt_tr : m * m + m + m + m * m * (1 + wOut) + m * m + (1 + b.1) < sparseTreeOut m wOut := by
        dsimp only [sparseTreeOut, sparseBaseOut]; omega
      rw [hidx1, scEval_scShare_left _ _ _ _ hlt_tr]
    rw [hletter_bits, hts.2.2.2.2.2.2.1]
    have hk' : rInfo.2 = some k := hk
    rw [hk', Option.elim_some]
    have hget : (w[t.1]'ht) = k := by
      have hw_get : (w[t.1]'ht) =
          (sortedRows.map (sparseStepLetter T colRep rowRep isCol isRow inC fb) ++ rw?.toList)[t.1]'(by rw [← hw_eq]; exact ht) := by
        congr 1
      rw [hw_get, List.getElem_append_right (by simp [hsort.1, ht_eq])]
      simp [hk, hsort.1, ht_eq]
    rw [hget]

private lemma sparseSideWordCircuit_hasParamDirectGen {k : ℕ}
    (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => sparseSideWordCircuit (m n p) (wT n p) (wOut n p)) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (m n p) (wT n p)
  let no : ℕ → (Fin k → ℕ) → ℕ := fun n p => wOut n p + m n p * wOut n p
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm hm) hm) (ls_mul hm hm)) (ls_mul hm hm))
      (ls_mul (ls_mul hm hm) hwT)
  have hno : IsLogspaceComputableFn k no := ls_add hwOut (ls_mul hm hwOut)
  have hdeg_gen : HasParamDirectCircuitGen k (fun n p => (scConst (ni n p) (no n p) (fun _ => false)).c) :=
    scConst_gen ni no _ hni hno
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | contradiction) (ls_const 0))
  let mNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (m n p)
  let wTNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (wT n p)
  let wOutNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (wOut n p)
  have hmNZ : IsLogspaceComputableFn k mNZ := ls_optNZ hm
  have hwTNZ : IsLogspaceComputableFn k wTNZ := ls_optNZ hwT
  have hwOutNZ : IsLogspaceComputableFn k wOutNZ := ls_optNZ hwOut
  have hnondeg_gen : HasParamDirectCircuitGen k (fun n p =>
      (sparseSideWordNonDegSC (mNZ n p) (wTNZ n p) (wOutNZ n p)
        (Nat.ne_of_gt (optNZ_pos _)) (Nat.ne_of_gt (optNZ_pos _)) (Nat.ne_of_gt (optNZ_pos _))).c) := by
    let niNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => sparseNi (mNZ n p) (wTNZ n p)
    have hniNZ : IsLogspaceComputableFn k niNZ :=
      ls_add (ls_add (ls_add (ls_add (ls_add hmNZ hmNZ) hmNZ) (ls_mul hmNZ hmNZ)) (ls_mul hmNZ hmNZ))
        (ls_mul (ls_mul hmNZ hmNZ) hwTNZ)
    dsimp only [sparseSideWordNonDegSC]
    refine scShare_hasParamDirectGen _ _
      (sparseSideLenSC_gen mNZ wTNZ wOutNZ (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _)
        (fun _ _ => optNZ_pos _) hmNZ hwTNZ hwOutNZ)
      (scArray_gen_clamped niNZ wOutNZ mNZ (fun _ _ => optNZ_pos _) _ hniNZ hwOutNZ hmNZ ?_)
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mNZ n fun a => q a.castSucc
    let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wTNZ n fun a => q a.castSucc
    let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOutNZ n fun a => q a.castSucc
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hmNZ
    have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwTNZ
    have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOutNZ
    have ht1 := ls_optFin (fun _ _ => optNZ_pos _) (ls_proj (Fin.last k)) hm1
    exact sparseSideLetterTSC_gen m1 wT1 wOut1
      (fun n q => (optFin (q (Fin.last k)) (m1 n q) (optNZ_pos _)).1)
      (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _)
      (fun n q => (optFin (q (Fin.last k)) (m1 n q) (optNZ_pos _)).2)
      hm1 hwT1 hwOut1 ht1
  have hcond : IsLogspaceComputableFn k (fun n p => m n p * wT n p * wOut n p) :=
    ls_mul (ls_mul hm hwT) hwOut
  have hite := hasParamDirectCircuitGen_ite (fun n p => m n p * wT n p * wOut n p)
    _ _ hcond hdeg_gen hnondeg_gen
  refine hasParamDirectCircuitGen_congr (fun n p => ?_) hite
  dsimp only [sparseSideWordCircuit, sparseSideWordSC]
  by_cases hdeg : m n p = 0 ∨ wT n p = 0 ∨ wOut n p = 0
  · have hmul0 : m n p * wT n p * wOut n p = 0 := by
      rcases hdeg with h | h | h <;> simp [h]
    rw [if_pos hmul0, dif_pos hdeg]
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    have hmulne : m n p * wT n p * wOut n p ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero hm0 hwT0) hwOut0
    rw [if_neg hmulne, dif_neg (by omega)]
    have hfn : ∀ a b c ha hb hc a' b' c' ha' hb' hc', a = a' → b = b' → c = c' →
        (sparseSideWordNonDegSC a b c ha hb hc).c = (sparseSideWordNonDegSC a' b' c' ha' hb' hc').c := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
    exact hfn _ _ _ _ _ _ _ _ _ _ _ _ (optNZ_eq_self hm0) (optNZ_eq_self hwT0) (optNZ_eq_self hwOut0)

/-- Component optimal-word circuit for a single SCC represented by `r : Fin m`:
inputs `(isId : m, T_num : m*m*wT, inC : m)` -> `(wordLen : wOut, letters : m*wOut)`. -/
@[reducible] def compNi (m wT : ℕ) : ℕ :=
  m + m * m * wT + m

@[reducible] def compSparseInOut (m : ℕ) : ℕ :=
  m + m + m + m * m + m * m

def compActiveInCSC (m wT : ℕ) : SC (compNi m wT) m :=
  let ni := compNi m wT
  let offInC := m + m * m * wT
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scCastOut (mul_one m) (scArray ni 1 m fun i =>
    let negId := scPipeDirect (scWire ni 1 fun _ => ⟨i.1, by dsimp only [ni, compNi]; omega⟩) not1SC
    scCompose negId and1SC fun b =>
      if b.1 = 0 then Sum.inl ⟨offInC + i.1, by dsimp only [offInC, ni, compNi]; omega⟩
      else Sum.inr ⟨0, by omega⟩)

def compRowPropSC (m wT : ℕ) : SC (compNi m wT) (m * m) :=
  let ni := compNi m wT
  let offT := m
  scCompose (compActiveInCSC m wT) (propEquivSC m wT) fun b =>
    if hb : b.1 < m then Sum.inr ⟨b.1, hb⟩
    else Sum.inl ⟨offT + (b.1 - m), by dsimp only [offT, ni, compNi]; omega⟩

def compColPropSC (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) : SC (compNi m wT) (m * m) :=
  let ni := compNi m wT
  let offT := m
  scCompose (compActiveInCSC m wT) (propEquivSC m wT) fun b =>
    if hb : b.1 < m then Sum.inr ⟨b.1, hb⟩
    else
      let rest := b.1 - m
      let ij := rest / wT
      let bit := rest % wT
      let i := ij / m
      let j := ij % m
      have hrest : rest < m * m * wT := by omega
      have hi : i < m := div_div_lt_of_lt_mul3 hrest
      have hj : j < m := Nat.mod_lt ij (Nat.pos_of_ne_zero hm0)
      have hbit : bit < wT := Nat.mod_lt rest (Nat.pos_of_ne_zero hwT0)
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hi) hbit
      Sum.inl ⟨offT + (j * m + i) * wT + bit, by dsimp only [offT, ni, compNi]; omega⟩

def compRowRepMatSC (m wT : ℕ) : SC (compNi m wT) (m * m) :=
  let ni := compNi m wT
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  scArray ni m m fun i =>
    scPipeDirect (scPipe (compRowPropSC m wT) (scWire m m id) fun j =>
      ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) prioMSC

def compColRepMatSC (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) : SC (compNi m wT) (m * m) :=
  let ni := compNi m wT
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  scArray ni m m fun j =>
    scPipeDirect (scPipe (compColPropSC m wT hm0 hwT0) (scWire m m id) fun i =>
      ⟨j.1 * m + i.1, mul_add_lt_mul_left j.2 i.2⟩) prioMSC

def compIsRowSC (m wT : ℕ) : SC (compNi m wT) m :=
  let ni := compNi m wT
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scCastOut (mul_one m) (scArray ni 1 m fun i =>
    scPipe (scShare (compActiveInCSC m wT) (compRowRepMatSC m wT)) and1SC fun b =>
      if b.1 = 0 then ⟨i.1, by omega⟩
      else
        have hProd := mul_add_lt_mul_left i.2 i.2
        ⟨m + (i.1 * m + i.1), by omega⟩)

def compIsColSC (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) : SC (compNi m wT) m :=
  let ni := compNi m wT
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scCastOut (mul_one m) (scArray ni 1 m fun j =>
    scPipe (scShare (compActiveInCSC m wT) (compColRepMatSC m wT hm0 hwT0)) and1SC fun b =>
      if b.1 = 0 then ⟨j.1, by omega⟩
      else
        have hProd := mul_add_lt_mul_left j.2 j.2
        ⟨m + (j.1 * m + j.1), by omega⟩)

def componentSparseInSC (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) (compSparseInOut m) :=
  scShare (scShare (scShare (scShare (compActiveInCSC m wT) (compIsColSC m wT hm0 hwT0))
    (compIsRowSC m wT)) (compColRepMatSC m wT hm0 hwT0)) (compRowRepMatSC m wT)

private lemma compActiveInCSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (compActiveInCSC m wT).c.size ≤ p.eval (m + wT) := by
  refine ⟨Polynomial.C 10 * Polynomial.X, fun m wT => ?_⟩
  dsimp only [compActiveInCSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (compNi m wT) 1 m _ 9 fun i => by
    simp only [scCompose_size, scPipeDirect_size, scWire_size, scOf]
    have hnot : (bitwiseNotCircuit 1).size = 2 := rfl
    have hand : (bitwiseOpCircuit 1 true).size = 3 := rfl
    omega) ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma compActiveInCSC_depth :
    ∃ c : ℕ, ∀ m wT, (compActiveInCSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  refine ⟨10, fun m wT => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  dsimp only [compActiveInCSC]
  rw [scCastOut_depth]
  refine scArray_depth_le _ _ _ _ _ fun i => ?_
  refine le_trans (scCompose_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) ?_
  rw [scWire_depth]
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  simp only [scOf]; omega

private lemma compActiveInCSC_eval {m wT : ℕ} (x : Fin (compNi m wT) → Bool) (i : Fin m) :
    scEval (compActiveInCSC m wT) x i =
      (x ⟨m + m * m * wT + i.1, by dsimp only [compNi]; omega⟩ &&
        !x ⟨i.1, by dsimp only [compNi]; omega⟩) := by
  dsimp only [compActiveInCSC]
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scCompose, scEval_and1]
  simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
  rw [scEval_scPipeDirect, scEval_not1, scEval_scWire]

private lemma compActiveInCSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (compActiveInCSC (m n p) (wT n p)).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compActiveInCSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hi1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hneg := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    (scWire_gen ni1 (fun _ _ => 1)
      (fun n q _ => ⟨(optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1,
        by dsimp only [ni1, ni, compNi, m1]; omega⟩) hni1 (ls_const 1) (by
      have hi2 := isLogspaceComputableFn_weakenLast hi1
      have hb := ls_proj (Fin.last (k + 1))
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hb (ls_const 1) hi2 (ls_const 0))))
    (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  refine scCompose_gen _ _ _ hneg
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_ ?_
  · have hb := ls_proj (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
  · have hm2 := isLogspaceComputableFn_weakenLast hm1
    have hwT2 := isLogspaceComputableFn_weakenLast hwT1
    have hi2 := isLogspaceComputableFn_weakenLast hi1
    have hb := ls_proj (Fin.last (k + 1))
    have hoff := ls_add hm2 (ls_mul (ls_mul hm2 hm2) hwT2)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) (ls_add hoff hi2) (ls_const 0)) (ls_const 0))

private lemma compRowPropSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (compRowPropSC m wT).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pa, hpa⟩ := compActiveInCSC_size
  obtain ⟨pp, hpp⟩ := propEquivCircuit_size
  refine ⟨pa + pp, fun m wT => ?_⟩
  dsimp only [compRowPropSC]
  rw [scCompose_size]
  have ha := hpa m wT
  have hp : (propEquivSC m wT).c.size ≤ pp.eval (m + wT) := hpp m wT
  simp only [Polynomial.eval_add]
  omega

private lemma compRowPropSC_depth :
    ∃ c : ℕ, ∀ m wT, (compRowPropSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨ca, hca⟩ := compActiveInCSC_depth
  obtain ⟨cp, hcp⟩ := propEquivCircuit_circuitDepth
  refine ⟨ca + cp + 2, fun m wT => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  dsimp only [compRowPropSC]
  have ha := hca m wT
  have hp : (propEquivSC m wT).c.circuitDepth ≤ cp * Nat.log 2 (m + wT + 2) := hcp m wT
  refine le_trans (scCompose_depth _ _ _) ?_
  nlinarith

private lemma compRowPropSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (compRowPropSC (m n p) (wT n p)).c) := by
  dsimp only [compRowPropSC]
  refine scCompose_gen _ _ _
    (compActiveInCSC_gen m wT hm_pos hm hwT)
    (propEquivCircuit_hasParamDirectGen m wT hm hwT) ?_ ?_
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hlim := ls_add hm1 (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hm1 (ls_const 1) (ls_const 0)) (ls_const 0))
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hlim := ls_add hm1 (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hm1 hb (ls_add hm1 (ls_sub hb hm1))) (ls_const 0))

private lemma compColPropSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compColPropSC m wT hm0 hwT0).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pa, hpa⟩ := compActiveInCSC_size
  obtain ⟨pp, hpp⟩ := propEquivCircuit_size
  refine ⟨pa + pp, fun m wT hm0 hwT0 => ?_⟩
  dsimp only [compColPropSC]
  rw [scCompose_size]
  have ha := hpa m wT
  have hp : (propEquivSC m wT).c.size ≤ pp.eval (m + wT) := hpp m wT
  simp only [Polynomial.eval_add]
  omega

private lemma compColPropSC_depth :
    ∃ c : ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compColPropSC m wT hm0 hwT0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨ca, hca⟩ := compActiveInCSC_depth
  obtain ⟨cp, hcp⟩ := propEquivCircuit_circuitDepth
  refine ⟨ca + cp + 2, fun m wT hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  dsimp only [compColPropSC]
  have ha := hca m wT
  have hp : (propEquivSC m wT).c.circuitDepth ≤ cp * Nat.log 2 (m + wT + 2) := hcp m wT
  refine le_trans (scCompose_depth _ _ _) ?_
  nlinarith

private lemma compColPropSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p =>
      (compColPropSC (m n p) (wT n p) (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  dsimp only [compColPropSC]
  refine scCompose_gen _ _ _
    (compActiveInCSC_gen m wT hm_pos hm hwT)
    (propEquivCircuit_hasParamDirectGen m wT hm hwT) ?_ ?_
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hlim := ls_add hm1 (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hm1 (ls_const 1) (ls_const 0)) (ls_const 0))
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hlim := ls_add hm1 (ls_mul (ls_mul hm1 hm1) hwT1)
    have hrest := ls_sub hb hm1
    have hij := ls_div hrest hwT1
    have hbit := ls_mod hrest hwT1
    have hi := ls_div hij hm1
    have hj := ls_mod hij hm1
    have hval := ls_add (ls_add hm1 (ls_mul (ls_add (ls_mul hj hm1) hi) hwT1)) hbit
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hm1 hb hval) (ls_const 0))

private lemma compRowRepMatSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (compRowRepMatSC m wT).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pr, hpr⟩ := compRowPropSC_size
  let B : Polynomial ℕ := pr + Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 10
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT => ?_⟩
  have hr := hpr m wT
  have hprM := priorityFirstCircuit_size m
  have hm2 : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only [compRowRepMatSC]
  refine le_trans (scArray_size_le (compNi m wT) m m _ (B.eval (m + wT)) fun i => by
    simp only [scPipeDirect_size, scPipe_size, scWire_size, scOf]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma compRowRepMatSC_depth :
    ∃ c : ℕ, ∀ m wT, (compRowRepMatSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨cr, hcr⟩ := compRowPropSC_depth
  refine ⟨cr + 12, fun m wT => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + 2) := Nat.log_mono_right (by omega)
  have hr := hcr m wT
  have hprM := priorityFirstCircuit_circuitDepth m
  dsimp only [compRowRepMatSC]
  refine scArray_depth_le _ _ _ _ _ fun i => ?_
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
  rw [scWire_depth]
  simp only [scOf]; nlinarith

private lemma compRowRepMatSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (compRowRepMatSC (m n p) (wT n p)).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compRowRepMatSC]
  refine scArray_gen_clamped ni m m hm_pos _ hni hm hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hi1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (priorityFirstCircuit (m1 n q))
      (priorityFirstCircuit_numInputs (m1 n q)) (priorityFirstCircuit_numOutputs (m1 n q)))
    (scPipe_hasParamDirectGen _ _ _
      (compRowPropSC_gen m1 wT1 (fun n q => hm_pos n _) hm1 hwT1)
      (scWireId_gen m1 hm1) (by
        have hm2 := isLogspaceComputableFn_weakenLast hm1
        have hi2 := isLogspaceComputableFn_weakenLast hi1
        have hj := ls_proj (Fin.last (k + 1))
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hj hm2 (ls_add (ls_mul hi2 hm2) hj) (ls_const 0))))
    (priorityFirstCircuit_hasParamDirectGen m1 hm1)

private lemma compColRepMatSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compColRepMatSC m wT hm0 hwT0).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pc, hpc⟩ := compColPropSC_size
  let B : Polynomial ℕ := pc + Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 10
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT hm0 hwT0 => ?_⟩
  have hc := hpc m wT hm0 hwT0
  have hprM := priorityFirstCircuit_size m
  have hm2 : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only [compColRepMatSC]
  refine le_trans (scArray_size_le (compNi m wT) m m _ (B.eval (m + wT)) fun j => by
    simp only [scPipeDirect_size, scPipe_size, scWire_size, scOf]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma compColRepMatSC_depth :
    ∃ c : ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compColRepMatSC m wT hm0 hwT0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨cc, hcc⟩ := compColPropSC_depth
  refine ⟨cc + 12, fun m wT hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + 2) := Nat.log_mono_right (by omega)
  have hc := hcc m wT hm0 hwT0
  have hprM := priorityFirstCircuit_circuitDepth m
  dsimp only [compColRepMatSC]
  refine scArray_depth_le _ _ _ _ _ fun j => ?_
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
  rw [scWire_depth]
  simp only [scOf]; nlinarith

private lemma compColRepMatSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p =>
      (compColRepMatSC (m n p) (wT n p) (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compColRepMatSC]
  refine scArray_gen_clamped ni m m hm_pos _ hni hm hm ?_
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hj1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (priorityFirstCircuit (m1 n q))
      (priorityFirstCircuit_numInputs (m1 n q)) (priorityFirstCircuit_numOutputs (m1 n q)))
    (scPipe_hasParamDirectGen _ _ _
      (compColPropSC_gen m1 wT1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _) hm1 hwT1)
      (scWireId_gen m1 hm1) (by
        have hm2 := isLogspaceComputableFn_weakenLast hm1
        have hj2 := isLogspaceComputableFn_weakenLast hj1
        have hi := ls_proj (Fin.last (k + 1))
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hi hm2 (ls_add (ls_mul hj2 hm2) hi) (ls_const 0))))
    (priorityFirstCircuit_hasParamDirectGen m1 hm1)

private lemma compIsRowSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (compIsRowSC m wT).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pa, hpa⟩ := compActiveInCSC_size
  obtain ⟨pr, hpr⟩ := compRowRepMatSC_size
  let B : Polynomial ℕ := pa + pr + Polynomial.C 10
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT => ?_⟩
  have ha := hpa m wT
  have hr := hpr m wT
  have hand : (bitwiseOpCircuit 1 true).size = 3 := rfl
  dsimp only [compIsRowSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (compNi m wT) 1 m _ (B.eval (m + wT)) fun i => by
    simp only [scPipe_size, scShare_size, scOf]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma compIsRowSC_depth :
    ∃ c : ℕ, ∀ m wT, (compIsRowSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨ca, hca⟩ := compActiveInCSC_depth
  obtain ⟨cr, hcr⟩ := compRowRepMatSC_depth
  refine ⟨ca + cr + 6, fun m wT => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have ha := hca m wT
  have hr := hcr m wT
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  dsimp only [compIsRowSC]
  rw [scCastOut_depth]
  refine scArray_depth_le _ _ _ _ _ fun i => ?_
  refine le_trans (scPipe_depth _ _ _) ?_
  have hsh : (scShare (compActiveInCSC m wT) (compRowRepMatSC m wT)).c.circuitDepth ≤
      (ca + cr) * Nat.log 2 (m + wT + 2) :=
    le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
  simp only [scOf]; nlinarith

private lemma compIsRowSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (compIsRowSC (m n p) (wT n p)).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compIsRowSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hi1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _
      (compActiveInCSC_gen m1 wT1 (fun n q => hm_pos n _) hm1 hwT1)
      (compRowRepMatSC_gen m1 wT1 (fun n q => hm_pos n _) hm1 hwT1))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm2 := isLogspaceComputableFn_weakenLast hm1
  have hi2 := isLogspaceComputableFn_weakenLast hi1
  have hb := ls_proj (Fin.last (k + 1))
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) hi2 (ls_add hm2 (ls_add (ls_mul hi2 hm2) hi2))) (ls_const 0))

private lemma compIsColSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compIsColSC m wT hm0 hwT0).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pa, hpa⟩ := compActiveInCSC_size
  obtain ⟨pc, hpc⟩ := compColRepMatSC_size
  let B : Polynomial ℕ := pa + pc + Polynomial.C 10
  refine ⟨Polynomial.X * (B + Polynomial.C 1), fun m wT hm0 hwT0 => ?_⟩
  have ha := hpa m wT
  have hc := hpc m wT hm0 hwT0
  have hand : (bitwiseOpCircuit 1 true).size = 3 := rfl
  dsimp only [compIsColSC]
  rw [scCastOut_size]
  refine le_trans (scArray_size_le (compNi m wT) 1 m _ (B.eval (m + wT)) fun j => by
    simp only [scPipe_size, scShare_size, scOf]
    dsimp only [B]
    simp only [Polynomial.eval_add, Polynomial.eval_C]; omega) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma compIsColSC_depth :
    ∃ c : ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compIsColSC m wT hm0 hwT0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨ca, hca⟩ := compActiveInCSC_depth
  obtain ⟨cc, hcc⟩ := compColRepMatSC_depth
  refine ⟨ca + cc + 6, fun m wT hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have ha := hca m wT
  have hc := hcc m wT hm0 hwT0
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  dsimp only [compIsColSC]
  rw [scCastOut_depth]
  refine scArray_depth_le _ _ _ _ _ fun j => ?_
  refine le_trans (scPipe_depth _ _ _) ?_
  have hsh : (scShare (compActiveInCSC m wT) (compColRepMatSC m wT hm0 hwT0)).c.circuitDepth ≤
      (ca + cc) * Nat.log 2 (m + wT + 2) :=
    le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))
  simp only [scOf]; nlinarith

private lemma compIsColSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p =>
      (compIsColSC (m n p) (wT n p) (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compIsColSC]
  refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hj1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _
      (compActiveInCSC_gen m1 wT1 (fun n q => hm_pos n _) hm1 hwT1)
      (compColRepMatSC_gen m1 wT1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _) hm1 hwT1))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm2 := isLogspaceComputableFn_weakenLast hm1
  have hj2 := isLogspaceComputableFn_weakenLast hj1
  have hb := ls_proj (Fin.last (k + 1))
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_const 2) (ls_ifEq hb (ls_const 0) hj2 (ls_add hm2 (ls_add (ls_mul hj2 hm2) hj2))) (ls_const 0))

private lemma componentSparseInSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (componentSparseInSC m wT hm0 hwT0).c.size ≤ p.eval (m + wT) := by
  obtain ⟨pa, hpa⟩ := compActiveInCSC_size
  obtain ⟨pic, hpic⟩ := compIsColSC_size
  obtain ⟨pir, hpir⟩ := compIsRowSC_size
  obtain ⟨pcm, hpcm⟩ := compColRepMatSC_size
  obtain ⟨prm, hprm⟩ := compRowRepMatSC_size
  refine ⟨pa + pic + pir + pcm + prm, fun m wT hm0 hwT0 => ?_⟩
  have h1 := hpa m wT; have h2 := hpic m wT hm0 hwT0; have h3 := hpir m wT
  have h4 := hpcm m wT hm0 hwT0; have h5 := hprm m wT
  dsimp only [componentSparseInSC]
  simp only [scShare_size, Polynomial.eval_add]
  omega

private lemma componentSparseInSC_depth :
    ∃ c : ℕ, ∀ m wT (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (componentSparseInSC m wT hm0 hwT0).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨ca, hca⟩ := compActiveInCSC_depth
  obtain ⟨cic, hcic⟩ := compIsColSC_depth
  obtain ⟨cir, hcir⟩ := compIsRowSC_depth
  obtain ⟨ccm, hccm⟩ := compColRepMatSC_depth
  obtain ⟨crm, hcrm⟩ := compRowRepMatSC_depth
  refine ⟨ca + cic + cir + ccm + crm, fun m wT hm0 hwT0 => ?_⟩
  have h1 := hca m wT; have h2 := hcic m wT hm0 hwT0; have h3 := hcir m wT
  have h4 := hccm m wT hm0 hwT0; have h5 := hcrm m wT
  dsimp only [componentSparseInSC]
  refine le_trans (scShare_depth _ _) (max_le
    (le_trans (scShare_depth _ _) (max_le
      (le_trans (scShare_depth _ _) (max_le
        (le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith)))
        (by nlinarith)))
      (by nlinarith)))
    (by nlinarith))

private lemma componentSparseInSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p =>
      (componentSparseInSC (m n p) (wT n p) (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  dsimp only [componentSparseInSC]
  exact scShare_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _
        (scShare_hasParamDirectGen _ _
          (compActiveInCSC_gen m wT hm_pos hm hwT)
          (compIsColSC_gen m wT hm_pos hwT_pos hm hwT))
        (compIsRowSC_gen m wT hm_pos hm hwT))
      (compColRepMatSC_gen m wT hm_pos hwT_pos hm hwT))
    (compRowRepMatSC_gen m wT hm_pos hm hwT)

/-- Row/column nonzero scaling preserves zero-entries and row/column proportionality. -/
private lemma scaled_T_props {m : ℕ} (T : Fin m → Fin m → ℚ) (T_num : Fin m → Fin m → ℤ)
    (D Q : Fin m → ℤ) (hD : ∀ i, D i ≠ 0) (hQ : ∀ j, Q j ≠ 0)
    (hscale : ∀ i j, (T_num i j : ℚ) = (D i : ℚ) * (Q j : ℚ) * T i j) :
    (∀ i j, T_num i j ≠ 0 ↔ T i j ≠ 0) ∧
    (∀ i i' j1 j2, T_num i j1 * T_num i' j2 = T_num i j2 * T_num i' j1 ↔
      T i j1 * T i' j2 = T i j2 * T i' j1) ∧
    (∀ j j' i1 i2, T_num i1 j * T_num i2 j' = T_num i2 j * T_num i1 j' ↔
      T i1 j * T i2 j' = T i2 j * T i1 j') := by
  have hDQ : ∀ i : Fin m, (D i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hD i)
  have hQQ : ∀ j : Fin m, (Q j : ℚ) ≠ 0 := fun j => Int.cast_ne_zero.mpr (hQ j)
  refine ⟨fun i j => ?_, fun i i' j1 j2 => ?_, fun j j' i1 i2 => ?_⟩
  · constructor
    · intro hne h0; apply hne
      have : (T_num i j : ℚ) = 0 := by rw [hscale, h0, mul_zero]
      exact Int.cast_eq_zero.mp this
    · intro hne h0
      have h1 : (D i : ℚ) * (Q j : ℚ) * T i j = 0 := by rw [← hscale, h0, Int.cast_zero]
      exact mul_ne_zero (mul_ne_zero (hDQ i) (hQQ j)) hne h1
  · constructor
    · intro h
      have hq : (T_num i j1 : ℚ) * (T_num i' j2 : ℚ) = (T_num i j2 : ℚ) * (T_num i' j1 : ℚ) := by
        exact_mod_cast h
      rw [hscale i j1, hscale i' j2, hscale i j2, hscale i' j1] at hq
      have hfac : ((D i : ℚ) * (D i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ)) * (T i j1 * T i' j2) =
          ((D i : ℚ) * (D i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ)) * (T i j2 * T i' j1) := by
        linarith
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hDQ i) (hDQ i')) (hQQ j1)) (hQQ j2)) hfac
    · intro h
      have hq : (T_num i j1 : ℚ) * (T_num i' j2 : ℚ) = (T_num i j2 : ℚ) * (T_num i' j1 : ℚ) := by
        rw [hscale i j1, hscale i' j2, hscale i j2, hscale i' j1]
        calc (D i : ℚ) * (Q j1 : ℚ) * T i j1 * ((D i' : ℚ) * (Q j2 : ℚ) * T i' j2)
            = ((D i : ℚ) * (D i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ)) * (T i j1 * T i' j2) := by ring
          _ = ((D i : ℚ) * (D i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ)) * (T i j2 * T i' j1) := by rw [h]
          _ = (D i : ℚ) * (Q j2 : ℚ) * T i j2 * ((D i' : ℚ) * (Q j1 : ℚ) * T i' j1) := by ring
      exact_mod_cast hq
  · constructor
    · intro h
      have hq : (T_num i1 j : ℚ) * (T_num i2 j' : ℚ) = (T_num i2 j : ℚ) * (T_num i1 j' : ℚ) := by
        exact_mod_cast h
      rw [hscale i1 j, hscale i2 j', hscale i2 j, hscale i1 j'] at hq
      have hfac : ((D i1 : ℚ) * (D i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ)) * (T i1 j * T i2 j') =
          ((D i1 : ℚ) * (D i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ)) * (T i2 j * T i1 j') := by
        linarith
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (hDQ i1) (hDQ i2)) (hQQ j)) (hQQ j')) hfac
    · intro h
      have hq : (T_num i1 j : ℚ) * (T_num i2 j' : ℚ) = (T_num i2 j : ℚ) * (T_num i1 j' : ℚ) := by
        rw [hscale i1 j, hscale i2 j', hscale i2 j, hscale i1 j']
        calc (D i1 : ℚ) * (Q j : ℚ) * T i1 j * ((D i2 : ℚ) * (Q j' : ℚ) * T i2 j')
            = ((D i1 : ℚ) * (D i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ)) * (T i1 j * T i2 j') := by ring
          _ = ((D i1 : ℚ) * (D i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ)) * (T i2 j * T i1 j') := by rw [h]
          _ = (D i2 : ℚ) * (Q j : ℚ) * T i2 j * ((D i1 : ℚ) * (Q j' : ℚ) * T i1 j') := by ring
      exact_mod_cast hq

/-- If `T i i ≠ 0` on `inC`, then `rowPropInC` and `colPropInC` are transitive on `inC`, so every
nonempty `inC` has both a row representative and a column representative. -/
private lemma prop_exists_rep_of_diag_ne_zero {m : ℕ} (T : Fin m → Fin m → ℚ) (inC : Fin m → Bool)
    (hdiag : ∀ i : Fin m, inC i = true → T i i ≠ 0) (r : Fin m) (hr : inC r = true) :
    (∃ i : Fin m, isRowRep T inC i = true) ∧ (∃ j : Fin m, isColRep T inC j = true) := by
  constructor
  · have hrefl : rowPropInC T inC r r = true := by
      simp only [rowPropInC, hr, Bool.true_and, decide_eq_true_eq]
      intro j1 j2 _ _; ring
    have hex : ((List.finRange m).find? fun i' => rowPropInC T inC r i').isSome = true := by
      cases hf : (List.finRange m).find? fun i' => rowPropInC T inC r i' with
      | none => exact absurd (List.find?_eq_none.mp hf r (List.mem_finRange r)) (by simp [hrefl])
      | some _ => rfl
    obtain ⟨i0, hi0⟩ := Option.isSome_iff_exists.mp hex
    obtain ⟨hprop_ri0, hmin⟩ := (find?_finRange_eq_some_iff _ i0).mp hi0
    simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq] at hprop_ri0
    refine ⟨i0, ?_⟩
    simp only [isRowRep, hprop_ri0.1.2, Bool.true_and, decide_eq_true_eq]
    dsimp only [rowRepInC]
    have hfind_i0 : (List.finRange m).find? (fun i' => rowPropInC T inC i0 i') = some i0 := by
      refine (find?_finRange_eq_some_iff _ i0).mpr ⟨?_, fun k hk => ?_⟩
      · simp only [rowPropInC, hprop_ri0.1.2, Bool.true_and, decide_eq_true_eq]
        intro j1 j2 _ _; ring
      · apply Bool.eq_false_iff.mpr; intro hpk
        simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have htrans : rowPropInC T inC r k = true := by
          simp only [rowPropInC, hr, hpk.1.2, Bool.true_and, decide_eq_true_eq]
          intro j1 j2 hj1 hj2
          have h1 := hprop_ri0.2 j1 i0 hj1 hprop_ri0.1.2
          have h2 := hprop_ri0.2 j2 i0 hj2 hprop_ri0.1.2
          have h3 := hpk.2 j1 j2 hj1 hj2
          have hmul : (T r j1 * T k j2) * T i0 i0 = (T r j2 * T k j1) * T i0 i0 := by
            calc (T r j1 * T k j2) * T i0 i0
                = (T r j1 * T i0 i0) * T k j2 := by ring
              _ = (T r i0 * T i0 j1) * T k j2 := by rw [h1]
              _ = T r i0 * (T i0 j1 * T k j2) := by ring
              _ = T r i0 * (T i0 j2 * T k j1) := by rw [h3]
              _ = (T r i0 * T i0 j2) * T k j1 := by ring
              _ = (T r j2 * T i0 i0) * T k j1 := by rw [← h2]
              _ = (T r j2 * T k j1) * T i0 i0 := by ring
          exact mul_right_cancel₀ (hdiag i0 hprop_ri0.1.2) hmul
        rw [hmin k hk] at htrans; exact Bool.noConfusion htrans
    rw [hfind_i0]; rfl
  · have hrefl : colPropInC T inC r r = true := by
      simp only [colPropInC, hr, Bool.true_and, decide_eq_true_eq]
      intro i1 i2 _ _; ring
    have hex : ((List.finRange m).find? fun j' => colPropInC T inC r j').isSome = true := by
      cases hf : (List.finRange m).find? fun j' => colPropInC T inC r j' with
      | none => exact absurd (List.find?_eq_none.mp hf r (List.mem_finRange r)) (by simp [hrefl])
      | some _ => rfl
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp hex
    obtain ⟨hprop_rj0, hmin⟩ := (find?_finRange_eq_some_iff _ j0).mp hj0
    simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq] at hprop_rj0
    refine ⟨j0, ?_⟩
    simp only [isColRep, hprop_rj0.1.2, Bool.true_and, decide_eq_true_eq]
    dsimp only [colRepInC]
    have hfind_j0 : (List.finRange m).find? (fun j' => colPropInC T inC j0 j') = some j0 := by
      refine (find?_finRange_eq_some_iff _ j0).mpr ⟨?_, fun k hk => ?_⟩
      · simp only [colPropInC, hprop_rj0.1.2, Bool.true_and, decide_eq_true_eq]
        intro i1 i2 _ _; ring
      · apply Bool.eq_false_iff.mpr; intro hpk
        simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq] at hpk
        have htrans : colPropInC T inC r k = true := by
          simp only [colPropInC, hr, hpk.1.2, Bool.true_and, decide_eq_true_eq]
          intro i1 i2 hi1 hi2
          have h1 := hprop_rj0.2 i1 j0 hi1 hprop_rj0.1.2
          have h2 := hprop_rj0.2 i2 j0 hi2 hprop_rj0.1.2
          have h3 := hpk.2 i1 i2 hi1 hi2
          have hmul : (T i1 r * T i2 k) * T j0 j0 = (T i2 r * T i1 k) * T j0 j0 := by
            calc (T i1 r * T i2 k) * T j0 j0
                = (T i1 r * T j0 j0) * T i2 k := by ring
              _ = (T j0 r * T i1 j0) * T i2 k := by rw [h1]
              _ = T j0 r * (T i1 j0 * T i2 k) := by ring
              _ = T j0 r * (T i2 j0 * T i1 k) := by rw [h3]
              _ = (T j0 r * T i2 j0) * T i1 k := by ring
              _ = (T i2 r * T j0 j0) * T i1 k := by rw [← h2]
              _ = (T i2 r * T i1 k) * T j0 j0 := by ring
          exact mul_right_cancel₀ (hdiag j0 hprop_rj0.1.2) hmul
        rw [hmin k hk] at htrans; exact Bool.noConfusion htrans
    rw [hfind_j0]; rfl

structure CompInputSpec {m wT : ℕ} (isId inC0 : Fin m → Bool)
    (T : Fin m → Fin m → ℚ) (T_num : Fin m → Fin m → ℤ)
    (D Q : Fin m → ℤ) (x : Fin (compNi m wT) → Bool) : Prop where
  hisId : ∀ i : Fin m, x ⟨i.1, by dsimp only [compNi]; omega⟩ = isId i
  hinC0 : ∀ i : Fin m, x ⟨m + m * m * wT + i.1, by dsimp only [compNi]; omega⟩ = inC0 i
  hT_num : ∀ i j : Fin m,
    bitsToInt (fun b : Fin wT =>
      x ⟨m + (i.1 * m + j.1) * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) m)
            (by dsimp only [compNi]; omega))⟩) = T_num i j
  hD : ∀ i, D i ≠ 0
  hQ : ∀ j, Q j ≠ 0
  hscale : ∀ i j, (T_num i j : ℚ) = (D i : ℚ) * (Q j : ℚ) * T i j

private lemma componentSparseInSC_eval {m wT : ℕ} (hm0 : m ≠ 0) (hwT : 2 ≤ wT)
    (isId inC0 : Fin m → Bool) (T : Fin m → Fin m → ℚ) (T_num : Fin m → Fin m → ℤ)
    (D Q : Fin m → ℤ) (x : Fin (compNi m wT) → Bool)
    (hc : CompInputSpec isId inC0 T T_num D Q x) :
    let inC : Fin m → Bool := fun i => (!isId i) && inC0 i
    let sp := componentSparseInSC m wT hm0 (by omega)
    (∀ k : Fin m, scEval sp x ⟨k.1, by dsimp only [compSparseInOut]; omega⟩ = inC k) ∧
    (∀ j : Fin m, scEval sp x ⟨m + j.1, by dsimp only [compSparseInOut]; omega⟩ = isColRep T inC j) ∧
    (∀ i : Fin m, scEval sp x ⟨m + m + i.1, by dsimp only [compSparseInOut]; omega⟩ = isRowRep T inC i) ∧
    (∀ k j : Fin m, inC k = true →
      scEval sp x ⟨m + m + m + k.1 * m + j.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 j.2) _)
            (by dsimp only [compSparseInOut]; omega))⟩ = decide (colRepInC T inC k = j)) ∧
    (∀ k i : Fin m, inC k = true →
      scEval sp x ⟨m + m + m + m * m + k.1 * m + i.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.add_lt_add_left (mul_add_lt_mul_left k.2 i.2) _)⟩ = decide (rowRepInC T inC k = i)) := by
  intro inC sp
  have hwT0 : wT ≠ 0 := by omega
  have hsc := scaled_T_props T T_num D Q hc.hD hc.hQ hc.hscale
  have hact : ∀ i : Fin m, scEval (compActiveInCSC m wT) x i = inC i := by
    intro i; rw [compActiveInCSC_eval, hc.hisId i, hc.hinC0 i, Bool.and_comm]
  have hrp : ∀ i i' : Fin m,
      scEval (compRowPropSC m wT) x ⟨i.1 * m + i'.1, mul_add_lt_mul_left i.2 i'.2⟩ =
        rowPropInC T inC i i' := by
    intro i i'
    apply Bool.eq_iff_iff.mpr
    dsimp only [compRowPropSC]
    rw [scEval_scCompose]
    let xin : Fin (m + m * m * wT) → Bool := fun b =>
      match (if hb : b.1 < m then Sum.inr ⟨b.1, hb⟩
        else Sum.inl ⟨m + (b.1 - m), by dsimp only [compNi]; omega⟩) with
      | Sum.inl j => x j | Sum.inr j => scEval (compActiveInCSC m wT) x j
    have hpe := propEquivCircuit_eval m wT hwT inC T_num xin
      (fun k => by dsimp only [xin]; simp only [Fin.is_lt, ↓reduceDIte]; exact hact k)
      (fun a b => by
        rw [← hc.hT_num a b]; congr 1; funext bit
        dsimp only [xin]
        have hlt : ¬ (m + (a.1 * m + b.1) * wT + bit.1 < m) := by omega
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega)
      i i'
    have heq_eval : scEval (propEquivSC m wT) xin ⟨i.1 * m + i'.1, mul_add_lt_mul_left i.2 i'.2⟩ =
        (propEquivCircuit m wT).eval
          (fun k => xin ⟨k.1, Nat.lt_of_lt_of_eq k.2 (propEquivCircuit_numInputs m wT)⟩)
          ⟨i.1 * m + i'.1, by rw [propEquivCircuit_numOutputs]; exact mul_add_lt_mul_left i.2 i'.2⟩ :=
      boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    refine (Iff.of_eq (congrArg (· = true)
      ((congrFun (congrArg (scEval (propEquivSC m wT)) (funext fun b => by dsimp only [xin]; split_ifs <;> rfl)) _).trans
        heq_eval))).trans (hpe.trans ?_)
    simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun j1 j2 => imp_congr_right fun _ => imp_congr_right fun _ => hsc.2.1 i i' j1 j2
  have hcp : ∀ j j' : Fin m,
      scEval (compColPropSC m wT hm0 hwT0) x ⟨j.1 * m + j'.1, mul_add_lt_mul_left j.2 j'.2⟩ =
        colPropInC T inC j j' := by
    intro j j'
    apply Bool.eq_iff_iff.mpr
    dsimp only [compColPropSC]
    rw [scEval_scCompose]
    let xin : Fin (m + m * m * wT) → Bool := fun b =>
      match (if hb : b.1 < m then Sum.inr ⟨b.1, hb⟩
        else
          let rest := b.1 - m; let ij := rest / wT; let bit := rest % wT
          let i := ij / m; let jj := ij % m
          have hrest : rest < m * m * wT := by omega
          have hi : i < m := div_div_lt_of_lt_mul3 hrest
          have hj : jj < m := Nat.mod_lt ij (Nat.pos_of_ne_zero hm0)
          have hbit : bit < wT := Nat.mod_lt rest (Nat.pos_of_ne_zero hwT0)
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hi) hbit
          Sum.inl ⟨m + (jj * m + i) * wT + bit, by dsimp only [compNi]; omega⟩) with
      | Sum.inl k => x k | Sum.inr k => scEval (compActiveInCSC m wT) x k
    have hpe := propEquivCircuit_eval m wT hwT inC (fun a b => T_num b a) xin
      (fun k => by dsimp only [xin]; simp only [Fin.is_lt, ↓reduceDIte]; exact hact k)
      (fun a b => by
        rw [← hc.hT_num b a]; congr 1; funext bit
        dsimp only [xin]
        have hlt : ¬ (m + (a.1 * m + b.1) * wT + bit.1 < m) := by omega
        simp only [hlt, ↓reduceDIte]
        have hrest : m + (a.1 * m + b.1) * wT + bit.1 - m = (a.1 * m + b.1) * wT + bit.1 := by omega
        have hdivW : ((a.1 * m + b.1) * wT + bit.1) / wT = a.1 * m + b.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hwT0),
            Nat.div_eq_of_lt bit.2, zero_add]
        have hmodW : ((a.1 * m + b.1) * wT + bit.1) % wT = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
        have hdivM : (a.1 * m + b.1) / m = a.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
            Nat.div_eq_of_lt b.2, zero_add]
        have hmodM : (a.1 * m + b.1) % m = b.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        congr 1; ext; dsimp only; rw [hrest, hdivW, hmodW, hdivM, hmodM])
      j j'
    have heq_eval : scEval (propEquivSC m wT) xin ⟨j.1 * m + j'.1, mul_add_lt_mul_left j.2 j'.2⟩ =
        (propEquivCircuit m wT).eval
          (fun k => xin ⟨k.1, Nat.lt_of_lt_of_eq k.2 (propEquivCircuit_numInputs m wT)⟩)
          ⟨j.1 * m + j'.1, by rw [propEquivCircuit_numOutputs]; exact mul_add_lt_mul_left j.2 j'.2⟩ :=
      boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    refine (Iff.of_eq (congrArg (· = true)
      ((congrFun (congrArg (scEval (propEquivSC m wT)) (funext fun b => by dsimp only [xin]; split_ifs <;> rfl)) _).trans
        heq_eval))).trans (hpe.trans ?_)
    simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun i1 i2 => imp_congr_right fun _ => imp_congr_right fun _ => hsc.2.2 j j' i1 i2
  have hrm : ∀ k i : Fin m, inC k = true →
      scEval (compRowRepMatSC m wT) x ⟨k.1 * m + i.1, mul_add_lt_mul_left k.2 i.2⟩ =
        decide (rowRepInC T inC k = i) := by
    intro k i hk
    apply Bool.eq_iff_iff.mpr
    dsimp only [compRowRepMatSC]
    rw [scEval_scArray_w (Nat.pos_of_ne_zero hm0), scEval_scPipeDirect, scEval_prio, decide_eq_true_eq]
    simp_rw [scEval_scPipe, scEval_scWire, id_eq, hrp k]
    have hrefl : rowPropInC T inC k k = true := by
      simp only [rowPropInC, hk, Bool.true_and, decide_eq_true_eq]; intro j1 j2 _ _; ring
    have hex : ((List.finRange m).find? fun i' => rowPropInC T inC k i').isSome = true := by
      cases hf : (List.finRange m).find? fun i' => rowPropInC T inC k i' with
      | none => exact absurd (List.find?_eq_none.mp hf k (List.mem_finRange k)) (by simp [hrefl])
      | some _ => rfl
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hex
    dsimp only [rowRepInC]; rw [hr0, Option.getD_some]
    rw [← find?_finRange_eq_some_iff, hr0, Option.some.injEq, eq_comm]
  have hcm : ∀ k j : Fin m, inC k = true →
      scEval (compColRepMatSC m wT hm0 hwT0) x ⟨k.1 * m + j.1, mul_add_lt_mul_left k.2 j.2⟩ =
        decide (colRepInC T inC k = j) := by
    intro k j hk
    apply Bool.eq_iff_iff.mpr
    dsimp only [compColRepMatSC]
    rw [scEval_scArray_w (Nat.pos_of_ne_zero hm0), scEval_scPipeDirect, scEval_prio, decide_eq_true_eq]
    simp_rw [scEval_scPipe, scEval_scWire, id_eq, hcp k]
    have hrefl : colPropInC T inC k k = true := by
      simp only [colPropInC, hk, Bool.true_and, decide_eq_true_eq]; intro i1 i2 _ _; ring
    have hex : ((List.finRange m).find? fun j' => colPropInC T inC k j').isSome = true := by
      cases hf : (List.finRange m).find? fun j' => colPropInC T inC k j' with
      | none => exact absurd (List.find?_eq_none.mp hf k (List.mem_finRange k)) (by simp [hrefl])
      | some _ => rfl
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hex
    dsimp only [colRepInC]; rw [hc0, Option.getD_some]
    rw [← find?_finRange_eq_some_iff, hc0, Option.some.injEq, eq_comm]
  have hisRow : ∀ i : Fin m, scEval (compIsRowSC m wT) x i = isRowRep T inC i := by
    intro i
    dsimp only [compIsRowSC]
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipe, scEval_and1]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    rw [scEval_scShare_left _ _ _ _ i.2, scEval_scShare_right _ _ _ _ (by omega), hact i]
    dsimp only [isRowRep]
    cases hi : inC i with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      have hsub : (⟨m + (i.1 * m + i.1) - m, by have := mul_add_lt_mul_left i.2 i.2; omega⟩ : Fin (m * m)) =
          ⟨i.1 * m + i.1, mul_add_lt_mul_left i.2 i.2⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub, hrm i i hi]
  have hisCol : ∀ j : Fin m, scEval (compIsColSC m wT hm0 hwT0) x j = isColRep T inC j := by
    intro j
    dsimp only [compIsColSC]
    rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipe, scEval_and1]
    simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    rw [scEval_scShare_left _ _ _ _ j.2, scEval_scShare_right _ _ _ _ (by omega), hact j]
    dsimp only [isColRep]
    cases hj : inC j with
    | false => rfl
    | true =>
      simp only [Bool.true_and]
      have hsub : (⟨m + (j.1 * m + j.1) - m, by have := mul_add_lt_mul_left j.2 j.2; omega⟩ : Fin (m * m)) =
          ⟨j.1 * m + j.1, mul_add_lt_mul_left j.2 j.2⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub, hcm j j hj]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp only [sp, componentSparseInSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ k.2, hact k]
  · intro j; dsimp only [sp, componentSparseInSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m + j.1 - m, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub, hisCol j]
  · intro i; dsimp only [sp, componentSparseInSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ (by omega),
      scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m + m + i.1 - (m + m), by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub, hisRow i]
  · intro k j hk; dsimp only [sp, componentSparseInSC]
    have hlt := mul_add_lt_mul_left k.2 j.2
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m + m + m + k.1 * m + j.1 - (m + m + m), by omega⟩ : Fin (m * m)) =
        ⟨k.1 * m + j.1, hlt⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub, hcm k j hk]
  · intro k i hk; dsimp only [sp, componentSparseInSC]
    have hlt := mul_add_lt_mul_left k.2 i.2
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    have hsub : (⟨m + m + m + m * m + k.1 * m + i.1 - (m + m + m + m * m), by omega⟩ : Fin (m * m)) =
        ⟨k.1 * m + i.1, hlt⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub, hrm k i hk]

private def componentSparseInCircuit (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) : BoolCircuit :=
  (componentSparseInSC m wT hm0 hwT0).c

@[simp] private lemma componentSparseInCircuit_numInputs (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    (componentSparseInCircuit m wT hm0 hwT0).numInputs = compNi m wT :=
  (componentSparseInSC m wT hm0 hwT0).hIn

@[simp] private lemma componentSparseInCircuit_numOutputs (m wT : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    (componentSparseInCircuit m wT hm0 hwT0).numOutputs = compSparseInOut m :=
  (componentSparseInSC m wT hm0 hwT0).hOut

def compPrimalWordSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) (wOut + m * wOut) :=
  let ni := compNi m wT
  let offT := m
  let spOut := compSparseInOut m
  scCompose (componentSparseInSC m wT hm0 hwT0) (sparseSideWordSC m wT wOut) fun b =>
    if hb : b.1 < spOut then Sum.inr ⟨b.1, hb⟩
    else Sum.inl ⟨offT + (b.1 - spOut),
      by have hb2 := b.2; dsimp only [offT, spOut, compSparseInOut, ni, compNi, sparseNi] at hb2 ⊢; omega⟩

def compDualWordRawSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) (wOut + m * wOut) :=
  let ni := compNi m wT
  let offT := m
  let spOut := compSparseInOut m
  scCompose (componentSparseInSC m wT hm0 hwT0) (sparseSideWordSC m wT wOut) fun b =>
    if hb1 : b.1 < m then Sum.inr ⟨b.1, by dsimp only [spOut, compSparseInOut]; omega⟩
    else if hb2 : b.1 < m + m then Sum.inr ⟨m + m + (b.1 - m), by dsimp only [spOut, compSparseInOut]; omega⟩
    else if hb3 : b.1 < m + m + m then Sum.inr ⟨m + (b.1 - (m + m)), by dsimp only [spOut, compSparseInOut]; omega⟩
    else if hb4 : b.1 < m + m + m + m * m then
      Sum.inr ⟨m + m + m + m * m + (b.1 - (m + m + m)), by dsimp only [spOut, compSparseInOut]; omega⟩
    else if hb5 : b.1 < spOut then
      Sum.inr ⟨m + m + m + (b.1 - (m + m + m + m * m)),
        by dsimp only [spOut, compSparseInOut] at hb5 ⊢; omega⟩
    else
      let rest := b.1 - spOut
      let ij := rest / wT
      let bit := rest % wT
      let i := ij / m
      let j := ij % m
      have hrest : rest < m * m * wT := by
        have hb2 := b.2; dsimp only [rest, spOut, compSparseInOut, sparseNi] at hb2 hb5 ⊢; omega
      have hi : i < m := div_div_lt_of_lt_mul3 hrest
      have hj : j < m := Nat.mod_lt ij (Nat.pos_of_ne_zero hm0)
      have hbit : bit < wT := Nat.mod_lt rest (Nat.pos_of_ne_zero hwT0)
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hi) hbit
      Sum.inl ⟨offT + (j * m + i) * wT + bit, by dsimp only [offT, ni, compNi]; omega⟩

def compDualRevLetterSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (t : Fin m) :
    SC (compNi m wT) wOut :=
  let ni := compNi m wT
  let dualWordRaw := compDualWordRawSC m wT wOut hm0 hwT0
  let subWOutSC := scOf (subTwosCircuit wOut)
    (subTwosCircuit_numInputs wOut) (subTwosCircuit_numOutputs wOut)
  let eqWOutSC := scOf (eqBitsCircuit wOut)
    (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)
  let selMWSC := scOf (selectOneHotCircuit m wOut)
    (selectOneHotCircuit_numInputs m wOut) (selectOneHotCircuit_numOutputs m wOut)
  let tPlus1 := scConst ni wOut (fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1))
  let revPos := scPipe (scShare dualWordRaw tPlus1) subWOutSC fun b =>
    if hb : b.1 < wOut then ⟨b.1, by omega⟩
    else ⟨(wOut + m * wOut) + (b.1 - wOut), by omega⟩
  let posSel := scCastOut (mul_one m) (scArray ni 1 m fun pos =>
    let pConst := scConst ni wOut (fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1))
    scPipeDirect (scCastOut (two_mul wOut).symm (scShare revPos pConst)) eqWOutSC)
  scPipe (scShare posSel dualWordRaw) selMWSC fun b =>
    if hb : b.1 < m then ⟨b.1, by omega⟩
    else ⟨m + wOut + (b.1 - m), by omega⟩

def compDualWordSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) (wOut + m * wOut) :=
  let ni := compNi m wT
  let dualWordRaw := compDualWordRawSC m wT wOut hm0 hwT0
  let revLetters := scArray ni wOut m (compDualRevLetterSC m wT wOut hm0 hwT0)
  let dwLen := scPipe dualWordRaw (scWire wOut wOut id) fun k => ⟨k.1, by omega⟩
  scShare dwLen revLetters

def compTNzSC (m wT : ℕ) : SC (compNi m wT) (m * m) :=
  let ni := compNi m wT
  let offT := m
  let isZeroTSC := scOf (isZeroCircuit wT)
    (isZeroCircuit_numInputs wT) (isZeroCircuit_numOutputs wT)
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let tSlices := scWire ni (m * m * wT) fun k => ⟨offT + k.1, by dsimp only [offT, ni, compNi]; omega⟩
  let tNzArr := scCastOut (mul_one (m * m)) (scArray (m * m * wT) 1 (m * m) fun ij =>
    scPipeDirect
      (scPipeDirect (scWire (m * m * wT) wT fun b => ⟨ij.1 * wT + b.1, mul_add_lt_mul_left ij.2 b.2⟩)
        isZeroTSC)
      not1SC)
  scPipeDirect tSlices tNzArr

def compIsKernelSparseSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) 1 :=
  let ni := compNi m wT
  let spOut := compSparseInOut m
  let sparseIn := componentSparseInSC m wT hm0 hwT0
  let spT := scShare sparseIn (compTNzSC m wT)
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let or1SC := scOf (bitwiseOpCircuit 1 false)
    (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)
  let popSC := scOf (popcountCircuit m wOut)
    (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)
  let ltWOutSC := scOf (ltNatCircuit wOut)
    (ltNatCircuit_numInputs wOut) (ltNatCircuit_numOutputs wOut)
  let andMSC := scOf (balancedBoolTreeCircuit m false)
    (balancedBoolTreeCircuit_numInputs m false) (balancedBoolTreeCircuit_numOutputs m false)
  let degOk := scCastOut (mul_one m) (scArray ni 1 m fun j =>
    let degHits := scCastOut (mul_one m) (scArray ni 1 m fun i =>
      scPipe spT and1SC fun b =>
        if b.1 = 0 then ⟨m + m + i.1, by dsimp only [spOut, compSparseInOut]; omega⟩
        else
          have hProd := mul_add_lt_mul_left i.2 j.2
          ⟨spOut + (i.1 * m + j.1), by omega⟩)
    let degJ := scPipeDirect degHits popSC
    let threeConst := scConst ni wOut (fun b => decide ((3 / 2 ^ b.1) % 2 = 1))
    let le2 := scPipeDirect (scCastOut (two_mul wOut).symm (scShare degJ threeConst)) ltWOutSC
    let colJ := scPipe sparseIn (scWire 1 1 id) fun _ => ⟨m + j.1, by dsimp only [spOut, compSparseInOut]; omega⟩
    let notCol := scPipeDirect colJ not1SC
    scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notCol le2)) or1SC)
  scPipeDirect degOk andMSC

def componentWordNonDegSC (m wT wOut : ℕ) (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) :
    SC (compNi m wT) (wOut + m * wOut) :=
  let W := wOut + m * wOut
  let muxWSC := scOf (muxCircuit W) (muxCircuit_numInputs W) (muxCircuit_numOutputs W)
  let muxIn := scCastOut (by ring : 1 + (W + W) = 1 + 2 * W)
    (scShare (compIsKernelSparseSC m wT wOut hm0 hwT0)
      (scShare (compPrimalWordSC m wT wOut hm0 hwT0) (compDualWordSC m wT wOut hm0 hwT0)))
  scPipeDirect muxIn muxWSC

def componentWordSC (m wT wOut : ℕ) : SC (compNi m wT) (wOut + m * wOut) :=
  let ni := compNi m wT
  if hdeg : m = 0 ∨ wT = 0 ∨ wOut = 0 then scConst ni (wOut + m * wOut) (fun _ => false)
  else
    componentWordNonDegSC m wT wOut (fun h => hdeg (Or.inl h)) (fun h => hdeg (Or.inr (Or.inl h)))

/-- Component optimal-word circuit for a single SCC represented by `r : Fin m`:
inputs `(isId : m, T_num : m*m*wT, inC : m)` -> `(wordLen : wOut, letters : m*wOut)`. -/
def componentWordCircuit (m wT wOut : ℕ) : BoolCircuit :=
  (componentWordSC m wT wOut).c

@[simp] lemma componentWordCircuit_numInputs (m wT wOut : ℕ) :
    (componentWordCircuit m wT wOut).numInputs = m + m * m * wT + m :=
  (componentWordSC m wT wOut).hIn

@[simp] lemma componentWordCircuit_numOutputs (m wT wOut : ℕ) :
    (componentWordCircuit m wT wOut).numOutputs = wOut + m * wOut :=
  (componentWordSC m wT wOut).hOut

private lemma compPrimalWordSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compPrimalWordSC m wT wOut hm0 hwT0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨ps, hps⟩ := componentSparseInSC_size
  obtain ⟨pw, hpw⟩ := sparseSideWordCircuit_size
  refine ⟨ps + pw, fun m wT wOut hm0 hwT0 => ?_⟩
  dsimp only [compPrimalWordSC]
  rw [scCompose_size]
  have h1 : (componentSparseInSC m wT hm0 hwT0).c.size ≤ ps.eval (m + wT + wOut) :=
    le_trans (hps m wT hm0 hwT0) (nat_poly_eval_mono ps (by omega))
  have h2 : (sparseSideWordSC m wT wOut).c.size ≤ pw.eval (m + wT + wOut) := hpw m wT wOut
  simp only [Polynomial.eval_add]; omega

private lemma compPrimalWordSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compPrimalWordSC m wT wOut hm0 hwT0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cs, hcs⟩ := componentSparseInSC_depth
  obtain ⟨cw, hcw⟩ := sparseSideWordCircuit_depth
  refine ⟨cs + cw + 4, fun m wT wOut hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlog_le : Nat.log 2 (m + wT + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have h1 := hcs m wT hm0 hwT0
  have h2 : (sparseSideWordSC m wT wOut).c.circuitDepth ≤ cw * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
    hcw m wT wOut
  dsimp only [compPrimalWordSC]
  refine le_trans (scCompose_depth _ _ _) ?_
  nlinarith

private lemma compPrimalWordSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (compPrimalWordSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  dsimp only [compPrimalWordSC]
  refine scCompose_gen _ _ _
    (componentSparseInSC_gen m wT hm_pos hwT_pos hm hwT)
    (sparseSideWordCircuit_hasParamDirectGen m wT wOut hm hwT hwOut) ?_ ?_
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hsp := ls_add (ls_add (ls_add (ls_add hm1 hm1) hm1) (ls_mul hm1 hm1)) (ls_mul hm1 hm1)
    have hlim := ls_add hsp (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hsp (ls_const 1) (ls_const 0)) (ls_const 0))
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hsp := ls_add (ls_add (ls_add (ls_add hm1 hm1) hm1) (ls_mul hm1 hm1)) (ls_mul hm1 hm1)
    have hlim := ls_add hsp (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb hlim (ls_ifLt hb hsp hb (ls_add hm1 (ls_sub hb hsp))) (ls_const 0))

private lemma compDualWordRawSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compDualWordRawSC m wT wOut hm0 hwT0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨ps, hps⟩ := componentSparseInSC_size
  obtain ⟨pw, hpw⟩ := sparseSideWordCircuit_size
  refine ⟨ps + pw, fun m wT wOut hm0 hwT0 => ?_⟩
  dsimp only [compDualWordRawSC]
  rw [scCompose_size]
  have h1 : (componentSparseInSC m wT hm0 hwT0).c.size ≤ ps.eval (m + wT + wOut) :=
    le_trans (hps m wT hm0 hwT0) (nat_poly_eval_mono ps (by omega))
  have h2 : (sparseSideWordSC m wT wOut).c.size ≤ pw.eval (m + wT + wOut) := hpw m wT wOut
  simp only [Polynomial.eval_add]; omega

private lemma compDualWordRawSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compDualWordRawSC m wT wOut hm0 hwT0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cs, hcs⟩ := componentSparseInSC_depth
  obtain ⟨cw, hcw⟩ := sparseSideWordCircuit_depth
  refine ⟨cs + cw + 4, fun m wT wOut hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlog_le : Nat.log 2 (m + wT + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have h1 := hcs m wT hm0 hwT0
  have h2 : (sparseSideWordSC m wT wOut).c.circuitDepth ≤ cw * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
    hcw m wT wOut
  dsimp only [compDualWordRawSC]
  refine le_trans (scCompose_depth _ _ _) ?_
  nlinarith

private lemma compDualWordRawSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (compDualWordRawSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  dsimp only [compDualWordRawSC]
  refine scCompose_gen _ _ _
    (componentSparseInSC_gen m wT hm_pos hwT_pos hm hwT)
    (sparseSideWordCircuit_hasParamDirectGen m wT wOut hm hwT hwOut) ?_ ?_
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hsp := ls_add (ls_add (ls_add (ls_add hm1 hm1) hm1) (ls_mul hm1 hm1)) (ls_mul hm1 hm1)
    have hlim := ls_add hsp (ls_mul (ls_mul hm1 hm1) hwT1)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb hlim (ls_ifLt hb hsp (ls_const 1) (ls_const 0)) (ls_const 0))
  · have hm1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 := isLogspaceComputableFn_weakenLast hwT
    have hb := ls_proj (Fin.last k)
    have hm2 := ls_add hm1 hm1
    have hm3 := ls_add hm2 hm1
    have hmm := ls_mul hm1 hm1
    have hm3mm := ls_add hm3 hmm
    have hsp := ls_add hm3mm hmm
    have hlim := ls_add hsp (ls_mul hmm hwT1)
    have hrest := ls_sub hb hsp
    have hij := ls_div hrest hwT1
    have hbit := ls_mod hrest hwT1
    have hi := ls_div hij hm1
    have hj := ls_mod hij hm1
    have hT := ls_add (ls_add hm1 (ls_mul (ls_add (ls_mul hj hm1) hi) hwT1)) hbit
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega)
      (ls_ifLt hb hlim
        (ls_ifLt hb hm1 hb
          (ls_ifLt hb hm2 (ls_add hm2 (ls_sub hb hm1))
            (ls_ifLt hb hm3 (ls_add hm1 (ls_sub hb hm2))
              (ls_ifLt hb hm3mm (ls_add hm3mm (ls_sub hb hm3))
                (ls_ifLt hb hsp (ls_add hm3 (ls_sub hb hm3mm)) hT))))) (ls_const 0))

private lemma compDualRevLetterSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (t : Fin m),
      (compDualRevLetterSC m wT wOut hm0 hwT0 t).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pd, hpd⟩ := compDualWordRawSC_size
  obtain ⟨ps, hps⟩ := subTwosCircuit_size
  let B : Polynomial ℕ := pd + ps + Polynomial.C 20 * Polynomial.X + Polynomial.C 20
  refine ⟨Polynomial.X * (B + Polynomial.C 1) + pd + Polynomial.C 14 * Polynomial.X ^ 2 +
    Polynomial.C 20 * Polynomial.X + Polynomial.C 10,
    fun m wT wOut hm0 hwT0 t => ?_⟩
  have hd := hpd m wT wOut hm0 hwT0
  have hs : (subTwosCircuit wOut).size ≤ ps.eval (m + wT + wOut) :=
    le_trans (hps wOut) (nat_poly_eval_mono ps (by omega))
  have heq := eqBitsCircuit_size wOut
  have hsel := selectOneHotCircuit_size m wOut
  have hmw : m * wOut ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  dsimp only [compDualRevLetterSC]
  rw [scPipe_size, scShare_size, scCastOut_size]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scArray_size_le (compNi m wT) 1 m _
    (B.eval (m + wT + wOut)) fun pos => by
      simp only [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scConst_size, scOf]
      dsimp only [B]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega) _) _) ?_
  have hmul : m * (B.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (B.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [B] at hmul ⊢
  simp only [scOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hmul ⊢
  nlinarith

private lemma compDualRevLetterSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0) (t : Fin m),
      (compDualRevLetterSC m wT wOut hm0 hwT0 t).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cd, hcd⟩ := compDualWordRawSC_depth
  obtain ⟨cs, hcs⟩ := subTwosCircuit_circuitDepth
  refine ⟨cd + cs + 30, fun m wT wOut hm0 hwT0 t => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogW : Nat.log 2 (wOut + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogW1 : Nat.log 2 (wOut + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hd := hcd m wT wOut hm0 hwT0
  have hs := hcs wOut
  have heq := eqBitsCircuit_circuitDepth wOut
  have hsel := selectOneHotCircuit_circuitDepth m wOut
  dsimp only [compDualRevLetterSC]
  refine le_trans (scPipe_depth _ _ _) ?_
  have hrev_d : ∀ (w : Fin (2 * wOut) → Fin (wOut + m * wOut + wOut)),
      (scPipe (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
        (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1)))
        (scOf (subTwosCircuit wOut) (subTwosCircuit_numInputs wOut) (subTwosCircuit_numOutputs wOut)) w).c.circuitDepth ≤
      (cd + cs + 2) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    intro w
    refine le_trans (scPipe_depth _ _ _) ?_
    have hsh : (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
        (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1))).c.circuitDepth ≤
        cd * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
      le_trans (scShare_depth _ _) (max_le hd (by rw [scConst_depth]; exact Nat.zero_le _))
    simp only [scOf]; nlinarith
  have hpos_d : (scCastOut (mul_one m) (scArray (compNi m wT) 1 m fun pos =>
      scPipeDirect (scCastOut (two_mul wOut).symm
        (scShare
          (scPipe (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
            (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1)))
            (scOf (subTwosCircuit wOut) (subTwosCircuit_numInputs wOut) (subTwosCircuit_numOutputs wOut))
            fun b => if hb : b.1 < wOut then ⟨b.1, by omega⟩
              else ⟨wOut + m * wOut + (b.1 - wOut), by omega⟩)
          (scConst (compNi m wT) wOut fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1))))
      (scOf (eqBitsCircuit wOut) (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)))).c.circuitDepth ≤
      (cd + cs + 16) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
    rw [scCastOut_depth]
    refine scArray_depth_le _ _ _ _ _ fun pos => ?_
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le (hrev_d _) (by rw [scConst_depth]; exact Nat.zero_le _))) 1) _) ?_
    simp only [scOf]; nlinarith
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le hpos_d (by nlinarith))) 1) _) ?_
  simp only [scOf]; nlinarith

private lemma compDualRevLetterSC_gen {k : ℕ} (m wT wOut t : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p) (ht_lt : ∀ n p, t n p < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) (ht : IsLogspaceComputableFn k t) :
    HasParamDirectCircuitGen k (fun n p =>
      (compDualRevLetterSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)) ⟨t n p, ht_lt n p⟩).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  have hdw := compDualWordRawSC_gen m wT wOut hm_pos hwT_pos hm hwT hwOut
  have hposSel : HasParamDirectCircuitGen k (fun n p =>
      (scCastOut (mul_one (m n p)) (scArray (ni n p) 1 (m n p) fun pos =>
        scPipeDirect (scCastOut (two_mul (wOut n p)).symm
          (scShare
            (scPipe (scShare (compDualWordRawSC (m n p) (wT n p) (wOut n p)
                  (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p)))
                (scConst (ni n p) (wOut n p) fun b => decide (((t n p + 1) / 2 ^ b.1) % 2 = 1)))
              (scOf (subTwosCircuit (wOut n p)) (subTwosCircuit_numInputs (wOut n p)) (subTwosCircuit_numOutputs (wOut n p)))
              fun b => if hb : b.1 < wOut n p then ⟨b.1, by omega⟩
                else ⟨wOut n p + m n p * wOut n p + (b.1 - wOut n p), by omega⟩)
            (scConst (ni n p) (wOut n p) fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1))))
        (scOf (eqBitsCircuit (wOut n p)) (eqBitsCircuit_numInputs (wOut n p)) (eqBitsCircuit_numOutputs (wOut n p))))).c) := by
    refine scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_)
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
    let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
    let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
    let t1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => t n fun a => q a.castSucc
    let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
    have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
    have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
    have ht1 : IsLogspaceComputableFn (k + 1) t1 := isLogspaceComputableFn_weakenLast ht
    have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
    have hpos1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
    have hrev1 := scPipe_hasParamDirectGen _
      (fun n q => scOf (subTwosCircuit (wOut1 n q))
        (subTwosCircuit_numInputs (wOut1 n q)) (subTwosCircuit_numOutputs (wOut1 n q)))
      (fun n q b => if hb : b.1 < wOut1 n q then ⟨b.1, by omega⟩
        else ⟨wOut1 n q + m1 n q * wOut1 n q + (b.1 - wOut1 n q), by omega⟩)
      (scShare_hasParamDirectGen _ _
        (compDualWordRawSC_gen m1 wT1 wOut1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _) hm1 hwT1 hwOut1)
        (scConstBits_gen ni1 wOut1 (fun n q => t1 n q + 1) hni1 hwOut1 (ls_add ht1 (ls_const 1))))
      (subTwosCircuit_hasParamDirectGen_param wOut1 hwOut1) (by
        have hm2 := isLogspaceComputableFn_weakenLast hm1
        have hwOut2 := isLogspaceComputableFn_weakenLast hwOut1
        have hb := ls_proj (Fin.last (k + 1))
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hb (ls_mul (ls_const 2) hwOut2)
            (ls_ifLt hb hwOut2 hb (ls_add (ls_add hwOut2 (ls_mul hm2 hwOut2)) (ls_sub hb hwOut2))) (ls_const 0)))
    exact scPipeDirect_hasParamDirectGen _
      (fun n q => scOf (eqBitsCircuit (wOut1 n q))
        (eqBitsCircuit_numInputs (wOut1 n q)) (eqBitsCircuit_numOutputs (wOut1 n q)))
      (scCastOut_gen (fun n q => (two_mul (wOut1 n q)).symm) _
        (scShare_hasParamDirectGen _ _ hrev1
          (scConstBits_gen ni1 wOut1 (fun n q => (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1) hni1 hwOut1 hpos1)))
      (eqBitsCircuit_hasParamDirectGen wOut1 hwOut1)
  dsimp only [compDualRevLetterSC]
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ hposSel hdw)
    (selectOneHotCircuit_hasParamDirectGen m wOut hm hwOut) ?_
  have hm1 := isLogspaceComputableFn_weakenLast hm
  have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hb := ls_proj (Fin.last k)
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb (ls_add hm1 (ls_mul hm1 hwOut1))
      (ls_ifLt hb hm1 hb (ls_add (ls_add hm1 hwOut1) (ls_sub hb hm1))) (ls_const 0))

private lemma compDualWordSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compDualWordSC m wT wOut hm0 hwT0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pd, hpd⟩ := compDualWordRawSC_size
  obtain ⟨pr, hpr⟩ := compDualRevLetterSC_size
  refine ⟨pd + Polynomial.X + Polynomial.X * (pr + Polynomial.C 1), fun m wT wOut hm0 hwT0 => ?_⟩
  have hd := hpd m wT wOut hm0 hwT0
  dsimp only [compDualWordSC]
  rw [scShare_size, scPipe_size, scWire_size]
  have harr := scArray_size_le (compNi m wT) wOut m _ (pr.eval (m + wT + wOut))
    (fun t => hpr m wT wOut hm0 hwT0 t)
  have hmul : m * (pr.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (pr.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma compDualWordSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compDualWordSC m wT wOut hm0 hwT0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cd, hcd⟩ := compDualWordRawSC_depth
  obtain ⟨cr, hcr⟩ := compDualRevLetterSC_depth
  refine ⟨cd + cr + 4, fun m wT wOut hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hd := hcd m wT wOut hm0 hwT0
  dsimp only [compDualWordSC]
  refine le_trans (scShare_depth _ _) (max_le ?_ ?_)
  · refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; nlinarith
  · exact scArray_depth_le _ _ _ _ _ fun t => le_trans (hcr m wT wOut hm0 hwT0 t) (by nlinarith)

private lemma compDualWordSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (compDualWordSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compDualWordSC]
  refine scShare_hasParamDirectGen _ _
    (scPipe_hasParamDirectGen _ _ _
      (compDualWordRawSC_gen m wT wOut hm_pos hwT_pos hm hwT hwOut)
      (scWireId_gen wOut hwOut) (by
        have hwOut1 := isLogspaceComputableFn_weakenLast hwOut
        have hb := ls_proj (Fin.last k)
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hb hwOut1 hb (ls_const 0))))
    (scArray_gen_clamped ni wOut m hm_pos _ hni hwOut hm ?_)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have ht1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  exact compDualRevLetterSC_gen m1 wT1 wOut1
    (fun n q => (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1)
    (fun n q => hm_pos n _) (fun n q => hwT_pos n _)
    (fun n q => (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).2)
    hm1 hwT1 hwOut1 ht1

private lemma compTNzSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (compTNzSC m wT).c.size ≤ p.eval (m + wT) := by
  refine ⟨Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 12 * Polynomial.X ^ 2, fun m wT => ?_⟩
  have hiz := isZeroCircuit_size wT
  have hnot : (bitwiseNotCircuit 1).size = 2 := rfl
  have hm2 : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hm2w : m * m * wT ≤ (m + wT) ^ 3 := by
    have : (m + wT) ^ 3 = (m + wT) ^ 2 * (m + wT) := by ring
    rw [this]; exact Nat.mul_le_mul hm2 (by omega)
  dsimp only [compTNzSC]
  rw [scPipeDirect_size, scWire_size, scCastOut_size]
  refine le_trans (Nat.add_le_add_left (scArray_size_le (m * m * wT) 1 (m * m) _ (5 * wT + 9) fun ij => by
    simp only [scPipeDirect_size, scWire_size, scOf]; omega) _) ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma compTNzSC_depth :
    ∃ c : ℕ, ∀ m wT, (compTNzSC m wT).c.circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  refine ⟨10, fun m wT => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlogW : Nat.log 2 (wT + 1) ≤ Nat.log 2 (m + wT + 2) := Nat.log_mono_right (by omega)
  have hiz := isZeroCircuit_circuitDepth wT
  have hnot := bitwiseNotCircuit_circuitDepth 1
  dsimp only [compTNzSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scWire_depth, scCastOut_depth]
  refine le_trans (Nat.add_le_add_left (scArray_depth_le (m * m * wT) 1 (m * m) _ (Nat.log 2 (wT + 1) + 7) fun ij => by
    refine le_trans (scPipeDirect_depth _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) ?_
    rw [scWire_depth]; simp only [scOf]; omega) _) ?_
  omega

private lemma compTNzSC_eval {m wT : ℕ} (x : Fin (compNi m wT) → Bool) (i j : Fin m) :
    scEval (compTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩ = true ↔
      ∃ b : Fin wT, x ⟨m + (i.1 * m + j.1) * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) m)
            (by dsimp only [compNi]; omega))⟩ = true := by
  dsimp only [compTNzSC]
  rw [scEval_scPipeDirect, scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_not1,
    scEval_scPipeDirect, Bool.not_eq_true']
  rw [Bool.eq_false_iff, ne_eq, scEval_isZero]
  simp only [scEval_scWire, not_forall, Bool.not_eq_false]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, by convert hb using 2; ext; dsimp only; omega⟩
  · rintro ⟨b, hb⟩; exact ⟨b, by convert hb using 2; ext; dsimp only; omega⟩

private lemma compTNzSC_gen {k : ℕ} (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun n p => (compTNzSC (m n p) (wT n p)).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  let mm : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p
  let mmw : ℕ → (Fin k → ℕ) → ℕ := fun n p => m n p * m n p * wT n p
  have hmm : IsLogspaceComputableFn k mm := ls_mul hm hm
  have hmmw : IsLogspaceComputableFn k mmw := ls_mul hmm hwT
  have hni : IsLogspaceComputableFn k ni := ls_add (ls_add hm hmmw) hm
  dsimp only [compTNzSC]
  refine scPipeDirect_hasParamDirectGen _ _
    (scWire_gen ni mmw _ hni hmmw (by
      have hm1 := isLogspaceComputableFn_weakenLast hm
      have hmmw1 := isLogspaceComputableFn_weakenLast hmmw
      have hk := ls_proj (Fin.last k)
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hk hmmw1 (ls_add hm1 hk) (ls_const 0))))
    (scCastOut_gen _ _ (scArray_gen_clamped mmw (fun _ _ => 1) mm
      (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _ hmmw (ls_const 1) hmm ?_))
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let mm1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mm n fun a => q a.castSucc
  let mmw1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => mmw n fun a => q a.castSucc
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hmm1 : IsLogspaceComputableFn (k + 1) mm1 := isLogspaceComputableFn_weakenLast hmm
  have hmmw1 : IsLogspaceComputableFn (k + 1) mmw1 := isLogspaceComputableFn_weakenLast hmmw
  have hij1 := ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) hmm1
  exact scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    (scPipeDirect_hasParamDirectGen _
      (fun n q => scOf (isZeroCircuit (wT1 n q)) (isZeroCircuit_numInputs (wT1 n q)) (isZeroCircuit_numOutputs (wT1 n q)))
      (scWire_gen mmw1 wT1 _ hmmw1 hwT1 (by
        have hwT2 := isLogspaceComputableFn_weakenLast hwT1
        have hij2 := isLogspaceComputableFn_weakenLast hij1
        have hb := ls_proj (Fin.last (k + 1))
        exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
          (ls_ifLt hb hwT2 (ls_add (ls_mul hij2 hwT2) hb) (ls_const 0))))
      (isZeroCircuit_hasParamDirectGen_param wT1 hwT1))
    (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))

private lemma compIsKernelSparseSC_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compIsKernelSparseSC m wT wOut hm0 hwT0).c.size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨ps, hps⟩ := componentSparseInSC_size
  obtain ⟨pt, hpt⟩ := compTNzSC_size
  obtain ⟨pp, hpp⟩ := popcountCircuit_size
  obtain ⟨pl, hpl⟩ := ltNatCircuit_size
  let B0 : Polynomial ℕ := ps + pt + Polynomial.C 10
  let B : Polynomial ℕ := Polynomial.X * (B0 + Polynomial.C 1) + pp + pl + ps + Polynomial.C 2 * Polynomial.X + Polynomial.C 20
  refine ⟨Polynomial.X * (B + Polynomial.C 1) + Polynomial.C 6 * Polynomial.X + Polynomial.C 10,
    fun m wT wOut hm0 hwT0 => ?_⟩
  have hs : (componentSparseInSC m wT hm0 hwT0).c.size ≤ ps.eval (m + wT + wOut) :=
    le_trans (hps m wT hm0 hwT0) (nat_poly_eval_mono ps (by omega))
  have ht : (compTNzSC m wT).c.size ≤ pt.eval (m + wT + wOut) :=
    le_trans (hpt m wT) (nat_poly_eval_mono pt (by omega))
  have hpop : (popcountCircuit m wOut).size ≤ pp.eval (m + wT + wOut) :=
    le_trans (hpp m wOut) (nat_poly_eval_mono pp (by omega))
  have hlt : (ltNatCircuit wOut).size ≤ pl.eval (m + wT + wOut) :=
    le_trans (hpl wOut) (nat_poly_eval_mono pl (by omega))
  have handM := balancedBoolTreeCircuit_size m false
  have hand1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
  have hor1 : (bitwiseOpCircuit 1 false).size = 3 := rfl
  have hnot1 : (bitwiseNotCircuit 1).size = 2 := rfl
  dsimp only [compIsKernelSparseSC]
  rw [scPipeDirect_size, scCastOut_size]
  refine le_trans (Nat.add_le_add_right (scArray_size_le (compNi m wT) 1 m _ (B.eval (m + wT + wOut)) fun j => by
    simp only [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scWire_size, scConst_size]
    have hinner : (scArray (compNi m wT) 1 m fun i =>
        scPipe (scShare (componentSparseInSC m wT hm0 hwT0) (compTNzSC m wT))
          (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
          fun b => if b.1 = 0 then ⟨m + m + i.1, by dsimp only [compSparseInOut]; omega⟩
            else ⟨compSparseInOut m + (i.1 * m + j.1), by have := mul_add_lt_mul_left i.2 j.2; omega⟩).c.size ≤
        m * (B0.eval (m + wT + wOut) + 1) :=
      scArray_size_le (compNi m wT) 1 m _ (B0.eval (m + wT + wOut)) fun i => by
        simp only [scPipe_size, scShare_size, scOf]
        dsimp only [B0]; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
    have hmul0 : m * (B0.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (B0.eval (m + wT + wOut) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [B, B0, scOf] at hmul0 hinner ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hmul0 hinner ⊢
    omega) _) ?_
  have hmul : m * (B.eval (m + wT + wOut) + 1) ≤ (m + wT + wOut) * (B.eval (m + wT + wOut) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [scOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hmul ⊢
  omega

private lemma compIsKernelSparseSC_depth :
    ∃ c : ℕ, ∀ m wT wOut (hm0 : m ≠ 0) (hwT0 : wT ≠ 0),
      (compIsKernelSparseSC m wT wOut hm0 hwT0).c.circuitDepth ≤
        c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨cs, hcs⟩ := componentSparseInSC_depth
  obtain ⟨ct, hct⟩ := compTNzSC_depth
  obtain ⟨cp, hcp⟩ := popcountCircuit_circuitDepth
  obtain ⟨cl, hcl⟩ := ltNatCircuit_circuitDepth
  refine ⟨cs + ct + 2 * cp + cl + 35, fun m wT wOut hm0 hwT0 => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
  have hlogMW : Nat.log 2 (m + wT + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogW : Nat.log 2 (wOut + 2) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.log_mono_right (by omega)
  have hlogM4 : Nat.log 2 (m + 4) ≤ 2 * Nat.log 2 (m + wT + wOut + 2) := by
    have hlt : m + wT + wOut + 2 < 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    have h2 : m + 4 < 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2) + 1) := by
      have : 2 ^ (Nat.log 2 (m + wT + wOut + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (m + wT + wOut + 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ, mul_comm]; omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : m + 4 ≠ 0)).mpr h2
    omega
  have hs := hcs m wT hm0 hwT0
  have ht := hct m wT
  have hpop := hcp m wOut
  have hlt := hcl wOut
  have handM := balancedBoolTreeCircuit_circuitDepth m false
  have hand1 := bitwiseOpCircuit_circuitDepth 1 true
  have hor1 := bitwiseOpCircuit_circuitDepth 1 false
  have hnot1 := bitwiseNotCircuit_circuitDepth 1
  dsimp only [compIsKernelSparseSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scArray_depth_le (compNi m wT) 1 m _
      ((cs + ct + 2 * cp + cl + 25) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2) fun j => by
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (max_le (c := (cs + ct + 2 * cp + cl + 18) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2) ?_ ?_) 1) _) ?_
    · refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
      rw [scWire_depth]; simp only [scOf]; nlinarith
    · refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (max_le (c := (cs + ct + 2 * cp + 12) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2) ?_ (by rw [scConst_depth]; exact Nat.zero_le _)) 1) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scArray_depth_le (compNi m wT) 1 m _
            ((cs + ct + 4) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2) fun i => by
          refine le_trans (scPipe_depth _ _ _) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (le_trans (scShare_depth _ _)
              (max_le (c := (cs + ct) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2) (by nlinarith) (by nlinarith))) 1) _) ?_
          simp only [scOf]; nlinarith) 1) _) ?_
        simp only [scOf]; nlinarith
      · simp only [scOf]; nlinarith
    · simp only [scOf]; nlinarith) 1) _) ?_
  simp only [scOf]; nlinarith

private lemma compIsKernelSparseSC_eval {m wT wOut : ℕ} (hm0 : m ≠ 0) (hwT : 2 ≤ wT)
    (hwOut : m < 2 ^ wOut) (hwOut3 : 3 < 2 ^ wOut)
    (isId inC0 : Fin m → Bool) (T : Fin m → Fin m → ℚ) (T_num : Fin m → Fin m → ℤ)
    (D Q : Fin m → ℤ) (x : Fin (compNi m wT) → Bool)
    (hc : CompInputSpec isId inC0 T T_num D Q x) :
    let inC : Fin m → Bool := fun i => (!isId i) && inC0 i
    scEval (compIsKernelSparseSC m wT wOut hm0 (by omega)) x ⟨0, by decide⟩ =
      isKernelSparseInC T inC := by
  intro inC
  have hwT0 : wT ≠ 0 := by omega
  have hsp := componentSparseInSC_eval hm0 hwT isId inC0 T T_num D Q x hc
  have hsc := scaled_T_props T T_num D Q hc.hD hc.hQ hc.hscale
  have htnz : ∀ i j : Fin m, scEval (compTNzSC m wT) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩ =
      decide (T i j ≠ 0) := by
    intro i j
    apply Bool.eq_iff_iff.mpr
    rw [compTNzSC_eval, decide_eq_true_eq, ← hsc.1 i j, ← hc.hT_num i j, ne_eq,
      bitsToInt_eq_zero_iff (by omega : 0 < wT)]
    simp only [not_forall, Bool.not_eq_false]
  apply Bool.eq_iff_iff.mpr
  dsimp only [compIsKernelSparseSC, isKernelSparseInC]
  rw [scEval_scPipeDirect, scEval_treeAnd, decide_eq_true_eq]
  refine forall_congr' fun j => ?_
  rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_or1]
  simp only [scEval_scCastOut]
  rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide)]
  rw [scEval_scPipeDirect, scEval_not1, scEval_scPipe, scEval_scWire, hsp.2.1 j]
  rw [scEval_scPipeDirect, scEval_ltNat]
  let hitsJ := scCastOut (mul_one m) (scArray (compNi m wT) 1 m fun i =>
    scPipe (scShare (componentSparseInSC m wT hm0 hwT0) (compTNzSC m wT))
      (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      fun b => if b.1 = 0 then ⟨m + m + i.1, by dsimp only [compSparseInOut]; omega⟩
        else ⟨compSparseInOut m + (i.1 * m + j.1), by have := mul_add_lt_mul_left i.2 j.2; omega⟩)
  have hL : bitsToNat (fun i : Fin wOut =>
      scEval (scCastOut (two_mul wOut).symm
        (scShare (scPipeDirect hitsJ (scOf (popcountCircuit m wOut) (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)))
          (scConst (compNi m wT) wOut fun b => decide ((3 / 2 ^ b.1) % 2 = 1)))) x ⟨i.1, by omega⟩) =
      kerDegInC T inC j := by
    have heq : (fun i : Fin wOut =>
        scEval (scCastOut (two_mul wOut).symm
          (scShare (scPipeDirect hitsJ (scOf (popcountCircuit m wOut) (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)))
            (scConst (compNi m wT) wOut fun b => decide ((3 / 2 ^ b.1) % 2 = 1)))) x ⟨i.1, by omega⟩) =
        fun i : Fin wOut => scEval (scOf (popcountCircuit m wOut)
          (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut))
          (fun a => isRowRep T inC a && decide (T a j ≠ 0)) i := by
      funext b
      rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ b.2, scEval_scPipeDirect]
      congr 1; funext a
      dsimp only [hitsJ]
      rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipe, scEval_and1]
      simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
      rw [scEval_scShare_left _ _ _ _ (by dsimp only [compSparseInOut]; omega),
        scEval_scShare_right _ _ _ _ (by dsimp only [compSparseInOut]; omega), hsp.2.2.1 a]
      have hsub : (⟨compSparseInOut m + (a.1 * m + j.1) - compSparseInOut m, by have := mul_add_lt_mul_left a.2 j.2; omega⟩ : Fin (m * m)) =
          ⟨a.1 * m + j.1, mul_add_lt_mul_left a.2 j.2⟩ := Fin.ext (Nat.add_sub_cancel_left _ _)
      rw [hsub, htnz a j]
    rw [heq, scEval_popcount m wOut _ hwOut]
    dsimp only [kerDegInC]
    rw [filter_finRange_length_eq_sum]
  have hR : bitsToNat (fun i : Fin wOut =>
      scEval (scCastOut (two_mul wOut).symm
        (scShare (scPipeDirect hitsJ (scOf (popcountCircuit m wOut) (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)))
          (scConst (compNi m wT) wOut fun b => decide ((3 / 2 ^ b.1) % 2 = 1)))) x ⟨wOut + i.1, by omega⟩) = 3 := by
    have heq : (fun i : Fin wOut =>
        scEval (scCastOut (two_mul wOut).symm
          (scShare (scPipeDirect hitsJ (scOf (popcountCircuit m wOut) (popcountCircuit_numInputs m wOut) (popcountCircuit_numOutputs m wOut)))
            (scConst (compNi m wT) wOut fun b => decide ((3 / 2 ^ b.1) % 2 = 1)))) x ⟨wOut + i.1, by omega⟩) =
        fun i : Fin wOut => decide ((3 / 2 ^ i.1) % 2 = 1) := by
      funext b
      rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega), scEval_scConst]
      simp only [Nat.add_sub_cancel_left]
    rw [heq]; exact bitsToNat_encode 3 hwOut3
  change (!isColRep T inC j || decide (bitsToNat _ < bitsToNat _)) = true ↔ _
  rw [hL, hR]
  cases isColRep T inC j <;> simp; omega

private lemma compIsKernelSparseSC_gen {k : ℕ} (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hwT_pos : ∀ n p, 0 < wT n p)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p =>
      (compIsKernelSparseSC (m n p) (wT n p) (wOut n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hwT_pos n p))).c) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  have hni : IsLogspaceComputableFn k ni :=
    ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  dsimp only [compIsKernelSparseSC]
  refine scPipeDirect_hasParamDirectGen _
    (fun n p => scOf (balancedBoolTreeCircuit (m n p) false)
      (balancedBoolTreeCircuit_numInputs (m n p) false) (balancedBoolTreeCircuit_numOutputs (m n p) false))
    (scCastOut_gen _ _ (scArray_gen_clamped ni (fun _ _ => 1) m hm_pos _ hni (ls_const 1) hm ?_))
    (balancedBoolTreeCircuit_hasParamDirectGen m false hm)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n fun a => q a.castSucc
  let wT1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wT n fun a => q a.castSucc
  let wOut1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => wOut n fun a => q a.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => ni n fun a => q a.castSucc
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hwT1 : IsLogspaceComputableFn (k + 1) wT1 := isLogspaceComputableFn_weakenLast hwT
  have hwOut1 : IsLogspaceComputableFn (k + 1) wOut1 := isLogspaceComputableFn_weakenLast hwOut
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := isLogspaceComputableFn_weakenLast hni
  have hj1 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hsp1 := componentSparseInSC_gen m1 wT1 (fun n q => hm_pos n _) (fun n q => hwT_pos n _) hm1 hwT1
  have hnotCol := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    (scPipe_hasParamDirectGen _ _
      (fun n q _ => ⟨m1 n q + (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1,
        by dsimp only [compSparseInOut]; omega⟩)
      hsp1 (scWireId_gen (fun _ _ => 1) (ls_const 1)) (by
      have hm2 := isLogspaceComputableFn_weakenLast hm1
      have hj2 := isLogspaceComputableFn_weakenLast hj1
      have hb := ls_proj (Fin.last (k + 1))
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt hb (ls_const 1) (ls_add hm2 hj2) (ls_const 0))))
    (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  have hdegHits : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let j := optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)
      (scCastOut (mul_one (m1 n q)) (scArray (ni1 n q) 1 (m1 n q) fun i =>
        scPipe (scShare (componentSparseInSC (m1 n q) (wT1 n q) (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hwT_pos n _)))
            (compTNzSC (m1 n q) (wT1 n q)))
          (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
          fun b => if b.1 = 0 then ⟨m1 n q + m1 n q + i.1, by dsimp only [compSparseInOut]; omega⟩
            else ⟨compSparseInOut (m1 n q) + (i.1 * m1 n q + j.1), by have := mul_add_lt_mul_left i.2 j.2; omega⟩)).c) := by
    refine scCastOut_gen _ _ (scArray_gen_clamped ni1 (fun _ _ => 1) m1 (fun n q => hm_pos n _) _ hni1 (ls_const 1) hm1 ?_)
    let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n fun a => q a.castSucc
    let wT2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => wT1 n fun a => q a.castSucc
    have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
    have hwT2 : IsLogspaceComputableFn (k + 2) wT2 := isLogspaceComputableFn_weakenLast hwT1
    have hj2 := isLogspaceComputableFn_weakenLast hj1
    have hi2 := ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
    refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _
        (componentSparseInSC_gen m2 wT2 (fun n q => hm_pos n _) (fun n q => hwT_pos n _) hm2 hwT2)
        (compTNzSC_gen m2 wT2 (fun n q => hm_pos n _) hm2 hwT2))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
    have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hj3 := isLogspaceComputableFn_weakenLast hj2
    have hi3 := isLogspaceComputableFn_weakenLast hi2
    have hb := ls_proj (Fin.last (k + 2))
    have hsp3 := ls_add (ls_add (ls_add (ls_add hm3 hm3) hm3) (ls_mul hm3 hm3)) (ls_mul hm3 hm3)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb (ls_const 2)
        (ls_ifEq hb (ls_const 0) (ls_add (ls_add hm3 hm3) hi3) (ls_add hsp3 (ls_add (ls_mul hi3 hm3) hj3)))
        (ls_const 0))
  have hdegJ := scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (popcountCircuit (m1 n q) (wOut1 n q))
      (popcountCircuit_numInputs (m1 n q) (wOut1 n q)) (popcountCircuit_numOutputs (m1 n q) (wOut1 n q)))
    hdegHits (popcountCircuit_hasParamDirectGen m1 wOut1 hm1 hwOut1)
  have hle2 := scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (ltNatCircuit (wOut1 n q)) (ltNatCircuit_numInputs (wOut1 n q)) (ltNatCircuit_numOutputs (wOut1 n q)))
    (scCastOut_gen (fun n q => (two_mul (wOut1 n q)).symm) _
      (scShare_hasParamDirectGen _ _ hdegJ (scConstBits_gen ni1 wOut1 (fun _ _ => 3) hni1 hwOut1 (ls_const 3))))
    (ltNatCircuit_hasParamDirectGen wOut1 hwOut1)
  exact scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))
    (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hnotCol hle2))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))

lemma componentWordCircuit_size :
    ∃ p : Polynomial ℕ, ∀ m wT wOut,
      (componentWordCircuit m wT wOut).size ≤ p.eval (m + wT + wOut) := by
  obtain ⟨pk, hpk⟩ := compIsKernelSparseSC_size
  obtain ⟨pp, hpp⟩ := compPrimalWordSC_size
  obtain ⟨pd, hpd⟩ := compDualWordSC_size
  refine ⟨pk + pp + pd + Polynomial.C 14 * Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X + Polynomial.C 20,
    fun m wT wOut => ?_⟩
  dsimp only [componentWordCircuit, componentWordSC]
  by_cases hdeg : m = 0 ∨ wT = 0 ∨ wOut = 0
  · rw [dif_pos hdeg, scConst_size]
    have hmw : m * wOut ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    rw [dif_neg (by omega)]
    dsimp only [componentWordNonDegSC]
    have h1 := hpk m wT wOut hm0 hwT0
    have h2 := hpp m wT wOut hm0 hwT0
    have h3 := hpd m wT wOut hm0 hwT0
    have hmux := muxCircuit_size (wOut + m * wOut)
    have hmw : m * wOut ≤ (m + wT + wOut) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    simp only [scPipeDirect_size, scCastOut_size, scShare_size, scOf,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith

lemma componentWordCircuit_depth :
    ∃ c : ℕ, ∀ m wT wOut,
      (componentWordCircuit m wT wOut).circuitDepth ≤ c * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by
  obtain ⟨ck, hck⟩ := compIsKernelSparseSC_depth
  obtain ⟨cp, hcp⟩ := compPrimalWordSC_depth
  obtain ⟨cd, hcd⟩ := compDualWordSC_depth
  refine ⟨ck + cp + cd + 10, fun m wT wOut => ?_⟩
  dsimp only [componentWordCircuit, componentWordSC]
  by_cases hdeg : m = 0 ∨ wT = 0 ∨ wOut = 0
  · rw [dif_pos hdeg, scConst_depth]; exact Nat.zero_le _
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    rw [dif_neg (by omega)]
    dsimp only [componentWordNonDegSC]
    have hlog1 : 1 ≤ Nat.log 2 (m + wT + wOut + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hsq : Nat.log 2 (m + wT + wOut + 2) ≤ (Nat.log 2 (m + wT + wOut + 2)) ^ 2 := by nlinarith
    have h1 := hck m wT wOut hm0 hwT0
    have h2 := hcp m wT wOut hm0 hwT0
    have h3 := hcd m wT wOut hm0 hwT0
    have hmux := muxCircuit_circuitDepth (wOut + m * wOut)
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    have hsh : (scShare (compIsKernelSparseSC m wT wOut hm0 hwT0)
        (scShare (compPrimalWordSC m wT wOut hm0 hwT0) (compDualWordSC m wT wOut hm0 hwT0))).c.circuitDepth ≤
        (ck + cp + cd) * (Nat.log 2 (m + wT + wOut + 2)) ^ 2 :=
      le_trans (scShare_depth _ _) (max_le (by nlinarith)
        (le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))))
    simp only [scOf]; nlinarith

lemma componentWordSC_eval {d m wT wOut : ℕ} [NeZero d]
    (hm0 : m ≠ 0) (hwT : 2 ≤ wT) (hwOut0 : wOut ≠ 0)
    (hwOut : m < 2 ^ wOut) (hwOut3 : 3 < 2 ^ wOut)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) (hvalid : IsValidRatInput d m P)
    (r : Fin m) (hr_notId : isIdMat (P r) = false)
    (T_num : Fin m → Fin m → ℤ) (D Q : Fin m → ℤ)
    (x : Fin (compNi m wT) → Bool)
    (hc : CompInputSpec (fun i => isIdMat (P i)) (fun i => (!isIdMat (P i)) && sameSCC P r i)
      (contactArray P) T_num D Q x) :
    let w := componentWord P r
    w.length ≤ m ∧
    (bitsToNat (fun b : Fin wOut =>
      scEval (componentWordSC m wT wOut) x ⟨b.1, by omega⟩) = w.length) ∧
    (∀ (t : Fin m) (ht : t.1 < w.length),
      bitsToNat (fun b : Fin wOut =>
        scEval (componentWordSC m wT wOut) x
          ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) =
        (w[t.1]'ht).1) := by
  intro w
  have hwT0 : wT ≠ 0 := by omega
  have hndeg : ¬ (m = 0 ∨ wT = 0 ∨ wOut = 0) := by omega
  let T := contactArray P
  let inC : Fin m → Bool := fun i => (!isIdMat (P i)) && sameSCC P r i
  have hinC_eq : (fun i : Fin m => (!isIdMat (P i)) && ((!isIdMat (P i)) && sameSCC P r i)) = inC := by
    funext i; dsimp only [inC]; cases isIdMat (P i) <;> simp
  have hsp := componentSparseInSC_eval hm0 hwT _ _ T T_num D Q x hc
  dsimp only at hsp; rw [hinC_eq] at hsp
  have hsc := scaled_T_props T T_num D Q hc.hD hc.hQ hc.hscale
  have hdiag : ∀ i : Fin m, inC i = true → T i i ≠ 0 := by
    intro i hi
    simp only [inC, Bool.and_eq_true, Bool.not_eq_true'] at hi
    have hcor : IsCorankOneProj (ratMatToEnd (P i)) := by
      rcases hvalid.2 i with h1 | hc1
      · exfalso; exact Bool.false_ne_true (hi.1.symm.trans ((isIdMat_eq_true_iff (P i)).mpr h1))
      · exact hc1
    have hsum := (corankOne_trace_one_and_pivot hcor).2.2.2
    dsimp only [T, contactArray]; rw [hsum]; exact one_ne_zero
  have hr_inC : inC r = true := by
    simp only [inC, hr_notId, Bool.not_false, Bool.true_and]
    exact (sameSCC_equiv_and_rep P).1.refl r
  obtain ⟨hrow_ex, hcol_ex⟩ := prop_exists_rep_of_diag_ne_zero T inC hdiag r hr_inC
  have hinC_pt : ∀ k : Fin m, (!isIdMat (P k) && (!isIdMat (P k) && sameSCC P r k)) = inC k :=
    congrFun hinC_eq
  simp_rw [hinC_pt] at hsp
  have hprim : let wp := buildSparsePrimalWord T (colRepInC T inC) (rowRepInC T inC) (isColRep T inC) (isRowRep T inC) inC
      wp.length ≤ m ∧
      (bitsToNat (fun b : Fin wOut => scEval (compPrimalWordSC m wT wOut hm0 hwT0) x ⟨b.1, by omega⟩) = wp.length) ∧
      (∀ (t : Fin m) (ht : t.1 < wp.length),
        bitsToNat (fun b : Fin wOut => scEval (compPrimalWordSC m wT wOut hm0 hwT0) x
          ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) = (wp[t.1]'ht).1) := by
    intro wp
    let xP : Fin (sparseNi m wT) → Bool := fun b =>
      match (if hb : b.1 < compSparseInOut m then Sum.inr ⟨b.1, hb⟩
        else Sum.inl ⟨m + (b.1 - compSparseInOut m),
          by have hb2 := b.2; dsimp only [compSparseInOut, compNi, sparseNi] at hb2 ⊢; omega⟩) with
      | Sum.inl j => x j | Sum.inr j => scEval (componentSparseInSC m wT hm0 hwT0) x j
    have hspecP : SparseInputSpec T (colRepInC T inC) (rowRepInC T inC) (isColRep T inC) (isRowRep T inC) inC xP := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; dsimp only [xP]; rw [dif_pos (by dsimp only [compSparseInOut]; omega)]; exact hsp.1 k
      · intro j; dsimp only [xP]; rw [dif_pos (by dsimp only [compSparseInOut]; omega)]; exact hsp.2.1 j
      · intro i; dsimp only [xP]; rw [dif_pos (by dsimp only [compSparseInOut]; omega)]; exact hsp.2.2.1 i
      · intro k j hk; dsimp only [xP]
        rw [dif_pos (by have := mul_add_lt_mul_left k.2 j.2; dsimp only [compSparseInOut]; omega)]
        exact hsp.2.2.2.1 k j hk
      · intro k i hk; dsimp only [xP]
        rw [dif_pos (by have := mul_add_lt_mul_left k.2 i.2; dsimp only [compSparseInOut]; omega)]
        exact hsp.2.2.2.2 k i hk
      · intro i j
        have hbits : (fun b : Fin wT => xP ⟨m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1,
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) _)⟩) =
            fun b : Fin wT => x ⟨m + (i.1 * m + j.1) * wT + b.1,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) m)
                  (by dsimp only [compNi]; omega))⟩ := by
          funext b; dsimp only [xP]; rw [dif_neg (by dsimp only [compSparseInOut]; omega)]
          dsimp only; congr 1; ext; dsimp only [compSparseInOut]; omega
        rw [← hsc.1 i j, ← hc.hT_num i j, ne_eq, bitsToInt_eq_zero_iff (by omega : 0 < wT)]
        simp only [not_forall, Bool.not_eq_false]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, by rw [← congrFun hbits b]; exact hb⟩
        · rintro ⟨b, hb⟩; exact ⟨b, by rw [congrFun hbits b]; exact hb⟩
    have hev := sparseSideWordSC_eval hm0 hwT0 hwOut0 hwOut (by omega) T
      (colRepInC T inC) (rowRepInC T inC) (isColRep T inC) (isRowRep T inC) inC xP hspecP hrow_ex
    refine ⟨hev.1, ?_, ?_⟩
    · rw [← hev.2.1]; congr 1; funext b; dsimp only [compPrimalWordSC]; rw [scEval_scCompose]
      congr 1; funext i; dsimp only [xP]; split_ifs <;> rfl
    · intro t ht; rw [← hev.2.2 t ht]; congr 1; funext b; dsimp only [compPrimalWordSC]; rw [scEval_scCompose]
      congr 1; funext i; dsimp only [xP]; split_ifs <;> rfl
  have hdualRaw : let wd := buildSparsePrimalWord (fun a b => T b a) (rowRepInC T inC) (colRepInC T inC) (isRowRep T inC) (isColRep T inC) inC
      wd.length ≤ m ∧
      (bitsToNat (fun b : Fin wOut => scEval (compDualWordRawSC m wT wOut hm0 hwT0) x ⟨b.1, by omega⟩) = wd.length) ∧
      (∀ (t : Fin m) (ht : t.1 < wd.length),
        bitsToNat (fun b : Fin wOut => scEval (compDualWordRawSC m wT wOut hm0 hwT0) x
          ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) = (wd[t.1]'ht).1) := by
    intro wd
    let xD : Fin (sparseNi m wT) → Bool := fun b =>
      match (if hb1 : b.1 < m then Sum.inr ⟨b.1, by dsimp only [compSparseInOut]; omega⟩
        else if hb2 : b.1 < m + m then Sum.inr ⟨m + m + (b.1 - m), by dsimp only [compSparseInOut]; omega⟩
        else if hb3 : b.1 < m + m + m then Sum.inr ⟨m + (b.1 - (m + m)), by dsimp only [compSparseInOut]; omega⟩
        else if hb4 : b.1 < m + m + m + m * m then
          Sum.inr ⟨m + m + m + m * m + (b.1 - (m + m + m)), by dsimp only [compSparseInOut]; omega⟩
        else if hb5 : b.1 < compSparseInOut m then
          Sum.inr ⟨m + m + m + (b.1 - (m + m + m + m * m)),
            by dsimp only [compSparseInOut] at hb5 ⊢; omega⟩
        else
          let rest := b.1 - compSparseInOut m; let ij := rest / wT; let bit := rest % wT
          let i := ij / m; let j := ij % m
          have hrest : rest < m * m * wT := by
            have hb2 := b.2; dsimp only [rest, compSparseInOut, sparseNi] at hb2 hb5 ⊢; omega
          have hi : i < m := div_div_lt_of_lt_mul3 hrest
          have hj : j < m := Nat.mod_lt ij (Nat.pos_of_ne_zero hm0)
          have hbit : bit < wT := Nat.mod_lt rest (Nat.pos_of_ne_zero hwT0)
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hi) hbit
          Sum.inl ⟨m + (j * m + i) * wT + bit, by dsimp only [compNi]; omega⟩) with
      | Sum.inl j => x j | Sum.inr j => scEval (componentSparseInSC m wT hm0 hwT0) x j
    have hspecD : SparseInputSpec (fun a b => T b a) (rowRepInC T inC) (colRepInC T inC) (isRowRep T inC) (isColRep T inC) inC xD := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; dsimp only [xD]; rw [dif_pos k.2]; exact hsp.1 k
      · intro j; dsimp only [xD]; rw [dif_neg (by omega), dif_pos (by omega)]
        simpa only [Nat.add_sub_cancel_left] using hsp.2.2.1 j
      · intro i; dsimp only [xD]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        simpa only [Nat.add_sub_cancel_left] using hsp.2.1 i
      · intro k j hk; dsimp only [xD]
        have hlt := mul_add_lt_mul_left k.2 j.2
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        convert hsp.2.2.2.2 k j hk using 2; ext; dsimp only; omega
      · intro k i hk; dsimp only [xD]
        have hlt := mul_add_lt_mul_left k.2 i.2
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_pos (by dsimp only [compSparseInOut]; omega)]
        convert hsp.2.2.2.1 k i hk using 2; ext; dsimp only; omega
      · intro i j
        have hbits : (fun b : Fin wT => xD ⟨m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1,
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) _)⟩) =
            fun b : Fin wT => x ⟨m + (j.1 * m + i.1) * wT + b.1,
              lt_of_eq_of_lt (Nat.add_assoc _ _ _)
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left j.2 i.2) b.2) m)
                  (by dsimp only [compNi]; omega))⟩ := by
          funext b; dsimp only [xD]
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
            dif_neg (by dsimp only [compSparseInOut]; omega)]
          have hrest : m + m + m + m * m + m * m + (i.1 * m + j.1) * wT + b.1 - compSparseInOut m =
              (i.1 * m + j.1) * wT + b.1 := by dsimp only [compSparseInOut]; omega
          have hdivW : ((i.1 * m + j.1) * wT + b.1) / wT = i.1 * m + j.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hwT0),
              Nat.div_eq_of_lt b.2, zero_add]
          have hmodW : ((i.1 * m + j.1) * wT + b.1) % wT = b.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
          have hdivM : (i.1 * m + j.1) / m = i.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
              Nat.div_eq_of_lt j.2, zero_add]
          have hmodM : (i.1 * m + j.1) % m = j.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
          dsimp only; congr 1; ext; dsimp only; rw [hrest, hdivW, hmodW, hdivM, hmodM]
        rw [← hsc.1 j i, ← hc.hT_num j i, ne_eq, bitsToInt_eq_zero_iff (by omega : 0 < wT)]
        simp only [not_forall, Bool.not_eq_false]
        constructor
        · rintro ⟨b, hb⟩; exact ⟨b, by rw [← congrFun hbits b]; exact hb⟩
        · rintro ⟨b, hb⟩; exact ⟨b, by rw [congrFun hbits b]; exact hb⟩
    have hev := sparseSideWordSC_eval hm0 hwT0 hwOut0 hwOut (by omega) (fun a b => T b a)
      (rowRepInC T inC) (colRepInC T inC) (isRowRep T inC) (isColRep T inC) inC xD hspecD hcol_ex
    refine ⟨hev.1, ?_, ?_⟩
    · rw [← hev.2.1]; congr 1; funext b; dsimp only [compDualWordRawSC]; rw [scEval_scCompose]
      congr 1; funext i; dsimp only [xD]; split_ifs <;> rfl
    · intro t ht; rw [← hev.2.2 t ht]; congr 1; funext b; dsimp only [compDualWordRawSC]; rw [scEval_scCompose]
      congr 1; funext i; dsimp only [xD]; split_ifs <;> rfl
  have hdual : let wd := (buildSparsePrimalWord (fun a b => T b a) (rowRepInC T inC) (colRepInC T inC) (isRowRep T inC) (isColRep T inC) inC).reverse
      wd.length ≤ m ∧
      (bitsToNat (fun b : Fin wOut => scEval (compDualWordSC m wT wOut hm0 hwT0) x ⟨b.1, by omega⟩) = wd.length) ∧
      (∀ (t : Fin m) (ht : t.1 < wd.length),
        bitsToNat (fun b : Fin wOut => scEval (compDualWordSC m wT wOut hm0 hwT0) x
          ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) = (wd[t.1]'ht).1) := by
    intro wd
    let wdRaw := buildSparsePrimalWord (fun a b => T b a) (rowRepInC T inC) (colRepInC T inC) (isRowRep T inC) (isColRep T inC) inC
    have hlen_rev : wd.length = wdRaw.length := List.length_reverse
    refine ⟨by rw [hlen_rev]; exact hdualRaw.1, ?_, ?_⟩
    · rw [hlen_rev, ← hdualRaw.2.1]
      congr 1; funext b
      dsimp only [compDualWordSC]
      rw [scEval_scShare_left _ _ _ _ b.2, scEval_scPipe, scEval_scWire]
      rfl
    · intro t ht
      have ht_raw : t.1 < wdRaw.length := by rw [← hlen_rev]; exact ht
      have hpos0_lt : wdRaw.length - (t.1 + 1) < wdRaw.length := by omega
      let pos0 : Fin m := ⟨wdRaw.length - (t.1 + 1), lt_of_lt_of_le hpos0_lt hdualRaw.1⟩
      have hrevPos : bitsToNat (fun b : Fin wOut =>
          scEval (scPipe (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
              (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1)))
            (scOf (subTwosCircuit wOut) (subTwosCircuit_numInputs wOut) (subTwosCircuit_numOutputs wOut))
            fun b => if hb : b.1 < wOut then ⟨b.1, by omega⟩
              else ⟨wOut + m * wOut + (b.1 - wOut), by omega⟩) x b) = pos0.1 := by
        simp_rw [scEval_scPipe]
        have hL : bitsToNat (fun i : Fin wOut => scEval (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
            (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1))) x
            (if hb : i.1 < wOut then ⟨i.1, by omega⟩ else ⟨wOut + m * wOut + (i.1 - wOut), by omega⟩)) = wdRaw.length := by
          rw [← hdualRaw.2.1]; congr 1; funext i
          rw [dif_pos i.2, scEval_scShare_left _ _ _ _ (by omega)]
        have hR : bitsToNat (fun i : Fin wOut => scEval (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
            (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1))) x
            (if hb : wOut + i.1 < wOut then ⟨wOut + i.1, by omega⟩
             else ⟨wOut + m * wOut + (wOut + i.1 - wOut), by omega⟩)) = t.1 + 1 := by
          have heq : (fun i : Fin wOut => scEval (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
              (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1))) x
              (if hb : wOut + i.1 < wOut then ⟨wOut + i.1, by omega⟩
               else ⟨wOut + m * wOut + (wOut + i.1 - wOut), by omega⟩)) =
              fun i : Fin wOut => decide (((t.1 + 1) / 2 ^ i.1) % 2 = 1) := by
            funext i
            rw [dif_neg (by omega), scEval_scShare_right _ _ _ _ (by omega), scEval_scConst]
            simp only [Nat.add_sub_cancel_left]
          rw [heq]; exact bitsToNat_encode (t.1 + 1) (lt_of_le_of_lt (by omega : t.1 + 1 ≤ m) hwOut)
        rw [scEval_subTwos_nat wOut (by omega) _ (by rw [hL, hR]; omega), hL, hR]
      have hbits : (fun b : Fin wOut => scEval (compDualWordSC m wT wOut hm0 hwT0) x
          ⟨wOut + t.1 * wOut + b.1, by have := mul_add_lt_mul_left t.2 b.2; omega⟩) =
          fun b : Fin wOut => scEval (compDualWordRawSC m wT wOut hm0 hwT0) x
            ⟨wOut + pos0.1 * wOut + b.1, by have := mul_add_lt_mul_left pos0.2 b.2; omega⟩ := by
        funext b
        dsimp only [compDualWordSC]
        rw [scEval_scShare_right _ _ _ _ (by omega)]
        have hsub : (⟨wOut + t.1 * wOut + b.1 - wOut, by have := mul_add_lt_mul_left t.2 b.2; omega⟩ : Fin (m * wOut)) =
            ⟨t.1 * wOut + b.1, mul_add_lt_mul_left t.2 b.2⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, scEval_scArray_w (Nat.pos_of_ne_zero hwOut0)]
        dsimp only [compDualRevLetterSC]
        rw [scEval_scPipe]
        let revPosSC : SC (compNi m wT) wOut :=
          scPipe (scShare (compDualWordRawSC m wT wOut hm0 hwT0)
            (scConst (compNi m wT) wOut fun b => decide (((t.1 + 1) / 2 ^ b.1) % 2 = 1)))
          (scOf (subTwosCircuit wOut) (subTwosCircuit_numInputs wOut) (subTwosCircuit_numOutputs wOut))
          fun b => if hb : b.1 < wOut then ⟨b.1, by omega⟩
            else ⟨wOut + m * wOut + (b.1 - wOut), by omega⟩
        have hpos_iff : ∀ pos : Fin m,
            scEval (scCastOut (mul_one m) (scArray (compNi m wT) 1 m fun pos =>
              scPipeDirect (scCastOut (two_mul wOut).symm
                (scShare revPosSC (scConst (compNi m wT) wOut fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1))))
              (scOf (eqBitsCircuit wOut) (eqBitsCircuit_numInputs wOut) (eqBitsCircuit_numOutputs wOut)))) x pos = true ↔
              pos = pos0 := by
          intro pos
          rw [scEval_scCastOut, scEval_scArray_one, scEval_scPipeDirect, scEval_eqBits_nat]
          have h1 : bitsToNat (fun i : Fin wOut => scEval (scCastOut (two_mul wOut).symm
              (scShare revPosSC (scConst (compNi m wT) wOut fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1)))) x ⟨i.1, by omega⟩) = pos0.1 := by
            rw [← hrevPos]; congr 1; funext i; rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ i.2]
          have h2 : bitsToNat (fun i : Fin wOut => scEval (scCastOut (two_mul wOut).symm
              (scShare revPosSC (scConst (compNi m wT) wOut fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1)))) x ⟨wOut + i.1, by omega⟩) = pos.1 := by
            have : (fun i : Fin wOut => scEval (scCastOut (two_mul wOut).symm
                (scShare revPosSC (scConst (compNi m wT) wOut fun b => decide ((pos.1 / 2 ^ b.1) % 2 = 1)))) x ⟨wOut + i.1, by omega⟩) =
                fun i : Fin wOut => decide ((pos.1 / 2 ^ i.1) % 2 = 1) := by
              funext i; rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega), scEval_scConst]
              simp only [Nat.add_sub_cancel_left]
            rw [this]; exact bitsToNat_encode pos.1 (lt_trans pos.2 hwOut)
          rw [h1, h2, Fin.ext_iff, eq_comm]
        rw [scEval_selOH_unique m wOut _ pos0
          (by rw [dif_pos pos0.2, scEval_scShare_left _ _ _ _ pos0.2]; exact (hpos_iff pos0).mpr rfl)
          (fun pos hpos => by rw [dif_pos pos.2, scEval_scShare_left _ _ _ _ pos.2] at hpos; exact (hpos_iff pos).mp hpos) b]
        rw [dif_neg (by dsimp only; omega), scEval_scShare_right _ _ _ _ (by omega)]
        congr 1; ext; dsimp only; omega
      rw [hbits, hdualRaw.2.2 pos0 hpos0_lt]
      dsimp only [wd, pos0]
      rw [List.getElem_reverse]
      congr 1; congr 1; dsimp only [wdRaw]; omega
  have hks := compIsKernelSparseSC_eval hm0 hwT hwOut hwOut3 _ _ T T_num D Q x hc
  dsimp only at hks; rw [hinC_eq] at hks
  have hmux_eval : ∀ o : Fin (wOut + m * wOut),
      scEval (componentWordSC m wT wOut) x o =
        if isKernelSparseInC T inC then
          scEval (compPrimalWordSC m wT wOut hm0 hwT0) x o
        else
          scEval (compDualWordSC m wT wOut hm0 hwT0) x o := by
    intro o
    dsimp only [componentWordSC]
    rw [dif_neg hndeg]
    dsimp only [componentWordNonDegSC]
    rw [scEval_scPipeDirect, scEval_mux]
    let muxIn : SC (compNi m wT) (1 + 2 * (wOut + m * wOut)) :=
      scCastOut (by ring : 1 + ((wOut + m * wOut) + (wOut + m * wOut)) = 1 + 2 * (wOut + m * wOut))
        (scShare (compIsKernelSparseSC m wT wOut hm0 hwT0)
          (scShare (compPrimalWordSC m wT wOut hm0 hwT0) (compDualWordSC m wT wOut hm0 hwT0)))
    have hc_eq : scEval muxIn x ⟨0, by omega⟩ = isKernelSparseInC T inC := by
      dsimp only [muxIn]; rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ (by dsimp only; omega), hks]
    have ht_eq : scEval muxIn x ⟨1 + o.1, by omega⟩ =
        scEval (compPrimalWordSC m wT wOut hm0 hwT0) x o := by
      dsimp only [muxIn]; rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega)]
      have ho1 : (⟨1 + o.1 - 1, by omega⟩ : Fin ((wOut + m * wOut) + (wOut + m * wOut))) =
          ⟨o.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ho1, scEval_scShare_left _ _ _ _ o.2]
    have hf_eq : scEval muxIn x ⟨1 + (wOut + m * wOut) + o.1, by omega⟩ =
        scEval (compDualWordSC m wT wOut hm0 hwT0) x o := by
      dsimp only [muxIn]; rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ (by dsimp only; omega)]
      have ho2 : (⟨1 + (wOut + m * wOut) + o.1 - 1, by omega⟩ : Fin ((wOut + m * wOut) + (wOut + m * wOut))) =
          ⟨(wOut + m * wOut) + o.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ho2, scEval_scShare_right _ _ _ _ (by omega)]
      have ho3 : (⟨wOut + m * wOut + o.1 - (wOut + m * wOut), by omega⟩ : Fin (wOut + m * wOut)) = o :=
        Fin.ext (by dsimp only; omega)
      rw [ho3]
    change (if scEval muxIn x ⟨0, by omega⟩ = true then scEval muxIn x ⟨1 + o.1, by omega⟩
      else scEval muxIn x ⟨1 + (wOut + m * wOut) + o.1, by omega⟩) = _
    simp only [hc_eq, ht_eq, hf_eq]
  dsimp only [w, componentWord]
  cases hks_val : isKernelSparseInC T inC with
  | true =>
    simp only [↓reduceIte]
    refine ⟨hprim.1, ?_, ?_⟩
    · rw [← hprim.2.1]; congr 1; funext b; rw [hmux_eval, hks_val, if_pos rfl]
    · intro t ht; rw [← hprim.2.2 t ht]; congr 1; funext b; rw [hmux_eval, hks_val, if_pos rfl]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdual.1, ?_, ?_⟩
    · rw [← hdual.2.1]; congr 1; funext b; rw [hmux_eval, hks_val, if_neg Bool.false_ne_true]
    · intro t ht; rw [← hdual.2.2 t ht]; congr 1; funext b; rw [hmux_eval, hks_val, if_neg Bool.false_ne_true]

lemma componentWordCircuit_hasParamDirectGen {k : ℕ}
    (m wT wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hwT : IsLogspaceComputableFn k wT)
    (hwOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => componentWordCircuit (m n p) (wT n p) (wOut n p)) := by
  let ni : ℕ → (Fin k → ℕ) → ℕ := fun n p => compNi (m n p) (wT n p)
  let no : ℕ → (Fin k → ℕ) → ℕ := fun n p => wOut n p + m n p * wOut n p
  have hni : IsLogspaceComputableFn k ni := ls_add (ls_add hm (ls_mul (ls_mul hm hm) hwT)) hm
  have hno : IsLogspaceComputableFn k no := ls_add hwOut (ls_mul hm hwOut)
  have hdeg_gen : HasParamDirectCircuitGen k (fun n p => (scConst (ni n p) (no n p) (fun _ => false)).c) :=
    scConst_gen ni no _ hni hno
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | contradiction) (ls_const 0))
  let mNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (m n p)
  let wTNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (wT n p)
  let wOutNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => optNZ (wOut n p)
  have hmNZ : IsLogspaceComputableFn k mNZ := ls_optNZ hm
  have hwTNZ : IsLogspaceComputableFn k wTNZ := ls_optNZ hwT
  have hwOutNZ : IsLogspaceComputableFn k wOutNZ := ls_optNZ hwOut
  have hnondeg_gen : HasParamDirectCircuitGen k (fun n p =>
      (componentWordNonDegSC (mNZ n p) (wTNZ n p) (wOutNZ n p)
        (Nat.ne_of_gt (optNZ_pos _)) (Nat.ne_of_gt (optNZ_pos _))).c) := by
    let WNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => wOutNZ n p + mNZ n p * wOutNZ n p
    have hWNZ : IsLogspaceComputableFn k WNZ := ls_add hwOutNZ (ls_mul hmNZ hwOutNZ)
    dsimp only [componentWordNonDegSC]
    exact scPipeDirect_hasParamDirectGen _
      (fun n p => scOf (muxCircuit (WNZ n p)) (muxCircuit_numInputs (WNZ n p)) (muxCircuit_numOutputs (WNZ n p)))
      (scCastOut_gen (fun n p => (by ring : 1 + (WNZ n p + WNZ n p) = 1 + 2 * WNZ n p)) _
        (scShare_hasParamDirectGen _ _
          (compIsKernelSparseSC_gen mNZ wTNZ wOutNZ (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _) hmNZ hwTNZ hwOutNZ)
          (scShare_hasParamDirectGen _ _
            (compPrimalWordSC_gen mNZ wTNZ wOutNZ (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _) hmNZ hwTNZ hwOutNZ)
            (compDualWordSC_gen mNZ wTNZ wOutNZ (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _) hmNZ hwTNZ hwOutNZ))))
      (muxCircuit_hasParamDirectGen WNZ hWNZ)
  have hcond : IsLogspaceComputableFn k (fun n p => m n p * wT n p * wOut n p) :=
    ls_mul (ls_mul hm hwT) hwOut
  have hite := hasParamDirectCircuitGen_ite (fun n p => m n p * wT n p * wOut n p)
    _ _ hcond hdeg_gen hnondeg_gen
  refine hasParamDirectCircuitGen_congr (fun n p => ?_) hite
  dsimp only [componentWordCircuit, componentWordSC]
  by_cases hdeg : m n p = 0 ∨ wT n p = 0 ∨ wOut n p = 0
  · have hmul0 : m n p * wT n p * wOut n p = 0 := by rcases hdeg with h | h | h <;> simp [h]
    rw [if_pos hmul0, dif_pos hdeg]
  · push Not at hdeg
    obtain ⟨hm0, hwT0, hwOut0⟩ := hdeg
    have hmulne : m n p * wT n p * wOut n p ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hm0 hwT0) hwOut0
    rw [if_neg hmulne, dif_neg (by omega)]
    have hfn : ∀ a b c ha hb a' b' c' ha' hb', a = a' → b = b' → c = c' →
        (componentWordNonDegSC a b c ha hb).c = (componentWordNonDegSC a' b' c' ha' hb').c := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
    exact hfn _ _ _ _ _ _ _ _ _ _ (optNZ_eq_self hm0) (optNZ_eq_self hwT0) (optNZ_eq_self hwOut0)

end RealCorankOneMonoids

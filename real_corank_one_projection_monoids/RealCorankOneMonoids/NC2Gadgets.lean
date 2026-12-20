module

public import RealCorankOneMonoids.NC2Common

@[expose] public section


set_option autoImplicit false

namespace RealCorankOneMonoids

/-! ### Reusable Correctness, Size, Depth, and Uniformity Lemmas for Shared NC² Gadgets -/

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

private lemma eval_unfold {C₁ C₂ : BoolCircuit} (h : C₁ = C₂)
    (x₁ : Fin C₁.numInputs → Bool) (o₁ : Fin C₁.numOutputs) :
    C₁.eval x₁ o₁ =
    C₂.eval (fun i => x₁ ⟨i.1, h ▸ i.2⟩) ⟨o₁.1, h ▸ o₁.2⟩ :=
  boolCircuit_eval_congr h _ _ (fun _ _ _ => rfl) _ _ rfl

private lemma composeCircuit_eval' (C₁ C₂ : BoolCircuit)
    (wire : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs)
    (x : Fin (composeCircuit C₁ C₂ wire).numInputs → Bool)
    (o : Fin (composeCircuit C₁ C₂ wire).numOutputs) :
    (composeCircuit C₁ C₂ wire).eval x o =
      C₂.eval (fun i =>
        match wire i with
        | Sum.inl j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (composeCircuit_numInputs C₁ C₂ wire).symm⟩
        | Sum.inr o' => C₁.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (composeCircuit_numInputs C₁ C₂ wire).symm⟩) o')
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (composeCircuit_numOutputs C₁ C₂ wire)⟩ :=
  composeCircuit_eval C₁ C₂ wire x o

private lemma wirePermCircuit_eval' (ni no : ℕ) (f : Fin no → Fin ni)
    (x : Fin (wirePermCircuit ni no f).numInputs → Bool)
    (o : Fin (wirePermCircuit ni no f).numOutputs) :
    (wirePermCircuit ni no f).eval x o =
      x ⟨(f ⟨o.1, Nat.lt_of_lt_of_eq o.2 (wirePermCircuit_numOutputs ni no f)⟩).1,
        Nat.lt_of_lt_of_eq (f ⟨o.1, Nat.lt_of_lt_of_eq o.2 (wirePermCircuit_numOutputs ni no f)⟩).2
          (wirePermCircuit_numInputs ni no f).symm⟩ :=
  wirePermCircuit_eval ni no f x o

private lemma shareParCircuit_eval' (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs)
    (x : Fin (shareParCircuit C₁ C₂ h).numInputs → Bool)
    (o : Fin (shareParCircuit C₁ C₂ h).numOutputs) :
    (shareParCircuit C₁ C₂ h).eval x o =
      if ho : o.1 < C₁.numOutputs then
        C₁.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shareParCircuit_numInputs C₁ C₂ h).symm⟩) ⟨o.1, ho⟩
      else
        C₂.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 h.symm) (shareParCircuit_numInputs C₁ C₂ h).symm⟩)
          ⟨o.1 - C₁.numOutputs, by
            have := Nat.lt_of_lt_of_eq o.2 (shareParCircuit_numOutputs C₁ C₂ h); omega⟩ :=
  shareParCircuit_eval C₁ C₂ h x o

private lemma wirePermCircuit_congr' {ni₁ ni₂ no₁ no₂ : ℕ}
    {f₁ : Fin no₁ → Fin ni₁} {f₂ : Fin no₂ → Fin ni₂}
    (hni : ni₁ = ni₂) (hno : no₁ = no₂)
    (hf : ∀ (k : ℕ) (h₁ : k < no₁) (h₂ : k < no₂), (f₁ ⟨k, h₁⟩).1 = (f₂ ⟨k, h₂⟩).1) :
    wirePermCircuit ni₁ no₁ f₁ = wirePermCircuit ni₂ no₂ f₂ := by
  subst hni; subst hno; congr 1; funext ⟨k, hk⟩; exact Fin.ext (hf k hk hk)

/-! #### 1. `eqBitsCircuit` -/

lemma eqBitsCircuit_size (b : ℕ) : (eqBitsCircuit b).size ≤ 16 * b + 6 := by
  dsimp only [eqBitsCircuit]
  rw [composeCircuit_size, xorBitsCircuit_size]
  have h := isZeroCircuit_size b
  omega

lemma eqBitsCircuit_circuitDepth (b : ℕ) :
    (eqBitsCircuit b).circuitDepth ≤ Nat.log 2 (b + 1) + 10 := by
  dsimp only [eqBitsCircuit]
  have h1 := composeCircuit_circuitDepth_le (xorBitsCircuit b) (isZeroCircuit b)
    (fun i => Sum.inr ⟨i.1, by rw [xorBitsCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs b)⟩)
  have h2 := xorBitsCircuit_circuitDepth b
  have h3 := isZeroCircuit_circuitDepth b
  omega

lemma eqBitsCircuit_eval (b : ℕ) (x : Fin (2 * b) → Bool) :
    (eqBitsCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (eqBitsCircuit_numInputs b)⟩)
      ⟨0, by simp⟩ = true ↔
      ∀ i : Fin b, x ⟨i.1, by omega⟩ = x ⟨b + i.1, by omega⟩ := by
  rw [eval_unfold (eqBitsCircuit.eq_1 b), composeCircuit_eval']
  have hiz := isZeroCircuit_eval b (fun i : Fin b =>
    (xorBitsCircuit b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (xorBitsCircuit_numInputs b)⟩)
      ⟨i.1, Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numOutputs b).symm⟩)
  rw [boolCircuit_eval_congr rfl _
    (fun i => (xorBitsCircuit b).eval
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (xorBitsCircuit_numInputs b)⟩)
      ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs b)) (xorBitsCircuit_numOutputs b).symm⟩)
    (fun i h1 h2 => boolCircuit_eval_congr rfl _ _ (fun j _ _ => rfl) _ _ rfl)
    _ ⟨0, by simp⟩ rfl, hiz]
  constructor
  · intro h i
    have hi := h i
    rw [xorBitsCircuit_eval] at hi
    revert hi
    cases x ⟨i.1, by omega⟩ <;> cases x ⟨b + i.1, by omega⟩ <;> decide
  · intro h i
    rw [xorBitsCircuit_eval]
    have hi := h i
    change xor (x ⟨i.1, by omega⟩) (x ⟨b + i.1, by omega⟩) = false
    rw [hi]; cases x ⟨b + i.1, by omega⟩ <;> rfl

lemma eqBitsCircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => eqBitsCircuit (b n p)) := by
  refine composeCircuit_inr_id_gen (fun n p => xorBitsCircuit (b n p))
    (fun n p => isZeroCircuit (b n p))
    (xorBitsCircuit_hasParamDirectGen b hb)
    (isZeroCircuit_hasParamDirectGen_param b hb)
    (fun n p i => by rw [xorBitsCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs _))

/-! #### 2. `subTwosCircuit` -/

lemma subTwosCircuit_size :
    ∃ p : Polynomial ℕ, ∀ b, (subTwosCircuit b).size ≤ p.eval b := by
  obtain ⟨pn, hpn⟩ := negTwosCircuit_size
  refine ⟨pn + Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 22 * Polynomial.X ^ 2 +
    Polynomial.C 48 * Polynomial.X + Polynomial.C 7, fun b => ?_⟩
  dsimp only [subTwosCircuit]
  rw [composeCircuit_size, composeCircuit_size, parCircuit_size, wirePermCircuit_size, wirePermCircuit_size]
  have h1 := hpn b
  have h2 := claAddCircuit_size b
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

lemma subTwosCircuit_circuitDepth :
    ∃ c : ℕ, ∀ b, (subTwosCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2) := by
  obtain ⟨cn, hcn⟩ := negTwosCircuit_circuitDepth
  refine ⟨cn + 22, fun b => ?_⟩
  dsimp only [subTwosCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) 0) ?_
  have h3 := parCircuit_circuitDepth (wirePermCircuit b b id) (negTwosCircuit b)
  have h4 := wirePermCircuit_circuitDepth b b id
  have h6 := hcn b
  have h7 := claAddCircuit_circuitDepth b
  have hlog : 1 ≤ Nat.log 2 (b + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hmax : max (wirePermCircuit b b id).circuitDepth (negTwosCircuit b).circuitDepth ≤ cn * Nat.log 2 (b + 2) := by
    rw [h4]; exact max_le (Nat.zero_le _) h6
  nlinarith

lemma subTwosCircuit_hasParamDirectGen_param {k : ℕ}
    (b : ℕ → (Fin k → ℕ) → ℕ) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => subTwosCircuit (b n p)) := by
  have hwpId : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (b n p) (b n p) id) := by
    refine wirePermCircuit_hasParamDirectGen b b (fun _ _ => id) hb hb ?_
    have hb_w := isLogspaceComputableFn_weakenLast hb
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w hb_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hprep : HasParamDirectCircuitGen k (fun n p =>
      parCircuit (wirePermCircuit (b n p) (b n p) id) (negTwosCircuit (b n p))) :=
    parCircuit_preserve_paramDirectGen _ _ hwpId (negTwosCircuit_hasParamDirectGen_param b hb)
  have hadd : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (parCircuit (wirePermCircuit (b n p) (b n p) id) (negTwosCircuit (b n p)))
        (claAddCircuit (b n p)) (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < 2 * b n p := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs (b n p))
          rw [parCircuit_numOutputs, wirePermCircuit_numOutputs, negTwosCircuit_numOutputs]; omega⟩)) :=
    composeCircuit_inr_id_gen _ _ hprep (claAddCircuit_hasParamDirectGen_param b hb) (fun n p i => by
      have hi : i.1 < 2 * b n p := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs (b n p))
      rw [parCircuit_numOutputs, wirePermCircuit_numOutputs, negTwosCircuit_numOutputs]; omega)
  have htrunc : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (b n p + 1) (b n p) (fun i => ⟨i.1, by omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => b n p + 1) b
      (fun _ _ i => ⟨i.1, by omega⟩) (ls_add hb (ls_const 1)) hb ?_
    have hb_w := isLogspaceComputableFn_weakenLast hb
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w hb_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  exact composeCircuit_inr_id_gen _ _ hadd htrunc (fun n p i => by
    have hi : i.1 < b n p + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
    rw [composeCircuit_numOutputs, claAddCircuit_numOutputs]; exact hi)

lemma subTwosCircuit_eval_zmod (b : ℕ) (hb : 1 ≤ b) (x : Fin (2 * b) → Bool) :
    let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
    (bitsToNat (fun o : Fin b => (subTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (subTwosCircuit_numOutputs b).symm⟩) : ZMod (2 ^ b)) =
      (bitsToInt a : ZMod (2 ^ b)) - (bitsToInt y : ZMod (2 ^ b)) := by
  intro a y
  let xIn : Fin (2 * b) → Bool := fun i =>
    if hi : i.1 < b then a ⟨i.1, hi⟩
    else (negTwosCircuit b).eval
      (fun j => y ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
      ⟨i.1 - b, by rw [negTwosCircuit_numOutputs]; omega⟩
  have hbit : ∀ o : Fin b,
      (subTwosCircuit b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (subTwosCircuit_numOutputs b).symm⟩ =
      (claAddCircuit b).eval
        (fun i => xIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩)
        ⟨o.1, by rw [claAddCircuit_numOutputs]; omega⟩ := by
    intro o
    rw [eval_unfold (subTwosCircuit.eq_1 b), composeCircuit_eval', wirePermCircuit_eval']
    dsimp only
    rw [composeCircuit_eval']
    refine boolCircuit_eval_congr rfl _ _ (fun i h1 h2 => ?_) _ _ rfl
    dsimp only
    rw [parCircuit_eval]
    by_cases hi : i < b
    · have hi' : i < (wirePermCircuit b b id).numOutputs := by simpa using hi
      rw [dif_pos hi', wirePermCircuit_eval']
      dsimp only [xIn]; rw [dif_pos hi]; rfl
    · have hi' : ¬ i < (wirePermCircuit b b id).numOutputs := by simpa using hi
      rw [dif_neg hi']
      dsimp only [xIn]; rw [dif_neg hi]
      refine boolCircuit_eval_congr rfl _ _ (fun j hj1 hj2 => ?_) _ _ ?_
      · dsimp only [y]; congr 1
      · simp
  have hsum : bitsToNat (fun o : Fin b => (subTwosCircuit b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (subTwosCircuit_numOutputs b).symm⟩) =
      bitsToNat (fun o : Fin b => (claAddCircuit b).eval
        (fun i => xIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩)
        ⟨o.1, by simp⟩) := by
    congr 1; funext o; exact hbit o
  rw [hsum]
  have hcla := claAddCircuit_correct_and_uniform.1 b xIn
  dsimp only at hcla
  have hcast : ((bitsToNat (fun i : Fin b => (claAddCircuit b).eval
        (fun j => xIn ⟨j.1, Nat.lt_of_lt_of_eq j.2 (claAddCircuit_numInputs b)⟩)
        ⟨i.1, by simp⟩) : ℕ) : ZMod (2 ^ b)) =
      ((bitsToNat (fun i : Fin b => xIn ⟨i.1, by omega⟩) : ℕ) : ZMod (2 ^ b)) +
      ((bitsToNat (fun i : Fin b => xIn ⟨b + i.1, by omega⟩) : ℕ) : ZMod (2 ^ b)) := by
    have hmod := congrArg (fun n : ℕ => (n : ZMod (2 ^ b))) hcla
    push_cast at hmod
    by_cases hc : (claAddCircuit b).eval
        (fun j => xIn ⟨j.1, Nat.lt_of_lt_of_eq j.2 (claAddCircuit_numInputs b)⟩) ⟨b, by simp⟩ = true
    · simp only [hc, ↓reduceIte] at hmod
      have hz : ((2 : ZMod (2 ^ b)) ^ b) = 0 := by
        rw [show ((2 : ZMod (2 ^ b)) ^ b) = ((2 ^ b : ℕ) : ZMod (2 ^ b)) by push_cast; rfl]
        exact ZMod.natCast_self (2 ^ b)
      rw [hz, add_zero] at hmod; exact hmod
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero] at hmod; exact hmod
  rw [hcast]
  have hL : (fun i : Fin b => xIn ⟨i.1, by omega⟩) = a := by
    funext i; dsimp only [xIn]; rw [dif_pos i.2]
  have hR : (fun i : Fin b => xIn ⟨b + i.1, by omega⟩) =
      fun o : Fin b => (negTwosCircuit b).eval
        (fun j => y ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩ := by
    funext i; dsimp only [xIn]; rw [dif_neg (by omega)]
    refine boolCircuit_eval_congr rfl _ _ (fun j _ _ => rfl) _ _ (by dsimp only; omega)
  rw [hL, hR, negTwosCircuit_eval_zmod b hb y, sub_eq_add_neg]
  congr 1
  have hem := bitsToInt_emod_eq_bitsToNat (by omega : 0 < b) a
  have hzm : ((bitsToInt a : ℤ) : ZMod (2 ^ b)) = ((bitsToInt a % (2 ^ b : ℤ) : ℤ) : ZMod (2 ^ b)) := by
    rw [show (2 ^ b : ℤ) = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, ZMod.intCast_mod]
  rw [hzm, hem, Int.cast_natCast]

/-! #### 3. `extendSignCircuit` and `zeroExtendCircuit` -/

lemma extendSignCircuit_size (wIn wOut : ℕ) : (extendSignCircuit wIn wOut).size = wOut := by
  dsimp only [extendSignCircuit]; split_ifs <;> rfl

lemma extendSignCircuit_circuitDepth (wIn wOut : ℕ) : (extendSignCircuit wIn wOut).circuitDepth = 0 := by
  dsimp only [extendSignCircuit]; split_ifs
  · exact constCircuit_circuitDepth _ _ _
  · exact wirePermCircuit_circuitDepth _ _ _

lemma extendSignCircuit_eval (wIn wOut : ℕ) (hw : 1 ≤ wIn) (x : Fin wIn → Bool) (o : Fin wOut) :
    (extendSignCircuit wIn wOut).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (extendSignCircuit_numInputs wIn wOut)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (extendSignCircuit_numOutputs wIn wOut).symm⟩ =
    if h : o.1 < wIn then x ⟨o.1, h⟩ else x ⟨wIn - 1, by omega⟩ := by
  have hw0 : wIn ≠ 0 := by omega
  rw [eval_unfold ((extendSignCircuit.eq_1 wIn wOut).trans (dif_neg hw0)), wirePermCircuit_eval']
  by_cases h : o.1 < wIn <;> simp [h]

lemma extendSignCircuit_hasParamDirectGen {k : ℕ}
    (wIn wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hIn : IsLogspaceComputableFn k wIn) (hOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => extendSignCircuit (wIn n p) (wOut n p)) := by
  have hzero : HasParamDirectCircuitGen k (fun n p => constCircuit 0 (wOut n p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) wOut (fun _ _ _ => false) (ls_const 0) hOut
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let wInNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => if wIn n p = 0 then 1 else wIn n p
  have hwInNZ : IsLogspaceComputableFn k wInNZ := ls_ite0 hIn hIn (ls_const 1)
  have hpos : ∀ n p, 0 < wInNZ n p := fun n p => by dsimp only [wInNZ]; split_ifs <;> omega
  have hwp : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (wInNZ n p) (wOut n p) fun i =>
        if hi : i.1 < wInNZ n p then ⟨i.1, hi⟩ else ⟨wInNZ n p - 1, Nat.sub_lt (hpos n p) Nat.zero_lt_one⟩) := by
    refine wirePermCircuit_hasParamDirectGen wInNZ wOut _ hwInNZ hOut ?_
    have hwIn_w := isLogspaceComputableFn_weakenLast hwInNZ
    have hwOut_w := isLogspaceComputableFn_weakenLast hOut
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w hwOut_w
        (ls_ifLt hi_w hwIn_w hi_w (ls_sub hwIn_w (ls_const 1)))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  refine hasParamDirectCircuitGen_congr (fun n p => ?_) (hasParamDirectCircuitGen_ite wIn _ _ hIn hzero hwp)
  by_cases h0 : wIn n p = 0
  · rw [if_pos h0]; dsimp only [extendSignCircuit]; rw [dif_pos h0]
  · rw [if_neg h0]; dsimp only [extendSignCircuit]; rw [dif_neg h0]
    have heq : wInNZ n p = wIn n p := if_neg h0
    have hcongr : ∀ {a b : ℕ} (hab : a = b) (ha : 0 < a) (hb : b ≠ 0),
        wirePermCircuit a (wOut n p) (fun i => if hi : i.1 < a then ⟨i.1, hi⟩ else ⟨a - 1, Nat.sub_lt ha Nat.zero_lt_one⟩) =
        wirePermCircuit b (wOut n p) (fun i => if hi : i.1 < b then ⟨i.1, hi⟩ else ⟨b - 1, Nat.sub_lt (Nat.pos_of_ne_zero hb) Nat.zero_lt_one⟩) := by
      intro a b hab ha hb; subst hab; rfl
    exact hcongr heq (hpos n p) h0

lemma zeroExtendCircuit_size (wIn wOut : ℕ) :
    (zeroExtendCircuit wIn wOut).size = 1 + wIn + wOut := by
  dsimp only [zeroExtendCircuit]
  rw [composeCircuit_size, shareParCircuit_size, constCircuit_size, wirePermCircuit_size, wirePermCircuit_size]

lemma zeroExtendCircuit_circuitDepth (wIn wOut : ℕ) :
    (zeroExtendCircuit wIn wOut).circuitDepth ≤ 1 := by
  dsimp only [zeroExtendCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth]
  have h2 := shareParCircuit_circuitDepth (constCircuit wIn 1 (fun _ => false)) (wirePermCircuit wIn wIn id)
    (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  rw [constCircuit_circuitDepth, wirePermCircuit_circuitDepth] at h2
  omega

lemma zeroExtendCircuit_eval (wIn wOut : ℕ) (x : Fin wIn → Bool) (o : Fin wOut) :
    (zeroExtendCircuit wIn wOut).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (zeroExtendCircuit_numInputs wIn wOut)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (zeroExtendCircuit_numOutputs wIn wOut).symm⟩ =
    if h : o.1 < wIn then x ⟨o.1, h⟩ else false := by
  rw [eval_unfold (zeroExtendCircuit.eq_1 wIn wOut)]
  dsimp only
  rw [composeCircuit_eval', wirePermCircuit_eval']
  dsimp only
  by_cases h : o.1 < wIn
  · simp only [h, ↓reduceDIte]
    rw [shareParCircuit_eval', dif_neg (by simp), wirePermCircuit_eval']
    have hsub : 1 + o.1 - (constCircuit wIn 1 (fun _ => false)).numOutputs = o.1 := by simp
    congr 1; ext; exact hsub
  · simp only [h, ↓reduceDIte]
    rw [shareParCircuit_eval', dif_pos (by simp), constCircuit_eval]

lemma zeroExtendCircuit_hasParamDirectGen {k : ℕ}
    (wIn wOut : ℕ → (Fin k → ℕ) → ℕ)
    (hIn : IsLogspaceComputableFn k wIn) (hOut : IsLogspaceComputableFn k wOut) :
    HasParamDirectCircuitGen k (fun n p => zeroExtendCircuit (wIn n p) (wOut n p)) := by
  have hc0 : HasParamDirectCircuitGen k (fun n p => constCircuit (wIn n p) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen wIn (fun _ _ => 1) (fun _ _ _ => false) hIn (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hid : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (wIn n p) (wIn n p) id) := by
    refine wirePermCircuit_hasParamDirectGen wIn wIn (fun _ _ => id) hIn hIn ?_
    have hIn_w := isLogspaceComputableFn_weakenLast hIn
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w hIn_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hsh := shareParCircuit_preserve_paramDirectGen _ _
    (fun n p => (constCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _).symm) hc0 hid
  have hwp : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (1 + wIn n p) (wOut n p) fun i =>
        if hi : i.1 < wIn n p then ⟨1 + i.1, by omega⟩ else ⟨0, by omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => 1 + wIn n p) wOut _ (ls_add (ls_const 1) hIn) hOut ?_
    have hIn_w := isLogspaceComputableFn_weakenLast hIn
    have hOut_w := isLogspaceComputableFn_weakenLast hOut
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w hOut_w
        (ls_ifLt hi_w hIn_w (ls_add (ls_const 1) hi_w) (ls_const 0))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  exact composeCircuit_inr_id_gen _ _ hsh hwp (fun n p i => by
    have hi : i.1 < 1 + wIn n p := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
    rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi)

/-! #### 4. `ltTwosCircuit` and `ltNatCircuit` -/

lemma ltTwosCircuit_size :
    ∃ p : Polynomial ℕ, ∀ b, (ltTwosCircuit b).size ≤ p.eval b := by
  obtain ⟨ps, hps⟩ := subTwosCircuit_size
  refine ⟨ps.comp (Polynomial.X + Polynomial.C 1) + Polynomial.C 2 * Polynomial.X + Polynomial.C 4, fun b => ?_⟩
  by_cases hb : b = 0
  · subst hb; dsimp only [ltTwosCircuit]; rw [dif_pos rfl, constCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]; omega
  · dsimp only [ltTwosCircuit]; rw [dif_neg hb]
    rw [composeCircuit_size, composeCircuit_size, wirePermCircuit_size, wirePermCircuit_size]
    have h := hps (b + 1)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]
    omega

lemma ltTwosCircuit_circuitDepth :
    ∃ c : ℕ, ∀ b, (ltTwosCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2) := by
  obtain ⟨cs, hcs⟩ := subTwosCircuit_circuitDepth
  refine ⟨2 * cs + 3, fun b => ?_⟩
  by_cases hb : b = 0
  · subst hb; dsimp only [ltTwosCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; exact Nat.zero_le _
  · dsimp only [ltTwosCircuit]; rw [dif_neg hb]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) 0) ?_
    rw [wirePermCircuit_circuitDepth]
    have h5 := hcs (b + 1)
    have hlog1 : 1 ≤ Nat.log 2 (b + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    have hlog2 : Nat.log 2 (b + 1 + 2) ≤ 2 * Nat.log 2 (b + 2) := by
      have hlt : b + 2 < 2 ^ (Nat.log 2 (b + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hpow : 2 ^ (Nat.log 2 (b + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (b + 2)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (2 * Nat.log 2 (b + 2) + 1) = 2 * 2 ^ (2 * Nat.log 2 (b + 2)) := by
        rw [pow_succ, mul_comm]
      have hlt2 : b + 1 + 2 < 2 ^ (2 * Nat.log 2 (b + 2) + 1) := by omega
      have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : b + 1 + 2 ≠ 0)).mpr hlt2
      omega
    nlinarith

lemma ltTwosCircuit_hasParamDirectGen_param {k : ℕ}
    (b : ℕ → (Fin k → ℕ) → ℕ) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => ltTwosCircuit (b n p)) := by
  have hzero : HasParamDirectCircuitGen k (fun _ _ => constCircuit 0 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 1) (fun _ _ _ => false)
      (ls_const 0) (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let bNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => if b n p = 0 then 1 else b n p
  have hbNZ : IsLogspaceComputableFn k bNZ := ls_ite0 hb hb (ls_const 1)
  have hbNZ_pos : ∀ n p, 0 < bNZ n p := fun n p => by dsimp only [bNZ]; split_ifs <;> omega
  have hsext : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (2 * bNZ n p) (2 * (bNZ n p + 1)) fun i =>
        if hi : i.1 < bNZ n p then ⟨i.1, by omega⟩
        else if i.1 = bNZ n p then ⟨bNZ n p - 1, by have := hbNZ_pos n p; omega⟩
        else if hi2 : i.1 - (bNZ n p + 1) < bNZ n p then ⟨bNZ n p + (i.1 - (bNZ n p + 1)), by omega⟩
        else ⟨bNZ n p + (bNZ n p - 1), by have := hbNZ_pos n p; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => 2 * bNZ n p) (fun n p => 2 * (bNZ n p + 1))
      _ (ls_mul (ls_const 2) hbNZ) (ls_mul (ls_const 2) (ls_add hbNZ (ls_const 1))) ?_
    have hb_w := isLogspaceComputableFn_weakenLast hbNZ
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    have hbp1 := ls_add hb_w (ls_const 1)
    have hsub := ls_sub hi_w hbp1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w (ls_mul (ls_const 2) hbp1)
        (ls_ifLt hi_w hb_w hi_w
          (ls_ifEq hi_w hb_w (ls_sub hb_w (ls_const 1))
            (ls_ifLt hsub hb_w (ls_add hb_w hsub)
              (ls_add hb_w (ls_sub hb_w (ls_const 1))))))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hdiff := composeCircuit_inr_id_gen _ _ hsext
    (subTwosCircuit_hasParamDirectGen_param (fun n p => bNZ n p + 1) (ls_add hbNZ (ls_const 1)))
    (fun n p i => by
      have hi : i.1 < 2 * (bNZ n p + 1) := Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs _)
      rw [wirePermCircuit_numOutputs]; exact hi)
  have hmsb : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (bNZ n p + 1) 1 (fun _ => ⟨bNZ n p, by omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => bNZ n p + 1) (fun _ _ => 1)
      (fun n p _ => ⟨bNZ n p, by omega⟩) (ls_add hbNZ (ls_const 1)) (ls_const 1) ?_
    have hb_w := isLogspaceComputableFn_weakenLast hbNZ
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hi_w (ls_const 1) hb_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnz := composeCircuit_inr_id_gen _ _ hdiff hmsb (fun n p i => by
    have hi : i.1 < bNZ n p + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
    rw [composeCircuit_numOutputs, subTwosCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr (fun n p => ?_) (hasParamDirectCircuitGen_ite b _ _ hb hzero hnz)
  by_cases h0 : b n p = 0
  · rw [if_pos h0]; dsimp only [ltTwosCircuit]; rw [dif_pos h0]
  · rw [if_neg h0]; dsimp only [ltTwosCircuit]; rw [dif_neg h0]
    have heq : bNZ n p = b n p := if_neg h0
    have hcongr : ∀ {a c : ℕ} (hac : a = c) (ha : 0 < a) (hc : c ≠ 0),
        composeCircuit
          (composeCircuit
            (wirePermCircuit (2 * a) (2 * (a + 1)) fun i =>
              if hi : i.1 < a then ⟨i.1, by omega⟩
              else if i.1 = a then ⟨a - 1, by omega⟩
              else if hi2 : i.1 - (a + 1) < a then ⟨a + (i.1 - (a + 1)), by omega⟩
              else ⟨a + (a - 1), by omega⟩)
            (subTwosCircuit (a + 1))
            (fun i => Sum.inr ⟨i.1, by
              have hi : i.1 < 2 * (a + 1) := Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs (a + 1))
              rw [wirePermCircuit_numOutputs]; exact hi⟩))
          (wirePermCircuit (a + 1) 1 (fun _ => ⟨a, by omega⟩))
          (fun i => Sum.inr ⟨i.1, by
            have hi : i.1 < a + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
            rw [composeCircuit_numOutputs, subTwosCircuit_numOutputs]; exact hi⟩) =
        composeCircuit
          (composeCircuit
            (wirePermCircuit (2 * c) (2 * (c + 1)) fun i =>
              if hi : i.1 < c then ⟨i.1, by omega⟩
              else if i.1 = c then ⟨c - 1, by omega⟩
              else if hi2 : i.1 - (c + 1) < c then ⟨c + (i.1 - (c + 1)), by omega⟩
              else ⟨c + (c - 1), by omega⟩)
            (subTwosCircuit (c + 1))
            (fun i => Sum.inr ⟨i.1, by
              have hi : i.1 < 2 * (c + 1) := Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs (c + 1))
              rw [wirePermCircuit_numOutputs]; exact hi⟩))
          (wirePermCircuit (c + 1) 1 (fun _ => ⟨c, by omega⟩))
          (fun i => Sum.inr ⟨i.1, by
            have hi : i.1 < c + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
            rw [composeCircuit_numOutputs, subTwosCircuit_numOutputs]; exact hi⟩) := by
      intro a c hac ha hc; subst hac; rfl
    exact hcongr heq (hbNZ_pos n p) h0

lemma bitsToInt_signExt_succ {b : ℕ} (hb : 1 ≤ b) (v : Fin b → Bool) :
    bitsToInt (fun i : Fin (b + 1) => if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, by omega⟩) =
      bitsToInt v := by
  have hlsb : bitsToNat (fun i : Fin (b + 1) => if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, by omega⟩) =
      bitsToNat v + if v ⟨b - 1, by omega⟩ then 2 ^ b else 0 := by
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos i.2]
  cases hmsb : v ⟨b - 1, by omega⟩
  · have h1 := bitsToInt_msb_false (by omega : 0 < b) v hmsb
    have h2 := bitsToInt_msb_false (by omega : 0 < b + 1)
      (fun i : Fin (b + 1) => if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, by omega⟩)
      (by simp [hmsb])
    rw [h1, h2, hlsb, hmsb]; simp
  · have h1 := bitsToInt_msb_true (by omega : 0 < b) v hmsb
    have h2 := bitsToInt_msb_true (by omega : 0 < b + 1)
      (fun i : Fin (b + 1) => if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, by omega⟩)
      (by simp [hmsb])
    rw [h1, h2, hlsb, hmsb]
    simp only [↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ]; ring

lemma ltTwosCircuit_eval (b : ℕ) (hb : 1 ≤ b) (x : Fin (2 * b) → Bool) :
    let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
    (ltTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (ltTwosCircuit_numInputs b)⟩)
      ⟨0, by simp⟩ = decide (bitsToInt a < bitsToInt y) := by
  intro a y
  have hb0 : b ≠ 0 := by omega
  let aExt : Fin (b + 1) → Bool := fun i => if h : i.1 < b then a ⟨i.1, h⟩ else a ⟨b - 1, by omega⟩
  let yExt : Fin (b + 1) → Bool := fun i => if h : i.1 < b then y ⟨i.1, h⟩ else y ⟨b - 1, by omega⟩
  let xyExt : Fin (2 * (b + 1)) → Bool := fun i =>
    if h : i.1 < b + 1 then aExt ⟨i.1, h⟩ else yExt ⟨i.1 - (b + 1), by omega⟩
  let res : Fin (b + 1) → Bool := fun o =>
    (subTwosCircuit (b + 1)).eval
      (fun i => xyExt ⟨i.1, Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs (b + 1))⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (subTwosCircuit_numOutputs (b + 1)).symm⟩
  have heval : (ltTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (ltTwosCircuit_numInputs b)⟩)
      ⟨0, by simp⟩ = res ⟨b, by omega⟩ := by
    rw [eval_unfold ((ltTwosCircuit.eq_1 b).trans (dif_neg hb0))]
    dsimp only
    rw [composeCircuit_eval', wirePermCircuit_eval']
    dsimp only
    rw [composeCircuit_eval']
    dsimp only [res]
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    dsimp only
    rw [wirePermCircuit_eval']
    dsimp only [xyExt, aExt, yExt, a, y]
    by_cases h1 : i < b
    · have h1' : i < b + 1 := by omega
      simp only [h1, h1', ↓reduceDIte]
    · by_cases h2 : i = b
      · subst h2
        simp
      · have h3 : ¬ i < b + 1 := by omega
        by_cases h4 : i - (b + 1) < b
        · simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
        · simp only [h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
  refine heval.trans ?_
  have hz := subTwosCircuit_eval_zmod (b + 1) (by omega) xyExt
  have haE : (fun i : Fin (b + 1) => xyExt ⟨i.1, by omega⟩) = aExt := by
    funext i; dsimp only [xyExt]; rw [dif_pos i.2]
  have hyE : (fun i : Fin (b + 1) => xyExt ⟨b + 1 + i.1, by omega⟩) = yExt := by
    funext i; dsimp only [xyExt]; rw [dif_neg (by omega)]; congr 1; ext; dsimp only; omega
  have hres_z : (bitsToNat res : ZMod (2 ^ (b + 1))) =
      ((bitsToInt a - bitsToInt y : ℤ) : ZMod (2 ^ (b + 1))) := by
    dsimp only [res]
    rw [hz, haE, hyE, bitsToInt_signExt_succ hb a, bitsToInt_signExt_succ hb y]
    push_cast; rfl
  have hres_int : (bitsToInt res : ZMod (2 ^ (b + 1))) =
      ((bitsToInt a - bitsToInt y : ℤ) : ZMod (2 ^ (b + 1))) := by
    have hem := bitsToInt_emod_eq_bitsToNat (by omega : 0 < b + 1) res
    have hzm : (bitsToInt res : ZMod (2 ^ (b + 1))) = ((bitsToInt res % (2 ^ (b + 1) : ℤ) : ℤ) : ZMod (2 ^ (b + 1))) := by
      rw [show (2 ^ (b + 1) : ℤ) = ((2 ^ (b + 1) : ℕ) : ℤ) by push_cast; rfl, ZMod.intCast_mod]
    rw [hzm, hem, Int.cast_natCast, hres_z]
  have ha_b := bitsToInt_bounds (by omega : 0 < b) a
  have hy_b := bitsToInt_bounds (by omega : 0 < b) y
  have hr_b := bitsToInt_bounds (by omega : 0 < b + 1) res
  have hsub : b + 1 - 1 = b := by omega
  rw [hsub] at hr_b
  have hpow : (2 : ℤ) ^ (b - 1 + 1) = (2 : ℤ) ^ b := by congr 1; omega
  have hdiff_lo : -(2 : ℤ) ^ b ≤ bitsToInt a - bitsToInt y := by
    have : (2 : ℤ) ^ b = 2 * (2 : ℤ) ^ (b - 1) := by rw [← hpow, pow_succ, mul_comm]
    omega
  have hdiff_hi : bitsToInt a - bitsToInt y < (2 : ℤ) ^ b := by
    have : (2 : ℤ) ^ b = 2 * (2 : ℤ) ^ (b - 1) := by rw [← hpow, pow_succ, mul_comm]
    omega
  have hdiff_eq : bitsToInt res = bitsToInt a - bitsToInt y := by
    have hdvd : ((2 ^ (b + 1) : ℕ) : ℤ) ∣ bitsToInt res - (bitsToInt a - bitsToInt y) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hres_int.symm
    obtain ⟨q, hq⟩ := hdvd
    have h2 : ((2 ^ (b + 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ b := by push_cast; rw [pow_succ, mul_comm]
    rw [h2] at hq
    have hq0 : q = 0 := by
      have h2pos : (0 : ℤ) < 2 * (2 : ℤ) ^ b := by positivity
      have hlo : -(2 * (2 : ℤ) ^ b) < 2 * (2 : ℤ) ^ b * q := by omega
      have hhi : 2 * (2 : ℤ) ^ b * q < 2 * (2 : ℤ) ^ b := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * (2 : ℤ) ^ b * q ≤ 2 * (2 : ℤ) ^ b * (-1) :=
          mul_le_mul_of_nonneg_left (by omega) (le_of_lt h2pos)
        omega
      · have : 2 * (2 : ℤ) ^ b * 1 ≤ 2 * (2 : ℤ) ^ b * q :=
          mul_le_mul_of_nonneg_left (by omega) (le_of_lt h2pos)
        omega
    rw [hq0, mul_zero] at hq
    omega
  cases hmsb : res ⟨b, by omega⟩
  · have hge := bitsToInt_msb_false (by omega : 0 < b + 1) res hmsb
    have hnonneg : 0 ≤ bitsToInt a - bitsToInt y := by rw [← hdiff_eq, hge]; exact Nat.cast_nonneg _
    simp [show ¬ (bitsToInt a < bitsToInt y) by omega]
  · have hlt := bitsToInt_msb_true (by omega : 0 < b + 1) res hmsb
    have hlt2 : bitsToNat res < 2 ^ (b + 1) := bitsToNat_lt_two_pow res
    have hneg : bitsToInt a - bitsToInt y < 0 := by
      rw [← hdiff_eq, hlt]; have : (bitsToNat res : ℤ) < (2 : ℤ) ^ (b + 1) := by exact_mod_cast hlt2
      omega
    simp [show bitsToInt a < bitsToInt y by omega]

lemma ltNatCircuit_size :
    ∃ p : Polynomial ℕ, ∀ w, (ltNatCircuit w).size ≤ p.eval w := by
  obtain ⟨pl, hpl⟩ := ltTwosCircuit_size
  refine ⟨pl.comp (Polynomial.X + Polynomial.C 1) + Polynomial.C 4 * Polynomial.X + Polynomial.C 4, fun w => ?_⟩
  dsimp only [ltNatCircuit]
  rw [composeCircuit_size, parCircuit_size, zeroExtendCircuit_size]
  have h := hpl (w + 1)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_comp]
  omega

lemma ltNatCircuit_circuitDepth :
    ∃ c : ℕ, ∀ w, (ltNatCircuit w).circuitDepth ≤ c * Nat.log 2 (w + 2) := by
  obtain ⟨cl, hcl⟩ := ltTwosCircuit_circuitDepth
  refine ⟨2 * cl + 3, fun w => ?_⟩
  dsimp only [ltNatCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  have h2 := parCircuit_circuitDepth (zeroExtendCircuit w (w + 1)) (zeroExtendCircuit w (w + 1))
  have h3 := zeroExtendCircuit_circuitDepth w (w + 1)
  have h4 := hcl (w + 1)
  have hlog1 : 1 ≤ Nat.log 2 (w + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog2 : Nat.log 2 (w + 1 + 2) ≤ 2 * Nat.log 2 (w + 2) := by
    have hlt : w + 2 < 2 ^ (Nat.log 2 (w + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hpow : 2 ^ (Nat.log 2 (w + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (w + 2)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow2 : 2 ^ (2 * Nat.log 2 (w + 2) + 1) = 2 * 2 ^ (2 * Nat.log 2 (w + 2)) := by
      rw [pow_succ, mul_comm]
    have hlt2 : w + 1 + 2 < 2 ^ (2 * Nat.log 2 (w + 2) + 1) := by omega
    have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : w + 1 + 2 ≠ 0)).mpr hlt2
    omega
  have hmax : max (zeroExtendCircuit w (w + 1)).circuitDepth (zeroExtendCircuit w (w + 1)).circuitDepth ≤ 1 :=
    max_le h3 h3
  nlinarith

lemma ltNatCircuit_hasParamDirectGen {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => ltNatCircuit (w n p)) := by
  have hz := zeroExtendCircuit_hasParamDirectGen w (fun n p => w n p + 1) hw (ls_add hw (ls_const 1))
  have hpar := parCircuit_preserve_paramDirectGen _ _ hz hz
  have hlt := ltTwosCircuit_hasParamDirectGen_param (fun n p => w n p + 1) (ls_add hw (ls_const 1))
  exact composeCircuit_inr_id_gen _ _ hpar hlt (fun n p i => by
    have hi : i.1 < 2 * (w n p + 1) := Nat.lt_of_lt_of_eq i.2 (ltTwosCircuit_numInputs _)
    rw [parCircuit_numOutputs, zeroExtendCircuit_numOutputs, ← two_mul]; exact hi)

lemma ltNatCircuit_eval (w : ℕ) (x : Fin (2 * w) → Bool) :
    let a : Fin w → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin w → Bool := fun i => x ⟨w + i.1, by omega⟩
    (ltNatCircuit w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (ltNatCircuit_numInputs w)⟩)
      ⟨0, by simp⟩ = decide (bitsToNat a < bitsToNat y) := by
  intro a y
  let aZ : Fin (w + 1) → Bool := fun i => if h : i.1 < w then a ⟨i.1, h⟩ else false
  let yZ : Fin (w + 1) → Bool := fun i => if h : i.1 < w then y ⟨i.1, h⟩ else false
  let xyZ : Fin (2 * (w + 1)) → Bool := fun i =>
    if h : i.1 < w + 1 then aZ ⟨i.1, h⟩ else yZ ⟨i.1 - (w + 1), by omega⟩
  have heval : (ltNatCircuit w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (ltNatCircuit_numInputs w)⟩) ⟨0, by simp⟩ =
      (ltTwosCircuit (w + 1)).eval
        (fun i => xyZ ⟨i.1, Nat.lt_of_lt_of_eq i.2 (ltTwosCircuit_numInputs (w + 1))⟩) ⟨0, by simp⟩ := by
    conv_lhs =>
      rw [eval_unfold (ltNatCircuit.eq_1 w)]
      dsimp only
      rw [composeCircuit_eval']
    refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ rfl
    dsimp only
    conv_lhs => rw [parCircuit_eval]
    by_cases h1 : i < w + 1
    · have h1' : i < (zeroExtendCircuit w (w + 1)).numOutputs := by simpa using h1
      conv_lhs => rw [dif_pos h1']
      refine (boolCircuit_eval_congr rfl _
        (fun j => a ⟨j.1, Nat.lt_of_lt_of_eq j.2 (zeroExtendCircuit_numInputs w (w + 1))⟩)
        (fun j _ _ => rfl)
        _ ⟨i, Nat.lt_of_lt_of_eq h1 (zeroExtendCircuit_numOutputs w (w + 1)).symm⟩ rfl).trans ?_
      refine (zeroExtendCircuit_eval w (w + 1) a ⟨i, h1⟩).trans ?_
      dsimp only [xyZ, aZ]; rw [dif_pos h1]
    · have h1' : ¬ i < (zeroExtendCircuit w (w + 1)).numOutputs := by simpa using h1
      conv_lhs => rw [dif_neg h1']
      have hi_lt : i - (w + 1) < w + 1 := by
        have : i < 2 * (w + 1) := Nat.lt_of_lt_of_eq hi1 (ltTwosCircuit_numInputs (w + 1))
        omega
      refine (boolCircuit_eval_congr rfl _
        (fun j => y ⟨j.1, Nat.lt_of_lt_of_eq j.2 (zeroExtendCircuit_numInputs w (w + 1))⟩)
        (fun j _ _ => by dsimp only [y]; congr 1)
        _ ⟨i - (w + 1), Nat.lt_of_lt_of_eq hi_lt (zeroExtendCircuit_numOutputs w (w + 1)).symm⟩ (by simp)).trans ?_
      refine (zeroExtendCircuit_eval w (w + 1) y ⟨i - (w + 1), hi_lt⟩).trans ?_
      dsimp only [xyZ, yZ]; rw [dif_neg h1]
  refine (heval.trans (ltTwosCircuit_eval (w + 1) (by omega) xyZ)).trans ?_
  have haZ_eq : (fun i : Fin (w + 1) => xyZ ⟨i.1, by omega⟩) = aZ := by
    funext i; dsimp only [xyZ]; rw [dif_pos i.2]
  have hyZ_eq : (fun i : Fin (w + 1) => xyZ ⟨w + 1 + i.1, by omega⟩) = yZ := by
    funext i; dsimp only [xyZ]; rw [dif_neg (by omega)]; congr 1; ext; dsimp only; omega
  rw [haZ_eq, hyZ_eq]
  have haI : bitsToInt aZ = (bitsToNat a : ℤ) := by
    rw [bitsToInt_msb_false (by omega : 0 < w + 1) aZ (by simp [aZ]), bitsToNat_ext_zero]
  have hyI : bitsToInt yZ = (bitsToNat y : ℤ) := by
    rw [bitsToInt_msb_false (by omega : 0 < w + 1) yZ (by simp [yZ]), bitsToNat_ext_zero]
  rw [haI, hyI]
  exact decide_eq_decide.mpr Int.ofNat_lt

/-! #### 5. `maskCircuit` -/

lemma maskCircuit_size (w : ℕ) : (maskCircuit w).size ≤ 6 * w := by
  dsimp only [maskCircuit]
  refine le_trans (shareParArrayCircuit_size_le (1 + w) 1 w _ _ _ 5 (fun i => by
    rw [composeCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size])) ?_
  omega

lemma maskCircuit_circuitDepth (w : ℕ) : (maskCircuit w).circuitDepth ≤ 2 := by
  dsimp only [maskCircuit]
  refine shareParArrayCircuit_circuitDepth_le (1 + w) 1 w _ _ _ 2 (fun i => ?_)
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth]
  have h3 := bitwiseOpCircuit_circuitDepth 1 true
  omega

lemma maskCircuit_eval (w : ℕ) (x : Fin (1 + w) → Bool) (o : Fin w) :
    (maskCircuit w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs w)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (maskCircuit_numOutputs w).symm⟩ =
      (x ⟨0, by omega⟩ && x ⟨1 + o.1, by omega⟩) := by
  rw [eval_unfold (maskCircuit.eq_1 w), shareParArrayCircuit_eval]
  simp only [Nat.mod_one]
  rw [composeCircuit_eval', bitwiseOpCircuit_eval]
  simp only [↓reduceIte, wirePermCircuit_eval', Nat.div_one]
  rfl

lemma maskCircuit_hasParamDirectGen {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => maskCircuit (w n p)) := by
  let w1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => w n fun i => q i.castSucc
  have hw1 : IsLogspaceComputableFn (k + 1) w1 := isLogspaceComputableFn_weakenLast hw
  have hi1 : IsLogspaceComputableFn (k + 1) (fun _ q => q (Fin.last k)) := ls_proj (Fin.last k)
  let body : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit := fun n q =>
    composeCircuit
      (wirePermCircuit (1 + w1 n q) 2 fun j =>
        if j.1 = 0 then ⟨0, by omega⟩
        else if h : q (Fin.last k) < w1 n q then ⟨1 + q (Fin.last k), by omega⟩
        else ⟨0, by omega⟩)
      (bitwiseOpCircuit 1 true)
      (fun j => Sum.inr ⟨j.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq j.2 (bitwiseOpCircuit_numInputs 1 true)⟩)
  have hwp : HasParamDirectCircuitGen (k + 1) (fun n q =>
      wirePermCircuit (1 + w1 n q) 2 fun j =>
        if j.1 = 0 then ⟨0, by omega⟩
        else if h : q (Fin.last k) < w1 n q then ⟨1 + q (Fin.last k), by omega⟩
        else ⟨0, by omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun n q => 1 + w1 n q) (fun _ _ => 2) _
      (ls_add (ls_const 1) hw1) (ls_const 2) ?_
    have hw2 := isLogspaceComputableFn_weakenLast hw1
    have hi2 := isLogspaceComputableFn_weakenLast hi1
    have hj2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hj2 (ls_const 2)
        (ls_ifEq hj2 (ls_const 0) (ls_const 0)
          (ls_ifLt hi2 hw2 (ls_add (ls_const 1) hi2) (ls_const 0)))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hbody : HasParamDirectCircuitGen (k + 1) body :=
    composeCircuit_inr_id_gen _ _ hwp (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
      (fun n q j => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq j.2 (bitwiseOpCircuit_numInputs 1 true))
  refine hasParamDirectCircuitGen_congr (fun n p => ?_)
    (shareParArrayCircuit_preserve_paramDirectGen (fun n p => 1 + w n p) (fun _ _ => 1) w body
      (ls_add (ls_const 1) hw) (ls_const 1) hw hbody
      (fun n p i => by dsimp only [body, w1]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; simp [Fin.snoc])
      (fun n p i => by dsimp only [body]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]))
  dsimp only [maskCircuit]
  refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun i => ?_
  dsimp only [body, w1]
  have hsnoc_c : (fun j : Fin k => Fin.snoc (α := fun _ => ℕ) p i.1 j.castSucc) = p := by
    funext j; simp
  have hsnoc_l : Fin.snoc (α := fun _ => ℕ) p i.1 (Fin.last k) = i.1 := by simp
  refine composeCircuit_congr_eq ?_ rfl (fun _ _ h => by simp [h])
  refine wirePermCircuit_congr' (by simp only [hsnoc_c]) rfl fun j hj1 hj2 => ?_
  dsimp only
  by_cases hj0 : j = 0 <;> simp [hsnoc_l, i.2, hj0]

/-! #### 6. `priorityFirstCircuit` -/

lemma priorityFirstCircuit_size (n : ℕ) :
    (priorityFirstCircuit n).size ≤ 6 * n * n + 10 * n := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [priorityFirstCircuit]; rw [dif_pos rfl, constCircuit_size]
  · dsimp only [priorityFirstCircuit]; rw [dif_neg hn0, composeCircuit_size, wirePermCircuit_size]
    refine le_trans (Nat.add_le_add_right (shareParArrayCircuit_size_le n 1 n _ _ _ (6 * n + 7) (fun t => by
      rw [composeCircuit_size, composeCircuit_size, bitwiseNotCircuit_size, bitwiseOpCircuit_size]
      have hbt := balancedBoolTreeCircuit_size t.1 false
      have ht : t.1 < n := t.2
      omega)) n) ?_
    nlinarith

lemma priorityFirstCircuit_circuitDepth (n : ℕ) :
    (priorityFirstCircuit n).circuitDepth ≤ Nat.log 2 (n + 1) + 7 := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [priorityFirstCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; omega
  · dsimp only [priorityFirstCircuit]; rw [dif_neg hn0]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (shareParArrayCircuit_circuitDepth_le n 1 n _ _ _ (Nat.log 2 (n + 1) + 6) (fun t => by
        refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) _) 1) ?_
        have hc := bitwiseNotCircuit_circuitDepth n
        have hd := balancedBoolTreeCircuit_circuitDepth t.1 false
        have he := bitwiseOpCircuit_circuitDepth 1 true
        have hmono : Nat.log 2 (t.1 + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
        omega)) 0) 1) ?_
    omega

lemma priorityFirstCircuit_eval (n : ℕ) (x : Fin n → Bool) (t : Fin n) :
    (priorityFirstCircuit n).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (priorityFirstCircuit_numInputs n)⟩)
      ⟨t.1, Nat.lt_of_lt_of_eq t.2 (priorityFirstCircuit_numOutputs n).symm⟩ = true ↔
      x t = true ∧ ∀ j : Fin n, j.1 < t.1 → x j = false := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt t.2)
  conv_lhs =>
    lhs
    rw [eval_unfold ((priorityFirstCircuit.eq_1 n).trans (dif_neg hn0))]
    dsimp only
    rw [composeCircuit_eval', wirePermCircuit_eval']
    dsimp only
    rw [shareParArrayCircuit_eval]
    simp only [Nat.mod_one]
    rw [composeCircuit_eval', bitwiseOpCircuit_eval]
  have h10 : ¬ (1 + 0 = 0) := by decide
  simp only [h10, ↓reduceIte, Bool.and_eq_true]
  constructor
  · rintro ⟨hx, hbt⟩
    refine ⟨by simpa [Nat.div_one] using hx, fun j hj => ?_⟩
    conv at hbt => lhs; rw [composeCircuit_eval']
    have hall := (balancedBoolTreeCircuit_eval (t.1 / 1) false _ _).mp hbt
    simp only [Bool.false_eq_true, ↓reduceIte] at hall
    have hj' := hall ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs, Nat.div_one]; exact hj⟩
    conv at hj' => lhs; rw [bitwiseNotCircuit_eval]
    simpa [Bool.not_eq_true'] using hj'
  · rintro ⟨hx, hprev⟩
    refine ⟨by simpa [Nat.div_one] using hx, ?_⟩
    conv_lhs => rw [composeCircuit_eval']
    refine (balancedBoolTreeCircuit_eval (t.1 / 1) false _ _).mpr ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro j
    have hj_lt : j.1 < t.1 :=
      Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs (t.1 / 1) false)) (Nat.div_one t.1)
    conv_lhs => rw [bitwiseNotCircuit_eval]
    have hxj := hprev ⟨j.1, lt_trans hj_lt t.2⟩ hj_lt
    simp [hxj]

lemma priorityFirstCircuit_hasParamDirectGen {k : ℕ}
    (n : ℕ → (Fin k → ℕ) → ℕ) (hn : IsLogspaceComputableFn k n) :
    HasParamDirectCircuitGen k (fun N p => priorityFirstCircuit (n N p)) := by
  have hzero : HasParamDirectCircuitGen k (fun _ _ => constCircuit 0 0 Fin.elim0) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Fin.elim0)
      (ls_const 0) (ls_const 0)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let n1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => n N fun i => q i.castSucc
  let t1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ q => q (Fin.last k)
  have hn1 : IsLogspaceComputableFn (k + 1) n1 := isLogspaceComputableFn_weakenLast hn
  have ht1 : IsLogspaceComputableFn (k + 1) t1 := ls_proj (Fin.last k)
  let tSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => if t1 N q < n1 N q then t1 N q else 0
  have htSafe : IsLogspaceComputableFn (k + 1) tSafe := ls_ifLt ht1 hn1 ht1 (ls_const 0)
  let nNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => if n N p = 0 then 1 else n N p
  have hnNZ : IsLogspaceComputableFn k nNZ := ls_ite0 hn hn (ls_const 1)
  let n1NZ : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => nNZ N fun i => q i.castSucc
  have hn1NZ : IsLogspaceComputableFn (k + 1) n1NZ := isLogspaceComputableFn_weakenLast hnNZ
  let tSafeNZ : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => if t1 N q < n1NZ N q then t1 N q else 0
  have htSafeNZ : IsLogspaceComputableFn (k + 1) tSafeNZ := ls_ifLt ht1 hn1NZ ht1 (ls_const 0)
  let noneBeforeC : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit := fun N q =>
    composeCircuit (bitwiseNotCircuit (n1NZ N q)) (balancedBoolTreeCircuit (tSafeNZ N q) false) fun j =>
      Sum.inr ⟨j.1, by
        have hj : j.1 < tSafeNZ N q := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs _ false)
        have hlt : tSafeNZ N q ≤ n1NZ N q := by dsimp only [tSafeNZ]; split_ifs <;> omega
        rw [bitwiseNotCircuit_numOutputs]; omega⟩
  have hnb : HasParamDirectCircuitGen (k + 1) noneBeforeC :=
    composeCircuit_inr_id_gen _ _
      (bitwiseNotCircuit_hasParamDirectGen n1NZ hn1NZ)
      (balancedBoolTreeCircuit_hasParamDirectGen tSafeNZ false htSafeNZ)
      (fun N q j => by
        have hj : j.1 < tSafeNZ N q := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs _ false)
        have hlt : tSafeNZ N q ≤ n1NZ N q := by dsimp only [tSafeNZ]; split_ifs <;> omega
        rw [bitwiseNotCircuit_numOutputs]; omega)
  let pickC : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit := fun N q =>
    composeCircuit (noneBeforeC N q) (bitwiseOpCircuit 1 true) fun i =>
      if i.1 = 0 then Sum.inl ⟨tSafeNZ N q, by
        dsimp only [noneBeforeC]; rw [composeCircuit_numInputs, bitwiseNotCircuit_numInputs]
        dsimp only [tSafeNZ, n1NZ, nNZ]; split_ifs <;> omega⟩
      else Sum.inr ⟨0, by dsimp only [noneBeforeC]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩
  have hpick : HasParamDirectCircuitGen (k + 1) pickC := by
    refine composeCircuit_preserve_paramDirectGen noneBeforeC (fun _ _ => bitwiseOpCircuit 1 true) _
      hnb (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_ ?_
    · have hi2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi2 (ls_const 2)
          (ls_ifEq hi2 (ls_const 0) (ls_const 0) (ls_const 1)) (ls_const 0))
      dsimp only; rw [bitwiseOpCircuit_numInputs]; simp only [mul_one]; split_ifs <;> rfl
    · have hi2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
      have ht2 := isLogspaceComputableFn_weakenLast htSafeNZ
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi2 (ls_const 2)
          (ls_ifEq hi2 (ls_const 0) ht2 (ls_const 0)) (ls_const 0))
      dsimp only; rw [bitwiseOpCircuit_numInputs]; simp only [mul_one]; split_ifs <;> rfl
  have hsh := shareParArrayCircuit_preserve_paramDirectGen nNZ (fun _ _ => 1) nNZ pickC
    hnNZ (ls_const 1) hnNZ hpick
    (fun N p t => by dsimp only [pickC, noneBeforeC, n1NZ]; rw [composeCircuit_numInputs, composeCircuit_numInputs, bitwiseNotCircuit_numInputs]; simp [Fin.snoc])
    (fun N p t => by dsimp only [pickC]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs])
  have hwp : HasParamDirectCircuitGen k (fun N p => wirePermCircuit (nNZ N p * 1) (nNZ N p) (fun i => ⟨i.1, by omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen (fun N p => nNZ N p * 1) nNZ _ (ls_mul hnNZ (ls_const 1)) hnNZ ?_
    have hn_w := isLogspaceComputableFn_weakenLast hnNZ
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hn_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnz := composeCircuit_inr_id_gen _ _ hsh hwp (fun N p i => by
    rw [shareParArrayCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  refine hasParamDirectCircuitGen_congr (fun N p => ?_) (hasParamDirectCircuitGen_ite n _ _ hn hzero hnz)
  by_cases h0 : n N p = 0
  · rw [if_pos h0]; dsimp only [priorityFirstCircuit]; rw [dif_pos h0]
  · rw [if_neg h0]; dsimp only [priorityFirstCircuit]; rw [dif_neg h0]
    have heq : nNZ N p = n N p := if_neg h0
    have hcongr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0),
        composeCircuit
          (shareParArrayCircuit m₁ 1 m₁ (fun t =>
            let pick := composeCircuit
              (composeCircuit (bitwiseNotCircuit m₁) (balancedBoolTreeCircuit t.1 false) fun j =>
                Sum.inr ⟨j.1, by
                  have hj : j.1 < t.1 := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs t.1 false)
                  rw [bitwiseNotCircuit_numOutputs]; omega⟩)
              (bitwiseOpCircuit 1 true) fun i =>
                if i.1 = 0 then Sum.inl ⟨t.1, by rw [composeCircuit_numInputs, bitwiseNotCircuit_numInputs]; exact t.2⟩
                else Sum.inr ⟨0, by rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩
            pick)
            (fun t => by rw [composeCircuit_numInputs, composeCircuit_numInputs, bitwiseNotCircuit_numInputs])
            (fun t => by rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]))
          (wirePermCircuit (m₁ * 1) m₁ fun i => ⟨i.1, by omega⟩)
          (fun i => Sum.inr ⟨i.1, by rw [shareParArrayCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩) =
        composeCircuit
          (shareParArrayCircuit m₂ 1 m₂ (fun t =>
            let pick := composeCircuit
              (composeCircuit (bitwiseNotCircuit m₂) (balancedBoolTreeCircuit t.1 false) fun j =>
                Sum.inr ⟨j.1, by
                  have hj : j.1 < t.1 := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs t.1 false)
                  rw [bitwiseNotCircuit_numOutputs]; omega⟩)
              (bitwiseOpCircuit 1 true) fun i =>
                if i.1 = 0 then Sum.inl ⟨t.1, by rw [composeCircuit_numInputs, bitwiseNotCircuit_numInputs]; exact t.2⟩
                else Sum.inr ⟨0, by rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩
            pick)
            (fun t => by rw [composeCircuit_numInputs, composeCircuit_numInputs, bitwiseNotCircuit_numInputs])
            (fun t => by rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]))
          (wirePermCircuit (m₂ * 1) m₂ fun i => ⟨i.1, by omega⟩)
          (fun i => Sum.inr ⟨i.1, by rw [shareParArrayCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩) := by
      intro m₁ m₂ hm _ _; subst hm; rfl
    refine Eq.trans ?_ (hcongr heq (by omega) h0)
    refine composeCircuit_congr_eq (shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun t => ?_) rfl (fun _ _ h => by simp [h])
    dsimp only [pickC, noneBeforeC, tSafeNZ, t1, n1NZ]
    have hsnoc_c : (fun j : Fin k => Fin.snoc (α := fun _ => ℕ) p t.1 j.castSucc) = p := by
      funext j; simp
    have hsnoc_l : Fin.snoc (α := fun _ => ℕ) p t.1 (Fin.last k) = t.1 := by simp
    refine composeCircuit_congr_eq (composeCircuit_congr_eq ?_ ?_ (fun _ _ h => by simp [h])) rfl (fun i1 i2 h => ?_)
    · simp only [hsnoc_c]
    · simp only [hsnoc_c, hsnoc_l, t.2, ↓reduceIte]
    · by_cases hi2 : i2.1 = 0 <;> simp [hsnoc_l, t.2, h, hi2]

/-! #### 7. `encodeFirstIndexCircuit` -/

lemma encodeFirstIndexCircuit_size (n w : ℕ) :
    (encodeFirstIndexCircuit n w).size ≤ w * (6 * n * n + 14 * n + 10) + w := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [encodeFirstIndexCircuit]; rw [dif_pos rfl, constCircuit_size]; omega
  · by_cases hw0 : w = 0
    · subst hw0; dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_pos rfl, constCircuit_size]; omega
    · dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_neg hw0, composeCircuit_size, wirePermCircuit_size]
      refine le_trans (Nat.add_le_add_right (shareParArrayCircuit_size_le n 1 w _ _ _ (6 * n * n + 14 * n + 9) (fun b => by
        rw [composeCircuit_size, shareParCircuit_size, constCircuit_size]
        have h1 := priorityFirstCircuit_size n
        have h2 := balancedBoolTreeCircuit_size n true
        omega)) w) ?_
      exact le_of_eq (by ring)

lemma encodeFirstIndexCircuit_circuitDepth (n w : ℕ) :
    (encodeFirstIndexCircuit n w).circuitDepth ≤ 2 * Nat.log 2 (n + 1) + 11 := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [encodeFirstIndexCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; omega
  · by_cases hw0 : w = 0
    · subst hw0; dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_pos rfl, constCircuit_circuitDepth]; omega
    · dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_neg hw0]
      refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
      rw [wirePermCircuit_circuitDepth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (shareParArrayCircuit_circuitDepth_le n 1 w _ _ _ (2 * Nat.log 2 (n + 1) + 10) (fun b => by
          refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
          have hb := shareParCircuit_circuitDepth (constCircuit n 1 (fun _ => false)) (priorityFirstCircuit n)
            (by rw [constCircuit_numInputs, priorityFirstCircuit_numInputs])
          have hc := constCircuit_circuitDepth n 1 (fun _ => false)
          have hd := priorityFirstCircuit_circuitDepth n
          have he := balancedBoolTreeCircuit_circuitDepth n true
          have hmax : max (constCircuit n 1 (fun _ => false)).circuitDepth (priorityFirstCircuit n).circuitDepth ≤
              Nat.log 2 (n + 1) + 7 := by rw [hc]; exact max_le (Nat.zero_le _) hd
          omega)) 0) 1) ?_
      omega

lemma encodeFirstIndexCircuit_eval_bit (n w : ℕ) (x : Fin n → Bool) (b : Fin w) :
    (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩ = true ↔
      ∃ t : Fin n, (x t = true ∧ ∀ j : Fin n, j.1 < t.1 → x j = false) ∧ (t.1 / 2 ^ b.1) % 2 = 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [eval_unfold ((encodeFirstIndexCircuit.eq_1 0 w).trans (dif_pos rfl)), constCircuit_eval]
    simp only [Bool.false_eq_true, false_iff, not_exists]; intro t; exact Fin.elim0 t
  · have hw0 : w ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt b.2)
    conv_lhs =>
      lhs
      rw [eval_unfold ((encodeFirstIndexCircuit.eq_1 n w).trans ((dif_neg hn0).trans (dif_neg hw0)))]
      dsimp only
      rw [composeCircuit_eval', wirePermCircuit_eval']
      dsimp only
      rw [shareParArrayCircuit_eval]
      simp only [Nat.mod_one]
      rw [composeCircuit_eval']
    rw [balancedBoolTreeCircuit_eval]
    simp only [↓reduceIte, Nat.div_one]
    constructor
    · rintro ⟨t, ht⟩
      have ht_lt : t.1 < n := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs n true)
      by_cases hbit : (t.1 / 2 ^ b.1) % 2 = 1
      · simp only [hbit, ↓reduceIte] at ht
        conv at ht => lhs; rw [shareParCircuit_eval', dif_neg (by simp)]
        have hpf := (priorityFirstCircuit_eval n x ⟨t.1, ht_lt⟩).mp (by
          refine Eq.trans ?_ ht
          refine boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by simp))
        exact ⟨⟨t.1, ht_lt⟩, hpf, hbit⟩
      · simp only [hbit, ↓reduceIte] at ht
        conv at ht => lhs; rw [shareParCircuit_eval', dif_pos (by simp), constCircuit_eval]
        cases ht
    · rintro ⟨t, hpf, hbit⟩
      refine ⟨⟨t.1, by rw [balancedBoolTreeCircuit_numInputs]; exact t.2⟩, ?_⟩
      simp only [hbit, ↓reduceIte]
      conv_lhs => rw [shareParCircuit_eval', dif_neg (by simp)]
      have hpf' := (priorityFirstCircuit_eval n x t).mpr hpf
      refine Eq.trans ?_ hpf'
      refine boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by simp)

lemma encodeFirstIndexCircuit_eval_eq (n w : ℕ) (x : Fin n → Bool) (t : Fin n)
    (ht_lt : t.1 < 2 ^ w)
    (hfirst : x t = true ∧ ∀ j : Fin n, j.1 < t.1 → x j = false) :
    bitsToNat (fun b : Fin w => (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩) = t.1 := by
  have hbits : (fun b : Fin w => (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩) =
      fun b : Fin w => decide ((t.1 / 2 ^ b.1) % 2 = 1) := by
    funext b
    rw [Bool.eq_iff_iff, encodeFirstIndexCircuit_eval_bit, decide_eq_true_iff]
    constructor
    · rintro ⟨t', ht', hbit⟩
      have heq : t' = t := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have := hfirst.2 t' h; rw [ht'.1] at this; cases this
        · have := ht'.2 t h; rw [hfirst.1] at this; cases this
      subst heq; exact hbit
    · intro hbit; exact ⟨t, hfirst, hbit⟩
  rw [hbits, bitsToNat_encode t.1 ht_lt]

lemma encodeFirstIndexCircuit_eval_none (n w : ℕ) (x : Fin n → Bool)
    (hnone : ∀ t : Fin n, x t = false) :
    bitsToNat (fun b : Fin w => (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩) = 0 := by
  have hbits : ∀ b : Fin w, (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩ = false := by
    intro b
    cases h : (encodeFirstIndexCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (encodeFirstIndexCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (encodeFirstIndexCircuit_numOutputs n w).symm⟩
    · rfl
    · obtain ⟨t, ht, _⟩ := (encodeFirstIndexCircuit_eval_bit n w x b).mp h
      rw [hnone t] at ht; cases ht.1
  unfold bitsToNat
  simp [hbits]

lemma encodeFirstIndexCircuit_hasParamDirectGen {k : ℕ}
    (n w : ℕ → (Fin k → ℕ) → ℕ)
    (hn : IsLogspaceComputableFn k n) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun N p => encodeFirstIndexCircuit (n N p) (w N p)) := by
  have hzeroN : HasParamDirectCircuitGen k (fun N p => constCircuit 0 (w N p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) w (fun _ _ _ => false) (ls_const 0) hw
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hzeroW : HasParamDirectCircuitGen k (fun N p => constCircuit (n N p) 0 Fin.elim0) :=
    constCircuit_hasParamDirectGen n (fun _ _ => 0) (fun _ _ => Fin.elim0) hn (ls_const 0)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let n1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => n N fun i => q i.castSucc
  have hn1 : IsLogspaceComputableFn (k + 1) n1 := isLogspaceComputableFn_weakenLast hn
  have hc0 : HasParamDirectCircuitGen (k + 1) (fun N q => constCircuit (n1 N q) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen n1 (fun _ _ => 1) (fun _ _ _ => false) hn1 (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hwithZ := shareParCircuit_preserve_paramDirectGen _ _
    (fun N q => (constCircuit_numInputs _ _ _).trans (priorityFirstCircuit_numInputs _).symm)
    hc0 (priorityFirstCircuit_hasParamDirectGen n1 hn1)
  let bitC : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit := fun N q =>
    composeCircuit (shareParCircuit (constCircuit (n1 N q) 1 (fun _ => false)) (priorityFirstCircuit (n1 N q))
        (by rw [constCircuit_numInputs, priorityFirstCircuit_numInputs]))
      (balancedBoolTreeCircuit (n1 N q) true) fun t =>
        if (t.1 / 2 ^ q (Fin.last k)) % 2 = 1 then
          Sum.inr ⟨1 + t.1, by
            have ht : t.1 < n1 N q := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ true)
            rw [shareParCircuit_numOutputs, constCircuit_numOutputs, priorityFirstCircuit_numOutputs]; omega⟩
        else Sum.inr ⟨0, by rw [shareParCircuit_numOutputs, constCircuit_numOutputs]; exact Nat.add_pos_left Nat.zero_lt_one _⟩
  have hbitC : HasParamDirectCircuitGen (k + 1) bitC := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hwithZ
      (balancedBoolTreeCircuit_hasParamDirectGen n1 true hn1) ?_ ?_
    · have hn2 := isLogspaceComputableFn_weakenLast hn1
      have ht2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt ht2 hn2 (ls_const 1) (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last (k + 1)) < n1 N fun i => a i.castSucc
      · have hlt' : a (Fin.last (k + 1)) < (balancedBoolTreeCircuit (n1 N fun i => a i.castSucc) true).numInputs := by
          rw [balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]; split_ifs <;> rfl
      · have hlt' : ¬ a (Fin.last (k + 1)) < (balancedBoolTreeCircuit (n1 N fun i => a i.castSucc) true).numInputs := by
          rw [balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
    · have hn2 := isLogspaceComputableFn_weakenLast hn1
      have hb2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last k).castSucc) := ls_proj (Fin.last k).castSucc
      have ht2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
      have hbt := ls_bitTest ht2 hb2
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt ht2 hn2
          (ls_ifEq hbt (ls_const 1) (ls_add (ls_const 1) ht2) (ls_const 0))
          (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last (k + 1)) < n1 N fun i => a i.castSucc
      · have hlt' : a (Fin.last (k + 1)) < (balancedBoolTreeCircuit (n1 N fun i => a i.castSucc) true).numInputs := by
          rw [balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]
        have hmod : a (Fin.last (k + 1)) / 2 ^ a (Fin.last k).castSucc % 2 = 0 ∨
            a (Fin.last (k + 1)) / 2 ^ a (Fin.last k).castSucc % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hmod with hm | hm <;> simp [hm]
      · have hlt' : ¬ a (Fin.last (k + 1)) < (balancedBoolTreeCircuit (n1 N fun i => a i.castSucc) true).numInputs := by
          rw [balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
  have hsh := shareParArrayCircuit_preserve_paramDirectGen n (fun _ _ => 1) w bitC
    hn (ls_const 1) hw hbitC
    (fun N p b => by dsimp only [bitC, n1]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]; simp [Fin.snoc])
    (fun N p b => by dsimp only [bitC]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
  have hwp : HasParamDirectCircuitGen k (fun N p => wirePermCircuit (w N p * 1) (w N p) (fun i => ⟨i.1, by omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen (fun N p => w N p * 1) w _ (ls_mul hw (ls_const 1)) hw ?_
    have hw_w := isLogspaceComputableFn_weakenLast hw
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hw_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnz := composeCircuit_inr_id_gen _ _ hsh hwp (fun N p i => by
    rw [shareParArrayCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  refine hasParamDirectCircuitGen_congr (fun N p => ?_)
    (hasParamDirectCircuitGen_ite n _ _ hn hzeroN (hasParamDirectCircuitGen_ite w _ _ hw hzeroW hnz))
  by_cases hn0 : n N p = 0
  · rw [if_pos hn0]; dsimp only [encodeFirstIndexCircuit]; rw [dif_pos hn0]
  · rw [if_neg hn0]
    by_cases hw0 : w N p = 0
    · rw [if_pos hw0]; dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_pos hw0]
    · rw [if_neg hw0]; dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_neg hw0]
      refine composeCircuit_congr_eq (shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun b => ?_) rfl (fun _ _ h => by simp [h])
      dsimp only [bitC, n1]
      have hsnoc_c : (fun j : Fin k => Fin.snoc (α := fun _ => ℕ) p b.1 j.castSucc) = p := by
        funext j; simp
      have hsnoc_l : Fin.snoc (α := fun _ => ℕ) p b.1 (Fin.last k) = b.1 := by simp
      refine composeCircuit_congr_eq (by simp only [hsnoc_c]) (by simp only [hsnoc_c]) (fun i1 i2 h => ?_)
      simp only [hsnoc_l, h]; split_ifs <;> rfl

/-! #### 8. `popcountCircuit` -/

lemma popcountCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n w, (popcountCircuit n w).size ≤ p.eval (n + w) := by
  obtain ⟨pia, hpia⟩ := iterAddCircuit_correct_and_uniform.2.2.1
  refine ⟨pia.comp (Polynomial.X + Polynomial.C 2) + Polynomial.C 2 * Polynomial.X + Polynomial.C 3, fun n w => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [popcountCircuit]; rw [dif_pos rfl, constCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]; omega
  · dsimp only [popcountCircuit]; rw [dif_neg hn0]
    rw [composeCircuit_size, shareParCircuit_size, constCircuit_size, composeCircuit_size,
      shareParCircuit_size, constCircuit_size, wirePermCircuit_size, wirePermCircuit_size]
    have h1 := hpia n 2
    have hmono := nat_poly_eval_mono pia (show n + 2 ≤ (n + w) + 2 by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp]
    omega

lemma popcountCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n w, (popcountCircuit n w).circuitDepth ≤ c * Nat.log 2 (n + 4) + 3 := by
  obtain ⟨cia, hcia⟩ := iterAddCircuit_correct_and_uniform.2.2.2
  refine ⟨cia, fun n w => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [popcountCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; omega
  · dsimp only [popcountCircuit]; rw [dif_neg hn0]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (shareParCircuit_circuitDepth _ _ _) 0) 1) ?_
    rw [constCircuit_circuitDepth, max_eq_right (Nat.zero_le _)]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 0) 1) ?_
    have h4 := shareParCircuit_circuitDepth (constCircuit n 1 (fun _ => false)) (wirePermCircuit n n id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
    rw [constCircuit_circuitDepth, wirePermCircuit_circuitDepth] at h4
    have h4' : (shareParCircuit (constCircuit n 1 (fun _ => false)) (wirePermCircuit n n id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])).circuitDepth = 0 := by omega
    have h5 := hcia n 2
    have heq : n + 2 + 2 = n + 4 := by omega
    rw [heq] at h5
    omega

lemma popcountCircuit_eval (n w : ℕ) (x : Fin n → Bool) (hfit : n < 2 ^ w) :
    bitsToNat (fun b : Fin w => (popcountCircuit n w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs n w)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs n w).symm⟩) =
    ∑ i : Fin n, if x i then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hbit0 : ∀ b : Fin w, (popcountCircuit 0 w).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs 0 w)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs 0 w).symm⟩ = false := by
      intro b
      rw [eval_unfold ((popcountCircuit.eq_1 0 w).trans (dif_pos rfl)), constCircuit_eval]
    unfold bitsToNat; simp [hbit0]
  · let wPop := 2 + Nat.log 2 (n + 1) + 2
    let x2 : Fin (n * 2) → Bool := fun i =>
      if i.1 % 2 = 0 then x ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ else false
    let iaOut : Fin wPop → Bool := fun b =>
      (iterAddCircuit n 2).eval (fun i => x2 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs n 2)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (iterAddCircuit_numOutputs n 2).symm⟩
    have hbit : ∀ b : Fin w, (popcountCircuit n w).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs n w)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs n w).symm⟩ =
        if hb : b.1 < wPop then iaOut ⟨b.1, hb⟩ else false := by
      intro b
      conv_lhs =>
        rw [eval_unfold ((popcountCircuit.eq_1 n w).trans (dif_neg hn0))]
        dsimp only
        rw [composeCircuit_eval', wirePermCircuit_eval']
        dsimp only
      by_cases hb : b.1 < wPop
      · have hb' : b.1 < 2 + Nat.log 2 (n + 1) + 2 := hb
        simp only [hb, hb', ↓reduceDIte]
        conv_lhs => rw [shareParCircuit_eval', dif_neg (by simp), composeCircuit_eval']
        dsimp only [iaOut]
        refine boolCircuit_eval_congr rfl _ _ (fun i hi1 hi2 => ?_) _ _ (by simp)
        dsimp only [x2]
        by_cases heven : i % 2 = 0
        · simp only [heven, ↓reduceIte]
          conv_lhs => rw [shareParCircuit_eval', dif_neg (by simp), wirePermCircuit_eval']
          congr 1; ext; simp
        · simp only [heven, ↓reduceIte]
          conv_lhs => rw [shareParCircuit_eval', dif_pos (by simp), constCircuit_eval]
      · have hb' : ¬ b.1 < 2 + Nat.log 2 (n + 1) + 2 := hb
        simp only [hb, hb', ↓reduceDIte]
        conv_lhs => rw [shareParCircuit_eval', dif_pos (by simp), constCircuit_eval]
    have hia := iterAddCircuit_correct_and_uniform.1 n 2 x2 (by decide)
    have hsum_int : bitsToInt iaOut = ((∑ i : Fin n, if x i then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      have hia' : bitsToInt iaOut =
          ∑ k : Fin n, bitsToInt (fun i : Fin 2 => x2 ⟨k.1 * 2 + i.1, mul_add_lt_mul_left k.2 i.2⟩) := by
        refine Eq.trans ?_ hia
        exact bitsToInt_congr (iterAddCircuit_numOutputs n 2).symm _ _ fun _ _ _ => rfl
      rw [hia', Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h0 : x2 ⟨k.1 * 2, by omega⟩ = x k := by
        dsimp only [x2]
        have hm : (k.1 * 2) % 2 = 0 := by omega
        rw [if_pos hm]; congr 1; ext; dsimp only; omega
      have h1 : x2 ⟨k.1 * 2 + 1, mul_add_lt_mul_left k.2 (by decide)⟩ = false := by
        dsimp only [x2]
        have hm : (k.1 * 2 + 1) % 2 ≠ 0 := by omega
        rw [if_neg hm]
      unfold bitsToInt
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
        show (2 : ℕ) - 1 = 1 from rfl, add_zero, h0, h1, Bool.false_eq_true, ↓reduceIte]
      cases x k <;> simp
    have hsum_le : (∑ i : Fin n, if x i then (1 : ℕ) else 0) ≤ n := by
      calc (∑ i : Fin n, if x i then (1 : ℕ) else 0) ≤ ∑ _i : Fin n, 1 :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        _ = n := by simp
    have hpow_pop : n < 2 ^ (wPop - 1) := by
      have hlt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have hle : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (wPop - 1) :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [wPop]; omega)
      omega
    have hmsb : iaOut ⟨wPop - 1, by dsimp only [wPop]; omega⟩ = false := by
      cases hm : iaOut ⟨wPop - 1, by dsimp only [wPop]; omega⟩
      · rfl
      · have hneg := bitsToInt_msb_true (by dsimp only [wPop]; omega : 0 < wPop) iaOut hm
        have hlt2 := bitsToNat_lt_two_pow iaOut
        have : bitsToInt iaOut < 0 := by
          rw [hneg]; have : (bitsToNat iaOut : ℤ) < (2 : ℤ) ^ wPop := by exact_mod_cast hlt2
          omega
        rw [hsum_int] at this; omega
    have hia_nat : bitsToNat iaOut = ∑ i : Fin n, if x i then 1 else 0 := by
      have hf := bitsToInt_msb_false (by dsimp only [wPop]; omega : 0 < wPop) iaOut hmsb
      rw [hsum_int] at hf; exact_mod_cast hf.symm
    have hbits_eq : (fun b : Fin w => (popcountCircuit n w).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs n w)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs n w).symm⟩) =
        fun b : Fin w => decide (((∑ i : Fin n, if x i then 1 else 0) / 2 ^ b.1) % 2 = 1) := by
      funext b
      refine (hbit b).trans ?_
      by_cases hb : b.1 < wPop
      · rw [dif_pos hb, Bool.eq_iff_iff, decide_eq_true_iff, ← hia_nat, bitsToNat_bit iaOut ⟨b.1, hb⟩]
      · rw [dif_neg hb]
        have hge : 2 ^ wPop ≤ 2 ^ b.1 := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt : ∑ i : Fin n, (if x i then 1 else 0) < 2 ^ b.1 := by
          have : 2 ^ (wPop - 1) ≤ 2 ^ wPop := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdiv : (∑ i : Fin n, if x i then 1 else 0) / 2 ^ b.1 = 0 := Nat.div_eq_of_lt hlt
        rw [hdiv]; rfl
    rw [hbits_eq, bitsToNat_encode _ (lt_of_le_of_lt hsum_le hfit)]

lemma popcountCircuit_hasParamDirectGen {k : ℕ}
    (n w : ℕ → (Fin k → ℕ) → ℕ)
    (hn : IsLogspaceComputableFn k n) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun N p => popcountCircuit (n N p) (w N p)) := by
  have hzero : HasParamDirectCircuitGen k (fun N p => constCircuit 0 (w N p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) w (fun _ _ _ => false) (ls_const 0) hw
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hc0 : HasParamDirectCircuitGen k (fun N p => constCircuit (n N p) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen n (fun _ _ => 1) (fun _ _ _ => false) hn (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hid : HasParamDirectCircuitGen k (fun N p => wirePermCircuit (n N p) (n N p) id) := by
    refine wirePermCircuit_hasParamDirectGen n n (fun _ _ => id) hn hn ?_
    have hn_w := isLogspaceComputableFn_weakenLast hn
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hn_w hi_w (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hwithZ := shareParCircuit_preserve_paramDirectGen _ _
    (fun N p => (constCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _).symm) hc0 hid
  let sumC : ℕ → (Fin k → ℕ) → BoolCircuit := fun N p =>
    composeCircuit (shareParCircuit (constCircuit (n N p) 1 (fun _ => false)) (wirePermCircuit (n N p) (n N p) id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]))
      (iterAddCircuit (n N p) 2) fun i =>
        if i.1 % 2 = 0 then Sum.inr ⟨1 + i.1 / 2, by
          have hi2 : i.1 < n N p * 2 := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs _ 2)
          rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]; omega⟩
        else Sum.inr ⟨0, by rw [shareParCircuit_numOutputs, constCircuit_numOutputs]; exact Nat.add_pos_left Nat.zero_lt_one _⟩
  have hsumC : HasParamDirectCircuitGen k sumC := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hwithZ
      (iterAddCircuit_hasParamDirectGen_param n (fun _ _ => 2) hn (ls_const 2)) ?_ ?_
    · have hn_w := isLogspaceComputableFn_weakenLast hn
      have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi_w (ls_mul hn_w (ls_const 2)) (ls_const 1) (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last k) < (n N fun i => a i.castSucc) * 2
      · have hlt' : a (Fin.last k) < (iterAddCircuit (n N fun i => a i.castSucc) 2).numInputs := by
          rw [iterAddCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]; split_ifs <;> rfl
      · have hlt' : ¬ a (Fin.last k) < (iterAddCircuit (n N fun i => a i.castSucc) 2).numInputs := by
          rw [iterAddCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
    · have hn_w := isLogspaceComputableFn_weakenLast hn
      have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi_w (ls_mul hn_w (ls_const 2))
          (ls_ifEq (ls_mod hi_w (ls_const 2)) (ls_const 0)
            (ls_add (ls_const 1) (ls_div hi_w (ls_const 2))) (ls_const 0))
          (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last k) < (n N fun i => a i.castSucc) * 2
      · have hlt' : a (Fin.last k) < (iterAddCircuit (n N fun i => a i.castSucc) 2).numInputs := by
          rw [iterAddCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]; split_ifs <;> rfl
      · have hlt' : ¬ a (Fin.last k) < (iterAddCircuit (n N fun i => a i.castSucc) 2).numInputs := by
          rw [iterAddCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
  have hwithZ2 := shareParCircuit_preserve_paramDirectGen _ sumC
    (fun N p => by dsimp only [sumC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs])
    hc0 hsumC
  let wPopFn : ℕ → (Fin k → ℕ) → ℕ := fun N p => 2 + Nat.log 2 (n N p + 1) + 2
  have hwPop : IsLogspaceComputableFn k wPopFn :=
    ls_add (ls_add (ls_const 2) (ls_log2 (ls_add hn (ls_const 1)))) (ls_const 2)
  have hwp : HasParamDirectCircuitGen k (fun N p =>
      wirePermCircuit (1 + wPopFn N p) (w N p) fun b =>
        if hb : b.1 < wPopFn N p then ⟨1 + b.1, by omega⟩ else ⟨0, by omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun N p => 1 + wPopFn N p) w _
      (ls_add (ls_const 1) hwPop) hw ?_
    have hwPop_w := isLogspaceComputableFn_weakenLast hwPop
    have hw_w := isLogspaceComputableFn_weakenLast hw
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hw_w
        (ls_ifLt hi_w hwPop_w (ls_add (ls_const 1) hi_w) (ls_const 0))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hnz := composeCircuit_inr_id_gen _ _ hwithZ2 hwp (fun N p i => by
    have hi : i.1 < 1 + wPopFn N p := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
    dsimp only [sumC, wPopFn] at hi ⊢
    rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, iterAddCircuit_numOutputs, constCircuit_numOutputs]
    exact hi)
  refine hasParamDirectCircuitGen_congr (fun N p => ?_) (hasParamDirectCircuitGen_ite n _ _ hn hzero hnz)
  by_cases hn0 : n N p = 0
  · rw [if_pos hn0]; dsimp only [popcountCircuit]; rw [dif_pos hn0]
  · rw [if_neg hn0]; dsimp only [popcountCircuit]; rw [dif_neg hn0]

/-! #### 9. `selectOneHotCircuit` -/

lemma selectOneHotCircuit_size (k w : ℕ) :
    (selectOneHotCircuit k w).size ≤ k * (7 * w + 3) + w * (4 * (k + 1) + 1) := by
  by_cases hk0 : k = 0
  · subst hk0; dsimp only [selectOneHotCircuit]; rw [dif_pos rfl, constCircuit_size]; omega
  · dsimp only [selectOneHotCircuit]; rw [dif_neg hk0, composeCircuit_size, parReplicateCircuit_size]
    refine le_trans (Nat.add_le_add_right (shareParArrayCircuit_size_le (k + k * w) w k _ _ _ (7 * w + 1) (fun j => by
      rw [composeCircuit_size, wirePermCircuit_size]
      have hm := maskCircuit_size w
      omega)) _) ?_
    have hbt := balancedBoolTreeCircuit_size k true
    have hmax : max (balancedBoolTreeCircuit k true).numGates 1 ≤ 4 * (k + 1) + 1 :=
      max_le (le_trans hbt (Nat.le_add_right _ 1)) (by omega)
    have hrep : w * max (balancedBoolTreeCircuit k true).numGates 1 ≤ w * (4 * (k + 1) + 1) :=
      Nat.mul_le_mul_left w hmax
    have hmul : k * (7 * w + 1 + 1) ≤ k * (7 * w + 3) := Nat.mul_le_mul_left k (by omega)
    omega

lemma selectOneHotCircuit_circuitDepth (k w : ℕ) :
    (selectOneHotCircuit k w).circuitDepth ≤ Nat.log 2 (k + 1) + 6 := by
  by_cases hk0 : k = 0
  · subst hk0; dsimp only [selectOneHotCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; omega
  · dsimp only [selectOneHotCircuit]; rw [dif_neg hk0]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (shareParArrayCircuit_circuitDepth_le (k + k * w) w k _ _ _ 3 (fun j => by
        refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        rw [wirePermCircuit_circuitDepth]
        have hc := maskCircuit_circuitDepth w
        omega)) 1) _) ?_
    have h3 := parReplicateCircuit_circuitDepth w (balancedBoolTreeCircuit k true)
    have h4 := balancedBoolTreeCircuit_circuitDepth k true
    omega

lemma selectOneHotCircuit_eval (k w : ℕ) (x : Fin (k + k * w) → Bool) (o : Fin w) :
    (selectOneHotCircuit k w).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (selectOneHotCircuit_numInputs k w)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (selectOneHotCircuit_numOutputs k w).symm⟩ = true ↔
      ∃ j : Fin k, x ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩ = true ∧
        x ⟨k + j.1 * w + o.1, by rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 o.2) k⟩ = true := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [eval_unfold ((selectOneHotCircuit.eq_1 0 w).trans (dif_pos rfl)), constCircuit_eval]
    simp only [Bool.false_eq_true, false_iff, not_exists]; intro j; exact Fin.elim0 j
  · conv_lhs =>
      lhs
      rw [eval_unfold ((selectOneHotCircuit.eq_1 k w).trans (dif_neg hk0))]
      dsimp only
      rw [composeCircuit_eval', parReplicateCircuit_eval]
    rw [balancedBoolTreeCircuit_eval]
    simp only [↓reduceIte, balancedBoolTreeCircuit_numOutputs, Nat.div_one,
      balancedBoolTreeCircuit_numInputs]
    constructor
    · rintro ⟨j, hj⟩
      have hj_lt : j.1 < k := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k true)
      have hdiv : (o.1 * k + j.1) / k = o.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hk0),
          Nat.div_eq_of_lt hj_lt, zero_add]
      have hmod : (o.1 * k + j.1) % k = j.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
      conv at hj => lhs; rw [shareParArrayCircuit_eval]
      have hdiv2 : ((o.1 * k + j.1) % k * w + (o.1 * k + j.1) / k) / w = j.1 := by
        rw [hdiv, hmod, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt o.2),
          Nat.div_eq_of_lt o.2, zero_add]
      have hmod2 : ((o.1 * k + j.1) % k * w + (o.1 * k + j.1) / k) % w = o.1 := by
        rw [hdiv, hmod, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt o.2]
      conv at hj => lhs; rw [composeCircuit_eval']
      let xIn : Fin (1 + w) → Bool := fun b =>
        x (if hb0 : b.1 = 0 then ⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.le_add_right _ _)⟩
          else ⟨k + j.1 * w + (b.1 - 1), by
            have hb_lt : b.1 < 1 + w := b.2; have hbw : b.1 - 1 < w := by omega
            rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left hj_lt hbw) k⟩)
      have hm := maskCircuit_eval w xIn o
      have hj' : (maskCircuit w).eval
          (fun i => xIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs w)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 (maskCircuit_numOutputs w).symm⟩ = true := by
        refine (boolCircuit_eval_congr rfl _ _ (fun b hb1 hb2 => ?_) _ _ hmod2.symm).trans hj
        dsimp only [xIn]
        conv_rhs => rw [wirePermCircuit_eval']
        dsimp only
        by_cases hb0 : b = 0
        · simp only [hb0, ↓reduceDIte, hdiv2]
        · simp only [hb0, ↓reduceDIte, hdiv2]
      have hj'' := hm.symm.trans hj'
      rw [Bool.and_eq_true] at hj''
      exact ⟨⟨j.1, hj_lt⟩, by simpa [xIn] using hj''.1, by simpa [xIn] using hj''.2⟩
    · rintro ⟨j, hsel, hval⟩
      refine ⟨⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩, ?_⟩
      have hdiv : (o.1 * k + j.1) / k = o.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hk0),
          Nat.div_eq_of_lt j.2, zero_add]
      have hmod : (o.1 * k + j.1) % k = j.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
      have hdiv2 : ((o.1 * k + j.1) % k * w + (o.1 * k + j.1) / k) / w = j.1 := by
        rw [hdiv, hmod, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt o.2),
          Nat.div_eq_of_lt o.2, zero_add]
      have hmod2 : ((o.1 * k + j.1) % k * w + (o.1 * k + j.1) / k) % w = o.1 := by
        rw [hdiv, hmod, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt o.2]
      conv_lhs => rw [shareParArrayCircuit_eval, composeCircuit_eval']
      let xIn : Fin (1 + w) → Bool := fun b =>
        x (if hb0 : b.1 = 0 then ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩
          else ⟨k + j.1 * w + (b.1 - 1), by
            have hb_lt : b.1 < 1 + w := b.2; have hbw : b.1 - 1 < w := by omega
            rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 hbw) k⟩)
      refine (boolCircuit_eval_congr rfl _
        (fun i => xIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs w)⟩)
        (fun b hb1 hb2 => by
          dsimp only [xIn]
          conv_lhs => rw [wirePermCircuit_eval']
          dsimp only
          by_cases hb0 : b = 0
          · simp only [hb0, ↓reduceDIte, hdiv2]
          · simp only [hb0, ↓reduceDIte, hdiv2])
        _ ⟨o.1, Nat.lt_of_lt_of_eq o.2 (maskCircuit_numOutputs w).symm⟩ hmod2).trans ?_
      refine (maskCircuit_eval w xIn o).trans ?_
      rw [Bool.and_eq_true]
      exact ⟨by simpa [xIn] using hsel, by simpa [xIn] using hval⟩

lemma selectOneHotCircuit_hasParamDirectGen {m : ℕ}
    (k w : ℕ → (Fin m → ℕ) → ℕ)
    (hk : IsLogspaceComputableFn m k) (hw : IsLogspaceComputableFn m w) :
    HasParamDirectCircuitGen m (fun N p => selectOneHotCircuit (k N p) (w N p)) := by
  have hzero : HasParamDirectCircuitGen m (fun N p => constCircuit 0 (w N p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) w (fun _ _ _ => false) (ls_const 0) hw
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let kNZ : ℕ → (Fin m → ℕ) → ℕ := fun N p => if k N p = 0 then 1 else k N p
  have hkNZ : IsLogspaceComputableFn m kNZ := ls_ite0 hk hk (ls_const 1)
  have hkNZ_pos : ∀ N p, 0 < kNZ N p := fun N p => by dsimp only [kNZ]; split_ifs <;> omega
  let niFn : ℕ → (Fin m → ℕ) → ℕ := fun N p => kNZ N p + kNZ N p * w N p
  have hniFn : IsLogspaceComputableFn m niFn := ls_add hkNZ (ls_mul hkNZ hw)
  let k1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun N q => kNZ N fun i => q i.castSucc
  let w1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun N q => w N fun i => q i.castSucc
  let ni1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun N q => k1 N q + k1 N q * w1 N q
  have hk1 : IsLogspaceComputableFn (m + 1) k1 := isLogspaceComputableFn_weakenLast hkNZ
  have hw1 : IsLogspaceComputableFn (m + 1) w1 := isLogspaceComputableFn_weakenLast hw
  have hni1 : IsLogspaceComputableFn (m + 1) ni1 := ls_add hk1 (ls_mul hk1 hw1)
  let bodyC : ℕ → (Fin (m + 1) → ℕ) → BoolCircuit := fun N q =>
    composeCircuit
      (wirePermCircuit (ni1 N q) (1 + w1 N q) fun b =>
        if h0 : b.1 = 0 then
          if hj : q (Fin.last m) < k1 N q then ⟨q (Fin.last m), Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)⟩
          else ⟨0, by dsimp only [ni1, k1]; have := hkNZ_pos N (fun i => q i.castSucc); omega⟩
        else
          if hj : q (Fin.last m) < k1 N q then
            ⟨k1 N q + q (Fin.last m) * w1 N q + (b.1 - 1), by
              have hb_lt : b.1 < 1 + w1 N q := b.2; have hbw : b.1 - 1 < w1 N q := by omega
              dsimp only [ni1]; rw [add_assoc]
              exact Nat.add_lt_add_left (mul_add_lt_mul_left hj hbw) (k1 N q)⟩
          else ⟨0, by dsimp only [ni1, k1]; have := hkNZ_pos N (fun i => q i.castSucc); omega⟩)
      (maskCircuit (w1 N q))
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs _)⟩)
  have hwp1 : HasParamDirectCircuitGen (m + 1) (fun N q =>
      wirePermCircuit (ni1 N q) (1 + w1 N q) fun b =>
        if h0 : b.1 = 0 then
          if hj : q (Fin.last m) < k1 N q then ⟨q (Fin.last m), Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)⟩
          else ⟨0, by dsimp only [ni1, k1]; have := hkNZ_pos N (fun i => q i.castSucc); omega⟩
        else
          if hj : q (Fin.last m) < k1 N q then
            ⟨k1 N q + q (Fin.last m) * w1 N q + (b.1 - 1), by
              have hb_lt : b.1 < 1 + w1 N q := b.2; have hbw : b.1 - 1 < w1 N q := by omega
              dsimp only [ni1]; rw [add_assoc]
              exact Nat.add_lt_add_left (mul_add_lt_mul_left hj hbw) (k1 N q)⟩
          else ⟨0, by dsimp only [ni1, k1]; have := hkNZ_pos N (fun i => q i.castSucc); omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen ni1 (fun N q => 1 + w1 N q) _ hni1 (ls_add (ls_const 1) hw1) ?_
    have hk2 := isLogspaceComputableFn_weakenLast hk1
    have hw2 := isLogspaceComputableFn_weakenLast hw1
    have hj2 : IsLogspaceComputableFn (m + 2) (fun _ a => a (Fin.last m).castSucc) := ls_proj (Fin.last m).castSucc
    have hb2 : IsLogspaceComputableFn (m + 2) (fun _ a => a (Fin.last (m + 1))) := ls_proj (Fin.last (m + 1))
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hb2 (ls_add (ls_const 1) hw2)
        (ls_ifEq hb2 (ls_const 0)
          (ls_ifLt hj2 hk2 hj2 (ls_const 0))
          (ls_ifLt hj2 hk2
            (ls_add (ls_add hk2 (ls_mul hj2 hw2)) (ls_sub hb2 (ls_const 1))) (ls_const 0)))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have hbody := composeCircuit_inr_id_gen _ _ hwp1 (maskCircuit_hasParamDirectGen w1 hw1)
    (fun N q i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs _))
  have hmasked := shareParArrayCircuit_preserve_paramDirectGen niFn w kNZ bodyC
    hniFn hw hkNZ hbody
    (fun N p j => by dsimp only [bodyC, ni1, k1, w1, niFn]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; simp [Fin.snoc])
    (fun N p j => by dsimp only [bodyC, w1]; rw [composeCircuit_numOutputs, maskCircuit_numOutputs]; simp [Fin.snoc])
  have hrep := parReplicateCircuit_preserve_paramDirectGen w
    (fun N p => balancedBoolTreeCircuit (kNZ N p) true) hw
    (balancedBoolTreeCircuit_hasParamDirectGen kNZ true hkNZ)
  have hnz : HasParamDirectCircuitGen m (fun N p =>
      composeCircuit
        (shareParArrayCircuit (niFn N p) (w N p) (kNZ N p) (fun j => bodyC N (Fin.snoc p j.1))
          (fun j => by dsimp only [bodyC, ni1, k1, w1, niFn]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; simp [Fin.snoc])
          (fun j => by dsimp only [bodyC, w1]; rw [composeCircuit_numOutputs, maskCircuit_numOutputs]; simp [Fin.snoc]))
        (parReplicateCircuit (w N p) (balancedBoolTreeCircuit (kNZ N p) true)) fun i =>
          let bit := i.1 / kNZ N p
          let j := i.1 % kNZ N p
          have hi : i.1 < w N p * kNZ N p := Nat.lt_of_lt_of_eq i.2 (by
            rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs])
          have hbit : bit < w N p := div_lt_of_lt_mul_left hi
          have hj : j < kNZ N p := Nat.mod_lt _ (hkNZ_pos N p)
          Sum.inr ⟨j * w N p + bit, by rw [shareParArrayCircuit_numOutputs]; exact mul_add_lt_mul_left hj hbit⟩) := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hmasked hrep ?_ ?_
    · have hk_w := isLogspaceComputableFn_weakenLast hkNZ
      have hw_w := isLogspaceComputableFn_weakenLast hw
      have hi_w : IsLogspaceComputableFn (m + 1) (fun _ a => a (Fin.last m)) := ls_proj (Fin.last m)
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi_w (ls_mul hw_w hk_w) (ls_const 1) (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last m) < (w N fun i => a i.castSucc) * (kNZ N fun i => a i.castSucc)
      · have hlt' : a (Fin.last m) < (parReplicateCircuit (w N fun i => a i.castSucc)
            (balancedBoolTreeCircuit (kNZ N fun i => a i.castSucc) true)).numInputs := by
          rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]
      · have hlt' : ¬ a (Fin.last m) < (parReplicateCircuit (w N fun i => a i.castSucc)
            (balancedBoolTreeCircuit (kNZ N fun i => a i.castSucc) true)).numInputs := by
          rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
    · have hk_w := isLogspaceComputableFn_weakenLast hkNZ
      have hw_w := isLogspaceComputableFn_weakenLast hw
      have hi_w : IsLogspaceComputableFn (m + 1) (fun _ a => a (Fin.last m)) := ls_proj (Fin.last m)
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hi_w (ls_mul hw_w hk_w)
          (ls_add (ls_mul (ls_mod hi_w hk_w) hw_w) (ls_div hi_w hk_w))
          (ls_const 0))
      dsimp only
      by_cases hlt : a (Fin.last m) < (w N fun i => a i.castSucc) * (kNZ N fun i => a i.castSucc)
      · have hlt' : a (Fin.last m) < (parReplicateCircuit (w N fun i => a i.castSucc)
            (balancedBoolTreeCircuit (kNZ N fun i => a i.castSucc) true)).numInputs := by
          rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_pos hlt', if_pos hlt]
      · have hlt' : ¬ a (Fin.last m) < (parReplicateCircuit (w N fun i => a i.castSucc)
            (balancedBoolTreeCircuit (kNZ N fun i => a i.castSucc) true)).numInputs := by
          rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs]; exact hlt
        rw [dif_neg hlt', if_neg hlt]
  refine hasParamDirectCircuitGen_congr (fun N p => ?_) (hasParamDirectCircuitGen_ite k _ _ hk hzero hnz)
  by_cases hk0 : k N p = 0
  · rw [if_pos hk0]; dsimp only [selectOneHotCircuit]; rw [dif_pos hk0]
  · rw [if_neg hk0]; dsimp only [selectOneHotCircuit]; rw [dif_neg hk0]
    have heq : kNZ N p = k N p := if_neg hk0
    have hcongr : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂) (h1 : 0 < c₁) (h2 : c₂ ≠ 0),
        composeCircuit
          (shareParArrayCircuit (c₁ + c₁ * w N p) (w N p) c₁ (fun j =>
            composeCircuit (wirePermCircuit (c₁ + c₁ * w N p) (1 + w N p) fun b =>
              if hb0 : b.1 = 0 then ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩
              else ⟨c₁ + j.1 * w N p + (b.1 - 1), by
                have hb_lt : b.1 < 1 + w N p := b.2; have hbw : b.1 - 1 < w N p := by omega
                rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 hbw) c₁⟩)
              (maskCircuit (w N p))
              (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs _)⟩))
            (fun _ => by rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
            (fun _ => by rw [composeCircuit_numOutputs, maskCircuit_numOutputs]))
          (parReplicateCircuit (w N p) (balancedBoolTreeCircuit c₁ true)) (fun i =>
            let bit := i.1 / c₁; let j := i.1 % c₁
            have hi : i.1 < w N p * c₁ := Nat.lt_of_lt_of_eq i.2 (by rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs])
            Sum.inr ⟨j * w N p + bit, by rw [shareParArrayCircuit_numOutputs]; exact mul_add_lt_mul_left (Nat.mod_lt _ h1) (div_lt_of_lt_mul_left hi)⟩) =
        composeCircuit
          (shareParArrayCircuit (c₂ + c₂ * w N p) (w N p) c₂ (fun j =>
            composeCircuit (wirePermCircuit (c₂ + c₂ * w N p) (1 + w N p) fun b =>
              if hb0 : b.1 = 0 then ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩
              else ⟨c₂ + j.1 * w N p + (b.1 - 1), by
                have hb_lt : b.1 < 1 + w N p := b.2; have hbw : b.1 - 1 < w N p := by omega
                rw [add_assoc]; exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 hbw) c₂⟩)
              (maskCircuit (w N p))
              (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs _)⟩))
            (fun _ => by rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
            (fun _ => by rw [composeCircuit_numOutputs, maskCircuit_numOutputs]))
          (parReplicateCircuit (w N p) (balancedBoolTreeCircuit c₂ true)) (fun i =>
            let bit := i.1 / c₂; let j := i.1 % c₂
            have hi : i.1 < w N p * c₂ := Nat.lt_of_lt_of_eq i.2 (by rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs])
            Sum.inr ⟨j * w N p + bit, by rw [shareParArrayCircuit_numOutputs]; exact mul_add_lt_mul_left (Nat.mod_lt _ (Nat.pos_of_ne_zero h2)) (div_lt_of_lt_mul_left hi)⟩) := by
      intro c₁ c₂ hc _ _; subst hc; rfl
    refine Eq.trans ?_ (hcongr heq (hkNZ_pos N p) hk0)
    refine composeCircuit_congr_eq (shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun j => ?_) rfl (fun _ _ h => by simp [h])
    dsimp only [bodyC, ni1, k1, w1, niFn]
    have hsnoc_c : (fun i : Fin m => Fin.snoc (α := fun _ => ℕ) p j.1 i.castSucc) = p := by
      funext i; simp
    have hsnoc_l : Fin.snoc (α := fun _ => ℕ) p j.1 (Fin.last m) = j.1 := by simp
    refine composeCircuit_congr_eq ?_ (by simp only [hsnoc_c]) (fun _ _ h => by simp [h])
    refine wirePermCircuit_congr' (by simp only [hsnoc_c]) (by simp only [hsnoc_c]) fun b hb1 hb2 => ?_
    dsimp only
    by_cases hb0 : b = 0 <;> simp [hsnoc_l, j.2, hb0]

end RealCorankOneMonoids

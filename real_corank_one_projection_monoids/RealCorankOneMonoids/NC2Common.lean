module

public import RealCorankOneMonoids.NC2Primitives

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-! ### Section 5 Graph/Tree Stages & Rational Matrix Compilers -/

/-- Priority one-hot selector: given `n` bits, outputs `1` only at the smallest `t < n` with `x[t] = true`
(`n → n`). -/
def priorityFirstCircuit (n : ℕ) : BoolCircuit :=
  if hn0 : n = 0 then constCircuit 0 0 Fin.elim0
  else
    let notAll := bitwiseNotCircuit n
    let pick (t : Fin n) : BoolCircuit :=
      let noneBefore := composeCircuit notAll (balancedBoolTreeCircuit t.1 false) fun j =>
        Sum.inr ⟨j.1, by
          have hj : j.1 < t.1 := Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs t.1 false)
          dsimp only [notAll]; rw [bitwiseNotCircuit_numOutputs]; omega⟩
      composeCircuit noneBefore (bitwiseOpCircuit 1 true) fun i =>
        if i.1 = 0 then Sum.inl ⟨t.1, Nat.lt_of_lt_of_eq t.2 (by dsimp only [noneBefore]; rw [composeCircuit_numInputs, bitwiseNotCircuit_numInputs])⟩
        else Sum.inr ⟨0, by
          dsimp only [noneBefore]
          rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]
          exact Nat.zero_lt_one⟩
    composeCircuit (shareParArrayCircuit n 1 n pick
        (fun t => by dsimp only [pick]; rw [composeCircuit_numInputs, composeCircuit_numInputs, bitwiseNotCircuit_numInputs])
        (fun t => by dsimp only [pick]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]))
      (wirePermCircuit (n * 1) n fun i => ⟨i.1, by omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        rw [shareParArrayCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs (n * 1) n _)⟩)

@[simp] lemma priorityFirstCircuit_numInputs (n : ℕ) :
    (priorityFirstCircuit n).numInputs = n := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [priorityFirstCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
  · dsimp only [priorityFirstCircuit]; rw [dif_neg hn0, composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] lemma priorityFirstCircuit_numOutputs (n : ℕ) :
    (priorityFirstCircuit n).numOutputs = n := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [priorityFirstCircuit]; rw [dif_pos rfl, constCircuit_numOutputs]
  · dsimp only [priorityFirstCircuit]; rw [dif_neg hn0, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Binary index encoder for the smallest `t < n` with `x[t] = true` (`n → w`, `0` if none). -/
def encodeFirstIndexCircuit (n w : ℕ) : BoolCircuit :=
  if hn0 : n = 0 then constCircuit 0 w (fun _ => false)
  else if hw0 : w = 0 then constCircuit n 0 Fin.elim0
  else
    let withZero := shareParCircuit (constCircuit n 1 (fun _ => false))
      (priorityFirstCircuit n) (by rw [constCircuit_numInputs, priorityFirstCircuit_numInputs])
    let bitCircuit (b : Fin w) : BoolCircuit :=
      composeCircuit withZero (balancedBoolTreeCircuit n true) fun t =>
        if (t.1 / 2 ^ b.1) % 2 = 1 then
          Sum.inr ⟨1 + t.1, by
            have ht : t.1 < n := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs n true)
            dsimp only [withZero]
            rw [shareParCircuit_numOutputs, constCircuit_numOutputs, priorityFirstCircuit_numOutputs]
            omega⟩
        else Sum.inr ⟨0, by
          dsimp only [withZero]
          rw [shareParCircuit_numOutputs, constCircuit_numOutputs]
          exact Nat.add_pos_left Nat.zero_lt_one _⟩
    composeCircuit (shareParArrayCircuit n 1 w bitCircuit
        (fun b => by dsimp only [bitCircuit]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
        (fun b => by dsimp only [bitCircuit]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]))
      (wirePermCircuit (w * 1) w fun i => ⟨i.1, by omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        rw [shareParArrayCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs (w * 1) w _)⟩)

@[simp] lemma encodeFirstIndexCircuit_numInputs (n w : ℕ) :
    (encodeFirstIndexCircuit n w).numInputs = n := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [encodeFirstIndexCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
  · by_cases hw0 : w = 0
    · dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_pos hw0, constCircuit_numInputs]
    · dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_neg hw0, composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] lemma encodeFirstIndexCircuit_numOutputs (n w : ℕ) :
    (encodeFirstIndexCircuit n w).numOutputs = w := by
  by_cases hn0 : n = 0
  · dsimp only [encodeFirstIndexCircuit]; rw [dif_pos hn0, constCircuit_numOutputs]
  · by_cases hw0 : w = 0
    · subst hw0; dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_pos rfl, constCircuit_numOutputs]
    · dsimp only [encodeFirstIndexCircuit]; rw [dif_neg hn0, dif_neg hw0, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Bitwise population count of `n` Boolean wires, represented in `w` unsigned bits (`n → w`). -/
def popcountCircuit (n w : ℕ) : BoolCircuit :=
  if hn0 : n = 0 then constCircuit 0 w (fun _ => false)
  else
    let wPop := 2 + Nat.log 2 (n + 1) + 2
    let withZero := shareParCircuit (constCircuit n 1 (fun _ => false))
      (wirePermCircuit n n id) (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
    let hwithZero_in : withZero.numInputs = n :=
      (shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _)
    let hwithZero_out : withZero.numOutputs = 1 + n :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
    let sumCirc := composeCircuit withZero (iterAddCircuit n 2) fun i =>
      if i.1 % 2 = 0 then
        Sum.inr ⟨1 + i.1 / 2, by
          have hi2 : i.1 < n * 2 := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs n 2)
          exact Nat.lt_of_lt_of_eq (by omega) hwithZero_out.symm⟩
      else Sum.inr ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hwithZero_out.symm⟩
    let hsumCirc_in : sumCirc.numInputs = n := (composeCircuit_numInputs _ _ _).trans hwithZero_in
    let hsumCirc_out : sumCirc.numOutputs = wPop :=
      (composeCircuit_numOutputs _ _ _).trans (iterAddCircuit_numOutputs n 2)
    let withZero2 := shareParCircuit (constCircuit n 1 (fun _ => false)) sumCirc
      ((constCircuit_numInputs _ _ _).trans hsumCirc_in.symm)
    let hwithZero2_out : withZero2.numOutputs = 1 + wPop :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, hsumCirc_out])
    composeCircuit withZero2
      (wirePermCircuit (1 + wPop) w fun b =>
        if hb : b.1 < wPop then ⟨1 + b.1, by omega⟩ else ⟨0, by omega⟩)
      (fun i => Sum.inr ⟨i.1,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)) hwithZero2_out.symm⟩)

@[simp] lemma popcountCircuit_numInputs (n w : ℕ) :
    (popcountCircuit n w).numInputs = n := by
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [popcountCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
  · dsimp only [popcountCircuit]; rw [dif_neg hn0, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]

@[simp] lemma popcountCircuit_numOutputs (n w : ℕ) :
    (popcountCircuit n w).numOutputs = w := by
  by_cases hn0 : n = 0
  · dsimp only [popcountCircuit]; rw [dif_pos hn0, constCircuit_numOutputs]
  · dsimp only [popcountCircuit]; rw [dif_neg hn0, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Sign-extension or truncation of a signed two's-complement `wIn`-bit integer to `wOut` bits
(`wIn → wOut`, emitting `0` when `wIn = 0`). -/
def extendSignCircuit (wIn wOut : ℕ) : BoolCircuit :=
  if hw0 : wIn = 0 then constCircuit 0 wOut (fun _ => false)
  else wirePermCircuit wIn wOut fun i =>
    if hi : i.1 < wIn then ⟨i.1, hi⟩
    else ⟨wIn - 1, Nat.sub_lt (Nat.pos_of_ne_zero hw0) Nat.zero_lt_one⟩

@[simp] lemma extendSignCircuit_numInputs (wIn wOut : ℕ) :
    (extendSignCircuit wIn wOut).numInputs = wIn := by
  by_cases hw0 : wIn = 0
  · subst hw0; dsimp only [extendSignCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
  · dsimp only [extendSignCircuit]; rw [dif_neg hw0, wirePermCircuit_numInputs]

@[simp] lemma extendSignCircuit_numOutputs (wIn wOut : ℕ) :
    (extendSignCircuit wIn wOut).numOutputs = wOut := by
  by_cases hw0 : wIn = 0
  · dsimp only [extendSignCircuit]; rw [dif_pos hw0, constCircuit_numOutputs]
  · dsimp only [extendSignCircuit]; rw [dif_neg hw0, wirePermCircuit_numOutputs]

/-- Zero-extension or truncation of an unsigned `wIn`-bit integer to `wOut` bits (`wIn → wOut`). -/
def zeroExtendCircuit (wIn wOut : ℕ) : BoolCircuit :=
  let withZero := shareParCircuit (constCircuit wIn 1 (fun _ => false))
    (wirePermCircuit wIn wIn id) (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  let hwithZero_out : withZero.numOutputs = 1 + wIn :=
    (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
  composeCircuit withZero
    (wirePermCircuit (1 + wIn) wOut fun i =>
      if hi : i.1 < wIn then ⟨1 + i.1, by omega⟩ else ⟨0, by omega⟩)
    (fun i => Sum.inr ⟨i.1,
      Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)) hwithZero_out.symm⟩)

@[simp] lemma zeroExtendCircuit_numInputs (wIn wOut : ℕ) :
    (zeroExtendCircuit wIn wOut).numInputs = wIn := by
  dsimp only [zeroExtendCircuit]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]

@[simp] lemma zeroExtendCircuit_numOutputs (wIn wOut : ℕ) :
    (zeroExtendCircuit wIn wOut).numOutputs = wOut := by
  dsimp only [zeroExtendCircuit]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Unsigned `<` comparison of two `w`-bit unsigned integers (`2 * w → 1`). -/
def ltNatCircuit (w : ℕ) : BoolCircuit :=
  let sext := zeroExtendCircuit w (w + 1)
  let twoSext := parCircuit sext sext
  composeCircuit twoSext (ltTwosCircuit (w + 1)) fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * (w + 1) := Nat.lt_of_lt_of_eq i.2 (ltTwosCircuit_numInputs (w + 1))
      dsimp only [twoSext, sext]
      rw [parCircuit_numOutputs, zeroExtendCircuit_numOutputs, ← two_mul]
      exact hi⟩

@[simp] lemma ltNatCircuit_numInputs (w : ℕ) : (ltNatCircuit w).numInputs = 2 * w := by
  dsimp only [ltNatCircuit]
  rw [composeCircuit_numInputs, parCircuit_numInputs, zeroExtendCircuit_numInputs, two_mul]

@[simp] lemma ltNatCircuit_numOutputs (w : ℕ) : (ltNatCircuit w).numOutputs = 1 := by
  dsimp only [ltNatCircuit]
  rw [composeCircuit_numOutputs, ltTwosCircuit_numOutputs]

/-- Mask a `w`-bit vector by 1 enable bit (`1 + w → w`: `en && v[i]`). -/
def maskCircuit (w : ℕ) : BoolCircuit :=
  shareParArrayCircuit (1 + w) 1 w
    (fun i =>
      composeCircuit (wirePermCircuit (1 + w) 2 fun j =>
        if j.1 = 0 then ⟨0, by omega⟩ else ⟨1 + i.1, by omega⟩)
        (bitwiseOpCircuit 1 true)
        (fun j => Sum.inr ⟨j.1, by
          rw [wirePermCircuit_numOutputs]
          exact Nat.lt_of_lt_of_eq j.2 (bitwiseOpCircuit_numInputs 1 true)⟩))
    (fun _ => by rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
    (fun _ => by rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs])

@[simp] lemma maskCircuit_numInputs (w : ℕ) : (maskCircuit w).numInputs = 1 + w := by
  dsimp only [maskCircuit]; rw [shareParArrayCircuit_numInputs]
@[simp] lemma maskCircuit_numOutputs (w : ℕ) : (maskCircuit w).numOutputs = w := by
  dsimp only [maskCircuit]; rw [shareParArrayCircuit_numOutputs, mul_one]

/-- One-hot multiplexer over `k` candidates of width `w`: given `(sel : k, vals : k * w)`,
outputs bitwise OR over `j < k` of `sel[j] && vals[j]` (`k + k * w → w`). -/
def selectOneHotCircuit (k w : ℕ) : BoolCircuit :=
  if hk0 : k = 0 then constCircuit 0 w (fun _ => false)
  else
    let ni := k + k * w
    let masked := shareParArrayCircuit ni w k
      (fun j =>
        composeCircuit
          (wirePermCircuit ni (1 + w) fun b =>
            if hb0 : b.1 = 0 then ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right k (k * w))⟩
            else ⟨k + j.1 * w + (b.1 - 1), by
              have hb_lt : b.1 < 1 + w := b.2
              have hbw : b.1 - 1 < w := by omega
              dsimp only [ni]; rw [add_assoc]
              exact Nat.add_lt_add_left (mul_add_lt_mul_left j.2 hbw) k⟩)
          (maskCircuit w)
          (fun i => Sum.inr ⟨i.1, by
            rw [wirePermCircuit_numOutputs]
            exact Nat.lt_of_lt_of_eq i.2 (maskCircuit_numInputs w)⟩))
      (fun _ => by rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
      (fun _ => by rw [composeCircuit_numOutputs, maskCircuit_numOutputs])
    composeCircuit masked (parReplicateCircuit w (balancedBoolTreeCircuit k true)) fun i =>
      let bit := i.1 / k
      let j := i.1 % k
      have hi : i.1 < w * k := Nat.lt_of_lt_of_eq i.2 (by
        rw [parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs])
      have hbit : bit < w := div_lt_of_lt_mul_left hi
      have hj : j < k := Nat.mod_lt _ (Nat.pos_of_ne_zero hk0)
      Sum.inr ⟨j * w + bit, by
        dsimp only [masked]; rw [shareParArrayCircuit_numOutputs]
        exact mul_add_lt_mul_left hj hbit⟩

@[simp] lemma selectOneHotCircuit_numInputs (k w : ℕ) :
    (selectOneHotCircuit k w).numInputs = k + k * w := by
  by_cases hk0 : k = 0
  · subst hk0; dsimp only [selectOneHotCircuit]; rw [dif_pos rfl, constCircuit_numInputs]; simp
  · dsimp only [selectOneHotCircuit]; rw [dif_neg hk0, composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] lemma selectOneHotCircuit_numOutputs (k w : ℕ) :
    (selectOneHotCircuit k w).numOutputs = w := by
  by_cases hk0 : k = 0
  · dsimp only [selectOneHotCircuit]; rw [dif_pos hk0, constCircuit_numOutputs]
  · dsimp only [selectOneHotCircuit]
    rw [dif_neg hk0, composeCircuit_numOutputs, parReplicateCircuit_numOutputs,
      balancedBoolTreeCircuit_numOutputs, mul_one]

section Section5CircuitHelpers

lemma isLogspaceComputableFn_ifLt {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a < rhs n a then fTrue n a else fFalse n a) := by
  have hsub := isLogspaceComputableFn_closure.2.2.2.2.1 k rhs lhs hr hl
  have hite := isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.2.1 k
    (fun n a => rhs n a - lhs n a) fTrue fFalse hsub hT hF
  have heq : (fun n a => if lhs n a < rhs n a then fTrue n a else fFalse n a) =
      fun n a => if rhs n a - lhs n a = 0 then fFalse n a else fTrue n a := by
    funext n a
    by_cases h : lhs n a < rhs n a
    · have : rhs n a - lhs n a ≠ 0 := by omega
      simp [h, this]
    · have : rhs n a - lhs n a = 0 := by omega
      simp [h, this]
  rwa [heq]

lemma isLogspaceComputableFn_ifLe {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) := by
  have hite := isLogspaceComputableFn_ifLt rhs lhs fFalse fTrue hr hl hF hT
  have heq : (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) =
      fun n a => if rhs n a < lhs n a then fFalse n a else fTrue n a := by
    funext n a
    by_cases h : lhs n a ≤ rhs n a <;>
      simp [h, show rhs n a < lhs n a ↔ ¬lhs n a ≤ rhs n a from not_le.symm]
  rwa [heq]

lemma isLogspaceComputableFn_ifEq {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) := by
  have h1 := isLogspaceComputableFn_ifLe rhs lhs fTrue fFalse hr hl hT hF
  have h2 := isLogspaceComputableFn_ifLe lhs rhs
    (fun n a => if rhs n a ≤ lhs n a then fTrue n a else fFalse n a) fFalse hl hr h1 hF
  have heq : (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) =
      fun n a => if lhs n a ≤ rhs n a then (if rhs n a ≤ lhs n a then fTrue n a else fFalse n a)
        else fFalse n a := by
    funext n a
    by_cases h1 : lhs n a ≤ rhs n a <;> by_cases h2 : rhs n a ≤ lhs n a <;>
      simp [h1, h2, show lhs n a = rhs n a ↔ lhs n a ≤ rhs n a ∧ rhs n a ≤ lhs n a from le_antisymm_iff]
  rwa [heq]

lemma isLogspaceComputableFn_bitTest {m : ℕ}
    (t s : ℕ → (Fin m → ℕ) → ℕ)
    (ht : IsLogspaceComputableFn m t) (hs : IsLogspaceComputableFn m s) :
    IsLogspaceComputableFn m (fun n p => (t n p / 2 ^ s n p) % 2) := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a =>
    let p : Fin m → ℕ := fun i => a i.castSucc.castSucc
    let idx := a (Fin.last m).castSucc
    let acc := a (Fin.last (m + 1))
    if idx = 0 then t n p / 2 else acc / 2
  have hstep : IsLogspaceComputableFn (m + 2) step := by
    have ht'' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast ht)
    exact cl.2.2.2.2.2.2.2.2.2.1 (m + 2)
      (fun _ a => a (Fin.last m).castSucc)
      (fun _ a => a (Fin.last (m + 1)) / 2)
      (fun n a => t n (fun i => a i.castSucc.castSucc) / 2)
      (cl.2.1 (m + 2) (Fin.last m).castSucc)
      (cl.2.2.2.2.2.2.1 (m + 2) _ _ (cl.2.1 (m + 2) (Fin.last (m + 1))) (cl.1 (m + 2) 2))
      (cl.2.2.2.2.2.2.1 (m + 2) _ _ ht'' (cl.1 (m + 2) 2))
  have hrec_eq : ∀ (n : ℕ) (p : Fin m → ℕ) (u : ℕ),
      (if u = 0 then t n p else Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) u) =
        t n p / 2 ^ u := by
    intro n p u
    have hstep_fn : ∀ i acc, step n (Fin.snoc (Fin.snoc p i) acc) =
        if i = 0 then t n p / 2 else acc / 2 := by
      intro i acc
      dsimp only [step]
      have hp : (fun j : Fin m => Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p i) acc j.castSucc.castSucc) = p := by
        funext j; simp
      rw [hp, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    induction u with
    | zero => simp
    | succ u ih =>
      rw [if_neg (Nat.succ_ne_zero u)]
      change step n (Fin.snoc (Fin.snoc p u) _) = _
      rw [hstep_fn]
      cases u with
      | zero => simp [pow_one]
      | succ u' =>
        rw [if_neg (Nat.succ_ne_zero u')] at ih ⊢
        rw [ih, Nat.div_div_eq_div_mul, ← pow_succ]
  have hrec : IsLogspaceComputableFn m (fun n p =>
      Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) (s n p)) := by
    refine cl.2.2.2.2.2.2.2.2.2.2 m s step hs hstep ?_
    intro K
    obtain ⟨Kt, hKt⟩ := isLogspaceComputableFn_polyBound ht K
    refine ⟨max Kt 1, fun n p hp i _ => ?_⟩
    have hlt : t n p < (n + 2) ^ Kt := hKt n p hp
    have hpow_le : (n + 2) ^ Kt ≤ (n + 2) ^ max Kt 1 :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpos : 0 < (n + 2) ^ max Kt 1 := Nat.pow_pos (by omega)
    cases i with
    | zero => exact hpos
    | succ i' =>
      have := hrec_eq n p (i' + 1)
      rw [if_neg (Nat.succ_ne_zero i')] at this
      rw [this]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hlt hpow_le)
  have hdiv : IsLogspaceComputableFn m (fun n p => t n p / 2 ^ s n p) := by
    refine isLogspaceComputableFn_congr (fun n p => (hrec_eq n p (s n p)).symm) ?_
    exact isLogspaceComputableFn_ifEq s (fun _ _ => 0) t _ hs (cl.1 m 0) ht hrec
  exact cl.2.2.2.2.2.2.2.1 m _ _ hdiv (cl.1 m 2)



lemma hasParamDirectCircuitGen_congr {k : ℕ}
    {C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit}
    (h : ∀ n p, C₁ n p = C₂ n p)
    (hC : HasParamDirectCircuitGen k C₁) :
    HasParamDirectCircuitGen k C₂ := by
  have heq : C₁ = C₂ := funext fun n => funext fun p => h n p
  subst heq; exact hC

lemma composeCircuit_inr_id_gen {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (h1 : HasParamDirectCircuitGen k C₁) (h2 : HasParamDirectCircuitGen k C₂)
    (hw : ∀ n p (i : Fin (C₂ n p).numInputs), i.1 < (C₁ n p).numOutputs) :
    HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (C₁ n p) (C₂ n p) (fun i => Sum.inr ⟨i.1, hw n p i⟩)) := by
  let cl := isLogspaceComputableFn_closure
  have hc2_in_w := isLogspaceComputableFn_weakenLast h2.numInputs_comp
  have hidx_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  refine composeCircuit_preserve_paramDirectGen C₁ C₂ (fun n p i => Sum.inr ⟨i.1, hw n p i⟩) h1 h2 ?_ ?_
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hidx_w hc2_in_w (cl.1 _ 1) (cl.1 _ 0))
    dsimp only; split_ifs <;> rfl
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hidx_w hc2_in_w hidx_w (cl.1 _ 0))
    dsimp only; split_ifs <;> rfl

lemma boolCircuit_eval_congr {C₁ C₂ : BoolCircuit} (h : C₁ = C₂)
    (x₁ : Fin C₁.numInputs → Bool) (x₂ : Fin C₂.numInputs → Bool)
    (hx : ∀ (i : ℕ) (h1 : i < C₁.numInputs) (h2 : i < C₂.numInputs), x₁ ⟨i, h1⟩ = x₂ ⟨i, h2⟩)
    (o₁ : Fin C₁.numOutputs) (o₂ : Fin C₂.numOutputs) (ho : o₁.1 = o₂.1) :
    C₁.eval x₁ o₁ = C₂.eval x₂ o₂ := by
  subst h
  have hxo : x₁ = x₂ := funext fun i => hx i.1 i.2 i.2
  have hoo : o₁ = o₂ := Fin.ext ho
  subst hxo; subst hoo; rfl

lemma wirePermCircuit_congr {ni no₁ no₂ : ℕ}
    {f₁ : Fin no₁ → Fin ni} {f₂ : Fin no₂ → Fin ni}
    (hno : no₁ = no₂)
    (hf : ∀ (k : ℕ) (h₁ : k < no₁) (h₂ : k < no₂), f₁ ⟨k, h₁⟩ = f₂ ⟨k, h₂⟩) :
    wirePermCircuit ni no₁ f₁ = wirePermCircuit ni no₂ f₂ := by
  subst hno; congr 1; funext ⟨k, hk⟩; exact hf k hk hk

lemma shareParArrayCircuit_congr (ni ho cnt : ℕ) (f₁ f₂ : Fin cnt → BoolCircuit)
    (h1_in : ∀ i, (f₁ i).numInputs = ni) (h1_out : ∀ i, (f₁ i).numOutputs = ho)
    (h2_in : ∀ i, (f₂ i).numInputs = ni) (h2_out : ∀ i, (f₂ i).numOutputs = ho)
    (hf : ∀ i, f₁ i = f₂ i) :
    shareParArrayCircuit ni ho cnt f₁ h1_in h1_out =
      shareParArrayCircuit ni ho cnt f₂ h2_in h2_out := by
  have hfeq : f₁ = f₂ := funext hf
  subst hfeq; rfl

lemma composeCircuit_congr_eq {A₁ A₂ B₁ B₂ : BoolCircuit}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {w₁ : Fin B₁.numInputs → Fin A₁.numInputs ⊕ Fin A₁.numOutputs}
    {w₂ : Fin B₂.numInputs → Fin A₂.numInputs ⊕ Fin A₂.numOutputs}
    (hw : ∀ (i1 : Fin B₁.numInputs) (i2 : Fin B₂.numInputs), i1.1 = i2.1 →
      (match w₁ i1 with | Sum.inl j => (0, j.1) | Sum.inr o => (1, o.1)) =
      (match w₂ i2 with | Sum.inl j => (0, j.1) | Sum.inr o => (1, o.1))) :
    composeCircuit A₁ B₁ w₁ = composeCircuit A₂ B₂ w₂ := by
  subst hA; subst hB
  have hweq : w₁ = w₂ := funext fun i => by
    have h := hw i i rfl
    cases h1 : w₁ i with
    | inl j1 =>
      cases h2 : w₂ i with
      | inl j2 => rw [h1, h2] at h; exact congrArg Sum.inl (Fin.ext (Prod.mk.inj h).2)
      | inr o2 => rw [h1, h2] at h; cases h
    | inr o1 =>
      cases h2 : w₂ i with
      | inl j2 => rw [h1, h2] at h; cases h
      | inr o2 => rw [h1, h2] at h; exact congrArg Sum.inr (Fin.ext (Prod.mk.inj h).2)
  subst hweq; rfl

lemma shareParCircuit_congr_eq {A₁ A₂ B₁ B₂ : BoolCircuit}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    {h1 : A₁.numInputs = B₁.numInputs} {h2 : A₂.numInputs = B₂.numInputs} :
    shareParCircuit A₁ B₁ h1 = shareParCircuit A₂ B₂ h2 := by
  subst hA; subst hB; rfl

lemma scOf_eval {ni no : ℕ} (c : BoolCircuit) (hi : c.numInputs = ni) (ho : c.numOutputs = no)
    (x : Fin (scOf c hi ho).c.numInputs → Bool) (o : Fin (scOf c hi ho).c.numOutputs) :
    (scOf c hi ho).c.eval x o = c.eval x o := rfl

lemma scCastOut_eval {ni no no' : ℕ} (ho : no = no') (a : SC ni no)
    (x : Fin (scCastOut ho a).c.numInputs → Bool) (o : Fin (scCastOut ho a).c.numOutputs) :
    (scCastOut ho a).c.eval x o = a.c.eval x o := rfl

lemma scWire_eval {ni no : ℕ} (w : Fin no → Fin ni)
    (x : Fin (scWire ni no w).c.numInputs → Bool) (o : Fin (scWire ni no w).c.numOutputs) :
    (scWire ni no w).c.eval x o = x (w ⟨o.1, Nat.lt_of_lt_of_eq o.2 wirePermCircuit_numOutputs_eq⟩) := by
  exact wirePermCircuit_eval ni no w x o

lemma scConst_eval {ni no : ℕ} (v : Fin no → Bool)
    (x : Fin (scConst ni no v).c.numInputs → Bool) (o : Fin (scConst ni no v).c.numOutputs) :
    (scConst ni no v).c.eval x o = v ⟨o.1, Nat.lt_of_lt_of_eq o.2 constCircuit_numOutputs_eq⟩ := by
  exact constCircuit_eval ni no v x o

lemma bitsToNat_cast {a b : ℕ} (h : a = b) (v : Fin a → Bool) :
    bitsToNat v = bitsToNat (fun i : Fin b => v ⟨i.1, h ▸ i.2⟩) := by
  subst h; rfl


lemma bitsToNat_encode {b : ℕ} (x : ℕ) (hx : x < 2 ^ b) :
    bitsToNat (fun i : Fin b => decide ((x / 2 ^ i.1) % 2 = 1)) = x := by
  induction b generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [bitsToNat]
  | succ b ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ']
    have hx2 : x / 2 < 2 ^ b := by rw [pow_succ'] at hx; omega
    have ih' := ih (x / 2) hx2
    unfold bitsToNat at ih'
    have htail : (∑ i : Fin b, if decide ((x / (2 * 2 ^ i.1)) % 2 = 1) = true then 2 * 2 ^ i.1 else 0) =
        2 * (x / 2) := by
      rw [← ih', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.div_div_eq_div_mul]
      split_ifs <;> simp
    rw [htail]
    have hmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
    rcases hmod with hm | hm <;> simp [hm] <;> omega

lemma bitsToNat_bit {b : ℕ} (v : Fin b → Bool) (i : Fin b) :
    ((bitsToNat v / 2 ^ i.1) % 2 = 1) ↔ v i = true := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    have hsplit : bitsToNat v =
        (if v 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin b => v j.succ) := by
      unfold bitsToNat
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, pow_zero, Nat.div_one]
      cases v 0 <;> simp [Nat.add_mod]
    | succ j =>
      simp only [Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul]
      have hdiv2 : ((if v 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin b => v k.succ)) / 2 =
          bitsToNat (fun k : Fin b => v k.succ) := by
        cases v 0 <;> simp <;> omega
      rw [hdiv2]
      exact ih (fun k : Fin b => v k.succ) j

lemma bitsToNat_eq_iff {b : ℕ} (u v : Fin b → Bool) :
    bitsToNat u = bitsToNat v ↔ u = v := by
  constructor
  · intro h
    funext i
    rw [Bool.eq_iff_iff, ← bitsToNat_bit u i, ← bitsToNat_bit v i, h]
  · intro h; subst h; rfl

lemma bitsToNat_ext_zero {b : ℕ} (v : Fin b → Bool) :
    bitsToNat (fun i : Fin (b + 1) => if h : i.1 < b then v ⟨i.1, h⟩ else false) = bitsToNat v := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Bool.false_eq_true,
    ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

/-! ### Named `IsLogspaceComputableFn` and `SC` Combinators -/

lemma ls_const {k : ℕ} (c : ℕ) : IsLogspaceComputableFn k (fun _ _ => c) :=
  isLogspaceComputableFn_closure.1 k c

lemma ls_proj {k : ℕ} (i : Fin k) : IsLogspaceComputableFn k (fun _ a => a i) :=
  isLogspaceComputableFn_closure.2.1 k i

lemma ls_n {k : ℕ} : IsLogspaceComputableFn k (fun n _ => n) :=
  isLogspaceComputableFn_closure.2.2.1 k

lemma ls_add {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => f n a + g n a) :=
  isLogspaceComputableFn_closure.2.2.2.1 k f g hf hg

lemma ls_sub {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => f n a - g n a) :=
  isLogspaceComputableFn_closure.2.2.2.2.1 k f g hf hg

lemma ls_mul {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => f n a * g n a) :=
  isLogspaceComputableFn_closure.2.2.2.2.2.1 k f g hf hg

lemma ls_div {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => f n a / g n a) := by
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (isLogspaceComputableFn_closure.2.2.2.2.2.2.1 k f g hf hg)
  by_cases h : g n a = 0 <;> simp [h]

lemma ls_mod {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => f n a % g n a) := by
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.2.1 k g
      (fun n a => if g n a = 0 then 0 else f n a % g n a) f hg
      (isLogspaceComputableFn_closure.2.2.2.2.2.2.2.1 k f g hf hg) hf)
  by_cases h : g n a = 0 <;> simp [h]

lemma ls_log2 {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n a => Nat.log 2 (f n a)) :=
  isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.1 k f hf

lemma ls_ite0 {k : ℕ} {cond f g : ℕ → (Fin k → ℕ) → ℕ}
    (hc : IsLogspaceComputableFn k cond) (hf : IsLogspaceComputableFn k f)
    (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => if cond n a = 0 then g n a else f n a) :=
  isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.2.1 k cond f g hc hf hg

lemma ls_max {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => max (f n a) (g n a)) := by
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (isLogspaceComputableFn_ifLe f g g f hf hg hg hf)
  by_cases h : f n a ≤ g n a
  · simp [h, max_eq_right h]
  · simp [h, max_eq_left (Nat.le_of_not_le h)]

lemma scCastOut_size {ni no no' : ℕ} (ho : no = no') (a : SC ni no) :
    (scCastOut ho a).c.size = a.c.size := rfl

lemma scCastOut_depth {ni no no' : ℕ} (ho : no = no') (a : SC ni no) :
    (scCastOut ho a).c.circuitDepth = a.c.circuitDepth := rfl

lemma scWire_size (ni no : ℕ) (w : Fin no → Fin ni) :
    (scWire ni no w).c.size = no := rfl

lemma scWire_depth (ni no : ℕ) (w : Fin no → Fin ni) :
    (scWire ni no w).c.circuitDepth = 0 := wirePermCircuit_circuitDepth ni no w

lemma scConst_size (ni no : ℕ) (v : Fin no → Bool) :
    (scConst ni no v).c.size = no := rfl

lemma scConst_depth (ni no : ℕ) (v : Fin no → Bool) :
    (scConst ni no v).c.circuitDepth = 0 := constCircuit_circuitDepth ni no v

lemma scShare_size {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂) :
    (scShare a b).c.size = a.c.size + b.c.size := rfl

lemma scShare_depth {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂) :
    (scShare a b).c.circuitDepth ≤ max a.c.circuitDepth b.c.circuitDepth :=
  shareParCircuit_circuitDepth a.c b.c (a.hIn.trans b.hIn.symm)

lemma scPipe_size {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂) (w : Fin ni₂ → Fin no₁) :
    (scPipe a b w).c.size = a.c.size + b.c.size := rfl

lemma scPipe_depth {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂) (w : Fin ni₂ → Fin no₁) :
    (scPipe a b w).c.circuitDepth ≤ a.c.circuitDepth + 1 + b.c.circuitDepth :=
  composeCircuit_circuitDepth_le a.c b.c _

lemma scPipeDirect_size {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂) :
    (scPipeDirect a b).c.size = a.c.size + b.c.size := rfl

lemma scPipeDirect_depth {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂) :
    (scPipeDirect a b).c.circuitDepth ≤ a.c.circuitDepth + 1 + b.c.circuitDepth :=
  composeCircuit_circuitDepth_le a.c b.c _

lemma scArray_size_le (ni ho k : ℕ) (f : Fin k → SC ni ho) (B : ℕ)
    (hB : ∀ i, (f i).c.size ≤ B) :
    (scArray ni ho k f).c.size ≤ k * (B + 1) :=
  shareParArrayCircuit_size_le ni ho k (fun i => (f i).c) (fun i => (f i).hIn) (fun i => (f i).hOut) B hB

lemma scArray_depth_le (ni ho k : ℕ) (f : Fin k → SC ni ho) (D : ℕ)
    (hD : ∀ i, (f i).c.circuitDepth ≤ D) :
    (scArray ni ho k f).c.circuitDepth ≤ D :=
  shareParArrayCircuit_circuitDepth_le ni ho k (fun i => (f i).c) (fun i => (f i).hIn) (fun i => (f i).hOut) D hD

lemma scShare_eval {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin (scShare a b).c.numInputs → Bool) (o : Fin (scShare a b).c.numOutputs) :
    (scShare a b).c.eval x o =
      if ho : o.1 < no₁ then
        a.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 a.hIn) (scShare a b).hIn.symm⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq ho a.hOut.symm⟩
      else
        b.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 b.hIn) (scShare a b).hIn.symm⟩)
          ⟨o.1 - no₁, by
            have hlt : o.1 < no₁ + no₂ := Nat.lt_of_lt_of_eq o.2 (scShare a b).hOut
            rw [b.hOut]; omega⟩ := by
  dsimp only [scShare] at x o ⊢
  rw [shareParCircuit_eval]
  by_cases ho : o.1 < a.c.numOutputs
  · have ho' : o.1 < no₁ := Nat.lt_of_lt_of_eq ho a.hOut
    rw [dif_pos ho, dif_pos ho']
    rfl
  · have ho' : ¬ o.1 < no₁ := fun h => ho (Nat.lt_of_lt_of_eq h a.hOut.symm)
    rw [dif_neg ho, dif_neg ho']
    refine boolCircuit_eval_congr rfl _ _ (fun i h1 h2 => rfl) _ _ ?_
    simp [a.hOut]

lemma scPipe_eval {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂) (w : Fin ni₂ → Fin no₁)
    (x : Fin (scPipe a b w).c.numInputs → Bool) (o : Fin (scPipe a b w).c.numOutputs) :
    (scPipe a b w).c.eval x o =
      b.c.eval (fun i =>
        let j := w ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩
        a.c.eval x ⟨j.1, Nat.lt_of_lt_of_eq j.2 a.hOut.symm⟩) o :=
  composeCircuit_eval a.c b.c
    (fun i => Sum.inr ⟨(w ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩).1,
      Nat.lt_of_lt_of_eq (w ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩).2 a.hOut.symm⟩) x o

lemma scPipeDirect_eval {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin (scPipeDirect a b).c.numInputs → Bool) (o : Fin (scPipeDirect a b).c.numOutputs) :
    (scPipeDirect a b).c.eval x o =
      b.c.eval (fun i => a.c.eval x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 b.hIn) a.hOut.symm⟩) o :=
  scPipe_eval a b id x o

lemma scArray_eval (ni ho k : ℕ) (f : Fin k → SC ni ho)
    (x : Fin (scArray ni ho k f).c.numInputs → Bool) (o : Fin (scArray ni ho k f).c.numOutputs) :
    (scArray ni ho k f).c.eval x o =
      let idx : Fin k := ⟨o.1 / ho, by
        have hlt : o.1 < k * ho := Nat.lt_of_lt_of_eq o.2 (scArray ni ho k f).hOut
        exact div_lt_of_lt_mul_left hlt⟩
      (f idx).c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (f idx).hIn) (scArray ni ho k f).hIn.symm⟩)
        ⟨o.1 % ho, by
          have hlt : o.1 < k * ho := Nat.lt_of_lt_of_eq o.2 (scArray ni ho k f).hOut
          have hho_pos : 0 < ho := by
            by_contra h0; push Not at h0
            have h0' : ho = 0 := by omega
            subst h0'; simp at hlt
          rw [(f idx).hOut]; exact Nat.mod_lt _ hho_pos⟩ := by
  dsimp only [scArray] at x o ⊢
  rw [shareParArrayCircuit_eval]

lemma scShare_hasParamDirectGen {k : ℕ} {ni no₁ no₂ : ℕ → (Fin k → ℕ) → ℕ}
    (a : ∀ n p, SC (ni n p) (no₁ n p)) (b : ∀ n p, SC (ni n p) (no₂ n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c))
    (hb : HasParamDirectCircuitGen k (fun n p => (b n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scShare (a n p) (b n p)).c) :=
  shareParCircuit_preserve_paramDirectGen _ _ (fun n p => (a n p).hIn.trans (b n p).hIn.symm) ha hb

lemma scPipe_hasParamDirectGen {k : ℕ} {ni no₁ ni₂ no₂ : ℕ → (Fin k → ℕ) → ℕ}
    (a : ∀ n p, SC (ni n p) (no₁ n p)) (b : ∀ n p, SC (ni₂ n p) (no₂ n p))
    (w : ∀ n p, Fin (ni₂ n p) → Fin (no₁ n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c))
    (hb : HasParamDirectCircuitGen k (fun n p => (b n p).c))
    (hw : IsLogspaceComputableFn (k + 1) (fun n x =>
      let p : Fin k → ℕ := fun i => x i.castSucc
      let idx := x (Fin.last k)
      if h : idx < ni₂ n p then (w n p ⟨idx, h⟩).1 else 0)) :
    HasParamDirectCircuitGen k (fun n p => (scPipe (a n p) (b n p) (w n p)).c) := by
  have hb_in_w := isLogspaceComputableFn_weakenLast hb.numInputs_comp
  have hidx_w : IsLogspaceComputableFn (k + 1) (fun _ x => x (Fin.last k)) := ls_proj (Fin.last k)
  dsimp only [scPipe]
  refine composeCircuit_preserve_paramDirectGen _ _ _ ha hb ?_ ?_
  · refine isLogspaceComputableFn_congr (fun n x => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hidx_w hb_in_w (ls_const 1) (ls_const 0))
    dsimp only; split_ifs <;> rfl
  · refine isLogspaceComputableFn_congr (fun n x => ?_) hw
    dsimp only
    by_cases h : x (Fin.last k) < (b n fun i => x i.castSucc).c.numInputs
    · have h' : x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := (b n _).hIn ▸ h
      rw [dif_pos h, dif_pos h']
    · have h' : ¬ x (Fin.last k) < ni₂ n (fun i => x i.castSucc) := fun hh => h ((b n _).hIn.symm ▸ hh)
      rw [dif_neg h, dif_neg h']

lemma scPipeDirect_hasParamDirectGen {k : ℕ} {ni no₁ no₂ : ℕ → (Fin k → ℕ) → ℕ}
    (a : ∀ n p, SC (ni n p) (no₁ n p)) (b : ∀ n p, SC (no₁ n p) (no₂ n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c))
    (hb : HasParamDirectCircuitGen k (fun n p => (b n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scPipeDirect (a n p) (b n p)).c) := by
  refine scPipe_hasParamDirectGen a b (fun _ _ => id) ha hb ?_
  have hb_in_w : IsLogspaceComputableFn (k + 1) (fun n x => no₁ n fun i => x i.castSucc) :=
    isLogspaceComputableFn_congr (fun n x => (b n _).hIn.symm)
      (isLogspaceComputableFn_weakenLast hb.numInputs_comp)
  have hidx_w : IsLogspaceComputableFn (k + 1) (fun _ x => x (Fin.last k)) := ls_proj (Fin.last k)
  refine isLogspaceComputableFn_congr (fun n x => ?_)
    (isLogspaceComputableFn_ifLt _ _ _ _ hidx_w hb_in_w hidx_w (ls_const 0))
  dsimp only; split_ifs <;> rfl

lemma scArray_hasParamDirectGen {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (f : ∀ n p, Fin (cnt n p) → SC (ni n p) (ho n p))
    (C : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit)
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hC : HasParamDirectCircuitGen (k + 1) C)
    (hC_eq : ∀ n p (i : Fin (cnt n p)), C n (Fin.snoc p i.1) = (f n p i).c) :
    HasParamDirectCircuitGen k (fun n p => (scArray (ni n p) (ho n p) (cnt n p) (f n p)).c) := by
  refine hasParamDirectCircuitGen_congr (fun n p => ?_)
    (shareParArrayCircuit_preserve_paramDirectGen ni ho cnt C hni hho hcnt hC
      (fun n p i => by rw [hC_eq]; exact (f n p i).hIn)
      (fun n p i => by rw [hC_eq]; exact (f n p i).hOut))
  dsimp only [scArray]
  exact shareParArrayCircuit_congr (ni n p) (ho n p) (cnt n p)
    (fun i => C n (Fin.snoc p i.1)) (fun i => (f n p i).c)
    _ _ (fun i => (f n p i).hIn) (fun i => (f n p i).hOut) (fun i => hC_eq n p i)

end Section5CircuitHelpers

end RealCorankOneMonoids

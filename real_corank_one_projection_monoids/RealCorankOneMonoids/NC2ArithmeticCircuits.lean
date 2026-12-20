module

public import RealCorankOneMonoids.NC2Base

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section NC2ArithmeticMatrixAndGraphPrimitives

/-! ### Elementary `NC²` Arithmetic Primitives (Proved From Scratch) -/

/-- Two's-complement bitvector interpretation of `Fin b → Bool` as `ℤ`. -/
def bitsToInt {b : ℕ} (v : Fin b → Bool) : ℤ :=
  if hb : b = 0 then 0
  else
    let unsigned := ∑ i : Fin b, if v i then (2 ^ i.1 : ℤ) else 0
    if v ⟨b - 1, Nat.sub_lt (Nat.pos_of_ne_zero hb) Nat.zero_lt_one⟩ then
      unsigned - (2 ^ b : ℤ)
    else unsigned

/-- Unsigned bitvector interpretation of `Fin b → Bool` as `ℕ`. -/
def bitsToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if v i then 2 ^ i.1 else 0

/-- Bitwise XOR circuit (`2 * b → b`, depth `3`). -/
def xorBitsCircuit (b : ℕ) : BoolCircuit :=
  let s1 := shareParCircuit (bitwiseOpCircuit b false) (bitwiseOpCircuit b true)
    ((bitwiseOpCircuit_numInputs b false).trans (bitwiseOpCircuit_numInputs b true).symm)
  let s2 := composeCircuit s1 (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by
        rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
      dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact hi⟩)
  composeCircuit s2 (bitwiseOpCircuit b true)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
      dsimp only [s2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs,
        wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs, ← two_mul]
      exact hi⟩)

@[simp] lemma xorBitsCircuit_numInputs (b : ℕ) : (xorBitsCircuit b).numInputs = 2 * b := rfl
@[simp] lemma xorBitsCircuit_numOutputs (b : ℕ) : (xorBitsCircuit b).numOutputs = b := rfl

/-- Bitwise 2-to-1 multiplexer (`1 + 2 * b → b`: if `sel` then `a` else `c`). -/
def muxCircuit (b : ℕ) : BoolCircuit :=
  let selNot := composeCircuit (wirePermCircuit (1 + 2 * b) 1 (fun _ => ⟨0, by omega⟩))
    (bitwiseNotCircuit 1)
    (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2
      ((bitwiseNotCircuit_numInputs 1).trans (wirePermCircuit_numOutputs (1 + 2 * b) 1 _).symm)⟩)
  let andA := composeCircuit selNot (bitwiseOpCircuit b true) (fun i =>
    if hi : i.1 < b then
      Sum.inl ⟨0, by dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩
    else Sum.inl ⟨1 + (i.1 - b), by
      have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
      dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩)
  let andC := composeCircuit selNot (bitwiseOpCircuit b true) (fun i =>
    if hi : i.1 < b then
      Sum.inr ⟨0, by dsimp only [selNot]; rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]; exact Nat.zero_lt_one⟩
    else Sum.inl ⟨1 + b + (i.1 - b), by
      have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
      dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩)
  let both := shareParCircuit andA andC
    ((composeCircuit_numInputs selNot (bitwiseOpCircuit b true) _).trans
      (composeCircuit_numInputs selNot (bitwiseOpCircuit b true) _).symm)
  composeCircuit both (bitwiseOpCircuit b false) (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by rw [bitwiseOpCircuit_numInputs, two_mul])
      dsimp only [both, andA, andC]
      rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, composeCircuit_numOutputs,
        bitwiseOpCircuit_numOutputs]
      exact hi⟩)

@[simp] lemma muxCircuit_numInputs (b : ℕ) : (muxCircuit b).numInputs = 1 + 2 * b := by
  dsimp only [muxCircuit]
  rw [composeCircuit_numInputs, shareParCircuit_numInputs, composeCircuit_numInputs,
    composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma muxCircuit_numOutputs (b : ℕ) : (muxCircuit b).numOutputs = b := rfl

/-- Zero test (`b → 1`, true iff all bits are false). -/
def isZeroCircuit (b : ℕ) : BoolCircuit :=
  composeCircuit (balancedBoolTreeCircuit b true) (bitwiseNotCircuit 1)
    (fun i => Sum.inr ⟨i.1, by
      rw [balancedBoolTreeCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩)

@[simp] lemma isZeroCircuit_numInputs (b : ℕ) : (isZeroCircuit b).numInputs = b := by
  dsimp only [isZeroCircuit]; rw [composeCircuit_numInputs, balancedBoolTreeCircuit_numInputs]
@[simp] lemma isZeroCircuit_numOutputs (b : ℕ) : (isZeroCircuit b).numOutputs = 1 := rfl

/-- Bitvector equality test (`2 * b → 1`, true iff both `b`-bit vectors are equal). -/
def eqBitsCircuit (b : ℕ) : BoolCircuit :=
  composeCircuit (xorBitsCircuit b) (isZeroCircuit b)
    (fun i => Sum.inr ⟨i.1, by
      rw [xorBitsCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs b)⟩)

@[simp] lemma eqBitsCircuit_numInputs (b : ℕ) : (eqBitsCircuit b).numInputs = 2 * b := by
  dsimp only [eqBitsCircuit]; rw [composeCircuit_numInputs, xorBitsCircuit_numInputs]
@[simp] lemma eqBitsCircuit_numOutputs (b : ℕ) : (eqBitsCircuit b).numOutputs = 1 := rfl

/-- Carry-lookahead adder on two `b`-bit inputs (`2 * b → b + 1`: `b` sum bits + `1` carry-out bit),
depth `O(log b)`, size `O(b^3)`. -/
def claAddCircuit (b : ℕ) : BoolCircuit :=
  let gpXor := shareParCircuit
    (shareParCircuit (bitwiseOpCircuit b true) (bitwiseOpCircuit b false)
      ((bitwiseOpCircuit_numInputs b true).trans (bitwiseOpCircuit_numInputs b false).symm))
    (xorBitsCircuit b)
    (by rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs])
  let carryBitCircuit (i : Fin (b + 1)) : BoolCircuit :=
    if hi0 : i.1 = 0 then constCircuit (3 * b) 1 (fun _ => false)
    else
      let termCircuit (j : Fin i.1) : BoolCircuit :=
        composeCircuit (wirePermCircuit (3 * b) (i.1 - j.1) (fun t =>
          if t.1 = 0 then ⟨j.1, by omega⟩
          else ⟨b + j.1 + t.1, by omega⟩))
          (balancedBoolTreeCircuit (i.1 - j.1) false)
          (fun t => Sum.inr ⟨t.1, by
            rw [wirePermCircuit_numOutputs]
            exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩)
      let allTerms := shareParArrayCircuit (3 * b) 1 i.1 termCircuit
        (fun j => by dsimp only [termCircuit]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
        (fun j => by dsimp only [termCircuit]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
      composeCircuit allTerms (balancedBoolTreeCircuit i.1 true)
        (fun t => Sum.inr ⟨t.1, by
          have ht : t.1 < i.1 := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs i.1 true)
          dsimp only [allTerms]; rw [shareParArrayCircuit_numOutputs, mul_one]; exact ht⟩)
  let carries := shareParArrayCircuit (3 * b) 1 (b + 1) carryBitCircuit
    (fun i => by
      dsimp only [carryBitCircuit]
      split_ifs
      · rfl
      · rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
    (fun i => by
      dsimp only [carryBitCircuit]
      split_ifs
      · rfl
      · rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
  let hcarries_in : carries.numInputs = 3 * b := shareParArrayCircuit_numInputs _ _ _ _ _ _
  let hcarries_out : carries.numOutputs = (b + 1) * 1 := shareParArrayCircuit_numOutputs _ _ _ _ _ _
  let carriesAndXor := shareParCircuit
    (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)) carries
    ((wirePermCircuit_numInputs _ _ _).trans hcarries_in.symm)
  let stage2 := composeCircuit gpXor carriesAndXor (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [carriesAndXor]; rw [shareParCircuit_numInputs, wirePermCircuit_numInputs])
      dsimp only [gpXor]
      rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs,
        bitwiseOpCircuit_numOutputs, xorBitsCircuit_numOutputs]
      omega⟩)
  let hstage2_out : stage2.numOutputs = b + (b + 1) * 1 := by
    dsimp only [stage2, carriesAndXor]
    rw [composeCircuit_numOutputs, shareParCircuit_numOutputs, wirePermCircuit_numOutputs, hcarries_out]
  let finalXor := parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)
  let hfinalXor_in : finalXor.numInputs = 2 * b + 1 := by
    dsimp only [finalXor]; rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs]
  composeCircuit stage2 finalXor (fun i =>
    have hi2 : i.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq i.2 hfinalXor_in
    if hi : i.1 < b then Sum.inr ⟨i.1, by rw [hstage2_out]; omega⟩
    else if hi3 : i.1 < 2 * b then Sum.inr ⟨b + (i.1 - b), by rw [hstage2_out]; omega⟩
    else Sum.inr ⟨2 * b, by rw [hstage2_out]; omega⟩)

@[simp] lemma claAddCircuit_numInputs (b : ℕ) : (claAddCircuit b).numInputs = 2 * b := by
  dsimp only [claAddCircuit]
  rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs,
    shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]
@[simp] lemma claAddCircuit_numOutputs (b : ℕ) : (claAddCircuit b).numOutputs = b + 1 := by
  dsimp only [claAddCircuit]
  rw [composeCircuit_numOutputs, parCircuit_numOutputs, xorBitsCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Two's-complement negation (`!x + 1`, `b → b`). -/
def negTwosCircuit (b : ℕ) : BoolCircuit :=
  let prep := parCircuit (bitwiseNotCircuit b) (constCircuit 0 b (fun i => decide (i.1 = 0)))
  let add := composeCircuit prep (claAddCircuit b) (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)
      dsimp only [prep]; rw [parCircuit_numOutputs, bitwiseNotCircuit_numOutputs, constCircuit_numOutputs]
      omega⟩)
  let dropIn := composeCircuit (wirePermCircuit b (b + 0) (fun i => ⟨i.1, by omega⟩)) add
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + 0 := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [add, prep]; rw [composeCircuit_numInputs, parCircuit_numInputs,
          bitwiseNotCircuit_numInputs, constCircuit_numInputs])
      rw [wirePermCircuit_numOutputs]; exact hi⟩)
  composeCircuit dropIn (wirePermCircuit (b + 1) b (fun i => ⟨i.1, by omega⟩))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [dropIn, add]; rw [composeCircuit_numOutputs, composeCircuit_numOutputs, claAddCircuit_numOutputs]
      exact hi⟩)

@[simp] lemma negTwosCircuit_numInputs (b : ℕ) : (negTwosCircuit b).numInputs = b := by
  dsimp only [negTwosCircuit]; rw [composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma negTwosCircuit_numOutputs (b : ℕ) : (negTwosCircuit b).numOutputs = b := by
  dsimp only [negTwosCircuit]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Two's-complement subtraction (`a - b = a + (-b)`, `2 * b → b`). -/
def subTwosCircuit (b : ℕ) : BoolCircuit :=
  let prep := parCircuit (wirePermCircuit b b id) (negTwosCircuit b)
  let add := composeCircuit prep (claAddCircuit b) (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)
      dsimp only [prep]; rw [parCircuit_numOutputs, wirePermCircuit_numOutputs, negTwosCircuit_numOutputs]
      omega⟩)
  composeCircuit add (wirePermCircuit (b + 1) b (fun i => ⟨i.1, by omega⟩))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [add]; rw [composeCircuit_numOutputs, claAddCircuit_numOutputs]; exact hi⟩)

@[simp] lemma subTwosCircuit_numInputs (b : ℕ) : (subTwosCircuit b).numInputs = 2 * b := by
  dsimp only [subTwosCircuit]; rw [composeCircuit_numInputs, composeCircuit_numInputs]
  rw [parCircuit_numInputs, wirePermCircuit_numInputs, negTwosCircuit_numInputs, two_mul]
@[simp] lemma subTwosCircuit_numOutputs (b : ℕ) : (subTwosCircuit b).numOutputs = b := by
  dsimp only [subTwosCircuit]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Two's-complement absolute value (`b → b`). -/
def absTwosCircuit (b : ℕ) : BoolCircuit :=
  if hb : b = 0 then constCircuit 0 0 Fin.elim0
  else
    let negX := negTwosCircuit b
    composeCircuit negX (muxCircuit b) fun i =>
      if i.1 = 0 then
        Sum.inl ⟨b - 1, Nat.lt_of_lt_of_eq (Nat.sub_lt (Nat.pos_of_ne_zero hb) Nat.zero_lt_one)
          (negTwosCircuit_numInputs b).symm⟩
      else if hi : i.1 - 1 < b then
        Sum.inr ⟨i.1 - 1, Nat.lt_of_lt_of_eq hi (negTwosCircuit_numOutputs b).symm⟩
      else Sum.inl ⟨i.1 - 1 - b, by
        have hi2 : i.1 < 1 + 2 * b := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b)
        exact Nat.lt_of_lt_of_eq (by omega) (negTwosCircuit_numInputs b).symm⟩

@[simp] lemma absTwosCircuit_numInputs (b : ℕ) : (absTwosCircuit b).numInputs = b := by
  by_cases hb : b = 0
  · subst hb; simp [absTwosCircuit]
  · dsimp only [absTwosCircuit]; rw [dif_neg hb, composeCircuit_numInputs, negTwosCircuit_numInputs]
@[simp] lemma absTwosCircuit_numOutputs (b : ℕ) : (absTwosCircuit b).numOutputs = b := by
  by_cases hb : b = 0
  · subst hb; simp [absTwosCircuit]
  · dsimp only [absTwosCircuit]; rw [dif_neg hb, composeCircuit_numOutputs, muxCircuit_numOutputs]

/-- Two's-complement signed `<` comparison (`2 * b → 1`, sign-extending to `b + 1` bits first). -/
def ltTwosCircuit (b : ℕ) : BoolCircuit :=
  if hb : b = 0 then constCircuit 0 1 (fun _ => false)
  else
    let sext := wirePermCircuit (2 * b) (2 * (b + 1)) fun i =>
      if hi : i.1 < b then ⟨i.1, by omega⟩
      else if i.1 = b then ⟨b - 1, by omega⟩
      else if hi2 : i.1 - (b + 1) < b then ⟨b + (i.1 - (b + 1)), by omega⟩
      else ⟨b + (b - 1), by omega⟩
    let diff := composeCircuit sext (subTwosCircuit (b + 1))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * (b + 1) := Nat.lt_of_lt_of_eq i.2 (subTwosCircuit_numInputs (b + 1))
        dsimp only [sext]; rw [wirePermCircuit_numOutputs]; exact hi⟩)
    composeCircuit diff (wirePermCircuit (b + 1) 1 (fun _ => ⟨b, by omega⟩))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [diff]; rw [composeCircuit_numOutputs, subTwosCircuit_numOutputs]; exact hi⟩)

@[simp] lemma ltTwosCircuit_numInputs (b : ℕ) : (ltTwosCircuit b).numInputs = 2 * b := by
  by_cases hb : b = 0
  · subst hb; simp [ltTwosCircuit]
  · dsimp only [ltTwosCircuit]; rw [dif_neg hb, composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma ltTwosCircuit_numOutputs (b : ℕ) : (ltTwosCircuit b).numOutputs = 1 := by
  by_cases hb : b = 0
  · simp [ltTwosCircuit, hb]
  · dsimp only [ltTwosCircuit]; rw [dif_neg hb, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Carry-Save Adder (`3 * b → 2 * b`): reduces 3 `b`-bit summands `(x, y, z)` to `(sum, carry)`
in constant depth. -/
def csaCircuit (b : ℕ) : BoolCircuit :=
  let xorXY := composeCircuit (wirePermCircuit (3 * b) (2 * b) (fun i => ⟨i.1, by omega⟩))
    (xorBitsCircuit b)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b)⟩)
  let hxorXY_in : xorXY.numInputs = 3 * b :=
    (composeCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _)
  let hxorXY_out : xorXY.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (xorBitsCircuit_numOutputs b)
  let sumOut := composeCircuit xorXY (xorBitsCircuit b) fun i =>
    if hi : i.1 < b then Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq hi hxorXY_out.symm⟩
    else Sum.inl ⟨2 * b + (i.1 - b), by
      have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b)
      rw [hxorXY_in]; omega⟩
  let hsumOut_in : sumOut.numInputs = 3 * b := (composeCircuit_numInputs _ _ _).trans hxorXY_in
  let andXY := composeCircuit (wirePermCircuit (3 * b) (2 * b) (fun i => ⟨i.1, by omega⟩))
    (bitwiseOpCircuit b true)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩)
  let andXZ := composeCircuit (wirePermCircuit (3 * b) (2 * b) (fun i =>
    if hi : i.1 < b then ⟨i.1, by omega⟩ else ⟨2 * b + (i.1 - b), by omega⟩))
    (bitwiseOpCircuit b true)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩)
  let andYZ := composeCircuit (wirePermCircuit (3 * b) (2 * b) (fun i =>
    ⟨b + i.1, by have hi2 : i.1 < 2 * b := i.2; omega⟩))
    (bitwiseOpCircuit b true)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩)
  let handXY_in : andXY.numInputs = 3 * b :=
    (composeCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _)
  let handXZ_in : andXZ.numInputs = 3 * b :=
    (composeCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _)
  let handYZ_in : andYZ.numInputs = 3 * b :=
    (composeCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _)
  let handXY_out : andXY.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (bitwiseOpCircuit_numOutputs b true)
  let handXZ_out : andXZ.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (bitwiseOpCircuit_numOutputs b true)
  let handYZ_out : andYZ.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (bitwiseOpCircuit_numOutputs b true)
  let hand_in : andXY.numInputs = andXZ.numInputs := handXY_in.trans handXZ_in.symm
  let or1Pair := shareParCircuit andXY andXZ hand_in
  let hor1Pair_in : or1Pair.numInputs = 3 * b := (shareParCircuit_numInputs _ _ _).trans handXY_in
  let hor1Pair_out : or1Pair.numOutputs = 2 * b := by
    rw [shareParCircuit_numOutputs, handXY_out, handXZ_out, ← two_mul]
  let or1 := composeCircuit or1Pair (bitwiseOpCircuit b false)
    (fun i => Sum.inr ⟨i.1,
      Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b false)) hor1Pair_out.symm⟩)
  let hor1_in1 : or1.numInputs = 3 * b := (composeCircuit_numInputs _ _ _).trans hor1Pair_in
  let hor1_out : or1.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (bitwiseOpCircuit_numOutputs b false)
  let hor1_in : or1.numInputs = andYZ.numInputs := hor1_in1.trans handYZ_in.symm
  let carryPair := shareParCircuit or1 andYZ hor1_in
  let hcarryPair_in : carryPair.numInputs = 3 * b := (shareParCircuit_numInputs _ _ _).trans hor1_in1
  let hcarryPair_out : carryPair.numOutputs = 2 * b := by
    rw [shareParCircuit_numOutputs, hor1_out, handYZ_out, ← two_mul]
  let carryRaw := composeCircuit carryPair (bitwiseOpCircuit b false)
    (fun i => Sum.inr ⟨i.1,
      Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b false)) hcarryPair_out.symm⟩)
  let hcarryRaw_in : carryRaw.numInputs = 3 * b := (composeCircuit_numInputs _ _ _).trans hcarryPair_in
  let hcarryRaw_out : carryRaw.numOutputs = b :=
    (composeCircuit_numOutputs _ _ _).trans (bitwiseOpCircuit_numOutputs b false)
  let zeroBit := constCircuit (3 * b) 1 (fun _ => false)
  let hzero_in : zeroBit.numInputs = carryRaw.numInputs :=
    (constCircuit_numInputs _ _ _).trans hcarryRaw_in.symm
  let zeroCarry := shareParCircuit zeroBit carryRaw hzero_in
  let hzeroCarry_in : zeroCarry.numInputs = 3 * b :=
    (shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _)
  let hzeroCarry_out : zeroCarry.numOutputs = 1 + b := by
    rw [shareParCircuit_numOutputs, constCircuit_numOutputs, hcarryRaw_out]
  let carryOut := if hb : b = 0 then constCircuit (3 * b) 0 Fin.elim0
    else composeCircuit zeroCarry
      (wirePermCircuit (1 + b) b (fun i => if hi0 : i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1, by omega⟩))
      (fun i => Sum.inr ⟨i.1,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)) hzeroCarry_out.symm⟩)
  let hcarryOut_in : carryOut.numInputs = 3 * b := by
    by_cases hb : b = 0
    · exact (congrArg BoolCircuit.numInputs (dif_pos hb)).trans (constCircuit_numInputs _ _ _)
    · exact (congrArg BoolCircuit.numInputs (dif_neg hb)).trans ((composeCircuit_numInputs _ _ _).trans hzeroCarry_in)
  let hsum_carry_in : sumOut.numInputs = carryOut.numInputs := hsumOut_in.trans hcarryOut_in.symm
  shareParCircuit sumOut carryOut hsum_carry_in

@[simp] lemma csaCircuit_numInputs (b : ℕ) : (csaCircuit b).numInputs = 3 * b := by
  dsimp only [csaCircuit]; rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma csaCircuit_numOutputs (b : ℕ) : (csaCircuit b).numOutputs = 2 * b := by
  by_cases hb : b = 0
  · subst hb; dsimp only [csaCircuit]; rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs, dif_pos rfl, constCircuit_numOutputs]
  · dsimp only [csaCircuit]; rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs, dif_neg hb, composeCircuit_numOutputs, wirePermCircuit_numOutputs, two_mul]

/-- `4 → 2` Carry-Save Compressor (`4 * b → 2 * b`, constant depth). -/
def fourToTwoCSACircuit (b : ℕ) : BoolCircuit :=
  let first := composeCircuit
    (wirePermCircuit (4 * b) (3 * b) (fun i => ⟨i.1, by omega⟩))
    (csaCircuit b) (fun i => Sum.inr ⟨i.1, by
      rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩)
  composeCircuit first (csaCircuit b) fun i =>
    if hi : i.1 < 2 * b then
      Sum.inr ⟨i.1, by dsimp only [first]; rw [composeCircuit_numOutputs, csaCircuit_numOutputs]; exact hi⟩
    else Sum.inl ⟨3 * b + (i.1 - 2 * b), by
      have hi2 : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)
      dsimp only [first]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩

@[simp] lemma fourToTwoCSACircuit_numInputs (b : ℕ) : (fourToTwoCSACircuit b).numInputs = 4 * b := by
  dsimp only [fourToTwoCSACircuit]; rw [composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma fourToTwoCSACircuit_numOutputs (b : ℕ) : (fourToTwoCSACircuit b).numOutputs = 2 * b := by
  dsimp only [fourToTwoCSACircuit]; rw [composeCircuit_numOutputs, csaCircuit_numOutputs]

/-- Iterated `m`-operand signed integer addition (`m * b → b + Nat.log 2 (m + 1) + 2`),
depth `O(log m + log b)` via `4 → 2` CSA tree + carry-lookahead adder. -/
def iterAddCircuit (m b : ℕ) : BoolCircuit :=
  let w := b + Nat.log 2 (m + 1) + 2
  if hm0 : m = 0 then constCircuit 0 w (fun _ => false)
  else if hb0 : b = 0 then constCircuit 0 w (fun _ => false)
  else
    let zeroBit := constCircuit (m * b) 1 (fun _ => false)
    let withZero := shareParCircuit (wirePermCircuit (m * b) (m * b) id) zeroBit
      (by rw [wirePermCircuit_numInputs, constCircuit_numInputs])
    let pairSignExt := composeCircuit withZero
      (wirePermCircuit (m * b + 1) (m * (2 * w)) fun i =>
        let k := i.1 / (2 * w)
        let loc := i.1 % (2 * w)
        have hk : k < m := div_lt_of_lt_mul_left i.2
        if hloc : loc < w then
          if hbit : loc < b then
            ⟨k * b + loc, Nat.lt_succ_of_lt (mul_add_lt_mul_left hk hbit)⟩
          else ⟨k * b + (b - 1),
            Nat.lt_succ_of_lt (mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one))⟩
        else ⟨m * b, by omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < m * b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [withZero]; rw [shareParCircuit_numOutputs, wirePermCircuit_numOutputs, constCircuit_numOutputs]
        exact hi⟩)
    let tree := binaryTreeCombineCircuit m (2 * w) (fourToTwoCSACircuit w)
      (by rw [fourToTwoCSACircuit_numInputs]; ring) (fourToTwoCSACircuit_numOutputs w) (fun _ => false)
    let red := composeCircuit pairSignExt tree
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < m * (2 * w) := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
        dsimp only [pairSignExt]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
    let sumFinal := composeCircuit red (claAddCircuit w)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)
        dsimp only [red, tree]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; exact hi⟩)
    composeCircuit sumFinal (wirePermCircuit (w + 1) w (fun i => ⟨i.1, by omega⟩))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < w + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [sumFinal]; rw [composeCircuit_numOutputs, claAddCircuit_numOutputs]; exact hi⟩)

@[simp] lemma iterAddCircuit_numInputs (m b : ℕ) : (iterAddCircuit m b).numInputs = m * b := by
  by_cases hm0 : m = 0
  · subst hm0; dsimp only [iterAddCircuit]; rw [dif_pos rfl, constCircuit_numInputs]; simp
  · by_cases hb0 : b = 0
    · subst hb0; dsimp only [iterAddCircuit]; rw [dif_neg hm0, dif_pos rfl, constCircuit_numInputs]; simp
    · dsimp only [iterAddCircuit]
      rw [dif_neg hm0, dif_neg hb0, composeCircuit_numInputs, composeCircuit_numInputs,
        composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, wirePermCircuit_numInputs]

@[simp] lemma iterAddCircuit_numOutputs (m b : ℕ) :
    (iterAddCircuit m b).numOutputs = b + Nat.log 2 (m + 1) + 2 := by
  by_cases hm0 : m = 0
  · dsimp only [iterAddCircuit]; rw [dif_pos hm0, constCircuit_numOutputs]
  · by_cases hb0 : b = 0
    · dsimp only [iterAddCircuit]; rw [dif_neg hm0, dif_pos hb0, constCircuit_numOutputs]
    · dsimp only [iterAddCircuit]
      rw [dif_neg hm0, dif_neg hb0, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Unsigned `b`-bit × `b`-bit multiplier via `b` shifted partial products + `iterAddCircuit b (2 * b)`
(`2 * b → 2 * b`). -/
def unsignedMulCircuit (b : ℕ) : BoolCircuit :=
  let wIn := 2 * b
  let wSum := 2 * b + Nat.log 2 (b + 1) + 2
  let maskedPartials := shareParArrayCircuit (2 * b) wIn b
    (fun k =>
      let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
        if i.1 < wIn then ⟨k.1, by omega⟩
        else
          let j := i.1 - wIn
          if _ : k.1 ≤ j ∧ j < k.1 + b then ⟨b + (j - k.1), by omega⟩
          else ⟨0, by omega⟩
      let anded := composeCircuit row (bitwiseOpCircuit wIn true)
        (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
      let zeroC := constCircuit (2 * b) 1 (fun _ => false)
      composeCircuit (shareParCircuit zeroC anded
          (by dsimp only [zeroC, anded, row]; rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
        (wirePermCircuit (1 + wIn) wIn fun j =>
          if _ : k.1 ≤ j.1 ∧ j.1 < k.1 + b then ⟨1 + j.1, by omega⟩ else ⟨0, by omega⟩)
        (fun j => Sum.inr ⟨j.1, by
          have hj : j.1 < 1 + wIn := Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)
          dsimp only [zeroC, anded]; rw [shareParCircuit_numOutputs, constCircuit_numOutputs,
            composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
          exact hj⟩))
    (fun _ => by rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
    (fun _ => by rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])
  let added := composeCircuit maskedPartials (iterAddCircuit b wIn)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b * wIn := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs b wIn)
      dsimp only [maskedPartials]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  composeCircuit added (wirePermCircuit wSum (2 * b) (fun i => ⟨i.1, by omega⟩))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < wSum := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [added]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]; exact hi⟩)

@[simp] lemma unsignedMulCircuit_numInputs (b : ℕ) : (unsignedMulCircuit b).numInputs = 2 * b := by
  dsimp only [unsignedMulCircuit]; rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParArrayCircuit_numInputs]
@[simp] lemma unsignedMulCircuit_numOutputs (b : ℕ) : (unsignedMulCircuit b).numOutputs = 2 * b := by
  dsimp only [unsignedMulCircuit]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Signed two's-complement `b`-bit × `b`-bit multiplier (`2 * b → 2 * b`, depth `O(log b)`). -/
def mulCircuit (b : ℕ) : BoolCircuit :=
  if hb : b = 0 then constCircuit 0 0 Fin.elim0
  else
    let absBoth := parCircuit (absTwosCircuit b) (absTwosCircuit b)
    let prodAbs := composeCircuit absBoth (unsignedMulCircuit b)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)
        dsimp only [absBoth]; rw [parCircuit_numOutputs, absTwosCircuit_numOutputs, ← two_mul]; exact hi⟩)
    let prodNeg := composeCircuit prodAbs (negTwosCircuit (2 * b))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * b))
        dsimp only [prodAbs]; rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; exact hi⟩)
    let signXor := composeCircuit (wirePermCircuit (2 * b) 2 fun i =>
        if i.1 = 0 then ⟨b - 1, by omega⟩
        else ⟨b + (b - 1), by omega⟩)
      (xorBitsCircuit 1)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 := Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1)
        rw [wirePermCircuit_numOutputs]; exact hi⟩)
    let prodPair := shareParCircuit prodNeg prodAbs
      (by dsimp only [prodNeg, prodAbs]; rw [composeCircuit_numInputs, composeCircuit_numInputs])
    let hsign_in : signXor.numInputs = prodPair.numInputs := by
      dsimp only [signXor, prodPair, prodNeg, prodAbs, absBoth]
      rw [composeCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
        composeCircuit_numInputs, composeCircuit_numInputs, parCircuit_numInputs,
        absTwosCircuit_numInputs, two_mul]
    let allProd := shareParCircuit signXor prodPair hsign_in
    composeCircuit allProd (muxCircuit (2 * b)) (fun i =>
      Sum.inr ⟨i.1, by
        have hi : i.1 < 1 + 2 * (2 * b) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))
        dsimp only [allProd, signXor, prodPair, prodNeg, prodAbs]
        rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs,
          shareParCircuit_numOutputs, composeCircuit_numOutputs, negTwosCircuit_numOutputs,
          composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]
        omega⟩)

@[simp] lemma mulCircuit_numInputs (b : ℕ) : (mulCircuit b).numInputs = 2 * b := by
  by_cases hb : b = 0
  · subst hb; dsimp only [mulCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
  · dsimp only [mulCircuit]; rw [dif_neg hb, composeCircuit_numInputs, shareParCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]
@[simp] lemma mulCircuit_numOutputs (b : ℕ) : (mulCircuit b).numOutputs = 2 * b := by
  by_cases hb : b = 0
  · subst hb; dsimp only [mulCircuit]; rw [dif_pos rfl, constCircuit_numOutputs]
  · dsimp only [mulCircuit]; rw [dif_neg hb, composeCircuit_numOutputs, muxCircuit_numOutputs]

/-- Truncating signed `w`-bit multiplier (`2 * w → w`). -/
def mulTruncCircuit (w : ℕ) : BoolCircuit :=
  composeCircuit (mulCircuit w) (wirePermCircuit (2 * w) w (fun i => ⟨i.1, by omega⟩))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      rw [mulCircuit_numOutputs]; exact hi⟩)

@[simp] lemma mulTruncCircuit_numInputs (w : ℕ) : (mulTruncCircuit w).numInputs = 2 * w := by
  dsimp only [mulTruncCircuit]; rw [composeCircuit_numInputs, mulCircuit_numInputs]
@[simp] lemma mulTruncCircuit_numOutputs (w : ℕ) : (mulTruncCircuit w).numOutputs = w := by
  dsimp only [mulTruncCircuit]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Iterated `m`-operand signed integer multiplication via balanced binary tree of `mulTruncCircuit`
(`m * b → max (m * b) 2`, depth `O(log m · log(m · b))`). -/
def iterMulCircuit (m b : ℕ) : BoolCircuit :=
  let w := max (m * b) 2
  let oneId : Fin w → Bool := fun i => decide (i.1 = 0)
  if hm0 : m = 0 then constCircuit 0 w oneId
  else if hb0 : b = 0 then constCircuit 0 w oneId
  else
    let signExt := wirePermCircuit (m * b) (m * w) fun i =>
      let k := i.1 / w
      let loc := i.1 % w
      have hk : k < m := div_lt_of_lt_mul_left i.2
      if hloc : loc < b then ⟨k * b + loc, mul_add_lt_mul_left hk hloc⟩
      else ⟨k * b + (b - 1),
        mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩
    let tree := binaryTreeCombineCircuit m w (mulTruncCircuit w)
      (mulTruncCircuit_numInputs w) (mulTruncCircuit_numOutputs w) oneId
    composeCircuit signExt tree (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < m * w := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      dsimp only [signExt]; rw [wirePermCircuit_numOutputs]; exact hi⟩)

@[simp] lemma iterMulCircuit_numInputs (m b : ℕ) : (iterMulCircuit m b).numInputs = m * b := by
  by_cases hm0 : m = 0
  · subst hm0; dsimp only [iterMulCircuit]; rw [dif_pos rfl, constCircuit_numInputs]; try simp
  · by_cases hb0 : b = 0
    · subst hb0; dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_pos rfl, constCircuit_numInputs]; try simp
    · dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_neg hb0, composeCircuit_numInputs, wirePermCircuit_numInputs]

@[simp] lemma iterMulCircuit_numOutputs (m b : ℕ) :
    (iterMulCircuit m b).numOutputs = max (m * b) 2 := by
  by_cases hm0 : m = 0
  · dsimp only [iterMulCircuit]; rw [dif_pos hm0, constCircuit_numOutputs]
  · by_cases hb0 : b = 0
    · dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_pos hb0, constCircuit_numOutputs]
    · dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_neg hb0, composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]

/-- Integer matrix multiplication `(r × k) * (k × c)` of `b`-bit signed entries
(`(r * k + k * c) * b → r * c * (2 * b + Nat.log 2 (k + 1) + 2)`), depth `O(log k + log b)`. -/
def intMatMulCircuit (r c k b : ℕ) : BoolCircuit :=
  let wDot := 2 * b + Nat.log 2 (k + 1) + 2
  let ni := (r * k + k * c) * b
  let dotCircuit (rc : Fin (r * c)) : BoolCircuit :=
    let i := rc.1 / c
    let j := rc.1 % c
    let hc : 0 < c := by
      by_contra hc0; have : c = 0 := by omega
      subst this; exact Fin.elim0 (by simpa [mul_zero] using rc)
    have hi : i < r := div_lt_of_lt_mul_left rc.2
    have hj : j < c := Nat.mod_lt _ hc
    let prods := shareParArrayCircuit ni (2 * b) k
      (fun t =>
        let pair := wirePermCircuit ni (2 * b) fun bit =>
          if hbit : bit.1 < b then
            ⟨(i * k + t.1) * b + bit.1,
              Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hi t.2) hbit)
                (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩
          else
            ⟨r * k * b + (t.1 * c + j) * b + (bit.1 - b), by
              have hbit_lt : bit.1 < 2 * b := bit.2
              have hlt : bit.1 - b < b := by omega
              simpa [ni, add_mul, add_assoc] using
                Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left t.2 hj) hlt) (r * k * b)⟩
        composeCircuit pair (mulCircuit b) (fun x => Sum.inr ⟨x.1, by
          have hx : x.1 < 2 * b := Nat.lt_of_lt_of_eq x.2 (mulCircuit_numInputs b)
          dsimp only [pair]; rw [wirePermCircuit_numOutputs]; exact hx⟩))
      (fun _ => by rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
      (fun _ => by rw [composeCircuit_numOutputs, mulCircuit_numOutputs])
    composeCircuit prods (iterAddCircuit k (2 * b))
      (fun x => Sum.inr ⟨x.1, by
        have hx : x.1 < k * (2 * b) := Nat.lt_of_lt_of_eq x.2 (iterAddCircuit_numInputs k (2 * b))
        dsimp only [prods]; rw [shareParArrayCircuit_numOutputs]; exact hx⟩)
  shareParArrayCircuit ni wDot (r * c) dotCircuit
    (fun _ => by dsimp only [dotCircuit]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
    (fun _ => by dsimp only [dotCircuit]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs])

@[simp] lemma intMatMulCircuit_numInputs (r c k b : ℕ) :
    (intMatMulCircuit r c k b).numInputs = (r * k + k * c) * b := by
  dsimp only [intMatMulCircuit]; rw [shareParArrayCircuit_numInputs]
@[simp] lemma intMatMulCircuit_numOutputs (r c k b : ℕ) :
    (intMatMulCircuit r c k b).numOutputs = r * c * (2 * b + Nat.log 2 (k + 1) + 2) := by
  dsimp only [intMatMulCircuit]; rw [shareParArrayCircuit_numOutputs]

/-- Batch integer matrix powers `M^0, M^1, ..., M^{n-1}` for an `n × n` matrix of `b`-bit entries
(padded to `b_mat = n * (b + Nat.log 2 (n + 1) + 3) + 2` bits), depth `O(log n · log(n · b))`. -/
def intMatPowBatchCircuit (n b : ℕ) : BoolCircuit :=
  let bMat := n * (b + Nat.log 2 (n + 1) + 3) + 2
  let matBits := n * n * bMat
  let initM : BoolCircuit :=
    if hb0 : b = 0 then constCircuit (n * n * b) matBits (fun _ => false)
    else wirePermCircuit (n * n * b) matBits fun i =>
      let cell := i.1 / bMat
      let bit := i.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left i.2
      if hbit : bit < b then ⟨cell * b + bit, mul_add_lt_mul_left hcell hbit⟩
      else ⟨cell * b + (b - 1),
        mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩
  let mulTruncMat : BoolCircuit :=
    let raw := intMatMulCircuit n n n bMat
    composeCircuit raw (wirePermCircuit raw.numOutputs matBits fun i =>
      let cell := i.1 / bMat
      let bit := i.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left i.2
      let wOut := 2 * bMat + Nat.log 2 (n + 1) + 2
      ⟨cell * wOut + bit, by
        have hlt : bit < bMat := Nat.mod_lt _ (by omega)
        have hbound : cell * wOut + bit < n * n * wOut :=
          mul_add_lt_mul_left hcell (lt_of_lt_of_le hlt (by omega))
        exact Nat.lt_of_lt_of_eq hbound (by rw [← intMatMulCircuit_numOutputs n n n bMat])⟩)
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
  let L := Nat.log 2 (n + 1)
  let hinitOut : initM.numOutputs = matBits := by
    by_cases hb0 : b = 0
    · dsimp only [initM]; rw [dif_pos hb0, constCircuit_numOutputs]
    · dsimp only [initM]; rw [dif_neg hb0, wirePermCircuit_numOutputs]
  let hmulIn : mulTruncMat.numInputs = 2 * matBits := by
    dsimp only [mulTruncMat]; rw [composeCircuit_numInputs, intMatMulCircuit_numInputs]; dsimp only [matBits]; ring
  let hmulOut : mulTruncMat.numOutputs = matBits := by
    dsimp only [mulTruncMat]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
  let chain := pow2ChainCircuit initM mulTruncMat matBits hinitOut hmulIn hmulOut L
  let idMatBits : Fin matBits → Bool := fun i =>
    let cell := i.1 / bMat
    let bit := i.1 % bMat
    let r := cell / n
    let c := cell % n
    decide (r = c ∧ bit = 0)
  let idConst := constCircuit (n * n * b) matBits idMatBits
  let hchainIn : chain.numInputs = idConst.numInputs := by
    dsimp only [chain, idConst]; rw [pow2ChainCircuit_numInputs, constCircuit_numInputs]
    by_cases hb0 : b = 0
    · dsimp only [initM]; rw [dif_pos hb0, constCircuit_numInputs]
    · dsimp only [initM]; rw [dif_neg hb0, wirePermCircuit_numInputs]
  let allWithId := shareParCircuit chain idConst hchainIn
  let buildPow (t : Fin n) : BoolCircuit :=
    let selectK := shareParArrayCircuit ((L + 1) * matBits + matBits) matBits (L + 1)
      (fun k =>
        let bitOn := (t.1 / 2 ^ k.1) % 2 = 1
        wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit =>
          if bitOn then
            ⟨k.1 * matBits + bit.1,
              Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩
          else
            ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
      (fun _ => wirePermCircuit_numInputs _ _ _) (fun _ => wirePermCircuit_numOutputs _ _ _)
    let tree := binaryTreeCombineCircuit (L + 1) matBits mulTruncMat hmulIn hmulOut idMatBits
    composeCircuit selectK tree (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < (L + 1) * matBits :=
        Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  let batch := shareParArrayCircuit ((L + 1) * matBits + matBits) matBits n buildPow
    (fun _ => by dsimp only [buildPow]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
    (fun _ => by dsimp only [buildPow]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])
  composeCircuit allWithId batch (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < (L + 1) * matBits + matBits := by
        dsimp only [batch] at i
        exact Nat.lt_of_lt_of_eq i.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)
      dsimp only [allWithId, chain, idConst]
      rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]; exact hi⟩)

@[simp] lemma intMatPowBatchCircuit_numInputs (n b : ℕ) :
    (intMatPowBatchCircuit n b).numInputs = n * n * b := by
  dsimp only [intMatPowBatchCircuit]
  rw [composeCircuit_numInputs, shareParCircuit_numInputs, pow2ChainCircuit_numInputs]
  by_cases hb0 : b = 0
  · rw [dif_pos hb0, constCircuit_numInputs]
  · rw [dif_neg hb0, wirePermCircuit_numInputs]

@[simp] lemma intMatPowBatchCircuit_numOutputs (n b : ℕ) :
    (intMatPowBatchCircuit n b).numOutputs =
      n * (n * n * (n * (b + Nat.log 2 (n + 1) + 3) + 2)) := by
  dsimp only [intMatPowBatchCircuit]
  rw [composeCircuit_numOutputs, shareParArrayCircuit_numOutputs]

/-! ### Berkowitz Integer Determinant (`det A ≠ 0` in `NC²`) -/

/-- Coefficient vector of `(X • 1 - A).det = ∑_{i=0}^n p_i X^{n - i}` (`p_0 = 1`, `p_n = (-1)^n det A`). -/
noncomputable def charpolyCoeffVec {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin (n + 1)) : R :=
  A.charpoly.coeff (n - i.1)

/-- Principal bottom-right `n × n` minor of an `(n + 1) × (n + 1)` matrix `A`. -/
def tailMinor {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => A i.succ j.succ

/-- First row tail `1 × n` (`r`) and first column tail `n × 1` (`c`) of `A`. -/
def headRowTail {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun j => A 0 j.succ

def headColTail {R : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i => A i.succ 0

/-- Berkowitz lower-triangular `(n + 2) × (n + 1)` Toeplitz matrix `C(A)` over a commutative ring `R`. -/
def berkowitzToeplitz {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  fun i j =>
    if i.1 < j.1 then 0
    else if i.1 = j.1 then 1
    else if i.1 = j.1 + 1 then -(A 0 0)
    else -(∑ u : Fin n, ∑ v : Fin n,
      headRowTail A u * ((tailMinor A) ^ (i.1 - j.1 - 2)) u v * headColTail A v)

/-- Padded `(m + 1) × (m + 1)` Berkowitz step matrix starting at index `k : Fin m`. -/
def berkowitzStepPadded {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (k : Fin m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j =>
    if hi : i.1 ≤ m - k.1 then
      if hj : j.1 < m - k.1 then
        let subA : Matrix (Fin (m - k.1)) (Fin (m - k.1)) R :=
          fun a b => A ⟨k.1 + a.1, by omega⟩ ⟨k.1 + b.1, by omega⟩
        if i.1 < j.1 then 0
        else if i.1 = j.1 then 1
        else if i.1 = j.1 + 1 then -(subA ⟨0, by omega⟩ ⟨0, by omega⟩)
        else
          let subM : Matrix (Fin (m - k.1 - 1)) (Fin (m - k.1 - 1)) R :=
            fun a b => subA ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩;
          -(∑ u : Fin (m - k.1 - 1), ∑ v : Fin (m - k.1 - 1),
            subA ⟨0, by omega⟩ ⟨u.1 + 1, by omega⟩ *
              (subM ^ (i.1 - j.1 - 2)) u v *
              subA ⟨v.1 + 1, by omega⟩ ⟨0, by omega⟩)
      else 0
    else 0

/-- Iterated product `C(A_0) · C(A_1) · ... · C(A_{m-1}) *ᵥ e_0`. -/
def berkowitzPolyVec {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) : Fin (m + 1) → R :=
  ((List.finRange m).map (berkowitzStepPadded A)).prod *ᵥ (Pi.single 0 1)

/-- Helper truncating an output of `intMatMulCircuit` to `bOut` bits. -/
def intMatMulTrunc (r c k bIn bOut : ℕ) : BoolCircuit :=
  let raw := intMatMulCircuit r c k bIn
  let wRaw := 2 * bIn + Nat.log 2 (k + 1) + 2
  if hle : bOut ≤ wRaw then
    composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) fun i =>
      let cell := i.1 / bOut
      let bit := i.1 % bOut
      if hb0 : bOut = 0 then ⟨0, by have hi0 := i.2; subst hb0; simp at hi0⟩
      else
        have hcell : cell < r * c := div_lt_of_lt_mul_left i.2
        have hbit : bit < bOut := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
        ⟨cell * wRaw + bit, by
          have hbound := mul_add_lt_mul_left hcell (lt_of_lt_of_le hbit hle)
          exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩)
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
  else
    composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) fun i =>
      let cell := i.1 / bOut
      let bit := i.1 % bOut
      if hb0 : bOut = 0 then ⟨0, by have hi0 := i.2; subst hb0; simp at hi0⟩
      else
        have hcell : cell < r * c := div_lt_of_lt_mul_left i.2
        if hbit : bit < wRaw then
          ⟨cell * wRaw + bit, by
            have hbound := mul_add_lt_mul_left hcell hbit
            exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩
        else
          ⟨cell * wRaw + (wRaw - 1), by
            have hw : 0 < wRaw := by omega
            have hbound := mul_add_lt_mul_left hcell (Nat.sub_lt hw Nat.zero_lt_one)
            exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩)
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)

@[simp] lemma intMatMulTrunc_numInputs (r c k bIn bOut : ℕ) :
    (intMatMulTrunc r c k bIn bOut).numInputs = (r * k + k * c) * bIn := by
  by_cases hle : bOut ≤ 2 * bIn + Nat.log 2 (k + 1) + 2
  · dsimp only [intMatMulTrunc]; rw [dif_pos hle, composeCircuit_numInputs, intMatMulCircuit_numInputs]
  · dsimp only [intMatMulTrunc]; rw [dif_neg hle, composeCircuit_numInputs, intMatMulCircuit_numInputs]

@[simp] lemma intMatMulTrunc_numOutputs (r c k bIn bOut : ℕ) :
    (intMatMulTrunc r c k bIn bOut).numOutputs = r * c * bOut := by
  by_cases hle : bOut ≤ 2 * bIn + Nat.log 2 (k + 1) + 2
  · dsimp only [intMatMulTrunc]; rw [dif_pos hle, composeCircuit_numOutputs, wirePermCircuit_numOutputs]
  · dsimp only [intMatMulTrunc]; rw [dif_neg hle, composeCircuit_numOutputs, wirePermCircuit_numOutputs]

@[reducible] def bkzBMat (n b : ℕ) : ℕ := n * (b + Nat.log 2 (n + 1) + 3) + 2

@[reducible] def bkzBProd (n b : ℕ) : ℕ :=
  (n + 1) * bkzBMat n b + n * (Nat.log 2 (n + 2) + 2) + 4

def berkowitzAPowsCircuit (n b : ℕ) (_hn : n ≠ 0) (k : Fin n) : BoolCircuit :=
  let bMat := bkzBMat n b
  let zeroAndIn := shareParCircuit (constCircuit (n * n * b) 1 (fun _ => false))
    (wirePermCircuit (n * n * b) (n * n * b) id)
    (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  let extractMk := composeCircuit zeroAndIn
    (wirePermCircuit (1 + n * n * b) (n * n * b) fun idx =>
      if hb0 : b = 0 then ⟨0, by omega⟩
      else
        let bit := idx.1 % b
        let c := idx.1 / b
        let r0 := c / n
        let c0 := c % n
        if hrc : r0 < n - k.1 - 1 ∧ c0 < n - k.1 - 1 then
          ⟨1 + ((k.1 + 1 + r0) * n + (k.1 + 1 + c0)) * b + bit, by
            have hnr : k.1 + 1 + r0 < n := by omega
            have hnc : k.1 + 1 + c0 < n := by omega
            have hbit : bit < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
            have hbound := mul_add_lt_mul_left (mul_add_lt_mul_left hnr hnc) hbit
            omega⟩
        else ⟨0, by omega⟩)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 1 + n * n * b := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [zeroAndIn]
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]
      exact hi⟩)
  let pows := composeCircuit extractMk (intMatPowBatchCircuit n b)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < n * n * b := Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs n b)
      dsimp only [extractMk]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  let extA := if hb0 : b = 0 then constCircuit (n * n * b) (n * n * bMat) (fun _ => false)
    else wirePermCircuit (n * n * b) (n * n * bMat) fun idx =>
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
      if hbit : bit < b then ⟨cell * b + bit, mul_add_lt_mul_left hcell hbit⟩
      else ⟨cell * b + (b - 1),
        mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩
  let hext_pows_in : extA.numInputs = pows.numInputs := by
    have hpows : pows.numInputs = n * n * b := by
      dsimp only [pows, extractMk, zeroAndIn]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
    rw [hpows]
    by_cases hb0 : b = 0
    · dsimp only [extA]; rw [dif_pos hb0, constCircuit_numInputs]
    · dsimp only [extA]; rw [dif_neg hb0, wirePermCircuit_numInputs]
  shareParCircuit extA pows hext_pows_in

@[simp] lemma berkowitzAPowsCircuit_numInputs (n b : ℕ) (hn : n ≠ 0) (k : Fin n) :
    (berkowitzAPowsCircuit n b hn k).numInputs = n * n * b := by
  dsimp only [berkowitzAPowsCircuit]
  rw [shareParCircuit_numInputs]
  by_cases hb0 : b = 0
  · rw [dif_pos hb0, constCircuit_numInputs]
  · rw [dif_neg hb0, wirePermCircuit_numInputs]

@[simp] lemma berkowitzAPowsCircuit_numOutputs (n b : ℕ) (hn : n ≠ 0) (k : Fin n) :
    (berkowitzAPowsCircuit n b hn k).numOutputs = n * n * bkzBMat n b + n * (n * n * bkzBMat n b) := by
  dsimp only [berkowitzAPowsCircuit]
  rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, intMatPowBatchCircuit_numOutputs]
  by_cases hb0 : b = 0
  · rw [dif_pos hb0, constCircuit_numOutputs]
  · rw [dif_neg hb0, wirePermCircuit_numOutputs]

def berkowitzDotTCircuit (n b : ℕ) (hn : n ≠ 0) (k t : Fin n) : BoolCircuit :=
  let bMat := bkzBMat n b
  let bProd := bkzBProd n b
  let rLen := n - k.1 - 1
  let aAndPows := berkowitzAPowsCircuit n b hn k
  let haAndPows_in : aAndPows.numInputs = n * n * b := berkowitzAPowsCircuit_numInputs n b hn k
  let haAndPows_out : aAndPows.numOutputs = n * n * bMat + n * (n * n * bMat) :=
    berkowitzAPowsCircuit_numOutputs n b hn k
  let zeroMask := shareParCircuit (constCircuit aAndPows.numOutputs 1 (fun _ => false))
    (wirePermCircuit aAndPows.numOutputs aAndPows.numOutputs id)
    (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  let hzeroMask_out : zeroMask.numOutputs = 1 + (n * n * bMat + n * (n * n * bMat)) :=
    ((shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])).trans
      (congrArg (1 + ·) haAndPows_out)
  let hzeroMask_out1 : zeroMask.numOutputs = 1 + aAndPows.numOutputs :=
    (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
  let matColClean := composeCircuit zeroMask (intMatMulTrunc n 1 n bMat bMat) fun idx =>
    have hidx_lt : idx.1 < (n * n + n * 1) * bMat :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs n 1 n bMat bMat)
    if hidx : idx.1 < n * n * bMat then
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      let row := cell / n
      let col := cell % n
      if hrc : row < rLen ∧ col < rLen then
        Sum.inr ⟨1 + n * n * bMat + t.1 * (n * n * bMat) + (row * n + col) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hrow_n : row < n := lt_of_lt_of_le hrc.1 (by omega)
          have hcol_n : col < n := lt_of_lt_of_le hrc.2 (by omega)
          have hmat : n * n * bMat + (t.1 * (n * n * bMat) + ((row * n + col) * bMat + bit)) <
              n * n * bMat + n * (n * n * bMat) :=
            Nat.add_lt_add_left
              (mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left hrow_n hcol_n) hbit))
              (n * n * bMat)
          have hbound : 1 + n * n * bMat + t.1 * (n * n * bMat) + (row * n + col) * bMat + bit <
              1 + (n * n * bMat + n * (n * n * bMat)) := by omega
          exact Nat.lt_of_lt_of_eq hbound hzeroMask_out.symm⟩
      else Sum.inr ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩
    else
      let rest := idx.1 - n * n * bMat
      let u := rest / bMat
      let bit := rest % bMat
      if hu : u < rLen then
        Sum.inr ⟨1 + ((k.1 + 1 + u) * n + k.1) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hrow : k.1 + 1 + u < n := by omega
          have hcell : ((k.1 + 1 + u) * n + k.1) * bMat + bit < n * n * bMat + n * (n * n * bMat) :=
            Nat.lt_of_lt_of_le
              (mul_add_lt_mul_left (mul_add_lt_mul_left hrow k.2) hbit)
              (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
          have hbound : 1 + ((k.1 + 1 + u) * n + k.1) * bMat + bit <
              1 + (n * n * bMat + n * (n * n * bMat)) := by omega
          exact Nat.lt_of_lt_of_eq hbound hzeroMask_out.symm⟩
      else Sum.inr ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩
  let hmatColClean_in : matColClean.numInputs = aAndPows.numOutputs :=
    (composeCircuit_numInputs _ _ _).trans ((shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _))
  let mVec := composeCircuit aAndPows matColClean (fun i =>
    Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatColClean_in⟩)
  let hmVec_in : mVec.numInputs = n * n * b := (composeCircuit_numInputs _ _ _).trans haAndPows_in
  let hmVec_out : mVec.numOutputs = n * bMat :=
    (composeCircuit_numOutputs _ _ _).trans ((composeCircuit_numOutputs _ _ _).trans
      ((intMatMulTrunc_numOutputs n 1 n bMat bMat).trans (congrArg (· * bMat) (mul_one n))))
  let rAndVec := shareParCircuit aAndPows mVec (haAndPows_in.trans hmVec_in.symm)
  let hrAndVec_out : rAndVec.numOutputs = aAndPows.numOutputs + n * bMat :=
    (shareParCircuit_numOutputs _ _ _).trans (congrArg (aAndPows.numOutputs + ·) hmVec_out)
  let dotPos := composeCircuit rAndVec (intMatMulTrunc 1 1 n bMat bProd) fun idx =>
    have hidx_lt : idx.1 < (1 * n + n * 1) * bMat :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs 1 1 n bMat bProd)
    if hidx : idx.1 < n * bMat then
      let v := idx.1 / bMat
      let bit := idx.1 % bMat
      if hv : v < rLen then
        Sum.inr ⟨(k.1 * n + (k.1 + 1 + v)) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hcol : k.1 + 1 + v < n := by omega
          have hcell : (k.1 * n + (k.1 + 1 + v)) * bMat + bit < n * n * bMat + n * (n * n * bMat) :=
            Nat.lt_of_lt_of_le
              (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 hcol) hbit)
              (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
          have h1 : (k.1 * n + (k.1 + 1 + v)) * bMat + bit < aAndPows.numOutputs :=
            Nat.lt_of_lt_of_eq hcell haAndPows_out.symm
          exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 (Nat.le_add_right aAndPows.numOutputs (n * bMat)))
            hrAndVec_out.symm⟩
      else
        Sum.inr ⟨aAndPows.numOutputs + (n - 1) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have htail : (n - 1) * bMat + bit < n * bMat :=
            mul_add_lt_mul_left (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one) hbit
          have h1 : aAndPows.numOutputs + (n - 1) * bMat + bit < aAndPows.numOutputs + n * bMat := by omega
          exact Nat.lt_of_lt_of_eq h1 hrAndVec_out.symm⟩
    else
      let bit := idx.1 - n * bMat
      Sum.inr ⟨aAndPows.numOutputs + bit, by
        have hidx_lt2 : idx.1 < n * bMat + n * bMat := by simpa [add_mul] using hidx_lt
        have hlt : bit < n * bMat := by omega
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hlt aAndPows.numOutputs) hrAndVec_out.symm⟩
  composeCircuit dotPos (negTwosCircuit bProd) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < bProd := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs bProd)
    have hdotOut : dotPos.numOutputs = bProd :=
      (composeCircuit_numOutputs _ _ _).trans ((intMatMulTrunc_numOutputs 1 1 n bMat bProd).trans (by simp))
    exact Nat.lt_of_lt_of_eq hi hdotOut.symm⟩)

@[simp] lemma berkowitzDotTCircuit_numInputs (n b : ℕ) (hn : n ≠ 0) (k t : Fin n) :
    (berkowitzDotTCircuit n b hn k t).numInputs = n * n * b := by
  dsimp only [berkowitzDotTCircuit]
  rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs,
    berkowitzAPowsCircuit_numInputs]

@[simp] lemma berkowitzDotTCircuit_numOutputs (n b : ℕ) (hn : n ≠ 0) (k t : Fin n) :
    (berkowitzDotTCircuit n b hn k t).numOutputs = bkzBProd n b := by
  dsimp only [berkowitzDotTCircuit]
  rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]

def berkowitzStepMatCircuit (n b : ℕ) (hn : n ≠ 0) (k : Fin n) : BoolCircuit :=
  let bMat := bkzBMat n b
  let bProd := bkzBProd n b
  let prodMatBits := (n + 1) * (n + 1) * bProd
  let aAndPows := berkowitzAPowsCircuit n b hn k
  let haAndPows_in : aAndPows.numInputs = n * n * b := berkowitzAPowsCircuit_numInputs n b hn k
  let haAndPows_out : aAndPows.numOutputs = n * n * bMat + n * (n * n * bMat) :=
    berkowitzAPowsCircuit_numOutputs n b hn k
  let negDiag := composeCircuit aAndPows (negTwosCircuit bMat) fun bit =>
    Sum.inr ⟨(k.1 * n + k.1) * bMat + bit.1, by
      have hbit : bit.1 < bMat := Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numInputs bMat)
      have h1 : (k.1 * n + k.1) * bMat + bit.1 < n * n * bMat + n * (n * n * bMat) :=
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 k.2) hbit)
          (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
      exact Nat.lt_of_lt_of_eq h1 haAndPows_out.symm⟩
  let hnegDiag_in : negDiag.numInputs = n * n * b :=
    (composeCircuit_numInputs _ _ _).trans haAndPows_in
  let allDots := shareParArrayCircuit (n * n * b) bProd n (berkowitzDotTCircuit n b hn k)
    (fun t => berkowitzDotTCircuit_numInputs n b hn k t)
    (fun t => berkowitzDotTCircuit_numOutputs n b hn k t)
  let negDiagExt := composeCircuit negDiag (wirePermCircuit bMat bProd fun bit =>
    if hbit : bit.1 < bMat then ⟨bit.1, hbit⟩ else ⟨bMat - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < bMat := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      have hnegOut : negDiag.numOutputs = bMat :=
        (composeCircuit_numOutputs _ _ _).trans (negTwosCircuit_numOutputs bMat)
      exact Nat.lt_of_lt_of_eq hi hnegOut.symm⟩)
  let hnegDiagExt_in : negDiagExt.numInputs = n * n * b :=
    (composeCircuit_numInputs _ _ _).trans hnegDiag_in
  let hbundle_in : negDiagExt.numInputs = allDots.numInputs :=
    hnegDiagExt_in.trans (shareParArrayCircuit_numInputs _ _ _ _ _ _).symm
  let bundle := shareParCircuit negDiagExt allDots hbundle_in
  let hbundle_out : bundle.numOutputs = bProd + n * bProd := by
    have h1 : negDiagExt.numOutputs = bProd :=
      (composeCircuit_numOutputs _ _ _).trans (wirePermCircuit_numOutputs _ _ _)
    have h2 : allDots.numOutputs = n * bProd := shareParArrayCircuit_numOutputs _ _ _ _ _ _
    exact (shareParCircuit_numOutputs _ _ _).trans (by rw [h1, h2])
  let zeroConst := constCircuit bundle.numInputs bProd (fun _ => false)
  let oneConst := constCircuit bundle.numInputs bProd (fun bit => decide (bit.1 = 0))
  let constPair := shareParCircuit zeroConst oneConst (by rw [constCircuit_numInputs, constCircuit_numInputs])
  let withConsts := shareParCircuit bundle constPair
    ((shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _) |>.symm)
  let hwithConsts_out : withConsts.numOutputs = bProd + n * bProd + (bProd + bProd) := by
    have hcp : constPair.numOutputs = bProd + bProd :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, constCircuit_numOutputs])
    exact (shareParCircuit_numOutputs _ _ _).trans (by rw [hbundle_out, hcp])
  composeCircuit withConsts (wirePermCircuit withConsts.numOutputs prodMatBits fun idx =>
    let cell := idx.1 / bProd
    let bit := idx.1 % bProd
    have hbit : bit < bProd := Nat.mod_lt _ (Nat.succ_pos _)
    let i := cell / (n + 1)
    let j := cell % (n + 1)
    if i ≤ n - k.1 ∧ j < n - k.1 ∧ j ≤ i then
      if i = j then
        ⟨bProd + n * bProd + bProd + bit, Nat.lt_of_lt_of_eq (by omega) hwithConsts_out.symm⟩
      else if i = j + 1 then
        ⟨bit, Nat.lt_of_lt_of_eq (by omega) hwithConsts_out.symm⟩
      else
        let t := min (i - j - 2) (n - 1)
        have ht : t < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)
        ⟨bProd + t * bProd + bit, by
          have h2 := mul_add_lt_mul_left ht hbit
          have hbound : bProd + t * bProd + bit < bProd + n * bProd + (bProd + bProd) := by omega
          exact Nat.lt_of_lt_of_eq hbound hwithConsts_out.symm⟩
    else ⟨bProd + n * bProd + bit, Nat.lt_of_lt_of_eq (by omega) hwithConsts_out.symm⟩)
    (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)

@[simp] lemma berkowitzStepMatCircuit_numInputs (n b : ℕ) (hn : n ≠ 0) (k : Fin n) :
    (berkowitzStepMatCircuit n b hn k).numInputs = n * n * b := by
  dsimp only [berkowitzStepMatCircuit]
  rw [composeCircuit_numInputs, shareParCircuit_numInputs, shareParCircuit_numInputs,
    composeCircuit_numInputs, composeCircuit_numInputs, berkowitzAPowsCircuit_numInputs]

@[simp] lemma berkowitzStepMatCircuit_numOutputs (n b : ℕ) (hn : n ≠ 0) (k : Fin n) :
    (berkowitzStepMatCircuit n b hn k).numOutputs = (n + 1) * (n + 1) * bkzBProd n b := by
  dsimp only [berkowitzStepMatCircuit]
  rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

/-- Berkowitz integer determinant nonsingularity circuit (`det A ≠ 0`) on an `n × n` integer
matrix of `b`-bit entries (`n * n * b → 1`, depth `O(log²(n · b))`). -/
def berkowitzDetNeZeroCircuit (n b : ℕ) : BoolCircuit :=
  if hn : n = 0 then constCircuit 0 1 (fun _ => true)
  else
    let bProd := bkzBProd n b
    let prodMatBits := (n + 1) * (n + 1) * bProd
    let mulTruncProd := intMatMulTrunc (n + 1) (n + 1) (n + 1) bProd bProd
    let idProdBits : Fin prodMatBits → Bool := fun idx =>
      let cell := idx.1 / bProd
      let bit := idx.1 % bProd
      decide (cell / (n + 1) = cell % (n + 1) ∧ bit = 0)
    let allSteps := shareParArrayCircuit (n * n * b) prodMatBits n (berkowitzStepMatCircuit n b hn)
      (fun k => berkowitzStepMatCircuit_numInputs n b hn k)
      (fun k => berkowitzStepMatCircuit_numOutputs n b hn k)
    let tree := binaryTreeCombineCircuit n prodMatBits mulTruncProd
      (by dsimp only [mulTruncProd, prodMatBits]; rw [intMatMulTrunc_numInputs]; ring)
      (by dsimp only [mulTruncProd]; rw [intMatMulTrunc_numOutputs]) idProdBits
    let prodAll := composeCircuit allSteps tree (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < n * prodMatBits := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      have hallOut : allSteps.numOutputs = n * prodMatBits := shareParArrayCircuit_numOutputs _ _ _ _ _ _
      exact Nat.lt_of_lt_of_eq hi hallOut.symm⟩)
    let entryN0 := composeCircuit prodAll
      (wirePermCircuit prodMatBits bProd fun bit =>
        ⟨(n * (n + 1) + 0) * bProd + bit.1, by
          have hn_lt : n * (n + 1) + 0 < (n + 1) * (n + 1) := by nlinarith
          exact mul_add_lt_mul_left hn_lt bit.2⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < prodMatBits := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        have hprodOut : prodAll.numOutputs = prodMatBits :=
          (composeCircuit_numOutputs _ _ _).trans (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _)
        exact Nat.lt_of_lt_of_eq hi hprodOut.symm⟩)
    let isZeroCheck := composeCircuit entryN0 (isZeroCircuit bProd)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < bProd := Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs bProd)
        have hentryOut : entryN0.numOutputs = bProd :=
          (composeCircuit_numOutputs _ _ _).trans (wirePermCircuit_numOutputs _ _ _)
        exact Nat.lt_of_lt_of_eq hi hentryOut.symm⟩)
    composeCircuit isZeroCheck (bitwiseNotCircuit 1)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 1 := Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)
        have hisOut : isZeroCheck.numOutputs = 1 :=
          (composeCircuit_numOutputs _ _ _).trans (isZeroCircuit_numOutputs bProd)
        exact Nat.lt_of_lt_of_eq hi hisOut.symm⟩)

@[simp] lemma berkowitzDetNeZeroCircuit_numInputs (n b : ℕ) :
    (berkowitzDetNeZeroCircuit n b).numInputs = n * n * b := by
  by_cases hn : n = 0
  · subst hn; dsimp only [berkowitzDetNeZeroCircuit]; rw [dif_pos rfl, constCircuit_numInputs]; try simp
  · dsimp only [berkowitzDetNeZeroCircuit]
    rw [dif_neg hn, composeCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
      composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] lemma berkowitzDetNeZeroCircuit_numOutputs (n b : ℕ) :
    (berkowitzDetNeZeroCircuit n b).numOutputs = 1 := by
  by_cases hn : n = 0
  · dsimp only [berkowitzDetNeZeroCircuit]; rw [dif_pos hn, constCircuit_numOutputs]
  · dsimp only [berkowitzDetNeZeroCircuit]
    rw [dif_neg hn, composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]

/-! ### Boolean Matrix Powering, SCCs, Topological Order, and Shortest-Path Trees -/

/-- Boolean matrix multiplication `n × n` (`2 * n * n → n * n`, depth `O(log n)`). -/
def boolMatMulCircuit (n : ℕ) : BoolCircuit :=
  let ni := 2 * n * n
  let entryCircuit (ij : Fin (n * n)) : BoolCircuit :=
    if hn0 : n = 0 then constCircuit 0 1 (fun _ => false)
    else
      let i := ij.1 / n
      let j := ij.1 % n
      have hi : i < n := div_lt_of_lt_mul_left ij.2
      have hj : j < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
      let andK := composeCircuit
        (wirePermCircuit ni (2 * n) fun x =>
          if hx : x.1 < n then ⟨i * n + x.1, by
            have h1 : i * n + x.1 < n * n := mul_add_lt_mul_left hi hx
            have h2 : n * n ≤ 2 * n * n := by
              calc n * n = 1 * (n * n) := by ring
                _ ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by decide)
                _ = 2 * n * n := by ring
            exact lt_of_lt_of_le h1 h2⟩
          else ⟨n * n + ((x.1 - n) * n + j), by
            have hx2 : x.1 < 2 * n := x.2
            have h1 : (x.1 - n) * n + j < n * n := mul_add_lt_mul_left (by omega) hj
            calc n * n + ((x.1 - n) * n + j) < n * n + n * n := Nat.add_lt_add_left h1 _
              _ = 2 * n * n := by ring⟩)
        (bitwiseOpCircuit n true)
        (fun x => Sum.inr ⟨x.1, by
          have hx : x.1 < 2 * n := Nat.lt_of_lt_of_eq x.2 (bitwiseOpCircuit_numInputs n true)
          rw [wirePermCircuit_numOutputs]; exact hx⟩)
      composeCircuit andK (balancedBoolTreeCircuit n true)
        (fun x => Sum.inr ⟨x.1, by
          have hx : x.1 < n := Nat.lt_of_lt_of_eq x.2 (balancedBoolTreeCircuit_numInputs n true)
          dsimp only [andK]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact hx⟩)
  shareParArrayCircuit ni 1 (n * n) entryCircuit
    (fun _ => by
      by_cases hn0 : n = 0
      · subst hn0; dsimp only [entryCircuit]; rw [dif_pos rfl, constCircuit_numInputs]
      · dsimp only [entryCircuit]; rw [dif_neg hn0, composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs])
    (fun _ => by
      by_cases hn0 : n = 0
      · dsimp only [entryCircuit]; rw [dif_pos hn0, constCircuit_numOutputs]
      · dsimp only [entryCircuit]; rw [dif_neg hn0, composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])

@[simp] lemma boolMatMulCircuit_numInputs (n : ℕ) :
    (boolMatMulCircuit n).numInputs = 2 * n * n := by
  dsimp only [boolMatMulCircuit]; rw [shareParArrayCircuit_numInputs]
@[simp] lemma boolMatMulCircuit_numOutputs (n : ℕ) :
    (boolMatMulCircuit n).numOutputs = n * n := by
  dsimp only [boolMatMulCircuit]; rw [shareParArrayCircuit_numOutputs, mul_one]

/-- Batch Boolean matrix powering `A^0, A^1, ..., A^{n-1}` plus transitive closure `(I ∨ A)^n`
(`n * n → (n + 1) * n * n`, depth `O(log² n)`). -/
def boolMatPowBatchCircuit (n : ℕ) : BoolCircuit :=
  let L := Nat.log 2 (n + 1) + 1
  let matBits := n * n
  let idBoolBits : Fin matBits → Bool := fun idx =>
    if hn0 : n = 0 then false else decide (idx.1 / n = idx.1 % n)
  let reflOrA : BoolCircuit :=
    composeCircuit
      (shareParCircuit (constCircuit matBits matBits idBoolBits)
        (wirePermCircuit matBits matBits id) (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]))
      (bitwiseOpCircuit matBits false)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * matBits := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs matBits false)
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs, ← two_mul]
        exact hi⟩)
  let hmulIn : (boolMatMulCircuit n).numInputs = 2 * matBits := by
    rw [boolMatMulCircuit_numInputs]; dsimp only [matBits]; ring
  let hmulOut : (boolMatMulCircuit n).numOutputs = matBits := boolMatMulCircuit_numOutputs n
  let hreflOrA_out : reflOrA.numOutputs = matBits :=
    composeCircuit_numOutputs_eq (bitwiseOpCircuit_numOutputs matBits false)
  let chainA := pow2ChainCircuit (wirePermCircuit matBits matBits id) (boolMatMulCircuit n) matBits
    wirePermCircuit_numOutputs_eq hmulIn hmulOut L
  let chainRefl := pow2ChainCircuit reflOrA (boolMatMulCircuit n) matBits
    hreflOrA_out hmulIn hmulOut L
  let hchainA_in : chainA.numInputs = matBits :=
    (pow2ChainCircuit_numInputs (wirePermCircuit matBits matBits id) (boolMatMulCircuit n) matBits
      wirePermCircuit_numOutputs_eq hmulIn hmulOut L).trans wirePermCircuit_numInputs_eq
  let hchainA_out : chainA.numOutputs = (L + 1) * matBits :=
    pow2ChainCircuit_numOutputs (wirePermCircuit matBits matBits id) (boolMatMulCircuit n) matBits
      wirePermCircuit_numOutputs_eq hmulIn hmulOut L
  let hreflOrA_in : reflOrA.numInputs = matBits :=
    composeCircuit_numInputs_eq (shareParCircuit_numInputs_eq constCircuit_numInputs_eq)
  let hchainRefl_in : chainRefl.numInputs = matBits :=
    (pow2ChainCircuit_numInputs reflOrA (boolMatMulCircuit n) matBits
      hreflOrA_out hmulIn hmulOut L).trans hreflOrA_in
  let hchainRefl_out : chainRefl.numOutputs = (L + 1) * matBits :=
    pow2ChainCircuit_numOutputs reflOrA (boolMatMulCircuit n) matBits
      hreflOrA_out hmulIn hmulOut L
  let idConst := constCircuit matBits matBits idBoolBits
  let reflId := shareParCircuit chainRefl idConst (hchainRefl_in.trans constCircuit_numInputs_eq.symm)
  let hreflId_in : reflId.numInputs = matBits := shareParCircuit_numInputs_eq hchainRefl_in
  let hreflId_out : reflId.numOutputs = (L + 1) * matBits + matBits :=
    shareParCircuit_numOutputs_eq hchainRefl_out constCircuit_numOutputs_eq
  let allChain := shareParCircuit chainA reflId (hchainA_in.trans hreflId_in.symm)
  let hallChain_out : allChain.numOutputs = (L + 1) * matBits + ((L + 1) * matBits + matBits) :=
    shareParCircuit_numOutputs_eq hchainA_out hreflId_out
  let buildPow (t : Fin n) : BoolCircuit :=
    let selectK := shareParArrayCircuit ((L + 1) * matBits + (L + 1) * matBits + matBits) matBits (L + 1)
      (fun k =>
        let bitOn := (t.1 / 2 ^ k.1) % 2 = 1
        wirePermCircuit ((L + 1) * matBits + (L + 1) * matBits + matBits) matBits fun bit =>
          if bitOn then
            ⟨k.1 * matBits + bit.1,
              Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2)
                (Nat.le_trans (Nat.le_add_right ((L + 1) * matBits) ((L + 1) * matBits))
                  (Nat.le_add_right _ matBits))⟩
          else ⟨(L + 1) * matBits + (L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
      (fun _ => wirePermCircuit_numInputs_eq) (fun _ => wirePermCircuit_numOutputs_eq)
    let tree := binaryTreeCombineCircuit (L + 1) matBits (boolMatMulCircuit n)
      hmulIn hmulOut idBoolBits
    composeCircuit selectK tree (fun i => Sum.inr ⟨i.1,
      Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs (L + 1) matBits (boolMatMulCircuit n)
          hmulIn hmulOut idBoolBits))
        shareParArrayCircuit_numOutputs_eq.symm⟩)
  let powsBatch := shareParArrayCircuit ((L + 1) * matBits + (L + 1) * matBits + matBits) matBits n buildPow
    (fun _ => composeCircuit_numInputs_eq shareParArrayCircuit_numInputs_eq)
    (fun _ => composeCircuit_numOutputs_eq
      (binaryTreeCombineCircuit_numOutputs (L + 1) matBits (boolMatMulCircuit n)
        hmulIn hmulOut idBoolBits))
  let reachMat := wirePermCircuit ((L + 1) * matBits + (L + 1) * matBits + matBits) matBits fun bit =>
    ⟨(L + 1) * matBits + L * matBits + bit.1, by
      have h1 := mul_add_lt_mul_left (Nat.lt_succ_self L) bit.2
      calc (L + 1) * matBits + L * matBits + bit.1
          = (L + 1) * matBits + (L * matBits + bit.1) := by ring
        _ < (L + 1) * matBits + (L + 1) * matBits := Nat.add_lt_add_left h1 _
        _ ≤ (L + 1) * matBits + (L + 1) * matBits + matBits := Nat.le_add_right _ _⟩
  let outBatch := shareParCircuit powsBatch reachMat
    (shareParArrayCircuit_numInputs_eq.trans wirePermCircuit_numInputs_eq.symm)
  let houtBatch_in : outBatch.numInputs = (L + 1) * matBits + (L + 1) * matBits + matBits :=
    shareParCircuit_numInputs_eq shareParArrayCircuit_numInputs_eq
  composeCircuit allChain outBatch fun i =>
    Sum.inr ⟨i.1,
      Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_eq i.2 houtBatch_in)
        ((add_assoc ((L + 1) * matBits) ((L + 1) * matBits) matBits).trans hallChain_out.symm)⟩

@[simp] lemma boolMatPowBatchCircuit_numInputs (n : ℕ) :
    (boolMatPowBatchCircuit n).numInputs = n * n := by
  dsimp only [boolMatPowBatchCircuit]
  exact composeCircuit_numInputs_eq (shareParCircuit_numInputs_eq
    ((pow2ChainCircuit_numInputs (wirePermCircuit (n * n) (n * n) id) (boolMatMulCircuit n) (n * n)
      wirePermCircuit_numOutputs_eq _ (boolMatMulCircuit_numOutputs n) (Nat.log 2 (n + 1) + 1)).trans
      wirePermCircuit_numInputs_eq))

@[simp] lemma boolMatPowBatchCircuit_numOutputs (n : ℕ) :
    (boolMatPowBatchCircuit n).numOutputs = (n + 1) * (n * n) := by
  have h : (boolMatPowBatchCircuit n).numOutputs = n * (n * n) + n * n := by
    dsimp only [boolMatPowBatchCircuit]
    exact composeCircuit_numOutputs_eq
      (shareParCircuit_numOutputs_eq shareParArrayCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq)
  rw [h, ← Nat.succ_mul]

/-! ### Correctness & Uniformity Lemmas for Section 4 Primitives -/

private lemma bc_eval_eq_of_eq' {C₁ C₂ : BoolCircuit} (hC : C₁ = C₂)
    (x₁ : Fin C₁.numInputs → Bool) (x₂ : Fin C₂.numInputs → Bool)
    (hx : ∀ i₁ i₂, i₁.1 = i₂.1 → x₁ i₁ = x₂ i₂)
    (o₁ : Fin C₁.numOutputs) (o₂ : Fin C₂.numOutputs) (ho : o₁.1 = o₂.1) :
    C₁.eval x₁ o₁ = C₂.eval x₂ o₂ := by
  subst hC; cases Fin.ext ho
  congr 1; funext i; exact hx i i rfl

lemma wirePermArithmeticCircuit_congr {ni no₁ no₂ : ℕ}
    {f₁ : Fin no₁ → Fin ni} {f₂ : Fin no₂ → Fin ni}
    (hno : no₁ = no₂)
    (hf : ∀ (k : ℕ) (h₁ : k < no₁) (h₂ : k < no₂), f₁ ⟨k, h₁⟩ = f₂ ⟨k, h₂⟩) :
    wirePermCircuit ni no₁ f₁ = wirePermCircuit ni no₂ f₂ := by
  subst hno
  congr 1
  funext ⟨k, hk⟩
  exact hf k hk hk

lemma shareParArrayArithmeticCircuit_congr (ni ho cnt : ℕ) (f₁ f₂ : Fin cnt → BoolCircuit)
    (h1_in : ∀ i, (f₁ i).numInputs = ni) (h1_out : ∀ i, (f₁ i).numOutputs = ho)
    (h2_in : ∀ i, (f₂ i).numInputs = ni) (h2_out : ∀ i, (f₂ i).numOutputs = ho)
    (hf : ∀ i, f₁ i = f₂ i) :
    shareParArrayCircuit ni ho cnt f₁ h1_in h1_out =
      shareParArrayCircuit ni ho cnt f₂ h2_in h2_out := by
  have hfeq : f₁ = f₂ := funext hf
  subst hfeq; rfl

private lemma composeCircuit_congr (A₁ A₂ B₁ B₂ : BoolCircuit)
    (w₁ : Fin B₁.numInputs → Fin A₁.numInputs ⊕ Fin A₁.numOutputs)
    (w₂ : Fin B₂.numInputs → Fin A₂.numInputs ⊕ Fin A₂.numOutputs)
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hw : ∀ (i1 : Fin B₁.numInputs) (i2 : Fin B₂.numInputs),
      i1.1 = i2.1 →
      (match w₁ i1 with
        | Sum.inl j => (0, j.1)
        | Sum.inr o => (1, o.1)) =
      (match w₂ i2 with
        | Sum.inl j => (0, j.1)
        | Sum.inr o => (1, o.1))) :
    composeCircuit A₁ B₁ w₁ = composeCircuit A₂ B₂ w₂ := by
  subst hA; subst hB
  have hweq : w₁ = w₂ := funext fun i => by
    have h := hw i i rfl
    cases h1 : w₁ i with
    | inl j1 =>
      cases h2 : w₂ i with
      | inl j2 =>
        rw [h1, h2] at h
        have h12 : j1 = j2 := Fin.ext (Prod.mk.inj h).2
        subst h12; rfl
      | inr o2 => rw [h1, h2] at h; cases h
    | inr o1 =>
      cases h2 : w₂ i with
      | inl j2 => rw [h1, h2] at h; cases h
      | inr o2 =>
        rw [h1, h2] at h
        have h12 : o1 = o2 := Fin.ext (Prod.mk.inj h).2
        subst h12; rfl
  subst hweq; rfl

private lemma shareParCircuit_congr (A₁ A₂ B₁ B₂ : BoolCircuit)
    (h1 : A₁.numInputs = B₁.numInputs) (h2 : A₂.numInputs = B₂.numInputs)
    (hA : A₁ = A₂) (hB : B₁ = B₂) :
    shareParCircuit A₁ B₁ h1 = shareParCircuit A₂ B₂ h2 := by
  subst hA; subst hB; rfl

lemma bitsToInt_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) (v₁ : Fin n₁ → Bool) (v₂ : Fin n₂ → Bool)
    (hv : ∀ k (h₁ : k < n₁) (h₂ : k < n₂), v₁ ⟨k, h₁⟩ = v₂ ⟨k, h₂⟩) :
    bitsToInt v₁ = bitsToInt v₂ := by
  subst hn
  congr 1
  funext i
  exact hv i.1 i.2 i.2

private lemma isLogspaceComputableFn_ifLt {k : ℕ}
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

private lemma isLogspaceComputableFn_ifLe {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) := by
  have hite := isLogspaceComputableFn_ifLt rhs lhs fFalse fTrue hr hl hF hT
  have heq : (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) =
      fun n a => if rhs n a < lhs n a then fFalse n a else fTrue n a := by
    funext n a; by_cases h : lhs n a ≤ rhs n a <;> simp [h, show rhs n a < lhs n a ↔ ¬lhs n a ≤ rhs n a from not_le.symm]
  rwa [heq]

private lemma isLogspaceComputableFn_ifEq {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) := by
  have h1 := isLogspaceComputableFn_ifLe rhs lhs fTrue fFalse hr hl hT hF
  have h2 := isLogspaceComputableFn_ifLe lhs rhs (fun n a => if rhs n a ≤ lhs n a then fTrue n a else fFalse n a) fFalse hl hr h1 hF
  have heq : (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) =
      fun n a => if lhs n a ≤ rhs n a then (if rhs n a ≤ lhs n a then fTrue n a else fFalse n a) else fFalse n a := by
    funext n a; by_cases h1 : lhs n a ≤ rhs n a <;> by_cases h2 : rhs n a ≤ lhs n a <;>
      simp [h1, h2, show lhs n a = rhs n a ↔ lhs n a ≤ rhs n a ∧ rhs n a ≤ lhs n a from le_antisymm_iff]
  rwa [heq]

lemma composeCircuit_inr_id_hasParamDirectGen {k : ℕ}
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

lemma xorBitsCircuit_size (b : ℕ) : (xorBitsCircuit b).size = 12 * b := by
  dsimp only [xorBitsCircuit]
  rw [composeCircuit_size, composeCircuit_size, shareParCircuit_size, parCircuit_size,
    bitwiseOpCircuit_size, bitwiseOpCircuit_size, wirePermCircuit_size, bitwiseNotCircuit_size]
  ring

lemma xorBitsCircuit_circuitDepth (b : ℕ) : (xorBitsCircuit b).circuitDepth ≤ 5 := by
  dsimp only [xorBitsCircuit]
  let s1 := shareParCircuit (bitwiseOpCircuit b false) (bitwiseOpCircuit b true)
    ((bitwiseOpCircuit_numInputs b false).trans (bitwiseOpCircuit_numInputs b true).symm)
  let p2 := parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b)
  let s2 := composeCircuit s1 p2 (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by
      dsimp only [p2]; rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
    dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
    exact hi⟩)
  have h1 := bitwiseOpCircuit_circuitDepth b false
  have h2 := bitwiseOpCircuit_circuitDepth b true
  have h3 : (wirePermCircuit b b id).circuitDepth ≤ 1 := by
    rw [wirePermCircuit_circuitDepth]; decide
  have h4 := bitwiseNotCircuit_circuitDepth b
  have hs1 : s1.circuitDepth ≤ 1 :=
    le_trans (shareParCircuit_circuitDepth _ _ _) (max_le h1 h2)
  have hp : p2.circuitDepth ≤ 1 :=
    le_trans (parCircuit_circuitDepth _ _) (max_le h3 h4)
  have hs2 : s2.circuitDepth ≤ 3 := by
    have hle := composeCircuit_circuitDepth_le s1 p2 (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [p2]; rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
      dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact hi⟩)
    dsimp only [s2]
    omega
  have htop := composeCircuit_circuitDepth_le s2 (bitwiseOpCircuit b true) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
    dsimp only [s2, p2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs, wirePermCircuit_numOutputs,
      bitwiseNotCircuit_numOutputs]; omega⟩)
  have h5 := bitwiseOpCircuit_circuitDepth b true
  change (composeCircuit s2 (bitwiseOpCircuit b true) _).circuitDepth ≤ 5
  omega

lemma xorBitsCircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => xorBitsCircuit (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hs1 : HasParamDirectCircuitGen k (fun n p =>
      shareParCircuit (bitwiseOpCircuit (b n p) false) (bitwiseOpCircuit (b n p) true)
        ((bitwiseOpCircuit_numInputs (b n p) false).trans (bitwiseOpCircuit_numInputs (b n p) true).symm)) :=
    shareParCircuit_preserve_paramDirectGen _ _ _ (bitwiseOpCircuit_hasParamDirectGen b false hb)
      (bitwiseOpCircuit_hasParamDirectGen b true hb)
  have hwp : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (b n p) (b n p) id) :=
    wirePermCircuit_hasParamDirectGen b b (fun _ _ i => i) hb hb
      (isLogspaceComputableFn_congr (fun n a => by
        dsimp only
        by_cases h : a (Fin.last k) < b n fun i => a i.castSucc <;> simp [h])
        (isLogspaceComputableFn_ifLt _ _ _ _ (cl.2.1 _ (Fin.last k)) (isLogspaceComputableFn_weakenLast hb)
          (cl.2.1 _ (Fin.last k)) (cl.1 _ 0)))
  have hp2 : HasParamDirectCircuitGen k (fun n p => parCircuit (wirePermCircuit (b n p) (b n p) id) (bitwiseNotCircuit (b n p))) :=
    parCircuit_preserve_paramDirectGen _ _ hwp (bitwiseNotCircuit_hasParamDirectGen b hb)
  have hs2 : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit
        (shareParCircuit (bitwiseOpCircuit (b n p) false) (bitwiseOpCircuit (b n p) true)
          ((bitwiseOpCircuit_numInputs (b n p) false).trans (bitwiseOpCircuit_numInputs (b n p) true).symm))
        (parCircuit (wirePermCircuit (b n p) (b n p) id) (bitwiseNotCircuit (b n p)))
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < b n p + b n p := Nat.lt_of_lt_of_eq i.2 (by
            rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
          rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
          exact hi⟩)) :=
    composeCircuit_inr_id_hasParamDirectGen _ _ hs1 hp2 _
  exact composeCircuit_inr_id_hasParamDirectGen _ _ hs2 (bitwiseOpCircuit_hasParamDirectGen b true hb) _

lemma arithmeticCircuit_eval_congr {C₁ C₂ : BoolCircuit} (h : C₁ = C₂)
    (x₁ : Fin C₁.numInputs → Bool) (x₂ : Fin C₂.numInputs → Bool)
    (hx : ∀ (i : ℕ) (h1 : i < C₁.numInputs) (h2 : i < C₂.numInputs), x₁ ⟨i, h1⟩ = x₂ ⟨i, h2⟩)
    (o₁ : Fin C₁.numOutputs) (o₂ : Fin C₂.numOutputs) (ho : o₁.1 = o₂.1) :
    C₁.eval x₁ o₁ = C₂.eval x₂ o₂ := by
  subst h
  have hxo : x₁ = x₂ := funext fun i => hx i.1 i.2 i.2
  have hoo : o₁ = o₂ := Fin.ext ho
  subst hxo; subst hoo; rfl

lemma xorBitsCircuit_eval (b : ℕ) (x : Fin (xorBitsCircuit b).numInputs → Bool)
    (o : Fin (xorBitsCircuit b).numOutputs) :
    (xorBitsCircuit b).eval x o =
      xor (x ⟨o.1, by simp; omega⟩) (x ⟨b + o.1, by simp; omega⟩) := by
  let s1 := shareParCircuit (bitwiseOpCircuit b false) (bitwiseOpCircuit b true)
    ((bitwiseOpCircuit_numInputs b false).trans (bitwiseOpCircuit_numInputs b true).symm)
  let s2 := composeCircuit s1 (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b))
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by
        rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
      dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact hi⟩)
  let x1 : Fin s1.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by
    dsimp only [s1]; rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]; rfl)⟩
  have hs2_eval : ∀ (o2 : Fin s2.numOutputs),
      s2.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [s2, s1]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]; rfl)⟩) o2 =
      if h : o2.1 < b then (x ⟨o2.1, by rw [xorBitsCircuit_numInputs]; omega⟩ || x ⟨b + o2.1, by rw [xorBitsCircuit_numInputs]; omega⟩)
      else !(x ⟨o2.1 - b, by
        have ho2 : o2.1 < b + b := Nat.lt_of_lt_of_eq o2.2 (by
          dsimp only [s2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs, wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs])
        rw [xorBitsCircuit_numInputs]; omega⟩ && x ⟨b + (o2.1 - b), by
        have ho2 : o2.1 < b + b := Nat.lt_of_lt_of_eq o2.2 (by
          dsimp only [s2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs, wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs])
        rw [xorBitsCircuit_numInputs]; omega⟩) := by
    intro o2
    have ho2 : o2.1 < b + b := Nat.lt_of_lt_of_eq o2.2 (by
      dsimp only [s2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs, wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs])
    let w2 : Fin (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b)).numInputs →
        Fin s1.numInputs ⊕ Fin s1.numOutputs := fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by
        rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
      dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact hi⟩
    have heq2 : s2 = composeCircuit s1 (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b)) w2 := rfl
    have h_out : (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b)).numOutputs = b + b := by
      rw [parCircuit_numOutputs, wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs]
    have hce := composeCircuit_eval s1 (parCircuit (wirePermCircuit b b id) (bitwiseNotCircuit b)) w2 x1
      ⟨o2.1, Nat.lt_of_lt_of_eq ho2 h_out.symm⟩
    refine (arithmeticCircuit_eval_congr heq2 _ x1 (fun _ _ _ => rfl) o2
      ⟨o2.1, Nat.lt_of_lt_of_eq ho2 h_out.symm⟩ rfl).trans (hce.trans ?_)
    rw [parCircuit_eval]
    have hs1_out : s1.numOutputs = b + b := by
      dsimp only [s1]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
    have hs1_in : s1.numInputs = 2 * b := by
      dsimp only [s1]; rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]
    by_cases hlt : o2.1 < b
    · have hlt' : o2.1 < (wirePermCircuit b b id).numOutputs := hlt
      rw [dif_pos hlt, dif_pos hlt', wirePermCircuit_eval]
      dsimp only [w2]
      have h_lt_false : o2.1 < (bitwiseOpCircuit b false).numOutputs := by
        rw [bitwiseOpCircuit_numOutputs]; exact hlt
      have hs1e := shareParCircuit_eval (bitwiseOpCircuit b false) (bitwiseOpCircuit b true)
        ((bitwiseOpCircuit_numInputs b false).trans (bitwiseOpCircuit_numInputs b true).symm)
        x1 ⟨o2.1, Nat.lt_of_lt_of_eq (by omega) hs1_out.symm⟩
      refine (arithmeticCircuit_eval_congr rfl _ x1 (fun _ _ _ => rfl) _ _ rfl).trans (hs1e.trans ?_)
      rw [dif_pos h_lt_false]
      refine (arithmeticCircuit_eval_congr rfl _
        (fun i => x1 ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans hs1_in.symm)⟩)
        (fun _ _ _ => rfl) _ ⟨o2.1, h_lt_false⟩ rfl).trans ?_
      rw [bitwiseOpCircuit_eval, if_neg (by decide)]
    · have hlt' : ¬ o2.1 < (wirePermCircuit b b id).numOutputs := hlt
      rw [dif_neg hlt, dif_neg hlt', bitwiseNotCircuit_eval]
      dsimp only [w2]
      have h1_not : ¬ (b + (o2.1 - b) < (bitwiseOpCircuit b false).numOutputs) := by
        rw [bitwiseOpCircuit_numOutputs]; omega
      have hs1e := shareParCircuit_eval (bitwiseOpCircuit b false) (bitwiseOpCircuit b true)
        ((bitwiseOpCircuit_numInputs b false).trans (bitwiseOpCircuit_numInputs b true).symm)
        x1 ⟨b + (o2.1 - b), Nat.lt_of_lt_of_eq (by omega) hs1_out.symm⟩
      refine congrArg not ((arithmeticCircuit_eval_congr rfl _ x1 (fun _ _ _ => rfl) _
        ⟨b + (o2.1 - b), Nat.lt_of_lt_of_eq (by omega) hs1_out.symm⟩
        (by dsimp only [id]; rw [wirePermCircuit_numInputs, wirePermCircuit_numOutputs])).trans (hs1e.trans ?_))
      rw [dif_neg h1_not]
      refine (arithmeticCircuit_eval_congr rfl _
        (fun i => x1 ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b true).trans hs1_in.symm)⟩)
        (fun _ _ _ => rfl) _ ⟨o2.1 - b, by rw [bitwiseOpCircuit_numOutputs]; omega⟩ (by
          dsimp only; rw [bitwiseOpCircuit_numOutputs]; omega)).trans ?_
      rw [bitwiseOpCircuit_eval, if_pos rfl]
  have heq : xorBitsCircuit b = composeCircuit s2 (bitwiseOpCircuit b true)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
        dsimp only [s2]; rw [composeCircuit_numOutputs, parCircuit_numOutputs,
          wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs, ← two_mul]
        exact hi⟩) := rfl
  have ho_b : o.1 < b := Nat.lt_of_lt_of_eq o.2 (xorBitsCircuit_numOutputs b)
  refine (arithmeticCircuit_eval_congr heq _ (fun (i : Fin s2.numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by
    dsimp only [s2, s1]
    rw [composeCircuit_numInputs, shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]; rfl)⟩)
    (fun _ _ _ => rfl) o (⟨o.1, Nat.lt_of_lt_of_eq o.2 (by rw [xorBitsCircuit_numOutputs, bitwiseOpCircuit_numOutputs])⟩ :
      Fin (bitwiseOpCircuit b true).numOutputs) rfl).trans ?_
  rw [composeCircuit_eval, bitwiseOpCircuit_eval, if_pos rfl]
  dsimp only
  rw [hs2_eval, hs2_eval]
  have hb_no : ¬ (b + o.1 < b) := by omega
  simp only [dif_pos ho_b, dif_neg hb_no, Nat.add_sub_cancel_left]
  cases x ⟨o.1, by simp; omega⟩ <;> cases x ⟨b + o.1, by simp; omega⟩ <;> rfl


private lemma isLogspaceComputableFn_min {k : ℕ}
    (f g : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => min (f n a) (g n a)) := by
  have h := isLogspaceComputableFn_ifLe f g f g hf hg hf hg
  have heq : (fun n a => min (f n a) (g n a)) = fun n a => if f n a ≤ g n a then f n a else g n a := by
    funext n a; simp [min_def]
  rwa [heq]


private lemma hasParamDirectCircuitGen_congr {k : ℕ} {C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit}
    (h : ∀ n p, C₁ n p = C₂ n p) (h1 : HasParamDirectCircuitGen k C₁) :
    HasParamDirectCircuitGen k C₂ := by
  have heq : C₁ = C₂ := funext fun n => funext (h n)
  rwa [← heq]


def rippleCarry {b : ℕ} (a y : Fin b → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if hk : k < b then
      (a ⟨k, hk⟩ && y ⟨k, hk⟩) || ((a ⟨k, hk⟩ || y ⟨k, hk⟩) && rippleCarry a y k)
    else false

private lemma rippleCarry_iff_exists {b : ℕ} (a y : Fin b → Bool) (i : ℕ) (hi : i ≤ b) :
    rippleCarry a y i = true ↔
      ∃ j : Fin i, (a ⟨j.1, by omega⟩ && y ⟨j.1, by omega⟩) = true ∧
        ∀ t : Fin (i - j.1), t.1 ≠ 0 →
          (a ⟨j.1 + t.1, by omega⟩ || y ⟨j.1 + t.1, by omega⟩) = true := by
  induction i with
  | zero =>
    simp only [rippleCarry, Bool.false_eq_true, false_iff, not_exists]
    intro j; exact Fin.elim0 j
  | succ i ih =>
    have hi_le : i ≤ b := Nat.le_of_succ_le hi
    have hlt : i < b := hi
    simp only [rippleCarry, dif_pos hlt, Bool.or_eq_true, Bool.and_eq_true, ih hi_le]
    constructor
    · rintro (hgi | ⟨hpi, ⟨j, hgj, hpall⟩⟩)
      · refine ⟨⟨i, Nat.lt_succ_self i⟩, hgi, fun t ht => ?_⟩
        have htlt := t.isLt; dsimp only at htlt; omega
      · refine ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hgj, fun t ht => ?_⟩
        have htlt := t.isLt; dsimp only at htlt
        by_cases hlast : j.1 + t.1 = i
        · have : (⟨j.1 + t.1, by omega⟩ : Fin b) = ⟨i, hlt⟩ := Fin.ext hlast
          simpa [this] using hpi
        · have ht_lt : t.1 < i - j.1 := by omega
          exact hpall ⟨t.1, ht_lt⟩ ht
    · rintro ⟨j, hgj, hpall⟩
      have hjlt := j.isLt
      by_cases hj : j.1 = i
      · left; have : (⟨j.1, by omega⟩ : Fin b) = ⟨i, hlt⟩ := Fin.ext hj; simpa [this] using hgj
      · right
        have hj_lt : j.1 < i := by omega
        have hi_sub : i - j.1 < i + 1 - j.1 := by omega
        have hpi := hpall ⟨i - j.1, hi_sub⟩ (by dsimp only; omega)
        have hieq : (⟨j.1 + (i - j.1), by omega⟩ : Fin b) = ⟨i, hlt⟩ := Fin.ext (by dsimp only; omega)
        rw [hieq] at hpi
        refine ⟨hpi, ⟨⟨j.1, hj_lt⟩, hgj, fun t ht => ?_⟩⟩
        have htlt : t.1 < i - j.1 := Nat.lt_of_lt_of_eq t.isLt (by dsimp)
        simpa using hpall ⟨t.1, by omega⟩ ht


private lemma rippleCarry_add_sum {b : ℕ} (a y : Fin b → Bool) :
    ∀ n (hn : n ≤ b),
      (∑ i : Fin n, if xor (xor (a ⟨i.1, by omega⟩) (y ⟨i.1, by omega⟩)) (rippleCarry a y i.1)
        then 2 ^ i.1 else 0) + (if rippleCarry a y n then 2 ^ n else 0) =
      (∑ i : Fin n, if a ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
      (∑ i : Fin n, if y ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [rippleCarry]
  | succ n ih =>
    intro hn
    have ih' := ih (Nat.le_of_succ_le hn)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : n < b := hn
    have hrc : rippleCarry a y (n + 1) =
        ((a ⟨n, hlt⟩ && y ⟨n, hlt⟩) || ((a ⟨n, hlt⟩ || y ⟨n, hlt⟩) && rippleCarry a y n)) := by
      simp [rippleCarry, hlt]
    cases ha : a ⟨n, hlt⟩ <;> cases hy : y ⟨n, hlt⟩ <;> cases hcin : rippleCarry a y n <;>
      simp [hrc, ha, hy, hcin, pow_succ] at ih' ⊢ <;> omega

private def claGpXor (b : ℕ) : BoolCircuit :=
  shareParCircuit
    (shareParCircuit (bitwiseOpCircuit b true) (bitwiseOpCircuit b false)
      ((bitwiseOpCircuit_numInputs b true).trans (bitwiseOpCircuit_numInputs b false).symm))
    (xorBitsCircuit b)
    (by rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs])

@[simp] private lemma claGpXor_numInputs (b : ℕ) : (claGpXor b).numInputs = 2 * b := by
  dsimp only [claGpXor]
  rw [shareParCircuit_numInputs, shareParCircuit_numInputs, bitwiseOpCircuit_numInputs]

@[simp] private lemma claGpXor_numOutputs (b : ℕ) : (claGpXor b).numOutputs = 3 * b := by
  dsimp only [claGpXor]
  rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs,
    bitwiseOpCircuit_numOutputs, xorBitsCircuit_numOutputs]
  omega

private def claCarryTerm (b : ℕ) (i : Fin (b + 1)) (j : Fin i.1) : BoolCircuit :=
  composeCircuit (wirePermCircuit (3 * b) (i.1 - j.1) (fun t =>
    if t.1 = 0 then ⟨j.1, by omega⟩
    else ⟨b + j.1 + t.1, by omega⟩))
    (balancedBoolTreeCircuit (i.1 - j.1) false)
    (fun t => Sum.inr ⟨t.1, by
      rw [wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩)

@[simp] private lemma claCarryTerm_numInputs (b : ℕ) (i : Fin (b + 1)) (j : Fin i.1) :
    (claCarryTerm b i j).numInputs = 3 * b := by
  dsimp only [claCarryTerm]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]

@[simp] private lemma claCarryTerm_numOutputs (b : ℕ) (i : Fin (b + 1)) (j : Fin i.1) :
    (claCarryTerm b i j).numOutputs = 1 := by
  dsimp only [claCarryTerm]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]

private def claCarryBit (b : ℕ) (i : Fin (b + 1)) : BoolCircuit :=
  if hi0 : i.1 = 0 then constCircuit (3 * b) 1 (fun _ => false)
  else
    let allTerms := shareParArrayCircuit (3 * b) 1 i.1 (claCarryTerm b i)
      (claCarryTerm_numInputs b i) (claCarryTerm_numOutputs b i)
    composeCircuit allTerms (balancedBoolTreeCircuit i.1 true)
      (fun t => Sum.inr ⟨t.1, by
        have ht : t.1 < i.1 := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs i.1 true)
        dsimp only [allTerms]; rw [shareParArrayCircuit_numOutputs, mul_one]; exact ht⟩)

@[simp] private lemma claCarryBit_numInputs (b : ℕ) (i : Fin (b + 1)) :
    (claCarryBit b i).numInputs = 3 * b := by
  dsimp only [claCarryBit]
  by_cases hi0 : i.1 = 0
  · rw [dif_pos hi0, constCircuit_numInputs]
  · rw [dif_neg hi0, composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] private lemma claCarryBit_numOutputs (b : ℕ) (i : Fin (b + 1)) :
    (claCarryBit b i).numOutputs = 1 := by
  dsimp only [claCarryBit]
  by_cases hi0 : i.1 = 0
  · rw [dif_pos hi0, constCircuit_numOutputs]
  · rw [dif_neg hi0, composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]

private def claCarries (b : ℕ) : BoolCircuit :=
  shareParArrayCircuit (3 * b) 1 (b + 1) (claCarryBit b)
    (claCarryBit_numInputs b) (claCarryBit_numOutputs b)

@[simp] private lemma claCarries_numInputs (b : ℕ) : (claCarries b).numInputs = 3 * b :=
  shareParArrayCircuit_numInputs _ _ _ _ _ _

@[simp] private lemma claCarries_numOutputs (b : ℕ) : (claCarries b).numOutputs = b + 1 := by
  dsimp only [claCarries]; rw [shareParArrayCircuit_numOutputs, mul_one]

private def claStage2 (b : ℕ) : BoolCircuit :=
  let carriesAndXor := shareParCircuit
    (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)) (claCarries b)
    ((wirePermCircuit_numInputs _ _ _).trans (claCarries_numInputs b).symm)
  composeCircuit (claGpXor b) carriesAndXor (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [carriesAndXor]; rw [shareParCircuit_numInputs, wirePermCircuit_numInputs])
      rw [claGpXor_numOutputs]
      exact hi⟩)

@[simp] private lemma claStage2_numInputs (b : ℕ) : (claStage2 b).numInputs = 2 * b := by
  dsimp only [claStage2]; rw [composeCircuit_numInputs, claGpXor_numInputs]

@[simp] private lemma claStage2_numOutputs (b : ℕ) : (claStage2 b).numOutputs = 2 * b + 1 := by
  dsimp only [claStage2]
  rw [composeCircuit_numOutputs, shareParCircuit_numOutputs, wirePermCircuit_numOutputs,
    claCarries_numOutputs]
  omega

private lemma claGpXor_eval (b : ℕ) (x : Fin (2 * b) → Bool)
    (idx : Fin (claGpXor b).numOutputs) :
    let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
    (claGpXor b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claGpXor_numInputs b)⟩) idx =
      if h1 : idx.1 < b then a ⟨idx.1, h1⟩ && y ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * b then a ⟨idx.1 - b, by omega⟩ || y ⟨idx.1 - b, by omega⟩
      else xor (a ⟨idx.1 - 2 * b, by have := Nat.lt_of_lt_of_eq idx.2 (claGpXor_numOutputs b); omega⟩)
               (y ⟨idx.1 - 2 * b, by have := Nat.lt_of_lt_of_eq idx.2 (claGpXor_numOutputs b); omega⟩) := by
  intro a y
  let leftGp := shareParCircuit (bitwiseOpCircuit b true) (bitwiseOpCircuit b false)
    ((bitwiseOpCircuit_numInputs b true).trans (bitwiseOpCircuit_numInputs b false).symm)
  let fullGp := shareParCircuit leftGp (xorBitsCircuit b)
    (by dsimp only [leftGp]; rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs])
  have heq : claGpXor b = fullGp := rfl
  have hlt_out : fullGp.numOutputs = 3 * b := by
    dsimp only [fullGp, leftGp]
    rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs,
      bitwiseOpCircuit_numOutputs, xorBitsCircuit_numOutputs]; omega
  refine (arithmeticCircuit_eval_congr heq _
    (fun (i : Fin fullGp.numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by
      dsimp only [fullGp, leftGp]; rw [shareParCircuit_numInputs, shareParCircuit_numInputs, bitwiseOpCircuit_numInputs])⟩)
    (fun _ _ _ => rfl) idx ⟨idx.1, by rw [hlt_out]; exact Nat.lt_of_lt_of_eq idx.2 (claGpXor_numOutputs b)⟩ rfl).trans ?_
  dsimp only [fullGp]
  rw [shareParCircuit_eval]
  have hlt_left : leftGp.numOutputs = b + b := by
    dsimp only [leftGp]; rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
  by_cases h12 : idx.1 < 2 * b
  · have h12' : idx.1 < leftGp.numOutputs := by rw [hlt_left]; omega
    rw [dif_pos h12']
    refine (arithmeticCircuit_eval_congr rfl _
      (fun (i : Fin leftGp.numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [leftGp]; rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) ⟨idx.1, h12'⟩ ⟨idx.1, h12'⟩ rfl).trans ?_
    dsimp only [leftGp]
    rw [shareParCircuit_eval]
    by_cases h1 : idx.1 < b
    · have h1' : idx.1 < (bitwiseOpCircuit b true).numOutputs := h1
      rw [dif_pos h1', dif_pos h1]
      refine (arithmeticCircuit_eval_congr rfl _
        (fun (i : Fin (bitwiseOpCircuit b true).numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩)
        (fun _ _ _ => rfl) ⟨idx.1, h1'⟩ ⟨idx.1, h1⟩ rfl).trans ?_
      rw [bitwiseOpCircuit_eval]; simp [a, y]
    · have h1' : ¬ idx.1 < (bitwiseOpCircuit b true).numOutputs := h1
      rw [dif_neg h1', dif_neg h1, dif_pos h12]
      refine (arithmeticCircuit_eval_congr rfl _
        (fun (i : Fin (bitwiseOpCircuit b false).numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b false)⟩)
        (fun _ _ _ => rfl) _ ⟨idx.1 - b, by rw [bitwiseOpCircuit_numOutputs]; omega⟩ rfl).trans ?_
      rw [bitwiseOpCircuit_eval]; simp [a, y]
  · have h12' : ¬ idx.1 < leftGp.numOutputs := by rw [hlt_left]; omega
    have h1 : ¬ idx.1 < b := by omega
    rw [dif_neg h12', dif_neg h1, dif_neg h12]
    refine (arithmeticCircuit_eval_congr rfl _
      (fun (i : Fin (xorBitsCircuit b).numInputs) => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b)⟩)
      (fun _ _ _ => rfl) _ ⟨idx.1 - 2 * b, by rw [xorBitsCircuit_numOutputs]; have := Nat.lt_of_lt_of_eq idx.2 (claGpXor_numOutputs b); omega⟩
      (by simp only [hlt_left, ← two_mul])).trans ?_
    rw [xorBitsCircuit_eval]

private lemma claCarryTerm_eval (b : ℕ) (gpVal : Fin (3 * b) → Bool)
    (i : Fin (b + 1)) (j : Fin i.1) (o : Fin (claCarryTerm b i j).numOutputs) :
    (claCarryTerm b i j).eval (fun t => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (claCarryTerm_numInputs b i j)⟩) o = true ↔
      ∀ s : Fin (i.1 - j.1),
        (if s.1 = 0 then gpVal ⟨j.1, by have := i.2; omega⟩ else gpVal ⟨b + j.1 + s.1, by have := i.2; omega⟩) = true := by
  have ho0 : o.1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq o.2 (claCarryTerm_numOutputs b i j))
  let wp := wirePermCircuit (3 * b) (i.1 - j.1) (fun t =>
    if t.1 = 0 then ⟨j.1, by have := i.2; omega⟩ else ⟨b + j.1 + t.1, by have := i.2; omega⟩)
  have heq : claCarryTerm b i j = composeCircuit wp (balancedBoolTreeCircuit (i.1 - j.1) false)
      (fun t => Sum.inr ⟨t.1, by
        rw [wirePermCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩) := rfl
  let oTree : Fin (balancedBoolTreeCircuit (i.1 - j.1) false).numOutputs :=
    ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; exact Nat.one_pos⟩
  refine (Iff.of_eq (congrArg (· = true) (arithmeticCircuit_eval_congr heq _
    (fun (t : Fin wp.numInputs) => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (wirePermCircuit_numInputs _ _ _)⟩)
    (fun _ _ _ => rfl) o oTree ho0))).trans ?_
  rw [composeCircuit_eval, balancedBoolTreeCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h s
    have hs := h ⟨s.1, by rw [balancedBoolTreeCircuit_numInputs]; exact s.2⟩
    dsimp only [wp] at hs
    rw [wirePermCircuit_eval] at hs
    by_cases hs0 : s.1 = 0
    · simpa [hs0] using hs
    · simpa [hs0] using hs
  · intro h s
    have hs_lt : s.1 < i.1 - j.1 := Nat.lt_of_lt_of_eq s.2 (balancedBoolTreeCircuit_numInputs _ _)
    dsimp only [wp]
    rw [wirePermCircuit_eval]
    have hs := h ⟨s.1, hs_lt⟩
    by_cases hs0 : s.1 = 0
    · simpa [hs0] using hs
    · simpa [hs0] using hs

private lemma claCarryBit_eval (b : ℕ) (a y : Fin b → Bool) (gpVal : Fin (3 * b) → Bool)
    (hgp_lt : ∀ idx (h : idx < b), gpVal ⟨idx, by omega⟩ = (a ⟨idx, h⟩ && y ⟨idx, h⟩))
    (hgp_mid : ∀ idx (h : b ≤ idx ∧ idx < 2 * b), gpVal ⟨idx, by omega⟩ = (a ⟨idx - b, by omega⟩ || y ⟨idx - b, by omega⟩))
    (i : Fin (b + 1)) (o : Fin (claCarryBit b i).numOutputs) :
    (claCarryBit b i).eval (fun t => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (claCarryBit_numInputs b i)⟩) o =
      rippleCarry a y i.1 := by
  have ho0 : o.1 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq o.2 (claCarryBit_numOutputs b i))
  by_cases hi0 : i.1 = 0
  · have heq : claCarryBit b i = constCircuit (3 * b) 1 (fun _ => false) := by
      dsimp only [claCarryBit]; rw [dif_pos hi0]
    refine (arithmeticCircuit_eval_congr heq _ (fun t => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (constCircuit_numInputs _ _ _)⟩)
      (fun _ _ _ => rfl) o ⟨0, by rw [constCircuit_numOutputs]; exact Nat.one_pos⟩ ho0).trans ?_
    simp only [constCircuit_eval, hi0, rippleCarry]
  · let allT := shareParArrayCircuit (3 * b) 1 i.1 (claCarryTerm b i) (claCarryTerm_numInputs b i) (claCarryTerm_numOutputs b i)
    have heq : claCarryBit b i = composeCircuit allT (balancedBoolTreeCircuit i.1 true)
        (fun t => Sum.inr ⟨t.1, by
          have ht : t.1 < i.1 := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs i.1 true)
          dsimp only [allT]; rw [shareParArrayCircuit_numOutputs, mul_one]; exact ht⟩) := by
      dsimp only [claCarryBit]; rw [dif_neg hi0]
    refine (arithmeticCircuit_eval_congr heq _
      (fun (t : Fin allT.numInputs) => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)⟩)
      (fun _ _ _ => rfl) o
      (⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; exact Nat.one_pos⟩ : Fin (balancedBoolTreeCircuit i.1 true).numOutputs)
      ho0).trans ?_
    rw [Bool.eq_iff_iff, composeCircuit_eval, balancedBoolTreeCircuit_eval, rippleCarry_iff_exists _ _ _ (by omega)]
    simp only [↓reduceIte]
    constructor
    · rintro ⟨t, ht⟩
      have ht_lt : t.1 < i.1 := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs i.1 true)
      dsimp only [allT] at ht
      rw [shareParArrayCircuit_eval] at ht
      let j0 : Fin i.1 := ⟨t.1 / 1, by simp [ht_lt]⟩
      have hterm_all := (claCarryTerm_eval b gpVal i j0
        ⟨t.1 % 1, by rw [claCarryTerm_numOutputs, Nat.mod_one]; exact Nat.one_pos⟩).mp (by
          refine (Eq.symm ?_).trans ht
          exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      refine ⟨j0, ?_, ?_⟩
      · have hs0 := hterm_all ⟨0, Nat.sub_pos_of_lt j0.2⟩
        simp only [↓reduceIte] at hs0
        rw [hgp_lt j0.1 (by have := i.2; omega)] at hs0
        exact hs0
      · intro s hs0
        have hss := hterm_all ⟨s.1, s.2⟩
        rw [if_neg hs0] at hss
        have hslt := s.isLt
        have hi_le : i.1 ≤ b := Nat.lt_succ_iff.mp i.2
        rw [hgp_mid (b + j0.1 + s.1) ⟨by omega, by omega⟩] at hss
        have hsub : b + j0.1 + s.1 - b = j0.1 + s.1 := by omega
        simpa [hsub] using hss
    · rintro ⟨j, hgj, hpall⟩
      let t0 : Fin (balancedBoolTreeCircuit i.1 true).numInputs :=
        ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩
      refine ⟨t0, ?_⟩
      dsimp only [allT]
      rw [shareParArrayCircuit_eval]
      have hdiv : t0.1 / 1 = j.1 := by dsimp [t0]; exact Nat.div_one j.1
      let outIdx : Fin (claCarryTerm b i ⟨t0.1 / 1, by dsimp [t0]; simp [j.2]⟩).numOutputs :=
        ⟨t0.1 % 1, by rw [claCarryTerm_numOutputs, Nat.mod_one]; exact Nat.one_pos⟩
      refine (congrArg (· = true) (arithmeticCircuit_eval_congr (by simp [hdiv]) _
        (fun t => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (claCarryTerm_numInputs b i j)⟩)
        (fun _ _ _ => rfl) outIdx ⟨0, by rw [claCarryTerm_numOutputs]; exact Nat.one_pos⟩ (Nat.mod_one t0.1))).mpr ?_
      rw [claCarryTerm_eval]
      intro s
      have hi_le : i.1 ≤ b := Nat.lt_succ_iff.mp i.2
      have hslt := s.isLt
      by_cases hs0 : s.1 = 0
      · rw [if_pos hs0, hgp_lt j.1 (by omega)]
        exact hgj
      · rw [if_neg hs0, hgp_mid (b + j.1 + s.1) ⟨by omega, by omega⟩]
        have hsub : b + j.1 + s.1 - b = j.1 + s.1 := by omega
        simpa [hsub] using hpall s hs0

lemma claAddCircuit_eval_full (b : ℕ) (x : Fin (2 * b) → Bool) :
    let res := (claAddCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩)
    let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
    (∀ k : Fin b, res ⟨k.1, by simp⟩ = xor (xor (a k) (y k)) (rippleCarry a y k.1)) ∧
    res ⟨b, by simp⟩ = rippleCarry a y b := by
  intro res a y
  let x' : Fin (claAddCircuit b).numInputs → Bool :=
    fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩
  let gpVal : Fin (3 * b) → Bool := fun idx =>
    (claGpXor b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩)
      ⟨idx.1, by rw [claGpXor_numOutputs]; exact idx.2⟩
  have hgp_lt : ∀ idx (h : idx < b), gpVal ⟨idx, by omega⟩ = (a ⟨idx, h⟩ && y ⟨idx, h⟩) := fun idx h => by
    dsimp only [gpVal]
    have hge := claGpXor_eval b x ⟨idx, by rw [claGpXor_numOutputs]; omega⟩
    simpa [h] using hge
  have hgp_mid : ∀ idx (h : b ≤ idx ∧ idx < 2 * b),
      gpVal ⟨idx, by omega⟩ = (a ⟨idx - b, by omega⟩ || y ⟨idx - b, by omega⟩) := fun idx h => by
    dsimp only [gpVal]
    have hge := claGpXor_eval b x ⟨idx, by rw [claGpXor_numOutputs]; omega⟩
    have hn1 : ¬ idx < b := by omega
    have h2 : idx < 2 * b := h.2
    simpa [hn1, h2] using hge
  have hgp_hi : ∀ idx (h : 2 * b ≤ idx ∧ idx < 3 * b),
      gpVal ⟨idx, by omega⟩ = xor (a ⟨idx - 2 * b, by omega⟩) (y ⟨idx - 2 * b, by omega⟩) := fun idx h => by
    dsimp only [gpVal]
    have hge := claGpXor_eval b x ⟨idx, by rw [claGpXor_numOutputs]; omega⟩
    have hn1 : ¬ idx < b := by omega
    have hn2 : ¬ idx < 2 * b := by omega
    simpa [hn1, hn2] using hge
  have hcarry_eval : ∀ (i : Fin (b + 1)),
      (claCarries b).eval (fun idx => gpVal ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (claCarries_numInputs b)⟩)
        ⟨i.1, by rw [claCarries_numOutputs]; exact i.2⟩ = rippleCarry a y i.1 := by
    intro i
    dsimp only [claCarries]
    rw [shareParArrayCircuit_eval]
    have hdiv : i.1 / 1 = i.1 := Nat.div_one i.1
    have hcb := claCarryBit_eval b a y gpVal hgp_lt hgp_mid ⟨i.1 / 1, by simp [hdiv, i.2]⟩
      ⟨i.1 % 1, by rw [claCarryBit_numOutputs, Nat.mod_one]; exact Nat.one_pos⟩
    simpa [hdiv] using hcb
  have hstage2_eval : ∀ o : Fin (claStage2 b).numOutputs,
      (claStage2 b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩) o =
        if h : o.1 < b then xor (a ⟨o.1, h⟩) (y ⟨o.1, h⟩)
        else rippleCarry a y (o.1 - b) := by
    intro o
    have ho : o.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq o.2 (claStage2_numOutputs b)
    let cw := shareParCircuit (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)) (claCarries b)
      ((wirePermCircuit_numInputs _ _ _).trans (claCarries_numInputs b).symm)
    have heq : claStage2 b = composeCircuit (claGpXor b) cw (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (by
          dsimp only [cw]; rw [shareParCircuit_numInputs, wirePermCircuit_numInputs])
        rw [claGpXor_numOutputs]; exact hi⟩) := rfl
    have hout : cw.numOutputs = 2 * b + 1 := by
      dsimp only [cw]; rw [shareParCircuit_numOutputs, wirePermCircuit_numOutputs, claCarries_numOutputs]; omega
    refine (arithmeticCircuit_eval_congr heq _
      (fun (i : Fin (claGpXor b).numInputs) => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [claGpXor_numInputs, claAddCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) o (⟨o.1, by rw [hout]; exact ho⟩ : Fin cw.numOutputs) rfl).trans ?_
    rw [composeCircuit_eval]
    dsimp only [cw]
    rw [shareParCircuit_eval]
    have hwp_out : (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)).numOutputs = b :=
      wirePermCircuit_numOutputs _ _ _
    by_cases h : o.1 < b
    · have h' : o.1 < (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)).numOutputs := by
        rw [hwp_out]; exact h
      rw [dif_pos h, dif_pos h']
      refine (arithmeticCircuit_eval_congr rfl _
        (fun t => gpVal ⟨t.1, Nat.lt_of_lt_of_eq t.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => rfl) ⟨o.1, h'⟩ ⟨o.1, by rw [wirePermCircuit_numOutputs]; exact h⟩ rfl).trans ?_
      rw [wirePermCircuit_eval]
      have hhi := hgp_hi (2 * b + o.1) ⟨by omega, by omega⟩
      simpa [gpVal, Nat.add_sub_cancel_left] using hhi
    · have h' : ¬ o.1 < (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)).numOutputs := by
        rw [hwp_out]; exact h
      rw [dif_neg h, dif_neg h']
      have hc_eq := hcarry_eval ⟨o.1 - b, by omega⟩
      refine (arithmeticCircuit_eval_congr rfl _
        (fun idx => gpVal ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (claCarries_numInputs b)⟩)
        (fun _ _ _ => rfl) _ ⟨o.1 - b, by rw [claCarries_numOutputs]; omega⟩
        (by dsimp)).trans hc_eq
  let fx := parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)
  have heq_cla : claAddCircuit b = composeCircuit (claStage2 b) fx (fun i =>
      have hi2 : i.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [fx]; rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs])
      if hi : i.1 < b then Sum.inr ⟨i.1, by rw [claStage2_numOutputs]; omega⟩
      else if hi3 : i.1 < 2 * b then Sum.inr ⟨b + (i.1 - b), by rw [claStage2_numOutputs]; omega⟩
      else Sum.inr ⟨2 * b, by rw [claStage2_numOutputs]; omega⟩) := rfl
  have hout_cla : fx.numOutputs = b + 1 := by
    dsimp only [fx]; rw [parCircuit_numOutputs, xorBitsCircuit_numOutputs, wirePermCircuit_numOutputs]
  change (∀ k : Fin b, (claAddCircuit b).eval x' ⟨k.1, by simp⟩ =
      xor (xor (a k) (y k)) (rippleCarry a y k.1)) ∧
    (claAddCircuit b).eval x' ⟨b, by simp⟩ = rippleCarry a y b
  constructor
  · intro k
    refine (arithmeticCircuit_eval_congr heq_cla _
      (fun (i : Fin (claStage2 b).numInputs) => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [claStage2_numInputs, claAddCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) ⟨k.1, by simp⟩ (⟨k.1, by rw [hout_cla]; omega⟩ : Fin fx.numOutputs) rfl).trans ?_
    rw [composeCircuit_eval]
    dsimp only [fx]
    rw [parCircuit_eval]
    have hk : k.1 < (xorBitsCircuit b).numOutputs := by rw [xorBitsCircuit_numOutputs]; exact k.2
    rw [dif_pos hk, xorBitsCircuit_eval]
    have hlt_b : k.1 < b := k.2
    have hn_b : ¬ b + k.1 < b := by omega
    have hlt_2b : b + k.1 < 2 * b := by omega
    have hst1 := hstage2_eval ⟨k.1, by rw [claStage2_numOutputs]; omega⟩
    rw [dif_pos hlt_b] at hst1
    have hst2 := hstage2_eval ⟨b + k.1, by rw [claStage2_numOutputs]; omega⟩
    rw [dif_neg hn_b] at hst2
    simp only [Nat.add_sub_cancel_left] at hst2
    simp only [dif_pos hlt_b, dif_neg hn_b, dif_pos hlt_2b]
    have h1 : (claStage2 b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩)
        ⟨(⟨k.1, hk⟩ : Fin (xorBitsCircuit b).numOutputs).1, by dsimp only; rw [claStage2_numOutputs]; omega⟩ =
        xor (a k) (y k) :=
      (congrArg (fun idx => (claStage2 b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩) idx)
        (Fin.ext rfl)).trans hst1
    have hbk : b + k.1 < (xorBitsCircuit b).numInputs := by rw [xorBitsCircuit_numInputs]; omega
    have h2 : (claStage2 b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩)
        ⟨b + ((⟨b + k.1, hbk⟩ : Fin (xorBitsCircuit b).numInputs).1 - b),
          by dsimp only; rw [claStage2_numOutputs]; omega⟩ =
        rippleCarry a y k.1 :=
      (congrArg (fun idx => (claStage2 b).eval (fun i => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by simp)⟩) idx)
        (Fin.ext (by dsimp only; omega))).trans hst2
    exact congrArg₂ xor h1 h2
  · refine (arithmeticCircuit_eval_congr heq_cla _
      (fun (i : Fin (claStage2 b).numInputs) => x' ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [claStage2_numInputs, claAddCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) ⟨b, by simp⟩ (⟨b, by rw [hout_cla]; omega⟩ : Fin fx.numOutputs) rfl).trans ?_
    rw [composeCircuit_eval]
    dsimp only [fx]
    rw [parCircuit_eval]
    have hb : ¬ b < (xorBitsCircuit b).numOutputs := by rw [xorBitsCircuit_numOutputs]; omega
    rw [dif_neg hb, wirePermCircuit_eval]
    simp only [xorBitsCircuit_numOutputs, Nat.sub_self]
    have hst := hstage2_eval ⟨2 * b, by rw [claStage2_numOutputs]; omega⟩
    simpa [show ¬ 2 * b < b by omega, show 2 * b - b = b by omega] using hst

lemma claAddCircuit_size (b : ℕ) :
    (claAddCircuit b).size ≤ 6 * b ^ 3 + 22 * b ^ 2 + 46 * b + 7 := by
  have heq : claAddCircuit b = composeCircuit (claStage2 b)
      (parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)) (fun i =>
        have hi2 : i.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq i.2 (by
          rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs])
        if hi : i.1 < b then Sum.inr ⟨i.1, by rw [claStage2_numOutputs]; omega⟩
        else if hi3 : i.1 < 2 * b then Sum.inr ⟨b + (i.1 - b), by rw [claStage2_numOutputs]; omega⟩
        else Sum.inr ⟨2 * b, by rw [claStage2_numOutputs]; omega⟩) := rfl
  rw [heq, composeCircuit_size, parCircuit_size, xorBitsCircuit_size, wirePermCircuit_size]
  dsimp only [claStage2]
  rw [composeCircuit_size]
  dsimp only [claGpXor]
  rw [shareParCircuit_size, shareParCircuit_size, bitwiseOpCircuit_size, bitwiseOpCircuit_size,
    xorBitsCircuit_size, shareParCircuit_size, wirePermCircuit_size]
  dsimp only [claCarries]
  have hcarries : (shareParArrayCircuit (3 * b) 1 (b + 1) (claCarryBit b)
      (claCarryBit_numInputs b) (claCarryBit_numOutputs b)).size ≤
      (b + 1) * (b * (5 * b + 5) + 4 * b + 5) := by
    refine shareParArrayCircuit_size_le (3 * b) 1 (b + 1) (claCarryBit b) _ _ (b * (5 * b + 5) + 4 * b + 4) (fun i => ?_)
    dsimp only [claCarryBit]
    split_ifs with hi0
    · rw [constCircuit_size]; omega
    · rw [composeCircuit_size]
      have hall : (shareParArrayCircuit (3 * b) 1 i.1 (claCarryTerm b i)
          (claCarryTerm_numInputs b i) (claCarryTerm_numOutputs b i)).size ≤ i.1 * (5 * b + 5) := by
        refine shareParArrayCircuit_size_le (3 * b) 1 i.1 (claCarryTerm b i) _ _ (5 * b + 4) (fun j => ?_)
        dsimp only [claCarryTerm]
        rw [composeCircuit_size, wirePermCircuit_size]
        have hbt := balancedBoolTreeCircuit_size (i.1 - j.1) false
        omega
      have hbt := balancedBoolTreeCircuit_size i.1 true
      have hi_le : i.1 ≤ b := Nat.lt_succ_iff.mp i.2
      nlinarith
  nlinarith

lemma claAddCircuit_circuitDepth (b : ℕ) :
    (claAddCircuit b).circuitDepth ≤ 20 * Nat.log 2 (b + 2) := by
  have hlog2_2 : Nat.log 2 2 = 1 := by decide
  have hlog : 1 ≤ Nat.log 2 (b + 2) := by
    rw [← hlog2_2]; exact Nat.log_mono_right (by omega)
  have hgp : (claGpXor b).circuitDepth ≤ 5 := by
    dsimp only [claGpXor]
    refine (shareParCircuit_circuitDepth _ _ _).trans (max_le ?_ (xorBitsCircuit_circuitDepth b))
    exact (shareParCircuit_circuitDepth _ _ _).trans
      (max_le ((bitwiseOpCircuit_circuitDepth b true).trans (by omega))
        ((bitwiseOpCircuit_circuitDepth b false).trans (by omega)))
  have hcarries : (claCarries b).circuitDepth ≤ 2 * Nat.log 2 (b + 1) + 6 := by
    dsimp only [claCarries]
    refine shareParArrayCircuit_circuitDepth_le (3 * b) 1 (b + 1) (claCarryBit b)
      (claCarryBit_numInputs b) (claCarryBit_numOutputs b) (2 * Nat.log 2 (b + 1) + 6) (fun i => ?_)
    dsimp only [claCarryBit]
    split_ifs with hi0
    · rw [constCircuit_circuitDepth]; omega
    · refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
      have hall : (shareParArrayCircuit (3 * b) 1 i.1 (claCarryTerm b i)
          (claCarryTerm_numInputs b i) (claCarryTerm_numOutputs b i)).circuitDepth ≤ Nat.log 2 (b + 1) + 3 := by
        refine shareParArrayCircuit_circuitDepth_le (3 * b) 1 i.1 (claCarryTerm b i)
          (claCarryTerm_numInputs b i) (claCarryTerm_numOutputs b i) (Nat.log 2 (b + 1) + 3) (fun j => ?_)
        dsimp only [claCarryTerm]
        refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
        rw [wirePermCircuit_circuitDepth]
        have hbt := balancedBoolTreeCircuit_circuitDepth (i.1 - j.1) false
        have hlm : Nat.log 2 (i.1 - j.1 + 1) ≤ Nat.log 2 (b + 1) :=
          Nat.log_mono_right (by omega)
        omega
      have hbt := balancedBoolTreeCircuit_circuitDepth i.1 true
      have hlm : Nat.log 2 (i.1 + 1) ≤ Nat.log 2 (b + 1) :=
        Nat.log_mono_right (by have := i.2; omega)
      omega
  have hlog2 : Nat.log 2 (b + 1) ≤ Nat.log 2 (b + 2) := Nat.log_mono_right (by omega)
  have heq : claAddCircuit b = composeCircuit (claStage2 b)
      (parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)) (fun i =>
        have hi2 : i.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq i.2 (by
          rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs])
        if hi : i.1 < b then Sum.inr ⟨i.1, by rw [claStage2_numOutputs]; omega⟩
        else if hi3 : i.1 < 2 * b then Sum.inr ⟨b + (i.1 - b), by rw [claStage2_numOutputs]; omega⟩
        else Sum.inr ⟨2 * b, by rw [claStage2_numOutputs]; omega⟩) := rfl
  rw [heq]
  refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
  have hst2 : (claStage2 b).circuitDepth ≤ 2 * Nat.log 2 (b + 1) + 12 := by
    dsimp only [claStage2]
    refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
    have hcx : (shareParCircuit (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩))
        (claCarries b) ((wirePermCircuit_numInputs _ _ _).trans (claCarries_numInputs b).symm)).circuitDepth ≤
        2 * Nat.log 2 (b + 1) + 6 :=
      (shareParCircuit_circuitDepth _ _ _).trans (max_le (by rw [wirePermCircuit_circuitDepth]; omega) hcarries)
    omega
  have hfx : (parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)).circuitDepth ≤ 5 :=
    (parCircuit_circuitDepth _ _).trans (max_le (xorBitsCircuit_circuitDepth b) (by rw [wirePermCircuit_circuitDepth]; omega))
  have h18 : 18 ≤ 18 * Nat.log 2 (b + 2) := Nat.le_mul_of_pos_right 18 hlog
  omega

private lemma shareParArrayCircuit_congr_count {ni ho k1 k2 : ℕ} (hk : k1 = k2)
    (C1 : Fin k1 → BoolCircuit) (C2 : Fin k2 → BoolCircuit)
    (hni1 : ∀ i, (C1 i).numInputs = ni) (hho1 : ∀ i, (C1 i).numOutputs = ho)
    (hni2 : ∀ i, (C2 i).numInputs = ni) (hho2 : ∀ i, (C2 i).numOutputs = ho)
    (hC : ∀ (j1 : Fin k1) (j2 : Fin k2), j1.1 = j2.1 → C1 j1 = C2 j2) :
    shareParArrayCircuit ni ho k1 C1 hni1 hho1 = shareParArrayCircuit ni ho k2 C2 hni2 hho2 := by
  subst hk
  exact shareParArrayArithmeticCircuit_congr ni ho k1 C1 C2 hni1 hho1 hni2 hho2 (fun j => hC j j rfl)

private lemma claGpXor_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun b _ => claGpXor b) := by
  have hb0 : IsLogspaceComputableFn 0 (fun b _ => b) := isLogspaceComputableFn_closure.2.2.1 0
  have heq : ∀ (b : ℕ) (_ : Fin 0 → ℕ),
      shareParCircuit
        (shareParCircuit (bitwiseOpCircuit b true) (bitwiseOpCircuit b false)
          ((bitwiseOpCircuit_numInputs b true).trans (bitwiseOpCircuit_numInputs b false).symm))
        (xorBitsCircuit b)
        (by rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs]) =
      claGpXor b := fun _ _ => rfl
  refine hasParamDirectCircuitGen_congr heq ?_
  refine shareParCircuit_preserve_paramDirectGen _ _ _ ?_ (xorBitsCircuit_hasParamDirectGen _ hb0)
  exact shareParCircuit_preserve_paramDirectGen _ _ _
    (bitwiseOpCircuit_hasParamDirectGen _ true hb0)
    (bitwiseOpCircuit_hasParamDirectGen _ false hb0)

private lemma claCarries_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun b _ => claCarries b) := by
  let cl := isLogspaceComputableFn_closure
  have hb0 : IsLogspaceComputableFn 0 (fun b _ => b) := cl.2.2.1 0
  have hb1 : IsLogspaceComputableFn 1 (fun b _ => b) := isLogspaceComputableFn_weakenLast hb0
  have hb2 : IsLogspaceComputableFn 2 (fun b _ => b) := isLogspaceComputableFn_weakenLast hb1
  have h3b0 : IsLogspaceComputableFn 0 (fun b _ => 3 * b) := cl.2.2.2.2.2.1 0 _ _ (cl.1 0 3) hb0
  have h3b1 : IsLogspaceComputableFn 1 (fun b _ => 3 * b) := isLogspaceComputableFn_weakenLast h3b0
  have h3b2 : IsLogspaceComputableFn 2 (fun b _ => 3 * b) := isLogspaceComputableFn_weakenLast h3b1
  let termU : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun b p =>
    let ii := min (p 0) b
    let jj := if p 1 < ii then p 1 else 0
    let len := ii - jj
    composeCircuit
      (wirePermCircuit (3 * b) len (fun t =>
        if t.1 = 0 then ⟨jj, by
          have ht := t.isLt; dsimp only [len] at ht
          have hii : ii ≤ b := min_le_right _ _
          have hjj : jj < ii := by dsimp only [jj]; split_ifs <;> omega
          omega⟩
        else ⟨b + jj + t.1, by
          have ht := t.isLt; dsimp only [len] at ht
          have hii : ii ≤ b := min_le_right _ _
          have hjj : jj < ii := by dsimp only [jj]; split_ifs <;> omega
          omega⟩))
      (balancedBoolTreeCircuit len false)
      (fun t => Sum.inr ⟨t.1, by
        rw [wirePermCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩)
  have htermU : HasParamDirectCircuitGen 2 termU := by
    have hp0 : IsLogspaceComputableFn 2 (fun _ p => p 0) := cl.2.1 2 0
    have hp1 : IsLogspaceComputableFn 2 (fun _ p => p 1) := cl.2.1 2 1
    have hii : IsLogspaceComputableFn 2 (fun b p => min (p 0) b) := isLogspaceComputableFn_min _ _ hp0 hb2
    have hjj : IsLogspaceComputableFn 2 (fun b p => if p 1 < min (p 0) b then p 1 else 0) :=
      isLogspaceComputableFn_ifLt _ _ _ _ hp1 hii hp1 (cl.1 2 0)
    have hlen : IsLogspaceComputableFn 2 (fun b p => min (p 0) b - (if p 1 < min (p 0) b then p 1 else 0)) :=
      cl.2.2.2.2.1 2 _ _ hii hjj
    have hwp : HasParamDirectCircuitGen 2 (fun b p =>
        let ii := min (p 0) b
        let jj := if p 1 < ii then p 1 else 0
        let len := ii - jj
        wirePermCircuit (3 * b) len (fun t =>
          if t.1 = 0 then ⟨jj, by
            have ht := t.isLt; dsimp only [len] at ht
            have hii : ii ≤ b := min_le_right _ _
            have hjj : jj < ii := by dsimp only [jj]; split_ifs <;> omega
            omega⟩
          else ⟨b + jj + t.1, by
            have ht := t.isLt; dsimp only [len] at ht
            have hii : ii ≤ b := min_le_right _ _
            have hjj : jj < ii := by dsimp only [jj]; split_ifs <;> omega
            omega⟩)) := by
      refine wirePermCircuit_hasParamDirectGen _ _ _ h3b2 hlen ?_
      have ht : IsLogspaceComputableFn 3 (fun _ a => a (Fin.last 2)) := cl.2.1 3 (Fin.last 2)
      have hlen3 := isLogspaceComputableFn_weakenLast hlen
      have hjj3 := isLogspaceComputableFn_weakenLast hjj
      have hb3 := isLogspaceComputableFn_weakenLast hb2
      have hsum := cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hb3 hjj3) ht
      have hbody := isLogspaceComputableFn_ifEq _ _ _ _ ht (cl.1 3 0) hjj3 hsum
      refine isLogspaceComputableFn_congr (fun b a => ?_)
        (isLogspaceComputableFn_ifLt _ _ _ _ ht hlen3 hbody (cl.1 3 0))
      dsimp only
      by_cases hlt : a (Fin.last 2) <
          min (a (Fin.castSucc 0)) b -
            (if a (Fin.castSucc 1) < min (a (Fin.castSucc 0)) b then a (Fin.castSucc 1) else 0)
      · rw [dif_pos hlt, if_pos hlt]
        split_ifs <;> rfl
      · rw [dif_neg hlt, if_neg hlt]
    have hbt : HasParamDirectCircuitGen 2 (fun b p =>
        balancedBoolTreeCircuit (min (p 0) b - (if p 1 < min (p 0) b then p 1 else 0)) false) :=
      balancedBoolTreeCircuit_hasParamDirectGen _ false hlen
    exact composeCircuit_inr_id_hasParamDirectGen _ _ hwp hbt (fun b p t => by
      rw [wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _))
  let carryBitU : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun b p =>
    let ii := min (p 0) b
    if ii = 0 then constCircuit (3 * b) 1 (fun _ => false)
    else
      let allTerms := shareParArrayCircuit (3 * b) 1 ii (fun j => termU b (Fin.snoc p j.1))
        (fun j => by dsimp only [termU]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
        (fun j => by dsimp only [termU]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
      composeCircuit allTerms (balancedBoolTreeCircuit ii true)
        (fun t => Sum.inr ⟨t.1, by
          have ht : t.1 < ii := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs ii true)
          dsimp only [allTerms]; rw [shareParArrayCircuit_numOutputs, mul_one]; exact ht⟩)
  have hcarryBitU : HasParamDirectCircuitGen 1 carryBitU := by
    have hp0 : IsLogspaceComputableFn 1 (fun _ p => p 0) := cl.2.1 1 0
    have hii : IsLogspaceComputableFn 1 (fun b p => min (p 0) b) := isLogspaceComputableFn_min _ _ hp0 hb1
    have hconst : HasParamDirectCircuitGen 1 (fun b _ => constCircuit (3 * b) 1 (fun _ => false)) := by
      refine constCircuit_hasParamDirectGen _ _ _ h3b1 (cl.1 1 1) ?_
      refine isLogspaceComputableFn_congr (fun _ a => ?_) (cl.1 2 0)
      dsimp only
      by_cases hlt : a (Fin.last 1) < 1
      · simp
      · simp
    have hall : HasParamDirectCircuitGen 1 (fun b p =>
        shareParArrayCircuit (3 * b) 1 (min (p 0) b) (fun j => termU b (Fin.snoc p j.1))
          (fun j => by dsimp only [termU]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
          (fun j => by dsimp only [termU]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])) :=
      shareParArrayCircuit_preserve_paramDirectGen _ _ _ _ h3b1 (cl.1 1 1) hii htermU _ _
    have hcomp := composeCircuit_inr_id_hasParamDirectGen _ _ hall
      (balancedBoolTreeCircuit_hasParamDirectGen _ true hii)
      (fun b p t => by
        have ht : t.1 < min (p 0) b := Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ true)
        rw [shareParArrayCircuit_numOutputs, mul_one]; exact ht)
    exact hasParamDirectCircuitGen_ite _ _ _ hii hconst hcomp
  let carriesU : ℕ → (Fin 0 → ℕ) → BoolCircuit := fun b _ =>
    shareParArrayCircuit (3 * b) 1 (b + 1) (fun i => carryBitU b (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1))
      (fun i => by
        dsimp only [carryBitU]
        by_cases h : min ((Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1 : Fin 1 → ℕ) 0) b = 0
        · rw [if_pos h, constCircuit_numInputs]
        · rw [if_neg h, composeCircuit_numInputs, shareParArrayCircuit_numInputs])
      (fun i => by
        dsimp only [carryBitU]
        by_cases h : min ((Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1 : Fin 1 → ℕ) 0) b = 0
        · rw [if_pos h, constCircuit_numOutputs]
        · rw [if_neg h, composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
  have hcarriesU : HasParamDirectCircuitGen 0 carriesU :=
    shareParArrayCircuit_preserve_paramDirectGen _ _ _ _ h3b0 (cl.1 0 1)
      (cl.2.2.2.1 0 _ _ hb0 (cl.1 0 1)) hcarryBitU _ _
  have hcarries_eq : ∀ b (_ : Fin 0 → ℕ), carriesU b Fin.elim0 = claCarries b := by
    intro b _
    dsimp only [claCarries]
    refine shareParArrayArithmeticCircuit_congr (3 * b) 1 (b + 1) _ _ _ _ _ _ (fun i => ?_)
    have hi_le : i.1 ≤ b := Nat.lt_succ_iff.mp i.2
    have hsnoc0 : (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1 : Fin 1 → ℕ) 0 = i.1 := by
      change (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1 : Fin 1 → ℕ) (Fin.last 0) = i.1
      rw [Fin.snoc_last]
    dsimp only [carryBitU, claCarryBit]
    simp only [hsnoc0, min_eq_left hi_le]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, dif_pos hi0]
    · rw [if_neg hi0, dif_neg hi0]
      refine composeCircuit_congr _ _ _ _ _ _ ?_ (by rw [hsnoc0, min_eq_left hi_le])
        (fun a1 a2 ha => by simp [ha])
      refine shareParArrayCircuit_congr_count (by rw [hsnoc0, min_eq_left hi_le]) _ _ _ _ _ _ (fun j1 j2 hj => ?_)
      have hj_lt : j1.1 < i.1 := by rw [hj]; exact j2.2
      have hsnoc0' : (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 0 = i.1 := by
        change (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) (Fin.castSucc 0) = i.1
        rw [Fin.snoc_castSucc]; exact hsnoc0
      have hsnoc1' : (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 1 = j1.1 := by
        change (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) (Fin.last 1) = j1.1
        rw [Fin.snoc_last]
      dsimp only [termU, claCarryTerm]
      have hlen_eq : min ((Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 0) b -
          (if (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 1 <
            min ((Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 0) b
          then (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℕ) i.1) j1.1 : Fin 2 → ℕ) 1 else 0) = i.1 - j2.1 := by
        simp only [hsnoc0', hsnoc1', min_eq_left hi_le, if_pos hj_lt]
        rw [hj]
      refine composeCircuit_congr _ _ _ _ _ _ (wirePermArithmeticCircuit_congr hlen_eq (fun t _ _ => by
        simp only [hsnoc0', hsnoc1', min_eq_left hi_le, if_pos hj_lt]
        split_ifs <;> exact Fin.ext (by dsimp; omega))) (by rw [hlen_eq]) (fun a1 a2 ha => by simp [ha])
  exact hasParamDirectCircuitGen_congr hcarries_eq hcarriesU

private lemma claStage2_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun b _ => claStage2 b) := by
  let cl := isLogspaceComputableFn_closure
  have hb0 : IsLogspaceComputableFn 0 (fun b _ => b) := cl.2.2.1 0
  have hb1 : IsLogspaceComputableFn 1 (fun b _ => b) := isLogspaceComputableFn_weakenLast hb0
  have h3b0 : IsLogspaceComputableFn 0 (fun b _ => 3 * b) := cl.2.2.2.2.2.1 0 _ _ (cl.1 0 3) hb0
  have hwp_x : HasParamDirectCircuitGen 0 (fun b _ =>
      wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ h3b0 hb0 ?_
    have hk : IsLogspaceComputableFn 1 (fun _ a => a (Fin.last 0)) := cl.2.1 1 (Fin.last 0)
    have h2b : IsLogspaceComputableFn 1 (fun b _ => 2 * b) := cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hb1
    have hsum := cl.2.2.2.1 1 _ _ h2b hk
    refine isLogspaceComputableFn_congr (fun b a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hb1 hsum (cl.1 1 0))
    dsimp only; split_ifs <;> rfl
  have hcx := shareParCircuit_preserve_paramDirectGen _ _
    (fun b _ => (wirePermCircuit_numInputs _ _ _).trans (claCarries_numInputs b).symm)
    hwp_x claCarries_hasParamDirectGen
  let rightC (b : ℕ) : BoolCircuit :=
    shareParCircuit (wirePermCircuit (3 * b) b (fun k => ⟨2 * b + k.1, by omega⟩))
      (claCarries b) ((wirePermCircuit_numInputs _ _ _).trans (claCarries_numInputs b).symm)
  have heq : ∀ (b : ℕ) (_ : Fin 0 → ℕ),
      composeCircuit (claGpXor b) (rightC b) (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (by
          dsimp only [rightC]; rw [shareParCircuit_numInputs, wirePermCircuit_numInputs])
        rw [claGpXor_numOutputs]; exact hi⟩) = claStage2 b := fun _ _ => rfl
  refine hasParamDirectCircuitGen_congr heq
    (composeCircuit_inr_id_hasParamDirectGen (fun b _ => claGpXor b) (fun b _ => rightC b)
      claGpXor_hasParamDirectGen hcx (fun b _ i => by
        have hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (by
          dsimp only [rightC]; rw [shareParCircuit_numInputs, wirePermCircuit_numInputs])
        rw [claGpXor_numOutputs]; exact hi))

private lemma claAddCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun b _ => claAddCircuit b) := by
  let cl := isLogspaceComputableFn_closure
  have hb0 : IsLogspaceComputableFn 0 (fun b _ => b) := cl.2.2.1 0
  have hb1 : IsLogspaceComputableFn 1 (fun b _ => b) := isLogspaceComputableFn_weakenLast hb0
  have hwp1 : HasParamDirectCircuitGen 0 (fun _ _ => wirePermCircuit 1 1 id) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ (cl.1 0 1) (cl.1 0 1) ?_
    have hk : IsLogspaceComputableFn 1 (fun _ a => a (Fin.last 0)) := cl.2.1 1 (Fin.last 0)
    refine isLogspaceComputableFn_congr (fun _ a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk (cl.1 1 1) hk (cl.1 1 0))
    dsimp only; split_ifs <;> rfl
  have hfx := parCircuit_preserve_paramDirectGen _ _ (xorBitsCircuit_hasParamDirectGen _ hb0) hwp1
  let fx (b : ℕ) : BoolCircuit := parCircuit (xorBitsCircuit b) (wirePermCircuit 1 1 id)
  let wireCla : (b : ℕ) → (Fin 0 → ℕ) → Fin (fx b).numInputs → Fin (claStage2 b).numInputs ⊕ Fin (claStage2 b).numOutputs :=
    fun b _ i =>
      have hi2 : i.1 < 2 * b + 1 := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [fx]; rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs])
      if hi : i.1 < b then Sum.inr ⟨i.1, by rw [claStage2_numOutputs]; omega⟩
      else if hi3 : i.1 < 2 * b then Sum.inr ⟨b + (i.1 - b), by rw [claStage2_numOutputs]; omega⟩
      else Sum.inr ⟨2 * b, by rw [claStage2_numOutputs]; omega⟩
  have heq : ∀ (b : ℕ) (p : Fin 0 → ℕ),
      composeCircuit (claStage2 b) (fx b) (wireCla b p) = claAddCircuit b := fun _ _ => rfl
  refine hasParamDirectCircuitGen_congr heq
    (composeCircuit_preserve_paramDirectGen (fun b _ => claStage2 b) (fun b _ => fx b) wireCla
      claStage2_hasParamDirectGen hfx ?_ ?_)
  · refine isLogspaceComputableFn_congr (fun b a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ (cl.2.1 1 (Fin.last 0))
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hb1) (cl.1 1 1))
        (cl.1 1 1) (cl.1 1 0))
    dsimp only [wireCla]
    have hin : (fx b).numInputs = 2 * b + 1 := by
      dsimp only [fx]; rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs]
    by_cases h : a (Fin.last 0) < 2 * b + 1
    · have h' : a (Fin.last 0) < (fx b).numInputs := by rw [hin]; exact h
      rw [dif_pos h', if_pos h]; split_ifs <;> rfl
    · have h' : ¬ a (Fin.last 0) < (fx b).numInputs := by rw [hin]; exact h
      rw [dif_neg h', if_neg h]
  · have hi : IsLogspaceComputableFn 1 (fun _ a => a (Fin.last 0)) := cl.2.1 1 (Fin.last 0)
    have h2b1 := cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hb1) (cl.1 1 1)
    have h2b := cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hb1
    have hbody := isLogspaceComputableFn_ifLt _ _ _ _ hi hb1 hi
      (isLogspaceComputableFn_ifLt _ _ _ _ hi h2b hi h2b)
    refine isLogspaceComputableFn_congr (fun b a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hi h2b1 hbody (cl.1 1 0))
    dsimp only [wireCla]
    have hin : (fx b).numInputs = 2 * b + 1 := by
      dsimp only [fx]; rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs]
    by_cases h1 : a (Fin.last 0) < 2 * b + 1
    · have h1' : a (Fin.last 0) < (fx b).numInputs := by rw [hin]; exact h1
      rw [dif_pos h1', if_pos h1]
      by_cases h2 : a (Fin.last 0) < b
      · rw [dif_pos h2, if_pos h2]
      · by_cases h3 : a (Fin.last 0) < 2 * b
        · rw [dif_neg h2, dif_pos h3, if_neg h2, if_pos h3]
          dsimp only; omega
        · rw [dif_neg h2, dif_neg h3, if_neg h2, if_neg h3]
    · have h1' : ¬ a (Fin.last 0) < (fx b).numInputs := by rw [hin]; exact h1
      rw [dif_neg h1', if_neg h1]


/-- `claAddCircuit b` computes exact `b`-bit addition (`bitsToNat`) with carry-out in
`O(b^3)` gates, `O(log b)` depth, and `HasParamDirectCircuitGen 0`.
*Proof hint*: Induct on bit index `i` showing the carry OR-of-ANDs equals ripple carry, and check
depth `≤ 2 * Nat.log 2 (b + 2) + 8`. -/
lemma claAddCircuit_correct_and_uniform :
    (∀ b (x : Fin (2 * b) → Bool),
      let res := (claAddCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩)
      let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
      let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
      bitsToNat (fun i : Fin b => res ⟨i.1, by simp⟩) +
        (if res ⟨b, by simp⟩ then 2 ^ b else 0) = bitsToNat a + bitsToNat y) ∧
    HasParamDirectCircuitGen 0 (fun b _ => claAddCircuit b) ∧
    (∃ p : Polynomial ℕ, ∀ b, (claAddCircuit b).size ≤ p.eval b) ∧
    (∃ c : ℕ, ∀ b, (claAddCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2)) := by
  refine ⟨?_, claAddCircuit_hasParamDirectGen, ?_, ?_⟩
  · intro b x
    have hev := claAddCircuit_eval_full b x
    dsimp only at hev ⊢
    let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
    let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
    have hsum : bitsToNat (fun i : Fin b => (claAddCircuit b).eval
          (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (claAddCircuit_numInputs b)⟩) ⟨i.1, by simp⟩) =
        bitsToNat (fun i : Fin b => xor (xor (a i) (y i)) (rippleCarry a y i.1)) := by
      unfold bitsToNat
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      simp only [hev.1 i]
      rfl
    rw [hsum, hev.2]
    exact rippleCarry_add_sum a y b (le_refl b)
  · refine ⟨Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 22 * Polynomial.X ^ 2 +
        Polynomial.C 46 * Polynomial.X + Polynomial.C 7, fun b => ?_⟩
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] using claAddCircuit_size b
  · exact ⟨20, claAddCircuit_circuitDepth⟩

private lemma boolCircuit_eval_congr_tree {C D : BoolCircuit} (h : C = D)
    (x : Fin C.numInputs → Bool) (o : Fin C.numOutputs) :
    C.eval x o = D.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs h).symm⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (congrArg BoolCircuit.numOutputs h)⟩ := by
  subst h; rfl

private lemma evalGate_congr_inp (C : BoolCircuit) (f g : Fin C.numInputs → Bool)
    (h : ∀ i, f i = g i) (q : Fin C.numGates) : C.evalGate f q = C.evalGate g q := by
  rw [funext h]

private lemma toAdd_list_prod {M : Type*} [AddMonoid M] (l : List M) :
    Multiplicative.toAdd (l.map Multiplicative.ofAdd).prod = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact congrArg (a + ·) ih

private lemma gateOp_cases {ni ng : ℕ} (g : GateOp ni ng) :
    (g.tag = 0 → ∃ b, g = GateOp.const b ∧ g.arg1 = if b = true then 1 else 0) ∧
    (g.tag = 1 → ∃ i, g = GateOp.input i ∧ g.arg1 = i.1) ∧
    (g.tag = 2 → ∃ g1, g = GateOp.not g1 ∧ g.arg1 = g1.1) ∧
    (g.tag = 3 → ∃ g1 g2, g = GateOp.and g1 g2 ∧ g.arg1 = g1.1 ∧ g.arg2 = g2.1) ∧
    (g.tag = 4 → ∃ g1 g2, g = GateOp.or g1 g2 ∧ g.arg1 = g1.1 ∧ g.arg2 = g2.1) := by
  cases g with
  | const b => simp [GateOp.tag, GateOp.arg1]
  | input i => simp [GateOp.tag, GateOp.arg1]
  | not g1 => simp [GateOp.tag, GateOp.arg1]
  | and g1 g2 => simp [GateOp.tag, GateOp.arg1, GateOp.arg2]
  | or g1 g2 => simp [GateOp.tag, GateOp.arg1, GateOp.arg2]

private lemma binaryTreeLevelCircuit_size (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).size =
      (2 ^ L - 1) * max op.size 1 + b :=
  binaryTreeLevelCircuit_numGates L b op hopIn hopOut

lemma binaryTreeCombineCircuit_size (k b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (idElem : Fin b → Bool) :
    (binaryTreeCombineCircuit k b op hopIn hopOut idElem).size ≤
      2 * k * max op.size 1 + 2 * b := by
  by_cases hk : k = 0
  · subst hk
    dsimp only [binaryTreeCombineCircuit]
    rw [dif_pos rfl, constCircuit_size]
    omega
  · dsimp only [binaryTreeCombineCircuit]
    rw [dif_neg hk, composeCircuit_size, constCircuit_size, binaryTreeLevelCircuit_size]
    have hpow : 2 ^ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) - 1 ≤ 2 * k := by
      split_ifs with hk1
      · norm_num
      · have hle : 2 ^ Nat.log 2 (k - 1) ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
        rw [pow_succ, mul_comm]
        omega
    have hmul : (2 ^ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) - 1) * max op.size 1 ≤
        (2 * k) * max op.size 1 := Nat.mul_le_mul_right _ hpow
    omega

lemma binaryTreeCombineCircuit_circuitDepth (k b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (idElem : Fin b → Bool) :
    (binaryTreeCombineCircuit k b op hopIn hopOut idElem).circuitDepth ≤
      (Nat.log 2 (k + 1) + 1) * (op.circuitDepth + 1) + 1 := by
  by_cases hk : k = 0
  · subst hk
    dsimp only [binaryTreeCombineCircuit]
    rw [dif_pos rfl, constCircuit_circuitDepth]
    omega
  · dsimp only [binaryTreeCombineCircuit]
    rw [dif_neg hk]
    refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
    rw [constCircuit_circuitDepth, binaryTreeLevelCircuit_circuitDepth]
    have hL : (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) ≤ Nat.log 2 (k + 1) + 1 := by
      split_ifs with hk1
      · omega
      · have := Nat.log_mono_right (b := 2) (by omega : k - 1 ≤ k + 1)
        omega
    have hd : (if b = 0 then
          if (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) = 0 then 0
          else (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * op.circuitDepth +
            ((if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) - 1)
        else (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * (op.circuitDepth + 1)) ≤
        (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * (op.circuitDepth + 1) := by
      have hinner : ∀ n : ℕ, (if n = 0 then 0 else n * op.circuitDepth + (n - 1)) ≤ n * (op.circuitDepth + 1) := by
        intro n
        cases n with
        | zero => simp
        | succ n' => simp; nlinarith
      by_cases hb : b = 0
      · rw [if_pos hb]; exact hinner _
      · rw [if_neg hb]
    have hmul : (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) * (op.circuitDepth + 1) ≤
        (Nat.log 2 (k + 1) + 1) * (op.circuitDepth + 1) := Nat.mul_le_mul_right _ hL
    omega

private def treeLevelEval (b : ℕ) (opFn : (Fin (2 * b) → Bool) → Fin b → Bool) :
    (L : ℕ) → (Fin (2 ^ L * b) → Bool) → Fin b → Bool
  | 0, x => fun o => x ⟨o.1, by simp⟩
  | L + 1, x => fun o =>
      opFn (fun i =>
        if hi : i.1 < b then
          treeLevelEval b opFn L (fun j => x ⟨j.1, by
            have hj := j.isLt
            calc j.1 < 2 ^ L * b := hj
              _ ≤ 2 ^ (L + 1) * b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))⟩)
            ⟨i.1, hi⟩
        else
          treeLevelEval b opFn L (fun j => x ⟨2 ^ L * b + j.1, by
            have hj := j.isLt
            rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, two_mul]
            omega⟩)
            ⟨i.1 - b, by omega⟩) o

private lemma treeLevelEval_subslice_zero (b : ℕ) (opFn : (Fin (2 * b) → Bool) → Fin b → Bool)
    (L : ℕ) (x : Fin (2 ^ L * b) → Bool)
    (c : ℕ) (hc : c < 2 ^ L) (o : Fin b) :
    treeLevelEval b opFn 0 (fun j : Fin (2 ^ 0 * b) => x ⟨c * (2 ^ 0 * b) + j.1, by
      have hj : j.1 < b := by simpa using j.isLt
      have hmul : (c + 1) * b ≤ 2 ^ L * b := Nat.mul_le_mul_right b hc
      have hsum : c * (2 ^ 0 * b) + j.1 < (c + 1) * b := by
        calc c * (2 ^ 0 * b) + j.1 = c * b + j.1 := by simp
          _ < c * b + b := Nat.add_lt_add_left hj _
          _ = (c + 1) * b := by ring
      exact Nat.lt_of_lt_of_le hsum hmul⟩) o =
    x ⟨c * b + o.1, by
      have hmul : (c + 1) * b ≤ 2 ^ L * b := Nat.mul_le_mul_right b hc
      have hsum : c * b + o.1 < (c + 1) * b := by
        calc c * b + o.1 < c * b + b := Nat.add_lt_add_left o.isLt _
          _ = (c + 1) * b := by ring
      exact Nat.lt_of_lt_of_le hsum hmul⟩ := by
  dsimp only [treeLevelEval]
  congr 1; apply Fin.ext; dsimp; simp

private lemma treeLevelEval_subslice_succ (b : ℕ) (opFn : (Fin (2 * b) → Bool) → Fin b → Bool)
    (L m' : ℕ) (hm : m' + 1 ≤ L) (x : Fin (2 ^ L * b) → Bool)
    (c : ℕ) (hc : c < 2 ^ (L - (m' + 1))) (o : Fin b) :
    let slice : Fin (2 ^ (m' + 1) * b) → Bool := fun j => x ⟨c * (2 ^ (m' + 1) * b) + j.1, by
      have hpow : 2 ^ (L - (m' + 1)) * 2 ^ (m' + 1) = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hm]
      have hj := j.isLt
      have hmul : (c + 1) * (2 ^ (m' + 1) * b) ≤ 2 ^ (L - (m' + 1)) * (2 ^ (m' + 1) * b) := Nat.mul_le_mul_right _ hc
      have hmul2 : 2 ^ (L - (m' + 1)) * (2 ^ (m' + 1) * b) = 2 ^ L * b := by rw [← mul_assoc, hpow]
      nlinarith⟩
    let subLeft : Fin (2 ^ m' * b) → Bool := fun j => x ⟨(2 * c) * (2 ^ m' * b) + j.1, by
      have hpow : 2 ^ (L - (m' + 1)) * (2 * 2 ^ m') = 2 ^ L := by
        rw [← pow_succ', ← pow_add, Nat.sub_add_cancel hm]
      have hj := j.isLt
      have hc1 : 2 * c + 1 ≤ 2 ^ (L - (m' + 1)) * 2 := by omega
      have : (2 * c + 1) * (2 ^ m' * b) ≤ 2 ^ (L - (m' + 1)) * 2 * (2 ^ m' * b) := Nat.mul_le_mul_right _ hc1
      nlinarith⟩
    let subRight : Fin (2 ^ m' * b) → Bool := fun j => x ⟨(2 * c + 1) * (2 ^ m' * b) + j.1, by
      have hpow : 2 ^ (L - (m' + 1)) * (2 * 2 ^ m') = 2 ^ L := by
        rw [← pow_succ', ← pow_add, Nat.sub_add_cancel hm]
      have hj := j.isLt
      have hc1 : 2 * c + 2 ≤ 2 ^ (L - (m' + 1)) * 2 := by omega
      have : (2 * c + 2) * (2 ^ m' * b) ≤ 2 ^ (L - (m' + 1)) * 2 * (2 ^ m' * b) := Nat.mul_le_mul_right _ hc1
      nlinarith⟩
    treeLevelEval b opFn (m' + 1) slice o =
      opFn (fun i =>
        if hi : i.1 < b then treeLevelEval b opFn m' subLeft ⟨i.1, hi⟩
        else treeLevelEval b opFn m' subRight ⟨i.1 - b, by omega⟩) o := by
  dsimp only [treeLevelEval]
  congr 1; funext i
  split_ifs with hi
  · congr 1; funext j; congr 1; apply Fin.ext; dsimp
    rw [pow_succ, mul_comm (2 ^ m') 2, mul_assoc]; ring
  · congr 1; funext j; congr 1; apply Fin.ext; dsimp
    rw [pow_succ, mul_comm (2 ^ m') 2, mul_assoc]; ring

private lemma binaryTree_idx_decode (L cs j copy loc : ℕ) (hj : j < L)
    (hcopy : copy < 2 ^ j) (hloc : loc < cs) :
    let gVal := (2 ^ L - 2 ^ (j + 1)) * cs + copy * cs + loc
    gVal / cs = (2 ^ L - 2 ^ (j + 1)) + copy ∧
    gVal % cs = loc ∧
    Nat.log 2 (2 ^ L - 1 - gVal / cs) = j := by
  intro gVal
  have hcs : 0 < cs := lt_of_le_of_lt (Nat.zero_le _) hloc
  have hg : gVal = cs * ((2 ^ L - 2 ^ (j + 1)) + copy) + loc := by
    dsimp only [gVal]; ring
  have hdiv : gVal / cs = (2 ^ L - 2 ^ (j + 1)) + copy := by
    rw [hg, Nat.mul_add_div hcs, Nat.div_eq_of_lt hloc, add_zero]
  have hmod : gVal % cs = loc := by
    rw [hg, Nat.mul_add_mod, Nat.mod_eq_of_lt hloc]
  have hpow_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hlo : 2 ^ j ≤ 2 ^ L - 1 - gVal / cs := by
    rw [hdiv, pow_succ]; omega
  have hhi : 2 ^ L - 1 - gVal / cs < 2 ^ (j + 1) := by
    rw [hdiv, pow_succ]; omega
  have hne : 2 ^ L - 1 - gVal / cs ≠ 0 := by omega
  have hlog : Nat.log 2 (2 ^ L - 1 - gVal / cs) = j := by
    refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) hne).mpr hhi)
    · exact (Nat.le_log_iff_pow_le (by norm_num) hne).mpr hlo
  exact ⟨hdiv, hmod, hlog⟩

private lemma binaryTreeLevelCircuit_evalGate_of_input_spec (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (x : Fin (binaryTreeLevelCircuit L b op hopIn hopOut).numInputs → Bool)
    (j copy : ℕ) (hj : j < L) (hcopy : copy < 2 ^ j)
    (inp : Fin op.numInputs → Bool)
    (hInp : ∀ (loc : ℕ) (hl : loc < op.numGates)
      (hg_lt : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + loc <
        (binaryTreeLevelCircuit L b op hopIn hopOut).numGates)
      (idx : Fin op.numInputs),
      op.gate ⟨loc, hl⟩ = GateOp.input idx →
      (binaryTreeLevelCircuit L b op hopIn hopOut).evalGate x
        ⟨(2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + loc, hg_lt⟩ = inp idx) :
    ∀ (d loc : ℕ) (hl : loc < op.numGates) (_hd : op.depth ⟨loc, hl⟩ ≤ d)
      (hg_lt : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + loc <
        (binaryTreeLevelCircuit L b op hopIn hopOut).numGates),
      (binaryTreeLevelCircuit L b op hopIn hopOut).evalGate x
        ⟨(2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + loc, hg_lt⟩ =
        op.evalGate inp ⟨loc, hl⟩ := by
  intro d
  induction d with
  | zero =>
    intro loc hl hd hg_lt
    let T := binaryTreeLevelCircuit L b op hopIn hopOut
    let cs := max op.numGates 1
    let base := (2 ^ L - 2 ^ (j + 1)) * cs
    have hloc_cs : loc < cs := lt_of_lt_of_le hl (le_max_left _ _)
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hg_internal : base + copy * cs + loc < (2 ^ L - 1) * cs := by
      have : (2 ^ L - 2 ^ (j + 1)) + copy < 2 ^ L - 1 := by rw [pow_succ]; omega
      have h1 : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs ≤ (2 ^ L - 1) * cs :=
        Nat.mul_le_mul_right cs this
      dsimp only [base]; nlinarith
    have hspec := (binaryTreeLevelCircuit_gate_depth_spec L b op hopIn hopOut ⟨base + copy * cs + loc, hg_lt⟩).2 hg_internal
    obtain ⟨hdiv, hmod, hlog⟩ := binaryTree_idx_decode L cs j copy loc hj hcopy hloc_cs
    have hmod' : (base + copy * cs + loc) % cs = loc := hmod
    have hspec_loc := hspec.2.2 (by rw [hmod']; exact hl)
    have hgt_loc : op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩ = op.gate ⟨loc, hl⟩ := by
      congr 1; exact Fin.ext hmod'
    have hacy := op.acyclic ⟨loc, hl⟩
    cases hgt : op.gate ⟨loc, hl⟩ with
    | const c0 =>
      have htag_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).tag = 0 := by
        rw [hgt_loc, hgt]; rfl
      have hTtag : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).tag = 0 := by
        dsimp only [cs] at htag_m
        rw [hspec_loc.1, if_neg (fun h => absurd (htag_m.symm.trans h.1) (by decide)), htag_m]
      have hTarg1 : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).arg1 = (op.gate ⟨loc, hl⟩).arg1 := by
        have harg := (hspec_loc.2.1 htag_m).1
        dsimp only at harg
        have harg_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg1 =
            (op.gate ⟨loc, hl⟩).arg1 := congrArg GateOp.arg1 hgt_loc
        exact harg.trans harg_m
      obtain ⟨bT, hbT, hbT_arg⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc, hg_lt⟩)).1 hTtag
      rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hbT, hgt]
      rw [hbT_arg, hgt, GateOp.arg1] at hTarg1
      cases bT <;> cases c0 <;> simp at hTarg1 ⊢
    | input idx =>
      conv_rhs => rw [BoolCircuit.evalGate_eq, hgt]
      exact hInp loc hl hg_lt idx hgt
    | not g1 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy; omega
    | and g1 g2 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy; omega
    | or g1 g2 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy; omega
  | succ d' ihd =>
    intro loc hl hd hg_lt
    let T := binaryTreeLevelCircuit L b op hopIn hopOut
    let cs := max op.numGates 1
    let base := (2 ^ L - 2 ^ (j + 1)) * cs
    have hloc_cs : loc < cs := lt_of_lt_of_le hl (le_max_left _ _)
    have hpow_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have hg_internal : base + copy * cs + loc < (2 ^ L - 1) * cs := by
      have : (2 ^ L - 2 ^ (j + 1)) + copy < 2 ^ L - 1 := by rw [pow_succ]; omega
      have h1 : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs ≤ (2 ^ L - 1) * cs :=
        Nat.mul_le_mul_right cs this
      dsimp only [base]; nlinarith
    have hspec := (binaryTreeLevelCircuit_gate_depth_spec L b op hopIn hopOut ⟨base + copy * cs + loc, hg_lt⟩).2 hg_internal
    obtain ⟨hdiv, hmod, hlog⟩ := binaryTree_idx_decode L cs j copy loc hj hcopy hloc_cs
    have hmod' : (base + copy * cs + loc) % cs = loc := hmod
    have hspec_loc := hspec.2.2 (by rw [hmod']; exact hl)
    have hgt_loc : op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩ = op.gate ⟨loc, hl⟩ := by
      congr 1; exact Fin.ext hmod'
    have hbase_eq : (2 ^ L - 2 ^ (Nat.log 2 (2 ^ L - 1 - (base + copy * cs + loc) / cs) + 1)) * cs +
        ((base + copy * cs + loc) / cs - (2 ^ L - 2 ^ (Nat.log 2 (2 ^ L - 1 - (base + copy * cs + loc) / cs) + 1))) * cs =
        base + copy * cs := by
      dsimp only [base] at *; rw [hlog, hdiv]; simp
    have hacy := op.acyclic ⟨loc, hl⟩
    cases hgt : op.gate ⟨loc, hl⟩ with
    | const c0 =>
      have htag_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).tag = 0 := by
        rw [hgt_loc, hgt]; rfl
      have hTtag : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).tag = 0 := by
        dsimp only [cs] at htag_m
        rw [hspec_loc.1, if_neg (fun h => absurd (htag_m.symm.trans h.1) (by decide)), htag_m]
      have hTarg1 : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).arg1 = (op.gate ⟨loc, hl⟩).arg1 := by
        have harg := (hspec_loc.2.1 htag_m).1
        dsimp only at harg
        have harg_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg1 =
            (op.gate ⟨loc, hl⟩).arg1 := congrArg GateOp.arg1 hgt_loc
        exact harg.trans harg_m
      obtain ⟨bT, hbT, hbT_arg⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc, hg_lt⟩)).1 hTtag
      rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hbT, hgt]
      rw [hbT_arg, hgt, GateOp.arg1] at hTarg1
      cases bT <;> cases c0 <;> simp at hTarg1 ⊢
    | input idx =>
      conv_rhs => rw [BoolCircuit.evalGate_eq, hgt]
      exact hInp loc hl hg_lt idx hgt
    | not g1 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy
      have htag_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).tag = 2 := by
        rw [hgt_loc, hgt]; rfl
      have hTtag : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).tag = 2 := by
        dsimp only [cs] at htag_m
        rw [hspec_loc.1, if_neg (fun h => absurd (htag_m.symm.trans h.1) (by decide)), htag_m]
      have hTarg1 : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).arg1 = base + copy * cs + g1.1 := by
        have harg := (hspec_loc.2.2.1 htag_m).1
        dsimp only at harg
        have harg_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg1 = g1.1 := by
          rw [hgt_loc, hgt]; rfl
        rw [hbase_eq, harg_m] at harg; exact harg
      obtain ⟨gT1, hgT1, hgT1_arg⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc, hg_lt⟩)).2.2.1 hTtag
      have hg1_lt : base + copy * cs + g1.1 < T.numGates :=
        lt_of_eq_of_lt (hTarg1.symm.trans hgT1_arg) gT1.isLt
      have hgT1_eq : gT1 = ⟨base + copy * cs + g1.1, hg1_lt⟩ := Fin.ext (hgT1_arg.symm.trans hTarg1)
      rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hgT1, hgt, hgT1_eq]
      have hd1 : op.depth ⟨g1.1, g1.isLt⟩ ≤ d' :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (show op.depth ⟨g1.1, g1.isLt⟩ < op.depth ⟨loc, hl⟩ from hacy) hd)
      have hg1_lt' : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + g1.1 <
          (binaryTreeLevelCircuit L b op hopIn hopOut).numGates := hg1_lt
      exact congrArg Bool.not (ihd g1.1 g1.isLt hd1 hg1_lt')
    | and g1 g2 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy
      have htag_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).tag = 3 := by
        rw [hgt_loc, hgt]; rfl
      have hTtag : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).tag = 3 := by
        dsimp only [cs] at htag_m
        rw [hspec_loc.1, if_neg (fun h => absurd (htag_m.symm.trans h.1) (by decide)), htag_m]
      have hTargs := hspec_loc.2.2.2.1 (by dsimp only [cs] at htag_m; rw [htag_m])
      dsimp only at hTargs
      have harg1_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg1 = g1.1 := by
        rw [hgt_loc, hgt]; rfl
      have harg2_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg2 = g2.1 := by
        rw [hgt_loc, hgt]; rfl
      rw [hbase_eq, harg1_m, harg2_m] at hTargs
      obtain ⟨gT1, gT2, hgT, hgT_arg1, hgT_arg2⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc, hg_lt⟩)).2.2.2.1 hTtag
      have hg1_lt : base + copy * cs + g1.1 < T.numGates :=
        lt_of_eq_of_lt (hTargs.1.symm.trans hgT_arg1) gT1.isLt
      have hg2_lt : base + copy * cs + g2.1 < T.numGates :=
        lt_of_eq_of_lt (hTargs.2.symm.trans hgT_arg2) gT2.isLt
      have hgT1_eq : gT1 = ⟨base + copy * cs + g1.1, hg1_lt⟩ := Fin.ext (hgT_arg1.symm.trans hTargs.1)
      have hgT2_eq : gT2 = ⟨base + copy * cs + g2.1, hg2_lt⟩ := Fin.ext (hgT_arg2.symm.trans hTargs.2)
      rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hgT, hgt, hgT1_eq, hgT2_eq]
      have hd1 : op.depth ⟨g1.1, g1.isLt⟩ ≤ d' :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (show op.depth ⟨g1.1, g1.isLt⟩ < op.depth ⟨loc, hl⟩ from hacy.1) hd)
      have hd2 : op.depth ⟨g2.1, g2.isLt⟩ ≤ d' :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (show op.depth ⟨g2.1, g2.isLt⟩ < op.depth ⟨loc, hl⟩ from hacy.2) hd)
      have hg1_lt' : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + g1.1 <
          (binaryTreeLevelCircuit L b op hopIn hopOut).numGates := hg1_lt
      have hg2_lt' : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + g2.1 <
          (binaryTreeLevelCircuit L b op hopIn hopOut).numGates := hg2_lt
      exact congrArg₂ (· && ·)
        (ihd g1.1 g1.isLt hd1 hg1_lt')
        (ihd g2.1 g2.isLt hd2 hg2_lt')
    | or g1 g2 =>
      rw [hgt] at hacy; dsimp [GateOp.Acyclic] at hacy
      have htag_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).tag = 4 := by
        rw [hgt_loc, hgt]; rfl
      have hTtag : (T.gate ⟨base + copy * cs + loc, hg_lt⟩).tag = 4 := by
        dsimp only [cs] at htag_m
        rw [hspec_loc.1, if_neg (fun h => absurd (htag_m.symm.trans h.1) (by decide)), htag_m]
      have hTargs := hspec_loc.2.2.2.1 (by dsimp only [cs] at htag_m; rw [htag_m]; decide)
      dsimp only at hTargs
      have harg1_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg1 = g1.1 := by
        rw [hgt_loc, hgt]; rfl
      have harg2_m : (op.gate ⟨(base + copy * cs + loc) % cs, by rw [hmod']; exact hl⟩).arg2 = g2.1 := by
        rw [hgt_loc, hgt]; rfl
      rw [hbase_eq, harg1_m, harg2_m] at hTargs
      obtain ⟨gT1, gT2, hgT, hgT_arg1, hgT_arg2⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc, hg_lt⟩)).2.2.2.2 hTtag
      have hg1_lt : base + copy * cs + g1.1 < T.numGates :=
        lt_of_eq_of_lt (hTargs.1.symm.trans hgT_arg1) gT1.isLt
      have hg2_lt : base + copy * cs + g2.1 < T.numGates :=
        lt_of_eq_of_lt (hTargs.2.symm.trans hgT_arg2) gT2.isLt
      have hgT1_eq : gT1 = ⟨base + copy * cs + g1.1, hg1_lt⟩ := Fin.ext (hgT_arg1.symm.trans hTargs.1)
      have hgT2_eq : gT2 = ⟨base + copy * cs + g2.1, hg2_lt⟩ := Fin.ext (hgT_arg2.symm.trans hTargs.2)
      rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hgT, hgt, hgT1_eq, hgT2_eq]
      have hd1 : op.depth ⟨g1.1, g1.isLt⟩ ≤ d' :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (show op.depth ⟨g1.1, g1.isLt⟩ < op.depth ⟨loc, hl⟩ from hacy.1) hd)
      have hd2 : op.depth ⟨g2.1, g2.isLt⟩ ≤ d' :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (show op.depth ⟨g2.1, g2.isLt⟩ < op.depth ⟨loc, hl⟩ from hacy.2) hd)
      have hg1_lt' : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + g1.1 <
          (binaryTreeLevelCircuit L b op hopIn hopOut).numGates := hg1_lt
      have hg2_lt' : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + g2.1 <
          (binaryTreeLevelCircuit L b op hopIn hopOut).numGates := hg2_lt
      exact congrArg₂ (· || ·)
        (ihd g1.1 g1.isLt hd1 hg1_lt')
        (ihd g2.1 g2.isLt hd2 hg2_lt')

private lemma binaryTreeLevelCircuit_evalGate_sub (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (x : Fin (binaryTreeLevelCircuit L b op hopIn hopOut).numInputs → Bool)
    (m : ℕ) (hm : m < L) :
    let T := binaryTreeLevelCircuit L b op hopIn hopOut
    let cs := max op.numGates 1
    let j := L - 1 - m
    let opFn : (Fin (2 * b) → Bool) → Fin b → Bool :=
      fun v o => op.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hopIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 hopOut.symm⟩
    let x' : Fin (2 ^ L * b) → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (binaryTreeLevelCircuit_numInputs L b op hopIn hopOut).symm⟩
    ∀ (copy : ℕ) (hcopy : copy < 2 ^ j) (loc : ℕ) (hl : loc < op.numGates),
      let base := (2 ^ L - 2 ^ (j + 1)) * cs
      have hpow_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hq_lt : (2 ^ L - 2 ^ (j + 1)) + copy < 2 ^ L - 1 := by
        have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_succ]; omega
      have hg_lt : base + copy * cs + loc < T.numGates := by
        dsimp only [T, cs, base]
        rw [binaryTreeLevelCircuit_numGates]
        have hloc_cs : loc < max op.numGates 1 := lt_of_lt_of_le hl (le_max_left _ _)
        have hmul1 : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * max op.numGates 1 ≤ (2 ^ L - 1) * max op.numGates 1 :=
          Nat.mul_le_mul_right _ hq_lt
        have hsum : (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + loc <
            ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * max op.numGates 1 := by
          have : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * max op.numGates 1 =
              (2 ^ L - 2 ^ (j + 1)) * max op.numGates 1 + copy * max op.numGates 1 + max op.numGates 1 := by ring
          omega
        omega
      let sliceLeft : Fin (2 ^ m * b) → Bool := fun t => x' ⟨(2 * copy) * (2 ^ m * b) + t.1, by
        have hpow : 2 ^ j * (2 * 2 ^ m) = 2 ^ L := by
          rw [← pow_succ', ← pow_add, show j + (m + 1) = L by omega]
        have ht := t.isLt
        have : (2 * copy + 1) * (2 ^ m * b) ≤ 2 ^ j * 2 * (2 ^ m * b) := Nat.mul_le_mul_right _ (by omega)
        nlinarith⟩
      let sliceRight : Fin (2 ^ m * b) → Bool := fun t => x' ⟨(2 * copy + 1) * (2 ^ m * b) + t.1, by
        have hpow : 2 ^ j * (2 * 2 ^ m) = 2 ^ L := by
          rw [← pow_succ', ← pow_add, show j + (m + 1) = L by omega]
        have ht := t.isLt
        have : (2 * copy + 2) * (2 ^ m * b) ≤ 2 ^ j * 2 * (2 ^ m * b) := Nat.mul_le_mul_right _ (by omega)
        nlinarith⟩
      let inp : Fin op.numInputs → Bool := fun i =>
        have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 hopIn
        if hi : i.1 < b then treeLevelEval b opFn m sliceLeft ⟨i.1, hi⟩
        else treeLevelEval b opFn m sliceRight ⟨i.1 - b, by omega⟩
      T.evalGate x ⟨base + copy * cs + loc, hg_lt⟩ = op.evalGate inp ⟨loc, hl⟩ := by
  induction m with
  | zero =>
    intro T cs j opFn x' copy hcopy loc hl base hpow_le hq_lt hg_lt sliceLeft sliceRight inp
    refine binaryTreeLevelCircuit_evalGate_of_input_spec L b op hopIn hopOut x j copy (by omega) hcopy inp ?_
      (op.depth ⟨loc, hl⟩) loc hl (le_refl _) hg_lt
    intro loc0 hl0 hg0_lt idx hgt0
    have hloc0_cs : loc0 < cs := lt_of_lt_of_le hl0 (le_max_left _ _)
    have hg0_int : base + copy * cs + loc0 < (2 ^ L - 1) * cs := by
      have h1 : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs ≤ (2 ^ L - 1) * cs := Nat.mul_le_mul_right cs hq_lt
      have h2 : (2 ^ L - 2 ^ (j + 1)) * cs + copy * cs + loc0 < ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs := by
        have : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs =
            (2 ^ L - 2 ^ (j + 1)) * cs + copy * cs + cs := by ring
        omega
      dsimp only [base]; omega
    have hspec := (binaryTreeLevelCircuit_gate_depth_spec L b op hopIn hopOut ⟨base + copy * cs + loc0, hg0_lt⟩).2 hg0_int
    obtain ⟨hdiv, hmod, hlog⟩ := binaryTree_idx_decode L cs j copy loc0 (by omega) hcopy hloc0_cs
    have hmod' : (base + copy * cs + loc0) % cs = loc0 := hmod
    have hspec_loc := hspec.2.2 (by rw [hmod']; exact hl0)
    have hgt0_mod : op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩ = op.gate ⟨loc0, hl0⟩ := by
      congr 1; exact Fin.ext hmod'
    have htag_m : (op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩).tag = 1 := by
      rw [hgt0_mod, hgt0]; rfl
    have harg1_m : (op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩).arg1 = idx.1 := by
      rw [hgt0_mod, hgt0]; rfl
    have hj_val : j = L - 1 := rfl
    have hlog_val : Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) = j := by
      dsimp only [base, cs]; exact hlog
    have hjL : Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) + 1 = L := by
      rw [hlog_val, hj_val]; exact Nat.sub_add_cancel hm
    have hTtag : (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩).tag = 1 := by
      rw [hspec_loc.1, if_neg (fun h => by have h2 := h.2; rw [hjL] at h2; exact Nat.lt_irrefl L h2), htag_m]
    have hTarg1 : (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩).arg1 = copy * (2 * b) + idx.1 := by
      have h_in := (hspec_loc.2.2.2.2 htag_m).1 hjL
      dsimp only at h_in
      have hdiv_val : (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1 =
          (2 ^ L - 2 ^ (j + 1)) + copy := by
        dsimp only [base, cs]; exact hdiv
      have hcopy_eq : (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1 -
          (2 ^ L - 2 ^ (Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) + 1)) = copy := by
        rw [hlog_val, hdiv_val]; simp
      rw [hcopy_eq, harg1_m] at h_in
      exact h_in.1
    obtain ⟨iT, hiT, hiT_arg⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩)).2.1 hTtag
    rw [BoolCircuit.evalGate_eq, hiT]
    have hiT_val : iT.1 = copy * (2 * b) + idx.1 := hiT_arg.symm.trans hTarg1
    dsimp only [inp, sliceLeft, sliceRight, x', treeLevelEval]
    have hidx2 : idx.1 < 2 * b := Nat.lt_of_lt_of_eq idx.2 hopIn
    by_cases hidxb : idx.1 < b
    · rw [dif_pos hidxb]
      congr 1; apply Fin.ext; dsimp; rw [hiT_val]; ring
    · rw [dif_neg hidxb]
      congr 1; apply Fin.ext; dsimp; rw [hiT_val]
      simp only [one_mul]
      have h1 : (2 * copy + 1) * b + (idx.1 - b) = copy * (2 * b) + (b + (idx.1 - b)) := by ring
      omega
  | succ m' ihm =>
    intro T cs j opFn x' copy hcopy loc hl base hpow_le hq_lt hg_lt sliceLeft sliceRight inp
    refine binaryTreeLevelCircuit_evalGate_of_input_spec L b op hopIn hopOut x j copy (by omega) hcopy inp ?_
      (op.depth ⟨loc, hl⟩) loc hl (le_refl _) hg_lt
    intro loc0 hl0 hg0_lt idx hgt0
    have hloc0_cs : loc0 < cs := lt_of_lt_of_le hl0 (le_max_left _ _)
    have hg0_int : base + copy * cs + loc0 < (2 ^ L - 1) * cs := by
      have h1 : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs ≤ (2 ^ L - 1) * cs := Nat.mul_le_mul_right cs hq_lt
      have h2 : (2 ^ L - 2 ^ (j + 1)) * cs + copy * cs + loc0 < ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs := by
        have : ((2 ^ L - 2 ^ (j + 1)) + copy + 1) * cs =
            (2 ^ L - 2 ^ (j + 1)) * cs + copy * cs + cs := by ring
        omega
      dsimp only [base]; omega
    have hspec := (binaryTreeLevelCircuit_gate_depth_spec L b op hopIn hopOut ⟨base + copy * cs + loc0, hg0_lt⟩).2 hg0_int
    obtain ⟨hdiv, hmod, hlog⟩ := binaryTree_idx_decode L cs j copy loc0 (by omega) hcopy hloc0_cs
    have hmod' : (base + copy * cs + loc0) % cs = loc0 := hmod
    have hspec_loc := hspec.2.2 (by rw [hmod']; exact hl0)
    have hgt0_mod : op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩ = op.gate ⟨loc0, hl0⟩ := by
      congr 1; exact Fin.ext hmod'
    have htag_m : (op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩).tag = 1 := by
      rw [hgt0_mod, hgt0]; rfl
    have harg1_m : (op.gate ⟨(base + copy * cs + loc0) % cs, by rw [hmod']; exact hl0⟩).arg1 = idx.1 := by
      rw [hgt0_mod, hgt0]; rfl
    have hj_val : j = L - 1 - (m' + 1) := rfl
    have hlog_val : Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) = j := by
      dsimp only [base, cs]; exact hlog
    have hj_lt : Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) + 1 < L := by
      rw [hlog_val, hj_val]; clear hspec hspec_loc hdiv hmod hlog; omega
    have hTtag : (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩).tag = 3 := by
      rw [hspec_loc.1, if_pos ⟨htag_m, hj_lt⟩]
    have h_in := (hspec_loc.2.2.2.2 htag_m).2 hj_lt
    obtain ⟨hb0, h_in_args⟩ := h_in
    dsimp only at h_in_args
    have hdiv_val : (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1 =
        (2 ^ L - 2 ^ (j + 1)) + copy := by
      dsimp only [base, cs]; exact hdiv
    have hcopy_eq : (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1 -
        (2 ^ L - 2 ^ (Nat.log 2 (2 ^ L - 1 - (⟨base + copy * cs + loc0, hg0_lt⟩ : Fin T.numGates).1 / max op.numGates 1) + 1)) = copy := by
      rw [hlog_val, hdiv_val]; simp
    have hidx2 : idx.1 < 2 * b := Nat.lt_of_lt_of_eq idx.2 hopIn
    rw [hcopy_eq, harg1_m, hlog_val] at h_in_args
    clear hspec hspec_loc
    let dBit := if idx.1 < b then 0 else 1
    let remBit := if idx.1 < b then idx.1 else idx.1 - b
    have hrem_b : remBit < b := by dsimp only [remBit]; split_ifs <;> omega
    have hrem_add : dBit * b + remBit = idx.1 := by
      dsimp only [dBit, remBit]; split_ifs <;> omega
    have hmul_de : copy * (2 * b) + idx.1 = b * (2 * copy + dBit) + remBit := by
      calc copy * (2 * b) + idx.1 = copy * (2 * b) + (dBit * b + remBit) := by rw [hrem_add]
        _ = b * (2 * copy + dBit) + remBit := by ring
    have h_div_b : (copy * (2 * b) + idx.1) / b = 2 * copy + dBit := by
      rw [hmul_de, Nat.mul_add_div hb0, Nat.div_eq_of_lt hrem_b, add_zero]
    have h_mod_b : (copy * (2 * b) + idx.1) % b = remBit := by
      rw [hmul_de, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_b]
    have h_j2_eq : j + 2 = (L - 1 - m') + 1 := by dsimp only [j]; omega
    let outG := (2 ^ L - 2 ^ ((L - 1 - m') + 1)) * cs + (2 * copy + dBit) * cs +
      (op.outputGate ⟨remBit, Nat.lt_of_lt_of_eq hrem_b hopOut.symm⟩).1
    have h_args_eq : (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩).arg1 = outG ∧
        (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩).arg2 = outG := by
      have h1 : (2 ^ L - 2 ^ (j + 2)) * cs + (copy * (2 * b) + idx.1) / b * cs +
          (op.outputGate ⟨(copy * (2 * b) + idx.1) % b, Nat.lt_of_lt_of_eq (Nat.mod_lt _ hb0) hopOut.symm⟩).1 = outG := by
        dsimp only [outG]
        rw [h_div_b, h_j2_eq]
        have hfin : (⟨(copy * (2 * b) + idx.1) % b, Nat.lt_of_lt_of_eq (Nat.mod_lt _ hb0) hopOut.symm⟩ : Fin op.numOutputs) =
            ⟨remBit, Nat.lt_of_lt_of_eq hrem_b hopOut.symm⟩ := Fin.ext h_mod_b
        rw [hfin]
      exact ⟨h_in_args.1.trans h1, h_in_args.2.trans h1⟩
    obtain ⟨gT1, gT2, hgT, hgT_arg1, hgT_arg2⟩ := (gateOp_cases (T.gate ⟨base + copy * cs + loc0, hg0_lt⟩)).2.2.2.1 hTtag
    have houtG_lt : outG < T.numGates :=
      lt_of_eq_of_lt (h_args_eq.1.symm.trans hgT_arg1) gT1.isLt
    have hgT1_eq : gT1 = ⟨outG, houtG_lt⟩ := Fin.ext (hgT_arg1.symm.trans h_args_eq.1)
    have hgT2_eq : gT2 = ⟨outG, houtG_lt⟩ := Fin.ext (hgT_arg2.symm.trans h_args_eq.2)
    rw [BoolCircuit.evalGate_eq, hgT, hgT1_eq, hgT2_eq]; dsimp only; rw [Bool.and_self]
    have hcopy'_lt : 2 * copy + dBit < 2 ^ (L - 1 - m') := by
      have hpow : 2 ^ (L - 1 - m') = 2 * 2 ^ j := by rw [show L - 1 - m' = j + 1 by omega, pow_succ']
      rw [hpow]; dsimp only [dBit]; split_ifs <;> omega
    have hrec := ihm (by omega) (2 * copy + dBit) hcopy'_lt
      (op.outputGate ⟨remBit, Nat.lt_of_lt_of_eq hrem_b hopOut.symm⟩).1
      (op.outputGate _).isLt
    change T.evalGate x ⟨outG, houtG_lt⟩ = inp idx
    have hsub := treeLevelEval_subslice_succ b opFn L m' (Nat.le_of_lt hm) x' (2 * copy + dBit)
      (by rw [show L - (m' + 1) = L - 1 - m' by clear hdiv hmod hlog; omega]; exact hcopy'_lt)
      ⟨remBit, hrem_b⟩
    dsimp only [opFn, BoolCircuit.eval] at hsub
    refine hrec.trans (Eq.trans (evalGate_congr_inp op _ _ (fun i => ?_) _) (hsub.symm.trans ?_))
    · dsimp only
      by_cases hi : i.1 < b
      · rw [dif_pos hi, dif_pos hi]; dsimp only [x']; rfl
      · rw [dif_neg hi, dif_neg hi]; dsimp only [x']; rfl
    · dsimp only [inp]
      by_cases hidxb : idx.1 < b
      · rw [dif_pos hidxb]
        have hd0 : dBit = 0 := by simp [dBit, hidxb]
        have hrem_eq : remBit = idx.1 := by simp [remBit, hidxb]
        congr 1
        · funext t; dsimp only [sliceLeft]; congr 1; apply Fin.ext; dsimp; rw [hd0]; ring
        · exact Fin.ext hrem_eq
      · rw [dif_neg hidxb]
        have hd1 : dBit = 1 := by simp [dBit, hidxb]
        have hrem_eq : remBit = idx.1 - b := by simp [remBit, hidxb]
        congr 1
        · funext t; dsimp only [sliceRight]; congr 1; apply Fin.ext; dsimp; rw [hd1]
        · exact Fin.ext hrem_eq

private lemma binaryTreeLevelCircuit_eval (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (x : Fin (binaryTreeLevelCircuit L b op hopIn hopOut).numInputs → Bool)
    (o : Fin (binaryTreeLevelCircuit L b op hopIn hopOut).numOutputs) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).eval x o =
      treeLevelEval b
        (fun v o' => op.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hopIn⟩) ⟨o'.1, Nat.lt_of_lt_of_eq o'.2 hopOut.symm⟩)
        L (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (binaryTreeLevelCircuit_numInputs L b op hopIn hopOut).symm⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeLevelCircuit_numOutputs L b op hopIn hopOut)⟩ := by
  let T := binaryTreeLevelCircuit L b op hopIn hopOut
  let cs := max op.numGates 1
  have ho_b : o.1 < b := Nat.lt_of_lt_of_eq o.2 (binaryTreeLevelCircuit_numOutputs L b op hopIn hopOut)
  have ho_T : o.1 < T.numOutputs := o.isLt
  have hspec_out := binaryTreeLevelCircuit_outputGate L b op hopIn hopOut ⟨o.1, ho_b⟩
  have hspec_out_val : (T.outputGate ⟨o.1, ho_T⟩).1 = (2 ^ L - 1) * cs + o.1 := by
    have hfin : (⟨o.1, ho_T⟩ : Fin T.numOutputs) =
        ⟨o.1, Nat.lt_of_lt_of_eq ho_b (binaryTreeLevelCircuit_numOutputs L b op hopIn hopOut).symm⟩ := Fin.ext rfl
    exact hfin ▸ hspec_out
  have hge : (2 ^ L - 1) * cs ≤ (T.outputGate ⟨o.1, ho_T⟩).1 := by rw [hspec_out_val]; omega
  have hgate_spec := (binaryTreeLevelCircuit_gate_depth_spec L b op hopIn hopOut (T.outputGate ⟨o.1, ho_T⟩)).1 hge
  dsimp only [BoolCircuit.eval]
  by_cases hL : L = 0
  · subst hL
    have h0 := hgate_spec.1 rfl
    obtain ⟨iT, hiT, hiT_arg⟩ := (gateOp_cases (T.gate (T.outputGate ⟨o.1, ho_T⟩))).2.1 h0.1
    have hout_arg : (T.gate (T.outputGate ⟨o.1, ho_T⟩)).arg1 = o.1 := by
      rw [h0.2.1, hspec_out_val]; simp
    have hiT_val : iT.1 = o.1 := hiT_arg.symm.trans hout_arg
    have hfin_o : T.outputGate o = T.outputGate ⟨o.1, ho_T⟩ := rfl
    rw [hfin_o, BoolCircuit.evalGate_eq, hiT]
    dsimp only [treeLevelEval]
    congr 1; exact Fin.ext hiT_val
  · have hne := hgate_spec.2 hL
    obtain ⟨hloc, h_out⟩ := hne
    have hloc_eq : (T.outputGate ⟨o.1, ho_T⟩).1 - (2 ^ L - 1) * cs = o.1 := by
      rw [hspec_out_val]; omega
    have hop_out_eq : op.outputGate ⟨(T.outputGate ⟨o.1, ho_T⟩).1 - (2 ^ L - 1) * max op.numGates 1,
          Nat.lt_of_lt_of_eq hloc hopOut.symm⟩ =
        op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩ :=
      congrArg op.outputGate (Fin.ext hloc_eq)
    let outIdx := (2 ^ L - 2) * cs + (op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩).1
    have h_out1 : (T.gate (T.outputGate ⟨o.1, ho_T⟩)).arg1 = outIdx :=
      h_out.2.1.trans (congrArg (fun g : Fin op.numGates => (2 ^ L - 2) * cs + g.1) hop_out_eq)
    have h_out2 : (T.gate (T.outputGate ⟨o.1, ho_T⟩)).arg2 = outIdx :=
      h_out.2.2.1.trans (congrArg (fun g : Fin op.numGates => (2 ^ L - 2) * cs + g.1) hop_out_eq)
    obtain ⟨gT1, gT2, hgT, hgT_arg1, hgT_arg2⟩ :=
      (gateOp_cases (T.gate (T.outputGate ⟨o.1, ho_T⟩))).2.2.2.1 h_out.1
    have houtIdx_lt : outIdx < T.numGates :=
      lt_of_eq_of_lt (h_out1.symm.trans hgT_arg1) gT1.isLt
    have hgT1_eq : gT1 = ⟨outIdx, houtIdx_lt⟩ := Fin.ext (hgT_arg1.symm.trans h_out1)
    have hgT2_eq : gT2 = ⟨outIdx, houtIdx_lt⟩ := Fin.ext (hgT_arg2.symm.trans h_out2)
    have hfin_o : T.outputGate o = T.outputGate ⟨o.1, ho_T⟩ := rfl
    rw [hfin_o, BoolCircuit.evalGate_eq, hgT, hgT1_eq, hgT2_eq]; dsimp only; rw [Bool.and_self]
    have hLm : ∃ m', L = m' + 1 := Nat.exists_eq_succ_of_ne_zero hL
    obtain ⟨m', rfl⟩ := hLm
    have hsub := binaryTreeLevelCircuit_evalGate_sub (m' + 1) b op hopIn hopOut x m' (Nat.lt_succ_self m')
      0 (by norm_num) (op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩).1 (op.outputGate _).isLt
    have h_j0 : m' + 1 - 1 - m' = 0 := by omega
    have h_outIdx_eq : ((2 ^ (m' + 1) - 2 ^ (m' + 1 - 1 - m' + 1)) * cs + 0 * cs +
        (op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩).1) = outIdx := by
      dsimp only [outIdx]; rw [h_j0]; simp
    have hfin_eq : (⟨(2 ^ (m' + 1) - 2 ^ (m' + 1 - 1 - m' + 1)) * cs + 0 * cs +
        (op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩).1,
        lt_of_eq_of_lt h_outIdx_eq houtIdx_lt⟩ : Fin T.numGates) = ⟨outIdx, houtIdx_lt⟩ :=
      Fin.ext h_outIdx_eq
    have hsub' : T.evalGate x ⟨outIdx, houtIdx_lt⟩ = op.evalGate _ (op.outputGate ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩) :=
      (congrArg (fun g => T.evalGate x g) hfin_eq).symm.trans hsub
    rw [hsub']
    change op.eval _ ⟨o.1, Nat.lt_of_lt_of_eq ho_b hopOut.symm⟩ = treeLevelEval b _ (m' + 1) _ ⟨o.1, ho_b⟩
    dsimp only [treeLevelEval]
    congr 1; funext i; split_ifs with hi
    · congr 1; funext t; congr 1; apply Fin.ext; dsimp; simp
    · congr 1; funext t; congr 1; apply Fin.ext; dsimp; simp

private lemma treeLevelEval_hom {M : Type*} [Monoid M] (b : ℕ)
    (opFn : (Fin (2 * b) → Bool) → Fin b → Bool)
    (inv : (Fin b → Bool) → M)
    (h_op : ∀ v : Fin (2 * b) → Bool,
      inv (opFn v) =
        inv (fun i => v ⟨i.1, by omega⟩) * inv (fun i => v ⟨b + i.1, by omega⟩)) :
    ∀ (L : ℕ) (x : Fin (2 ^ L * b) → Bool),
      inv (treeLevelEval b opFn L x) =
        (List.ofFn fun c : Fin (2 ^ L) =>
          inv (fun j => x ⟨c.1 * b + j.1, by
            have hc := c.isLt; have hj := j.isLt; nlinarith⟩)).prod := by
  intro L
  induction L with
  | zero =>
    intro x
    dsimp only [treeLevelEval]
    have hlist : (List.ofFn fun c : Fin (2 ^ 0) =>
        inv (fun j => x ⟨c.1 * b + j.1, by have hc := c.isLt; have hj := j.isLt; nlinarith⟩)) =
        [inv (fun j => x ⟨j.1, by simp⟩)] := by
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp
      · have hi0 : i = 0 := by simp at hi1; omega
        subst hi0
        simp only [List.getElem_ofFn, List.getElem_singleton, zero_mul, zero_add]
    rw [hlist, List.prod_singleton]
  | succ L ih =>
    intro x
    dsimp only [treeLevelEval]
    rw [h_op]
    have h_left_eq : (fun i : Fin b =>
        if hi : i.1 < b then
          treeLevelEval b opFn L (fun j => x ⟨j.1, by
            have hj := j.isLt
            calc j.1 < 2 ^ L * b := hj
              _ ≤ 2 ^ (L + 1) * b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))⟩) ⟨i.1, hi⟩
        else
          treeLevelEval b opFn L (fun j => x ⟨2 ^ L * b + j.1, by
            have hj := j.isLt
            rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, two_mul]; omega⟩) ⟨i.1 - b, by omega⟩) =
        treeLevelEval b opFn L (fun j => x ⟨j.1, by
          have hj := j.isLt
          calc j.1 < 2 ^ L * b := hj
            _ ≤ 2 ^ (L + 1) * b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))⟩) := by
      funext i; exact dif_pos i.isLt
    have h_right_eq : (fun i : Fin b =>
        if hi : b + i.1 < b then
          treeLevelEval b opFn L (fun j => x ⟨j.1, by
            have hj := j.isLt
            calc j.1 < 2 ^ L * b := hj
              _ ≤ 2 ^ (L + 1) * b := Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L))⟩) ⟨b + i.1, hi⟩
        else
          treeLevelEval b opFn L (fun j => x ⟨2 ^ L * b + j.1, by
            have hj := j.isLt
            rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, two_mul]; omega⟩) ⟨b + i.1 - b, by omega⟩) =
        treeLevelEval b opFn L (fun j => x ⟨2 ^ L * b + j.1, by
          have hj := j.isLt
          rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, two_mul]; omega⟩) := by
      funext i
      rw [dif_neg (by omega)]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left b i.1)
    rw [h_left_eq, h_right_eq, ih, ih]
    have hsplit : (List.ofFn fun c : Fin (2 ^ (L + 1)) =>
        inv (fun j => x ⟨c.1 * b + j.1, by have hc := c.isLt; have hj := j.isLt; nlinarith⟩)) =
      (List.ofFn fun c : Fin (2 ^ L) =>
        inv (fun j => x ⟨c.1 * b + j.1, by
          have hc := c.isLt; have hj := j.isLt
          have : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
          nlinarith⟩)) ++
      (List.ofFn fun c : Fin (2 ^ L) =>
        inv (fun j => x ⟨2 ^ L * b + (c.1 * b + j.1), by
          have hc := c.isLt; have hj := j.isLt
          rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, two_mul]; nlinarith⟩)) := by
      have hpow : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [pow_succ, mul_two]
      refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
      · simp [hpow]
      · simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with h
        · rfl
        · congr 1; funext j; congr 1; apply Fin.ext; dsimp
          have hsub : 2 ^ L + (i - 2 ^ L) = i := by omega
          calc i * b + j.1 = (2 ^ L + (i - 2 ^ L)) * b + j.1 := by rw [hsub]
            _ = 2 ^ L * b + ((i - 2 ^ L) * b + j.1) := by ring
    rw [hsplit, List.prod_append]

lemma binaryTreeCombineCircuit_eval_hom {M : Type*} [Monoid M]
    (k b : ℕ) (op : BoolCircuit) (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (idElem : Fin b → Bool) (inv : (Fin b → Bool) → M)
    (h_id : inv idElem = 1)
    (h_op : ∀ v : Fin (2 * b) → Bool,
      inv (fun o => op.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hopIn⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 hopOut.symm⟩) =
        inv (fun i => v ⟨i.1, by omega⟩) * inv (fun i => v ⟨b + i.1, by omega⟩))
    (x : Fin (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numInputs → Bool) :
    inv (fun o => (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩) =
      (List.ofFn fun i : Fin k =>
        inv (fun j => x ⟨i.1 * b + j.1, by
          rw [binaryTreeCombineCircuit_numInputs]
          have hi := i.isLt; have hj := j.isLt; nlinarith⟩)).prod := by
  by_cases hk : k = 0
  · subst hk
    have hconst : binaryTreeCombineCircuit 0 b op hopIn hopOut idElem = constCircuit 0 b idElem := by
      dsimp only [binaryTreeCombineCircuit]; rw [dif_pos rfl]
    have hev : (fun o : Fin b => (binaryTreeCombineCircuit 0 b op hopIn hopOut idElem).eval x
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs 0 b op hopIn hopOut idElem).symm⟩) =
        idElem := by
      funext o
      have hcon := boolCircuit_eval_congr_tree hconst x
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs 0 b op hopIn hopOut idElem).symm⟩
      have hx0 : (fun i : Fin (constCircuit 0 b idElem).numInputs =>
          x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs hconst).symm⟩) = fun _ => false := by
        funext i
        have hi : i.1 < 0 := Nat.lt_of_lt_of_eq i.isLt (constCircuit_numInputs 0 b idElem)
        omega
      rw [hcon, hx0]
      exact constCircuit_eval 0 b idElem (fun _ => false) ⟨o.1, _⟩
    rw [hev, h_id, List.ofFn_zero, List.prod_nil]
  · let L := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
    have hk_le_pow : k ≤ 2 ^ L := by
      dsimp only [L]
      split_ifs with hk1
      · norm_num; omega
      · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (k - 1)
        omega
    let pad := constCircuit (k * b) b idElem
    let tree := binaryTreeLevelCircuit L b op hopIn hopOut
    let wire : Fin tree.numInputs → Fin pad.numInputs ⊕ Fin pad.numOutputs := fun i =>
      if hi : i.1 < k * b then Sum.inl ⟨i.1, hi⟩
      else Sum.inr ⟨i.1 % b, by
        have hb : 0 < b := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
          subst h0
          have hti : i.1 < 2 ^ L * 0 := Nat.lt_of_lt_of_eq i.2 (binaryTreeLevelCircuit_numInputs L 0 op hopIn hopOut)
          omega
        exact Nat.mod_lt _ hb⟩
    have hcomb : binaryTreeCombineCircuit k b op hopIn hopOut idElem = composeCircuit pad tree wire := by
      dsimp only [binaryTreeCombineCircuit]; rw [dif_neg hk]
    let xTree : Fin tree.numInputs → Bool := fun i =>
      if hi : i.1 < k * b then x ⟨i.1, by rw [binaryTreeCombineCircuit_numInputs]; exact hi⟩
      else idElem ⟨i.1 % b, by
        have hb : 0 < b := by
          by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0
          subst h0
          have hti : i.1 < 2 ^ L * 0 := Nat.lt_of_lt_of_eq i.2 (binaryTreeLevelCircuit_numInputs L 0 op hopIn hopOut)
          omega
        exact Nat.mod_lt _ hb⟩
    have hev : ∀ o : Fin b,
        (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩ =
        tree.eval xTree ⟨o.1, by dsimp only [tree]; rw [binaryTreeLevelCircuit_numOutputs]; exact o.isLt⟩ := by
      intro o
      let o_comb : Fin (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numOutputs :=
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩
      have hcon := boolCircuit_eval_congr_tree hcomb x o_comb
      let o_tree : Fin tree.numOutputs :=
        ⟨o.1, by dsimp only [tree]; rw [binaryTreeLevelCircuit_numOutputs]; exact o.isLt⟩
      have hcon' : (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x o_comb =
          (composeCircuit pad tree wire).eval
            (fun i : Fin pad.numInputs =>
              x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs hcomb).symm⟩)
            o_tree :=
        hcon.trans (congrArg _ (Fin.ext rfl))
      have hce := composeCircuit_eval pad tree wire
        (fun i : Fin pad.numInputs =>
          x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs hcomb).symm⟩)
        o_tree
      have hce' : (composeCircuit pad tree wire).eval
            (fun i : Fin pad.numInputs =>
              x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs hcomb).symm⟩)
            o_tree = tree.eval xTree o_tree := by
        refine hce.trans (congrArg (fun f => tree.eval f o_tree) (funext fun i => ?_))
        dsimp only [wire, xTree]
        by_cases hi : i.1 < k * b
        · rw [dif_pos hi, dif_pos hi]
        · rw [dif_neg hi, dif_neg hi]
          exact constCircuit_eval (k * b) b idElem _ ⟨i.1 % b, _⟩
      exact hcon'.trans hce'
    have htree : (fun o : Fin b => (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩) =
        treeLevelEval b
          (fun v o => op.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hopIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 hopOut.symm⟩)
          L (fun i => xTree ⟨i.1, Nat.lt_of_lt_of_eq i.2 (binaryTreeLevelCircuit_numInputs L b op hopIn hopOut).symm⟩) := by
      funext o
      exact (hev o).trans (binaryTreeLevelCircuit_eval L b op hopIn hopOut xTree _)
    rw [htree, treeLevelEval_hom b _ inv h_op L]
    have hxTree_lt : ∀ (idx : ℕ) (_hidx : idx < k) (j : Fin b)
        (h1 : idx * b + j.1 < tree.numInputs)
        (h2 : idx * b + j.1 < (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numInputs),
        xTree ⟨idx * b + j.1, h1⟩ = x ⟨idx * b + j.1, h2⟩ := by
      intro idx hidx j h1 h2
      have hlt2 : idx * b + j.1 < k * b := by have hj := j.isLt; nlinarith
      exact dif_pos hlt2
    have hxTree_ge : ∀ (idx : ℕ) (_hidx : k ≤ idx) (j : Fin b)
        (h1 : idx * b + j.1 < tree.numInputs),
        xTree ⟨idx * b + j.1, h1⟩ = idElem j := by
      intro idx hidx j h1
      have hge : ¬ (idx * b + j.1 < k * b) := by
        have : k * b ≤ idx * b := Nat.mul_le_mul_right b hidx
        omega
      refine (dif_neg hge).trans (congrArg idElem (Fin.ext ?_))
      dsimp; rw [mul_comm idx b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hlist : (List.ofFn fun c : Fin (2 ^ L) =>
        inv (fun j => xTree ⟨c.1 * b + j.1, by
          rw [binaryTreeLevelCircuit_numInputs]; have hc := c.isLt; have hj := j.isLt; nlinarith⟩)) =
      (List.ofFn fun i : Fin k =>
        inv (fun j => x ⟨i.1 * b + j.1, by rw [binaryTreeCombineCircuit_numInputs]; have hi := i.isLt; have hj := j.isLt; nlinarith⟩)) ++
      List.replicate (2 ^ L - k) (1 : M) := by
      refine List.ext_getElem ?_ fun idx h1 h2 => ?_
      · simp [hk_le_pow]
      · simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_replicate]
        split_ifs with hlt
        · exact congrArg inv (funext fun j => hxTree_lt idx hlt j _ _)
        · rw [← h_id]
          exact congrArg inv (funext fun j => hxTree_ge idx (Nat.le_of_not_lt hlt) j _)
    rw [hlist, List.prod_append, List.prod_replicate, one_pow, mul_one]

private lemma binaryTreeCombineCircuit_eval_addHom {M : Type*} [AddMonoid M]
    (k b : ℕ) (op : BoolCircuit) (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b)
    (idElem : Fin b → Bool) (inv : (Fin b → Bool) → M)
    (h_id : inv idElem = 0)
    (h_op : ∀ v : Fin (2 * b) → Bool,
      inv (fun o => op.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hopIn⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 hopOut.symm⟩) =
        inv (fun i => v ⟨i.1, by omega⟩) + inv (fun i => v ⟨b + i.1, by omega⟩))
    (x : Fin (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numInputs → Bool) :
    inv (fun o => (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩) =
      (List.ofFn fun i : Fin k =>
        inv (fun j => x ⟨i.1 * b + j.1, by
          rw [binaryTreeCombineCircuit_numInputs]
          have hi := i.isLt; have hj := j.isLt; nlinarith⟩)).sum := by
  let invM : (Fin b → Bool) → Multiplicative M := fun v => Multiplicative.ofAdd (inv v)
  have hprod := binaryTreeCombineCircuit_eval_hom (M := Multiplicative M) k b op hopIn hopOut idElem invM
    (by simp [invM, h_id])
    (fun v => by
      have hv := congrArg Multiplicative.ofAdd (h_op v)
      simpa [invM, ofAdd_add] using hv) x
  have hsum : (Multiplicative.toAdd (invM (fun o => (binaryTreeCombineCircuit k b op hopIn hopOut idElem).eval x
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs k b op hopIn hopOut idElem).symm⟩))) =
      Multiplicative.toAdd (List.ofFn fun i : Fin k => invM (fun j => x ⟨i.1 * b + j.1, by
        rw [binaryTreeCombineCircuit_numInputs]; have hi := i.isLt; have hj := j.isLt; nlinarith⟩)).prod :=
    congrArg Multiplicative.toAdd hprod
  have hmap : (List.ofFn fun i : Fin k => invM (fun j => x ⟨i.1 * b + j.1, by
        rw [binaryTreeCombineCircuit_numInputs]; have hi := i.isLt; have hj := j.isLt; nlinarith⟩)) =
      (List.ofFn fun i : Fin k => inv (fun j => x ⟨i.1 * b + j.1, by
        rw [binaryTreeCombineCircuit_numInputs]; have hi := i.isLt; have hj := j.isLt; nlinarith⟩)).map Multiplicative.ofAdd := by
    rw [List.map_ofFn]; rfl
  rw [hmap, toAdd_list_prod] at hsum
  exact hsum

private lemma sum_fin_eq_range {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin n → α) :
    ∑ i : Fin n, f i = ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := by
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, (if hk : i.1 < n then f ⟨i.1, hk⟩ else 0) :=
    Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
  exact h1.trans (Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) n)

lemma bitsToNat_lt_two_pow {b : ℕ} (v : Fin b → Bool) : bitsToNat v < 2 ^ b := by
  induction b with
  | zero => simp [bitsToNat]
  | succ b ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hlt := ih (fun i => v i.castSucc)
    simp only [bitsToNat] at hlt
    have hpow : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    have hlast : (if v (Fin.last b) then 2 ^ (Fin.last b).1 else 0) ≤ 2 ^ b := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc, Fin.val_last] at *
    omega

lemma bitsToInt_bounds {b : ℕ} (hb : 0 < b) (v : Fin b → Bool) :
    -(2 ^ (b - 1) : ℤ) ≤ bitsToInt v ∧ bitsToInt v < (2 ^ (b - 1) : ℤ) := by
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
  have hcast : ∀ (m : ℕ) (hm : m ≤ b), (∑ i : Fin m, if v ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ then (2 ^ i.1 : ℤ) else 0) < (2 ^ m : ℤ) := by
    intro m hm
    have := bitsToNat_lt_two_pow (fun i : Fin m => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩)
    simp only [bitsToNat] at this
    exact_mod_cast this
  have hge0 : ∀ (u : Fin b → Bool), (0 : ℤ) ≤ ∑ i : Fin b, if u i then (2 ^ i.1 : ℤ) else 0 :=
    fun u => Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  dsimp only [bitsToInt]
  rw [dif_neg hb0]
  let lower : ℤ := ∑ i : Fin (b - 1), if v ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩ then (2 ^ i.1 : ℤ) else 0
  have hsplit : (∑ i : Fin b, if v i then (2 ^ i.1 : ℤ) else 0) =
      lower + (if v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then (2 ^ (b - 1) : ℤ) else 0) := by
    dsimp only [lower]
    rw [sum_fin_eq_range, sum_fin_eq_range]
    conv_lhs => rw [show Finset.range b = Finset.range ((b - 1) + 1) from congrArg Finset.range hb_eq]
    rw [Finset.sum_range_succ, dif_pos (Nat.sub_lt hb Nat.zero_lt_one)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [dif_pos (by omega), dif_pos hk]
  have hlower_lt : lower < (2 ^ (b - 1) : ℤ) := hcast (b - 1) (Nat.sub_le _ _)
  have hlower_ge : (0 : ℤ) ≤ lower := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hpow_eq : (2 ^ b : ℤ) = 2 * (2 ^ (b - 1) : ℤ) := by
    conv_lhs => rw [hb_eq, pow_succ']
  rw [hsplit]
  by_cases hmsb : v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  · simp only [hmsb, ↓reduceIte, hpow_eq]
    constructor <;> linarith [hlower_lt, hlower_ge]
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte]
    constructor <;> linarith [hlower_lt, hlower_ge]

lemma bitsToInt_emod_eq_bitsToNat {b : ℕ} (hb : 0 < b) (v : Fin b → Bool) :
    bitsToInt v % (2 ^ b : ℤ) = (bitsToNat v : ℤ) := by
  have hb0 : b ≠ 0 := Nat.ne_of_gt hb
  have hnat_lt : (bitsToNat v : ℤ) < (2 ^ b : ℤ) := by exact_mod_cast bitsToNat_lt_two_pow v
  have hnat_ge : (0 : ℤ) ≤ (bitsToNat v : ℤ) := Int.natCast_nonneg _
  have huns : (∑ i : Fin b, if v i then (2 ^ i.1 : ℤ) else 0) = (bitsToNat v : ℤ) := by
    rw [bitsToNat]; push_cast; rfl
  dsimp only [bitsToInt]
  rw [dif_neg hb0, huns]
  split_ifs
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt hnat_ge hnat_lt]
  · exact Int.emod_eq_of_lt hnat_ge hnat_lt

lemma int_eq_of_bounds_of_emod_eq {M : ℤ} {x y : ℤ} (_hM : 0 < M)
    (hx1 : -M ≤ x) (hx2 : x < M) (hy1 : -M ≤ y) (hy2 : y < M)
    (hmod : x % (2 * M) = y % (2 * M)) : x = y := by
  have hx' : (x + M) % (2 * M) = x + M := Int.emod_eq_of_lt (by omega) (by omega)
  have hy' : (y + M) % (2 * M) = y + M := Int.emod_eq_of_lt (by omega) (by omega)
  have heq : (x + M) % (2 * M) = (y + M) % (2 * M) := by
    rw [Int.add_emod, hmod, ← Int.add_emod]
  rw [hx', hy'] at heq
  omega

private lemma boolCircuit_eval_congr_loc {C D : BoolCircuit} (h : C = D)
    (x : Fin C.numInputs → Bool) (o : Fin C.numOutputs) :
    C.eval x o = D.eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (congrArg BoolCircuit.numInputs h).symm⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (congrArg BoolCircuit.numOutputs h)⟩ := by
  subst h; rfl

lemma hasParamDirectCircuitGen_congr_loc {k : ℕ} {C D : ℕ → (Fin k → ℕ) → BoolCircuit}
    (h : ∀ n p, C n p = D n p) (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen k D := by
  have hfun : C = D := funext fun n => funext fun p => h n p
  subst hfun; exact hC

private lemma ifLt_loc {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p < b n p then f n p else g n p := by
  let cl := isLogspaceComputableFn_closure
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (cl.2.2.2.2.2.2.2.2.2.1 k (fun n p => b n p - a n p) f g
      (cl.2.2.2.2.1 k _ _ hb ha) hf hg)
  by_cases h : a n p < b n p
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

lemma ifLtI_loc {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p < b n p then f n p else g n p :=
  ifLt_loc a b f g ha hb hf hg

private lemma ifLe_loc {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p ≤ b n p then f n p else g n p := by
  refine isLogspaceComputableFn_congr (fun n p => ?_) (ifLt_loc b a g f hb ha hg hf)
  by_cases h : a n p ≤ b n p
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

lemma ifLeI_loc {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p ≤ b n p then f n p else g n p :=
  ifLe_loc a b f g ha hb hf hg

private lemma ifEq_loc {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p = b n p then f n p else g n p := by
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (ifLe_loc a b (fun n p => if b n p ≤ a n p then f n p else g n p) g ha hb
      (ifLe_loc b a f g hb ha hf hg) hg)
  by_cases h : a n p = b n p
  · simp [h]
  · have h1 : ¬ (a n p ≤ b n p ∧ b n p ≤ a n p) := fun ⟨h1, h2⟩ => h (le_antisymm h1 h2)
    by_cases hab : a n p ≤ b n p
    · have hba : ¬ b n p ≤ a n p := fun h2 => h1 ⟨hab, h2⟩
      simp [h, hab, hba]
    · simp [h, hab]

lemma ifEqI_loc {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p = b n p then f n p else g n p :=
  ifEq_loc a b f g ha hb hf hg

lemma composeCircuit_inr_id_loc {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC₁ : HasParamDirectCircuitGen k C₁)
    (hC₂ : HasParamDirectCircuitGen k C₂)
    (h_lt : ∀ n p (i : Fin (C₂ n p).numInputs), i.1 < (C₁ n p).numOutputs) :
    HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (C₁ n p) (C₂ n p) (fun i => Sum.inr ⟨i.1, h_lt n p i⟩)) := by
  let cl := isLogspaceComputableFn_closure
  refine composeCircuit_preserve_paramDirectGen C₁ C₂
    (fun n p i => Sum.inr ⟨i.1, h_lt n p i⟩) hC₁ hC₂ ?_ ?_
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k))
        (isLogspaceComputableFn_weakenLast hC₂.numInputs_comp)
        (cl.1 (k + 1) 1) (cl.1 (k + 1) 0))
    dsimp only
    by_cases h : a (Fin.last k) < (C₂ n (fun i => a i.castSucc)).numInputs
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k))
        (isLogspaceComputableFn_weakenLast hC₂.numInputs_comp)
        (cl.2.1 (k + 1) (Fin.last k)) (cl.1 (k + 1) 0))
    dsimp only
    by_cases h : a (Fin.last k) < (C₂ n (fun i => a i.castSucc)).numInputs
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]

private lemma xorBitsCircuit_size_loc (b : ℕ) : (xorBitsCircuit b).size = 12 * b := by
  dsimp only [xorBitsCircuit]
  simp only [composeCircuit_size, parCircuit_size, shareParCircuit_size,
    bitwiseOpCircuit_size, wirePermCircuit_size, bitwiseNotCircuit_size]
  omega

private lemma xorBitsCircuit_circuitDepth_loc (b : ℕ) : (xorBitsCircuit b).circuitDepth ≤ 5 := by
  dsimp only [xorBitsCircuit]
  refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) _).trans ?_
  have h2 := shareParCircuit_circuitDepth (bitwiseOpCircuit b false) (bitwiseOpCircuit b true) (by simp)
  have h3 := bitwiseOpCircuit_circuitDepth b false
  have h4 := bitwiseOpCircuit_circuitDepth b true
  have h5 := parCircuit_circuitDepth (wirePermCircuit b b id) (bitwiseNotCircuit b)
  have h6 := wirePermCircuit_circuitDepth b b id
  have h7 := bitwiseNotCircuit_circuitDepth b
  omega

private lemma wp_congr_loc {ni no₁ no₂ : ℕ} (hno : no₁ = no₂)
    {f₁ : Fin no₁ → Fin ni} {f₂ : Fin no₂ → Fin ni}
    (hf : ∀ i : Fin no₁, (f₁ i).1 = (f₂ ⟨i.1, hno ▸ i.isLt⟩).1) :
    wirePermCircuit ni no₁ f₁ = wirePermCircuit ni no₂ f₂ := by
  subst hno; congr 1; funext i; exact Fin.ext (hf i)

lemma shareParArithmeticCircuit_congr_eq {A A' B B' : BoolCircuit}
    {h1 : A.numInputs = B.numInputs} {h2 : A'.numInputs = B'.numInputs}
    (hA : A = A') (hB : B = B') :
    shareParCircuit A B h1 = shareParCircuit A' B' h2 := by
  subst hA; subst hB; rfl

private lemma shareParArrayCircuit_congr_fn {ni no m : ℕ}
    {f₁ f₂ : Fin m → BoolCircuit} {hIn₁ hOut₁ hIn₂ hOut₂}
    (hf : ∀ i : Fin m, f₁ i = f₂ i) :
    shareParArrayCircuit ni no m f₁ hIn₁ hOut₁ =
      shareParArrayCircuit ni no m f₂ hIn₂ hOut₂ := by
  congr 1; funext i; exact hf i

lemma composeArithmeticCircuit_congr_eq {A A' B B' : BoolCircuit}
    (hA : A = A') (hB : B = B') {w w'}
    (hw : ∀ i : Fin B.numInputs,
      (match w i with
       | Sum.inl k => Sum.inl ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (congrArg BoolCircuit.numInputs hA)⟩
       | Sum.inr k => Sum.inr ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (congrArg BoolCircuit.numOutputs hA)⟩) =
      w' ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (congrArg BoolCircuit.numInputs hB)⟩) :
    composeCircuit A B w = composeCircuit A' B' w' := by
  subst hA; subst hB
  congr 1; funext i
  have hwi := hw i
  cases h : w i with
  | inl k => simp only [h] at hwi; exact hwi
  | inr k => simp only [h] at hwi; exact hwi

private lemma binaryTreeCombineCircuit_congr_proofs
    (m w : ℕ) (comb : BoolCircuit)
    (hIn₁ hIn₂ : comb.numInputs = 2 * w)
    (hOut₁ hOut₂ : comb.numOutputs = w)
    (idOut : Fin w → Bool) :
    binaryTreeCombineCircuit m w comb hIn₁ hOut₁ idOut =
      binaryTreeCombineCircuit m w comb hIn₂ hOut₂ idOut := rfl

private lemma xorBitsCircuit_hasParamDirectGen_loc {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => xorBitsCircuit (b n p)) := by
  let s1 := fun n p => shareParCircuit (bitwiseOpCircuit (b n p) false) (bitwiseOpCircuit (b n p) true)
    ((bitwiseOpCircuit_numInputs (b n p) false).trans (bitwiseOpCircuit_numInputs (b n p) true).symm)
  have hs1 : HasParamDirectCircuitGen k s1 :=
    shareParCircuit_preserve_paramDirectGen
      (fun n p => bitwiseOpCircuit (b n p) false) (fun n p => bitwiseOpCircuit (b n p) true)
      (fun n p => (bitwiseOpCircuit_numInputs (b n p) false).trans (bitwiseOpCircuit_numInputs (b n p) true).symm)
      (bitwiseOpCircuit_hasParamDirectGen b false hb) (bitwiseOpCircuit_hasParamDirectGen b true hb)
  have hs2 : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (s1 n p) (parCircuit (wirePermCircuit (b n p) (b n p) id) (bitwiseNotCircuit (b n p)))
        (fun i => Sum.inr ⟨i.1, by
          dsimp only [s1]
          rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
          have hi : i.1 < 2 * b n p := by
            have h := Nat.lt_of_lt_of_eq i.isLt (by rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
            omega
          omega⟩)) :=
    composeCircuit_inr_id_loc s1 _ hs1
      (parCircuit_preserve_paramDirectGen
        (fun n p => wirePermCircuit (b n p) (b n p) id)
        (fun n p => bitwiseNotCircuit (b n p))
        (wirePermCircuit_hasParamDirectGen b b (fun _ _ => id) hb hb (by
          let cl := isLogspaceComputableFn_closure
          refine isLogspaceComputableFn_congr (fun n a => ?_)
            (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k)) (isLogspaceComputableFn_weakenLast hb)
              (cl.2.1 (k + 1) (Fin.last k)) (cl.1 (k + 1) 0))
          dsimp only; split_ifs <;> rfl))
        (bitwiseNotCircuit_hasParamDirectGen b hb))
      (fun n p t => by
        dsimp only [s1]
        rw [shareParCircuit_numOutputs, bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        have ht : t.1 < 2 * b n p := by
          have h := Nat.lt_of_lt_of_eq t.isLt (by rw [parCircuit_numInputs, wirePermCircuit_numInputs, bitwiseNotCircuit_numInputs])
          omega
        omega)
  exact composeCircuit_inr_id_loc _ _ hs2 (bitwiseOpCircuit_hasParamDirectGen b true hb)
    (fun n p t => by
      dsimp only [s1]
      rw [composeCircuit_numOutputs, parCircuit_numOutputs, wirePermCircuit_numOutputs, bitwiseNotCircuit_numOutputs]
      have h := Nat.lt_of_lt_of_eq t.2 (bitwiseOpCircuit_numInputs _ _)
      omega)

private lemma xorBitsCircuit_eval_loc (b : ℕ) (x : Fin (xorBitsCircuit b).numInputs → Bool)
    (o : Fin (xorBitsCircuit b).numOutputs) :
    (xorBitsCircuit b).eval x o =
      xor (x ⟨o.1, by have := o.isLt; simp [xorBitsCircuit_numOutputs] at this; simp [xorBitsCircuit_numInputs]; omega⟩)
          (x ⟨b + o.1, by have := o.isLt; simp [xorBitsCircuit_numOutputs] at this; simp [xorBitsCircuit_numInputs]; omega⟩) :=
  xorBitsCircuit_eval b x o

private def claTermSafe (b i j : ℕ) : BoolCircuit :=
  if h : j < i ∧ i ≤ b then
    composeCircuit
      (wirePermCircuit (3 * b) (i - j) fun t =>
        if t.1 = 0 then ⟨j, by omega⟩ else ⟨b + j + t.1, by omega⟩)
      (balancedBoolTreeCircuit (i - j) false)
      (fun t => Sum.inr ⟨t.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩)
  else constCircuit (3 * b) 1 (fun _ => false)

@[simp] private lemma claTermSafe_numInputs (b i j : ℕ) : (claTermSafe b i j).numInputs = 3 * b := by
  dsimp only [claTermSafe]; split_ifs
  · rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
  · rw [constCircuit_numInputs]

@[simp] private lemma claTermSafe_numOutputs (b i j : ℕ) : (claTermSafe b i j).numOutputs = 1 := by
  dsimp only [claTermSafe]; split_ifs
  · rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]
  · rw [constCircuit_numOutputs]

private lemma claTermSafe_hasParamDirectGen {k : ℕ}
    (b i j : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b)
    (hi : IsLogspaceComputableFn k i)
    (hj : IsLogspaceComputableFn k j) :
    HasParamDirectCircuitGen k (fun n p => claTermSafe (b n p) (i n p) (j n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hcond : IsLogspaceComputableFn k (fun n p => if j n p < i n p ∧ i n p ≤ b n p then 1 else 0) := by
    refine isLogspaceComputableFn_congr (fun n p => ?_)
      (ifLtI_loc hj hi (ifLeI_loc hi hb (cl.1 k 1) (cl.1 k 0)) (cl.1 k 0))
    split_ifs <;> simp_all
  have hconst : HasParamDirectCircuitGen k (fun n p => constCircuit (3 * b n p) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen _ _ (fun _ _ _ => false)
      (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) (cl.1 k 1)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  have hlen : IsLogspaceComputableFn k (fun n p => if j n p < i n p ∧ i n p ≤ b n p then i n p - j n p else 0) :=
    isLogspaceComputableFn_congr (fun n p => by split_ifs <;> simp_all)
      (ifEqI_loc hcond (cl.1 k 1) (cl.2.2.2.2.1 k _ _ hi hj) (cl.1 k 0))
  have hwp : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (3 * b n p) (if j n p < i n p ∧ i n p ≤ b n p then i n p - j n p else 0)
        (fun t => if h : j n p < i n p ∧ i n p ≤ b n p then
            if t.1 = 0 then ⟨j n p, by have ht := t.isLt; simp only [if_pos h] at ht; omega⟩
            else ⟨b n p + j n p + t.1, by have ht := t.isLt; simp only [if_pos h] at ht; omega⟩
          else ⟨0, by have ht := t.isLt; simp only [if_neg h] at ht; omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) hlen ?_
    let last := cl.2.1 (k + 1) (Fin.last k)
    let b' := isLogspaceComputableFn_weakenLast hb
    let i' := isLogspaceComputableFn_weakenLast hi
    let j' := isLogspaceComputableFn_weakenLast hj
    let len' := isLogspaceComputableFn_weakenLast hlen
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last len'
        (ifEqI_loc last (cl.1 (k + 1) 0) j'
          (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.1 (k + 1) _ _ b' j') last))
        (cl.1 (k + 1) 0))
    dsimp only [last, b', i', j', len']
    by_cases ht : a (Fin.last k) < (if j n (fun x => a x.castSucc) < i n (fun x => a x.castSucc) ∧ i n (fun x => a x.castSucc) ≤ b n (fun x => a x.castSucc) then i n (fun x => a x.castSucc) - j n (fun x => a x.castSucc) else 0)
    · rw [dif_pos ht, if_pos ht]
      have hji : j n (fun x => a x.castSucc) < i n (fun x => a x.castSucc) ∧ i n (fun x => a x.castSucc) ≤ b n (fun x => a x.castSucc) := by
        by_contra hneg; rw [if_neg hneg] at ht; omega
      rw [dif_pos hji]
      by_cases ht0 : a (Fin.last k) = 0 <;> simp [ht0]
    · rw [dif_neg ht, if_neg ht]
  have htree : HasParamDirectCircuitGen k (fun n p =>
      balancedBoolTreeCircuit (if j n p < i n p ∧ i n p ≤ b n p then i n p - j n p else 0) false) :=
    balancedBoolTreeCircuit_hasParamDirectGen _ false hlen
  have hcomp := composeCircuit_inr_id_loc _ _ hwp htree (fun n p t => by
    rw [wirePermCircuit_numOutputs]
    exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _))
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_)
    (hasParamDirectCircuitGen_ite (fun n p => if j n p < i n p ∧ i n p ≤ b n p then 1 else 0)
      (fun n p => constCircuit (3 * b n p) 1 (fun _ => false)) _ hcond hconst hcomp)
  dsimp only [claTermSafe]
  by_cases hji : j n p < i n p ∧ i n p ≤ b n p
  · have hc1 : (if j n p < i n p ∧ i n p ≤ b n p then 1 else 0) ≠ 0 := by simp [hji]
    have hno : (if j n p < i n p ∧ i n p ≤ b n p then i n p - j n p else 0) = i n p - j n p := if_pos hji
    rw [if_neg hc1, dif_pos hji]
    exact composeArithmeticCircuit_congr_eq (wp_congr_loc hno (fun t => by dsimp only; rw [dif_pos hji]))
      (by simp [hji]) (fun _ => rfl)
  · have hc0 : (if j n p < i n p ∧ i n p ≤ b n p then 1 else 0) = 0 := by simp [hji]
    rw [if_pos hc0, dif_neg hji]

private def claCarrySafe (b i : ℕ) : BoolCircuit :=
  if h : i = 0 then constCircuit (3 * b) 1 (fun _ => false)
  else
    let allTerms := shareParArrayCircuit (3 * b) 1 i (fun j => claTermSafe b i j.1)
      (fun j => claTermSafe_numInputs b i j.1) (fun j => claTermSafe_numOutputs b i j.1)
    composeCircuit allTerms (balancedBoolTreeCircuit i true) fun t =>
      Sum.inr ⟨t.1, by rw [shareParArrayCircuit_numOutputs, mul_one]; exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _)⟩

@[simp] private lemma claCarrySafe_numInputs (b i : ℕ) : (claCarrySafe b i).numInputs = 3 * b := by
  dsimp only [claCarrySafe]; split_ifs
  · rw [constCircuit_numInputs]
  · rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]

@[simp] private lemma claCarrySafe_numOutputs (b i : ℕ) : (claCarrySafe b i).numOutputs = 1 := by
  dsimp only [claCarrySafe]; split_ifs
  · rw [constCircuit_numOutputs]
  · rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]

private lemma claCarrySafe_hasParamDirectGen {k : ℕ}
    (b i : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) (hi : IsLogspaceComputableFn k i) :
    HasParamDirectCircuitGen k (fun n p => claCarrySafe (b n p) (i n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hconst : HasParamDirectCircuitGen k (fun n p => constCircuit (3 * b n p) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen _ _ (fun _ _ _ => false)
      (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) (cl.1 k 1)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  have hterms : HasParamDirectCircuitGen (k + 1) (fun n a =>
      claTermSafe (b n fun x => a x.castSucc) (i n fun x => a x.castSucc) (a (Fin.last k))) :=
    claTermSafe_hasParamDirectGen _ _ _
      (isLogspaceComputableFn_weakenLast hb) (isLogspaceComputableFn_weakenLast hi) (cl.2.1 (k + 1) (Fin.last k))
  have hall : HasParamDirectCircuitGen k (fun n p =>
      shareParArrayCircuit (3 * b n p) 1 (i n p)
        (fun j => claTermSafe (b n p) (i n p) j.1)
        (fun j => claTermSafe_numInputs _ _ _) (fun j => claTermSafe_numOutputs _ _ _)) := by
    have hspa := shareParArrayCircuit_preserve_paramDirectGen (fun n p => 3 * b n p) (fun _ _ => 1) i
      (fun n a => claTermSafe (b n fun x => a x.castSucc) (i n fun x => a x.castSucc) (a (Fin.last k)))
      (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) (cl.1 k 1) hi hterms
      (fun n p j => by simp) (fun n p j => by simp)
    exact hasParamDirectCircuitGen_congr_loc (fun n p => shareParArrayCircuit_congr_fn (fun j => by simp)) hspa
  have htree : HasParamDirectCircuitGen k (fun n p => balancedBoolTreeCircuit (i n p) true) :=
    balancedBoolTreeCircuit_hasParamDirectGen i true hi
  have hnz := composeCircuit_inr_id_loc _ _ hall htree (fun n p t => by
    rw [shareParArrayCircuit_numOutputs, mul_one]
    exact Nat.lt_of_lt_of_eq t.2 (balancedBoolTreeCircuit_numInputs _ _))
  exact hasParamDirectCircuitGen_congr_loc (fun n p => by
    dsimp only [claCarrySafe]; split_ifs <;> rfl)
    (hasParamDirectCircuitGen_ite i _ _ hi hconst hnz)

lemma claAddCircuit_hasParamDirectGen_param {k : ℕ}
    (b : ℕ → (Fin k → ℕ) → ℕ) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => claAddCircuit (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hgpXor : HasParamDirectCircuitGen k (fun n p =>
      shareParCircuit
        (shareParCircuit (bitwiseOpCircuit (b n p) true) (bitwiseOpCircuit (b n p) false)
          ((bitwiseOpCircuit_numInputs (b n p) true).trans (bitwiseOpCircuit_numInputs (b n p) false).symm))
        (xorBitsCircuit (b n p)) (by
          rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs])) :=
    shareParCircuit_preserve_paramDirectGen
      (fun n p => shareParCircuit (bitwiseOpCircuit (b n p) true) (bitwiseOpCircuit (b n p) false)
        ((bitwiseOpCircuit_numInputs (b n p) true).trans (bitwiseOpCircuit_numInputs (b n p) false).symm))
      (fun n p => xorBitsCircuit (b n p))
      (fun n p => by rw [shareParCircuit_numInputs, bitwiseOpCircuit_numInputs, xorBitsCircuit_numInputs])
      (shareParCircuit_preserve_paramDirectGen
        (fun n p => bitwiseOpCircuit (b n p) true) (fun n p => bitwiseOpCircuit (b n p) false)
        (fun n p => (bitwiseOpCircuit_numInputs (b n p) true).trans (bitwiseOpCircuit_numInputs (b n p) false).symm)
        (bitwiseOpCircuit_hasParamDirectGen b true hb) (bitwiseOpCircuit_hasParamDirectGen b false hb))
      (xorBitsCircuit_hasParamDirectGen_loc b hb)
  have hcarries : HasParamDirectCircuitGen k (fun n p =>
      shareParArrayCircuit (3 * b n p) 1 (b n p + 1)
        (fun i => claCarrySafe (b n p) i.1)
        (fun i => claCarrySafe_numInputs _ _) (fun i => claCarrySafe_numOutputs _ _)) := by
    have hspa := shareParArrayCircuit_preserve_paramDirectGen (fun n p => 3 * b n p) (fun _ _ => 1)
      (fun n p => b n p + 1)
      (fun n a => claCarrySafe (b n fun x => a x.castSucc) (a (Fin.last k)))
      (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) (cl.1 k 1) (cl.2.2.2.1 k _ _ hb (cl.1 k 1))
      (claCarrySafe_hasParamDirectGen _ _ (isLogspaceComputableFn_weakenLast hb) (cl.2.1 (k + 1) (Fin.last k)))
      (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    exact hasParamDirectCircuitGen_congr_loc (fun n p => shareParArrayCircuit_congr_fn (fun i => by simp)) hspa
  have hwp : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (3 * b n p) (b n p) (fun k' => ⟨2 * b n p + k'.1, by have := k'.isLt; omega⟩)) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ (cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb) hb ?_
    let last := cl.2.1 (k + 1) (Fin.last k)
    let b' := isLogspaceComputableFn_weakenLast hb
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last b' (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) b') last)
        (cl.1 (k + 1) 0))
    dsimp only [last, b']; split_ifs <;> rfl
  have hcax : HasParamDirectCircuitGen k (fun n p =>
      shareParCircuit
        (wirePermCircuit (3 * b n p) (b n p) (fun k' => ⟨2 * b n p + k'.1, by have := k'.isLt; omega⟩))
        (shareParArrayCircuit (3 * b n p) 1 (b n p + 1)
          (fun i => claCarrySafe (b n p) i.1)
          (fun i => claCarrySafe_numInputs _ _) (fun i => claCarrySafe_numOutputs _ _))
        (by rw [wirePermCircuit_numInputs, shareParArrayCircuit_numInputs])) :=
    shareParCircuit_preserve_paramDirectGen
      (fun n p => wirePermCircuit (3 * b n p) (b n p) (fun k' => ⟨2 * b n p + k'.1, by have := k'.isLt; omega⟩))
      (fun n p => shareParArrayCircuit (3 * b n p) 1 (b n p + 1)
        (fun i => claCarrySafe (b n p) i.1)
        (fun i => claCarrySafe_numInputs _ _) (fun i => claCarrySafe_numOutputs _ _))
      (fun n p => by rw [wirePermCircuit_numInputs, shareParArrayCircuit_numInputs])
      hwp hcarries
  have hstage2 := composeCircuit_inr_id_loc _ _ hgpXor hcax (fun n p i => by
    rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs,
      bitwiseOpCircuit_numOutputs, bitwiseOpCircuit_numOutputs, xorBitsCircuit_numOutputs]
    exact Nat.lt_of_lt_of_eq i.isLt (by rw [shareParCircuit_numInputs, wirePermCircuit_numInputs]; ring))
  have hfinalXor : HasParamDirectCircuitGen k (fun n p => parCircuit (xorBitsCircuit (b n p)) (wirePermCircuit 1 1 id)) :=
    parCircuit_preserve_paramDirectGen _ _ (xorBitsCircuit_hasParamDirectGen_loc b hb)
      (wirePermCircuit_hasParamDirectGen _ _ (fun _ _ => id) (cl.1 k 1) (cl.1 k 1)
        (isLogspaceComputableFn_congr (fun n a => by
          split_ifs <;> simp)
          (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k)) (cl.1 (k + 1) 1) (cl.1 (k + 1) 0) (cl.1 (k + 1) 0))))
  have hfull := composeCircuit_preserve_paramDirectGen _ _
    (fun n p i =>
      let hi : i.1 < 2 * b n p + 1 := Nat.lt_of_lt_of_eq i.2
        (by rw [parCircuit_numInputs, xorBitsCircuit_numInputs, wirePermCircuit_numInputs])
      if hi1 : i.1 < b n p then Sum.inr ⟨i.1, by
        rw [composeCircuit_numOutputs, shareParCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs]
        omega⟩
      else if hi2 : i.1 < 2 * b n p then Sum.inr ⟨b n p + (i.1 - b n p), by
        rw [composeCircuit_numOutputs, shareParCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs]
        omega⟩
      else Sum.inr ⟨2 * b n p, by
        rw [composeCircuit_numOutputs, shareParCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs]
        omega⟩)
    hstage2 hfinalXor
    (by
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k))
          (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) (isLogspaceComputableFn_weakenLast hb)) (cl.1 (k + 1) 1))
          (cl.1 (k + 1) 1) (cl.1 (k + 1) 0))
      dsimp only
      by_cases h : a (Fin.last k) < (parCircuit (xorBitsCircuit (b n (fun x => a x.castSucc))) (wirePermCircuit 1 1 id)).numInputs
      · have h' : a (Fin.last k) < 2 * b n (fun x => a x.castSucc) + 1 := by simpa using h
        rw [dif_pos h, if_pos h']
        split_ifs <;> rfl
      · have h' : ¬ a (Fin.last k) < 2 * b n (fun x => a x.castSucc) + 1 := by simpa using h
        rw [dif_neg h, if_neg h'])
    (by
      let last := cl.2.1 (k + 1) (Fin.last k)
      let b' := isLogspaceComputableFn_weakenLast hb
      let ni' := cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) b') (cl.1 (k + 1) 1)
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc last ni'
          (ifLtI_loc last b' last
            (ifLtI_loc last (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) b') last (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) b')))
          (cl.1 (k + 1) 0))
      dsimp only [last, b', ni']
      by_cases h : a (Fin.last k) < (parCircuit (xorBitsCircuit (b n (fun x => a x.castSucc))) (wirePermCircuit 1 1 id)).numInputs
      · have h' : a (Fin.last k) < 2 * b n (fun x => a x.castSucc) + 1 := by simpa using h
        rw [dif_pos h, if_pos h']
        by_cases h1 : a (Fin.last k) < b n (fun x => a x.castSucc)
        · simp [h1]
        · by_cases h2 : a (Fin.last k) < 2 * b n (fun x => a x.castSucc)
          · simp [h1, h2]; omega
          · simp [h1, h2]
      · have h' : ¬ a (Fin.last k) < 2 * b n (fun x => a x.castSucc) + 1 := by simpa using h
        rw [dif_neg h, if_neg h'])
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_) hfull
  dsimp only [claAddCircuit]
  refine composeArithmeticCircuit_congr_eq ?_ rfl ?_
  · refine composeArithmeticCircuit_congr_eq rfl (shareParArithmeticCircuit_congr_eq rfl ?_) (fun _ => rfl)
    refine shareParArrayCircuit_congr_fn fun i => ?_
    dsimp only [claCarrySafe]
    by_cases hi0 : i.1 = 0
    · rw [dif_pos hi0, dif_pos hi0]
    · rw [dif_neg hi0, dif_neg hi0]
      exact composeArithmeticCircuit_congr_eq (shareParArrayCircuit_congr_fn fun j => by
        have hji : j.1 < i.1 ∧ i.1 ≤ b n p := ⟨j.isLt, Nat.lt_succ_iff.mp i.isLt⟩
        dsimp only [claTermSafe]; rw [dif_pos hji]) rfl (fun _ => rfl)
  · intro i
    have hi1_lt : i.1 < 2 * b n p + 1 := by simpa using i.isLt
    dsimp only
    by_cases h1 : i.1 < b n p <;> by_cases h2 : i.1 < 2 * b n p <;> simp [h1, h2]

private lemma fullAdder_nat (a b c : Bool) :
    (if xor (xor a b) c then 1 else 0) +
      2 * (if (a && b || a && c) || b && c then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> simp

lemma signExt_bitsToNat_zmod {b w : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w) (v : Fin b → Bool) :
    (bitsToNat (fun i : Fin w =>
      if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) : ZMod (2 ^ w)) =
      (bitsToInt v : ZMod (2 ^ w)) := by
  let ext : Fin w → Bool := fun i =>
    if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  have hlow : bitsToNat (fun i : Fin b => ext ⟨i.1, Nat.lt_of_lt_of_le i.2 hbw⟩) = bitsToNat v := by
    unfold bitsToNat
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ext, dif_pos i.isLt]
  have hsplit : bitsToNat ext =
      bitsToNat v + ∑ k ∈ Finset.Ico b w, if v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then 2 ^ k else 0 := by
    rw [← hlow, bitsToNat, bitsToNat]
    have h1 : (∑ i : Fin w, if ext i then 2 ^ i.1 else 0) =
        ∑ k ∈ Finset.range w, if hk : k < w then if ext ⟨k, hk⟩ then 2 ^ k else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    have h2 : (∑ i : Fin b, if ext ⟨i.1, Nat.lt_of_lt_of_le i.2 hbw⟩ then 2 ^ i.1 else 0) =
        ∑ k ∈ Finset.range b, if hk : k < w then if ext ⟨k, hk⟩ then 2 ^ k else 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by rw [dif_pos (Nat.lt_of_lt_of_le i.2 hbw)]
    rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ hbw]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    simp only [ext, dif_pos hk.2, dif_neg (by omega : ¬ k < b)]
  have hb0 : b ≠ 0 := by omega
  dsimp only [bitsToInt]
  rw [dif_neg hb0]
  have huns : (∑ i : Fin b, if v i then (2 ^ i.1 : ℤ) else 0) = (bitsToNat v : ℤ) := by
    rw [bitsToNat]; push_cast; rfl
  rw [huns, hsplit]
  by_cases hmsb : v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  · simp only [hmsb, ↓reduceIte]
    have hgeom : (∑ k ∈ Finset.Ico b w, 2 ^ k) + 2 ^ b = 2 ^ w := by
      clear hsplit hlow
      induction w with
      | zero =>
        have : b = 0 := by omega
        omega
      | succ w' ih =>
        by_cases hbw' : b ≤ w'
        · rw [Finset.sum_Ico_succ_top hbw', add_right_comm, ih hbw', pow_succ, mul_two]
        · have hbe : b = w' + 1 := by omega
          subst hbe
          simp
    have hnat : bitsToNat v + ∑ k ∈ Finset.Ico b w, 2 ^ k = bitsToNat v + (2 ^ w - 2 ^ b) := by
      have hle : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hbw
      omega
    rw [hnat]
    push_cast [show 2 ^ b ≤ 2 ^ w from Nat.pow_le_pow_right (by norm_num) hbw]
    have hw0 : ((2 ^ w : ℕ) : ZMod (2 ^ w)) = 0 := ZMod.natCast_self (2 ^ w)
    have hz' : (2 : ZMod (2 ^ w)) ^ w = 0 := by exact_mod_cast hw0
    rw [hz']
    ring
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
    norm_cast

private def csaXorXY (b : ℕ) : BoolCircuit :=
  composeCircuit (wirePermCircuit (3 * b) (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
    (xorBitsCircuit b) fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b)⟩

@[simp] private lemma csaXorXY_numInputs (b : ℕ) : (csaXorXY b).numInputs = 3 * b := rfl
@[simp] private lemma csaXorXY_numOutputs (b : ℕ) : (csaXorXY b).numOutputs = b := rfl

private def csaSumOut (b : ℕ) : BoolCircuit :=
  composeCircuit (csaXorXY b) (xorBitsCircuit b) fun i =>
    if hi : i.1 < b then Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq hi (csaXorXY_numOutputs b).symm⟩
    else Sum.inl ⟨2 * b + (i.1 - b),
      Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b); omega)
        (csaXorXY_numInputs b).symm⟩

@[simp] private lemma csaSumOut_numInputs (b : ℕ) : (csaSumOut b).numInputs = 3 * b := rfl
@[simp] private lemma csaSumOut_numOutputs (b : ℕ) : (csaSumOut b).numOutputs = b := rfl

private def csaAndXY (b : ℕ) : BoolCircuit :=
  composeCircuit (wirePermCircuit (3 * b) (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
    (bitwiseOpCircuit b true) fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩

private def csaAndXZ (b : ℕ) : BoolCircuit :=
  composeCircuit (wirePermCircuit (3 * b) (2 * b) fun i =>
      if hi : i.1 < b then ⟨i.1, by omega⟩ else ⟨2 * b + (i.1 - b), by have := i.isLt; omega⟩)
    (bitwiseOpCircuit b true) fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩

private def csaAndYZ (b : ℕ) : BoolCircuit :=
  composeCircuit (wirePermCircuit (3 * b) (2 * b) fun i => ⟨b + i.1, by have := i.isLt; omega⟩)
    (bitwiseOpCircuit b true) fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)⟩

@[simp] private lemma csaAndXY_numInputs (b : ℕ) : (csaAndXY b).numInputs = 3 * b := rfl
@[simp] private lemma csaAndXY_numOutputs (b : ℕ) : (csaAndXY b).numOutputs = b := rfl
@[simp] private lemma csaAndXZ_numInputs (b : ℕ) : (csaAndXZ b).numInputs = 3 * b := rfl
@[simp] private lemma csaAndXZ_numOutputs (b : ℕ) : (csaAndXZ b).numOutputs = b := rfl
@[simp] private lemma csaAndYZ_numInputs (b : ℕ) : (csaAndYZ b).numInputs = 3 * b := rfl
@[simp] private lemma csaAndYZ_numOutputs (b : ℕ) : (csaAndYZ b).numOutputs = b := rfl

private lemma csaAndXY_size (b : ℕ) : (csaAndXY b).size ≤ 6 * b := by
  dsimp only [csaAndXY]; rw [composeCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size]; omega
private lemma csaAndXZ_size (b : ℕ) : (csaAndXZ b).size ≤ 6 * b := by
  dsimp only [csaAndXZ]; rw [composeCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size]; omega
private lemma csaAndYZ_size (b : ℕ) : (csaAndYZ b).size ≤ 6 * b := by
  dsimp only [csaAndYZ]; rw [composeCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size]; omega

private def csaOr1 (b : ℕ) : BoolCircuit :=
  composeCircuit (shareParCircuit (csaAndXY b) (csaAndXZ b) ((csaAndXY_numInputs b).trans (csaAndXZ_numInputs b).symm)) (bitwiseOpCircuit b false)
    fun i => Sum.inr ⟨i.1, by
      rw [shareParCircuit_numOutputs, csaAndXY_numOutputs, csaAndXZ_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans (two_mul b))⟩

@[simp] private lemma csaOr1_numInputs (b : ℕ) : (csaOr1 b).numInputs = 3 * b := rfl
@[simp] private lemma csaOr1_numOutputs (b : ℕ) : (csaOr1 b).numOutputs = b := rfl

private lemma csaOr1_size (b : ℕ) : (csaOr1 b).size ≤ 16 * b := by
  dsimp only [csaOr1]; rw [composeCircuit_size, shareParCircuit_size, bitwiseOpCircuit_size]
  have := csaAndXY_size b; have := csaAndXZ_size b; omega

private def csaCarryRaw (b : ℕ) : BoolCircuit :=
  composeCircuit (shareParCircuit (csaOr1 b) (csaAndYZ b) ((csaOr1_numInputs b).trans (csaAndYZ_numInputs b).symm)) (bitwiseOpCircuit b false)
    fun i => Sum.inr ⟨i.1, by
      rw [shareParCircuit_numOutputs, csaOr1_numOutputs, csaAndYZ_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans (two_mul b))⟩

@[simp] private lemma csaCarryRaw_numInputs (b : ℕ) : (csaCarryRaw b).numInputs = 3 * b := rfl
@[simp] private lemma csaCarryRaw_numOutputs (b : ℕ) : (csaCarryRaw b).numOutputs = b := rfl

private lemma csaCarryRaw_size (b : ℕ) : (csaCarryRaw b).size ≤ 26 * b := by
  dsimp only [csaCarryRaw]; rw [composeCircuit_size, shareParCircuit_size, bitwiseOpCircuit_size]
  have := csaOr1_size b; have := csaAndYZ_size b; omega

private def csaZeroCarry (b : ℕ) : BoolCircuit :=
  shareParCircuit (constCircuit (3 * b) 1 fun _ => false) (csaCarryRaw b)
    ((constCircuit_numInputs _ _ _).trans (csaCarryRaw_numInputs b).symm)

@[simp] private lemma csaZeroCarry_numInputs (b : ℕ) : (csaZeroCarry b).numInputs = 3 * b := rfl
@[simp] private lemma csaZeroCarry_numOutputs (b : ℕ) : (csaZeroCarry b).numOutputs = 1 + b := rfl

private lemma csaZeroCarry_size (b : ℕ) : (csaZeroCarry b).size ≤ 26 * b + 1 := by
  dsimp only [csaZeroCarry]; rw [shareParCircuit_size, constCircuit_size]
  have := csaCarryRaw_size b; omega

private def csaCarryOutNZ (b : ℕ) : BoolCircuit :=
  composeCircuit (csaZeroCarry b)
    (wirePermCircuit (1 + b) b fun i => if hi0 : i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1, by have := i.isLt; omega⟩)
    fun i => Sum.inr ⟨i.1, by rw [csaZeroCarry_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩

@[simp] private lemma csaCarryOutNZ_numInputs (b : ℕ) : (csaCarryOutNZ b).numInputs = 3 * b := rfl
@[simp] private lemma csaCarryOutNZ_numOutputs (b : ℕ) : (csaCarryOutNZ b).numOutputs = b := rfl

private lemma csaCarryOutNZ_size (b : ℕ) : (csaCarryOutNZ b).size ≤ 27 * b + 1 := by
  dsimp only [csaCarryOutNZ]; rw [composeCircuit_size, wirePermCircuit_size]
  have := csaZeroCarry_size b; omega

private def csaCarryOut (b : ℕ) : BoolCircuit :=
  if _hb : b = 0 then constCircuit (3 * b) 0 Fin.elim0 else csaCarryOutNZ b

private lemma csaCarryOut_numInputs (b : ℕ) : (csaCarryOut b).numInputs = 3 * b := by
  dsimp only [csaCarryOut]; split_ifs <;> rfl

private lemma csaCarryOut_numOutputs (b : ℕ) : (csaCarryOut b).numOutputs = b := by
  dsimp only [csaCarryOut]; split_ifs with h
  · subst h; rfl
  · rfl

private lemma csaCircuit_eq (b : ℕ) :
    csaCircuit b = shareParCircuit (csaSumOut b) (csaCarryOut b) ((csaSumOut_numInputs b).trans (csaCarryOut_numInputs b).symm) := by
  dsimp only [csaCircuit, csaSumOut, csaXorXY, csaCarryOut, csaCarryOutNZ,
    csaZeroCarry, csaCarryRaw, csaOr1, csaAndXY, csaAndXZ, csaAndYZ]
  try rfl

private lemma csaCircuit_size (b : ℕ) : (csaCircuit b).size ≤ 55 * b + 1 := by
  rw [csaCircuit_eq, shareParCircuit_size]
  have h1 : (csaSumOut b).size ≤ 26 * b := by
    dsimp only [csaSumOut, csaXorXY]
    simp only [composeCircuit_size, wirePermCircuit_size, xorBitsCircuit_size_loc]
    omega
  have h2 : (csaCarryOut b).size ≤ 28 * b + 1 := by
    dsimp only [csaCarryOut]
    split_ifs with hb
    · rw [constCircuit_size]; omega
    · have := csaCarryOutNZ_size b; omega
  omega

private lemma csaCircuit_circuitDepth (b : ℕ) : (csaCircuit b).circuitDepth ≤ 16 := by
  rw [csaCircuit_eq]
  refine (shareParCircuit_circuitDepth _ _ _).trans (max_le ?_ ?_)
  · dsimp only [csaSumOut, csaXorXY]
    refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
    have h1 := composeCircuit_circuitDepth_le
      (wirePermCircuit (3 * b) (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (xorBitsCircuit b)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b)⟩)
    rw [wirePermCircuit_circuitDepth] at h1
    have hx := xorBitsCircuit_circuitDepth_loc b
    omega
  · dsimp only [csaCarryOut]
    split_ifs with hb
    · rw [constCircuit_circuitDepth]; omega
    · dsimp only [csaCarryOutNZ, csaZeroCarry, csaCarryRaw, csaOr1, csaAndXY, csaAndXZ, csaAndYZ]
      refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
      rw [wirePermCircuit_circuitDepth]
      have hzc := shareParCircuit_circuitDepth (constCircuit (3 * b) 1 fun _ => false) (csaCarryRaw b)
        ((constCircuit_numInputs _ _ _).trans (csaCarryRaw_numInputs b).symm)
      rw [constCircuit_circuitDepth] at hzc
      have hcr : (csaCarryRaw b).circuitDepth ≤ 9 := by
        dsimp only [csaCarryRaw]
        refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
        have hbf := bitwiseOpCircuit_circuitDepth b false
        have hbt := bitwiseOpCircuit_circuitDepth b true
        have hcp := shareParCircuit_circuitDepth (csaOr1 b) (csaAndYZ b)
          ((csaOr1_numInputs b).trans (csaAndYZ_numInputs b).symm)
        have hor : (csaOr1 b).circuitDepth ≤ 6 := by
          dsimp only [csaOr1]
          refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
          have hp := shareParCircuit_circuitDepth (csaAndXY b) (csaAndXZ b)
            ((csaAndXY_numInputs b).trans (csaAndXZ_numInputs b).symm)
          have hxy : (csaAndXY b).circuitDepth ≤ 3 := by
            dsimp only [csaAndXY]
            refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
            rw [wirePermCircuit_circuitDepth]; omega
          have hxz : (csaAndXZ b).circuitDepth ≤ 3 := by
            dsimp only [csaAndXZ]
            refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
            rw [wirePermCircuit_circuitDepth]; omega
          omega
        have hyz : (csaAndYZ b).circuitDepth ≤ 3 := by
          dsimp only [csaAndYZ]
          refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
          rw [wirePermCircuit_circuitDepth]; omega
        omega
      dsimp only [csaCarryRaw, csaOr1, csaAndXY, csaAndXZ, csaAndYZ] at hzc hcr
      omega

private lemma csaCircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => csaCircuit (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  let b3 := cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb
  let b2 := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hb
  let last := cl.2.1 (k + 1) (Fin.last k)
  let b' := isLogspaceComputableFn_weakenLast hb
  let b2' := isLogspaceComputableFn_weakenLast b2
  have hwpXY : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (3 * b n p) (2 * b n p) fun i => ⟨i.1, by have := i.isLt; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ b3 b2 ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last b2' last (cl.1 (k + 1) 0))
    dsimp only [last, b2']; split_ifs <;> rfl
  have hxorXY : HasParamDirectCircuitGen k (fun n p => csaXorXY (b n p)) :=
    composeCircuit_inr_id_loc _ _ hwpXY (xorBitsCircuit_hasParamDirectGen_loc b hb)
      (fun n p i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs _))
  have hsumOut : HasParamDirectCircuitGen k (fun n p => csaSumOut (b n p)) := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hxorXY (xorBitsCircuit_hasParamDirectGen_loc b hb) ?_ ?_
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc last b2' (ifLtI_loc last b' (cl.1 (k + 1) 1) (cl.1 (k + 1) 0)) (cl.1 (k + 1) 0))
      dsimp only [last, b', b2']
      by_cases h1 : a (Fin.last k) < (xorBitsCircuit (b n fun x => a x.castSucc)).numInputs
      · have h1' : a (Fin.last k) < 2 * b n fun x => a x.castSucc := by simpa using h1
        rw [dif_pos h1, if_pos h1']; split_ifs <;> rfl
      · have h1' : ¬ a (Fin.last k) < 2 * b n fun x => a x.castSucc := by simpa using h1
        rw [dif_neg h1, if_neg h1']
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc last b2'
          (ifLtI_loc last b' last (cl.2.2.2.1 (k + 1) _ _ b2' (cl.2.2.2.2.1 (k + 1) _ _ last b')))
          (cl.1 (k + 1) 0))
      dsimp only [last, b', b2']
      by_cases h1 : a (Fin.last k) < (xorBitsCircuit (b n fun x => a x.castSucc)).numInputs
      · have h1' : a (Fin.last k) < 2 * b n fun x => a x.castSucc := by simpa using h1
        rw [dif_pos h1, if_pos h1']; split_ifs <;> rfl
      · have h1' : ¬ a (Fin.last k) < 2 * b n fun x => a x.castSucc := by simpa using h1
        rw [dif_neg h1, if_neg h1']
  have handXY : HasParamDirectCircuitGen k (fun n p => csaAndXY (b n p)) :=
    composeCircuit_inr_id_loc _ _ hwpXY (bitwiseOpCircuit_hasParamDirectGen b true hb)
      (fun n p i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs _ _))
  have hwpXZ : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (3 * b n p) (2 * b n p) fun i => if hi : i.1 < b n p then ⟨i.1, by omega⟩ else ⟨2 * b n p + (i.1 - b n p), by have := i.isLt; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ b3 b2 ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last b2' (ifLtI_loc last b' last (cl.2.2.2.1 (k + 1) _ _ b2' (cl.2.2.2.2.1 (k + 1) _ _ last b')))
        (cl.1 (k + 1) 0))
    dsimp only [last, b', b2']; split_ifs <;> rfl
  have handXZ : HasParamDirectCircuitGen k (fun n p => csaAndXZ (b n p)) :=
    composeCircuit_inr_id_loc _ _ hwpXZ (bitwiseOpCircuit_hasParamDirectGen b true hb)
      (fun n p i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs _ _))
  have hwpYZ : HasParamDirectCircuitGen k (fun n p =>
      wirePermCircuit (3 * b n p) (2 * b n p) fun i => ⟨b n p + i.1, by have := i.isLt; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ b3 b2 ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last b2' (cl.2.2.2.1 (k + 1) _ _ b' last) (cl.1 (k + 1) 0))
    dsimp only [last, b', b2']; split_ifs <;> rfl
  have handYZ : HasParamDirectCircuitGen k (fun n p => csaAndYZ (b n p)) :=
    composeCircuit_inr_id_loc _ _ hwpYZ (bitwiseOpCircuit_hasParamDirectGen b true hb)
      (fun n p i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs _ _))
  have hor1 : HasParamDirectCircuitGen k (fun n p => csaOr1 (b n p)) :=
    composeCircuit_inr_id_loc _ _
      (shareParCircuit_preserve_paramDirectGen
        (fun n p => csaAndXY (b n p)) (fun n p => csaAndXZ (b n p))
        (fun n p => (csaAndXY_numInputs (b n p)).trans (csaAndXZ_numInputs (b n p)).symm)
        handXY handXZ)
      (bitwiseOpCircuit_hasParamDirectGen b false hb)
      (fun n p i => by rw [shareParCircuit_numOutputs, csaAndXY_numOutputs, csaAndXZ_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs _ _).trans (two_mul _)))
  have hcarryRaw : HasParamDirectCircuitGen k (fun n p => csaCarryRaw (b n p)) :=
    composeCircuit_inr_id_loc _ _
      (shareParCircuit_preserve_paramDirectGen
        (fun n p => csaOr1 (b n p)) (fun n p => csaAndYZ (b n p))
        (fun n p => (csaOr1_numInputs (b n p)).trans (csaAndYZ_numInputs (b n p)).symm)
        hor1 handYZ)
      (bitwiseOpCircuit_hasParamDirectGen b false hb)
      (fun n p i => by rw [shareParCircuit_numOutputs, csaOr1_numOutputs, csaAndYZ_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs _ _).trans (two_mul _)))
  have hzeroCarry : HasParamDirectCircuitGen k (fun n p => csaZeroCarry (b n p)) :=
    shareParCircuit_preserve_paramDirectGen
      (fun n p => constCircuit (3 * b n p) 1 fun _ => false) (fun n p => csaCarryRaw (b n p))
      (fun n p => (constCircuit_numInputs _ _ _).trans (csaCarryRaw_numInputs (b n p)).symm)
      (constCircuit_hasParamDirectGen _ _ (fun _ _ _ => false) b3 (cl.1 k 1)
        (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0)))
      hcarryRaw
  have hcarryNZ : HasParamDirectCircuitGen k (fun n p => csaCarryOutNZ (b n p)) := by
    refine composeCircuit_inr_id_loc _ _ hzeroCarry (wirePermCircuit_hasParamDirectGen _ _ _ (cl.2.2.2.1 k _ _ (cl.1 k 1) hb) hb ?_)
      (fun n p i => by rw [csaZeroCarry_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc last b' (ifEqI_loc last (cl.1 (k + 1) 0) (cl.1 (k + 1) 0) last) (cl.1 (k + 1) 0))
    dsimp only [last, b']; split_ifs <;> rfl
  have hcarryOut : HasParamDirectCircuitGen k (fun n p => csaCarryOut (b n p)) :=
    hasParamDirectCircuitGen_congr_loc (fun n p => by dsimp only [csaCarryOut]; split_ifs <;> rfl)
      (hasParamDirectCircuitGen_ite b (fun n p => constCircuit (3 * b n p) 0 Fin.elim0) _ hb
        (constCircuit_hasParamDirectGen _ _ (fun _ _ => Fin.elim0) b3 (cl.1 k 0)
          (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0)))
        hcarryNZ)
  exact hasParamDirectCircuitGen_congr_loc (fun n p => (csaCircuit_eq (b n p)).symm)
    (shareParCircuit_preserve_paramDirectGen
      (fun n p => csaSumOut (b n p)) (fun n p => csaCarryOut (b n p))
      (fun n p => (csaSumOut_numInputs (b n p)).trans (csaCarryOut_numInputs (b n p)).symm)
      hsumOut hcarryOut)

private lemma csaCircuit_eval (b : ℕ) (x : Fin (3 * b) → Bool) :
    let res := (csaCircuit b).eval fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩
    let S : Fin b → Bool := fun j => res ⟨j.1, by rw [csaCircuit_numOutputs]; omega⟩
    let C : Fin b → Bool := fun j => res ⟨b + j.1, by rw [csaCircuit_numOutputs]; omega⟩
    let X : Fin b → Bool := fun j => x ⟨j.1, by omega⟩
    let Y : Fin b → Bool := fun j => x ⟨b + j.1, by omega⟩
    let Z : Fin b → Bool := fun j => x ⟨2 * b + j.1, by omega⟩
    ((bitsToNat S : ZMod (2 ^ b)) + (bitsToNat C : ZMod (2 ^ b))) =
      (bitsToNat X : ZMod (2 ^ b)) + (bitsToNat Y : ZMod (2 ^ b)) + (bitsToNat Z : ZMod (2 ^ b)) := by
  intro res S C X Y Z
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Nat.pow_zero]
    exact Subsingleton.elim _ _
  · have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    have hxorXY_ev : ∀ (y : Fin (csaXorXY b).numInputs → Bool) (k : Fin b),
        (csaXorXY b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaXorXY_numOutputs b).symm⟩ =
          xor (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaXorXY_numInputs b).symm⟩)
              (y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaXorXY_numInputs b).symm⟩) := by
      intro y k
      let wp := wirePermCircuit (3 * b) (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩
      let wire : Fin (xorBitsCircuit b).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
        fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b))
          (wirePermCircuit_numOutputs (3 * b) (2 * b) _).symm⟩
      let xwp : Fin wp.numInputs → Bool :=
        fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((wirePermCircuit_numInputs (3 * b) (2 * b) _).trans (csaXorXY_numInputs b).symm)⟩
      let ox : Fin (xorBitsCircuit b).numOutputs :=
        ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (xorBitsCircuit_numOutputs b).symm⟩
      have hev : (csaXorXY b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaXorXY_numOutputs b).symm⟩ =
          (composeCircuit wp (xorBitsCircuit b) wire).eval xwp ox := rfl
      refine hev.trans ((composeCircuit_eval wp (xorBitsCircuit b) wire xwp ox).trans ?_)
      rw [xorBitsCircuit_eval]
      dsimp only [wire, wp, xwp]
      simp only [wirePermCircuit_eval]
      rfl
    have hsumOut_ev : ∀ (y : Fin (csaSumOut b).numInputs → Bool) (k : Fin b),
        (csaSumOut b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaSumOut_numOutputs b).symm⟩ =
          xor (xor (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaSumOut_numInputs b).symm⟩)
                   (y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaSumOut_numInputs b).symm⟩))
              (y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaSumOut_numInputs b).symm⟩) := by
      intro y k
      let wire : Fin (xorBitsCircuit b).numInputs → Fin (csaXorXY b).numInputs ⊕ Fin (csaXorXY b).numOutputs :=
        fun i =>
          if hi : i.1 < b then Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq hi (csaXorXY_numOutputs b).symm⟩
          else Sum.inl ⟨2 * b + (i.1 - b),
            Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs b); omega)
              (csaXorXY_numInputs b).symm⟩
      let xxy : Fin (csaXorXY b).numInputs → Bool :=
        fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((csaXorXY_numInputs b).trans (csaSumOut_numInputs b).symm)⟩
      have hev : (csaSumOut b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaSumOut_numOutputs b).symm⟩ =
          (composeCircuit (csaXorXY b) (xorBitsCircuit b) wire).eval xxy
            ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (xorBitsCircuit_numOutputs b).symm⟩ := rfl
      refine hev.trans ((composeCircuit_eval (csaXorXY b) (xorBitsCircuit b) wire xxy
        ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (xorBitsCircuit_numOutputs b).symm⟩).trans ?_)
      rw [xorBitsCircuit_eval]
      have hk1 : k.1 < b := k.isLt
      have hk2 : ¬ (b + k.1 < b) := by omega
      dsimp only [wire]
      rw [dif_pos hk1, dif_neg hk2]
      dsimp only
      rw [hxorXY_ev]
      simp [xxy]
    have hS : ∀ j : Fin b, S j = xor (xor (X j) (Y j)) (Z j) := by
      intro j
      dsimp only [S, res]
      have hcon := boolCircuit_eval_congr_loc (csaCircuit_eq b)
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩)
        ⟨j.1, by rw [csaCircuit_numOutputs]; omega⟩
      refine hcon.trans ?_
      rw [shareParCircuit_eval, dif_pos (by simp)]
      refine (arithmeticCircuit_eval_congr rfl _
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaSumOut_numInputs b)⟩) (fun _ _ _ => rfl)
        _ ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (csaSumOut_numOutputs b).symm⟩ rfl).trans ?_
      rw [hsumOut_ev]
    have hC : ∀ j : Fin b, C j =
        if hj0 : j.1 = 0 then false
        else
          let k : Fin b := ⟨j.1 - 1, by omega⟩
          ((X k && Y k) || (X k && Z k)) || (Y k && Z k) := by
      have handXY_in : (csaAndXY b).numInputs = 3 * b := by
        dsimp only [csaAndXY]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
      have handXY_out : (csaAndXY b).numOutputs = b := by
        dsimp only [csaAndXY]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      have handXY_ev : ∀ (y : Fin (csaAndXY b).numInputs → Bool) (k : Fin b),
          (csaAndXY b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXY_out.symm⟩ =
            (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) handXY_in.symm⟩ &&
             y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) handXY_in.symm⟩) := by
        intro y k
        let wp := wirePermCircuit (3 * b) (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩
        let wire : Fin (bitwiseOpCircuit b true).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
          fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true))
            (wirePermCircuit_numOutputs (3 * b) (2 * b) _).symm⟩
        let xwp : Fin wp.numInputs → Bool :=
          fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((wirePermCircuit_numInputs (3 * b) (2 * b) _).trans handXY_in.symm)⟩
        let ob : Fin (bitwiseOpCircuit b true).numOutputs :=
          ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b true).symm⟩
        have hev : (csaAndXY b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXY_out.symm⟩ =
            (composeCircuit wp (bitwiseOpCircuit b true) wire).eval xwp ob := rfl
        refine hev.trans ((composeCircuit_eval wp (bitwiseOpCircuit b true) wire xwp ob).trans ?_)
        rw [bitwiseOpCircuit_eval, if_pos rfl]
        dsimp only [wire, wp, xwp, ob]
        rw [wirePermCircuit_eval, wirePermCircuit_eval]
      have handXZ_in : (csaAndXZ b).numInputs = 3 * b := by
        dsimp only [csaAndXZ]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
      have handXZ_out : (csaAndXZ b).numOutputs = b := by
        dsimp only [csaAndXZ]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      have handXZ_ev : ∀ (y : Fin (csaAndXZ b).numInputs → Bool) (k : Fin b),
          (csaAndXZ b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXZ_out.symm⟩ =
            (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) handXZ_in.symm⟩ &&
             y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) handXZ_in.symm⟩) := by
        intro y k
        let wp := wirePermCircuit (3 * b) (2 * b) fun i =>
          if hi : i.1 < b then ⟨i.1, by have := i.isLt; omega⟩ else ⟨2 * b + (i.1 - b), by have := i.isLt; omega⟩
        let wire : Fin (bitwiseOpCircuit b true).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
          fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true))
            (wirePermCircuit_numOutputs (3 * b) (2 * b) _).symm⟩
        let xwp : Fin wp.numInputs → Bool :=
          fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((wirePermCircuit_numInputs (3 * b) (2 * b) _).trans handXZ_in.symm)⟩
        let ob : Fin (bitwiseOpCircuit b true).numOutputs :=
          ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b true).symm⟩
        have hev : (csaAndXZ b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXZ_out.symm⟩ =
            (composeCircuit wp (bitwiseOpCircuit b true) wire).eval xwp ob := rfl
        refine hev.trans ((composeCircuit_eval wp (bitwiseOpCircuit b true) wire xwp ob).trans ?_)
        rw [bitwiseOpCircuit_eval, if_pos rfl]
        dsimp only [wire, wp, xwp, ob]
        rw [wirePermCircuit_eval, wirePermCircuit_eval]
        have hk1 : k.1 < b := k.isLt
        have hk2 : ¬ (b + k.1 < b) := by omega
        have hsub : b + k.1 - b = k.1 := by omega
        simp only [hk1, ↓reduceDIte, hk2, hsub]
      have handYZ_in : (csaAndYZ b).numInputs = 3 * b := by
        dsimp only [csaAndYZ]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
      have handYZ_out : (csaAndYZ b).numOutputs = b := by
        dsimp only [csaAndYZ]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      have handYZ_ev : ∀ (y : Fin (csaAndYZ b).numInputs → Bool) (k : Fin b),
          (csaAndYZ b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handYZ_out.symm⟩ =
            (y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) handYZ_in.symm⟩ &&
             y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) handYZ_in.symm⟩) := by
        intro y k
        let wp := wirePermCircuit (3 * b) (2 * b) fun i => ⟨b + i.1, by have := i.isLt; omega⟩
        let wire : Fin (bitwiseOpCircuit b true).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
          fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true))
            (wirePermCircuit_numOutputs (3 * b) (2 * b) _).symm⟩
        let xwp : Fin wp.numInputs → Bool :=
          fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((wirePermCircuit_numInputs (3 * b) (2 * b) _).trans handYZ_in.symm)⟩
        let ob : Fin (bitwiseOpCircuit b true).numOutputs :=
          ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b true).symm⟩
        have hev : (csaAndYZ b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handYZ_out.symm⟩ =
            (composeCircuit wp (bitwiseOpCircuit b true) wire).eval xwp ob := rfl
        refine hev.trans ((composeCircuit_eval wp (bitwiseOpCircuit b true) wire xwp ob).trans ?_)
        rw [bitwiseOpCircuit_eval, if_pos rfl]
        dsimp only [wire, wp, xwp, ob]
        rw [wirePermCircuit_eval, wirePermCircuit_eval]
        have hadd : b + (b + k.1) = 2 * b + k.1 := by omega
        congr 2; apply Fin.ext; dsimp only; exact hadd
      have hor1_ev : ∀ (y : Fin (csaOr1 b).numInputs → Bool) (k : Fin b),
          (csaOr1 b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaOr1_numOutputs b).symm⟩ =
            ((y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaOr1_numInputs b).symm⟩ &&
              y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaOr1_numInputs b).symm⟩) ||
             (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaOr1_numInputs b).symm⟩ &&
              y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaOr1_numInputs b).symm⟩)) := by
        intro y k
        let sp := shareParCircuit (csaAndXY b) (csaAndXZ b) (handXY_in.trans handXZ_in.symm)
        let wire : Fin (bitwiseOpCircuit b false).numInputs → Fin sp.numInputs ⊕ Fin sp.numOutputs :=
          fun i => Sum.inr ⟨i.1, by
            have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans (two_mul b))
            dsimp only [sp]; rw [shareParCircuit_numOutputs, handXY_out, handXZ_out]; exact hi⟩
        let xsp : Fin sp.numInputs → Bool :=
          fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((shareParCircuit_numInputs _ _ _).trans (handXY_in.trans (csaOr1_numInputs b).symm))⟩
        let ob : Fin (bitwiseOpCircuit b false).numOutputs :=
          ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b false).symm⟩
        have hev : (csaOr1 b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaOr1_numOutputs b).symm⟩ =
            (composeCircuit sp (bitwiseOpCircuit b false) wire).eval xsp ob := rfl
        refine hev.trans ((composeCircuit_eval sp (bitwiseOpCircuit b false) wire xsp ob).trans ?_)
        rw [bitwiseOpCircuit_eval, if_neg Bool.false_ne_true]
        dsimp only [wire, ob, sp]
        have hlt1 : k.1 < (csaAndXY b).numOutputs := Nat.lt_of_lt_of_eq k.isLt handXY_out.symm
        have hlt2 : ¬ (b + k.1 < (csaAndXY b).numOutputs) := by omega
        rw [shareParCircuit_eval, dif_pos hlt1]
        rw [shareParCircuit_eval, dif_neg hlt2]
        refine congrArg₂ (· || ·) ?_ ?_
        · refine (arithmeticCircuit_eval_congr rfl _
            (fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (handXY_in.trans (csaOr1_numInputs b).symm)⟩)
            (fun _ _ _ => rfl) _ ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXY_out.symm⟩ rfl).trans ?_
          rw [handXY_ev]
        · refine (arithmeticCircuit_eval_congr rfl _
            (fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (handXZ_in.trans (csaOr1_numInputs b).symm)⟩)
            (fun _ _ _ => rfl) _ ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handXZ_out.symm⟩
            (by dsimp only; have h := handXY_out; omega)).trans ?_
          rw [handXZ_ev]
      have hcarryRaw_out : (csaCarryRaw b).numOutputs = b := by
        dsimp only [csaCarryRaw]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      have hcarryRaw_ev : ∀ (y : Fin (csaCarryRaw b).numInputs → Bool) (k : Fin b),
          (csaCarryRaw b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hcarryRaw_out.symm⟩ =
            (((y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩ &&
               y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩) ||
              (y ⟨k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩ &&
               y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩)) ||
             (y ⟨b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩ &&
              y ⟨2 * b + k.1, Nat.lt_of_lt_of_eq (by omega) (csaCarryRaw_numInputs b).symm⟩)) := by
        intro y k
        let sp := shareParCircuit (csaOr1 b) (csaAndYZ b) ((csaOr1_numInputs b).trans handYZ_in.symm)
        let wire : Fin (bitwiseOpCircuit b false).numInputs → Fin sp.numInputs ⊕ Fin sp.numOutputs :=
          fun i => Sum.inr ⟨i.1, by
            have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans (two_mul b))
            dsimp only [sp]; rw [shareParCircuit_numOutputs, csaOr1_numOutputs, handYZ_out]; exact hi⟩
        let xsp : Fin sp.numInputs → Bool :=
          fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((shareParCircuit_numInputs _ _ _).trans
            ((csaOr1_numInputs b).trans (csaCarryRaw_numInputs b).symm))⟩
        let ob : Fin (bitwiseOpCircuit b false).numOutputs :=
          ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b false).symm⟩
        have hev : (csaCarryRaw b).eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hcarryRaw_out.symm⟩ =
            (composeCircuit sp (bitwiseOpCircuit b false) wire).eval xsp ob := rfl
        refine hev.trans ((composeCircuit_eval sp (bitwiseOpCircuit b false) wire xsp ob).trans ?_)
        rw [bitwiseOpCircuit_eval, if_neg Bool.false_ne_true]
        dsimp only [wire, ob, sp]
        have hlt1 : k.1 < (csaOr1 b).numOutputs := Nat.lt_of_lt_of_eq k.isLt (csaOr1_numOutputs b).symm
        have hlt2 : ¬ (b + k.1 < (csaOr1 b).numOutputs) := by have := csaOr1_numOutputs b; omega
        rw [shareParCircuit_eval, dif_pos hlt1]
        rw [shareParCircuit_eval, dif_neg hlt2]
        refine congrArg₂ (· || ·) ?_ ?_
        · refine (arithmeticCircuit_eval_congr rfl _
            (fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((csaOr1_numInputs b).trans (csaCarryRaw_numInputs b).symm)⟩)
            (fun _ _ _ => rfl) _ ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (csaOr1_numOutputs b).symm⟩ rfl).trans ?_
          rw [hor1_ev]
        · refine (arithmeticCircuit_eval_congr rfl _
            (fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (handYZ_in.trans (csaCarryRaw_numInputs b).symm)⟩)
            (fun _ _ _ => rfl) _ ⟨k.1, Nat.lt_of_lt_of_eq k.isLt handYZ_out.symm⟩
            (by dsimp only; have h := csaOr1_numOutputs b; omega)).trans ?_
          rw [handYZ_ev]
      intro j
      dsimp only [C, res]
      have hcon := boolCircuit_eval_congr_loc (csaCircuit_eq b)
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩)
        ⟨b + j.1, by rw [csaCircuit_numOutputs]; omega⟩
      refine hcon.trans ?_
      rw [shareParCircuit_eval, dif_neg (by simp)]
      have heq_co : csaCarryOut b = csaCarryOutNZ b := by dsimp only [csaCarryOut]; rw [dif_neg hb0]
      refine (arithmeticCircuit_eval_congr heq_co _
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCarryOutNZ_numInputs b)⟩) (fun _ _ _ => rfl)
        _ ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (csaCarryOutNZ_numOutputs b).symm⟩
        (by dsimp only; rw [csaSumOut_numOutputs]; omega)).trans ?_
      let zc := shareParCircuit (constCircuit (3 * b) 1 fun _ => false) (csaCarryRaw b)
        ((constCircuit_numInputs _ _ _).trans (csaCarryRaw_numInputs b).symm)
      let wp := wirePermCircuit (1 + b) b fun i =>
        if hi0 : i.1 = 0 then ⟨0, by omega⟩ else ⟨i.1, by have := i.isLt; omega⟩
      let wire : Fin wp.numInputs → Fin zc.numInputs ⊕ Fin zc.numOutputs :=
        fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < 1 + b := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
          dsimp only [zc]; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, hcarryRaw_out]; exact hi⟩
      let xzc : Fin zc.numInputs → Bool :=
        fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((shareParCircuit_numInputs _ _ _).trans
          ((constCircuit_numInputs _ _ _).trans (csaCarryOutNZ_numInputs b).symm))⟩
      let ob : Fin wp.numOutputs :=
        ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (wirePermCircuit_numOutputs _ _ _).symm⟩
      have hev : (csaCarryOutNZ b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCarryOutNZ_numInputs b)⟩)
          ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (csaCarryOutNZ_numOutputs b).symm⟩ =
          (composeCircuit zc wp wire).eval xzc ob := rfl
      refine hev.trans ((composeCircuit_eval zc wp wire xzc ob).trans ?_)
      dsimp only [wire, wp, ob]
      rw [wirePermCircuit_eval]
      have hconst1 : (constCircuit (3 * b) 1 fun _ => false).numOutputs = 1 := constCircuit_numOutputs _ _ _
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        dsimp only [zc]
        have h0lt : (0 : ℕ) < (constCircuit (3 * b) 1 fun _ => false).numOutputs := by omega
        rw [shareParCircuit_eval, dif_pos h0lt]
        exact constCircuit_eval (3 * b) 1 (fun _ => false) _ _
      · simp only [hj0, ↓reduceDIte]
        dsimp only [zc]
        have hjge : ¬ (j.1 < (constCircuit (3 * b) 1 fun _ => false).numOutputs) := by omega
        rw [shareParCircuit_eval, dif_neg hjge]
        refine (arithmeticCircuit_eval_congr rfl _
          (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCarryRaw_numInputs b)⟩)
          (fun _ _ _ => rfl) _ ⟨j.1 - 1, Nat.lt_of_lt_of_eq (by omega) hcarryRaw_out.symm⟩
          (by dsimp only; have h := hconst1; omega)).trans ?_
        exact hcarryRaw_ev _ ⟨j.1 - 1, by omega⟩
    let carryRawVal : Fin b → Bool := fun k => ((X k && Y k) || (X k && Z k)) || (Y k && Z k)
    have hnat : bitsToNat S + bitsToNat C + (if carryRawVal ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then 2 ^ b else 0) =
        bitsToNat X + bitsToNat Y + bitsToNat Z := by
      have hC_sum : bitsToNat C + (if carryRawVal ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then 2 ^ b else 0) =
          ∑ k : Fin b, if carryRawVal k then 2 * 2 ^ k.1 else 0 := by
        unfold bitsToNat
        have h1 : (∑ i : Fin b, if C i then 2 ^ i.1 else 0) =
            ∑ i ∈ Finset.range b, if hi : i < b then if C ⟨i, hi⟩ then 2 ^ i else 0 else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
        have h2 : (∑ k : Fin b, if carryRawVal k then 2 * 2 ^ k.1 else 0) =
            ∑ k ∈ Finset.range b, if hk : k < b then if carryRawVal ⟨k, hk⟩ then 2 ^ (k + 1) else 0 else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => by rw [dif_pos k.isLt, pow_succ']
        rw [h1, h2]
        have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
        have hrange1 : Finset.range b = Finset.range ((b - 1) + 1) := congrArg Finset.range hb_eq
        conv_lhs => rw [hrange1]
        conv_rhs => rw [hrange1]
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [dif_pos (Nat.zero_lt_of_ne_zero hb0), hC ⟨0, hb⟩, dite_true, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hshift : (∑ x ∈ Finset.range (b - 1),
            if hx : x + 1 < b then if C ⟨x + 1, hx⟩ then 2 ^ (x + 1) else 0 else 0) =
            ∑ x ∈ Finset.range (b - 1),
            if hx : x < b then if carryRawVal ⟨x, hx⟩ then 2 ^ (x + 1) else 0 else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mem_range] at hx
          have hx1 : x + 1 < b := by omega
          have hxb : x < b := by omega
          rw [dif_pos hx1, dif_pos hxb, hC ⟨x + 1, hx1⟩]
          simp only [Nat.succ_ne_zero, ↓reduceDIte]
          rfl
        rw [hshift, dif_pos (Nat.sub_lt hb Nat.zero_lt_one), show b - 1 + 1 = b by omega]
      have hSC : bitsToNat S + bitsToNat C + (if carryRawVal ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then 2 ^ b else 0) =
          ∑ k : Fin b, 2 ^ k.1 * ((if S k then 1 else 0) + 2 * (if carryRawVal k then 1 else 0)) := by
        rw [add_assoc, hC_sum, bitsToNat, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        cases hSk : S k <;> cases hCk : carryRawVal k <;> simp <;> ring
      rw [hSC]
      have hterm : (∑ k : Fin b, 2 ^ k.1 * ((if S k then 1 else 0) + 2 * (if carryRawVal k then 1 else 0))) =
          ∑ k : Fin b, ((if X k then 2 ^ k.1 else 0) + (if Y k then 2 ^ k.1 else 0) + (if Z k then 2 ^ k.1 else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hS k]
        have hfa := fullAdder_nat (X k) (Y k) (Z k)
        dsimp only [carryRawVal]
        rw [hfa]
        cases X k <;> cases Y k <;> cases Z k <;> simp <;> ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rfl
    have hz := congrArg (fun n : ℕ => (n : ZMod (2 ^ b))) hnat
    have h2b : ((2 ^ b : ℕ) : ZMod (2 ^ b)) = 0 := ZMod.natCast_self (2 ^ b)
    have hkill : ((if carryRawVal ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ then 2 ^ b else 0 : ℕ) : ZMod (2 ^ b)) = 0 := by
      split_ifs <;> simp
    push_cast at hz
    have h2b' : (2 : ZMod (2 ^ b)) ^ b = 0 := by exact_mod_cast h2b
    have hkill' : (if carryRawVal ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ = true then (2 : ZMod (2 ^ b)) ^ b else 0) = 0 := by
      split_ifs <;> simp [h2b']
    rw [hkill', add_zero] at hz
    exact hz

private def fourToTwoFirst (b : ℕ) : BoolCircuit :=
  composeCircuit (wirePermCircuit (4 * b) (3 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩) (csaCircuit b)
    fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩

@[simp] private lemma fourToTwoFirst_numInputs (b : ℕ) : (fourToTwoFirst b).numInputs = 4 * b := rfl
@[simp] private lemma fourToTwoFirst_numOutputs (b : ℕ) : (fourToTwoFirst b).numOutputs = 2 * b := by
  dsimp only [fourToTwoFirst]; rw [composeCircuit_numOutputs, csaCircuit_numOutputs]

private lemma fourToTwoCSACircuit_eq (b : ℕ) :
    fourToTwoCSACircuit b =
      composeCircuit (fourToTwoFirst b) (csaCircuit b) fun i =>
        if hi : i.1 < 2 * b then Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq hi (fourToTwoFirst_numOutputs b).symm⟩
        else Sum.inl ⟨3 * b + (i.1 - 2 * b),
          Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b); omega)
            (fourToTwoFirst_numInputs b).symm⟩ :=
  rfl

private lemma fourToTwoCSACircuit_size (b : ℕ) : (fourToTwoCSACircuit b).size ≤ 115 * b + 2 := by
  rw [fourToTwoCSACircuit_eq, composeCircuit_size]
  have hf : (fourToTwoFirst b).size ≤ 58 * b + 1 := by
    dsimp only [fourToTwoFirst]; rw [composeCircuit_size, wirePermCircuit_size]
    have := csaCircuit_size b; omega
  have hc := csaCircuit_size b
  omega

private lemma fourToTwoCSACircuit_circuitDepth (b : ℕ) : (fourToTwoCSACircuit b).circuitDepth ≤ 34 := by
  rw [fourToTwoCSACircuit_eq]
  refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
  have hf : (fourToTwoFirst b).circuitDepth ≤ 17 := by
    dsimp only [fourToTwoFirst]
    refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
    rw [wirePermCircuit_circuitDepth]
    have := csaCircuit_circuitDepth b; omega
  have := csaCircuit_circuitDepth b
  omega

private lemma fourToTwoCSACircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => fourToTwoCSACircuit (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  let lastFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ a => a (Fin.last k)
  let b'Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => b n (fun i => a i.castSucc)
  let b2'Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => 2 * b'Fn n a
  let b3'Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => 3 * b'Fn n a
  let b4Fn : ℕ → (Fin k → ℕ) → ℕ := fun n p => 4 * b n p
  let b3Fn : ℕ → (Fin k → ℕ) → ℕ := fun n p => 3 * b n p
  have hlast : IsLogspaceComputableFn (k + 1) lastFn := cl.2.1 (k + 1) (Fin.last k)
  have hb' : IsLogspaceComputableFn (k + 1) b'Fn := isLogspaceComputableFn_weakenLast hb
  have hb2' : IsLogspaceComputableFn (k + 1) b2'Fn := cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) hb'
  have hb3' : IsLogspaceComputableFn (k + 1) b3'Fn := cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 3) hb'
  have hb4 : IsLogspaceComputableFn k b4Fn := cl.2.2.2.2.2.1 k _ _ (cl.1 k 4) hb
  have hb3 : IsLogspaceComputableFn k b3Fn := cl.2.2.2.2.2.1 k _ _ (cl.1 k 3) hb
  have hwp : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (4 * b n p) (3 * b n p) fun i => ⟨i.1, by have := i.isLt; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen b4Fn b3Fn _ hb4 hb3 ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hlast hb3' hlast (cl.1 (k + 1) 0))
    dsimp only [lastFn, b3'Fn, b'Fn]; split_ifs <;> rfl
  have hfirst : HasParamDirectCircuitGen k (fun n p => fourToTwoFirst (b n p)) :=
    composeCircuit_inr_id_loc _ _ hwp (csaCircuit_hasParamDirectGen b hb)
      (fun n p i => by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs _))
  refine hasParamDirectCircuitGen_congr_loc (fun n p => (fourToTwoCSACircuit_eq (b n p)).symm) ?_
  refine composeCircuit_preserve_paramDirectGen _ _ _ hfirst (csaCircuit_hasParamDirectGen b hb) ?_ ?_
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hlast hb3' (ifLtI_loc hlast hb2' (cl.1 (k + 1) 1) (cl.1 (k + 1) 0)) (cl.1 (k + 1) 0))
    dsimp only [lastFn, b2'Fn, b3'Fn, b'Fn]
    by_cases h : a (Fin.last k) < (csaCircuit (b n fun x => a x.castSucc)).numInputs
    · have h' : a (Fin.last k) < 3 * b n fun x => a x.castSucc := by simpa using h
      rw [dif_pos h, if_pos h']; split_ifs <;> rfl
    · have h' : ¬ a (Fin.last k) < 3 * b n fun x => a x.castSucc := by simpa using h
      rw [dif_neg h, if_neg h']
  · let elseFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => b3'Fn n a + (lastFn n a - b2'Fn n a)
    have helse : IsLogspaceComputableFn (k + 1) elseFn :=
      cl.2.2.2.1 (k + 1) _ _ hb3' (cl.2.2.2.2.1 (k + 1) _ _ hlast hb2')
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hlast hb3' (ifLtI_loc hlast hb2' hlast helse) (cl.1 (k + 1) 0))
    dsimp only [elseFn, lastFn, b2'Fn, b3'Fn, b'Fn]
    by_cases h : a (Fin.last k) < (csaCircuit (b n fun x => a x.castSucc)).numInputs
    · have h' : a (Fin.last k) < 3 * b n fun x => a x.castSucc := by simpa using h
      rw [dif_pos h, if_pos h']; split_ifs <;> rfl
    · have h' : ¬ a (Fin.last k) < 3 * b n fun x => a x.castSucc := by simpa using h
      rw [dif_neg h, if_neg h']

private lemma fourToTwoCSACircuit_eval (b : ℕ) (x : Fin (4 * b) → Bool) :
    let res := (fourToTwoCSACircuit b).eval fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (fourToTwoCSACircuit_numInputs b)⟩
    let S : Fin b → Bool := fun j => res ⟨j.1, by rw [fourToTwoCSACircuit_numOutputs]; omega⟩
    let C : Fin b → Bool := fun j => res ⟨b + j.1, by rw [fourToTwoCSACircuit_numOutputs]; omega⟩
    let X0 : Fin b → Bool := fun j => x ⟨j.1, by omega⟩
    let X1 : Fin b → Bool := fun j => x ⟨b + j.1, by omega⟩
    let X2 : Fin b → Bool := fun j => x ⟨2 * b + j.1, by omega⟩
    let X3 : Fin b → Bool := fun j => x ⟨3 * b + j.1, by omega⟩
    ((bitsToNat S : ZMod (2 ^ b)) + (bitsToNat C : ZMod (2 ^ b))) =
      (bitsToNat X0 : ZMod (2 ^ b)) + (bitsToNat X1 : ZMod (2 ^ b)) +
      (bitsToNat X2 : ZMod (2 ^ b)) + (bitsToNat X3 : ZMod (2 ^ b)) := by
  intro res S C X0 X1 X2 X3
  let firstOut : Fin (2 * b) → Bool := fun j =>
    (fourToTwoFirst b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (fourToTwoFirst_numInputs b)⟩)
      ⟨j.1, by rw [fourToTwoFirst_numOutputs]; exact j.isLt⟩
  have hfirst : ((bitsToNat (fun j : Fin b => firstOut ⟨j.1, by omega⟩) : ZMod (2 ^ b)) +
      (bitsToNat (fun j : Fin b => firstOut ⟨b + j.1, by omega⟩) : ZMod (2 ^ b))) =
      (bitsToNat X0 : ZMod (2 ^ b)) + (bitsToNat X1 : ZMod (2 ^ b)) + (bitsToNat X2 : ZMod (2 ^ b)) := by
    have hcon : ∀ j : Fin (2 * b), firstOut j =
        (csaCircuit b).eval (fun i => x ⟨i.1, by have := Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b); omega⟩)
          ⟨j.1, by rw [csaCircuit_numOutputs]; exact j.isLt⟩ := by
      intro j
      let wp := wirePermCircuit (4 * b) (3 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩
      let wire : Fin (csaCircuit b).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
        fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b))
          (wirePermCircuit_numOutputs (4 * b) (3 * b) _).symm⟩
      let xwp : Fin wp.numInputs → Bool :=
        fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs (4 * b) (3 * b) _)⟩
      let ocsa : Fin (csaCircuit b).numOutputs :=
        ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (csaCircuit_numOutputs b).symm⟩
      have hev : firstOut j = (composeCircuit wp (csaCircuit b) wire).eval xwp ocsa := rfl
      refine hev.trans ((composeCircuit_eval wp (csaCircuit b) wire xwp ocsa).trans ?_)
      congr 1; funext i; dsimp only [wire, wp]; rw [wirePermCircuit_eval]
    have hcsa1 := csaCircuit_eval b (fun i => x ⟨i.1, by omega⟩)
    simp_rw [hcon]
    exact hcsa1
  have hres : ∀ j : Fin (2 * b), res ⟨j.1, by rw [fourToTwoCSACircuit_numOutputs]; exact j.isLt⟩ =
      (csaCircuit b).eval (fun i =>
        let hi : i.1 < 3 * b := Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)
        if hlt : i.1 < 2 * b then firstOut ⟨i.1, hlt⟩ else X3 ⟨i.1 - 2 * b, by omega⟩)
        ⟨j.1, by rw [csaCircuit_numOutputs]; exact j.isLt⟩ := by
    intro j
    let wire : Fin (csaCircuit b).numInputs → Fin (fourToTwoFirst b).numInputs ⊕ Fin (fourToTwoFirst b).numOutputs :=
      fun i =>
        if hi : i.1 < 2 * b then Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq hi (fourToTwoFirst_numOutputs b).symm⟩
        else Sum.inl ⟨3 * b + (i.1 - 2 * b),
          Nat.lt_of_lt_of_eq (by have := Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b); omega)
            (fourToTwoFirst_numInputs b).symm⟩
    let xftf : Fin (fourToTwoFirst b).numInputs → Bool :=
      fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (fourToTwoFirst_numInputs b)⟩
    let ocsa : Fin (csaCircuit b).numOutputs :=
      ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (csaCircuit_numOutputs b).symm⟩
    have hev : res ⟨j.1, by rw [fourToTwoCSACircuit_numOutputs]; exact j.isLt⟩ =
        (composeCircuit (fourToTwoFirst b) (csaCircuit b) wire).eval xftf ocsa := rfl
    refine hev.trans ((composeCircuit_eval (fourToTwoFirst b) (csaCircuit b) wire xftf ocsa).trans ?_)
    congr 1; funext i
    dsimp only [wire]
    split_ifs with hi
    · rfl
    · simp only [xftf, X3]
  let mid : Fin (3 * b) → Bool := fun i =>
    if hlt : i.1 < 2 * b then firstOut ⟨i.1, hlt⟩ else X3 ⟨i.1 - 2 * b, by omega⟩
  have hcsa2 := csaCircuit_eval b mid
  have hmid0 : (fun j : Fin b => mid ⟨j.1, by omega⟩) = fun j => firstOut ⟨j.1, by omega⟩ := by
    funext j; dsimp only [mid]; rw [dif_pos (by omega)]
  have hmid1 : (fun j : Fin b => mid ⟨b + j.1, by omega⟩) = fun j => firstOut ⟨b + j.1, by omega⟩ := by
    funext j; dsimp only [mid]; rw [dif_pos (by omega)]
  have hmid2 : (fun j : Fin b => mid ⟨2 * b + j.1, by omega⟩) = X3 := by
    funext j; dsimp only [mid]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; simp
  have hS_eq : S = fun j : Fin b =>
      (csaCircuit b).eval (fun i => mid ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩)
        ⟨j.1, by rw [csaCircuit_numOutputs]; omega⟩ := by
    funext j; exact hres ⟨j.1, by omega⟩
  have hC_eq : C = fun j : Fin b =>
      (csaCircuit b).eval (fun i => mid ⟨i.1, Nat.lt_of_lt_of_eq i.2 (csaCircuit_numInputs b)⟩)
        ⟨b + j.1, by rw [csaCircuit_numOutputs]; omega⟩ := by
    funext j; exact hres ⟨b + j.1, by omega⟩
  rw [hS_eq, hC_eq]
  refine hcsa2.trans ?_
  rw [hmid0, hmid1, hmid2, hfirst]

private def iterAddWithZero (m b : ℕ) : BoolCircuit :=
  shareParCircuit (wirePermCircuit (m * b) (m * b) id) (constCircuit (m * b) 1 fun _ => false) rfl

@[simp] private lemma iterAddWithZero_numInputs (m b : ℕ) : (iterAddWithZero m b).numInputs = m * b := rfl
@[simp] private lemma iterAddWithZero_numOutputs (m b : ℕ) : (iterAddWithZero m b).numOutputs = m * b + 1 := rfl

private def iterAddPairSignExt (m b : ℕ) : BoolCircuit :=
  let w := b + Nat.log 2 (m + 1) + 2
  composeCircuit (iterAddWithZero m b)
    (wirePermCircuit (m * b + 1) (m * (2 * w)) fun i =>
      if hmb : m = 0 ∨ b = 0 then ⟨0, Nat.zero_lt_succ _⟩
      else
        let k := i.1 / (2 * w)
        let loc := i.1 % (2 * w)
        have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hmb (Or.inl h))
        have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => hmb (Or.inr h))
        have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm m (2 * w)))
        if hloc : loc < w then
          if hbit : loc < b then ⟨k * b + loc, by nlinarith⟩
          else ⟨k * b + (b - 1), by have : b - 1 < b := Nat.sub_lt hb0 Nat.zero_lt_one; nlinarith⟩
        else ⟨m * b, Nat.lt_succ_self _⟩)
    fun i => Sum.inr ⟨i.1, by rw [iterAddWithZero_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩

@[simp] private lemma iterAddPairSignExt_numInputs (m b : ℕ) : (iterAddPairSignExt m b).numInputs = m * b := rfl
@[simp] private lemma iterAddPairSignExt_numOutputs (m b : ℕ) :
    (iterAddPairSignExt m b).numOutputs = m * (2 * (b + Nat.log 2 (m + 1) + 2)) := by
  dsimp only [iterAddPairSignExt]
  rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

private def iterAddTree (m b : ℕ) : BoolCircuit :=
  let w := b + Nat.log 2 (m + 1) + 2
  binaryTreeCombineCircuit m (2 * w) (fourToTwoCSACircuit w)
    ((fourToTwoCSACircuit_numInputs w).trans (by ring)) (fourToTwoCSACircuit_numOutputs w) (fun _ => false)

@[simp] private lemma iterAddTree_numInputs (m b : ℕ) :
    (iterAddTree m b).numInputs = m * (2 * (b + Nat.log 2 (m + 1) + 2)) :=
  binaryTreeCombineCircuit_numInputs _ _ _ _ _ _

@[simp] private lemma iterAddTree_numOutputs (m b : ℕ) :
    (iterAddTree m b).numOutputs = 2 * (b + Nat.log 2 (m + 1) + 2) :=
  binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _

private def iterAddRed (m b : ℕ) : BoolCircuit :=
  composeCircuit (iterAddPairSignExt m b) (iterAddTree m b)
    fun i => Sum.inr ⟨i.1, by rw [iterAddPairSignExt_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (iterAddTree_numInputs m b)⟩

@[simp] private lemma iterAddRed_numInputs (m b : ℕ) : (iterAddRed m b).numInputs = m * b := rfl
@[simp] private lemma iterAddRed_numOutputs (m b : ℕ) :
    (iterAddRed m b).numOutputs = 2 * (b + Nat.log 2 (m + 1) + 2) := by
  dsimp only [iterAddRed]; rw [composeCircuit_numOutputs, iterAddTree_numOutputs]

private def iterAddSumFinal (m b : ℕ) : BoolCircuit :=
  let w := b + Nat.log 2 (m + 1) + 2
  composeCircuit (iterAddRed m b) (claAddCircuit w)
    fun i => Sum.inr ⟨i.1, by rw [iterAddRed_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)⟩

@[simp] private lemma iterAddSumFinal_numInputs (m b : ℕ) : (iterAddSumFinal m b).numInputs = m * b := rfl
@[simp] private lemma iterAddSumFinal_numOutputs (m b : ℕ) :
    (iterAddSumFinal m b).numOutputs = b + Nat.log 2 (m + 1) + 2 + 1 := by
  dsimp only [iterAddSumFinal]; rw [composeCircuit_numOutputs, claAddCircuit_numOutputs]

private def iterAddCore (m b : ℕ) : BoolCircuit :=
  let w := b + Nat.log 2 (m + 1) + 2
  composeCircuit (iterAddSumFinal m b) (wirePermCircuit (w + 1) w fun i => ⟨i.1, by have := i.isLt; omega⟩)
    fun i => Sum.inr ⟨i.1, by rw [iterAddSumFinal_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩

@[simp] private lemma iterAddCore_numInputs (m b : ℕ) : (iterAddCore m b).numInputs = m * b := rfl
@[simp] private lemma iterAddCore_numOutputs (m b : ℕ) :
    (iterAddCore m b).numOutputs = b + Nat.log 2 (m + 1) + 2 := by
  dsimp only [iterAddCore]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

private lemma iterAddCircuit_eq_ite (m b : ℕ) :
    iterAddCircuit m b =
      if m * b = 0 then constCircuit 0 (b + Nat.log 2 (m + 1) + 2) (fun _ => false)
      else iterAddCore m b := by
  by_cases hm0 : m = 0
  · subst hm0; dsimp only [iterAddCircuit]; rw [dif_pos rfl, if_pos (zero_mul b)]
  · by_cases hb0 : b = 0
    · subst hb0; dsimp only [iterAddCircuit]; rw [dif_neg hm0, dif_pos rfl, if_pos (mul_zero m)]
    · have hmb : m * b ≠ 0 := Nat.mul_ne_zero hm0 hb0
      have hnot : ¬ (m = 0 ∨ b = 0) := not_or.mpr ⟨hm0, hb0⟩
      dsimp only [iterAddCircuit]
      rw [dif_neg hm0, dif_neg hb0, if_neg hmb]
      let w := b + Nat.log 2 (m + 1) + 2
      let permFn : Fin (m * (2 * w)) → Fin (m * b + 1) := fun i =>
        let k := i.1 / (2 * w)
        let loc := i.1 % (2 * w)
        have hk : k < m := div_lt_of_lt_mul_left i.2
        if hloc : loc < w then
          if hbit : loc < b then
            ⟨k * b + loc, Nat.lt_succ_of_lt (mul_add_lt_mul_left hk hbit)⟩
          else ⟨k * b + (b - 1),
            Nat.lt_succ_of_lt (mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one))⟩
        else ⟨m * b, by omega⟩
      let lhsPair := composeCircuit (iterAddWithZero m b) (wirePermCircuit (m * b + 1) (m * (2 * w)) permFn)
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < m * b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
          rw [iterAddWithZero_numOutputs]; exact hi⟩)
      let lhsRed := composeCircuit lhsPair
        (binaryTreeCombineCircuit m (2 * w) (fourToTwoCSACircuit w)
          (by rw [fourToTwoCSACircuit_numInputs]; ring) (fourToTwoCSACircuit_numOutputs w) (fun _ => false))
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < m * (2 * w) := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
          dsimp only [lhsPair]
          rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
      let lhsSum := composeCircuit lhsRed (claAddCircuit w)
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)
          dsimp only [lhsRed]
          rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; exact hi⟩)
      have hperm_eq : wirePermCircuit (m * b + 1) (m * (2 * w)) permFn =
          wirePermCircuit (m * b + 1) (m * (2 * w)) (fun i =>
            if hmb : m = 0 ∨ b = 0 then ⟨0, Nat.zero_lt_succ _⟩
            else
              let k := i.1 / (2 * w)
              let loc := i.1 % (2 * w)
              have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hmb (Or.inl h))
              have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => hmb (Or.inr h))
              have hk : k < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm m (2 * w)))
              if hloc : loc < w then
                if hbit : loc < b then ⟨k * b + loc, by nlinarith⟩
                else ⟨k * b + (b - 1), by have : b - 1 < b := Nat.sub_lt hb0 Nat.zero_lt_one; nlinarith⟩
              else ⟨m * b, Nat.lt_succ_self _⟩) := by
        refine wp_congr_loc rfl fun i => ?_
        have hmb' : ¬ (m = 0 ∨ b = 0) := hnot
        dsimp only [permFn]
        rw [dif_neg hmb']
      have hpair : lhsPair = iterAddPairSignExt m b := by
        dsimp only [lhsPair, iterAddPairSignExt]
        exact composeArithmeticCircuit_congr_eq rfl hperm_eq (fun _ => rfl)
      have hred : lhsRed = iterAddRed m b := by
        dsimp only [lhsRed, iterAddRed, iterAddTree]
        exact composeArithmeticCircuit_congr_eq hpair (binaryTreeCombineCircuit_congr_proofs _ _ _ _ _ _ _ _) (fun _ => rfl)
      have hsum : lhsSum = iterAddSumFinal m b := by
        dsimp only [lhsSum, iterAddSumFinal]
        exact composeArithmeticCircuit_congr_eq hred rfl (fun _ => rfl)
      dsimp only [iterAddCore]
      exact composeArithmeticCircuit_congr_eq hsum rfl (fun _ => rfl)

private lemma iterAddWithZero_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun m a => iterAddWithZero m (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bm : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => m
  let bb : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let bmbFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => bm m a * bb m a
  have hbm : IsLogspaceComputableFn 1 bm := cl.2.2.1 1
  have hbb : IsLogspaceComputableFn 1 bb := cl.2.1 1 ⟨0, Nat.zero_lt_one⟩
  have hbmb : IsLogspaceComputableFn 1 bmbFn := cl.2.2.2.2.2.1 1 _ _ hbm hbb
  refine shareParCircuit_preserve_paramDirectGen
    (fun m a => wirePermCircuit (bmbFn m a) (bmbFn m a) id)
    (fun m a => constCircuit (bmbFn m a) 1 (fun _ => false))
    (fun _ _ => rfl)
    (wirePermCircuit_hasParamDirectGen bmbFn bmbFn _ hbmb hbmb ?_)
    (constCircuit_hasParamDirectGen bmbFn (fun _ _ => 1) (fun _ _ _ => false) hbmb (cl.1 1 1)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 2 0)))
  let lastFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
  let bmb'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bmbFn n fun i => a i.castSucc
  have hlast : IsLogspaceComputableFn 2 lastFn := cl.2.1 2 (Fin.last 1)
  have hbmb' : IsLogspaceComputableFn 2 bmb'Fn := isLogspaceComputableFn_weakenLast hbmb
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc hlast hbmb' hlast (cl.1 2 0))
  dsimp only [lastFn, bmb'Fn, bmbFn, bm, bb]; split_ifs <;> rfl

private lemma iterAddPairSignExt_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun m a => iterAddPairSignExt m (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bm : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => m
  let bb : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let bw : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => a 0 + Nat.log 2 (m + 1) + 2
  let bmbFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => bm m a * bb m a
  let b2wFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => 2 * bw m a
  let bm2wFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => bm m a * b2wFn m a
  have hbm : IsLogspaceComputableFn 1 bm := cl.2.2.1 1
  have hbb : IsLogspaceComputableFn 1 bb := cl.2.1 1 ⟨0, Nat.zero_lt_one⟩
  have hbw : IsLogspaceComputableFn 1 bw :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbb (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hbm (cl.1 1 1)))) (cl.1 1 2)
  have hbmb : IsLogspaceComputableFn 1 bmbFn := cl.2.2.2.2.2.1 1 _ _ hbm hbb
  have hb2w : IsLogspaceComputableFn 1 b2wFn := cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hbw
  have hbm2w : IsLogspaceComputableFn 1 bm2wFn := cl.2.2.2.2.2.1 1 _ _ hbm hb2w
  refine composeCircuit_inr_id_loc _ _ iterAddWithZero_hasParamDirectGen
    (wirePermCircuit_hasParamDirectGen (fun m a => bmbFn m a + 1) bm2wFn _
      (cl.2.2.2.1 1 _ _ hbmb (cl.1 1 1)) hbm2w ?_)
    (fun m a i => by rw [iterAddWithZero_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let lastFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
  let b'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bb n fun i => a i.castSucc
  let w'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bw n fun i => a i.castSucc
  let b2w'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => b2wFn n fun i => a i.castSucc
  let bm2w'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bm2wFn n fun i => a i.castSucc
  let bmb'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bmbFn n fun i => a i.castSucc
  let kIdxFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if b2w'Fn n a = 0 then 0 else lastFn n a / b2w'Fn n a
  let locIdxFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if b2w'Fn n a = 0 then 0 else lastFn n a % b2w'Fn n a
  let kbFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => kIdxFn n a * b'Fn n a
  let exprFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a =>
    if locIdxFn n a < w'Fn n a then
      if locIdxFn n a < b'Fn n a then kbFn n a + locIdxFn n a
      else kbFn n a + (b'Fn n a - 1)
    else bmb'Fn n a
  have hlast : IsLogspaceComputableFn 2 lastFn := cl.2.1 2 (Fin.last 1)
  have hb' : IsLogspaceComputableFn 2 b'Fn := isLogspaceComputableFn_weakenLast hbb
  have hw' : IsLogspaceComputableFn 2 w'Fn := isLogspaceComputableFn_weakenLast hbw
  have hb2w' : IsLogspaceComputableFn 2 b2w'Fn := isLogspaceComputableFn_weakenLast hb2w
  have hbm2w' : IsLogspaceComputableFn 2 bm2w'Fn := isLogspaceComputableFn_weakenLast hbm2w
  have hbmb' : IsLogspaceComputableFn 2 bmb'Fn := isLogspaceComputableFn_weakenLast hbmb
  have hkIdx : IsLogspaceComputableFn 2 kIdxFn := cl.2.2.2.2.2.2.1 2 lastFn b2w'Fn hlast hb2w'
  have hlocIdx : IsLogspaceComputableFn 2 locIdxFn := cl.2.2.2.2.2.2.2.1 2 lastFn b2w'Fn hlast hb2w'
  have hkb : IsLogspaceComputableFn 2 kbFn := cl.2.2.2.2.2.1 2 kIdxFn b'Fn hkIdx hb'
  have hexpr : IsLogspaceComputableFn 2 exprFn :=
    ifLtI_loc hlocIdx hw'
      (ifLtI_loc hlocIdx hb' (cl.2.2.2.1 2 kbFn locIdxFn hkb hlocIdx)
        (cl.2.2.2.1 2 kbFn (fun n a => b'Fn n a - 1) hkb (cl.2.2.2.2.1 2 b'Fn (fun _ _ => 1) hb' (cl.1 2 1))))
      hbmb'
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc hlast hbm2w'
      (ifEqI_loc hbmb' (cl.1 2 0) (cl.1 2 0) hexpr)
      (cl.1 2 0))
  dsimp only [exprFn, kbFn, locIdxFn, kIdxFn, bmb'Fn, bm2w'Fn, b2w'Fn, w'Fn, b'Fn, lastFn, bm, bb, bw, bmbFn, b2wFn, bm2wFn]
  by_cases hlt : a (Fin.last 1) < n * (2 * (a (Fin.castSucc 0) + Nat.log 2 (n + 1) + 2))
  · rw [dif_pos hlt, if_pos hlt]
    have hcast0 : a (Fin.castSucc 0) = a ⟨0, by omega⟩ := rfl
    have hmb_eq : n * a (Fin.castSucc 0) = 0 ↔ n = 0 ∨ a (Fin.castSucc 0) = 0 := Nat.mul_eq_zero
    by_cases hmb0 : n = 0 ∨ a (Fin.castSucc 0) = 0
    · have hzero : n * a (Fin.castSucc 0) = 0 := hmb_eq.mpr hmb0
      rw [dif_pos hmb0, if_pos (by simpa [hcast0] using hzero)]
    · have hnz : n * a (Fin.castSucc 0) ≠ 0 := fun h => hmb0 (hmb_eq.mp h)
      rw [dif_neg hmb0, if_neg (by simpa [hcast0] using hnz)]
      have h2w0 : 2 * (a (Fin.castSucc 0) + Nat.log 2 (n + 1) + 2) ≠ 0 := by omega
      simp only [h2w0, ↓reduceIte]
      by_cases hloc : a (Fin.last 1) % (2 * (a (Fin.castSucc 0) + Nat.log 2 (n + 1) + 2)) <
          a (Fin.castSucc 0) + Nat.log 2 (n + 1) + 2
      · rw [dif_pos hloc, if_pos (by simpa [hcast0] using hloc)]
        by_cases hbit : a (Fin.last 1) % (2 * (a (Fin.castSucc 0) + Nat.log 2 (n + 1) + 2)) < a (Fin.castSucc 0)
        · rw [dif_pos hbit, if_pos (by simpa [hcast0] using hbit)]
        · rw [dif_neg hbit, if_neg (by simpa [hcast0] using hbit)]
      · rw [dif_neg hloc, if_neg (by simpa [hcast0] using hloc)]
  · rw [dif_neg hlt, if_neg hlt]

private lemma iterAddTree_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun m a => iterAddTree m (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bm : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => m
  let bb : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let bw : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => a 0 + Nat.log 2 (m + 1) + 2
  let b2wFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => 2 * bw m a
  have hbm : IsLogspaceComputableFn 1 bm := cl.2.2.1 1
  have hbb : IsLogspaceComputableFn 1 bb := cl.2.1 1 ⟨0, Nat.zero_lt_one⟩
  have hbw : IsLogspaceComputableFn 1 bw :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbb (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hbm (cl.1 1 1)))) (cl.1 1 2)
  have hb2w : IsLogspaceComputableFn 1 b2wFn := cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hbw
  exact binaryTreeCombineCircuit_preserve_paramDirectGen 1 bm b2wFn
    (fun m a => fourToTwoCSACircuit (bw m a))
    (fun m a => (fourToTwoCSACircuit_numInputs (bw m a)).trans (by ring))
    (fun m a => fourToTwoCSACircuit_numOutputs (bw m a))
    (fun _ _ _ => false)
    hbm hb2w (fourToTwoCSACircuit_hasParamDirectGen bw hbw)
    (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 2 0))

private lemma iterAddCore_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun m a => iterAddCore m (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bm : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => m
  let bb : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let bw : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => a 0 + Nat.log 2 (m + 1) + 2
  have hbm : IsLogspaceComputableFn 1 bm := cl.2.2.1 1
  have hbb : IsLogspaceComputableFn 1 bb := cl.2.1 1 ⟨0, Nat.zero_lt_one⟩
  have hbw : IsLogspaceComputableFn 1 bw :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbb (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hbm (cl.1 1 1)))) (cl.1 1 2)
  have hred : HasParamDirectCircuitGen 1 (fun m a => iterAddRed m (a 0)) := by
    dsimp only [iterAddRed]
    exact composeCircuit_inr_id_loc
      (fun m a => iterAddPairSignExt m (a 0)) (fun m a => iterAddTree m (a 0))
      iterAddPairSignExt_hasParamDirectGen iterAddTree_hasParamDirectGen
      (fun m a i => by rw [iterAddPairSignExt_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (iterAddTree_numInputs _ _))
  have hsum : HasParamDirectCircuitGen 1 (fun m a => iterAddSumFinal m (a 0)) := by
    dsimp only [iterAddSumFinal]
    exact composeCircuit_inr_id_loc
      (fun m a => iterAddRed m (a 0)) (fun m a => claAddCircuit (bw m a))
      hred (claAddCircuit_hasParamDirectGen_param bw hbw)
      (fun m a i => by rw [iterAddRed_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs _))
  dsimp only [iterAddCore]
  refine composeCircuit_inr_id_loc
    (fun m a => iterAddSumFinal m (a 0))
    (fun m a => wirePermCircuit (bw m a + 1) (bw m a) fun i => ⟨i.1, by have := i.isLt; omega⟩)
    hsum
    (wirePermCircuit_hasParamDirectGen (fun m a => bw m a + 1) bw _
      (cl.2.2.2.1 1 _ _ hbw (cl.1 1 1)) hbw ?_)
    (fun m a i => by rw [iterAddSumFinal_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let lastFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
  let w'Fn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bw n fun i => a i.castSucc
  have hlast : IsLogspaceComputableFn 2 lastFn := cl.2.1 2 (Fin.last 1)
  have hw' : IsLogspaceComputableFn 2 w'Fn := isLogspaceComputableFn_weakenLast hbw
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc hlast hw' hlast (cl.1 2 0))
  dsimp only [lastFn, w'Fn, bw]
  split_ifs <;> simp

private lemma iterAddWithZero_eval (m b : ℕ) (x : Fin (m * b) → Bool)
    (o : Fin (m * b + 1)) :
    (iterAddWithZero m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddWithZero_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddWithZero_numOutputs m b).symm⟩ =
      if h : o.1 < m * b then x ⟨o.1, h⟩ else false := by
  let wp := wirePermCircuit (m * b) (m * b) id
  let cc := constCircuit (m * b) 1 fun _ => false
  let sp := shareParCircuit wp cc (by rw [wirePermCircuit_numInputs, constCircuit_numInputs])
  let xsp : Fin sp.numInputs → Bool :=
    fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt ((shareParCircuit_numInputs wp cc _).trans (wirePermCircuit_numInputs _ _ _))⟩
  let osp : Fin sp.numOutputs :=
    ⟨o.1, Nat.lt_of_lt_of_eq o.isLt ((shareParCircuit_numOutputs wp cc _).trans
      (by rw [wirePermCircuit_numOutputs, constCircuit_numOutputs])).symm⟩
  have hev : (iterAddWithZero m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddWithZero_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddWithZero_numOutputs m b).symm⟩ = sp.eval xsp osp := rfl
  refine hev.trans ?_
  dsimp only [sp]
  rw [shareParCircuit_eval]
  have hwp_out : wp.numOutputs = m * b := wirePermCircuit_numOutputs _ _ _
  by_cases ho : o.1 < m * b
  · have ho' : osp.1 < wp.numOutputs := by dsimp only [osp]; rw [hwp_out]; exact ho
    rw [dif_pos ho', dif_pos ho]
    refine (arithmeticCircuit_eval_congr rfl _
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq ho (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
    rw [wirePermCircuit_eval]
    rfl
  · have ho' : ¬ osp.1 < wp.numOutputs := by dsimp only [osp]; rw [hwp_out]; exact ho
    rw [dif_neg ho', dif_neg ho]
    refine (arithmeticCircuit_eval_congr rfl _
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (constCircuit_numInputs _ _ _)⟩)
      (fun _ _ _ => rfl) _ ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (constCircuit_numOutputs _ _ _).symm⟩
      (by dsimp only [osp]; have := o.isLt; omega)).trans ?_
    exact constCircuit_eval (m * b) 1 (fun _ => false) _ _

private lemma iterAddPairSignExt_eval (m b : ℕ) (_hm0 : m ≠ 0) (hb0 : b ≠ 0)
    (x : Fin (m * b) → Bool) (k : Fin m)
    (j : Fin (2 * (b + Nat.log 2 (m + 1) + 2))) :
    let w := b + Nat.log 2 (m + 1) + 2
    (iterAddPairSignExt m b).eval
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.isLt (iterAddPairSignExt_numInputs m b)⟩)
      ⟨k.1 * (2 * w) + j.1, by
        rw [iterAddPairSignExt_numOutputs]
        exact mul_add_lt_mul_left k.isLt j.isLt⟩ =
      if _hjw : j.1 < w then
        let xk : Fin b → Bool := fun i => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩
        if hjb : j.1 < b then xk ⟨j.1, hjb⟩
        else xk ⟨b - 1, Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one⟩
      else false := by
  intro w
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
  let wp := wirePermCircuit (m * b + 1) (m * (2 * w)) fun i =>
    if hmb : m = 0 ∨ b = 0 then ⟨0, Nat.zero_lt_succ _⟩
    else
      let k0 := i.1 / (2 * w)
      let loc0 := i.1 % (2 * w)
      have hm0' : 0 < m := Nat.pos_of_ne_zero (fun h => hmb (Or.inl h))
      have hb0' : 0 < b := Nat.pos_of_ne_zero (fun h => hmb (Or.inr h))
      have hk' : k0 < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm _ _))
      if hloc : loc0 < w then
        if hbit : loc0 < b then ⟨k0 * b + loc0, by nlinarith⟩
        else ⟨k0 * b + (b - 1), by have : b - 1 < b := Nat.sub_lt hb0' Nat.zero_lt_one; nlinarith⟩
      else ⟨m * b, Nat.lt_succ_self _⟩
  let wire : Fin wp.numInputs → Fin (iterAddWithZero m b).numInputs ⊕ Fin (iterAddWithZero m b).numOutputs :=
    fun i => Sum.inr ⟨i.1, by rw [iterAddWithZero_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩
  let xwz : Fin (iterAddWithZero m b).numInputs → Bool :=
    fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.isLt (iterAddWithZero_numInputs m b)⟩
  let ob : Fin wp.numOutputs :=
    ⟨k.1 * (2 * w) + j.1, by dsimp only [wp]; rw [wirePermCircuit_numOutputs]; exact mul_add_lt_mul_left k.isLt j.isLt⟩
  have hev : (iterAddPairSignExt m b).eval
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.isLt (iterAddPairSignExt_numInputs m b)⟩)
      ⟨k.1 * (2 * w) + j.1, by rw [iterAddPairSignExt_numOutputs]; exact mul_add_lt_mul_left k.isLt j.isLt⟩ =
      (composeCircuit (iterAddWithZero m b) wp wire).eval xwz ob := rfl
  refine hev.trans ((composeCircuit_eval (iterAddWithZero m b) wp wire xwz ob).trans ?_)
  dsimp only [wire, wp, ob]
  rw [wirePermCircuit_eval]
  have hnot : ¬ (m = 0 ∨ b = 0) := not_or.mpr ⟨_hm0, hb0⟩
  rw [dif_neg hnot]
  have h2w0 : 0 < 2 * w := by omega
  have hdiv : (k.1 * (2 * w) + j.1) / (2 * w) = k.1 := by
    rw [mul_comm k.1 (2 * w), Nat.mul_add_div h2w0, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (k.1 * (2 * w) + j.1) % (2 * w) = j.1 := by
    rw [mul_comm k.1 (2 * w), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hdiv, hmod]
  by_cases hloc : j.1 < w
  · simp only [hloc, ↓reduceDIte]
    by_cases hbit : j.1 < b
    · simp only [hbit, ↓reduceDIte]
      refine (arithmeticCircuit_eval_congr rfl _ xwz (fun _ _ _ => rfl) _
        ⟨k.1 * b + j.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (mul_add_lt_mul_left k.isLt hbit))
          (iterAddWithZero_numOutputs m b).symm⟩ rfl).trans ?_
      dsimp only [xwz]
      exact (iterAddWithZero_eval m b x ⟨k.1 * b + j.1, Nat.lt_succ_of_lt (mul_add_lt_mul_left k.isLt hbit)⟩).trans
        (dif_pos (mul_add_lt_mul_left k.isLt hbit))
    · simp only [hbit, ↓reduceDIte]
      have hlt_mb : k.1 * b + (b - 1) < m * b := mul_add_lt_mul_left k.isLt (Nat.sub_lt hb Nat.zero_lt_one)
      refine (arithmeticCircuit_eval_congr rfl _ xwz (fun _ _ _ => rfl) _
        ⟨k.1 * b + (b - 1), Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt hlt_mb)
          (iterAddWithZero_numOutputs m b).symm⟩ rfl).trans ?_
      dsimp only [xwz]
      exact (iterAddWithZero_eval m b x ⟨k.1 * b + (b - 1), Nat.lt_succ_of_lt hlt_mb⟩).trans (dif_pos hlt_mb)
  · simp only [hloc, ↓reduceDIte]
    refine (arithmeticCircuit_eval_congr rfl _ xwz (fun _ _ _ => rfl) _
      ⟨m * b, Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (iterAddWithZero_numOutputs m b).symm⟩ rfl).trans ?_
    dsimp only [xwz]
    exact (iterAddWithZero_eval m b x ⟨m * b, Nat.lt_succ_self _⟩).trans (dif_neg (Nat.lt_irrefl _))

private def csaPairSum (w : ℕ) (v : Fin (2 * w) → Bool) : ZMod (2 ^ w) :=
  (bitsToNat (fun j : Fin w => v ⟨j.1, by omega⟩) : ZMod (2 ^ w)) +
  (bitsToNat (fun j : Fin w => v ⟨w + j.1, by omega⟩) : ZMod (2 ^ w))

private lemma csaPairSum_zero (w : ℕ) : csaPairSum w (fun _ => false) = 0 := by
  dsimp only [csaPairSum, bitsToNat]; simp

private lemma fourToTwoCSACircuit_csaPairSum (w : ℕ) (v : Fin (2 * (2 * w)) → Bool) :
    csaPairSum w (fun o => (fourToTwoCSACircuit w).eval
      (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.isLt ((fourToTwoCSACircuit_numInputs w).trans (by ring))⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (fourToTwoCSACircuit_numOutputs w).symm⟩) =
    csaPairSum w (fun j => v ⟨j.1, by omega⟩) + csaPairSum w (fun j => v ⟨2 * w + j.1, by omega⟩) := by
  let v' : Fin (4 * w) → Bool := fun i => v ⟨i.1, by omega⟩
  have hev := fourToTwoCSACircuit_eval w v'
  dsimp only [csaPairSum]
  have hS : (fun j : Fin w => (fourToTwoCSACircuit w).eval
      (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.isLt ((fourToTwoCSACircuit_numInputs w).trans (by ring))⟩)
      ⟨(⟨j.1, by omega⟩ : Fin (2 * w)).1, Nat.lt_of_lt_of_eq (by omega) (fourToTwoCSACircuit_numOutputs w).symm⟩) =
      fun j : Fin w => (fourToTwoCSACircuit w).eval (fun i => v' ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (fourToTwoCSACircuit_numInputs w)⟩)
        ⟨j.1, by rw [fourToTwoCSACircuit_numOutputs]; omega⟩ := by
    funext j; congr 1
  have hC : (fun j : Fin w => (fourToTwoCSACircuit w).eval
      (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.isLt ((fourToTwoCSACircuit_numInputs w).trans (by ring))⟩)
      ⟨(⟨w + j.1, by omega⟩ : Fin (2 * w)).1, Nat.lt_of_lt_of_eq (by omega) (fourToTwoCSACircuit_numOutputs w).symm⟩) =
      fun j : Fin w => (fourToTwoCSACircuit w).eval (fun i => v' ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (fourToTwoCSACircuit_numInputs w)⟩)
        ⟨w + j.1, by rw [fourToTwoCSACircuit_numOutputs]; omega⟩ := by
    funext j; congr 1
  have hX0 : (fun j : Fin w => v' ⟨j.1, by omega⟩) = fun j : Fin w => v ⟨(⟨j.1, by omega⟩ : Fin (2 * w)).1, by omega⟩ := rfl
  have hX1 : (fun j : Fin w => v' ⟨w + j.1, by omega⟩) = fun j : Fin w => v ⟨(⟨w + j.1, by omega⟩ : Fin (2 * w)).1, by omega⟩ := rfl
  have hX2 : (fun j : Fin w => v' ⟨2 * w + j.1, by omega⟩) = fun j : Fin w => v ⟨2 * w + (⟨j.1, by omega⟩ : Fin (2 * w)).1, by omega⟩ := rfl
  have hX3 : (fun j : Fin w => v' ⟨3 * w + j.1, by omega⟩) =
      fun j : Fin w => v ⟨2 * w + (⟨w + j.1, by omega⟩ : Fin (2 * w)).1, by omega⟩ := by
    funext j; dsimp only [v']; congr 1; apply Fin.ext; dsimp; omega
  rw [hS, hC]
  refine hev.trans ?_
  rw [hX0, hX1, hX2, hX3]
  ring

private lemma iterAddWithZero_size (m b : ℕ) : (iterAddWithZero m b).size = m * b + 1 :=
  (shareParCircuit_size _ _ _).trans (by rw [wirePermCircuit_size, constCircuit_size])

private lemma iterAddCore_size (m b : ℕ) :
    (iterAddCore m b).size =
      let w := b + Nat.log 2 (m + 1) + 2
      (m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + (claAddCircuit w).size + w := by
  dsimp only [iterAddCore, iterAddSumFinal, iterAddRed, iterAddPairSignExt]
  simp only [composeCircuit_size, wirePermCircuit_size, iterAddWithZero_size]

private lemma iterAddPairBlk_eval (m b : ℕ) (hb : 1 ≤ b) (x : Fin (m * b) → Bool)
    (pOut : Fin (m * (2 * (b + Nat.log 2 (m + 1) + 2))) → Bool)
    (hpOut : ∀ (k : Fin m) (j : Fin (2 * (b + Nat.log 2 (m + 1) + 2))),
      pOut ⟨k.1 * (2 * (b + Nat.log 2 (m + 1) + 2)) + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩ =
      if _hjw : j.1 < b + Nat.log 2 (m + 1) + 2 then
        let xk : Fin b → Bool := fun i => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩
        if hjb : j.1 < b then xk ⟨j.1, hjb⟩
        else xk ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
      else false)
    (k : Fin m) :
    csaPairSum (b + Nat.log 2 (m + 1) + 2)
      (fun j => pOut ⟨k.1 * (2 * (b + Nat.log 2 (m + 1) + 2)) + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩) =
    (bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) :
      ZMod (2 ^ (b + Nat.log 2 (m + 1) + 2))) := by
  let w := b + Nat.log 2 (m + 1) + 2
  have hhi0 : bitsToNat (fun j : Fin w => pOut ⟨k.1 * (2 * w) + (w + j.1), by
      have hj := j.isLt; exact mul_add_lt_mul_left k.isLt (show w + j.1 < 2 * w by omega)⟩) = 0 := by
    unfold bitsToNat
    refine Finset.sum_eq_zero fun j _ => ?_
    have hp := hpOut k ⟨w + j.1, by have hj := j.isLt; dsimp only [w] at hj; omega⟩
    dsimp only at hp
    rw [dif_neg (by have hj := j.isLt; omega)] at hp
    have hp' : pOut ⟨k.1 * (2 * w) + (w + j.1), by
        have hj := j.isLt; exact mul_add_lt_mul_left k.isLt (show w + j.1 < 2 * w by omega)⟩ = false := hp
    dsimp only
    simp [hp']
  dsimp only [csaPairSum]
  have hhigh0 : (bitsToNat (fun j : Fin w => pOut ⟨k.1 * (2 * w) + (⟨w + j.1, by omega⟩ : Fin (2 * w)).1,
      mul_add_lt_mul_left k.isLt (by omega)⟩) : ZMod (2 ^ w)) = 0 := by
    have hcon : (fun j : Fin w => pOut ⟨k.1 * (2 * w) + (⟨w + j.1, by omega⟩ : Fin (2 * w)).1,
        mul_add_lt_mul_left k.isLt (by omega)⟩) =
        fun j : Fin w => pOut ⟨k.1 * (2 * w) + (w + j.1), by
          have hj := j.isLt; exact mul_add_lt_mul_left k.isLt (show w + j.1 < 2 * w by omega)⟩ := rfl
    rw [hcon, hhi0]; simp
  have hlow_ext : (fun j : Fin w => pOut ⟨k.1 * (2 * w) + (⟨j.1, by omega⟩ : Fin (2 * w)).1,
      mul_add_lt_mul_left k.isLt (by omega)⟩) =
      (fun j : Fin w =>
        let xk : Fin b → Bool := fun i => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩
        if hjb : j.1 < b then xk ⟨j.1, hjb⟩ else xk ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) := by
    funext j
    have hp := hpOut k ⟨j.1, by have hj := j.isLt; dsimp only [w] at hj; omega⟩
    dsimp only at hp
    rw [dif_pos j.isLt] at hp
    exact hp
  rw [hhigh0, add_zero, hlow_ext]
  have hbw : b ≤ w := by dsimp only [w]; omega
  dsimp only [w] at hbw ⊢
  exact signExt_bitsToNat_zmod hb hbw (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)

private lemma iterAddCore_eval (m b : ℕ) (hm0 : m ≠ 0) (hb : 1 ≤ b) (x : Fin (m * b) → Bool) :
    bitsToInt ((iterAddCore m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddCore_numInputs m b)⟩)) =
      ∑ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) := by
  have hb0 : b ≠ 0 := by omega
  let w := b + Nat.log 2 (m + 1) + 2
  let outCore : Fin w → Bool := fun o =>
    (iterAddCore m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddCore_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddCore_numOutputs m b).symm⟩
  have hout_eq : bitsToInt ((iterAddCore m b).eval fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddCore_numInputs m b)⟩) =
      bitsToInt outCore := bitsToInt_congr (iterAddCore_numOutputs m b) _ _ (fun _ _ _ => rfl)
  rw [hout_eq]
  let pairOut : Fin (m * (2 * w)) → Bool := fun i =>
    (iterAddPairSignExt m b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (iterAddPairSignExt_numInputs m b)⟩)
      ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddPairSignExt_numOutputs m b).symm⟩
  let redOut : Fin (2 * w) → Bool := fun o =>
    (binaryTreeCombineCircuit m (2 * w) (fourToTwoCSACircuit w)
      ((fourToTwoCSACircuit_numInputs w).trans (by ring))
      (fourToTwoCSACircuit_numOutputs w) (fun _ => false)).eval
      (fun i => pairOut ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _).symm⟩
  have hred_eq : ∀ o : Fin (2 * w),
      (iterAddRed m b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (iterAddRed_numInputs m b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddRed_numOutputs m b).symm⟩ = redOut o := by
    intro o
    exact (composeCircuit_eval (iterAddPairSignExt m b) (iterAddTree m b)
      (fun i => Sum.inr ⟨i.1, by rw [iterAddPairSignExt_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (iterAddTree_numInputs m b)⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (iterAddRed_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddRed_numOutputs m b).symm⟩).trans rfl
  let sumOut : Fin (w + 1) → Bool := fun o =>
    (claAddCircuit w).eval (fun i => redOut ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (claAddCircuit_numInputs w)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (claAddCircuit_numOutputs w).symm⟩
  have hsum_eq : ∀ o : Fin (w + 1),
      (iterAddSumFinal m b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (iterAddSumFinal_numInputs m b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddSumFinal_numOutputs m b).symm⟩ = sumOut o := by
    intro o
    have heval := composeCircuit_eval (iterAddRed m b) (claAddCircuit w)
      (fun i => Sum.inr ⟨i.1, by rw [iterAddRed_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs w)⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (iterAddSumFinal_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddSumFinal_numOutputs m b).symm⟩
    refine heval.trans ?_
    dsimp only [sumOut]; congr 1; funext i
    exact hred_eq ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (claAddCircuit_numInputs w)⟩
  have hout_sum : ∀ o : Fin w, outCore o = sumOut ⟨o.1, by omega⟩ := by
    intro o
    have heval := composeCircuit_eval (iterAddSumFinal m b)
      (wirePermCircuit (w + 1) w fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => Sum.inr ⟨i.1, by rw [iterAddSumFinal_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (iterAddCore_numInputs m b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddCore_numOutputs m b).symm⟩
    refine heval.trans ?_
    rw [wirePermCircuit_eval]
    exact hsum_eq ⟨o.1, by omega⟩
  have hcla := claAddCircuit_correct_and_uniform.1 w (fun i => redOut ⟨i.1, i.isLt⟩)
  have hz_cla : (bitsToNat outCore : ZMod (2 ^ w)) =
      (bitsToNat (fun i : Fin w => redOut ⟨i.1, by omega⟩) : ZMod (2 ^ w)) +
      (bitsToNat (fun i : Fin w => redOut ⟨w + i.1, by omega⟩) : ZMod (2 ^ w)) := by
    have hnats : bitsToNat outCore + (if sumOut ⟨w, by omega⟩ = true then 2 ^ w else 0) =
        bitsToNat (fun i : Fin w => redOut ⟨i.1, by omega⟩) +
        bitsToNat (fun i : Fin w => redOut ⟨w + i.1, by omega⟩) := by
      have hout_sub : (fun i : Fin w =>
          (claAddCircuit w).eval (fun j => redOut ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (claAddCircuit_numInputs w)⟩)
            ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.isLt) (claAddCircuit_numOutputs w).symm⟩) = outCore := by
        funext i; exact (hout_sum i).symm
      have hfin_w : sumOut ⟨w, by omega⟩ =
          (claAddCircuit w).eval (fun j => redOut ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (claAddCircuit_numInputs w)⟩)
            ⟨w, Nat.lt_of_lt_of_eq (Nat.lt_succ_self w) (claAddCircuit_numOutputs w).symm⟩ := rfl
      dsimp only at hcla
      rw [hout_sub, ← hfin_w] at hcla
      exact hcla
    have hz := congrArg (fun n : ℕ => (n : ZMod (2 ^ w))) hnats
    have hw0 : ((2 ^ w : ℕ) : ZMod (2 ^ w)) = 0 := ZMod.natCast_self (2 ^ w)
    have hw0' : (2 : ZMod (2 ^ w)) ^ w = 0 := by exact_mod_cast hw0
    push_cast at hz
    by_cases hco : sumOut ⟨w, by omega⟩ = true
    · simp [hco, hw0'] at hz; exact hz
    · simp [hco] at hz; exact hz
  have htree_hom := binaryTreeCombineCircuit_eval_addHom (M := ZMod (2 ^ w))
    m (2 * w) (fourToTwoCSACircuit w)
    ((fourToTwoCSACircuit_numInputs w).trans (by ring))
    (fourToTwoCSACircuit_numOutputs w)
    (fun _ => false) (csaPairSum w)
    (csaPairSum_zero w)
    (fourToTwoCSACircuit_csaPairSum w)
    (fun i => pairOut ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
  have hinv_red : csaPairSum w redOut = (bitsToNat outCore : ZMod (2 ^ w)) := by
    dsimp only [csaPairSum]; rw [hz_cla]
  have hpair_blk : ∀ (k : Fin m),
      csaPairSum w (fun j => pairOut ⟨k.1 * (2 * w) + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩) =
      (bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) : ZMod (2 ^ w)) :=
    fun k => iterAddPairBlk_eval m b hb x pairOut (fun k' j' => iterAddPairSignExt_eval m b hm0 hb0 x k' j') k
  have hz_eq : ((bitsToInt outCore : ℤ) : ZMod (2 ^ w)) =
      ((∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩ : ℤ) : ZMod (2 ^ w)) := by
    have hnat_eq := bitsToInt_emod_eq_bitsToNat (by omega) outCore
    have hmod : ((bitsToInt outCore : ℤ) : ZMod (2 ^ w)) = ((bitsToNat outCore : ℤ) : ZMod (2 ^ w)) := by
      rw [ZMod.intCast_eq_intCast_iff]
      change bitsToInt outCore % (2 ^ w : ℤ) = (bitsToNat outCore : ℤ) % (2 ^ w : ℤ)
      rw [hnat_eq, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow outCore)]
    rw [hmod]
    have hnat_z : ((bitsToNat outCore : ℤ) : ZMod (2 ^ w)) = (bitsToNat outCore : ZMod (2 ^ w)) := by
      push_cast; rfl
    rw [hnat_z, ← hinv_red, htree_hom, List.sum_ofFn]
    push_cast
    exact Finset.sum_congr rfl fun k _ => hpair_blk k
  have heq_mod : (bitsToInt outCore) % (2 ^ w : ℤ) =
      (∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) % (2 ^ w : ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ (2 ^ w)).mp hz_eq
  have hbd1 : -(2 ^ (w - 1) : ℤ) ≤ bitsToInt outCore ∧ bitsToInt outCore < (2 ^ (w - 1) : ℤ) :=
    bitsToInt_bounds (by omega) outCore
  have hbd2 : -(2 ^ (w - 1) : ℤ) ≤
        (∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) ∧
      (∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) <
        (2 ^ (w - 1) : ℤ) := by
    have heach : ∀ k : Fin m,
        -(2 ^ (b - 1) : ℤ) ≤ bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) ∧
        bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) ≤ (2 ^ (b - 1) : ℤ) := by
      intro k
      have hk := bitsToInt_bounds hb (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)
      omega
    have hlo_sum : -(m : ℤ) * (2 ^ (b - 1) : ℤ) ≤
        (∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) := by
      calc -(m : ℤ) * (2 ^ (b - 1) : ℤ) = ∑ _k : Fin m, -(2 ^ (b - 1) : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => (heach k).1
    have hhi_sum : (∑ k : Fin m, bitsToInt fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) ≤
        (m : ℤ) * (2 ^ (b - 1) : ℤ) := by
      calc _ ≤ ∑ _k : Fin m, (2 ^ (b - 1) : ℤ) := Finset.sum_le_sum fun k _ => (heach k).2
        _ = (m : ℤ) * (2 ^ (b - 1) : ℤ) := by simp
    have hm_pow : m < 2 ^ (Nat.log 2 (m + 1) + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
      omega
    have hm_strict : (m : ℤ) * (2 ^ (b - 1) : ℤ) < (2 ^ (w - 1) : ℤ) := by
      have hpow_nat : m * 2 ^ (b - 1) < 2 ^ (w - 1) := by
        have hw1 : w - 1 = (b - 1) + (Nat.log 2 (m + 1) + 1) + 1 := by omega
        rw [hw1, pow_succ, pow_add]
        have h1 : m * 2 ^ (b - 1) < 2 ^ (Nat.log 2 (m + 1) + 1) * 2 ^ (b - 1) :=
          Nat.mul_lt_mul_of_pos_right hm_pow (Nat.one_le_pow _ _ (by norm_num))
        have h2 : 2 ^ (Nat.log 2 (m + 1) + 1) * 2 ^ (b - 1) ≤ (2 ^ (b - 1) * 2 ^ (Nat.log 2 (m + 1) + 1)) * 2 := by
          rw [mul_comm (2 ^ (Nat.log 2 (m + 1) + 1))]; omega
        omega
      exact_mod_cast hpow_nat
    constructor <;> linarith [hlo_sum, hhi_sum, hm_strict]
  exact int_eq_of_bounds_of_emod_eq (by positivity) hbd1.1 hbd1.2 hbd2.1 hbd2.2
    (by simpa [two_mul, ← pow_succ', show w - 1 + 1 = w by omega] using heq_mod)

/-- `iterAddCircuit m b` computes the exact signed sum of `m` `b`-bit two's-complement integers
in `O(log m + log b)` depth and polynomial size, with `HasParamDirectCircuitGen 1`.
*Proof hint*: `fourToTwoCSACircuit` preserves modular sum `a₁ + b₁ + a₂ + b₂ ≡ S + C (mod 2^w)`,
sign-extension to `w = b + Nat.log 2 (m + 1) + 2` prevents signed overflow for `≤ m` summands. -/
lemma iterAddCircuit_correct_and_uniform :
    (∀ m b (x : Fin (m * b) → Bool),
      1 ≤ b →
      bitsToInt ((iterAddCircuit m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs m b)⟩)) =
        ∑ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) ∧
    HasParamDirectCircuitGen 1 (fun m a => iterAddCircuit m (a 0)) ∧
    (∃ p : Polynomial ℕ, ∀ m b, (iterAddCircuit m b).size ≤ p.eval (m + b)) ∧
    (∃ c : ℕ, ∀ m b, (iterAddCircuit m b).circuitDepth ≤ c * Nat.log 2 (m + b + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m b x hb
    let w := b + Nat.log 2 (m + 1) + 2
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hcon : ∀ o : Fin w,
          (iterAddCircuit 0 b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs 0 b)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.2 (iterAddCircuit_numOutputs 0 b).symm⟩ = false := by
        intro o
        have heq : iterAddCircuit 0 b = constCircuit 0 w (fun _ => false) := by
          rw [iterAddCircuit_eq_ite, if_pos (zero_mul b)]
        refine (boolCircuit_eval_congr_loc heq _ _).trans ?_
        exact constCircuit_eval 0 w (fun _ => false) _ _
      have hw0 : w ≠ 0 := by omega
      dsimp only [bitsToInt]
      rw [dif_neg (by rw [iterAddCircuit_numOutputs]; exact hw0)]
      have hsum0 : (∑ i : Fin (iterAddCircuit 0 b).numOutputs,
          if (iterAddCircuit 0 b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs 0 b)⟩) i
          then (2 ^ i.1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : i.1 < w := Nat.lt_of_lt_of_eq i.isLt (iterAddCircuit_numOutputs 0 b)
        have hf := hcon ⟨i.1, hi⟩
        have hfin : (⟨i.1, Nat.lt_of_lt_of_eq hi (iterAddCircuit_numOutputs 0 b).symm⟩ : Fin (iterAddCircuit 0 b).numOutputs) = i :=
          Fin.ext rfl
        rw [hfin] at hf
        simp [hf]
      have hmsb : (iterAddCircuit 0 b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs 0 b)⟩)
          ⟨(iterAddCircuit 0 b).numOutputs - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by rw [iterAddCircuit_numOutputs]; exact hw0)) Nat.zero_lt_one⟩ = false := by
        have hi : (iterAddCircuit 0 b).numOutputs - 1 < w := by rw [iterAddCircuit_numOutputs]; omega
        simpa using hcon ⟨(iterAddCircuit 0 b).numOutputs - 1, hi⟩
      rw [hsum0, hmsb]; simp
    · have hc : ((iterAddCircuit m b).eval fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs m b)⟩) =
          fun o => (iterAddCore m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCore_numInputs m b)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt ((iterAddCircuit_numOutputs m b).trans (iterAddCore_numOutputs m b).symm)⟩ := by
        funext o
        exact boolCircuit_eval_congr_loc (by rw [iterAddCircuit_eq_ite, if_neg (Nat.mul_ne_zero hm0 (by omega))]) _ o
      rw [hc, bitsToInt_congr (iterAddCircuit_numOutputs m b) _ _ (fun j _ _ => rfl)]
      exact iterAddCore_eval m b hm0 hb x
  · have hcond : IsLogspaceComputableFn 1 (fun m a => m * a 0) :=
      isLogspaceComputableFn_closure.2.2.2.2.2.1 1 _ _ (isLogspaceComputableFn_closure.2.2.1 1)
        (isLogspaceComputableFn_closure.2.1 1 ⟨0, Nat.zero_lt_one⟩)
    have hbw : IsLogspaceComputableFn 1 (fun m a => a 0 + Nat.log 2 (m + 1) + 2) :=
      isLogspaceComputableFn_closure.2.2.2.1 1 _ _
        (isLogspaceComputableFn_closure.2.2.2.1 1 _ _ (isLogspaceComputableFn_closure.2.1 1 ⟨0, Nat.zero_lt_one⟩)
          (isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.1 1 _ (isLogspaceComputableFn_closure.2.2.2.1 1 _ _
            (isLogspaceComputableFn_closure.2.2.1 1) (isLogspaceComputableFn_closure.1 1 1))))
        (isLogspaceComputableFn_closure.1 1 2)
    have hzero : HasParamDirectCircuitGen 1 (fun m a => constCircuit 0 (a 0 + Nat.log 2 (m + 1) + 2) (fun _ => false)) :=
      constCircuit_hasParamDirectGen _ _ _ (isLogspaceComputableFn_closure.1 1 0) hbw
        (isLogspaceComputableFn_congr (fun n a => by simp)
          (isLogspaceComputableFn_closure.1 2 0))
    exact hasParamDirectCircuitGen_congr_loc (fun m a => (iterAddCircuit_eq_ite m (a 0)).symm)
      (hasParamDirectCircuitGen_ite _ _ _ hcond hzero iterAddCore_hasParamDirectGen)
  · obtain ⟨pcla, hpcla⟩ := claAddCircuit_correct_and_uniform.2.2.1
    refine ⟨Polynomial.C 300 * (Polynomial.X + Polynomial.C 4) ^ 4 + pcla.comp (Polynomial.X + Polynomial.C 2), fun m b => ?_⟩
    let w := b + Nat.log 2 (m + 1) + 2
    have hlog : Nat.log 2 (m + 1) ≤ m := by
      have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero m)).mpr hlt)
    have hw_le : w ≤ m + b + 2 := by dsimp only [w]; omega
    rw [iterAddCircuit_eq_ite]
    split_ifs with hmb
    · rw [constCircuit_size]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_comp]
      have h1 : m + b + 4 ≤ (m + b + 4) ^ 4 := Nat.le_self_pow (by decide) _
      change w ≤ 300 * (m + b + 4) ^ 4 + pcla.eval (m + b + 2)
      omega
    · have hpcla_mono : pcla.eval w ≤ pcla.eval (m + b + 2) := by
        rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
        refine Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw_le d)
      have htree_sz := binaryTreeCombineCircuit_size m (2 * w) (fourToTwoCSACircuit w)
        ((fourToTwoCSACircuit_numInputs w).trans (by ring)) (fourToTwoCSACircuit_numOutputs w) (fun _ => false)
      have h42 := fourToTwoCSACircuit_size w
      have hcla_sz : (claAddCircuit w).size ≤ pcla.eval (m + b + 2) := (hpcla w).trans hpcla_mono
      have hmax : max (fourToTwoCSACircuit w).size 1 ≤ 115 * (m + b + 2) + 2 := by omega
      have htree_le : (iterAddTree m b).size ≤ 2 * (m + b + 4) * (115 * (m + b + 4) + 2) + 4 * (m + b + 4) := by
        dsimp only [iterAddTree]
        have h1 : 2 * m * max (fourToTwoCSACircuit w).size 1 ≤ 2 * (m + b + 4) * (115 * (m + b + 4) + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
        dsimp only [w] at htree_sz h1
        omega
      have hcore_sz : (iterAddCore m b).size =
          (m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + (claAddCircuit w).size + w :=
        iterAddCore_size m b
      have hm_le : m ≤ m + b + 4 := by omega
      have hmb_le : m * b ≤ (m + b + 4) ^ 2 := by
        calc m * b ≤ (m + b + 4) * (m + b + 4) := Nat.mul_le_mul hm_le (by omega)
          _ = (m + b + 4) ^ 2 := by ring
      have h2m_le : m * (2 * w) ≤ 2 * (m + b + 4) ^ 2 := by
        have h1 : 2 * w ≤ 2 * (m + b + 4) := by omega
        calc m * (2 * w) ≤ (m + b + 4) * (2 * (m + b + 4)) := Nat.mul_le_mul hm_le h1
          _ = 2 * (m + b + 4) ^ 2 := by ring
      have hc1 : m + b + 4 ≤ (m + b + 4) ^ 4 := Nat.le_self_pow (by decide) _
      have hc2 : (m + b + 4) ^ 2 ≤ (m + b + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hc0 : 1 ≤ (m + b + 4) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_comp]
      rw [hcore_sz]
      have hpoly_bound : (m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + w ≤ 300 * (m + b + 4) ^ 4 := by
        calc (m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + w
            ≤ (m + b + 4) ^ 2 + 1 + 2 * (m + b + 4) ^ 2 +
              (2 * (m + b + 4) * (115 * (m + b + 4) + 2) + 4 * (m + b + 4)) + (m + b + 4) := by omega
          _ = 233 * (m + b + 4) ^ 2 + 9 * (m + b + 4) + 1 := by ring
          _ ≤ 233 * (m + b + 4) ^ 4 + 9 * (m + b + 4) ^ 4 + (m + b + 4) ^ 4 := by nlinarith
          _ ≤ 300 * (m + b + 4) ^ 4 := by nlinarith
      have hgrp : (m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + (claAddCircuit w).size + w =
          ((m * b + 1 + m * (2 * w)) + (iterAddTree m b).size + w) + (claAddCircuit w).size := by ring
      rw [hgrp]
      exact Nat.add_le_add hpoly_bound hcla_sz
  · obtain ⟨ccla, hccla⟩ := claAddCircuit_correct_and_uniform.2.2.2
    refine ⟨76 + 3 * ccla, fun m b => ?_⟩
    rw [iterAddCircuit_eq_ite]
    split_ifs with hmb
    · rw [constCircuit_circuitDepth]; exact Nat.zero_le _
    · let w := b + Nat.log 2 (m + 1) + 2
      have hlog_pos : 1 ≤ Nat.log 2 (m + b + 2) :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      have hlog_m : Nat.log 2 (m + 1) + 1 ≤ Nat.log 2 (m + b + 2) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have hw_log : Nat.log 2 (w + 2) ≤ Nat.log 2 (m + b + 2) + 2 := by
        have hm1 : Nat.log 2 (m + 1) ≤ m := by
          have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
          exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (Nat.succ_ne_zero m)).mpr hlt)
        have hw4 : w + 2 ≤ 4 * (m + b + 2) := by dsimp only [w]; omega
        have hmul : 4 * (m + b + 2) < 2 ^ (Nat.log 2 (m + b + 2) + 3) := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + b + 2)
          rw [Nat.pow_add (2 : ℕ) (Nat.log 2 (m + b + 2)) 3]
          rw [pow_succ'] at hlt
          omega
        exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (lt_of_le_of_lt hw4 hmul))
      dsimp only [iterAddCore, iterAddSumFinal, iterAddRed, iterAddWithZero]
      refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
      rw [wirePermCircuit_circuitDepth]
      have h1 : (iterAddSumFinal m b).circuitDepth ≤ (iterAddRed m b).circuitDepth + (claAddCircuit w).circuitDepth + 1 := by
        dsimp only [iterAddSumFinal, w]
        exact (composeCircuit_circuitDepth_le (iterAddRed m b) (claAddCircuit _) _).trans (by omega)
      have h2 : (iterAddRed m b).circuitDepth ≤ (iterAddPairSignExt m b).circuitDepth + (iterAddTree m b).circuitDepth + 1 := by
        dsimp only [iterAddRed]
        exact (composeCircuit_circuitDepth_le (iterAddPairSignExt m b) (iterAddTree m b) _).trans (by omega)
      have h3 : (iterAddPairSignExt m b).circuitDepth ≤ 2 := by
        dsimp only [iterAddPairSignExt]
        refine (composeCircuit_circuitDepth_le _ _ _).trans ?_
        rw [wirePermCircuit_circuitDepth]
        have h4 : (iterAddWithZero m b).circuitDepth ≤ 1 := by
          dsimp only [iterAddWithZero]
          have h4' := shareParCircuit_circuitDepth (wirePermCircuit (m * b) (m * b) id) (constCircuit (m * b) 1 fun _ => false)
            (by rw [wirePermCircuit_numInputs, constCircuit_numInputs])
          rw [wirePermCircuit_circuitDepth, constCircuit_circuitDepth] at h4'
          omega
        omega
      have htree_d := binaryTreeCombineCircuit_circuitDepth m (2 * w) (fourToTwoCSACircuit w)
        ((fourToTwoCSACircuit_numInputs w).trans (by ring)) (fourToTwoCSACircuit_numOutputs w) (fun _ => false)
      have h42_d := fourToTwoCSACircuit_circuitDepth w
      have hcla_d := hccla w
      have htree_le : (iterAddTree m b).circuitDepth ≤ 35 * (Nat.log 2 (m + b + 2) + 1) + 1 := by
        dsimp only [iterAddTree]
        have hm1 : (Nat.log 2 (m + 1) + 1) * ((fourToTwoCSACircuit w).circuitDepth + 1) ≤
            (Nat.log 2 (m + b + 2) + 1) * 35 := Nat.mul_le_mul hlog_m (by omega)
        dsimp only [w] at htree_d hm1
        omega
      have hcla_le : (claAddCircuit w).circuitDepth ≤ ccla * (Nat.log 2 (m + b + 2) + 2) :=
        hcla_d.trans (Nat.mul_le_mul_left _ hw_log)
      have : (iterAddSumFinal m b).circuitDepth + 1 ≤ (76 + 3 * ccla) * Nat.log 2 (m + b + 2) := by
        calc (iterAddSumFinal m b).circuitDepth + 1
            ≤ (iterAddRed m b).circuitDepth + 1 + (claAddCircuit w).circuitDepth + 1 := by omega
          _ ≤ ((iterAddPairSignExt m b).circuitDepth + 1 + (iterAddTree m b).circuitDepth) + 1 + (claAddCircuit w).circuitDepth + 1 := by omega
          _ ≤ 2 + 1 + (35 * (Nat.log 2 (m + b + 2) + 1) + 1) + 1 + ccla * (Nat.log 2 (m + b + 2) + 2) + 1 := by omega
          _ = 35 * Nat.log 2 (m + b + 2) + 41 + ccla * Nat.log 2 (m + b + 2) + 2 * ccla := by ring
          _ ≤ 35 * Nat.log 2 (m + b + 2) + 41 * Nat.log 2 (m + b + 2) + ccla * Nat.log 2 (m + b + 2) + 2 * ccla * Nat.log 2 (m + b + 2) := by
            nlinarith
          _ = (76 + 3 * ccla) * Nat.log 2 (m + b + 2) := by ring
      exact this

lemma bitsToNat_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) (v₁ : Fin n₁ → Bool) (v₂ : Fin n₂ → Bool)
    (hv : ∀ k (h₁ : k < n₁) (h₂ : k < n₂), v₁ ⟨k, h₁⟩ = v₂ ⟨k, h₂⟩) :
    bitsToNat v₁ = bitsToNat v₂ := by
  subst hn
  congr 1
  funext i
  exact hv i.1 i.2 i.2

lemma bitsToNat_trunc {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (v : Fin w₂ → Bool) :
    bitsToNat (fun i : Fin w₁ => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hw⟩) = bitsToNat v % 2 ^ w₁ := by
  rw [bitsToNat, bitsToNat, sum_fin_eq_range, sum_fin_eq_range]
  have hsub : (∑ k ∈ Finset.range w₂, if hk : k < w₂ then if v ⟨k, hk⟩ then 2 ^ k else 0 else 0) =
      (∑ k ∈ Finset.range w₁, if hk : k < w₁ then if v ⟨k, Nat.lt_of_lt_of_le hk hw⟩ then 2 ^ k else 0 else 0) +
      ∑ k ∈ Finset.Ico w₁ w₂, if hk : k < w₂ then if v ⟨k, hk⟩ then 2 ^ k else 0 else 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ hw]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [dif_pos (Nat.lt_of_lt_of_le hk hw), dif_pos hk]
  have hdvd : 2 ^ w₁ ∣ ∑ k ∈ Finset.Ico w₁ w₂, if hk : k < w₂ then if v ⟨k, hk⟩ then 2 ^ k else 0 else 0 := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    split_ifs
    · exact Nat.pow_dvd_pow 2 hk.1
    · exact dvd_zero _
    · exact dvd_zero _
  have hlt : (∑ k ∈ Finset.range w₁, if hk : k < w₁ then if v ⟨k, Nat.lt_of_lt_of_le hk hw⟩ then 2 ^ k else 0 else 0) < 2 ^ w₁ := by
    have := bitsToNat_lt_two_pow (fun i : Fin w₁ => v ⟨i.1, Nat.lt_of_lt_of_le i.2 hw⟩)
    simpa [bitsToNat, sum_fin_eq_range] using this
  rw [hsub, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

lemma muxCircuit_size (b : ℕ) : (muxCircuit b).size ≤ 12 * b + 12 := by
  dsimp only [muxCircuit]
  simp only [composeCircuit_size, shareParCircuit_size, wirePermCircuit_size,
    bitwiseNotCircuit_size, bitwiseOpCircuit_size]
  omega

lemma muxCircuit_hasParamDirectGen {k : ℕ} (w : ℕ → (Fin k → ℕ) → ℕ)
    (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => muxCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hw1 := isLogspaceComputableFn_weakenLast hw
  have h2w := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hw
  have h2w1 := isLogspaceComputableFn_weakenLast h2w
  have h12w := cl.2.2.2.1 k _ _ (cl.1 k 1) h2w
  have h12w1 := isLogspaceComputableFn_weakenLast h12w
  have hidx : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  have hwp0 : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (1 + 2 * w n p) 1 (fun _ => ⟨0, by omega⟩)) :=
    wirePermCircuit_hasParamDirectGen _ _ _ h12w (cl.1 k 1)
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl) (cl.1 (k + 1) 0))
  have hnot1 : HasParamDirectCircuitGen k (fun _ _ => bitwiseNotCircuit 1) :=
    bitwiseNotCircuit_hasParamDirectGen _ (cl.1 k 1)
  let selNot : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (wirePermCircuit (1 + 2 * w n p) 1 (fun _ => ⟨0, by omega⟩)) (bitwiseNotCircuit 1)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩)
  have hsel : HasParamDirectCircuitGen k selNot :=
    composeCircuit_inr_id_hasParamDirectGen _ _ hwp0 hnot1 (fun n p i => by
      rw [wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1))
  have hand := bitwiseOpCircuit_hasParamDirectGen w true hw
  have handA : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (selNot n p) (bitwiseOpCircuit (w n p) true) (fun i =>
        if hi : i.1 < w n p then Sum.inl ⟨0, by dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩
        else Sum.inl ⟨1 + (i.1 - w n p), by
          have hi2 : i.1 < 2 * w n p := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs (w n p) true)
          dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩)) := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hsel hand ?_ ?_
    · exact isLogspaceComputableFn_congr (fun n a => by
        dsimp only
        by_cases hlt : a (Fin.last k) < 2 * w n (fun i => a i.castSucc)
        · have hlt' : a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
          rw [dif_pos hlt']; split_ifs <;> rfl
        · have hlt' : ¬ a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
          rw [dif_neg hlt']) (cl.1 (k + 1) 0)
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (isLogspaceComputableFn_ifLt _ _ _ _ hidx h2w1
          (isLogspaceComputableFn_ifLt _ _ _ _ hidx hw1 (cl.1 (k + 1) 0)
            (cl.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 1) (cl.2.2.2.2.1 (k + 1) _ _ hidx hw1)))
          (cl.1 (k + 1) 0))
      dsimp only
      by_cases hlt : a (Fin.last k) < 2 * w n (fun i => a i.castSucc)
      · have hlt' : a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_pos hlt', if_pos hlt]
        by_cases h1 : a (Fin.last k) < w n (fun i => a i.castSucc)
        · rw [dif_pos h1, if_pos h1]
        · rw [dif_neg h1, if_neg h1]
      · have hlt' : ¬ a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_neg hlt', if_neg hlt]
  have handC : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (selNot n p) (bitwiseOpCircuit (w n p) true) (fun i =>
        if hi : i.1 < w n p then Sum.inr ⟨0, by dsimp only [selNot]; rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]; exact Nat.zero_lt_one⟩
        else Sum.inl ⟨1 + w n p + (i.1 - w n p), by
          have hi2 : i.1 < 2 * w n p := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs (w n p) true)
          dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩)) := by
    refine composeCircuit_preserve_paramDirectGen _ _ _ hsel hand ?_ ?_
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (isLogspaceComputableFn_ifLt _ _ _ _ hidx h2w1
          (isLogspaceComputableFn_ifLt _ _ _ _ hidx hw1 (cl.1 (k + 1) 1) (cl.1 (k + 1) 0))
          (cl.1 (k + 1) 0))
      dsimp only
      by_cases hlt : a (Fin.last k) < 2 * w n (fun i => a i.castSucc)
      · have hlt' : a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_pos hlt', if_pos hlt]; split_ifs <;> rfl
      · have hlt' : ¬ a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_neg hlt', if_neg hlt]
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (isLogspaceComputableFn_ifLt _ _ _ _ hidx h2w1
          (isLogspaceComputableFn_ifLt _ _ _ _ hidx hw1 (cl.1 (k + 1) 0)
            (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 1) hw1)
              (cl.2.2.2.2.1 (k + 1) _ _ hidx hw1)))
          (cl.1 (k + 1) 0))
      dsimp only
      by_cases hlt : a (Fin.last k) < 2 * w n (fun i => a i.castSucc)
      · have hlt' : a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_pos hlt', if_pos hlt]
        by_cases h1 : a (Fin.last k) < w n (fun i => a i.castSucc)
        · rw [dif_pos h1, if_pos h1]
        · rw [dif_neg h1, if_neg h1]
      · have hlt' : ¬ a (Fin.last k) < (bitwiseOpCircuit (w n (fun i => a i.castSucc)) true).numInputs := by
            simpa [bitwiseOpCircuit_numInputs] using hlt
        rw [dif_neg hlt', if_neg hlt]
  have hboth := shareParCircuit_preserve_paramDirectGen _ _
    (fun n p => (composeCircuit_numInputs _ (bitwiseOpCircuit (w n p) true) _).trans
      (composeCircuit_numInputs _ (bitwiseOpCircuit (w n p) true) _).symm) handA handC
  have hor := bitwiseOpCircuit_hasParamDirectGen w false hw
  exact composeCircuit_inr_id_hasParamDirectGen _ _ hboth hor (fun n p i => by
    have hi : i.1 < w n p + w n p := Nat.lt_of_lt_of_eq i.2 (by rw [bitwiseOpCircuit_numInputs, two_mul])
    rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
    exact hi)

lemma negTwosCircuit_size :
    ∃ p : Polynomial ℕ, ∀ b, (negTwosCircuit b).size ≤ p.eval b := by
  obtain ⟨p_cla, hp_cla⟩ := claAddCircuit_correct_and_uniform.2.2.1
  refine ⟨p_cla + Polynomial.C 5 * Polynomial.X, fun b => ?_⟩
  dsimp only [negTwosCircuit]
  rw [composeCircuit_size, composeCircuit_size, composeCircuit_size, parCircuit_size,
    bitwiseNotCircuit_size, constCircuit_size, wirePermCircuit_size, wirePermCircuit_size]
  have hc := hp_cla b
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

lemma absTwosCircuit_size :
    ∃ p : Polynomial ℕ, ∀ b, (absTwosCircuit b).size ≤ p.eval b := by
  obtain ⟨p_neg, hp_neg⟩ := negTwosCircuit_size
  refine ⟨p_neg + Polynomial.C 12 * Polynomial.X + Polynomial.C 12, fun b => ?_⟩
  by_cases hb : b = 0
  · subst hb; dsimp only [absTwosCircuit]; rw [dif_pos rfl, constCircuit_size]; simp
  · dsimp only [absTwosCircuit]; rw [dif_neg hb, composeCircuit_size]
    have hn := hp_neg b
    have hm := muxCircuit_size b
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

lemma muxCircuit_circuitDepth (b : ℕ) : (muxCircuit b).circuitDepth ≤ 6 := by
  let selNot := composeCircuit (wirePermCircuit (1 + 2 * b) 1 fun _ => ⟨0, by omega⟩) (bitwiseNotCircuit 1)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩)
  let andA := composeCircuit selNot (bitwiseOpCircuit b true) fun i =>
    if hi : i.1 < b then Sum.inl ⟨0, by dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩
    else Sum.inl ⟨1 + (i.1 - b), by
      have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
      dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩
  let andC := composeCircuit selNot (bitwiseOpCircuit b true) fun i =>
    if hi : i.1 < b then Sum.inr ⟨0, by dsimp only [selNot]; rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]; exact Nat.zero_lt_one⟩
    else Sum.inl ⟨1 + b + (i.1 - b), by
      have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true)
      dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]; omega⟩
  let both := shareParCircuit andA andC
    ((composeCircuit_numInputs _ _ _).trans (composeCircuit_numInputs _ _ _).symm)
  have heq : muxCircuit b = composeCircuit both (bitwiseOpCircuit b false)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 (by rw [bitwiseOpCircuit_numInputs, two_mul])
        dsimp only [both, andA, andC]
        rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact hi⟩) := rfl
  have hs : selNot.circuitDepth ≤ 2 := by
    dsimp only [selNot]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    have hnot := bitwiseNotCircuit_circuitDepth 1
    omega
  have hA : andA.circuitDepth ≤ 4 := by
    dsimp only [andA]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    have h2 := bitwiseOpCircuit_circuitDepth b true
    omega
  have hC : andC.circuitDepth ≤ 4 := by
    dsimp only [andC]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    have h2 := bitwiseOpCircuit_circuitDepth b true
    omega
  have hboth : both.circuitDepth ≤ 4 := by
    dsimp only [both]
    exact (shareParCircuit_circuitDepth _ _ _).trans (max_le hA hC)
  rw [heq]
  refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  have h2 := bitwiseOpCircuit_circuitDepth b false
  omega

lemma muxCircuit_eval (b : ℕ) (x : Fin (1 + 2 * b) → Bool) (o : Fin b) :
    (muxCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (muxCircuit_numOutputs b).symm⟩ =
      if x ⟨0, by omega⟩ then x ⟨1 + o.1, by omega⟩ else x ⟨1 + b + o.1, by omega⟩ := by
  let selNot := composeCircuit (wirePermCircuit (1 + 2 * b) 1 fun _ => ⟨0, by omega⟩) (bitwiseNotCircuit 1)
    (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩)
  have hsel_in : selNot.numInputs = 1 + 2 * b := by dsimp only [selNot]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
  have hsel_out : selNot.numOutputs = 1 := by dsimp only [selNot]; rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]
  have hsel_ev : ∀ (y : Fin selNot.numInputs → Bool),
      selNot.eval y ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hsel_out.symm⟩ =
        !(y ⟨0, Nat.lt_of_lt_of_eq (by omega) hsel_in.symm⟩) := by
    intro y
    let wp := wirePermCircuit (1 + 2 * b) 1 fun _ => ⟨0, by omega⟩
    let wire : Fin (bitwiseNotCircuit 1).numInputs → Fin wp.numInputs ⊕ Fin wp.numOutputs :=
      fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩
    let xwp : Fin wp.numInputs → Bool :=
      fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((wirePermCircuit_numInputs _ _ _).trans hsel_in.symm)⟩
    let ob : Fin (bitwiseNotCircuit 1).numOutputs := ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (bitwiseNotCircuit_numOutputs 1).symm⟩
    have hev : selNot.eval y ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hsel_out.symm⟩ =
        (composeCircuit wp (bitwiseNotCircuit 1) wire).eval xwp ob := rfl
    refine hev.trans ((composeCircuit_eval wp (bitwiseNotCircuit 1) wire xwp ob).trans ?_)
    rw [bitwiseNotCircuit_eval]; dsimp only [wire, wp, xwp, ob]; rw [wirePermCircuit_eval]
  let andA := composeCircuit selNot (bitwiseOpCircuit b true) fun i =>
    if hi : i.1 < b then Sum.inl ⟨0, by rw [hsel_in]; omega⟩
    else Sum.inl ⟨1 + (i.1 - b), by have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true); rw [hsel_in]; omega⟩
  have hA_in : andA.numInputs = 1 + 2 * b := by dsimp only [andA]; rw [composeCircuit_numInputs, hsel_in]
  have hA_out : andA.numOutputs = b := by dsimp only [andA]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
  have hA_ev : ∀ (y : Fin andA.numInputs → Bool) (k : Fin b),
      andA.eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hA_out.symm⟩ =
        (y ⟨0, Nat.lt_of_lt_of_eq (by omega) hA_in.symm⟩ &&
         y ⟨1 + k.1, Nat.lt_of_lt_of_eq (by omega) hA_in.symm⟩) := by
    intro y k
    let wire : Fin (bitwiseOpCircuit b true).numInputs → Fin selNot.numInputs ⊕ Fin selNot.numOutputs := fun i =>
      if hi : i.1 < b then Sum.inl ⟨0, by rw [hsel_in]; omega⟩
      else Sum.inl ⟨1 + (i.1 - b), by have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true); rw [hsel_in]; omega⟩
    let xs : Fin selNot.numInputs → Bool := fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (hsel_in.trans hA_in.symm)⟩
    let ob : Fin (bitwiseOpCircuit b true).numOutputs := ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b true).symm⟩
    have hev : andA.eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hA_out.symm⟩ =
        (composeCircuit selNot (bitwiseOpCircuit b true) wire).eval xs ob := rfl
    refine hev.trans ((composeCircuit_eval selNot (bitwiseOpCircuit b true) wire xs ob).trans ?_)
    rw [bitwiseOpCircuit_eval, if_pos rfl]; dsimp only [wire, xs, ob]
    have hk1 : k.1 < b := k.isLt
    have hk2 : ¬ (b + k.1 < b) := by omega
    have hsub : b + k.1 - b = k.1 := by omega
    simp only [hk1, ↓reduceDIte, hk2, hsub]
  let andC := composeCircuit selNot (bitwiseOpCircuit b true) fun i =>
    if hi : i.1 < b then Sum.inr ⟨0, by rw [hsel_out]; exact Nat.zero_lt_one⟩
    else Sum.inl ⟨1 + b + (i.1 - b), by have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true); rw [hsel_in]; omega⟩
  have hC_in : andC.numInputs = 1 + 2 * b := by dsimp only [andC]; rw [composeCircuit_numInputs, hsel_in]
  have hC_out : andC.numOutputs = b := by dsimp only [andC]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
  have hC_ev : ∀ (y : Fin andC.numInputs → Bool) (k : Fin b),
      andC.eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hC_out.symm⟩ =
        (!(y ⟨0, Nat.lt_of_lt_of_eq (by omega) hC_in.symm⟩) &&
         y ⟨1 + b + k.1, Nat.lt_of_lt_of_eq (by omega) hC_in.symm⟩) := by
    intro y k
    let wire : Fin (bitwiseOpCircuit b true).numInputs → Fin selNot.numInputs ⊕ Fin selNot.numOutputs := fun i =>
      if hi : i.1 < b then Sum.inr ⟨0, by rw [hsel_out]; exact Nat.zero_lt_one⟩
      else Sum.inl ⟨1 + b + (i.1 - b), by have hi2 : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs b true); rw [hsel_in]; omega⟩
    let xs : Fin selNot.numInputs → Bool := fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (hsel_in.trans hC_in.symm)⟩
    let ob : Fin (bitwiseOpCircuit b true).numOutputs := ⟨k.1, Nat.lt_of_lt_of_eq k.isLt (bitwiseOpCircuit_numOutputs b true).symm⟩
    have hev : andC.eval y ⟨k.1, Nat.lt_of_lt_of_eq k.isLt hC_out.symm⟩ =
        (composeCircuit selNot (bitwiseOpCircuit b true) wire).eval xs ob := rfl
    refine hev.trans ((composeCircuit_eval selNot (bitwiseOpCircuit b true) wire xs ob).trans ?_)
    rw [bitwiseOpCircuit_eval, if_pos rfl]; dsimp only [wire, xs, ob]
    have hk1 : k.1 < b := k.isLt
    have hk2 : ¬ (b + k.1 < b) := by omega
    have hsub : b + k.1 - b = k.1 := by omega
    simp only [hk1, ↓reduceDIte, hk2, hsub]
    have hsel_eq := hsel_ev xs
    dsimp only [xs] at hsel_eq
    have hs0 : selNot.eval xs ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hsel_out.symm⟩ = !(y ⟨0, Nat.lt_of_lt_of_eq (by omega) hC_in.symm⟩) := hsel_eq
    rw [hs0]
  let both := shareParCircuit andA andC (hA_in.trans hC_in.symm)
  let wire : Fin (bitwiseOpCircuit b false).numInputs → Fin both.numInputs ⊕ Fin both.numOutputs :=
    fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + b := Nat.lt_of_lt_of_eq i.2 ((bitwiseOpCircuit_numInputs b false).trans (two_mul b))
      dsimp only [both]; rw [shareParCircuit_numOutputs, hA_out, hC_out]; exact hi⟩
  let xboth : Fin both.numInputs → Bool :=
    fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((shareParCircuit_numInputs _ _ _).trans hA_in)⟩
  let ob : Fin (bitwiseOpCircuit b false).numOutputs :=
    ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (bitwiseOpCircuit_numOutputs b false).symm⟩
  have hev : (muxCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (muxCircuit_numOutputs b).symm⟩ =
      (composeCircuit both (bitwiseOpCircuit b false) wire).eval xboth ob := rfl
  refine hev.trans ((composeCircuit_eval both (bitwiseOpCircuit b false) wire xboth ob).trans ?_)
  rw [bitwiseOpCircuit_eval, if_neg Bool.false_ne_true]
  dsimp only [wire, ob, both]
  have hlt1 : o.1 < andA.numOutputs := Nat.lt_of_lt_of_eq o.isLt hA_out.symm
  have hlt2 : ¬ (b + o.1 < andA.numOutputs) := by have := hA_out; omega
  rw [shareParCircuit_eval, dif_pos hlt1]
  rw [shareParCircuit_eval, dif_neg hlt2]
  have hL : andA.eval xboth ⟨o.1, hlt1⟩ = (x ⟨0, by omega⟩ && x ⟨1 + o.1, by omega⟩) := by
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hA_in⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hA_out.symm⟩ rfl).trans ?_
    rw [hA_ev]
  have hR : andC.eval (fun i => xboth ⟨i.1, Nat.lt_of_lt_of_eq i.2 (hA_in.trans hC_in.symm).symm⟩)
      ⟨b + o.1 - andA.numOutputs, by have := hA_out; have := hC_out; omega⟩ =
      (!(x ⟨0, by omega⟩) && x ⟨1 + b + o.1, by omega⟩) := by
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hC_in⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hC_out.symm⟩
      (by dsimp only; have := hA_out; omega)).trans ?_
    rw [hC_ev]
  rw [hL, hR]
  cases x ⟨0, by omega⟩ <;> simp

private lemma sum_two_pow_fin (b : ℕ) : (∑ i : Fin b, 2 ^ i.1) = 2 ^ b - 1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, pow_succ]
    have hp : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma bitsToNat_not (b : ℕ) (x : Fin b → Bool) :
    bitsToNat (fun i => !(x i)) + bitsToNat x = 2 ^ b - 1 := by
  unfold bitsToNat
  rw [← Finset.sum_add_distrib]
  have hpt : (∑ i : Fin b, ((if !(x i) then 2 ^ i.1 else 0) + (if x i then 2 ^ i.1 else 0))) =
      ∑ i : Fin b, 2 ^ i.1 := Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  rw [hpt, sum_two_pow_fin]

lemma bitsToInt_msb_false {b : ℕ} (hb : 0 < b) (v : Fin b → Bool)
    (hv : v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ = false) :
    bitsToInt v = (bitsToNat v : ℤ) := by
  dsimp only [bitsToInt]
  rw [dif_neg (Nat.ne_of_gt hb), hv]
  simp [bitsToNat]

lemma bitsToInt_msb_true {b : ℕ} (hb : 0 < b) (v : Fin b → Bool)
    (hv : v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ = true) :
    bitsToInt v = (bitsToNat v : ℤ) - (2 ^ b : ℤ) := by
  dsimp only [bitsToInt]
  rw [dif_neg (Nat.ne_of_gt hb), hv]
  simp [bitsToNat]

lemma negTwosCircuit_circuitDepth :
    ∃ c : ℕ, ∀ b, (negTwosCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2) := by
  obtain ⟨ccla, hccla⟩ := claAddCircuit_correct_and_uniform.2.2.2
  refine ⟨ccla + 4, fun b => ?_⟩
  let prep := parCircuit (bitwiseNotCircuit b) (constCircuit 0 b fun i => decide (i.1 = 0))
  let add := composeCircuit prep (claAddCircuit b) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)
    dsimp only [prep]; rw [parCircuit_numOutputs, bitwiseNotCircuit_numOutputs, constCircuit_numOutputs]; omega⟩)
  let dropIn := composeCircuit (wirePermCircuit b (b + 0) fun i => ⟨i.1, by have := i.isLt; omega⟩) add
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b + 0 := Nat.lt_of_lt_of_eq i.2 (by dsimp only [add, prep]; rw [composeCircuit_numInputs, parCircuit_numInputs, bitwiseNotCircuit_numInputs, constCircuit_numInputs])
      rw [wirePermCircuit_numOutputs]; exact hi⟩)
  have heq : negTwosCircuit b = composeCircuit dropIn (wirePermCircuit (b + 1) b fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < b + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [dropIn, add]; rw [composeCircuit_numOutputs, composeCircuit_numOutputs, claAddCircuit_numOutputs]; exact hi⟩) := rfl
  have hprep : prep.circuitDepth ≤ 1 := by
    dsimp only [prep]
    have h1 := parCircuit_circuitDepth (bitwiseNotCircuit b) (constCircuit 0 b fun i => decide (i.1 = 0))
    have h2 := bitwiseNotCircuit_circuitDepth b
    have h3 := constCircuit_circuitDepth 0 b fun i => decide (i.1 = 0)
    omega
  have hadd : add.circuitDepth ≤ 2 + (claAddCircuit b).circuitDepth := by
    dsimp only [add]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    omega
  have hdrop : dropIn.circuitDepth ≤ 3 + (claAddCircuit b).circuitDepth := by
    dsimp only [dropIn]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    omega
  have hneg : (negTwosCircuit b).circuitDepth ≤ 4 + (claAddCircuit b).circuitDepth := by
    rw [heq]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    omega
  have hcla := hccla b
  have hlog1 : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
  nlinarith

lemma negTwosCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => negTwosCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hw1 := isLogspaceComputableFn_weakenLast hw
  have hw0 := cl.2.2.2.1 k _ _ hw (cl.1 k 0)
  have hw01 := isLogspaceComputableFn_weakenLast hw0
  have hw1p := cl.2.2.2.1 k _ _ hw (cl.1 k 1)
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  let prep : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    parCircuit (bitwiseNotCircuit (w n p)) (constCircuit 0 (w n p) fun i => decide (i.1 = 0))
  have hconst : HasParamDirectCircuitGen k (fun n p => constCircuit 0 (w n p) fun i => decide (i.1 = 0)) :=
    constCircuit_hasParamDirectGen _ _ _ (cl.1 k 0) hw
      (isLogspaceComputableFn_congr (fun n a => by
        dsimp only
        by_cases hlt : a (Fin.last k) < w n fun i => a i.castSucc
        · rw [dif_pos hlt, if_pos hlt]; by_cases h0 : a (Fin.last k) = 0 <;> simp [h0]
        · rw [dif_neg hlt, if_neg hlt])
        (ifLtI_loc hlast hw1
          (ifEqI_loc hlast (cl.1 (k + 1) 0) (cl.1 (k + 1) 1) (cl.1 (k + 1) 0))
          (cl.1 (k + 1) 0)))
  have hprep : HasParamDirectCircuitGen k prep :=
    parCircuit_preserve_paramDirectGen _ _ (bitwiseNotCircuit_hasParamDirectGen w hw) hconst
  let add : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (prep n p) (claAddCircuit (w n p)) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * w n p := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs (w n p))
      dsimp only [prep]; rw [parCircuit_numOutputs, bitwiseNotCircuit_numOutputs, constCircuit_numOutputs]; omega⟩)
  have hadd : HasParamDirectCircuitGen k add :=
    composeCircuit_inr_id_loc _ _ hprep (claAddCircuit_hasParamDirectGen_param w hw) (fun n p i => by
      have hi : i.1 < 2 * w n p := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs (w n p))
      dsimp only [prep]; rw [parCircuit_numOutputs, bitwiseNotCircuit_numOutputs, constCircuit_numOutputs]; omega)
  let dropIn : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (wirePermCircuit (w n p) (w n p + 0) fun i => ⟨i.1, by have := i.isLt; omega⟩) (add n p)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < w n p + 0 := Nat.lt_of_lt_of_eq i.2 (by
          dsimp only [add, prep]; rw [composeCircuit_numInputs, parCircuit_numInputs, bitwiseNotCircuit_numInputs, constCircuit_numInputs])
        rw [wirePermCircuit_numOutputs]; exact hi⟩)
  have hwp1 : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (w n p) (w n p + 0) fun i => ⟨i.1, by have := i.isLt; omega⟩) :=
    wirePermCircuit_hasParamDirectGen w _ _ hw hw0
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
        (ifLtI_loc hlast hw01 hlast (cl.1 (k + 1) 0)))
  have hdrop : HasParamDirectCircuitGen k dropIn :=
    composeCircuit_inr_id_loc _ _ hwp1 hadd (fun n p i => by
      have hi : i.1 < w n p + 0 := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [add, prep]; rw [composeCircuit_numInputs, parCircuit_numInputs, bitwiseNotCircuit_numInputs, constCircuit_numInputs])
      rw [wirePermCircuit_numOutputs]; exact hi)
  have hwp2 : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (w n p + 1) (w n p) fun i => ⟨i.1, by have := i.isLt; omega⟩) :=
    wirePermCircuit_hasParamDirectGen (fun n p => w n p + 1) w _ hw1p hw
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
        (ifLtI_loc hlast hw1 hlast (cl.1 (k + 1) 0)))
  exact composeCircuit_inr_id_loc _ _ hdrop hwp2 (fun n p i => by
    have hi : i.1 < w n p + 1 := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
    dsimp only [dropIn, add]; rw [composeCircuit_numOutputs, composeCircuit_numOutputs, claAddCircuit_numOutputs]; exact hi)

lemma negTwosCircuit_eval_zmod (b : ℕ) (hb : 1 ≤ b) (x : Fin b → Bool) :
    (bitsToNat (fun o : Fin b => (negTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩) : ZMod (2 ^ b)) =
      -(bitsToInt x : ZMod (2 ^ b)) := by
  let prep := parCircuit (bitwiseNotCircuit b) (constCircuit 0 b fun i => decide (i.1 = 0))
  have hprep_in : prep.numInputs = b + 0 := by dsimp only [prep]; rw [parCircuit_numInputs, bitwiseNotCircuit_numInputs, constCircuit_numInputs]
  have hprep_out : prep.numOutputs = 2 * b := by dsimp only [prep]; rw [parCircuit_numOutputs, bitwiseNotCircuit_numOutputs, constCircuit_numOutputs]; omega
  let add := composeCircuit prep (claAddCircuit b) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)
    rw [hprep_out]; exact hi⟩)
  have hadd_in : add.numInputs = b + 0 := by dsimp only [add]; rw [composeCircuit_numInputs, hprep_in]
  have hadd_out : add.numOutputs = b + 1 := by dsimp only [add]; rw [composeCircuit_numOutputs, claAddCircuit_numOutputs]
  let dropIn := composeCircuit (wirePermCircuit b (b + 0) fun i => ⟨i.1, by have := i.isLt; omega⟩) add
    (fun i => Sum.inr ⟨i.1, by have hi : i.1 < b + 0 := Nat.lt_of_lt_of_eq i.2 hadd_in; rw [wirePermCircuit_numOutputs]; exact hi⟩)
  have hdrop_in : dropIn.numInputs = b := by dsimp only [dropIn]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
  have hdrop_out : dropIn.numOutputs = b + 1 := by dsimp only [dropIn]; rw [composeCircuit_numOutputs, hadd_out]
  let claIn : Fin (2 * b) → Bool := fun i =>
    if hi : i.1 < b then !(x ⟨i.1, hi⟩) else decide (i.1 - b = 0)
  have hprep_ev : ∀ j : Fin (2 * b),
      prep.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hprep_in⟩)
        ⟨j.1, Nat.lt_of_lt_of_eq j.isLt hprep_out.symm⟩ = claIn j := by
    intro j
    dsimp only [prep]
    rw [parCircuit_eval]
    by_cases hj : j.1 < b
    · have hj' : j.1 < (bitwiseNotCircuit b).numOutputs := by rw [bitwiseNotCircuit_numOutputs]; exact hj
      rw [dif_pos hj']
      refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs b)⟩)
        (fun _ _ _ => rfl) _ ⟨j.1, Nat.lt_of_lt_of_eq hj (bitwiseNotCircuit_numOutputs b).symm⟩ rfl).trans ?_
      rw [bitwiseNotCircuit_eval]; dsimp only [claIn]; rw [dif_pos hj]
    · have hj' : ¬ j.1 < (bitwiseNotCircuit b).numOutputs := by rw [bitwiseNotCircuit_numOutputs]; exact hj
      rw [dif_neg hj']
      refine (constCircuit_eval 0 b (fun i => decide (i.1 = 0)) _ _).trans ?_
      dsimp only [claIn]; rw [dif_neg hj]
      exact congrArg (fun m => decide (j.1 - m = 0)) (bitwiseNotCircuit_numOutputs b)
  let out : Fin b → Bool := fun o =>
    (negTwosCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩
  have hout_eq : ∀ o : Fin b,
      out o = (claAddCircuit b).eval (fun i => claIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt o.isLt) (claAddCircuit_numOutputs b).symm⟩ := by
    intro o
    let wp2 := wirePermCircuit (b + 1) b fun i => ⟨i.1, by have := i.isLt; omega⟩
    let wire2 : Fin wp2.numInputs → Fin dropIn.numInputs ⊕ Fin dropIn.numOutputs :=
      fun i => Sum.inr ⟨i.1, by rw [hdrop_out]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩
    let xd : Fin dropIn.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hdrop_in⟩
    let ob2 : Fin wp2.numOutputs := ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (wirePermCircuit_numOutputs _ _ _).symm⟩
    have h1 : out o = (composeCircuit dropIn wp2 wire2).eval xd ob2 := rfl
    refine h1.trans ((composeCircuit_eval dropIn wp2 wire2 xd ob2).trans ?_)
    dsimp only [wire2, wp2, ob2]
    rw [wirePermCircuit_eval]
    let wp1 := wirePermCircuit b (b + 0) fun i => ⟨i.1, by have := i.isLt; omega⟩
    let wire1 : Fin add.numInputs → Fin wp1.numInputs ⊕ Fin wp1.numOutputs :=
      fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 hadd_in⟩
    let xw1 : Fin wp1.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩
    let oa1 : Fin add.numOutputs := ⟨o.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt o.isLt) hadd_out.symm⟩
    have h2 : dropIn.eval xd ⟨o.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt o.isLt) hdrop_out.symm⟩ =
        (composeCircuit wp1 add wire1).eval xw1 oa1 := rfl
    refine h2.trans ((composeCircuit_eval wp1 add wire1 xw1 oa1).trans ?_)
    have heqAdd : add.eval (fun i => match wire1 i with
          | Sum.inl j => xw1 j
          | Sum.inr o' => wp1.eval xw1 o') oa1 =
        add.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hadd_in⟩) oa1 := by
      refine arithmeticCircuit_eval_congr rfl _ _ (fun i _ _ => ?_) _ _ rfl
      dsimp only [wire1, wp1, xw1]; rw [wirePermCircuit_eval]
    refine heqAdd.trans ?_
    dsimp only [add]
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
    exact hprep_ev ⟨i, Nat.lt_of_lt_of_eq hi (claAddCircuit_numInputs b)⟩
  have hcla := claAddCircuit_correct_and_uniform.1 b claIn
  have hbits_out : (fun i : Fin b => (claAddCircuit b).eval (fun j => claIn ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (claAddCircuit_numInputs b)⟩)
      ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt i.isLt) (claAddCircuit_numOutputs b).symm⟩) = out := by
    funext i; exact (hout_eq i).symm
  have ha_eq : (fun i : Fin b => claIn ⟨i.1, by omega⟩) = fun i : Fin b => !(x i) := by
    funext i; dsimp only [claIn]; rw [dif_pos i.isLt]
  have hy_eq : (fun i : Fin b => claIn ⟨b + i.1, by omega⟩) = fun i : Fin b => decide (i.1 = 0) := by
    funext i; dsimp only [claIn]; rw [dif_neg (by omega)]; simp
  dsimp only at hcla
  rw [hbits_out, ha_eq, hy_eq] at hcla
  have hone : bitsToNat (fun i : Fin b => decide (i.1 = 0)) = 1 := by
    unfold bitsToNat
    rw [Finset.sum_eq_single ⟨0, hb⟩]
    · simp
    · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h); simp [hk0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum : bitsToNat out + (if (claAddCircuit b).eval (fun j => claIn ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (claAddCircuit_numInputs b)⟩)
      ⟨b, Nat.lt_of_lt_of_eq (Nat.lt_succ_self b) (claAddCircuit_numOutputs b).symm⟩ = true then 2 ^ b else 0) +
      bitsToNat x = 2 ^ b := by
    have hnot := bitsToNat_not b x
    have hlt := bitsToNat_lt_two_pow x
    omega
  have hz := congrArg (fun n : ℕ => (n : ZMod (2 ^ b))) hsum
  have hw0 : ((2 : ZMod (2 ^ b)) ^ b) = 0 := by
    calc ((2 : ZMod (2 ^ b)) ^ b) = ((2 ^ b : ℕ) : ZMod (2 ^ b)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (2 ^ b)
  push_cast at hz
  have hz0 : (bitsToNat out : ZMod (2 ^ b)) + (bitsToNat x : ZMod (2 ^ b)) = 0 := by
    by_cases hco : (claAddCircuit b).eval (fun j => claIn ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (claAddCircuit_numInputs b)⟩)
        ⟨b, Nat.lt_of_lt_of_eq (Nat.lt_succ_self b) (claAddCircuit_numOutputs b).symm⟩ = true
    · simp [hco, hw0] at hz; exact hz
    · simp [hco, hw0] at hz; exact hz
  have hneg : (bitsToNat out : ZMod (2 ^ b)) = -(bitsToNat x : ZMod (2 ^ b)) := eq_neg_of_add_eq_zero_left hz0
  have hmod := bitsToInt_emod_eq_bitsToNat hb x
  have hzx : ((bitsToInt x : ℤ) : ZMod (2 ^ b)) = (bitsToNat x : ZMod (2 ^ b)) := by
    rw [show (bitsToNat x : ZMod (2 ^ b)) = (((bitsToNat x : ℕ) : ℤ) : ZMod (2 ^ b)) from by push_cast; rfl,
      ZMod.intCast_eq_intCast_iff]
    change bitsToInt x % (2 ^ b : ℤ) = (bitsToNat x : ℤ) % (2 ^ b : ℤ)
    rw [hmod, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow x)]
  rw [hzx]; exact hneg

lemma absTwosCircuit_circuitDepth :
    ∃ c : ℕ, ∀ b, (absTwosCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2) := by
  obtain ⟨cneg, hcneg⟩ := negTwosCircuit_circuitDepth
  refine ⟨cneg + 7, fun b => ?_⟩
  by_cases hb : b = 0
  · subst hb; dsimp only [absTwosCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; simp
  · dsimp only [absTwosCircuit]; rw [dif_neg hb]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    have hn := hcneg b
    have hm := muxCircuit_circuitDepth b
    have hlog : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
    nlinarith

private lemma absTwos_nz_congr {b₁ b₂ : ℕ} (h : b₁ = b₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    composeCircuit (negTwosCircuit b₁) (muxCircuit b₁) (fun i =>
      if i.1 = 0 then Sum.inl ⟨b₁ - 1, by rw [negTwosCircuit_numInputs]; omega⟩
      else if hi : i.1 - 1 < b₁ then Sum.inr ⟨i.1 - 1, by rw [negTwosCircuit_numOutputs]; exact hi⟩
      else Sum.inl ⟨i.1 - 1 - b₁, by
        rw [negTwosCircuit_numInputs]
        have hi2 := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b₁)
        omega⟩) = absTwosCircuit b₂ := by
  subst h; dsimp only [absTwosCircuit]; rw [dif_neg hb₁]

lemma absTwosCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => absTwosCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin k → ℕ) → ℕ := fun n p => if w n p = 0 then 1 else w n p
  have hbFn : IsLogspaceComputableFn k bFn :=
    cl.2.2.2.2.2.2.2.2.2.1 k w w (fun _ _ => 1) hw hw (cl.1 k 1)
  have hbFn_ne : ∀ n p, bFn n p ≠ 0 := fun n p => by dsimp only [bFn]; split_ifs <;> omega
  have hb1 := isLogspaceComputableFn_weakenLast hbFn
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hzero : HasParamDirectCircuitGen k (fun _ _ => constCircuit 0 0 Fin.elim0) :=
    constCircuit_hasParamDirectGen _ _ _ (cl.1 k 0) (cl.1 k 0)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  let wireNZ : (n : ℕ) → (p : Fin k → ℕ) →
      Fin (muxCircuit (bFn n p)).numInputs → Fin (negTwosCircuit (bFn n p)).numInputs ⊕ Fin (negTwosCircuit (bFn n p)).numOutputs :=
    fun n p i =>
      if h0 : i.1 = 0 then Sum.inl ⟨bFn n p - 1, by
        rw [negTwosCircuit_numInputs]; have := hbFn_ne n p; omega⟩
      else if hi : i.1 - 1 < bFn n p then Sum.inr ⟨i.1 - 1, by rw [negTwosCircuit_numOutputs]; exact hi⟩
      else Sum.inl ⟨i.1 - 1 - bFn n p, by
        rw [negTwosCircuit_numInputs]
        have hi2 := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (bFn n p))
        have hne := hbFn_ne n p
        omega⟩
  let nonzeroC : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (negTwosCircuit (bFn n p)) (muxCircuit (bFn n p)) (wireNZ n p)
  have hnz : HasParamDirectCircuitGen k nonzeroC := by
    refine composeCircuit_preserve_paramDirectGen _ _ wireNZ
      (negTwosCircuit_hasParamDirectGen_param bFn hbFn) (muxCircuit_hasParamDirectGen bFn hbFn) ?_ ?_
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc hlast (cl.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 1) (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) hb1))
          (ifEqI_loc hlast (cl.1 (k + 1) 0) (cl.1 (k + 1) 0)
            (ifLtI_loc (cl.2.2.2.2.1 (k + 1) _ _ hlast (cl.1 (k + 1) 1)) hb1 (cl.1 (k + 1) 1) (cl.1 (k + 1) 0)))
          (cl.1 (k + 1) 0))
      dsimp only [wireNZ]
      by_cases hlt : a (Fin.last k) < 1 + 2 * bFn n fun i => a i.castSucc
      · have hlt' : a (Fin.last k) < (muxCircuit (bFn n fun i => a i.castSucc)).numInputs := by
          simpa [muxCircuit_numInputs] using hlt
        rw [dif_pos hlt', if_pos hlt]
        by_cases h0 : a (Fin.last k) = 0
        · rw [dif_pos h0, if_pos h0]
        · rw [dif_neg h0, if_neg h0]; split_ifs <;> rfl
      · have hlt' : ¬ a (Fin.last k) < (muxCircuit (bFn n fun i => a i.castSucc)).numInputs := by
          simpa [muxCircuit_numInputs] using hlt
        rw [dif_neg hlt', if_neg hlt]
    · refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc hlast (cl.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 1) (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) hb1))
          (ifEqI_loc hlast (cl.1 (k + 1) 0)
            (cl.2.2.2.2.1 (k + 1) _ _ hb1 (cl.1 (k + 1) 1))
            (ifLtI_loc (cl.2.2.2.2.1 (k + 1) _ _ hlast (cl.1 (k + 1) 1)) hb1
              (cl.2.2.2.2.1 (k + 1) _ _ hlast (cl.1 (k + 1) 1))
              (cl.2.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.1 (k + 1) _ _ hlast (cl.1 (k + 1) 1)) hb1)))
          (cl.1 (k + 1) 0))
      dsimp only [wireNZ]
      by_cases hlt : a (Fin.last k) < 1 + 2 * bFn n fun i => a i.castSucc
      · have hlt' : a (Fin.last k) < (muxCircuit (bFn n fun i => a i.castSucc)).numInputs := by
          simpa [muxCircuit_numInputs] using hlt
        rw [dif_pos hlt', if_pos hlt]
        by_cases h0 : a (Fin.last k) = 0
        · rw [dif_pos h0, if_pos h0]
        · rw [dif_neg h0, if_neg h0]
          by_cases h1 : a (Fin.last k) - 1 < bFn n fun i => a i.castSucc
          · rw [dif_pos h1, if_pos h1]
          · rw [dif_neg h1, if_neg h1]
      · have hlt' : ¬ a (Fin.last k) < (muxCircuit (bFn n fun i => a i.castSucc)).numInputs := by
          simpa [muxCircuit_numInputs] using hlt
        rw [dif_neg hlt', if_neg hlt]
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_)
    (hasParamDirectCircuitGen_ite w _ _ hw hzero hnz)
  by_cases h0 : w n p = 0
  · rw [if_pos h0]; dsimp only [absTwosCircuit]; rw [dif_pos h0]
  · rw [if_neg h0]
    exact absTwos_nz_congr (by dsimp only [bFn]; rw [if_neg h0]) (hbFn_ne n p) h0

lemma absTwosCircuit_eval (b : ℕ) (hb : 1 ≤ b) (x : Fin b → Bool) :
    bitsToNat (fun o : Fin b => (absTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (absTwosCircuit_numOutputs b).symm⟩) = (bitsToInt x).natAbs := by
  have hb0 : b ≠ 0 := by omega
  let wire : Fin (muxCircuit b).numInputs → Fin (negTwosCircuit b).numInputs ⊕ Fin (negTwosCircuit b).numOutputs :=
    fun i =>
      if i.1 = 0 then Sum.inl ⟨b - 1, by rw [negTwosCircuit_numInputs]; omega⟩
      else if hi : i.1 - 1 < b then Sum.inr ⟨i.1 - 1, by rw [negTwosCircuit_numOutputs]; exact hi⟩
      else Sum.inl ⟨i.1 - 1 - b, by
        rw [negTwosCircuit_numInputs]
        have hi2 := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b); omega⟩
  have heq : absTwosCircuit b = composeCircuit (negTwosCircuit b) (muxCircuit b) wire := by
    dsimp only [absTwosCircuit]; rw [dif_neg hb0]
  let muxIn : Fin (1 + 2 * b) → Bool := fun i =>
    if i.1 = 0 then x ⟨b - 1, by omega⟩
    else if hi : i.1 - 1 < b then
      (negTwosCircuit b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
        ⟨i.1 - 1, Nat.lt_of_lt_of_eq hi (negTwosCircuit_numOutputs b).symm⟩
    else x ⟨i.1 - 1 - b, by have hi2 := i.isLt; omega⟩
  have hout_eq : ∀ o : Fin b,
      (absTwosCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (absTwosCircuit_numOutputs b).symm⟩ =
        if x ⟨b - 1, by omega⟩ then
          (negTwosCircuit b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩
        else x o := by
    intro o
    refine (arithmeticCircuit_eval_congr heq _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs b)⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (muxCircuit_numOutputs b).symm⟩ rfl).trans ?_
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => muxIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs b)⟩)
      (fun i _ _ => ?_) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (muxCircuit_numOutputs b).symm⟩ rfl).trans ?_
    · dsimp only [wire, muxIn]
      by_cases h0 : i = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases h1 : i - 1 < b
        · simp [h1]
        · simp [h1]
    · rw [muxCircuit_eval]
      dsimp only [muxIn]
      by_cases hmsb : x ⟨b - 1, by omega⟩
      · simp [hmsb]
      · simp [hmsb, show ¬ (1 + b + o.1 - 1 < b) by omega]
        congr 1; apply Fin.ext; dsimp; omega
  have hout_fun : (fun o : Fin b => (absTwosCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs b)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (absTwosCircuit_numOutputs b).symm⟩) =
      fun o : Fin b =>
        if x ⟨b - 1, by omega⟩ then
          (negTwosCircuit b).eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩
        else x o := funext hout_eq
  rw [hout_fun]
  by_cases hmsb : x ⟨b - 1, by omega⟩
  · simp only [hmsb, ↓reduceIte]
    have hneg_z := negTwosCircuit_eval_zmod b hb x
    have hlt_x := bitsToNat_lt_two_pow x
    have hint : bitsToInt x = (bitsToNat x : ℤ) - (2 ^ b : ℤ) := bitsToInt_msb_true hb x hmsb
    have hlt_xz : (bitsToNat x : ℤ) < (2 ^ b : ℤ) := by exact_mod_cast hlt_x
    have hneg_x : bitsToInt x < 0 := by omega
    have hneg_abs : ((bitsToInt x).natAbs : ℤ) = -bitsToInt x := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg_x)
    have hnat_z : ((bitsToInt x).natAbs : ℤ) = (2 ^ b : ℤ) - (bitsToNat x : ℤ) := by omega
    have hnat_abs : (bitsToInt x).natAbs = 2 ^ b - bitsToNat x := by
      have hle : bitsToNat x ≤ 2 ^ b := le_of_lt hlt_x
      have hsub : ((2 ^ b - bitsToNat x : ℕ) : ℤ) = (2 ^ b : ℤ) - (bitsToNat x : ℤ) := by
        push_cast [hle]; rfl
      exact Int.ofNat.inj (hnat_z.trans hsub.symm)
    have hge_pow : 2 ^ (b - 1) ≤ bitsToNat x := by
      unfold bitsToNat
      have hsingle := Finset.single_le_sum (fun i _ => Nat.zero_le (if x i then 2 ^ i.1 else 0))
        (Finset.mem_univ (⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ : Fin b))
      simpa [hmsb] using hsingle
    have hpow_eq : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = b - 1 + 1 by omega, pow_succ']
    have habs_lt : (bitsToInt x).natAbs < 2 ^ b := by omega
    have hz_abs : ((bitsToNat (fun o : Fin b => (negTwosCircuit b).eval
        (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (negTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs b).symm⟩) : ℕ) : ZMod (2 ^ b)) =
        (((bitsToInt x).natAbs : ℕ) : ZMod (2 ^ b)) := by
      rw [hneg_z]
      have hneg_int : -bitsToInt x = ((bitsToInt x).natAbs : ℤ) := hneg_abs.symm
      have := congrArg (fun z : ℤ => (z : ZMod (2 ^ b))) hneg_int
      simpa using this
    have heq_mod := (ZMod.natCast_eq_natCast_iff _ _ (2 ^ b)).mp hz_abs
    change bitsToNat _ % 2 ^ b = (bitsToInt x).natAbs % 2 ^ b at heq_mod
    rw [Nat.mod_eq_of_lt (bitsToNat_lt_two_pow _), Nat.mod_eq_of_lt habs_lt] at heq_mod
    exact heq_mod
  · simp only [hmsb, Bool.false_eq_true, ↓reduceIte]
    have hmsb_f : x ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ = false := Bool.eq_false_iff.mpr hmsb
    have hint : bitsToInt x = (bitsToNat x : ℤ) := bitsToInt_msb_false hb x hmsb_f
    change bitsToNat x = (bitsToInt x).natAbs
    rw [hint, Int.natAbs_natCast]

private lemma iterAddPairSignExt_hasParamDirectGen_param {k : ℕ}
    (m b : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => iterAddPairSignExt (m n p) (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  let bw : ℕ → (Fin k → ℕ) → ℕ := fun n p => b n p + Nat.log 2 (m n p + 1) + 2
  have hbw : IsLogspaceComputableFn k bw :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ hb (cl.2.2.2.2.2.2.2.2.1 k _ (cl.2.2.2.1 k _ _ hm (cl.1 k 1)))) (cl.1 k 2)
  have hmb : IsLogspaceComputableFn k fun n p => m n p * b n p := cl.2.2.2.2.2.1 k _ _ hm hb
  have hmb1 : IsLogspaceComputableFn k fun n p => m n p * b n p + 1 := cl.2.2.2.1 k _ _ hmb (cl.1 k 1)
  have hb2w : IsLogspaceComputableFn k fun n p => 2 * bw n p := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hbw
  have hm2w : IsLogspaceComputableFn k fun n p => m n p * (2 * bw n p) := cl.2.2.2.2.2.1 k _ _ hm hb2w
  have hb' := isLogspaceComputableFn_weakenLast hb
  have hw' := isLogspaceComputableFn_weakenLast hbw
  have hmb' := isLogspaceComputableFn_weakenLast hmb
  have h2w' := isLogspaceComputableFn_weakenLast hb2w
  have hm2w' := isLogspaceComputableFn_weakenLast hm2w
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hwz : HasParamDirectCircuitGen k (fun n p => iterAddWithZero (m n p) (b n p)) :=
    shareParCircuit_preserve_paramDirectGen _ _
      (fun n p => (wirePermCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _).symm)
      (wirePermCircuit_hasParamDirectGen (fun n p => m n p * b n p) (fun n p => m n p * b n p) _ hmb hmb
        (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
          (ifLtI_loc hlast hmb' hlast (cl.1 (k + 1) 0))))
      (constCircuit_hasParamDirectGen (fun n p => m n p * b n p) (fun _ _ => 1) _ hmb (cl.1 k 1)
        (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0)))
  let f2w' : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => 2 * bw n (fun i => a i.castSucc)
  let k0Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if f2w' n a = 0 then 0 else a (Fin.last k) / f2w' n a
  let loc0Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if f2w' n a = 0 then 0 else a (Fin.last k) % f2w' n a
  have hk0 : IsLogspaceComputableFn (k + 1) k0Fn := cl.2.2.2.2.2.2.1 (k + 1) _ _ hlast h2w'
  have hloc0 : IsLogspaceComputableFn (k + 1) loc0Fn := cl.2.2.2.2.2.2.2.1 (k + 1) _ _ hlast h2w'
  have hwpExt : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (m n p * b n p + 1) (m n p * (2 * bw n p))
      fun i =>
        if hmb0 : m n p = 0 ∨ b n p = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else
          let k0 := i.1 / (2 * bw n p)
          let loc0 := i.1 % (2 * bw n p)
          have hm0' : 0 < m n p := Nat.pos_of_ne_zero (fun h => hmb0 (Or.inl h))
          have hb0' : 0 < b n p := Nat.pos_of_ne_zero (fun h => hmb0 (Or.inr h))
          have hk' : k0 < m n p := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (mul_comm _ _))
          if hloc : loc0 < bw n p then
            if hbit : loc0 < b n p then ⟨k0 * b n p + loc0, by nlinarith⟩
            else ⟨k0 * b n p + (b n p - 1), by have : b n p - 1 < b n p := Nat.sub_lt hb0' Nat.zero_lt_one; nlinarith⟩
          else ⟨m n p * b n p, Nat.lt_succ_self _⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => m n p * b n p + 1) (fun n p => m n p * (2 * bw n p)) _
      hmb1 hm2w ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hlast hm2w'
        (ifEqI_loc hmb' (cl.1 (k + 1) 0) (cl.1 (k + 1) 0)
          (ifLtI_loc hloc0 hw'
            (ifLtI_loc hloc0 hb'
              (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ hk0 hb') hloc0)
              (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ hk0 hb') (cl.2.2.2.2.1 (k + 1) _ _ hb' (cl.1 (k + 1) 1))))
            hmb'))
        (cl.1 (k + 1) 0))
    have h2w_pos : 0 < 2 * bw n (fun i => a i.castSucc) := by dsimp only [bw]; omega
    have h2w_ne : 2 * bw n (fun i => a i.castSucc) ≠ 0 := by omega
    by_cases hlt : a (Fin.last k) < m n (fun i => a i.castSucc) * (2 * bw n fun i => a i.castSucc)
    · by_cases hmb0 : m n (fun i => a i.castSucc) = 0 ∨ b n (fun i => a i.castSucc) = 0
      · have hmul0 : m n (fun i => a i.castSucc) * b n (fun i => a i.castSucc) = 0 := by
          rcases hmb0 with h | h <;> simp [h]
        simp [hlt, hmb0, hmul0]
      · have hmul0 : m n (fun i => a i.castSucc) * b n (fun i => a i.castSucc) ≠ 0 := by
          intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> exact hmb0 (by simp [h])
        simp only [k0Fn, loc0Fn, f2w', dif_pos hlt, if_pos hlt, dif_neg hmb0, if_neg hmul0, if_neg h2w_ne]
        split_ifs <;> rfl
    · simp [hlt]
  dsimp only [iterAddPairSignExt]
  exact composeCircuit_inr_id_loc (fun n p => iterAddWithZero (m n p) (b n p)) _ hwz hwpExt (fun n p i => by
    rw [iterAddWithZero_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))

lemma iterAddCircuit_hasParamDirectGen_param {k : ℕ}
    (m b : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => iterAddCircuit (m n p) (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  let bw : ℕ → (Fin k → ℕ) → ℕ := fun n p => b n p + Nat.log 2 (m n p + 1) + 2
  let b2w : ℕ → (Fin k → ℕ) → ℕ := fun n p => 2 * bw n p
  have hbw : IsLogspaceComputableFn k bw :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ hb (cl.2.2.2.2.2.2.2.2.1 k _ (cl.2.2.2.1 k _ _ hm (cl.1 k 1)))) (cl.1 k 2)
  have hmb : IsLogspaceComputableFn k fun n p => m n p * b n p := cl.2.2.2.2.2.1 k _ _ hm hb
  have hb2w : IsLogspaceComputableFn k b2w := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hbw
  have hw' := isLogspaceComputableFn_weakenLast hbw
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hpair : HasParamDirectCircuitGen k (fun n p => iterAddPairSignExt (m n p) (b n p)) :=
    iterAddPairSignExt_hasParamDirectGen_param m b hm hb
  have htree : HasParamDirectCircuitGen k (fun n p => iterAddTree (m n p) (b n p)) :=
    binaryTreeCombineCircuit_preserve_paramDirectGen k m b2w
      (fun n p => fourToTwoCSACircuit (bw n p))
      (fun n p => (fourToTwoCSACircuit_numInputs (bw n p)).trans (by ring))
      (fun n p => fourToTwoCSACircuit_numOutputs (bw n p))
      (fun _ _ _ => false) hm hb2w (fourToTwoCSACircuit_hasParamDirectGen bw hbw)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  have hred : HasParamDirectCircuitGen k (fun n p => iterAddRed (m n p) (b n p)) := by
    dsimp only [iterAddRed]
    exact composeCircuit_inr_id_loc
      (fun n p => iterAddPairSignExt (m n p) (b n p)) (fun n p => iterAddTree (m n p) (b n p))
      hpair htree (fun n p i => by
        rw [iterAddPairSignExt_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (iterAddTree_numInputs _ _))
  have hsum : HasParamDirectCircuitGen k (fun n p => iterAddSumFinal (m n p) (b n p)) := by
    dsimp only [iterAddSumFinal]
    exact composeCircuit_inr_id_loc
      (fun n p => iterAddRed (m n p) (b n p)) (fun n p => claAddCircuit (bw n p))
      hred (claAddCircuit_hasParamDirectGen_param bw hbw) (fun n p i => by
        rw [iterAddRed_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (claAddCircuit_numInputs _))
  have hwpCore : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (bw n p + 1) (bw n p) fun i => ⟨i.1, by have := i.isLt; omega⟩) :=
    wirePermCircuit_hasParamDirectGen (fun n p => bw n p + 1) bw _
      (cl.2.2.2.1 k _ _ hbw (cl.1 k 1)) hbw
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
        (ifLtI_loc hlast hw' hlast (cl.1 (k + 1) 0)))
  have hcore : HasParamDirectCircuitGen k (fun n p => iterAddCore (m n p) (b n p)) := by
    dsimp only [iterAddCore]
    exact composeCircuit_inr_id_loc
      (fun n p => iterAddSumFinal (m n p) (b n p))
      (fun n p => wirePermCircuit (bw n p + 1) (bw n p) fun i => ⟨i.1, by have := i.isLt; omega⟩)
      hsum hwpCore (fun n p i => by
        rw [iterAddSumFinal_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  have hzero : HasParamDirectCircuitGen k (fun n p => constCircuit 0 (bw n p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen _ _ _ (cl.1 k 0) hbw
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  exact hasParamDirectCircuitGen_congr_loc (fun n p => (iterAddCircuit_eq_ite (m n p) (b n p)).symm)
    (hasParamDirectCircuitGen_ite (fun n p => m n p * b n p)
      (fun n p => constCircuit 0 (bw n p) (fun _ => false))
      (fun n p => iterAddCore (m n p) (b n p)) hmb hzero hcore)

private lemma unsignedMulCircuit_size :
    ∃ p : Polynomial ℕ, ∀ b, (unsignedMulCircuit b).size ≤ p.eval b := by
  obtain ⟨padd, hpadd⟩ := iterAddCircuit_correct_and_uniform.2.2.1
  refine ⟨Polynomial.C 20 * (Polynomial.X + Polynomial.C 1) ^ 2 + padd.comp (Polynomial.C 3 * Polynomial.X), fun b => ?_⟩
  let wIn := 2 * b
  let wSum := 2 * b + Nat.log 2 (b + 1) + 2
  let rowFn : Fin b → BoolCircuit := fun k =>
    let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
      if i.1 < wIn then ⟨k.1, by omega⟩
      else let j := i.1 - wIn; if _ : k.1 ≤ j ∧ j < k.1 + b then ⟨b + (j - k.1), by omega⟩ else ⟨0, by omega⟩
    let anded := composeCircuit row (bitwiseOpCircuit wIn true)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
    let zeroC := constCircuit (2 * b) 1 fun _ => false
    composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
      (wirePermCircuit (1 + wIn) wIn fun j => if _ : k.1 ≤ j.1 ∧ j.1 < k.1 + b then ⟨1 + j.1, by omega⟩ else ⟨0, by omega⟩)
      (fun j => Sum.inr ⟨j.1, by
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩)
  let maskedPartials := shareParArrayCircuit (2 * b) wIn b rowFn
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])
  let added := composeCircuit maskedPartials (iterAddCircuit b wIn)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b * wIn := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs b wIn)
      dsimp only [maskedPartials]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have heq : unsignedMulCircuit b = composeCircuit added (wirePermCircuit wSum (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < wSum := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [added]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]; exact hi⟩) := rfl
  have hrow_sz : ∀ k : Fin b, (rowFn k).size ≤ 12 * b + 1 := by
    intro k
    dsimp only [rowFn]
    rw [composeCircuit_size, shareParCircuit_size, constCircuit_size, composeCircuit_size,
      wirePermCircuit_size, bitwiseOpCircuit_size, wirePermCircuit_size]
    omega
  have hmp_sz : maskedPartials.size ≤ b * (12 * b + 2) :=
    shareParArrayCircuit_size_le _ _ _ _ _ _ (12 * b + 1) hrow_sz
  have hadd_sz : (iterAddCircuit b wIn).size ≤ padd.eval (3 * b) := by
    have h1 := hpadd b wIn
    have h3 : b + wIn = 3 * b := by dsimp only [wIn]; omega
    rwa [h3] at h1
  have hmain : (unsignedMulCircuit b).size ≤ b * (12 * b + 2) + padd.eval (3 * b) + 2 * b := by
    rw [heq, composeCircuit_size, wirePermCircuit_size]
    dsimp only [added]
    rw [composeCircuit_size]
    omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_comp]
  have hsq : b * (12 * b + 2) + 2 * b ≤ 20 * (b + 1) ^ 2 := by nlinarith
  omega

private lemma unsignedMulCircuit_circuitDepth :
    ∃ c : ℕ, ∀ b, (unsignedMulCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2) := by
  obtain ⟨cadd, hcadd⟩ := iterAddCircuit_correct_and_uniform.2.2.2
  refine ⟨2 * cadd + 10, fun b => ?_⟩
  let wIn := 2 * b
  let wSum := 2 * b + Nat.log 2 (b + 1) + 2
  let rowFn : Fin b → BoolCircuit := fun k =>
    let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
      if i.1 < wIn then ⟨k.1, by omega⟩
      else let j := i.1 - wIn; if _ : k.1 ≤ j ∧ j < k.1 + b then ⟨b + (j - k.1), by omega⟩ else ⟨0, by omega⟩
    let anded := composeCircuit row (bitwiseOpCircuit wIn true)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
    let zeroC := constCircuit (2 * b) 1 fun _ => false
    composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
      (wirePermCircuit (1 + wIn) wIn fun j => if _ : k.1 ≤ j.1 ∧ j.1 < k.1 + b then ⟨1 + j.1, by omega⟩ else ⟨0, by omega⟩)
      (fun j => Sum.inr ⟨j.1, by
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩)
  let maskedPartials := shareParArrayCircuit (2 * b) wIn b rowFn
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])
  let added := composeCircuit maskedPartials (iterAddCircuit b wIn)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b * wIn := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs b wIn)
      dsimp only [maskedPartials]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have heq : unsignedMulCircuit b = composeCircuit added (wirePermCircuit wSum (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < wSum := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [added]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]; exact hi⟩) := rfl
  have hrow_d : ∀ k : Fin b, (rowFn k).circuitDepth ≤ 5 := by
    intro k; dsimp only [rowFn]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth, add_zero]
    refine Nat.le_trans (Nat.add_le_add_right (shareParCircuit_circuitDepth _ _ _) 1) ?_
    rw [constCircuit_circuitDepth]
    refine Nat.le_trans (Nat.add_le_add_right (max_le (by omega) (show _ ≤ 3 from ?_)) 1) (by omega)
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    have h4 := bitwiseOpCircuit_circuitDepth wIn true
    omega
  have hmp_d : maskedPartials.circuitDepth ≤ 5 := shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ 5 hrow_d
  have hadd_d : added.circuitDepth ≤ 6 + (iterAddCircuit b wIn).circuitDepth := by
    dsimp only [added]
    refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    omega
  have hlog_3b : Nat.log 2 (3 * b + 2) ≤ 2 * Nat.log 2 (b + 2) := by
    by_cases hb0 : b = 0
    · subst hb0; decide
    · by_cases hb1 : b = 1
      · subst hb1; decide
      · have hle : 3 * b + 2 ≤ 4 * (b + 2) := by omega
        have hmul : 4 * (b + 2) < 2 ^ (Nat.log 2 (b + 2) + 3) := by
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (b + 2)
          rw [pow_succ'] at hlt
          rw [Nat.pow_add]
          norm_num
          omega
        have hlog2 : Nat.log 2 (3 * b + 2) ≤ Nat.log 2 (b + 2) + 2 :=
          Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (lt_of_le_of_lt hle hmul))
        have h2 : 2 ≤ Nat.log 2 (b + 2) :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by norm_num; omega)
        omega
  have heq3 : b + wIn + 2 = 3 * b + 2 := by dsimp only [wIn]; omega
  have hia : (iterAddCircuit b wIn).circuitDepth ≤ cadd * (2 * Nat.log 2 (b + 2)) :=
    (hcadd b wIn).trans (by rw [heq3]; exact Nat.mul_le_mul_left cadd hlog_3b)
  rw [heq]
  refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth]
  have hlog1 : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
  nlinarith

private lemma unsignedMulCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => unsignedMulCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hw2 : IsLogspaceComputableFn k fun n p => 2 * w n p := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hw
  have hw1 : IsLogspaceComputableFn (k + 1) fun n q => w n fun i => q i.castSucc :=
    isLogspaceComputableFn_weakenLast hw
  have hw2_1 : IsLogspaceComputableFn (k + 1) fun n q => 2 * w n fun i => q i.castSucc :=
    isLogspaceComputableFn_weakenLast hw2
  let rowC : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit := fun n q =>
    let b := w n fun i => q i.castSucc
    let rowIdx := q (Fin.last k)
    let wIn := 2 * b
    let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
      if i.1 < wIn then ⟨min rowIdx (2 * b - 1), by
        by_cases hb0 : b = 0
        · have hi := i.isLt; have hw0 : wIn = 0 := by dsimp only [wIn]; rw [hb0]
          omega
        · omega⟩
      else
        let j := i.1 - wIn
        if _ : rowIdx ≤ j ∧ j < rowIdx + b then ⟨b + (j - rowIdx), by omega⟩ else ⟨0, by
          by_cases hb0 : b = 0
          · have hi := i.isLt; have hw0 : wIn = 0 := by dsimp only [wIn]; rw [hb0]
            omega
          · omega⟩
    let anded := composeCircuit row (bitwiseOpCircuit wIn true)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
    let zeroC := constCircuit (2 * b) 1 fun _ => false
    composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
      (wirePermCircuit (1 + wIn) wIn fun j =>
        if _ : rowIdx ≤ j.1 ∧ j.1 < rowIdx + b then ⟨1 + j.1, by dsimp only [wIn] at *; omega⟩
        else ⟨0, by dsimp only [wIn]; omega⟩)
      (fun j => Sum.inr ⟨j.1, by
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩)
  have hrowC : HasParamDirectCircuitGen (k + 1) rowC := by
    let bFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => w n fun i => q i.castSucc
    let rFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ q => q (Fin.last k)
    let wInFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => 2 * bFn n q
    let w2Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => 2 * wInFn n q
    let w1Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => 1 + wInFn n q
    have hbFn : IsLogspaceComputableFn (k + 1) bFn := hw1
    have hrFn : IsLogspaceComputableFn (k + 1) rFn := cl.2.1 (k + 1) (Fin.last k)
    have hwInFn : IsLogspaceComputableFn (k + 1) wInFn := cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) hbFn
    have hw2Fn : IsLogspaceComputableFn (k + 1) w2Fn := cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 2) hwInFn
    have hw1Fn : IsLogspaceComputableFn (k + 1) w1Fn := cl.2.2.2.1 (k + 1) _ _ (cl.1 (k + 1) 1) hwInFn
    let bFn' : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => bFn n fun i => a i.castSucc
    let rFn' : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => rFn n fun i => a i.castSucc
    let wInFn' : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => wInFn n fun i => a i.castSucc
    let w2Fn' : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => w2Fn n fun i => a i.castSucc
    have hb' : IsLogspaceComputableFn (k + 2) bFn' := isLogspaceComputableFn_weakenLast hbFn
    have hr' : IsLogspaceComputableFn (k + 2) rFn' := isLogspaceComputableFn_weakenLast hrFn
    have hwIn' : IsLogspaceComputableFn (k + 2) wInFn' := isLogspaceComputableFn_weakenLast hwInFn
    have hw2' : IsLogspaceComputableFn (k + 2) w2Fn' := isLogspaceComputableFn_weakenLast hw2Fn
    have hlast2 := cl.2.1 (k + 2) (Fin.last (k + 1))
    have hwp1 : HasParamDirectCircuitGen (k + 1) (fun n q => wirePermCircuit (wInFn n q) (w2Fn n q) fun i =>
        if i.1 < wInFn n q then ⟨min (rFn n q) (wInFn n q - 1), by
          by_cases hb0 : bFn n q = 0
          · have hi2 : i.1 < w2Fn n q := i.isLt
            have hw20 : w2Fn n q = 0 := by dsimp only [w2Fn, wInFn]; rw [hb0]
            omega
          · dsimp only [wInFn]; omega⟩
        else
          let j := i.1 - wInFn n q
          if _ : rFn n q ≤ j ∧ j < rFn n q + bFn n q then ⟨bFn n q + (j - rFn n q), by
            dsimp only [wInFn]; omega⟩
          else ⟨0, by
            by_cases hb0 : bFn n q = 0
            · have hi2 : i.1 < w2Fn n q := i.isLt
              have hw20 : w2Fn n q = 0 := by dsimp only [w2Fn, wInFn]; rw [hb0]
              omega
            · dsimp only [wInFn]; omega⟩) := by
      refine wirePermCircuit_hasParamDirectGen wInFn w2Fn _ hwInFn hw2Fn ?_
      let jFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => a (Fin.last (k + 1)) - wInFn' n a
      have hjFn : IsLogspaceComputableFn (k + 2) jFn := cl.2.2.2.2.1 (k + 2) _ _ hlast2 hwIn'
      let minFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a =>
        min (rFn' n a) (wInFn' n a - 1)
      have hminFn : IsLogspaceComputableFn (k + 2) minFn :=
        isLogspaceComputableFn_min _ _ hr' (cl.2.2.2.2.1 (k + 2) _ _ hwIn' (cl.1 (k + 2) 1))
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc hlast2 hw2'
          (ifLtI_loc hlast2 hwIn' hminFn
            (ifLeI_loc hr' hjFn
              (ifLtI_loc hjFn (cl.2.2.2.1 (k + 2) _ _ hr' hb')
                (cl.2.2.2.1 (k + 2) _ _ hb' (cl.2.2.2.2.1 (k + 2) _ _ hjFn hr'))
                (cl.1 (k + 2) 0))
              (cl.1 (k + 2) 0)))
          (cl.1 (k + 2) 0))
      dsimp only [jFn, minFn, bFn', rFn', wInFn', w2Fn']
      by_cases hlt : a (Fin.last (k + 1)) < w2Fn n fun i => a i.castSucc
      · by_cases hlt2 : a (Fin.last (k + 1)) < wInFn n fun i => a i.castSucc
        · simp only [hlt, hlt2, ↓reduceDIte, ↓reduceIte]
        · by_cases h1 : (rFn n fun i => a i.castSucc) ≤ a (Fin.last (k + 1)) - wInFn n (fun i => a i.castSucc) <;>
          by_cases h2 : a (Fin.last (k + 1)) - wInFn n (fun i => a i.castSucc) <
              (rFn n fun i => a i.castSucc) + (bFn n fun i => a i.castSucc) <;>
          simp [hlt, hlt2, h1, h2]
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    have handed : HasParamDirectCircuitGen (k + 1) (fun n q =>
        composeCircuit (wirePermCircuit (wInFn n q) (w2Fn n q) fun i =>
          if i.1 < wInFn n q then ⟨min (rFn n q) (wInFn n q - 1), by
            by_cases hb0 : bFn n q = 0
            · have hi2 : i.1 < w2Fn n q := i.isLt
              have hw20 : w2Fn n q = 0 := by dsimp only [w2Fn, wInFn]; rw [hb0]
              omega
            · dsimp only [wInFn]; omega⟩
          else
            let j := i.1 - wInFn n q
            if _ : rFn n q ≤ j ∧ j < rFn n q + bFn n q then ⟨bFn n q + (j - rFn n q), by
              dsimp only [wInFn]; omega⟩
            else ⟨0, by
              by_cases hb0 : bFn n q = 0
              · have hi2 : i.1 < w2Fn n q := i.isLt
                have hw20 : w2Fn n q = 0 := by dsimp only [w2Fn, wInFn]; rw [hb0]
                omega
              · dsimp only [wInFn]; omega⟩)
          (bitwiseOpCircuit (wInFn n q) true)
          (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs (wInFn n q) true)⟩)) :=
      composeCircuit_inr_id_loc _ _ hwp1 (bitwiseOpCircuit_hasParamDirectGen wInFn true hwInFn) (fun n q i => by
        rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs (wInFn n q) true))
    have hzeroC : HasParamDirectCircuitGen (k + 1) (fun n q => constCircuit (wInFn n q) 1 fun _ => false) :=
      constCircuit_hasParamDirectGen _ _ _ hwInFn (cl.1 (k + 1) 1)
        (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 2) 0))
    have hsp : HasParamDirectCircuitGen (k + 1) (fun n q => shareParCircuit
        (constCircuit (wInFn n q) 1 fun _ => false)
        (composeCircuit (wirePermCircuit (wInFn n q) (w2Fn n q) _) (bitwiseOpCircuit (wInFn n q) true) _)
        (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs])) :=
      shareParCircuit_preserve_paramDirectGen _ _
        (fun n q => (constCircuit_numInputs _ _ _).trans (by rw [composeCircuit_numInputs, wirePermCircuit_numInputs]))
        hzeroC handed
    have hwp2 : HasParamDirectCircuitGen (k + 1) (fun n q => wirePermCircuit (w1Fn n q) (wInFn n q) fun j =>
        if _ : rFn n q ≤ j.1 ∧ j.1 < rFn n q + bFn n q then ⟨1 + j.1, by dsimp only [w1Fn, wInFn] at *; omega⟩ else ⟨0, by dsimp only [w1Fn, wInFn]; omega⟩) := by
      refine wirePermCircuit_hasParamDirectGen w1Fn wInFn _ hw1Fn hwInFn ?_
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc hlast2 hwIn'
          (ifLeI_loc hr' hlast2
            (ifLtI_loc hlast2 (cl.2.2.2.1 (k + 2) _ _ hr' hb')
              (cl.2.2.2.1 (k + 2) _ _ (cl.1 (k + 2) 1) hlast2)
              (cl.1 (k + 2) 0))
            (cl.1 (k + 2) 0))
          (cl.1 (k + 2) 0))
      dsimp only [bFn', rFn', wInFn']
      by_cases hlt : a (Fin.last (k + 1)) < wInFn n fun i => a i.castSucc
      · by_cases h1 : (rFn n fun i => a i.castSucc) ≤ a (Fin.last (k + 1)) <;>
        by_cases h2 : a (Fin.last (k + 1)) < (rFn n fun i => a i.castSucc) + (bFn n fun i => a i.castSucc) <;>
        simp [hlt, h1, h2]
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    exact composeCircuit_inr_id_loc _ _ hsp hwp2 (fun n q j => by
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _))
  let mpC : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    shareParArrayCircuit (2 * w n p) (2 * w n p) (w n p) (fun idx => rowC n (Fin.snoc p idx.1))
      (fun idx => by dsimp only [rowC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]; simp [Fin.snoc_castSucc])
      (fun idx => by dsimp only [rowC]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; simp [Fin.snoc_castSucc])
  have hmpC : HasParamDirectCircuitGen k mpC :=
    shareParArrayCircuit_preserve_paramDirectGen (fun n p => 2 * w n p) (fun n p => 2 * w n p) w rowC
      hw2 hw2 hw hrowC
      (fun n p idx => by
        dsimp only [rowC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
        have hfn : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) p idx.1 i.castSucc) = p :=
          funext fun i => Fin.snoc_castSucc (α := fun _ => ℕ) idx.1 p i
        rw [hfn])
      (fun n p idx => by
        dsimp only [rowC]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
        have hfn : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) p idx.1 i.castSucc) = p :=
          funext fun i => Fin.snoc_castSucc (α := fun _ => ℕ) idx.1 p i
        rw [hfn])
  let mpOrig : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    let b := w n p
    let wIn := 2 * b
    shareParArrayCircuit (2 * b) wIn b
      (fun idx =>
        let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
          if i.1 < wIn then ⟨idx.1, by omega⟩
          else let j := i.1 - wIn; if _ : idx.1 ≤ j ∧ j < idx.1 + b then ⟨b + (j - idx.1), by omega⟩ else ⟨0, by omega⟩
        let anded := composeCircuit row (bitwiseOpCircuit wIn true)
          (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
        let zeroC := constCircuit (2 * b) 1 fun _ => false
        composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
          (wirePermCircuit (1 + wIn) wIn fun j => if _ : idx.1 ≤ j.1 ∧ j.1 < idx.1 + b then ⟨1 + j.1, by omega⟩ else ⟨0, by omega⟩)
          (fun j => Sum.inr ⟨j.1, by
            rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
            exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩))
      (fun idx => by rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      (fun idx => by rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])
  have hmpOrig : HasParamDirectCircuitGen k mpOrig := by
    refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_) hmpC
    dsimp only [mpC, mpOrig]
    refine shareParArrayCircuit_congr_fn fun idx => ?_
    have hfn : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) p idx.1 i.castSucc) = p :=
      funext fun i => Fin.snoc_castSucc (α := fun _ => ℕ) idx.1 p i
    have hlast : Fin.snoc (α := fun _ => ℕ) p idx.1 (Fin.last k) = idx.1 :=
      Fin.snoc_last (α := fun _ => ℕ) idx.1 p
    let rowBody : (Fin k → ℕ) → ℕ → BoolCircuit := fun p' r' =>
      let b := w n p'
      let rowIdx := r'
      let wIn := 2 * b
      let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
        if i.1 < wIn then ⟨min rowIdx (2 * b - 1), by
          by_cases hb0 : b = 0
          · have hi := i.isLt; have hw0 : wIn = 0 := by dsimp only [wIn]; rw [hb0]
            omega
          · omega⟩
        else
          let j := i.1 - wIn
          if _ : rowIdx ≤ j ∧ j < rowIdx + b then ⟨b + (j - rowIdx), by omega⟩ else ⟨0, by
            by_cases hb0 : b = 0
            · have hi := i.isLt; have hw0 : wIn = 0 := by dsimp only [wIn]; rw [hb0]
              omega
            · omega⟩
      let anded := composeCircuit row (bitwiseOpCircuit wIn true)
        (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
      let zeroC := constCircuit (2 * b) 1 fun _ => false
      composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
        (wirePermCircuit (1 + wIn) wIn fun j =>
          if _ : rowIdx ≤ j.1 ∧ j.1 < rowIdx + b then ⟨1 + j.1, by dsimp only [wIn] at *; omega⟩
          else ⟨0, by dsimp only [wIn]; omega⟩)
        (fun j => Sum.inr ⟨j.1, by
          rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
          exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩)
    change rowBody (fun i => Fin.snoc (α := fun _ => ℕ) p idx.1 i.castSucc) (Fin.snoc (α := fun _ => ℕ) p idx.1 (Fin.last k)) = _
    rw [hfn, hlast]
    dsimp only [rowBody]
    refine composeArithmeticCircuit_congr_eq ?_ (wirePermArithmeticCircuit_congr rfl (fun _ _ _ => rfl)) (fun _ => rfl)
    refine shareParArithmeticCircuit_congr_eq rfl ?_
    refine composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)
    refine wirePermArithmeticCircuit_congr rfl fun i _ _ => ?_
    dsimp only
    by_cases hi : i < 2 * w n p
    · rw [if_pos hi, if_pos hi]
      exact Fin.ext (min_eq_left (by have := idx.isLt; omega))
    · rw [if_neg hi, if_neg hi]
  let addedC : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (mpOrig n p) (iterAddCircuit (w n p) (2 * w n p))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < w n p * (2 * w n p) := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs (w n p) (2 * w n p))
        dsimp only [mpOrig]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have haddedC : HasParamDirectCircuitGen k addedC :=
    composeCircuit_inr_id_loc _ _ hmpOrig (iterAddCircuit_hasParamDirectGen_param w (fun n p => 2 * w n p) hw hw2)
      (fun n p i => by
        have hi : i.1 < w n p * (2 * w n p) := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs (w n p) (2 * w n p))
        dsimp only [mpOrig]; rw [shareParArrayCircuit_numOutputs]; exact hi)
  let wSumFn : ℕ → (Fin k → ℕ) → ℕ := fun n p => 2 * w n p + Nat.log 2 (w n p + 1) + 2
  have hwSum : IsLogspaceComputableFn k wSumFn :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ hw2 (cl.2.2.2.2.2.2.2.2.1 k _ (cl.2.2.2.1 k _ _ hw (cl.1 k 1)))) (cl.1 k 2)
  have hwpOut : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (wSumFn n p) (2 * w n p) fun i => ⟨i.1, by have := i.isLt; dsimp only [wSumFn]; omega⟩) :=
    wirePermCircuit_hasParamDirectGen wSumFn (fun n p => 2 * w n p) _ hwSum hw2
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
        (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k)) hw2_1 (cl.2.1 (k + 1) (Fin.last k)) (cl.1 (k + 1) 0)))
  exact hasParamDirectCircuitGen_congr_loc (fun n p => rfl)
    (composeCircuit_inr_id_loc _ _ haddedC hwpOut (fun n p i => by
      have hi : i.1 < wSumFn n p := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [addedC]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]; exact hi))

lemma wirePermCircuit_eval_fin (ni no : ℕ) (f : Fin no → Fin ni)
    (x : Fin ni → Bool) (o : Fin no) :
    (wirePermCircuit ni no f).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs ni no f)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (wirePermCircuit_numOutputs ni no f).symm⟩ =
      x (f o) :=
  (wirePermCircuit_eval ni no f
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs ni no f)⟩)
    ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (wirePermCircuit_numOutputs ni no f).symm⟩).trans (by rfl)

private lemma unsignedMul_row_eval (b : ℕ) (hb : 1 ≤ b) (a y : Fin b → Bool)
    (x : Fin (2 * b) → Bool)
    (hx : ∀ i : Fin (2 * b), x i = if hi : i.1 < b then a ⟨i.1, hi⟩ else y ⟨i.1 - b, by omega⟩)
    (k : Fin b) (j : Fin (2 * b)) :
    let wIn := 2 * b
    let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
      if i.1 < wIn then ⟨k.1, by omega⟩
      else let jj := i.1 - wIn; if _ : k.1 ≤ jj ∧ jj < k.1 + b then ⟨b + (jj - k.1), by omega⟩ else ⟨0, by omega⟩
    let anded := composeCircuit row (bitwiseOpCircuit wIn true)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
    let zeroC := constCircuit (2 * b) 1 fun _ => false
    let rC := composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
      (wirePermCircuit (1 + wIn) wIn fun jj => if _ : k.1 ≤ jj.1 ∧ jj.1 < k.1 + b then ⟨1 + jj.1, by omega⟩ else ⟨0, by omega⟩)
      (fun jj => Sum.inr ⟨jj.1, by
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq jj.2 (wirePermCircuit_numInputs _ _ _)⟩)
    rC.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by dsimp only [rC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Eq.symm (by dsimp only [rC]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]))⟩ =
      (if h : k.1 ≤ j.1 ∧ j.1 < k.1 + b then (a k && y ⟨j.1 - k.1, by omega⟩) else false) := by
  intro wIn row anded zeroC rC
  let sp := shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs])
  let wpOut := wirePermCircuit (1 + wIn) wIn fun jj =>
    if _ : k.1 ≤ jj.1 ∧ jj.1 < k.1 + b then ⟨1 + jj.1, by omega⟩ else ⟨0, by omega⟩
  have hrC_in : rC.numInputs = 2 * b := by dsimp only [rC, sp, zeroC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
  have hrC_out : rC.numOutputs = wIn := by dsimp only [rC, wpOut]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
  have hsp_in : sp.numInputs = 2 * b := by dsimp only [sp, zeroC]; rw [shareParCircuit_numInputs, constCircuit_numInputs]
  have hzero_out : zeroC.numOutputs = 1 := constCircuit_numOutputs _ _ _
  have hand_in : anded.numInputs = 2 * b := by dsimp only [anded, row]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
  have hand_out : anded.numOutputs = wIn := by dsimp only [anded]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
  have h1 : rC.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hrC_in⟩)
      ⟨j.1, Nat.lt_of_lt_of_eq j.isLt hrC_out.symm⟩ =
      (composeCircuit sp wpOut (fun jj => Sum.inr ⟨jj.1, by
        dsimp only [sp, zeroC, anded]
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq jj.2 (wirePermCircuit_numInputs _ _ _)⟩)).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [composeCircuit_numInputs]; exact hsp_in)⟩)
      ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Eq.symm (by rw [composeCircuit_numOutputs]; dsimp only [wpOut]; rw [wirePermCircuit_numOutputs]))⟩ := rfl
  refine h1.trans ((composeCircuit_eval _ _ _ _ _).trans ?_)
  dsimp only [wpOut]
  let wpIn : Fin (1 + wIn) → Bool := fun i =>
    sp.eval (fun a => x ⟨a.1, Nat.lt_of_lt_of_eq a.2 hsp_in⟩)
      ⟨i.1, by have hi := i.2; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; omega⟩
  refine (arithmeticCircuit_eval_congr rfl _ (fun i => wpIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
    (fun _ _ _ => by dsimp only [wpIn]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
    _ ⟨j.1, by rw [wirePermCircuit_numOutputs]; exact j.isLt⟩ (by dsimp)).trans ?_
  rw [wirePermCircuit_eval]; dsimp only [wpIn]
  by_cases hcond : k.1 ≤ j.1 ∧ j.1 < k.1 + b
  · rw [dif_pos hcond]
    dsimp only [sp]
    have hge1 : ¬ (1 + j.1 < zeroC.numOutputs) := by omega
    rw [shareParCircuit_eval, dif_neg hge1]
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hand_in⟩)
      (fun _ _ _ => rfl) _ ⟨j.1, Nat.lt_of_lt_of_eq j.isLt hand_out.symm⟩ (by dsimp only; omega)).trans ?_
    dsimp only [anded]
    refine (composeCircuit_eval row (bitwiseOpCircuit wIn true) _ _ _).trans ?_
    let andIn : Fin (2 * wIn) → Bool := fun i =>
      row.eval (fun a => x ⟨a.1, Nat.lt_of_lt_of_eq a.2 (by dsimp only [row]; rw [wirePermCircuit_numInputs])⟩)
        ⟨i.1, by have hi := i.2; dsimp only [row]; rw [wirePermCircuit_numOutputs]; exact hi⟩
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => andIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
      (fun _ _ _ => by dsimp only [andIn]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      _ ⟨j.1, by rw [bitwiseOpCircuit_numOutputs]; exact j.isLt⟩ (by dsimp)).trans ?_
    rw [bitwiseOpCircuit_eval, if_pos rfl]
    dsimp only [andIn, row]
    rw [dif_pos hcond]
    refine congrArg₂ Bool.and ?_ ?_
    · refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => rfl) _ ⟨j.1, by rw [wirePermCircuit_numOutputs]; omega⟩ (by dsimp)).trans ?_
      rw [wirePermCircuit_eval]; dsimp only
      have hj1 : j.1 < wIn := j.isLt
      rw [if_pos hj1]; dsimp only
      have hk_lt : k.1 < b := k.isLt
      rw [hx ⟨k.1, by omega⟩, dif_pos hk_lt]
    · refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => rfl) _ ⟨wIn + j.1, Nat.lt_of_lt_of_eq (by omega : wIn + j.1 < 2 * wIn) (wirePermCircuit_numOutputs _ _ _).symm⟩ (by dsimp)).trans ?_
      refine (wirePermCircuit_eval_fin (2 * b) (2 * wIn) _ x ⟨wIn + j.1, by omega⟩).trans ?_
      have hj2 : ¬ (wIn + j.1 < wIn) := by omega
      dsimp only
      rw [if_neg hj2]
      have hcond' : k.1 ≤ wIn + j.1 - wIn ∧ wIn + j.1 - wIn < k.1 + b := by omega
      rw [dif_pos hcond']
      have hidx : (⟨b + (wIn + j.1 - wIn - k.1), by have := k.isLt; omega⟩ : Fin (2 * b)) =
          ⟨b + (j.1 - k.1), by omega⟩ := Fin.ext (by dsimp; omega)
      refine (congrArg x hidx).trans ?_
      have hjk_ge : ¬ (b + (j.1 - k.1) < b) := by omega
      rw [hx ⟨b + (j.1 - k.1), by omega⟩, dif_neg hjk_ge]
      exact congrArg y (Fin.ext (by dsimp; omega))
  · rw [dif_neg hcond]
    dsimp only [sp]
    have hlt0 : 0 < zeroC.numOutputs := by omega
    rw [shareParCircuit_eval, dif_pos hlt0]
    refine (constCircuit_eval (2 * b) 1 (fun _ => false) _ _).trans ?_
    rw [dif_neg hcond]

private lemma unsignedMulCircuit_eval (b : ℕ) (hb : 1 ≤ b) (a y : Fin b → Bool) :
    let x : Fin (2 * b) → Bool := fun i => if hi : i.1 < b then a ⟨i.1, hi⟩ else y ⟨i.1 - b, by omega⟩
    bitsToNat (fun o : Fin (2 * b) =>
      (unsignedMulCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (unsignedMulCircuit_numOutputs b).symm⟩) =
      bitsToNat a * bitsToNat y := by
  intro x
  let wIn := 2 * b
  let wSum := 2 * b + Nat.log 2 (b + 1) + 2
  let rowFn : Fin b → BoolCircuit := fun k =>
    let row := wirePermCircuit (2 * b) (2 * wIn) fun i =>
      if i.1 < wIn then ⟨k.1, by omega⟩
      else let j := i.1 - wIn; if _ : k.1 ≤ j ∧ j < k.1 + b then ⟨b + (j - k.1), by omega⟩ else ⟨0, by omega⟩
    let anded := composeCircuit row (bitwiseOpCircuit wIn true)
      (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs wIn true)⟩)
    let zeroC := constCircuit (2 * b) 1 fun _ => false
    composeCircuit (shareParCircuit zeroC anded (by rw [constCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs]))
      (wirePermCircuit (1 + wIn) wIn fun j => if _ : k.1 ≤ j.1 ∧ j.1 < k.1 + b then ⟨1 + j.1, by omega⟩ else ⟨0, by omega⟩)
      (fun j => Sum.inr ⟨j.1, by
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs _ _ _)⟩)
  let maskedPartials := shareParArrayCircuit (2 * b) wIn b rowFn
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
    (fun k => by dsimp only [rowFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])
  let added := composeCircuit maskedPartials (iterAddCircuit b wIn)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < b * wIn := Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs b wIn)
      dsimp only [maskedPartials]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have heq : unsignedMulCircuit b = composeCircuit added (wirePermCircuit wSum (2 * b) fun i => ⟨i.1, by have := i.isLt; omega⟩)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < wSum := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [added]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]; exact hi⟩) := rfl
  have hmp_in : maskedPartials.numInputs = 2 * b := by dsimp only [maskedPartials]; rw [shareParArrayCircuit_numInputs]
  have hmp_out : maskedPartials.numOutputs = b * wIn := by dsimp only [maskedPartials]; rw [shareParArrayCircuit_numOutputs]
  have hadd_in : added.numInputs = 2 * b := by dsimp only [added]; rw [composeCircuit_numInputs, hmp_in]
  have hadd_out : added.numOutputs = wSum := by dsimp only [added]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]
  let rowOut : Fin b → Fin (2 * b) → Bool := fun k j =>
    if h : k.1 ≤ j.1 ∧ j.1 < k.1 + b then (a k && y ⟨j.1 - k.1, by omega⟩) else false
  have hrow_ev : ∀ (k : Fin b) (j : Fin wIn),
      (rowFn k).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by dsimp only [rowFn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
        ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (Eq.symm (by dsimp only [rowFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]))⟩ =
        rowOut k j := by
    intro k j
    exact unsignedMul_row_eval b hb a y x (fun _ => rfl) k j
  let partIn : Fin (b * wIn) → Bool := fun i => rowOut ⟨i.1 / wIn, div_lt_of_lt_mul_left i.isLt⟩ ⟨i.1 % wIn, Nat.mod_lt _ (by omega)⟩
  have hmp_ev : ∀ (i : Fin (b * wIn)),
      maskedPartials.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmp_in⟩)
        ⟨i.1, Nat.lt_of_lt_of_eq i.isLt hmp_out.symm⟩ = partIn i := by
    intro i
    dsimp only [maskedPartials]
    rw [shareParArrayCircuit_eval]
    have hrow_in : (rowFn ⟨i.1 / wIn, div_lt_of_lt_mul_left i.isLt⟩).numInputs = 2 * b := by
      dsimp only [rowFn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
    have hrow_out : (rowFn ⟨i.1 / wIn, div_lt_of_lt_mul_left i.isLt⟩).numOutputs = wIn := by
      dsimp only [rowFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
    refine (arithmeticCircuit_eval_congr rfl _
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hrow_in⟩)
      (fun _ _ _ => rfl) _ ⟨i.1 % wIn, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hrow_out.symm⟩ rfl).trans ?_
    exact hrow_ev ⟨i.1 / wIn, div_lt_of_lt_mul_left i.isLt⟩ ⟨i.1 % wIn, Nat.mod_lt _ (by omega)⟩
  let addedOut : Fin wSum → Bool := fun o =>
    (iterAddCircuit b wIn).eval (fun i => partIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterAddCircuit_numInputs b wIn)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterAddCircuit_numOutputs b wIn).symm⟩
  have hadd_ev : ∀ (o : Fin wSum),
      added.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hadd_in⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hadd_out.symm⟩ = addedOut o := by
    intro o
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hadd_in⟩)
      (fun _ _ _ => rfl) _ _ rfl).trans ?_
    dsimp only [added]
    refine (composeCircuit_eval maskedPartials (iterAddCircuit b wIn) _ _ _).trans ?_
    refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
    exact hmp_ev ⟨i, Nat.lt_of_lt_of_eq hi (iterAddCircuit_numInputs b wIn)⟩
  have hrow_msb : ∀ k : Fin b, rowOut k ⟨2 * b - 1, by omega⟩ = false := by
    intro k; dsimp only [rowOut]; rw [dif_neg (by have := k.isLt; omega)]
  have hrow_int : ∀ k : Fin b, bitsToInt (rowOut k) = (bitsToNat (rowOut k) : ℤ) :=
    fun k => bitsToInt_msb_false (by omega) (rowOut k) (hrow_msb k)
  have hrow_nat : ∀ k : Fin b, bitsToNat (rowOut k) = if a k then bitsToNat y * 2 ^ k.1 else 0 := by
    intro k
    unfold bitsToNat
    rw [sum_fin_eq_range]
    have hsplit1 : (∑ j ∈ Finset.range (2 * b),
          if hj : j < 2 * b then if rowOut k ⟨j, hj⟩ then 2 ^ j else 0 else 0) =
        ∑ j ∈ Finset.range (k.1 + b),
          if hj : j < 2 * b then if rowOut k ⟨j, hj⟩ then 2 ^ j else 0 else 0 := by
      have hk_le : k.1 + b ≤ 2 * b := by have := k.isLt; omega
      rw [← Finset.sum_range_add_sum_Ico _ hk_le]
      have hzero : (∑ j ∈ Finset.Ico (k.1 + b) (2 * b),
          if hj : j < 2 * b then if rowOut k ⟨j, hj⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        by_cases hlt : j < 2 * b
        · have hnot : ¬ (k.1 ≤ j ∧ j < k.1 + b) := by omega
          dsimp only [rowOut]; simp [hlt, hnot]
        · rw [dif_neg hlt]
      rw [hzero, add_zero]
    have hsplit2 : (∑ j ∈ Finset.range (k.1 + b),
          if hj : j < 2 * b then if rowOut k ⟨j, hj⟩ then 2 ^ j else 0 else 0) =
        ∑ j ∈ Finset.Ico k.1 (k.1 + b),
          if a k && y ⟨min (j - k.1) (b - 1), by omega⟩ then 2 ^ j else 0 := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k.1 b)]
      have hzero : (∑ j ∈ Finset.range k.1,
          if hj : j < 2 * b then if rowOut k ⟨j, hj⟩ then 2 ^ j else 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        by_cases hlt : j < 2 * b
        · have hnot : ¬ (k.1 ≤ j ∧ j < k.1 + b) := by omega
          dsimp only [rowOut]; simp [hlt, hnot]
        · rw [dif_neg hlt]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hj2 : j < 2 * b := by have := k.isLt; omega
      dsimp only [rowOut]
      simp [hj2, hj, min_eq_left (by omega : j - k.1 ≤ b - 1)]
    rw [hsplit1, hsplit2, Finset.sum_Ico_eq_sum_range, show k.1 + b - k.1 = b by omega]
    have hrng : (∑ t ∈ Finset.range b, if a k && y ⟨min (k.1 + t - k.1) (b - 1), by omega⟩ then 2 ^ (k.1 + t) else 0) =
        ∑ t : Fin b, if a k && y t then 2 ^ (k.1 + t.1) else 0 := by
      rw [sum_fin_eq_range]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [dif_pos ht]
      simp [show k.1 + t - k.1 = t by omega, min_eq_left (by omega : t ≤ b - 1)]
    rw [hrng]
    cases hak : a k
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      calc (∑ t : Fin b, if y t then 2 ^ (k.1 + t.1) else 0)
          = ∑ t : Fin b, (if y t then 2 ^ t.1 else 0) * 2 ^ k.1 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs <;> simp [pow_add, mul_comm]
        _ = (∑ t : Fin b, if y t then 2 ^ t.1 else 0) * 2 ^ k.1 := (Finset.sum_mul _ _ _).symm
  have hia := iterAddCircuit_correct_and_uniform.1 b wIn partIn (by omega)
  have hpart_eq : ∀ k : Fin b,
      (fun i : Fin wIn => partIn ⟨k.1 * wIn + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) = rowOut k := by
    intro k; funext i
    dsimp only [partIn]
    have hdiv : (k.1 * wIn + i.1) / wIn = k.1 := by
      rw [mul_comm k.1 wIn, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.isLt, add_zero]
    have hmod : (k.1 * wIn + i.1) % wIn = i.1 := by
      rw [mul_comm k.1 wIn, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    congr 1; exact Fin.ext hdiv; exact Fin.ext hmod
  have hadded_int : bitsToInt addedOut = (bitsToNat a * bitsToNat y : ℤ) := by
    have h1 : bitsToInt addedOut =
        ∑ k : Fin b, bitsToInt (fun i : Fin wIn => partIn ⟨k.1 * wIn + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) :=
      (bitsToInt_congr (iterAddCircuit_numOutputs b wIn) _ addedOut (fun _ _ _ => rfl)).symm.trans hia
    rw [h1]
    calc (∑ k : Fin b, bitsToInt (fun i : Fin wIn => partIn ⟨k.1 * wIn + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩))
        = ∑ k : Fin b, (bitsToNat (rowOut k) : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hpart_eq k, hrow_int k]
      _ = ∑ k : Fin b, ((if a k then bitsToNat y * 2 ^ k.1 else 0 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hrow_nat k]
      _ = ((∑ k : Fin b, if a k then bitsToNat y * 2 ^ k.1 else 0 : ℕ) : ℤ) := by push_cast; rfl
      _ = ((bitsToNat a * bitsToNat y : ℕ) : ℤ) := by
          congr 1
          calc (∑ k : Fin b, if a k then bitsToNat y * 2 ^ k.1 else 0)
              = ∑ k : Fin b, bitsToNat y * (if a k then 2 ^ k.1 else 0) := by
                refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
            _ = bitsToNat y * ∑ k : Fin b, (if a k then 2 ^ k.1 else 0) := (Finset.mul_sum _ _ _).symm
            _ = bitsToNat a * bitsToNat y := by rw [mul_comm]; rfl
  have hmul_lt : bitsToNat a * bitsToNat y < 2 ^ (2 * b) := by
    have ha := bitsToNat_lt_two_pow a
    have hy := bitsToNat_lt_two_pow y
    calc bitsToNat a * bitsToNat y < 2 ^ b * 2 ^ b := Nat.mul_lt_mul'' ha hy
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
  have hwSum_lt : 2 ^ (2 * b) ≤ 2 ^ wSum := Nat.pow_le_pow_right (by norm_num) (by dsimp only [wSum]; omega)
  have hadded_nat : bitsToNat addedOut = bitsToNat a * bitsToNat y := by
    have hmod := bitsToInt_emod_eq_bitsToNat (by dsimp only [wSum]; omega) addedOut
    rw [hadded_int] at hmod
    have hlt_z : (bitsToNat a : ℤ) * (bitsToNat y : ℤ) < (2 ^ wSum : ℤ) := by
      have : bitsToNat a * bitsToNat y < 2 ^ wSum := lt_of_lt_of_le hmul_lt hwSum_lt
      exact_mod_cast this
    rw [Int.emod_eq_of_lt (by positivity) hlt_z] at hmod
    rw [← Nat.cast_mul] at hmod
    exact_mod_cast hmod.symm
  have hout_eq : (fun o : Fin (2 * b) =>
      (unsignedMulCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (unsignedMulCircuit_numOutputs b).symm⟩) =
      fun o : Fin (2 * b) => addedOut ⟨o.1, by dsimp only [wSum]; omega⟩ := by
    funext o
    refine (arithmeticCircuit_eval_congr heq _
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [composeCircuit_numInputs]; exact hadd_in)⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (Eq.symm (by rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]))⟩ rfl).trans ?_
    refine (composeCircuit_eval added _ _ _ _).trans ?_
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => addedOut ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
      (fun i hi _ => ?_) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
    · dsimp only
      refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans ?_
      exact hadd_ev ⟨i, Nat.lt_of_lt_of_eq hi (wirePermCircuit_numInputs _ _ _)⟩
    · rw [wirePermCircuit_eval]
  rw [hout_eq, bitsToNat_trunc (by dsimp only [wSum]; omega) addedOut, hadded_nat, Nat.mod_eq_of_lt hmul_lt]

private def mulCircuitNZ (b : ℕ) (hb : b ≠ 0) : BoolCircuit :=
  let absBoth := parCircuit (absTwosCircuit b) (absTwosCircuit b)
  let prodAbs := composeCircuit absBoth (unsignedMulCircuit b) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)
    dsimp only [absBoth]; rw [parCircuit_numOutputs, absTwosCircuit_numOutputs]; omega⟩)
  let prodNeg := composeCircuit prodAbs (negTwosCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * b))
    dsimp only [prodAbs]; rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; exact hi⟩)
  let signXor := composeCircuit (wirePermCircuit (2 * b) 2 fun i =>
    if i.1 = 0 then ⟨b - 1, by omega⟩ else ⟨b + (b - 1), by omega⟩)
    (xorBitsCircuit 1) (fun i => Sum.inr ⟨i.1, by
      rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1)⟩)
  let prodPair := shareParCircuit prodNeg prodAbs
    (by dsimp only [prodNeg, prodAbs]; rw [composeCircuit_numInputs, composeCircuit_numInputs])
  let allProd := shareParCircuit signXor prodPair (by
    dsimp only [signXor, prodPair, prodNeg, prodAbs, absBoth]
    rw [composeCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
      composeCircuit_numInputs, composeCircuit_numInputs, parCircuit_numInputs, absTwosCircuit_numInputs]; ring)
  composeCircuit allProd (muxCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < 1 + 2 * (2 * b) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))
    dsimp only [allProd, signXor, prodPair, prodNeg, prodAbs]
    rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs,
      shareParCircuit_numOutputs, composeCircuit_numOutputs, negTwosCircuit_numOutputs,
      composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; omega⟩)

private lemma mulCircuit_nz_congr {b₁ b₂ : ℕ} (h : b₁ = b₂) (hb₁ : b₁ ≠ 0) :
    mulCircuitNZ b₁ hb₁ = mulCircuit b₂ := by
  subst h; dsimp only [mulCircuit, mulCircuitNZ]; rw [dif_neg hb₁]

lemma mulCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => mulCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin k → ℕ) → ℕ := fun n p => if w n p = 0 then 1 else w n p
  have hbFn : IsLogspaceComputableFn k bFn :=
    cl.2.2.2.2.2.2.2.2.2.1 k w w (fun _ _ => 1) hw hw (cl.1 k 1)
  have hbFn_ne : ∀ n p, bFn n p ≠ 0 := fun n p => by dsimp only [bFn]; split_ifs <;> omega
  have hb2 : IsLogspaceComputableFn k fun n p => 2 * bFn n p := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hbFn
  let bFn' : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => bFn n fun i => a i.castSucc
  have hb' : IsLogspaceComputableFn (k + 1) bFn' := isLogspaceComputableFn_weakenLast hbFn
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hzero : HasParamDirectCircuitGen k (fun _ _ => constCircuit 0 0 Fin.elim0) :=
    constCircuit_hasParamDirectGen _ _ _ (cl.1 k 0) (cl.1 k 0)
      (isLogspaceComputableFn_congr (fun n a => by simp) (cl.1 (k + 1) 0))
  have habsBoth : HasParamDirectCircuitGen k (fun n p => parCircuit (absTwosCircuit (bFn n p)) (absTwosCircuit (bFn n p))) :=
    parCircuit_preserve_paramDirectGen _ _ (absTwosCircuit_hasParamDirectGen_param bFn hbFn) (absTwosCircuit_hasParamDirectGen_param bFn hbFn)
  have hprodAbs : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (parCircuit (absTwosCircuit (bFn n p)) (absTwosCircuit (bFn n p))) (unsignedMulCircuit (bFn n p))
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < 2 * bFn n p := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs (bFn n p))
          rw [parCircuit_numOutputs, absTwosCircuit_numOutputs]; omega⟩)) :=
    composeCircuit_inr_id_loc _ _ habsBoth (unsignedMulCircuit_hasParamDirectGen_param bFn hbFn) (fun n p i => by
      have hi : i.1 < 2 * bFn n p := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs (bFn n p))
      rw [parCircuit_numOutputs, absTwosCircuit_numOutputs]; omega)
  have hprodNeg : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (composeCircuit (parCircuit (absTwosCircuit (bFn n p)) (absTwosCircuit (bFn n p))) (unsignedMulCircuit (bFn n p)) _)
        (negTwosCircuit (2 * bFn n p)) (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < 2 * bFn n p := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * bFn n p))
          rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; exact hi⟩)) :=
    composeCircuit_inr_id_loc _ _ hprodAbs (negTwosCircuit_hasParamDirectGen_param _ hb2) (fun n p i => by
      have hi : i.1 < 2 * bFn n p := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * bFn n p))
      rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; exact hi)
  have hwpSign : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (2 * bFn n p) 2 fun i =>
      if i.1 = 0 then ⟨bFn n p - 1, by have := hbFn_ne n p; omega⟩
      else ⟨bFn n p + (bFn n p - 1), by have := hbFn_ne n p; omega⟩) := by
    refine wirePermCircuit_hasParamDirectGen (fun n p => 2 * bFn n p) (fun _ _ => 2) _ hb2 (cl.1 k 2) ?_
    let f0 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => bFn' n a - 1
    let f1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => bFn' n a + (bFn' n a - 1)
    have hf0 : IsLogspaceComputableFn (k + 1) f0 := cl.2.2.2.2.1 (k + 1) _ _ hb' (cl.1 (k + 1) 1)
    have hf1 : IsLogspaceComputableFn (k + 1) f1 := cl.2.2.2.1 (k + 1) _ _ hb' hf0
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hlast (cl.1 (k + 1) 2) (ifEqI_loc hlast (cl.1 (k + 1) 0) hf0 hf1) (cl.1 (k + 1) 0))
    dsimp only [f0, f1, bFn']
    split_ifs <;> rfl
  have hsignXor : HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (wirePermCircuit (2 * bFn n p) 2 _) (xorBitsCircuit 1) (fun i => Sum.inr ⟨i.1, by
        rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1)⟩)) :=
    composeCircuit_inr_id_loc _ _ hwpSign (xorBitsCircuit_hasParamDirectGen _ (cl.1 k 1)) (fun n p i => by
      rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1))
  have hprodPair := by
    refine shareParCircuit_preserve_paramDirectGen _ _ ?_ hprodNeg hprodAbs
    intro n p
    rw [composeCircuit_numInputs]
  have hallProd := by
    refine shareParCircuit_preserve_paramDirectGen _ _ ?_ hsignXor hprodPair
    intro n p
    rw [composeCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
      composeCircuit_numInputs, composeCircuit_numInputs, parCircuit_numInputs, absTwosCircuit_numInputs]
    ring
  have hnzCore : HasParamDirectCircuitGen k (fun n p => mulCircuitNZ (bFn n p) (hbFn_ne n p)) := by
    dsimp only [mulCircuitNZ]
    refine composeCircuit_inr_id_loc _ _ hallProd (muxCircuit_hasParamDirectGen _ hb2) (fun n p i => ?_)
    have hi : i.1 < 1 + 2 * (2 * bFn n p) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * bFn n p))
    rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs,
      shareParCircuit_numOutputs, composeCircuit_numOutputs, negTwosCircuit_numOutputs,
      composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]
    omega
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_)
    (hasParamDirectCircuitGen_ite w _ (fun n p => mulCircuitNZ (bFn n p) (hbFn_ne n p)) hw hzero hnzCore)
  by_cases h0 : w n p = 0
  · rw [if_pos h0]; dsimp only [mulCircuit]; rw [dif_pos h0]
  · rw [if_neg h0]
    exact mulCircuit_nz_congr (by dsimp only [bFn]; rw [if_neg h0]) (hbFn_ne n p)

/-- `mulCircuit b` computes exact signed `b`-bit × `b`-bit multiplication in `2 * b` two's-complement
bits in `O(log b)` depth and `HasParamDirectCircuitGen 0`.
*Proof hint*: Correctness of `unsignedMulCircuit` via shifted partial products + `iterAddCircuit`,
plus two's-complement sign adjustment. -/
lemma mulCircuit_correct_and_uniform :
    (∀ b (x : Fin (2 * b) → Bool),
      2 ≤ b →
      let a : Fin b → Bool := fun i => x ⟨i.1, by omega⟩
      let y : Fin b → Bool := fun i => x ⟨b + i.1, by omega⟩
      bitsToInt ((mulCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulCircuit_numInputs b)⟩)) =
        bitsToInt a * bitsToInt y) ∧
    HasParamDirectCircuitGen 0 (fun b _ => mulCircuit b) ∧
    (∃ p : Polynomial ℕ, ∀ b, (mulCircuit b).size ≤ p.eval b) ∧
    (∃ c : ℕ, ∀ b, (mulCircuit b).circuitDepth ≤ c * Nat.log 2 (b + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b x hb a y
    have hb0 : b ≠ 0 := by omega
    let absBoth := parCircuit (absTwosCircuit b) (absTwosCircuit b)
    have habs_in : absBoth.numInputs = 2 * b := by dsimp only [absBoth]; rw [parCircuit_numInputs, absTwosCircuit_numInputs]; ring
    have habs_out : absBoth.numOutputs = 2 * b := by dsimp only [absBoth]; rw [parCircuit_numOutputs, absTwosCircuit_numOutputs]; ring
    let prodAbs := composeCircuit absBoth (unsignedMulCircuit b) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)
      rw [habs_out]; exact hi⟩)
    have hpa_in : prodAbs.numInputs = 2 * b := by dsimp only [prodAbs]; rw [composeCircuit_numInputs, habs_in]
    have hpa_out : prodAbs.numOutputs = 2 * b := by dsimp only [prodAbs]; rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]
    let prodNeg := composeCircuit prodAbs (negTwosCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * b))
      rw [hpa_out]; exact hi⟩)
    have hpn_in : prodNeg.numInputs = 2 * b := by dsimp only [prodNeg]; rw [composeCircuit_numInputs, hpa_in]
    have hpn_out : prodNeg.numOutputs = 2 * b := by dsimp only [prodNeg]; rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]
    let signXor := composeCircuit (wirePermCircuit (2 * b) 2 fun i => if i.1 = 0 then ⟨b - 1, by omega⟩ else ⟨b + (b - 1), by omega⟩)
      (xorBitsCircuit 1) (fun i => Sum.inr ⟨i.1, by rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1)⟩)
    have hsx_in : signXor.numInputs = 2 * b := by dsimp only [signXor]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs]
    have hsx_out : signXor.numOutputs = 1 := by dsimp only [signXor]; rw [composeCircuit_numOutputs, xorBitsCircuit_numOutputs]
    let prodPair := shareParCircuit prodNeg prodAbs (hpn_in.trans hpa_in.symm)
    let allProd := shareParCircuit signXor prodPair (hsx_in.trans ((shareParCircuit_numInputs _ _ _).trans hpn_in).symm)
    have hall_in : allProd.numInputs = 2 * b := by dsimp only [allProd]; rw [shareParCircuit_numInputs]; exact hsx_in
    have hall_out : allProd.numOutputs = 1 + 2 * (2 * b) := by
      dsimp only [allProd, prodPair]; rw [shareParCircuit_numOutputs, hsx_out, shareParCircuit_numOutputs, hpn_out, hpa_out]; omega
    have heq : mulCircuit b = composeCircuit allProd (muxCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 1 + 2 * (2 * b) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))
        rw [hall_out]; exact hi⟩) := by
      dsimp only [mulCircuit]; rw [dif_neg hb0]
    let aAbs : Fin b → Bool := fun o =>
      (absTwosCircuit b).eval (fun i => a ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (absTwosCircuit_numOutputs b).symm⟩
    let yAbs : Fin b → Bool := fun o =>
      (absTwosCircuit b).eval (fun i => y ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (absTwosCircuit_numOutputs b).symm⟩
    let pAbs : Fin (2 * b) → Bool := fun o =>
      (unsignedMulCircuit b).eval (fun i => (if hi : i.1 < b then aAbs ⟨i.1, hi⟩ else yAbs ⟨i.1 - b, by
        have := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b); omega⟩))
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (unsignedMulCircuit_numOutputs b).symm⟩
    let pNeg : Fin (2 * b) → Bool := fun o =>
      (negTwosCircuit (2 * b)).eval (fun i => pAbs ⟨i.1, Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * b))⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (negTwosCircuit_numOutputs (2 * b)).symm⟩
    have habs_ev : ∀ j : Fin (2 * b),
        absBoth.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 habs_in⟩)
          ⟨j.1, Nat.lt_of_lt_of_eq j.isLt habs_out.symm⟩ =
          if hj : j.1 < b then aAbs ⟨j.1, hj⟩ else yAbs ⟨j.1 - b, by omega⟩ := by
      intro j
      dsimp only [absBoth]; rw [parCircuit_eval]
      by_cases hj : j.1 < b
      · have hj' : j.1 < (absTwosCircuit b).numOutputs := by rw [absTwosCircuit_numOutputs]; exact hj
        rw [dif_pos hj', dif_pos hj]
      · have hj' : ¬ j.1 < (absTwosCircuit b).numOutputs := by rw [absTwosCircuit_numOutputs]; exact hj
        rw [dif_neg hj', dif_neg hj]
        have ho_eq : (absTwosCircuit b).numOutputs = b := absTwosCircuit_numOutputs b
        refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ (by dsimp only; rw [ho_eq])
        dsimp only [y]; congr 1; apply Fin.ext; dsimp; rw [absTwosCircuit_numInputs]
    have hpa_ev : ∀ o : Fin (2 * b),
        prodAbs.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpa_in⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hpa_out.symm⟩ = pAbs o := by
      intro o
      refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpa_in⟩)
        (fun _ _ _ => rfl) _ _ rfl).trans ?_
      dsimp only [prodAbs]
      refine (composeCircuit_eval absBoth (unsignedMulCircuit b) _ _ _).trans ?_
      refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
      exact habs_ev ⟨i, Nat.lt_of_lt_of_eq hi (unsignedMulCircuit_numInputs b)⟩
    have hpn_ev : ∀ o : Fin (2 * b),
        prodNeg.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpn_in⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hpn_out.symm⟩ = pNeg o := by
      intro o
      refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpn_in⟩)
        (fun _ _ _ => rfl) _ _ rfl).trans ?_
      dsimp only [prodNeg]
      refine (composeCircuit_eval prodAbs (negTwosCircuit (2 * b)) _ _ _).trans ?_
      refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
      exact hpa_ev ⟨i, Nat.lt_of_lt_of_eq hi (negTwosCircuit_numInputs (2 * b))⟩
    let sg := xor (a ⟨b - 1, by omega⟩) (y ⟨b - 1, by omega⟩)
    have hsx_ev : signXor.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hsx_in⟩)
        ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hsx_out.symm⟩ = sg := by
      dsimp only [signXor]
      refine (composeCircuit_eval _ (xorBitsCircuit 1) _ _ _).trans ?_
      refine (xorBitsCircuit_eval 1 _ ⟨0, by rw [xorBitsCircuit_numOutputs]; omega⟩).trans ?_
      dsimp only
      refine congrArg₂ Bool.xor ?_ ?_
      · refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
          (fun _ _ _ => rfl) _ ⟨0, by rw [wirePermCircuit_numOutputs]; omega⟩ (by dsimp)).trans ?_
        rw [wirePermCircuit_eval]; rfl
      · refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
          (fun _ _ _ => rfl) _ ⟨1, by rw [wirePermCircuit_numOutputs]; omega⟩ (by dsimp)).trans ?_
        rw [wirePermCircuit_eval]; rfl
    let allIn : Fin (1 + 2 * (2 * b)) → Bool := fun i =>
      if i.1 = 0 then sg
      else if hi : i.1 - 1 < 2 * b then pNeg ⟨i.1 - 1, hi⟩
      else pAbs ⟨i.1 - 1 - 2 * b, by have := i.isLt; omega⟩
    have hall_ev : ∀ o : Fin (1 + 2 * (2 * b)),
        allProd.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hall_in⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hall_out.symm⟩ = allIn o := by
      intro o
      dsimp only [allProd]
      rw [shareParCircuit_eval]
      by_cases h0 : o.1 = 0
      · have h0' : o.1 < signXor.numOutputs := by rw [hsx_out]; omega
        rw [dif_pos h0']
        refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hsx_in⟩)
          (fun _ _ _ => rfl) _ ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hsx_out.symm⟩ (by dsimp only; omega)).trans ?_
        rw [hsx_ev]; dsimp only [allIn]; rw [if_pos h0]
      · have h0' : ¬ o.1 < signXor.numOutputs := by rw [hsx_out]; omega
        rw [dif_neg h0']
        dsimp only [prodPair]
        rw [shareParCircuit_eval]
        by_cases h1 : o.1 - 1 < 2 * b
        · have h1' : o.1 - signXor.numOutputs < prodNeg.numOutputs := by rw [hsx_out, hpn_out]; omega
          rw [dif_pos h1']
          have hpn := hpn_ev ⟨o.1 - 1, h1⟩
          refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpn_in⟩)
            (fun _ _ _ => rfl) _ ⟨o.1 - 1, Nat.lt_of_lt_of_eq h1 hpn_out.symm⟩ (by dsimp only; rw [hsx_out])).trans ?_
          rw [hpn]; dsimp only [allIn]; rw [if_neg h0, dif_pos h1]
        · have h1' : ¬ o.1 - signXor.numOutputs < prodNeg.numOutputs := by rw [hsx_out, hpn_out]; omega
          rw [dif_neg h1']
          have hpa := hpa_ev ⟨o.1 - 1 - 2 * b, by have := o.isLt; omega⟩
          refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hpa_in⟩)
            (fun _ _ _ => rfl) _ ⟨o.1 - 1 - 2 * b, Nat.lt_of_lt_of_eq (by have := o.isLt; omega) hpa_out.symm⟩
            (by dsimp only; rw [hsx_out, hpn_out])).trans ?_
          rw [hpa]; dsimp only [allIn]; rw [if_neg h0, dif_neg h1]
    let outVec : Fin (2 * b) → Bool := fun o =>
      (mulCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulCircuit_numInputs b)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (mulCircuit_numOutputs b).symm⟩
    have hout_eq : ∀ o : Fin (2 * b), outVec o = if sg then pNeg o else pAbs o := by
      intro o
      have hc : outVec o = (composeCircuit allProd (muxCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
            have hi : i.1 < 1 + 2 * (2 * b) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))
            rw [hall_out]; exact hi⟩)).eval
          (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hall_in⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (muxCircuit_numOutputs (2 * b)).symm⟩ :=
        arithmeticCircuit_eval_congr heq _ _ (fun _ _ _ => rfl) _ _ rfl
      refine hc.trans ((composeCircuit_eval _ _ _ _ _).trans ?_)
      refine (arithmeticCircuit_eval_congr rfl _ (fun i => allIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))⟩)
        (fun i hi _ => ?_) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (muxCircuit_numOutputs (2 * b)).symm⟩ rfl).trans ?_
      · exact hall_ev ⟨i, Nat.lt_of_lt_of_eq hi (muxCircuit_numInputs (2 * b))⟩
      · rw [muxCircuit_eval]
        dsimp only [allIn]
        by_cases hsg : sg
        · simp [hsg]
        · simp [hsg]
          rw [dif_neg (by omega)]
          congr 1; apply Fin.ext; dsimp; omega
    have hout_vec : outVec = fun o : Fin (2 * b) => if sg then pNeg o else pAbs o := funext hout_eq
    have hpabs_nat : bitsToNat pAbs = (bitsToInt a).natAbs * (bitsToInt y).natAbs := by
      have ha_abs := absTwosCircuit_eval b (by omega) a
      have hy_abs := absTwosCircuit_eval b (by omega) y
      have hp := unsignedMulCircuit_eval b (by omega) aAbs yAbs
      let xyAbs : Fin (2 * b) → Bool := fun i => if hi : i.1 < b then aAbs ⟨i.1, hi⟩ else yAbs ⟨i.1 - b, by omega⟩
      have hp_congr : bitsToNat pAbs = bitsToNat (fun o : Fin (2 * b) =>
          (unsignedMulCircuit b).eval (fun i => xyAbs ⟨i.1, Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (unsignedMulCircuit_numOutputs b).symm⟩) :=
        congrArg bitsToNat (funext fun o =>
          arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      rw [hp_congr, hp, ha_abs, hy_abs]
    have hbd_a := bitsToInt_bounds (by omega : 0 < b) a
    have hbd_y := bitsToInt_bounds (by omega : 0 < b) y
    have habs_le_z : ∀ (z : ℤ) (M : ℕ), -(M : ℤ) ≤ z ∧ z ≤ (M : ℤ) → z.natAbs ≤ M := by
      intro z M ⟨hl, hr⟩
      have hcast : (z.natAbs : ℤ) ≤ (M : ℤ) := by
        by_cases hz : 0 ≤ z
        · rw [Int.natAbs_of_nonneg hz]; exact hr
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hz)]; omega
      exact Int.ofNat_le.mp hcast
    have habs_a : (bitsToInt a).natAbs ≤ 2 ^ (b - 1) :=
      habs_le_z (bitsToInt a) (2 ^ (b - 1)) ⟨by exact_mod_cast hbd_a.1, by exact_mod_cast le_of_lt hbd_a.2⟩
    have habs_y : (bitsToInt y).natAbs ≤ 2 ^ (b - 1) :=
      habs_le_z (bitsToInt y) (2 ^ (b - 1)) ⟨by exact_mod_cast hbd_y.1, by exact_mod_cast le_of_lt hbd_y.2⟩
    have hmul_abs : (bitsToInt a).natAbs * (bitsToInt y).natAbs ≤ 2 ^ (2 * b - 2) := by
      calc (bitsToInt a).natAbs * (bitsToInt y).natAbs
          ≤ 2 ^ (b - 1) * 2 ^ (b - 1) := Nat.mul_le_mul habs_a habs_y
        _ = 2 ^ (2 * b - 2) := by rw [← pow_add, show b - 1 + (b - 1) = 2 * b - 2 by omega]
    have hpow_strict : 2 ^ (2 * b - 2) < 2 ^ (2 * b - 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hpabs_lt : bitsToNat pAbs < 2 ^ (2 * b - 1) := lt_of_le_of_lt (by rw [hpabs_nat]; exact hmul_abs) hpow_strict
    have hbd_rhs : -(2 ^ (2 * b - 1) : ℤ) ≤ bitsToInt a * bitsToInt y ∧
        bitsToInt a * bitsToInt y < (2 ^ (2 * b - 1) : ℤ) := by
      have h1 : (bitsToInt a * bitsToInt y).natAbs < 2 ^ (2 * b - 1) := by
        rw [Int.natAbs_mul]; exact lt_of_le_of_lt hmul_abs hpow_strict
      have h1z : ((bitsToInt a * bitsToInt y).natAbs : ℤ) < ((2 ^ (2 * b - 1) : ℕ) : ℤ) := by exact_mod_cast h1
      by_cases h0 : 0 ≤ bitsToInt a * bitsToInt y
      · rw [Int.natAbs_of_nonneg h0] at h1z; push_cast at h1z ⊢; omega
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)] at h1z; push_cast at h1z ⊢; omega
    have hbd_lhs : -(2 ^ (2 * b - 1) : ℤ) ≤ bitsToInt outVec ∧ bitsToInt outVec < (2 ^ (2 * b - 1) : ℤ) :=
      bitsToInt_bounds (by omega) outVec
    have hz_lhs : ((bitsToInt outVec : ℤ) : ZMod (2 ^ (2 * b))) =
        ((bitsToInt a * bitsToInt y : ℤ) : ZMod (2 ^ (2 * b))) := by
      have hmod_o := bitsToInt_emod_eq_bitsToNat (by omega : 0 < 2 * b) outVec
      have ho_z : ((bitsToInt outVec : ℤ) : ZMod (2 ^ (2 * b))) = (bitsToNat outVec : ZMod (2 ^ (2 * b))) := by
        rw [show (bitsToNat outVec : ZMod (2 ^ (2 * b))) = (((bitsToNat outVec : ℕ) : ℤ) : ZMod (2 ^ (2 * b))) from by push_cast; rfl,
          ZMod.intCast_eq_intCast_iff]
        change bitsToInt outVec % (2 ^ (2 * b) : ℤ) = (bitsToNat outVec : ℤ) % (2 ^ (2 * b) : ℤ)
        rw [hmod_o, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow outVec)]
      rw [ho_z, hout_vec]
      have ha_sign : a ⟨b - 1, by omega⟩ = true ↔ bitsToInt a < 0 := by
        by_cases hm : a ⟨b - 1, by omega⟩
        · simp [hm, bitsToInt_msb_true (by omega) a hm]; exact_mod_cast bitsToNat_lt_two_pow a
        · have hf : a ⟨b - 1, by omega⟩ = false := Bool.eq_false_iff.mpr hm
          simp [hf, bitsToInt_msb_false (by omega) a hf]
      have hy_sign : y ⟨b - 1, by omega⟩ = true ↔ bitsToInt y < 0 := by
        by_cases hm : y ⟨b - 1, by omega⟩
        · simp [hm, bitsToInt_msb_true (by omega) y hm]; exact_mod_cast bitsToNat_lt_two_pow y
        · have hf : y ⟨b - 1, by omega⟩ = false := Bool.eq_false_iff.mpr hm
          simp [hf, bitsToInt_msb_false (by omega) y hf]
      by_cases hsg : sg
      · simp only [hsg, ↓reduceIte]
        have hneg_z := negTwosCircuit_eval_zmod (2 * b) (by omega) pAbs
        have hmod_p := bitsToInt_emod_eq_bitsToNat (by omega : 0 < 2 * b) pAbs
        have hp_z : ((bitsToInt pAbs : ℤ) : ZMod (2 ^ (2 * b))) = (bitsToNat pAbs : ZMod (2 ^ (2 * b))) := by
          rw [show (bitsToNat pAbs : ZMod (2 ^ (2 * b))) = (((bitsToNat pAbs : ℕ) : ℤ) : ZMod (2 ^ (2 * b))) from by push_cast; rfl,
            ZMod.intCast_eq_intCast_iff]
          change bitsToInt pAbs % (2 ^ (2 * b) : ℤ) = (bitsToNat pAbs : ℤ) % (2 ^ (2 * b) : ℤ)
          rw [hmod_p, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow pAbs)]
        change (bitsToNat pNeg : ZMod (2 ^ (2 * b))) = _
        rw [show (bitsToNat pNeg : ZMod (2 ^ (2 * b))) = -(bitsToInt pAbs : ZMod (2 ^ (2 * b))) from hneg_z, hp_z, hpabs_nat]
        have hmul_neg : bitsToInt a * bitsToInt y = -(((bitsToInt a).natAbs : ℤ) * ((bitsToInt y).natAbs : ℤ)) := by
          dsimp only [sg] at hsg
          cases ha_m : a ⟨b - 1, by omega⟩ <;> cases hy_m : y ⟨b - 1, by omega⟩ <;> simp [ha_m, hy_m] at hsg
          · have h1 : 0 ≤ bitsToInt a := by
              by_contra hlt; exact absurd (ha_sign.mpr (not_le.mp hlt)) (by simp [ha_m])
            have h2 : bitsToInt y < 0 := hy_sign.mp hy_m
            rw [Int.natAbs_of_nonneg h1, Int.ofNat_natAbs_of_nonpos (le_of_lt h2)]; ring
          · have h1 : bitsToInt a < 0 := ha_sign.mp ha_m
            have h2 : 0 ≤ bitsToInt y := by
              by_contra hlt; exact absurd (hy_sign.mpr (not_le.mp hlt)) (by simp [hy_m])
            rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h1), Int.natAbs_of_nonneg h2]; ring
        rw [hmul_neg, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
      · simp only [hsg, Bool.false_eq_true, ↓reduceIte]
        have hmul_pos : bitsToInt a * bitsToInt y = ((bitsToInt a).natAbs : ℤ) * ((bitsToInt y).natAbs : ℤ) := by
          dsimp only [sg] at hsg
          cases ha_m : a ⟨b - 1, by omega⟩ <;> cases hy_m : y ⟨b - 1, by omega⟩ <;> simp [ha_m, hy_m] at hsg
          · have h1 : 0 ≤ bitsToInt a := by
              by_contra hlt; exact absurd (ha_sign.mpr (not_le.mp hlt)) (by simp [ha_m])
            have h2 : 0 ≤ bitsToInt y := by
              by_contra hlt; exact absurd (hy_sign.mpr (not_le.mp hlt)) (by simp [hy_m])
            rw [Int.natAbs_of_nonneg h1, Int.natAbs_of_nonneg h2]
          · have h1 : bitsToInt a < 0 := ha_sign.mp ha_m
            have h2 : bitsToInt y < 0 := hy_sign.mp hy_m
            rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h1), Int.ofNat_natAbs_of_nonpos (le_of_lt h2)]; ring
        rw [hmul_pos, ← Nat.cast_mul, ← hpabs_nat, Int.cast_natCast]
    have heq_mod : bitsToInt outVec % (2 ^ (2 * b) : ℤ) = (bitsToInt a * bitsToInt y) % (2 ^ (2 * b) : ℤ) :=
      (ZMod.intCast_eq_intCast_iff _ _ (2 ^ (2 * b))).mp hz_lhs
    have hres_eq : bitsToInt ((mulCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulCircuit_numInputs b)⟩)) =
        bitsToInt outVec := bitsToInt_congr (mulCircuit_numOutputs b) _ _ (fun _ _ _ => rfl)
    rw [hres_eq]
    exact int_eq_of_bounds_of_emod_eq (by positivity) hbd_lhs.1 hbd_lhs.2 hbd_rhs.1 hbd_rhs.2
      (by rw [← pow_succ', show 2 * b - 1 + 1 = 2 * b by omega]; exact heq_mod)
  · exact mulCircuit_hasParamDirectGen_param (fun b _ => b) (isLogspaceComputableFn_closure.2.2.1 0)
  · obtain ⟨pabs, hpabs⟩ := absTwosCircuit_size
    obtain ⟨puns, hpuns⟩ := unsignedMulCircuit_size
    obtain ⟨pneg, hpneg⟩ := negTwosCircuit_size
    refine ⟨Polynomial.C 4 * pabs + Polynomial.C 2 * puns + pneg.comp (Polynomial.C 2 * Polynomial.X) + Polynomial.C 30 * (Polynomial.X + Polynomial.C 1), fun b => ?_⟩
    by_cases hb : b = 0
    · subst hb; dsimp only [mulCircuit]; rw [dif_pos rfl, constCircuit_size]; simp
    · dsimp only [mulCircuit]; rw [dif_neg hb]
      simp only [composeCircuit_size, shareParCircuit_size, parCircuit_size, xorBitsCircuit_size,
        wirePermCircuit_size, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
      have h1 := hpabs b
      have h2 := hpuns b
      have h3 := hpneg (2 * b)
      have h4 := muxCircuit_size (2 * b)
      omega
  · obtain ⟨cabs, hcabs⟩ := absTwosCircuit_circuitDepth
    obtain ⟨cuns, hcuns⟩ := unsignedMulCircuit_circuitDepth
    obtain ⟨cneg, hcneg⟩ := negTwosCircuit_circuitDepth
    refine ⟨cabs + cuns + 2 * cneg + 25, fun b => ?_⟩
    by_cases hb : b = 0
    · subst hb; dsimp only [mulCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; simp
    · dsimp only [mulCircuit]; rw [dif_neg hb]
      let absBoth := parCircuit (absTwosCircuit b) (absTwosCircuit b)
      let prodAbs := composeCircuit absBoth (unsignedMulCircuit b) (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (unsignedMulCircuit_numInputs b)
        dsimp only [absBoth]; rw [parCircuit_numOutputs, absTwosCircuit_numOutputs]; omega⟩)
      let prodNeg := composeCircuit prodAbs (negTwosCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * b := Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs (2 * b))
        dsimp only [prodAbs]; rw [composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; exact hi⟩)
      let signXor := composeCircuit (wirePermCircuit (2 * b) 2 fun i =>
        if i.1 = 0 then ⟨b - 1, by omega⟩ else ⟨b + (b - 1), by omega⟩)
        (xorBitsCircuit 1) (fun i => Sum.inr ⟨i.1, by
          rw [wirePermCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq i.2 (xorBitsCircuit_numInputs 1)⟩)
      let prodPair := shareParCircuit prodNeg prodAbs
        (by dsimp only [prodNeg, prodAbs]; rw [composeCircuit_numInputs, composeCircuit_numInputs])
      let allProd := shareParCircuit signXor prodPair (by
        dsimp only [signXor, prodPair, prodNeg, prodAbs, absBoth]
        rw [composeCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
          composeCircuit_numInputs, composeCircuit_numInputs, parCircuit_numInputs, absTwosCircuit_numInputs]; ring)
      change (composeCircuit allProd (muxCircuit (2 * b)) (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 1 + 2 * (2 * b) := Nat.lt_of_lt_of_eq i.2 (muxCircuit_numInputs (2 * b))
        dsimp only [allProd, signXor, prodPair, prodNeg, prodAbs]
        rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, xorBitsCircuit_numOutputs,
          shareParCircuit_numOutputs, composeCircuit_numOutputs, negTwosCircuit_numOutputs,
          composeCircuit_numOutputs, unsignedMulCircuit_numOutputs]; omega⟩)).circuitDepth ≤
        (cabs + cuns + 2 * cneg + 25) * Nat.log 2 (b + 2)
      refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
      have hm := muxCircuit_circuitDepth (2 * b)
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (shareParCircuit_circuitDepth _ _ _) 1) hm) ?_
      have h2b_log : Nat.log 2 (2 * b + 2) ≤ 2 * Nat.log 2 (b + 2) := by
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (b + 2)
        have hlt2 : 2 * b + 2 < 2 ^ (Nat.log 2 (b + 2) + 2) := by
          rw [Nat.pow_add, pow_two]; omega
        have hlog : Nat.log 2 (2 * b + 2) ≤ Nat.log 2 (b + 2) + 1 :=
          Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt2)
        have h1' : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
        omega
      have ha' := hcabs b
      have hu' := hcuns b
      have hn' := (hcneg (2 * b)).trans (Nat.mul_le_mul_left cneg h2b_log)
      have hsx : signXor.circuitDepth ≤ 10 := by
        dsimp only [signXor]
        refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        rw [wirePermCircuit_circuitDepth]
        have hxr := xorBitsCircuit_circuitDepth 1
        omega
      have hpa : prodAbs.circuitDepth ≤
          (absTwosCircuit b).circuitDepth + (unsignedMulCircuit b).circuitDepth + 1 := by
        dsimp only [prodAbs, absBoth]
        refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        have hab := parCircuit_circuitDepth (absTwosCircuit b) (absTwosCircuit b)
        omega
      have hpn : prodNeg.circuitDepth ≤
          (absTwosCircuit b).circuitDepth + (unsignedMulCircuit b).circuitDepth + (negTwosCircuit (2 * b)).circuitDepth + 2 := by
        dsimp only [prodNeg]
        refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        omega
      have hsp2 : prodPair.circuitDepth ≤
          (absTwosCircuit b).circuitDepth + (unsignedMulCircuit b).circuitDepth + (negTwosCircuit (2 * b)).circuitDepth + 2 := by
        dsimp only [prodPair]
        exact (shareParCircuit_circuitDepth _ _ _).trans (max_le hpn (by omega))
      have hmax : max signXor.circuitDepth prodPair.circuitDepth ≤
          (absTwosCircuit b).circuitDepth + (unsignedMulCircuit b).circuitDepth + (negTwosCircuit (2 * b)).circuitDepth + 10 :=
        max_le (hsx.trans (by omega)) (hsp2.trans (by omega))
      have hlog1 : 1 ≤ Nat.log 2 (b + 2) := Nat.log_pos (by norm_num) (by omega)
      have hbound : cabs * Nat.log 2 (b + 2) + cuns * Nat.log 2 (b + 2) + cneg * (2 * Nat.log 2 (b + 2)) + 25 ≤
          (cabs + cuns + 2 * cneg + 25) * Nat.log 2 (b + 2) := by nlinarith
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hmax 1) (le_refl 6)) ?_
      omega

lemma nat_poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma isLogspaceComputableFn_max_loc {k : ℕ}
    (f g : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => max (f n p) (g n p) :=
  isLogspaceComputableFn_congr (fun n p => by
    by_cases h : f n p ≤ g n p
    · rw [Nat.max_eq_right h, if_pos h]
    · rw [Nat.max_eq_left (Nat.le_of_not_le h), if_neg h])
    (isLogspaceComputableFn_ifLe f g g f hf hg hg hf)

private lemma mulTruncCircuit_eval_zmod (w : ℕ) (hw : 2 ≤ w) (x : Fin (2 * w) → Bool) :
    ((bitsToInt (fun o : Fin w =>
      (mulTruncCircuit w).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulTruncCircuit_numInputs w)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (mulTruncCircuit_numOutputs w).symm⟩) : ℤ) : ZMod (2 ^ w)) =
      ((bitsToInt (fun i : Fin w => x ⟨i.1, by omega⟩) : ℤ) : ZMod (2 ^ w)) *
        ((bitsToInt (fun i : Fin w => x ⟨w + i.1, by omega⟩) : ℤ) : ZMod (2 ^ w)) := by
  let out2 : Fin (2 * w) → Bool := fun o =>
    (mulCircuit w).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulCircuit_numInputs w)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (mulCircuit_numOutputs w).symm⟩
  let outW : Fin w → Bool := fun o =>
    (mulTruncCircuit w).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (mulTruncCircuit_numInputs w)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (mulTruncCircuit_numOutputs w).symm⟩
  have hout_eq : outW = fun o : Fin w => out2 ⟨o.1, by omega⟩ := by
    funext o
    dsimp only [outW, mulTruncCircuit]
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [composeCircuit_numInputs, mulCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (by rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])⟩ rfl).trans ?_
    refine (composeCircuit_eval (mulCircuit w) _ _ _ _).trans ?_
    let wpIn : Fin (2 * w) → Bool := out2
    refine (arithmeticCircuit_eval_congr rfl _ (fun i => wpIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)
      (fun _ _ _ => by dsimp only [wpIn, out2]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      _ ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
    exact wirePermCircuit_eval_fin (2 * w) w _ wpIn o
  have hmodW := bitsToInt_emod_eq_bitsToNat (by omega : 0 < w) outW
  have hzW : ((bitsToInt outW : ℤ) : ZMod (2 ^ w)) = (bitsToNat outW : ZMod (2 ^ w)) := by
    rw [← Int.cast_natCast (bitsToNat outW)]
    exact (ZMod.intCast_eq_intCast_iff (bitsToInt outW) (bitsToNat outW : ℤ) (2 ^ w)).mpr
      (by push_cast [Int.ModEq]; rw [hmodW, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow outW)])
  have htrunc : bitsToNat outW = bitsToNat out2 % 2 ^ w := by
    rw [hout_eq]; exact bitsToNat_trunc (by omega : w ≤ 2 * w) out2
  have hz_mod : ((bitsToNat out2 % 2 ^ w : ℕ) : ZMod (2 ^ w)) = (bitsToNat out2 : ZMod (2 ^ w)) :=
    (ZMod.natCast_eq_natCast_iff _ _ (2 ^ w)).mpr (Nat.mod_modEq (bitsToNat out2) (2 ^ w))
  have hz2 : (bitsToNat out2 : ZMod (2 ^ w)) = ((bitsToInt out2 : ℤ) : ZMod (2 ^ w)) := by
    have hmod2 := bitsToInt_emod_eq_bitsToNat (by omega : 0 < 2 * w) out2
    have hdvd : (2 ^ w : ℤ) ∣ (2 ^ (2 * w) : ℤ) := ⟨2 ^ w, by rw [← pow_add, two_mul]⟩
    have hmod' := congrArg (· % (2 ^ w : ℤ)) hmod2
    rw [Int.emod_emod_of_dvd _ hdvd] at hmod'
    rw [← Int.cast_natCast (bitsToNat out2)]
    exact (ZMod.intCast_eq_intCast_iff (bitsToNat out2 : ℤ) (bitsToInt out2) (2 ^ w)).mpr hmod'.symm
  have hmul := mulCircuit_correct_and_uniform.1 w x hw
  have hmul_out2 : bitsToInt out2 =
      bitsToInt (fun i : Fin w => x ⟨i.1, by omega⟩) * bitsToInt (fun i : Fin w => x ⟨w + i.1, by omega⟩) :=
    (bitsToInt_congr (mulCircuit_numOutputs w) _ out2 (fun _ _ _ => rfl)).symm.trans hmul
  change ((bitsToInt outW : ℤ) : ZMod (2 ^ w)) = _
  rw [hzW, htrunc, hz_mod, hz2, hmul_out2]
  push_cast
  rfl

lemma mulTruncCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => mulTruncCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hmul := mulCircuit_hasParamDirectGen_param w hw
  have hw2 : IsLogspaceComputableFn k fun n p => 2 * w n p := cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) hw
  have hwp : HasParamDirectCircuitGen k (fun n p => wirePermCircuit (2 * w n p) (w n p) fun i => ⟨i.1, by omega⟩) :=
    wirePermCircuit_hasParamDirectGen (fun n p => 2 * w n p) w _ hw2 hw
      (isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
        (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k)) (isLogspaceComputableFn_weakenLast hw)
          (cl.2.1 (k + 1) (Fin.last k)) (cl.1 (k + 1) 0)))
  exact hasParamDirectCircuitGen_congr_loc (fun n p => rfl)
    (composeCircuit_inr_id_loc _ _ hmul hwp (fun n p i => by
      have hi : i.1 < 2 * w n p := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      rw [mulCircuit_numOutputs]; exact hi))

private lemma mulTruncCircuit_size :
    ∃ p : Polynomial ℕ, ∀ w, (mulTruncCircuit w).size ≤ p.eval w := by
  obtain ⟨p, hp⟩ := mulCircuit_correct_and_uniform.2.2.1
  refine ⟨p + Polynomial.X, fun w => ?_⟩
  dsimp only [mulTruncCircuit]
  rw [composeCircuit_size, wirePermCircuit_size]
  have := hp w
  simp only [Polynomial.eval_add, Polynomial.eval_X]
  omega

private lemma mulTruncCircuit_circuitDepth :
    ∃ c : ℕ, ∀ w, (mulTruncCircuit w).circuitDepth ≤ c * Nat.log 2 (w + 2) := by
  obtain ⟨c, hc⟩ := mulCircuit_correct_and_uniform.2.2.2
  refine ⟨c + 1, fun w => ?_⟩
  dsimp only [mulTruncCircuit]
  refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth, add_zero]
  have hw1 : 1 ≤ Nat.log 2 (w + 2) := Nat.log_pos (by norm_num) (by omega)
  have := hc w
  nlinarith

def iterMulCircuitNZ (m b : ℕ) (_hm0 : m ≠ 0) (hb0 : b ≠ 0) : BoolCircuit :=
  let w := max (m * b) 2
  let oneId : Fin w → Bool := fun i => decide (i.1 = 0)
  let signExt := wirePermCircuit (m * b) (m * w) fun i =>
    let k := i.1 / w
    let loc := i.1 % w
    have hk : k < m := div_lt_of_lt_mul_left i.2
    if hloc : loc < b then ⟨k * b + loc, mul_add_lt_mul_left hk hloc⟩
    else ⟨k * b + (b - 1),
      mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩
  let tree := binaryTreeCombineCircuit m w (mulTruncCircuit w)
    (mulTruncCircuit_numInputs w) (mulTruncCircuit_numOutputs w) oneId
  composeCircuit signExt tree (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < m * w := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [signExt]; rw [wirePermCircuit_numOutputs]; exact hi⟩)

lemma iterMulCircuit_nz_congr {m₁ m₂ b₁ b₂ : ℕ} (hm : m₁ = m₂) (hb : b₁ = b₂)
    (hm1 : m₁ ≠ 0) (hb1 : b₁ ≠ 0) :
    iterMulCircuitNZ m₁ b₁ hm1 hb1 = iterMulCircuit m₂ b₂ := by
  subst hm; subst hb; dsimp only [iterMulCircuit, iterMulCircuitNZ]; rw [dif_neg hm1, dif_neg hb1]

lemma iterMulCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun m a => iterMulCircuit m (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let mFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => m
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let wFn : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => max (m * a 0) 2
  have hmFn : IsLogspaceComputableFn 1 mFn := cl.2.2.1 1
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hwFn : IsLogspaceComputableFn 1 wFn :=
    isLogspaceComputableFn_max_loc _ _ (cl.2.2.2.2.2.1 1 _ _ hmFn hbFn) (cl.1 1 2)
  let oneIdFn : ∀ m a, Fin (wFn m a) → Bool := fun _ _ i => decide (i.1 = 0)
  have hconst : HasParamDirectCircuitGen 1 (fun m a => constCircuit 0 (wFn m a) (oneIdFn m a)) := by
    refine constCircuit_hasParamDirectGen (fun _ _ => 0) wFn oneIdFn (cl.1 1 0) hwFn ?_
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc (cl.2.1 2 (Fin.last 1)) (isLogspaceComputableFn_weakenLast hwFn)
        (ifEqI_loc (cl.2.1 2 (Fin.last 1)) (cl.1 2 0) (cl.1 2 1) (cl.1 2 0))
        (cl.1 2 0))
    dsimp only [oneIdFn]
    change (if h : a 1 < wFn n fun i => a i.castSucc then if decide (a 1 = 0) = true then 1 else 0 else 0) =
      if a 1 < wFn n fun i => a i.castSucc then if a 1 = 0 then 1 else 0 else 0
    by_cases hlt : a 1 < wFn n fun i => a i.castSucc
    · by_cases h0 : a 1 = 0 <;> simp [hlt, h0]
    · simp [hlt]
  let mNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun m _ => if m = 0 then 1 else m
  let bNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => if a 0 = 0 then 1 else a 0
  have hmNZ : IsLogspaceComputableFn 1 mNZ := cl.2.2.2.2.2.2.2.2.2.1 1 mFn mFn (fun _ _ => 1) hmFn hmFn (cl.1 1 1)
  have hbNZ : IsLogspaceComputableFn 1 bNZ := cl.2.2.2.2.2.2.2.2.2.1 1 bFn bFn (fun _ _ => 1) hbFn hbFn (cl.1 1 1)
  have hmNZ_ne : ∀ m a, mNZ m a ≠ 0 := fun m a => by dsimp only [mNZ]; split_ifs <;> omega
  have hbNZ_ne : ∀ m a, bNZ m a ≠ 0 := fun m a => by dsimp only [bNZ]; split_ifs <;> omega
  let wNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun m a => max (mNZ m a * bNZ m a) 2
  have hwNZ : IsLogspaceComputableFn 1 wNZ :=
    isLogspaceComputableFn_max_loc _ _ (cl.2.2.2.2.2.1 1 _ _ hmNZ hbNZ) (cl.1 1 2)
  have hmb : IsLogspaceComputableFn 1 fun m a => mNZ m a * bNZ m a := cl.2.2.2.2.2.1 1 _ _ hmNZ hbNZ
  have hmw : IsLogspaceComputableFn 1 fun m a => mNZ m a * wNZ m a := cl.2.2.2.2.2.1 1 _ _ hmNZ hwNZ
  have hsignExt : HasParamDirectCircuitGen 1 (fun m a =>
      wirePermCircuit (mNZ m a * bNZ m a) (mNZ m a * wNZ m a) fun i =>
        let k := i.1 / wNZ m a
        let loc := i.1 % wNZ m a
        have hk : k < mNZ m a := div_lt_of_lt_mul_left i.isLt
        if hloc : loc < bNZ m a then ⟨k * bNZ m a + loc, mul_add_lt_mul_left hk hloc⟩
        else ⟨k * bNZ m a + (bNZ m a - 1),
          mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero (hbNZ_ne m a)) Nat.zero_lt_one)⟩) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ hmb hmw ?_
    let bNZ' : ℕ → (Fin 2 → ℕ) → ℕ := fun m a => bNZ m fun i => a i.castSucc
    let wNZ' : ℕ → (Fin 2 → ℕ) → ℕ := fun m a => wNZ m fun i => a i.castSucc
    let idxFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
    have hbNZ' : IsLogspaceComputableFn 2 bNZ' := isLogspaceComputableFn_weakenLast hbNZ
    have hwNZ' : IsLogspaceComputableFn 2 wNZ' := isLogspaceComputableFn_weakenLast hwNZ
    have hmw' : IsLogspaceComputableFn 2 fun m a => (mNZ m fun i => a i.castSucc) * wNZ' m a :=
      isLogspaceComputableFn_weakenLast hmw
    have hidx : IsLogspaceComputableFn 2 idxFn := cl.2.1 2 (Fin.last 1)
    let kFn : ℕ → (Fin 2 → ℕ) → ℕ := fun m a => if wNZ' m a = 0 then 0 else idxFn m a / wNZ' m a
    let locFn : ℕ → (Fin 2 → ℕ) → ℕ := fun m a => if wNZ' m a = 0 then 0 else idxFn m a % wNZ' m a
    have hkFn : IsLogspaceComputableFn 2 kFn := cl.2.2.2.2.2.2.1 2 _ _ hidx hwNZ'
    have hlocFn : IsLogspaceComputableFn 2 locFn := cl.2.2.2.2.2.2.2.1 2 _ _ hidx hwNZ'
    have hbr1 : IsLogspaceComputableFn 2 fun m a => kFn m a * bNZ' m a + locFn m a :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hkFn hbNZ') hlocFn
    have hbr2 : IsLogspaceComputableFn 2 fun m a => kFn m a * bNZ' m a + (bNZ' m a - 1) :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hkFn hbNZ') (cl.2.2.2.2.1 2 _ _ hbNZ' (cl.1 2 1))
    refine isLogspaceComputableFn_congr (fun m a => ?_)
      (ifLtI_loc hidx hmw' (ifLtI_loc hlocFn hbNZ' hbr1 hbr2) (cl.1 2 0))
    dsimp only [idxFn, kFn, locFn, bNZ', wNZ', wNZ]
    have hw_ne : max (mNZ m (fun i => a i.castSucc) * bNZ m (fun i => a i.castSucc)) 2 ≠ 0 := by omega
    by_cases hlt : a (Fin.last 1) < mNZ m (fun i => a i.castSucc) * max (mNZ m (fun i => a i.castSucc) * bNZ m (fun i => a i.castSucc)) 2
    · rw [dif_pos hlt, if_pos hlt]
      simp only [hw_ne, ↓reduceIte]
      by_cases hloc : a (Fin.last 1) % max (mNZ m (fun i => a i.castSucc) * bNZ m (fun i => a i.castSucc)) 2 < bNZ m (fun i => a i.castSucc)
      · rw [dif_pos hloc, if_pos hloc]
      · rw [dif_neg hloc, if_neg hloc]
    · rw [dif_neg hlt, if_neg hlt]
  have htree : HasParamDirectCircuitGen 1 (fun m a =>
      binaryTreeCombineCircuit (mNZ m a) (wNZ m a) (mulTruncCircuit (wNZ m a))
        (mulTruncCircuit_numInputs (wNZ m a)) (mulTruncCircuit_numOutputs (wNZ m a))
        (fun i => decide (i.1 = 0))) := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 1 mNZ wNZ (fun m a => mulTruncCircuit (wNZ m a))
      (fun m a => mulTruncCircuit_numInputs (wNZ m a)) (fun m a => mulTruncCircuit_numOutputs (wNZ m a))
      (fun _ _ i => decide (i.1 = 0)) hmNZ hwNZ (mulTruncCircuit_hasParamDirectGen_param wNZ hwNZ) ?_
    refine isLogspaceComputableFn_congr (fun m a => ?_)
      (ifLtI_loc (cl.2.1 2 (Fin.last 1)) (isLogspaceComputableFn_weakenLast hwNZ)
        (ifEqI_loc (cl.2.1 2 (Fin.last 1)) (cl.1 2 0) (cl.1 2 1) (cl.1 2 0))
        (cl.1 2 0))
    dsimp only
    change (if h : a 1 < wNZ m fun i => a i.castSucc then if decide (a 1 = 0) = true then 1 else 0 else 0) =
      if a 1 < wNZ m fun i => a i.castSucc then if a 1 = 0 then 1 else 0 else 0
    by_cases hlt : a 1 < wNZ m fun i => a i.castSucc
    · by_cases h0 : a 1 = 0 <;> simp [hlt, h0]
    · simp [hlt]
  have hnzCore : HasParamDirectCircuitGen 1 (fun m a => iterMulCircuitNZ (mNZ m a) (bNZ m a) (hmNZ_ne m a) (hbNZ_ne m a)) := by
    dsimp only [iterMulCircuitNZ]
    refine composeCircuit_inr_id_loc _ _ hsignExt htree (fun m a i => ?_)
    have hi : i.1 < mNZ m a * wNZ m a := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    rw [wirePermCircuit_numOutputs]; exact hi
  refine hasParamDirectCircuitGen_congr_loc (fun m a => ?_)
    (hasParamDirectCircuitGen_ite mFn _ _ hmFn hconst (hasParamDirectCircuitGen_ite bFn _ _ hbFn hconst hnzCore))
  by_cases hm0 : mFn m a = 0
  · rw [if_pos hm0]; dsimp only [iterMulCircuit, mFn, bFn, wFn, oneIdFn] at hm0 ⊢; rw [dif_pos hm0]
  · rw [if_neg hm0]
    by_cases hb0 : bFn m a = 0
    · rw [if_pos hb0]; dsimp only [iterMulCircuit, mFn, bFn, wFn, oneIdFn] at hm0 hb0 ⊢; rw [dif_neg hm0, dif_pos hb0]
    · rw [if_neg hb0]
      exact iterMulCircuit_nz_congr (by dsimp only [mNZ, mFn] at hm0 ⊢; rw [if_neg hm0])
        (by dsimp only [bNZ, bFn] at hb0 ⊢; rw [if_neg hb0]) (hmNZ_ne m a) (hbNZ_ne m a)

/-- `iterMulCircuit m b` computes the exact signed product of `m` `b`-bit integers in `max(m * b, 2)`
two's-complement bits in `O(log m · log(m · b))` depth and `HasParamDirectCircuitGen 1`.
*Proof hint*: Induction on the balanced binary tree levels using `mulCircuit_correct_and_uniform`;
each operand has `|val| ≤ 2^{b-1}`, so the product has `|prod| ≤ 2^{m(b-1)} < 2^{mb - 1}` (fits!). -/
lemma iterMulCircuit_correct_and_uniform :
    (∀ m b (x : Fin (m * b) → Bool),
      2 ≤ b →
      bitsToInt ((iterMulCircuit m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterMulCircuit_numInputs m b)⟩)) =
        ∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.2 i.2⟩)) ∧
    HasParamDirectCircuitGen 1 (fun m a => iterMulCircuit m (a 0)) ∧
    (∃ p : Polynomial ℕ, ∀ m b, (iterMulCircuit m b).size ≤ p.eval (m * b + m + b)) ∧
    (∃ c : ℕ, ∀ m b, (iterMulCircuit m b).circuitDepth ≤
      c * Nat.log 2 (m + 2) * Nat.log 2 (m * b + 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m b x hb
    by_cases hm0 : m = 0
    · subst hm0
      have hw0 : max (0 * b) 2 = 2 := by simp
      have hc0 : iterMulCircuit 0 b = constCircuit 0 2 (fun i => decide (i.1 = 0)) := by
        dsimp only [iterMulCircuit]; rw [dif_pos rfl, hw0]
      let out2 : Fin 2 → Bool := fun o =>
        (iterMulCircuit 0 b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterMulCircuit_numInputs 0 b)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (by rw [iterMulCircuit_numOutputs, hw0])⟩
      have hout_id : out2 = fun i => decide (i.1 = 0) := by
        funext i
        dsimp only [out2]
        refine (arithmeticCircuit_eval_congr hc0 _ (fun _ => false)
          (fun _ h _ => by rw [iterMulCircuit_numInputs, zero_mul] at h; exact absurd h (Nat.not_lt_zero _))
          _ ⟨i.1, Nat.lt_of_lt_of_eq i.isLt (constCircuit_numOutputs 0 2 _).symm⟩ rfl).trans ?_
        exact constCircuit_eval 0 2 (fun i => decide (i.1 = 0)) _ _
      have hmsb : out2 ⟨1, by omega⟩ = false := by rw [hout_id]; rfl
      have hnat : bitsToNat out2 = 1 := by rw [hout_id]; unfold bitsToNat; rw [Fin.sum_univ_two]; decide
      have hint := bitsToInt_msb_false (by omega : 0 < 2) out2 hmsb
      rw [hnat] at hint
      have hres := (bitsToInt_congr (by rw [iterMulCircuit_numOutputs, hw0] : (iterMulCircuit 0 b).numOutputs = 2)
        _ out2 (fun _ _ _ => rfl)).trans hint
      rw [Fin.prod_univ_zero]
      exact hres
    · have hb0 : b ≠ 0 := by omega
      let w := max (m * b) 2
      have hw2 : 2 ≤ w := le_max_right _ _
      have hbw : b ≤ w := le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hm0)) (le_max_left _ _)
      let oneId : Fin w → Bool := fun i => decide (i.1 = 0)
      let signExt := wirePermCircuit (m * b) (m * w) fun i =>
        let k := i.1 / w
        let loc := i.1 % w
        have hk : k < m := div_lt_of_lt_mul_left i.isLt
        if hloc : loc < b then ⟨k * b + loc, mul_add_lt_mul_left hk hloc⟩
        else ⟨k * b + (b - 1),
          mul_add_lt_mul_left hk (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩
      let tree := binaryTreeCombineCircuit m w (mulTruncCircuit w)
        (mulTruncCircuit_numInputs w) (mulTruncCircuit_numOutputs w) oneId
      have heq : iterMulCircuit m b = composeCircuit signExt tree (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < m * w := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
          dsimp only [signExt]; rw [wirePermCircuit_numOutputs]; exact hi⟩) := by
        dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_neg hb0]
      let extIn : Fin (m * w) → Bool := fun i =>
        let k := i.1 / w
        let loc := i.1 % w
        have hk : k < m := div_lt_of_lt_mul_left i.isLt
        if hloc : loc < b then x ⟨k * b + loc, mul_add_lt_mul_left hk hloc⟩
        else x ⟨k * b + (b - 1), mul_add_lt_mul_left hk (by omega)⟩
      let outVec : Fin w → Bool := fun o =>
        (iterMulCircuit m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterMulCircuit_numInputs m b)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (iterMulCircuit_numOutputs m b).symm⟩
      have hout_tree : outVec = fun o : Fin w =>
          tree.eval (fun i => extIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _).symm⟩ := by
        funext o
        have hc : outVec o = (composeCircuit signExt tree (fun i => Sum.inr ⟨i.1, by
              have hi : i.1 < m * w := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
              dsimp only [signExt]; rw [wirePermCircuit_numOutputs]; exact hi⟩)).eval
            (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by dsimp only [signExt]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.isLt (by rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])⟩ :=
          arithmeticCircuit_eval_congr heq _ _ (fun _ _ _ => rfl) _ _ rfl
        refine hc.trans ((composeCircuit_eval signExt tree _ _ _).trans ?_)
        refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
        dsimp only
        have hi_mw : i < m * w := Nat.lt_of_lt_of_eq hi (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
        refine (arithmeticCircuit_eval_congr rfl _ (fun a => x ⟨a.1, Nat.lt_of_lt_of_eq a.2 (wirePermCircuit_numInputs _ _ _)⟩)
          (fun _ _ _ => rfl) _ ⟨i, Nat.lt_of_lt_of_eq hi_mw (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
        refine (wirePermCircuit_eval_fin (m * b) (m * w) _ x ⟨i, hi_mw⟩).trans ?_
        dsimp only [extIn]
        split_ifs <;> rfl
      let inv : (Fin w → Bool) → ZMod (2 ^ w) := fun v => ((bitsToInt v : ℤ) : ZMod (2 ^ w))
      have h_id : inv oneId = 1 := by
        dsimp only [inv]
        have hmsb : oneId ⟨w - 1, by omega⟩ = false := by dsimp only [oneId]; simp [show w - 1 ≠ 0 by omega]
        have hnat : bitsToNat oneId = 1 := by
          unfold bitsToNat
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · dsimp only [oneId]; simp
          · intro j _ hj; dsimp only [oneId]
            have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
            simp [hj0]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [bitsToInt_msb_false (by omega : 0 < w) oneId hmsb, hnat]
        norm_num
      have htree_z := binaryTreeCombineCircuit_eval_hom m w (mulTruncCircuit w)
        (mulTruncCircuit_numInputs w) (mulTruncCircuit_numOutputs w) oneId inv h_id
        (fun v => mulTruncCircuit_eval_zmod w hw2 v)
        (fun i => extIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
      have hz_out : ((bitsToInt outVec : ℤ) : ZMod (2 ^ w)) =
          (List.ofFn fun k : Fin m =>
            inv (fun j => extIn ⟨k.1 * w + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩)).prod := by
        rw [hout_tree]
        exact htree_z
      rw [List.prod_ofFn] at hz_out
      have hterm_z : ∀ k : Fin m,
          inv (fun j => extIn ⟨k.1 * w + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩) =
            ((bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) : ℤ) : ZMod (2 ^ w)) := by
        intro k
        let extk : Fin w → Bool := fun j => extIn ⟨k.1 * w + j.1, mul_add_lt_mul_left k.isLt j.isLt⟩
        let opk : Fin b → Bool := fun i => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩
        have hext_eq : extk = fun j : Fin w =>
            if h : j.1 < b then opk ⟨j.1, h⟩ else opk ⟨b - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
          funext j
          dsimp only [extk, extIn, opk]
          have hdiv : (k.1 * w + j.1) / w = k.1 := by
            rw [mul_comm k.1 w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
          have hmod : (k.1 * w + j.1) % w = j.1 := by
            rw [mul_comm k.1 w, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          simp only [hdiv, hmod]
        have hmodk := bitsToInt_emod_eq_bitsToNat (by omega : 0 < w) extk
        have hzk : ((bitsToInt extk : ℤ) : ZMod (2 ^ w)) = (bitsToNat extk : ZMod (2 ^ w)) := by
          rw [← Int.cast_natCast (bitsToNat extk)]
          exact (ZMod.intCast_eq_intCast_iff (bitsToInt extk) (bitsToNat extk : ℤ) (2 ^ w)).mpr
            (by push_cast [Int.ModEq]; rw [hmodk, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow extk)])
        dsimp only [inv]
        rw [hzk, hext_eq]
        exact signExt_bitsToNat_zmod (by omega : 1 ≤ b) hbw opk
      have hz_rhs : ((bitsToInt outVec : ℤ) : ZMod (2 ^ w)) =
          ((∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩) : ℤ) : ZMod (2 ^ w)) := by
        rw [hz_out]
        simp_rw [hterm_z]
        push_cast
        rfl
      have heq_mod : bitsToInt outVec % (2 ^ w : ℤ) =
          (∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)) % (2 ^ w : ℤ) :=
        (ZMod.intCast_eq_intCast_iff _ _ (2 ^ w)).mp hz_rhs
      have hbd_lhs := bitsToInt_bounds (by omega : 0 < w) outVec
      have hbd_rhs : -(2 ^ (w - 1) : ℤ) ≤
            (∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)) ∧
          (∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)) < (2 ^ (w - 1) : ℤ) := by
        by_cases hm1 : m = 1
        · subst hm1
          rw [Fin.prod_univ_one]
          have h1 := bitsToInt_bounds (by omega : 0 < b) (fun i : Fin b => x ⟨0 * b + i.1, mul_add_lt_mul_left (by omega) i.isLt⟩)
          have hpow : (2 ^ (b - 1) : ℤ) ≤ (2 ^ (w - 1) : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
          exact ⟨le_trans (neg_le_neg hpow) h1.1, lt_of_lt_of_le h1.2 hpow⟩
        · have hm2 : 2 ≤ m := by omega
          have hprod_abs : ∀ (s : Finset (Fin m)) (g : Fin m → ℤ),
              (∏ k ∈ s, g k).natAbs = ∏ k ∈ s, (g k).natAbs := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => rw [Finset.prod_insert ha, Int.natAbs_mul, ih, Finset.prod_insert ha]
          let P : ℤ := ∏ k : Fin m, bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)
          have habs_le : P.natAbs ≤ 2 ^ (m * (b - 1)) := by
            dsimp only [P]
            rw [hprod_abs]
            have hle_each : ∀ k ∈ (Finset.univ : Finset (Fin m)),
                (bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)).natAbs ≤ 2 ^ (b - 1) := by
              intro k _
              let z := bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)
              have hk := bitsToInt_bounds (by omega : 0 < b) (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)
              have hz_le : (z.natAbs : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by
                by_cases hz : 0 ≤ z
                · rw [Int.natAbs_of_nonneg hz]; exact le_of_lt hk.2
                · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hz)]; linarith [hk.1]
              exact Int.ofNat_le.mp (by simpa only [z, Nat.cast_pow, Nat.cast_ofNat] using hz_le)
            calc (∏ k : Fin m, (bitsToInt (fun i : Fin b => x ⟨k.1 * b + i.1, mul_add_lt_mul_left k.isLt i.isLt⟩)).natAbs)
                ≤ ∏ _k : Fin m, 2 ^ (b - 1) := Finset.prod_le_prod' hle_each
              _ = (2 ^ (b - 1)) ^ m := by simp
              _ = 2 ^ (m * (b - 1)) := by rw [← pow_mul, mul_comm]
          have hexp_lt : m * (b - 1) < w - 1 := by
            have hm_b : m * (b - 1) + m = m * b := by
              calc m * (b - 1) + m = m * ((b - 1) + 1) := by ring
                _ = m * b := by rw [Nat.sub_add_cancel (by omega)]
            have hmb_le_w : m * b ≤ w := le_max_left _ _
            omega
          have hlt_pow : P.natAbs < 2 ^ (w - 1) :=
            lt_of_le_of_lt habs_le (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
          have hP_z : (P.natAbs : ℤ) < (2 ^ (w - 1) : ℤ) := by exact_mod_cast hlt_pow
          constructor
          · by_cases hP : 0 ≤ P
            · have : (0 : ℤ) ≤ (2 ^ (w - 1) : ℤ) := by positivity
              linarith
            · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hP)] at hP_z; linarith
          · by_cases hP : 0 ≤ P
            · rw [Int.natAbs_of_nonneg hP] at hP_z; exact hP_z
            · have : (0 : ℤ) < (2 ^ (w - 1) : ℤ) := by positivity
              linarith
      have hres_eq : bitsToInt ((iterMulCircuit m b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterMulCircuit_numInputs m b)⟩)) =
          bitsToInt outVec := bitsToInt_congr (iterMulCircuit_numOutputs m b) _ _ (fun _ _ _ => rfl)
      rw [hres_eq]
      exact int_eq_of_bounds_of_emod_eq (by positivity) hbd_lhs.1 hbd_lhs.2 hbd_rhs.1 hbd_rhs.2
        (by rw [← pow_succ', show w - 1 + 1 = w by omega]; exact heq_mod)
  · exact iterMulCircuit_hasParamDirectGen
  · obtain ⟨pt, hpt⟩ := mulTruncCircuit_size
    refine ⟨(Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 2) +
        Polynomial.C 2 * Polynomial.X * (pt.comp (Polynomial.X + Polynomial.C 2) + Polynomial.C 1) +
        Polynomial.C 2 * (Polynomial.X + Polynomial.C 2), fun m b => ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; dsimp only [iterMulCircuit]; rw [dif_pos rfl, constCircuit_size]
      simp only [Nat.zero_mul, Nat.zero_add, max_eq_right (Nat.zero_le 2), Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
      have : 2 ≤ (b + 2) * (b + 2) := by nlinarith
      omega
    · by_cases hb0 : b = 0
      · subst hb0; dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_pos rfl, constCircuit_size]
        simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, max_eq_right (Nat.zero_le 2),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        have : 2 ≤ (m + 2) * (m + 2) := by nlinarith
        omega
      · dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_neg hb0]
        rw [composeCircuit_size, wirePermCircuit_size]
        have htree := binaryTreeCombineCircuit_size m (max (m * b) 2) (mulTruncCircuit (max (m * b) 2))
          (mulTruncCircuit_numInputs _) (mulTruncCircuit_numOutputs _) (fun i => decide (i.1 = 0))
        let N := m * b + m + b
        have hmN : m ≤ N := by dsimp only [N]; omega
        have hwN : max (m * b) 2 ≤ N + 2 := by dsimp only [N]; omega
        have ht_le : (mulTruncCircuit (max (m * b) 2)).size ≤ pt.eval (N + 2) :=
          (hpt _).trans (nat_poly_eval_mono pt hwN)
        have hmax_le : max (mulTruncCircuit (max (m * b) 2)).size 1 ≤ pt.eval (N + 2) + 1 :=
          max_le (le_trans ht_le (Nat.le_succ _)) (Nat.le_add_left 1 _)
        have hmw : m * max (m * b) 2 ≤ (N + 2) * (N + 2) := Nat.mul_le_mul (le_trans hmN (Nat.le_add_right N 2)) hwN
        have h2mt : 2 * m * max (mulTruncCircuit (max (m * b) 2)).size 1 ≤ 2 * N * (pt.eval (N + 2) + 1) := by
          calc 2 * m * max (mulTruncCircuit (max (m * b) 2)).size 1
              ≤ 2 * N * max (mulTruncCircuit (max (m * b) 2)).size 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmN)
            _ ≤ 2 * N * (pt.eval (N + 2) + 1) := Nat.mul_le_mul_left _ hmax_le
        dsimp only [N] at hmw h2mt hwN
        have hw2 : 2 * max (m * b) 2 ≤ 2 * (m * b + m + b + 2) := by omega
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
  · obtain ⟨ct, hct⟩ := mulTruncCircuit_circuitDepth
    refine ⟨6 * ct + 4, fun m b => ?_⟩
    by_cases hm0 : m = 0
    · subst hm0; dsimp only [iterMulCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; simp
    · by_cases hb0 : b = 0
      · subst hb0; dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_pos rfl, constCircuit_circuitDepth]; simp
      · dsimp only [iterMulCircuit]; rw [dif_neg hm0, dif_neg hb0]
        refine Nat.le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        rw [wirePermCircuit_circuitDepth, zero_add]
        have htree := binaryTreeCombineCircuit_circuitDepth m (max (m * b) 2) (mulTruncCircuit (max (m * b) 2))
          (mulTruncCircuit_numInputs _) (mulTruncCircuit_numOutputs _) (fun i => decide (i.1 = 0))
        have hw_log : Nat.log 2 (max (m * b) 2 + 2) ≤ 3 * Nat.log 2 (m * b + 2) := by
          have hle : max (m * b) 2 + 2 ≤ 4 * (m * b + 2) := by omega
          have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m * b + 2)
          have hmul : 4 * (m * b + 2) < 2 ^ (Nat.log 2 (m * b + 2) + 3) := by
            rw [pow_succ'] at hlt
            rw [Nat.pow_add]; norm_num; omega
          have hlog : Nat.log 2 (max (m * b) 2 + 2) ≤ Nat.log 2 (m * b + 2) + 2 :=
            Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (lt_of_le_of_lt hle hmul))
          have h1 : 1 ≤ Nat.log 2 (m * b + 2) := Nat.log_pos (by norm_num) (by omega)
          omega
        have hm_log : Nat.log 2 (m + 1) + 1 ≤ 2 * Nat.log 2 (m + 2) := by
          have hmono := Nat.log_mono_right (b := 2) (by omega : m + 1 ≤ m + 2)
          have h1 : 1 ≤ Nat.log 2 (m + 2) := Nat.log_pos (by norm_num) (by omega)
          omega
        have ht_d : (mulTruncCircuit (max (m * b) 2)).circuitDepth ≤ ct * (3 * Nat.log 2 (m * b + 2)) :=
          (hct _).trans (Nat.mul_le_mul_left ct hw_log)
        have hm1 : 1 ≤ Nat.log 2 (m + 2) := Nat.log_pos (by norm_num) (by omega)
        have hmb1 : 1 ≤ Nat.log 2 (m * b + 2) := Nat.log_pos (by norm_num) (by omega)
        nlinarith

private lemma ifLt_u {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p < b n p then f n p else g n p := by
  let cl := isLogspaceComputableFn_closure
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (cl.2.2.2.2.2.2.2.2.2.1 k (fun n p => b n p - a n p) f g
      (cl.2.2.2.2.1 k _ _ hb ha) hf hg)
  by_cases h : a n p < b n p
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

private lemma ifLe_u {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p ≤ b n p then f n p else g n p := by
  refine isLogspaceComputableFn_congr (fun n p => ?_) (ifLt_u b a g f hb ha hg hf)
  by_cases h : a n p ≤ b n p
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]

lemma ifEq_u {k : ℕ} (a b f g : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p = b n p then f n p else g n p := by
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (ifLe_u a b (fun n p => if b n p ≤ a n p then f n p else g n p) g ha hb
      (ifLe_u b a f g hb ha hf hg) hg)
  by_cases h : a n p = b n p
  · simp [h]
  · have h1 : ¬ (a n p ≤ b n p ∧ b n p ≤ a n p) := fun ⟨h1, h2⟩ => h (le_antisymm h1 h2)
    by_cases hab : a n p ≤ b n p
    · have hba : ¬ b n p ≤ a n p := fun h2 => h1 ⟨hab, h2⟩
      simp [h, hab, hba]
    · simp [h, hab]

lemma ifLtC {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p < b n p then f n p else g n p :=
  ifLt_u a b f g ha hb hf hg

lemma ifLeC {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p ≤ b n p then f n p else g n p :=
  ifLe_u a b f g ha hb hf hg

lemma ifEqC {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k fun n p => if a n p = b n p then f n p else g n p :=
  ifEq_u a b f g ha hb hf hg

lemma min_u {k : ℕ} (a b : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k fun n p => min (a n p) (b n p) := by
  refine isLogspaceComputableFn_congr (fun n p => ?_) (ifLe_u a b a b ha hb ha hb)
  simp [min_def]

private lemma max_u {k : ℕ} (a b : ℕ → (Fin k → ℕ) → ℕ)
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k fun n p => max (a n p) (b n p) := by
  refine isLogspaceComputableFn_congr (fun n p => ?_) (ifLe_u a b b a ha hb hb ha)
  simp [max_def]

def natRec0 (f : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n (natRec0 f n)

lemma nat_rec_eq_natRec0 (f : ℕ → ℕ → ℕ) (n : ℕ) :
    @Nat.rec (fun _ => ℕ) 0 f n = natRec0 f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (f n) ih

lemma nat_rec_congr_eq {f g : ℕ → ℕ → ℕ} (h : ∀ i acc, f i acc = g i acc) (n : ℕ) :
    @Nat.rec (fun _ => ℕ) 0 f n = natRec0 g n := by
  rw [nat_rec_eq_natRec0]
  induction n with
  | zero => rfl
  | succ n ih => exact (h n _).trans (congrArg (g n) ih)

private lemma fin_sup_eq_rec {m : ℕ} (f : ℕ → ℕ) :
    natRec0 (fun g acc => max acc (f g)) m = (Finset.range m).sup f := by
  induction m with
  | zero => simp [natRec0]
  | succ m ih =>
    change max (natRec0 (fun g acc => max acc (f g)) m) (f m) = _
    rw [ih, Finset.range_add_one, Finset.sup_insert, max_comm]

lemma hasParamDirectCircuitGen_circuitDepth {k : ℕ}
    (C : ℕ → (Fin k → ℕ) → BoolCircuit) (hC : HasParamDirectCircuitGen k C) :
    IsLogspaceComputableFn k fun n p => (C n p).circuitDepth := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc.castSucc
    let g := a (Fin.last k).castSucc
    let acc := a (Fin.last (k + 1))
    max acc (if h : g < (C n p).numGates then (C n p).depth ⟨g, h⟩ else 0)
  have hstep : IsLogspaceComputableFn (k + 2) step := by
    have hacc : IsLogspaceComputableFn (k + 2) fun _ a => a (Fin.last (k + 1)) :=
      cl.2.1 (k + 2) (Fin.last (k + 1))
    have hdepth : IsLogspaceComputableFn (k + 2) fun n a =>
        let p : Fin k → ℕ := fun i => a i.castSucc.castSucc
        let g := a (Fin.last k).castSucc
        if h : g < (C n p).numGates then (C n p).depth ⟨g, h⟩ else 0 := by
      have hw := isLogspaceComputableFn_weakenLast hC.depth_comp
      have hsubst := isLogspaceComputableFn_substLast hw (cl.2.1 (k + 2) (Fin.last k).castSucc)
      refine isLogspaceComputableFn_congr (fun n a => ?_) hsubst
      let s0 : Fin (k + 2) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun j : Fin (k + 1) => a j.castSucc) (a (Fin.last k).castSucc)
      have hs0_k : (fun i : Fin k => s0 i.castSucc.castSucc) = fun i => a i.castSucc.castSucc := by
        funext i; dsimp only [s0]; rw [Fin.snoc_castSucc]
      have hs0_g : s0 (Fin.last k).castSucc = a (Fin.last k).castSucc := by
        dsimp only [s0]; rw [Fin.snoc_castSucc]
      dsimp only
      change (if h : a (Fin.last k).castSucc < (C n fun i => a i.castSucc.castSucc).numGates then
          (C n fun i => a i.castSucc.castSucc).depth ⟨a (Fin.last k).castSucc, h⟩ else 0) =
        if h : s0 (Fin.last k).castSucc < (C n fun i => s0 i.castSucc.castSucc).numGates then
          (C n fun i => s0 i.castSucc.castSucc).depth ⟨s0 (Fin.last k).castSucc, h⟩ else 0
      rw [hs0_k, hs0_g]
    exact max_u _ _ hacc hdepth
  have hrec : IsLogspaceComputableFn k fun n p =>
      Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) ((C n p).numGates) := by
    refine cl.2.2.2.2.2.2.2.2.2.2 k (fun n p => (C n p).numGates) step hC.numGates_comp hstep ?_
    intro K
    obtain ⟨Kng, hKng⟩ := isLogspaceComputableFn_polyBound hC.numGates_comp K
    obtain ⟨Kd, hKd⟩ := isLogspaceComputableFn_polyBound hC.depth_comp (max K Kng)
    refine ⟨Kd, fun n a ha i hi => ?_⟩
    have hng_lt : (C n a).numGates < (n + 2) ^ Kng := hKng n a ha
    have hstep_snoc : ∀ m acc, step n (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a m) acc) =
        max acc (if h : m < (C n a).numGates then (C n a).depth ⟨m, h⟩ else 0) := by
      intro m acc
      let v : Fin (k + 2) → ℕ := Fin.snoc (Fin.snoc a m) acc
      change max (v (Fin.last (k + 1))) (if h : v (Fin.last k).castSucc < (C n fun j => v j.castSucc.castSucc).numGates then
        (C n fun j => v j.castSucc.castSucc).depth ⟨v (Fin.last k).castSucc, h⟩ else 0) = _
      have hv1 : (fun j : Fin k => v j.castSucc.castSucc) = a := by
        funext j; dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hv2 : v (Fin.last k).castSucc = m := by dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_last]
      have hv3 : v (Fin.last (k + 1)) = acc := Fin.snoc_last _ _
      rw [hv1, hv2, hv3]
    rw [nat_rec_congr_eq hstep_snoc i]
    induction i with
    | zero => exact Nat.pow_pos (by omega)
    | succ i' ih =>
      have ih' := ih (Nat.le_of_lt hi)
      change max (natRec0 _ i') _ < _
      have hargs' : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ => ℕ) a i' j < (n + 2) ^ max K Kng := by
        intro j
        by_cases hj : j.1 < k
        · have hj' : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hj', Fin.snoc_castSucc]
          exact lt_of_lt_of_le (ha _) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        · have hj' : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
          rw [hj', Fin.snoc_last]
          exact lt_of_lt_of_le (lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self i') hi) hng_lt)
            (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      have hd_lt := hKd n (Fin.snoc (α := fun _ => ℕ) a i') hargs'
      have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) a i' i.castSucc) = a := by
        funext i; exact Fin.snoc_castSucc _ _ _
      have hlast : Fin.snoc (α := fun _ => ℕ) a i' (Fin.last k) = i' := Fin.snoc_last _ _
      rw [hsub, hlast] at hd_lt
      exact max_lt ih' hd_lt
  refine isLogspaceComputableFn_congr (fun n p => ?_) hrec
  dsimp only [BoolCircuit.circuitDepth]
  have hstep_eq : ∀ g acc, step n (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p g) acc) =
      max acc (if h : g < (C n p).numGates then (C n p).depth ⟨g, h⟩ else 0) := by
    intro g acc
    let v : Fin (k + 2) → ℕ := Fin.snoc (Fin.snoc p g) acc
    change max (v (Fin.last (k + 1))) (if h : v (Fin.last k).castSucc < (C n (fun i => v i.castSucc.castSucc)).numGates
      then (C n (fun i => v i.castSucc.castSucc)).depth ⟨v (Fin.last k).castSucc, h⟩ else 0) = _
    have hp_eq : (fun i : Fin k => v i.castSucc.castSucc) = p := by
      funext i; dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hg_eq : v (Fin.last k).castSucc = g := by
      dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_last]
    have ha_eq : v (Fin.last (k + 1)) = acc := Fin.snoc_last _ _
    rw [ha_eq, hg_eq, hp_eq]
  rw [nat_rec_congr_eq hstep_eq, fin_sup_eq_rec]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun g _ => ?_
    let q : ℕ := g.1
    have hq : q ∈ Finset.range (C n p).numGates := Finset.mem_range.mpr g.isLt
    have hf := Finset.le_sup (f := fun x => if h : x < (C n p).numGates then (C n p).depth ⟨x, h⟩ else 0) hq
    rwa [dif_pos g.isLt] at hf
  · refine Finset.sup_le fun g hg => ?_
    rw [Finset.mem_range] at hg
    rw [dif_pos hg]
    exact Finset.le_sup (f := (C n p).depth) (Finset.mem_univ (⟨g, hg⟩ : Fin (C n p).numGates))

end NC2ArithmeticMatrixAndGraphPrimitives

end RealCorankOneMonoids

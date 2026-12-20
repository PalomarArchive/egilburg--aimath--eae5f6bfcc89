module

public import RealCorankOneMonoids.NC2ParamGen

@[expose] public section


set_option autoImplicit false

namespace RealCorankOneMonoids

/-! ### Parametric Logspace Uniformity for `intMatPowBatchCircuit` and `berkowitzDetNeZeroCircuit`

Proves `HasParamDirectCircuitGen 2` with both matrix dimension `d = a 0` and bit-width `b = a 1`
as parameters (independent of the ambient size `n`), then lifts to arbitrary arity `k` via
`hasParamDirectCircuitGen_compVec`.
-/

private lemma wirePermCircuit_congr_all_bkz {ni₁ ni₂ no₁ no₂ : ℕ}
    (hni : ni₁ = ni₂) (hno : no₁ = no₂)
    {f₁ : Fin no₁ → Fin ni₁} {f₂ : Fin no₂ → Fin ni₂}
    (hf : ∀ (k : ℕ) (h₁ : k < no₁) (h₂ : k < no₂), (f₁ ⟨k, h₁⟩).1 = (f₂ ⟨k, h₂⟩).1) :
    wirePermCircuit ni₁ no₁ f₁ = wirePermCircuit ni₂ no₂ f₂ := by
  subst hni; subst hno
  congr 1; funext k
  exact Fin.ext (hf k.1 k.2 k.2)

private lemma pow2ChainCircuit_congr_eq_bkz {init₁ init₂ sq₁ sq₂ : BoolCircuit} (w L : ℕ)
    {hi₁ : init₁.numOutputs = w} {hsi₁ : sq₁.numInputs = 2 * w} {hso₁ : sq₁.numOutputs = w}
    {hi₂ : init₂.numOutputs = w} {hsi₂ : sq₂.numInputs = 2 * w} {hso₂ : sq₂.numOutputs = w}
    (hinit : init₁ = init₂) (hsq : sq₁ = sq₂) :
    pow2ChainCircuit init₁ sq₁ w hi₁ hsi₁ hso₁ L =
      pow2ChainCircuit init₂ sq₂ w hi₂ hsi₂ hso₂ L := by
  subst hinit; subst hsq; rfl

private lemma binaryTreeCombineCircuit_congr_eq_bkz (m w : ℕ) {c₁ c₂ : BoolCircuit}
    {hIn₁ : c₁.numInputs = 2 * w} {hOut₁ : c₁.numOutputs = w}
    {hIn₂ : c₂.numInputs = 2 * w} {hOut₂ : c₂.numOutputs = w}
    {id₁ id₂ : Fin w → Bool}
    (hc : c₁ = c₂) (hid : id₁ = id₂) :
    binaryTreeCombineCircuit m w c₁ hIn₁ hOut₁ id₁ =
      binaryTreeCombineCircuit m w c₂ hIn₂ hOut₂ id₂ := by
  subst hc; subst hid; rfl

private lemma composeCircuit_inr_wire_bkz {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (wire : ∀ n p, Fin (C₂ n p).numInputs → Fin (C₁ n p).numOutputs)
    (hC₁ : HasParamDirectCircuitGen k C₁)
    (hC₂ : HasParamDirectCircuitGen k C₂)
    (hwire : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (C₂ n p).numInputs then (wire n p ⟨idx, h⟩).1 else 0)) :
    HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (C₁ n p) (C₂ n p) (fun i => Sum.inr (wire n p i))) := by
  refine composeCircuit_preserve_paramDirectGen C₁ C₂ (fun n p i => Sum.inr (wire n p i))
    hC₁ hC₂ ?_ hwire
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (isLogspaceComputableFn_ifLt (fun _ a => a (Fin.last k))
      (fun n a => (C₂ n fun i => a i.castSucc).numInputs)
      (fun _ _ => 1) (fun _ _ => 0)
      (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast hC₂.numInputs_comp)
      (ls_const 1) (ls_const 0))
  dsimp only
  split_ifs <;> rfl

private lemma ls_ifEq {k : ℕ} {lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ}
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) :=
  isLogspaceComputableFn_ifEq lhs rhs fTrue fFalse hl hr hT hF

private lemma ls_impbBMat {k : ℕ} {d b : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k (fun n a => impbBMat (d n a) (b n a)) :=
  ls_add (ls_mul hd (ls_add (ls_add hb (ls_log2 (ls_add hd (ls_const 1)))) (ls_const 3))) (ls_const 2)

private lemma ls_impbMatBits {k : ℕ} {d b : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k (fun n a => impbMatBits (d n a) (b n a)) :=
  ls_mul (ls_mul hd hd) (ls_impbBMat hd hb)

private lemma ls_bkzBMat {k : ℕ} {d b : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k (fun n a => bkzBMat (d n a) (b n a)) :=
  ls_add (ls_mul hd (ls_add (ls_add hb (ls_log2 (ls_add hd (ls_const 1)))) (ls_const 3))) (ls_const 2)

private lemma ls_bkzBProd {k : ℕ} {d b : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    IsLogspaceComputableFn k (fun n a => bkzBProd (d n a) (b n a)) :=
  ls_add
    (ls_add (ls_mul (ls_add hd (ls_const 1)) (ls_bkzBMat hd hb))
      (ls_mul hd (ls_add (ls_log2 (ls_add hd (ls_const 2))) (ls_const 2))))
    (ls_const 4)

/-! #### Part 1: `intMatPowBatchCircuit` with `(d, b)` as parameters -/

private lemma impbInitM_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a => impbInitM (a 0) (a 1)) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let bMatFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbBMat (dFn n a) (bFn n a)
  let matBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbMatBits (dFn n a) (bFn n a)
  let inBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bFn n a
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  have hbMatFn : IsLogspaceComputableFn 2 bMatFn := ls_impbBMat hdFn hbFn
  have hmatBitsFn : IsLogspaceComputableFn 2 matBitsFn := ls_impbMatBits hdFn hbFn
  have hinBitsFn : IsLogspaceComputableFn 2 inBitsFn := ls_mul (ls_mul hdFn hdFn) hbFn
  let init0 : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBitsFn n a) (matBitsFn n a) (fun _ => false)
  have hinit0 : HasParamDirectCircuitGen 2 init0 :=
    constCircuit_hasParamDirectGen inBitsFn matBitsFn (fun _ _ _ => false) hinBitsFn hmatBitsFn
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let bNZ : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => if a 1 = 0 then 1 else a 1
  have hbNZ : IsLogspaceComputableFn 2 bNZ :=
    ls_ifEq hbFn (ls_const 0) (ls_const 1) hbFn
  have hbNZ_pos : ∀ n a, 0 < bNZ n a := fun _ a => by dsimp only [bNZ]; split_ifs <;> omega
  let inBitsNZ : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bNZ n a
  have hinBitsNZ : IsLogspaceComputableFn 2 inBitsNZ := ls_mul (ls_mul hdFn hdFn) hbNZ
  let initNZWire (n : ℕ) (a : Fin 2 → ℕ) (idx : Fin (matBitsFn n a)) : Fin (inBitsNZ n a) :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    have hcell : cell < dFn n a * dFn n a := div_lt_of_lt_mul_left idx.2
    if hbit : bit < bNZ n a then ⟨cell * bNZ n a + bit, mul_add_lt_mul_left hcell hbit⟩
    else ⟨cell * bNZ n a + (bNZ n a - 1),
      mul_add_lt_mul_left hcell (Nat.sub_lt (hbNZ_pos n a) Nat.zero_lt_one)⟩
  let initNZ : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (inBitsNZ n a) (matBitsFn n a) (initNZWire n a)
  have hinitNZ : HasParamDirectCircuitGen 2 initNZ := by
    refine wirePermCircuit_hasParamDirectGen inBitsNZ matBitsFn initNZWire hinBitsNZ hmatBitsFn ?_
    let bNZ3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bNZ n fun i => q i.castSucc
    let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => matBitsFn n fun i => q i.castSucc
    have hbNZ3 := isLogspaceComputableFn_weakenLast hbNZ
    have hbMat3 := isLogspaceComputableFn_weakenLast hbMatFn
    have hmatBits3 := isLogspaceComputableFn_weakenLast hmatBitsFn
    let idx3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hidx3 : IsLogspaceComputableFn 3 idx3 := ls_proj (Fin.last 2)
    let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q / bMat3 n q
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q % bMat3 n q
    have hcell3 : IsLogspaceComputableFn 3 cell3 := ls_div hidx3 hbMat3
    have hbit3 : IsLogspaceComputableFn 3 bit3 := ls_mod hidx3 hbMat3
    have hbr1 : IsLogspaceComputableFn 3 fun n q => cell3 n q * bNZ3 n q + bit3 n q :=
      ls_add (ls_mul hcell3 hbNZ3) hbit3
    have hbr2 : IsLogspaceComputableFn 3 fun n q => cell3 n q * bNZ3 n q + (bNZ3 n q - 1) :=
      ls_add (ls_mul hcell3 hbNZ3) (ls_sub hbNZ3 (ls_const 1))
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx3 matBits3
        (fun n q => if bit3 n q < bNZ3 n q then cell3 n q * bNZ3 n q + bit3 n q
          else cell3 n q * bNZ3 n q + (bNZ3 n q - 1))
        (fun _ _ => 0) hidx3 hmatBits3
        (isLogspaceComputableFn_ifLt bit3 bNZ3 _ _ hbit3 hbNZ3 hbr1 hbr2) (ls_const 0))
    dsimp only [initNZWire, idx3, cell3, bit3, bNZ3, bMat3, matBits3]
    by_cases hlt : q (Fin.last 2) < matBitsFn n fun i => q i.castSucc
    · rw [dif_pos hlt, if_pos hlt]
      split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  have hite := hasParamDirectCircuitGen_ite bFn init0 initNZ hbFn hinit0 hinitNZ
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hite
  dsimp only [impbInitM, bFn]
  by_cases ha1 : a 1 = 0
  · rw [if_pos ha1, dif_pos ha1]
  · rw [if_neg ha1, dif_neg ha1]
    dsimp only [initNZ]
    refine wirePermCircuit_congr_all_bkz (by dsimp only [inBitsNZ, bNZ, dFn]; rw [if_neg ha1]) rfl
      fun idx _ _ => ?_
    dsimp only [initNZWire, bNZ, bMatFn, dFn, bFn]
    simp only [if_neg ha1]
    split_ifs <;> rfl

private lemma impbMulTrunc_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a => impbMulTrunc (a 0) (a 1)) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let LFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => Nat.log 2 (dFn n a + 1)
  let bMatFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbBMat (dFn n a) (bFn n a)
  let matBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbMatBits (dFn n a) (bFn n a)
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  have hLFn : IsLogspaceComputableFn 2 LFn := ls_log2 (ls_add hdFn (ls_const 1))
  have hbMatFn : IsLogspaceComputableFn 2 bMatFn := ls_impbBMat hdFn hbFn
  have hbMat_ge2 : ∀ n a, 2 ≤ bMatFn n a := fun _ a => by dsimp only [bMatFn, impbBMat]; omega
  have hmatBitsFn : IsLogspaceComputableFn 2 matBitsFn := ls_impbMatBits hdFn hbFn
  let rawFn : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    intMatMulCircuit (dFn n a) (dFn n a) (dFn n a) (bMatFn n a)
  have hrawFn : HasParamDirectCircuitGen 2 rawFn :=
    intMatMulCircuit_hasParamDirectGen_param dFn dFn dFn bMatFn hdFn hdFn hdFn hbMatFn
  let wOutFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => 2 * bMatFn n a + LFn n a + 2
  let rawOutFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * wOutFn n a
  have hwOutFn : IsLogspaceComputableFn 2 wOutFn :=
    ls_add (ls_add (ls_mul (ls_const 2) hbMatFn) hLFn) (ls_const 2)
  have hrawOutFn : IsLogspaceComputableFn 2 rawOutFn := ls_mul (ls_mul hdFn hdFn) hwOutFn
  let truncWire (n : ℕ) (a : Fin 2 → ℕ) (idx : Fin (matBitsFn n a)) : Fin (rawOutFn n a) :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    have hcell : cell < dFn n a * dFn n a := div_lt_of_lt_mul_left idx.2
    have hbit : bit < bMatFn n a := Nat.mod_lt _ (by have := hbMat_ge2 n a; omega)
    ⟨cell * wOutFn n a + bit,
      mul_add_lt_mul_left hcell (lt_of_lt_of_le hbit (by dsimp only [wOutFn]; omega))⟩
  let truncWireC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (rawOutFn n a) (matBitsFn n a) (truncWire n a)
  have htruncWireC : HasParamDirectCircuitGen 2 truncWireC := by
    refine wirePermCircuit_hasParamDirectGen rawOutFn matBitsFn truncWire hrawOutFn hmatBitsFn ?_
    let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let wOut3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => wOutFn n fun i => q i.castSucc
    let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => matBitsFn n fun i => q i.castSucc
    have hbMat3 := isLogspaceComputableFn_weakenLast hbMatFn
    have hwOut3 := isLogspaceComputableFn_weakenLast hwOutFn
    have hmatBits3 := isLogspaceComputableFn_weakenLast hmatBitsFn
    let idx3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hidx3 : IsLogspaceComputableFn 3 idx3 := ls_proj (Fin.last 2)
    let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q / bMat3 n q
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q % bMat3 n q
    have hcell3 : IsLogspaceComputableFn 3 cell3 := ls_div hidx3 hbMat3
    have hbit3 : IsLogspaceComputableFn 3 bit3 := ls_mod hidx3 hbMat3
    have hval : IsLogspaceComputableFn 3 fun n q => cell3 n q * wOut3 n q + bit3 n q :=
      ls_add (ls_mul hcell3 hwOut3) hbit3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx3 matBits3 _ _ hidx3 hmatBits3 hval (ls_const 0))
    dsimp only [truncWire, idx3, cell3, bit3, bMat3, wOut3, matBits3]
    by_cases hlt : q (Fin.last 2) < matBitsFn n fun i => q i.castSucc
    · rw [dif_pos hlt, if_pos hlt]
    · rw [dif_neg hlt, if_neg hlt]
  have hcomp := composeCircuit_inr_id_gen rawFn truncWireC hrawFn htruncWireC (fun n a idx => by
    have hi : idx.1 < rawOutFn n a := Nat.lt_of_lt_of_eq idx.2 (wirePermCircuit_numInputs _ _ _)
    dsimp only [rawFn]; rw [intMatMulCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hcomp
  dsimp only [impbMulTrunc, rawFn, truncWireC]
  refine composeCircuit_congr_eq rfl ?_ (fun _ _ h => congrArg (Prod.mk 1) h)
  refine wirePermCircuit_congr rfl fun idx _ _ => ?_
  dsimp only [truncWire]; rfl

private lemma impbIdConst_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a =>
      constCircuit (a 0 * a 0 * a 1) (impbMatBits (a 0) (a 1)) (fun idx =>
        let cell := idx.1 / impbBMat (a 0) (a 1)
        let bit := idx.1 % impbBMat (a 0) (a 1)
        decide (cell / a 0 = cell % a 0 ∧ bit = 0))) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let bMatFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbBMat (dFn n a) (bFn n a)
  let matBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbMatBits (dFn n a) (bFn n a)
  let inBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bFn n a
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  have hbMatFn : IsLogspaceComputableFn 2 bMatFn := ls_impbBMat hdFn hbFn
  have hmatBitsFn : IsLogspaceComputableFn 2 matBitsFn := ls_impbMatBits hdFn hbFn
  have hinBitsFn : IsLogspaceComputableFn 2 inBitsFn := ls_mul (ls_mul hdFn hdFn) hbFn
  let idMatBits (n : ℕ) (a : Fin 2 → ℕ) (idx : Fin (matBitsFn n a)) : Bool :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    decide (cell / a 0 = cell % a 0 ∧ bit = 0)
  refine constCircuit_hasParamDirectGen inBitsFn matBitsFn idMatBits hinBitsFn hmatBitsFn ?_
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
  let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
  let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => matBitsFn n fun i => q i.castSucc
  let idx3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj (Fin.castSucc 0)
  have hbMat3 := isLogspaceComputableFn_weakenLast hbMatFn
  have hmatBits3 := isLogspaceComputableFn_weakenLast hmatBitsFn
  have hidx3 : IsLogspaceComputableFn 3 idx3 := ls_proj (Fin.last 2)
  let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q / bMat3 n q
  let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q % bMat3 n q
  let r3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q / d3 n q
  let c3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q % d3 n q
  have hcell3 : IsLogspaceComputableFn 3 cell3 := ls_div hidx3 hbMat3
  have hbit3 : IsLogspaceComputableFn 3 bit3 := ls_mod hidx3 hbMat3
  have hr3 : IsLogspaceComputableFn 3 r3 := ls_div hcell3 hd3
  have hc3 : IsLogspaceComputableFn 3 c3 := ls_mod hcell3 hd3
  refine isLogspaceComputableFn_congr (fun n q => ?_)
    (isLogspaceComputableFn_ifLt idx3 matBits3 _ _ hidx3 hmatBits3
      (ls_ifEq hr3 hc3
        (ls_ifEq hbit3 (ls_const 0) (ls_const 1) (ls_const 0))
        (ls_const 0))
      (ls_const 0))
  dsimp only [idMatBits, idx3, cell3, bit3, r3, c3, d3, bMat3, matBits3, bMatFn, matBitsFn, dFn, bFn]
  by_cases hlt : q (Fin.last 2) < impbMatBits (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
  · rw [dif_pos hlt, if_pos hlt]
    by_cases hrc : (q (Fin.last 2) / impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))) / q (Fin.castSucc 0) =
        (q (Fin.last 2) / impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))) % q (Fin.castSucc 0)
    · rw [if_pos hrc]
      by_cases hb0 : q (Fin.last 2) % impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) = 0
      · rw [if_pos hb0]; exact if_pos (decide_eq_true ⟨hrc, hb0⟩)
      · rw [if_neg hb0]; exact if_neg (by rw [decide_eq_false (fun h => hb0 h.2)]; decide)
    · rw [if_neg hrc]; exact if_neg (by rw [decide_eq_false (fun h => hrc h.1)]; decide)
  · rw [dif_neg hlt, if_neg hlt]

private lemma impbChain_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a =>
      pow2ChainCircuit (impbInitM (a 0) (a 1)) (impbMulTrunc (a 0) (a 1)) (impbMatBits (a 0) (a 1))
        (impbInitM_numOutputs (a 0) (a 1)) (impbMulTrunc_numInputs (a 0) (a 1))
        (impbMulTrunc_numOutputs (a 0) (a 1)) (Nat.log 2 (a 0 + 1))) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let LFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => Nat.log 2 (a 0 + 1)
  let matBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => impbMatBits (a 0) (a 1)
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  have hLFn : IsLogspaceComputableFn 2 LFn := ls_log2 (ls_add hdFn (ls_const 1))
  have hmatBitsFn : IsLogspaceComputableFn 2 matBitsFn := ls_impbMatBits hdFn hbFn
  refine pow2ChainCircuit_preserve_paramDirectGen
    (fun _ a => impbInitM (a 0) (a 1)) (fun _ a => impbMulTrunc (a 0) (a 1)) matBitsFn
    (fun _ a => impbInitM_numOutputs (a 0) (a 1)) (fun _ a => impbMulTrunc_numInputs (a 0) (a 1))
    (fun _ a => impbMulTrunc_numOutputs (a 0) (a 1)) LFn impbInitM_gen2 impbMulTrunc_gen2
    hmatBitsFn hLFn fun K => ?_
  refine ⟨K + 1, fun n a ha => ?_⟩
  have ha0 : a 0 < (n + 2) ^ K := ha 0
  have h1 : 2 ^ Nat.log 2 (a 0 + 1) ≤ a 0 + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have h2 : (n + 2) ^ (K + 1) = (n + 2) ^ K * (n + 2) := pow_succ _ _
  have h3 : 1 ≤ (n + 2) ^ K := Nat.one_le_pow _ _ (by omega)
  dsimp only [LFn]; nlinarith

private lemma impbAllWithId_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a => impbAllWithId (a 0) (a 1)) := by
  have hchainIn : ∀ (_n : ℕ) (a : Fin 2 → ℕ),
      (pow2ChainCircuit (impbInitM (a 0) (a 1)) (impbMulTrunc (a 0) (a 1)) (impbMatBits (a 0) (a 1))
        (impbInitM_numOutputs (a 0) (a 1)) (impbMulTrunc_numInputs (a 0) (a 1))
        (impbMulTrunc_numOutputs (a 0) (a 1)) (Nat.log 2 (a 0 + 1))).numInputs =
        a 0 * a 0 * a 1 := by
    intro _ a; rw [pow2ChainCircuit_numInputs, impbInitM_numInputs]
  exact shareParCircuit_preserve_paramDirectGen
    (fun _ a => pow2ChainCircuit (impbInitM (a 0) (a 1)) (impbMulTrunc (a 0) (a 1))
      (impbMatBits (a 0) (a 1)) (impbInitM_numOutputs (a 0) (a 1))
      (impbMulTrunc_numInputs (a 0) (a 1)) (impbMulTrunc_numOutputs (a 0) (a 1))
      (Nat.log 2 (a 0 + 1)))
    (fun _ a => constCircuit (a 0 * a 0 * a 1) (impbMatBits (a 0) (a 1)) fun idx =>
      let cell := idx.1 / impbBMat (a 0) (a 1)
      let bit := idx.1 % impbBMat (a 0) (a 1)
      decide (cell / a 0 = cell % a 0 ∧ bit = 0))
    hchainIn impbChain_gen2 impbIdConst_gen2

private lemma impbPowT_gen3 :
    HasParamDirectCircuitGen 3 (fun _ a => impbPowT (a 0) (a 1) (a 2)) := by
  let dFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 1
  let L3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => Nat.log 2 (a 0 + 1)
  let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => impbBMat (a 0) (a 1)
  let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => impbMatBits (a 0) (a 1)
  let niSel3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => (L3 n a + 1) * matBits3 n a + matBits3 n a
  have hdFn : IsLogspaceComputableFn 3 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 3 bFn := ls_proj 1
  have hL3 : IsLogspaceComputableFn 3 L3 := ls_log2 (ls_add hdFn (ls_const 1))
  have hbMat3 : IsLogspaceComputableFn 3 bMat3 := ls_impbBMat hdFn hbFn
  have hmatBits3 : IsLogspaceComputableFn 3 matBits3 := ls_impbMatBits hdFn hbFn
  have hniSel3 : IsLogspaceComputableFn 3 niSel3 :=
    ls_add (ls_mul (ls_add hL3 (ls_const 1)) hmatBits3) hmatBits3
  let niSel4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => niSel3 n fun i => a i.castSucc
  let matBits4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => matBits3 n fun i => a i.castSucc
  let L4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => L3 n fun i => a i.castSucc
  have hniSel4 := isLogspaceComputableFn_weakenLast hniSel3
  have hmatBits4 := isLogspaceComputableFn_weakenLast hmatBits3
  have hL4 := isLogspaceComputableFn_weakenLast hL3
  let selectWire (n : ℕ) (a : Fin 4 → ℕ) (bit : Fin (matBits4 n a)) : Fin (niSel4 n a) :=
    let t := a 2
    let k := a (Fin.last 3)
    if hk : k < L4 n a + 1 then
      if (t / 2 ^ k) % 2 = 1 then
        ⟨k * matBits4 n a + bit.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left hk bit.2) (Nat.le_add_right _ _)⟩
      else ⟨(L4 n a + 1) * matBits4 n a + bit.1, Nat.add_lt_add_left bit.2 _⟩
    else ⟨(L4 n a + 1) * matBits4 n a + bit.1, Nat.add_lt_add_left bit.2 _⟩
  let selectElem : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (niSel4 n a) (matBits4 n a) (selectWire n a)
  have hselectElem : HasParamDirectCircuitGen 4 selectElem := by
    refine wirePermCircuit_hasParamDirectGen niSel4 matBits4 selectWire hniSel4 hmatBits4 ?_
    let t5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ a => a (Fin.castSucc (2 : Fin 4))
    let k5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ a => a (Fin.last 3).castSucc
    let bit5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ a => a (Fin.last 4)
    let L5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n a => L4 n fun i => a i.castSucc
    let matBits5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n a => matBits4 n fun i => a i.castSucc
    have hL5 := isLogspaceComputableFn_weakenLast hL4
    have hmatBits5 := isLogspaceComputableFn_weakenLast hmatBits4
    have ht5 : IsLogspaceComputableFn 5 t5 := ls_proj (Fin.castSucc (2 : Fin 4))
    have hk5 : IsLogspaceComputableFn 5 k5 := ls_proj (Fin.last 3).castSucc
    have hbit5 : IsLogspaceComputableFn 5 bit5 := ls_proj (Fin.last 4)
    have hbtest5 : IsLogspaceComputableFn 5 fun n a => (t5 n a / 2 ^ k5 n a) % 2 :=
      isLogspaceComputableFn_bitTest t5 k5 ht5 hk5
    have hbrT : IsLogspaceComputableFn 5 fun n a => k5 n a * matBits5 n a + bit5 n a :=
      ls_add (ls_mul hk5 hmatBits5) hbit5
    have hbrF : IsLogspaceComputableFn 5 fun n a => (L5 n a + 1) * matBits5 n a + bit5 n a :=
      ls_add (ls_mul (ls_add hL5 (ls_const 1)) hmatBits5) hbit5
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_ifLt bit5 matBits5 _ _ hbit5 hmatBits5
        (isLogspaceComputableFn_ifLt k5 (fun n a => L5 n a + 1) _ _ hk5 (ls_add hL5 (ls_const 1))
          (ls_ifEq hbtest5 (ls_const 1) hbrT hbrF) hbrF)
        (ls_const 0))
    dsimp only [selectWire, t5, k5, bit5, matBits5, L5, matBits4, L4, matBits3, L3]
    by_cases hbit_lt : a (Fin.last 4) < impbMatBits (a (Fin.castSucc (Fin.castSucc 0))) (a (Fin.castSucc (Fin.castSucc 1)))
    · rw [dif_pos hbit_lt, if_pos hbit_lt]
      by_cases hk_lt : a (Fin.last 3).castSucc < Nat.log 2 (a (Fin.castSucc (Fin.castSucc 0)) + 1) + 1
      · rw [dif_pos hk_lt, if_pos hk_lt]
        split_ifs <;> rfl
      · rw [dif_neg hk_lt, if_neg hk_lt]
    · rw [dif_neg hbit_lt, if_neg hbit_lt]
  let selectK : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (niSel3 n a) (matBits3 n a) (L3 n a + 1)
      (fun k => selectElem n (Fin.snoc a k.1))
      (fun k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numInputs]
        dsimp only [niSel4]; simp only [Fin.snoc_castSucc])
      (fun k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numOutputs]
        dsimp only [matBits4]; simp only [Fin.snoc_castSucc])
  have hselectK : HasParamDirectCircuitGen 3 selectK :=
    shareParArrayCircuit_preserve_paramDirectGen niSel3 matBits3 (fun n a => L3 n a + 1) selectElem
      hniSel3 hmatBits3 (ls_add hL3 (ls_const 1)) hselectElem
      (fun n a k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numInputs]
        dsimp only [niSel4]; simp only [Fin.snoc_castSucc])
      (fun n a k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numOutputs]
        dsimp only [matBits4]; simp only [Fin.snoc_castSucc])
  let mulTrunc3 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun _ a => impbMulTrunc (a 0) (a 1)
  have hmulTrunc3 : HasParamDirectCircuitGen 3 mulTrunc3 :=
    hasParamDirectCircuitGen_compVec (fun _ p => impbMulTrunc (p 0) (p 1)) impbMulTrunc_gen2
      (fun j => match j with | ⟨0, _⟩ => dFn | ⟨1, _⟩ => bFn)
      (fun j => match j with | ⟨0, _⟩ => hdFn | ⟨1, _⟩ => hbFn)
  let idMatBits3 (n : ℕ) (a : Fin 3 → ℕ) (idx : Fin (matBits3 n a)) : Bool :=
    let cell := idx.1 / bMat3 n a
    let bit := idx.1 % bMat3 n a
    decide (cell / a 0 = cell % a 0 ∧ bit = 0)
  let tree3 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    binaryTreeCombineCircuit (L3 n a + 1) (matBits3 n a) (mulTrunc3 n a)
      (impbMulTrunc_numInputs (a 0) (a 1)) (impbMulTrunc_numOutputs (a 0) (a 1)) (idMatBits3 n a)
  have htree3 : HasParamDirectCircuitGen 3 tree3 := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 3 (fun n a => L3 n a + 1) matBits3 mulTrunc3
      (fun _ a => impbMulTrunc_numInputs (a 0) (a 1))
      (fun _ a => impbMulTrunc_numOutputs (a 0) (a 1))
      idMatBits3 (ls_add hL3 (ls_const 1)) hmatBits3 hmulTrunc3 ?_
    let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMat3 n fun i => q i.castSucc
    let matBits4' : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => matBits3 n fun i => q i.castSucc
    let idx4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hd4 : IsLogspaceComputableFn 4 d4 := ls_proj (Fin.castSucc 0)
    have hbMat4 := isLogspaceComputableFn_weakenLast hbMat3
    have hmatBits4' := isLogspaceComputableFn_weakenLast hmatBits3
    have hidx4 : IsLogspaceComputableFn 4 idx4 := ls_proj (Fin.last 3)
    let cell4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => idx4 n q / bMat4 n q
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => idx4 n q % bMat4 n q
    let r4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => cell4 n q / d4 n q
    let c4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => cell4 n q % d4 n q
    have hcell4 : IsLogspaceComputableFn 4 cell4 := ls_div hidx4 hbMat4
    have hbit4 : IsLogspaceComputableFn 4 bit4 := ls_mod hidx4 hbMat4
    have hr4 : IsLogspaceComputableFn 4 r4 := ls_div hcell4 hd4
    have hc4 : IsLogspaceComputableFn 4 c4 := ls_mod hcell4 hd4
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx4 matBits4' _ _ hidx4 hmatBits4'
        (ls_ifEq hr4 hc4
          (ls_ifEq hbit4 (ls_const 0) (ls_const 1) (ls_const 0))
          (ls_const 0))
        (ls_const 0))
    dsimp only [idMatBits3, idx4, cell4, bit4, r4, c4, d4, bMat4, matBits4', bMat3, matBits3]
    by_cases hlt : q (Fin.last 3) < impbMatBits (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
    · rw [dif_pos hlt, if_pos hlt]
      by_cases hrc : (q (Fin.last 3) / impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))) / q (Fin.castSucc 0) =
          (q (Fin.last 3) / impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))) % q (Fin.castSucc 0)
      · rw [if_pos hrc]
        by_cases hb0 : q (Fin.last 3) % impbBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) = 0
        · rw [if_pos hb0]; exact if_pos (decide_eq_true ⟨hrc, hb0⟩)
        · rw [if_neg hb0]; exact if_neg (by rw [decide_eq_false (fun h => hb0 h.2)]; decide)
      · rw [if_neg hrc]; exact if_neg (by rw [decide_eq_false (fun h => hrc h.1)]; decide)
    · rw [dif_neg hlt, if_neg hlt]
  have hcomp := composeCircuit_inr_id_gen selectK tree3 hselectK htree3 (fun n a idx => by
    have hi : idx.1 < (L3 n a + 1) * matBits3 n a :=
      Nat.lt_of_lt_of_eq idx.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hcomp
  dsimp only [impbPowT]
  refine composeCircuit_congr_eq ?_ rfl (fun _ _ h => congrArg (Prod.mk 1) h)
  dsimp only [selectK]
  refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
  dsimp only [selectElem, niSel4, niSel3, matBits4, matBits3, L4, L3]
  refine wirePermCircuit_congr rfl fun bit _ _ => ?_
  dsimp only [selectWire, L4, L3, matBits4, matBits3]
  have h2 : (Fin.snoc (α := fun _ => ℕ) a k.1) (2 : Fin 4) = a 2 := by
    rw [show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl, Fin.snoc_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, h2]
  split_ifs with hk <;> first | rfl | exact absurd k.isLt hk

private lemma impbBatch_gen2 :
    HasParamDirectCircuitGen 2 (fun _ a => impbBatch (a 0) (a 1)) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let LFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => Nat.log 2 (a 0 + 1)
  let matBitsFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => impbMatBits (a 0) (a 1)
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  have hLFn : IsLogspaceComputableFn 2 LFn := ls_log2 (ls_add hdFn (ls_const 1))
  have hmatBitsFn : IsLogspaceComputableFn 2 matBitsFn := ls_impbMatBits hdFn hbFn
  have hgen := shareParArrayCircuit_preserve_paramDirectGen
    (fun n a => (LFn n a + 1) * matBitsFn n a + matBitsFn n a) matBitsFn dFn
    (fun _ p => impbPowT (p 0) (p 1) (p 2))
    (ls_add (ls_mul (ls_add hLFn (ls_const 1)) hmatBitsFn) hmatBitsFn)
    hmatBitsFn hdFn impbPowT_gen3
    (fun _ _ _ => by dsimp only [impbPowT]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]; rfl)
    (fun _ _ _ => by dsimp only [impbPowT]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; rfl)
  refine hasParamDirectCircuitGen_congr (fun _ a => ?_) hgen
  dsimp only [impbBatch]
  refine shareParArrayCircuit_congr _ _ (a 0) _ _ _ _ _ _ fun t => ?_
  have h0 : (Fin.snoc (α := fun _ => ℕ) a t.1) 0 = a 0 := by
    rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
  have h1 : (Fin.snoc (α := fun _ => ℕ) a t.1) 1 = a 1 := by
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
  have h2 : (Fin.snoc (α := fun _ => ℕ) a t.1) 2 = t.1 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]
  rw [h0, h1, h2]

lemma intMatPowBatchCircuit_hasParamDirectGen_2 :
    HasParamDirectCircuitGen 2 (fun _ a => intMatPowBatchCircuit (a 0) (a 1)) := by
  have hfull := composeCircuit_inr_id_gen
    (fun _ a => impbAllWithId (a 0) (a 1)) (fun _ a => impbBatch (a 0) (a 1))
    impbAllWithId_gen2 impbBatch_gen2 (fun _ a idx => by
      have hi : idx.1 < (Nat.log 2 (a 0 + 1) + 1) * impbMatBits (a 0) (a 1) + impbMatBits (a 0) (a 1) := by
        dsimp only [impbBatch] at idx
        exact Nat.lt_of_lt_of_eq idx.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)
      dsimp only [impbAllWithId]
      rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr (fun _ a => ?_) hfull
  have hmul : impbMulTrunc (a 0) (a 1) =
      composeCircuit (intMatMulCircuit (a 0) (a 0) (a 0) (impbBMat (a 0) (a 1)))
        (wirePermCircuit (intMatMulCircuit (a 0) (a 0) (a 0) (impbBMat (a 0) (a 1))).numOutputs
          (impbMatBits (a 0) (a 1)) fun i =>
          ⟨i.1 / impbBMat (a 0) (a 1) * (2 * impbBMat (a 0) (a 1) + Nat.log 2 (a 0 + 1) + 2) +
            i.1 % impbBMat (a 0) (a 1), by
            have hi := i.2
            dsimp only [impbMatBits] at hi
            have hcell : i.1 / impbBMat (a 0) (a 1) < a 0 * a 0 := div_lt_of_lt_mul_left hi
            have hbit : i.1 % impbBMat (a 0) (a 1) < impbBMat (a 0) (a 1) :=
              Nat.mod_lt _ (by dsimp only [impbBMat]; omega)
            have hw : i.1 % impbBMat (a 0) (a 1) < 2 * impbBMat (a 0) (a 1) + Nat.log 2 (a 0 + 1) + 2 := by omega
            exact Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell hw)
              (intMatMulCircuit_numOutputs (a 0) (a 0) (a 0) (impbBMat (a 0) (a 1))).symm⟩)
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < a 0 * a 0 * (2 * impbBMat (a 0) (a 1) + Nat.log 2 (a 0 + 1) + 2) :=
            Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
          exact Nat.lt_of_lt_of_eq hi (intMatMulCircuit_numOutputs (a 0) (a 0) (a 0) (impbBMat (a 0) (a 1))).symm⟩) := rfl
  dsimp only [intMatPowBatchCircuit]
  refine composeCircuit_congr_eq ?_ ?_ (fun _ _ h => congrArg (Prod.mk 1) h)
  · dsimp only [impbAllWithId]
    refine shareParCircuit_congr_eq ?_ rfl
    refine pow2ChainCircuit_congr_eq_bkz (impbMatBits (a 0) (a 1)) (Nat.log 2 (a 0 + 1)) ?_ hmul
    dsimp only [impbInitM]; rfl
  · dsimp only [impbBatch]
    refine shareParArrayCircuit_congr _ _ (a 0) _ _ _ _ _ _ fun t => ?_
    dsimp only [impbPowT]
    refine composeCircuit_congr_eq ?_ ?_ (fun _ _ h => congrArg (Prod.mk 1) h)
    · refine shareParArrayCircuit_congr _ _ (Nat.log 2 (a 0 + 1) + 1) _ _ _ _ _ _ fun k => ?_
      exact wirePermCircuit_congr rfl fun _ _ _ => by split_ifs <;> rfl
    · exact binaryTreeCombineCircuit_congr_eq_bkz (Nat.log 2 (a 0 + 1) + 1) (impbMatBits (a 0) (a 1)) hmul rfl

lemma intMatPowBatchCircuit_hasParamDirectGen_param {k : ℕ}
    (d b : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n a => intMatPowBatchCircuit (d n a) (b n a)) :=
  hasParamDirectCircuitGen_compVec (fun _ p => intMatPowBatchCircuit (p 0) (p 1))
    intMatPowBatchCircuit_hasParamDirectGen_2
    (fun j => match j with | ⟨0, _⟩ => d | ⟨1, _⟩ => b)
    (fun j => match j with | ⟨0, _⟩ => hd | ⟨1, _⟩ => hb)

/-! #### Part 2: `berkowitzDetNeZeroCircuit` with `(d, b)` as parameters -/

private lemma bkzAPowsWrap_gen3 :
    HasParamDirectCircuitGen 3 (fun _ a => bkzAPowsWrap (a 0) (a 1) (a 2)) := by
  let dFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 1
  let kFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 2
  have hdFn : IsLogspaceComputableFn 3 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 3 bFn := ls_proj 1
  have hkFn : IsLogspaceComputableFn 3 kFn := ls_proj 2
  let kCapped : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (dFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 3 kCapped :=
    ls_sub hkFn (ls_sub hkFn (ls_sub hdFn (ls_const 1)))
  have hkCapped_eq : ∀ n a, kCapped n a = min (a 2) (a 0 - 1) := by
    intro _ a; dsimp only [kCapped, kFn, dFn]; omega
  let bMatFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bkzBMat (dFn n a) (bFn n a)
  have hbMatFn : IsLogspaceComputableFn 3 bMatFn := ls_bkzBMat hdFn hbFn
  let inBits : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bFn n a
  let matBits : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bMatFn n a
  have hinBits : IsLogspaceComputableFn 3 inBits := ls_mul (ls_mul hdFn hdFn) hbFn
  have hmatBits : IsLogspaceComputableFn 3 matBits := ls_mul (ls_mul hdFn hdFn) hbMatFn
  let zeroAndInC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (inBits n a) 1 (fun _ => false))
      (wirePermCircuit (inBits n a) (inBits n a) id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  have hzeroAndIn : HasParamDirectCircuitGen 3 zeroAndInC := by
    refine shareParCircuit_preserve_paramDirectGen _ _ (fun _ _ => by
      rw [constCircuit_numInputs, wirePermCircuit_numInputs]) ?_ ?_
    · exact constCircuit_hasParamDirectGen inBits (fun _ _ => 1) _ hinBits (ls_const 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
    · refine wirePermCircuit_hasParamDirectGen inBits inBits (fun _ _ i => i) hinBits hinBits ?_
      refine isLogspaceComputableFn_congr (fun _ _ => ?_)
        (isLogspaceComputableFn_ifLt (fun _ q => q (Fin.last 3))
          (fun n q => inBits n fun i => q i.castSucc)
          (fun _ q => q (Fin.last 3)) (fun _ _ => 0)
          (ls_proj (Fin.last 3)) (isLogspaceComputableFn_weakenLast hinBits)
          (ls_proj (Fin.last 3)) (ls_const 0))
      dsimp only; split_ifs <;> rfl
  let extPermMap : (n : ℕ) → (a : Fin 3 → ℕ) → Fin (inBits n a) → Fin (1 + inBits n a) := fun n a idx =>
    if hb0 : a 1 = 0 then ⟨0, Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩
    else
      let bit := idx.1 % a 1
      let c := idx.1 / a 1
      let r0 := c / a 0
      let c0 := c % a 0
      if hrc : r0 < a 0 - kCapped n a - 1 ∧ c0 < a 0 - kCapped n a - 1 then
        ⟨1 + ((kCapped n a + 1 + r0) * a 0 + (kCapped n a + 1 + c0)) * a 1 + bit, by
          dsimp only [kCapped, kFn, dFn] at hrc
          have hnr : kCapped n a + 1 + r0 < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
          have hnc : kCapped n a + 1 + c0 < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
          have hbit : bit < a 1 := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
          have hbound := mul_add_lt_mul_left (mul_add_lt_mul_left hnr hnc) hbit
          dsimp only [inBits, dFn, bFn]; omega⟩
      else ⟨0, Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩
  have hextPerm : HasParamDirectCircuitGen 3
      (fun n a => wirePermCircuit (1 + inBits n a) (inBits n a) (extPermMap n a)) := by
    refine wirePermCircuit_hasParamDirectGen (fun n a => 1 + inBits n a) inBits extPermMap
      (ls_add (ls_const 1) hinBits) hinBits ?_
    let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let b4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 1)
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => kCapped n fun i => q i.castSucc
    let i4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hd4 : IsLogspaceComputableFn 4 d4 := ls_proj (Fin.castSucc 0)
    have hb4 : IsLogspaceComputableFn 4 b4 := ls_proj (Fin.castSucc 1)
    have hk4 := isLogspaceComputableFn_weakenLast hkCapped
    have hi4 : IsLogspaceComputableFn 4 i4 := ls_proj (Fin.last 3)
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => i4 n q % b4 n q
    let c4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => i4 n q / b4 n q
    let r04 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => c4 n q / d4 n q
    let c04 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => c4 n q % d4 n q
    let rLim4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d4 n q - k4 n q - 1
    have hbit4 := ls_mod hi4 hb4
    have hc4 := ls_div hi4 hb4
    have hr04 := ls_div hc4 hd4
    have hc04 := ls_mod hc4 hd4
    have hrLim4 := ls_sub (ls_sub hd4 hk4) (ls_const 1)
    have hbr : IsLogspaceComputableFn 4 fun n q =>
        1 + ((k4 n q + 1 + r04 n q) * d4 n q + (k4 n q + 1 + c04 n q)) * b4 n q + bit4 n q :=
      ls_add (ls_add (ls_const 1)
        (ls_mul (ls_add (ls_mul (ls_add (ls_add hk4 (ls_const 1)) hr04) hd4)
          (ls_add (ls_add hk4 (ls_const 1)) hc04)) hb4)) hbit4
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt i4 (fun n q => inBits n fun i => q i.castSucc) _ _
        hi4 (isLogspaceComputableFn_weakenLast hinBits)
        (ls_ifEq hb4 (ls_const 0) (ls_const 0)
          (isLogspaceComputableFn_ifLt r04 rLim4 _ _ hr04 hrLim4
            (isLogspaceComputableFn_ifLt c04 rLim4 _ _ hc04 hrLim4 hbr (ls_const 0)) (ls_const 0)))
        (ls_const 0))
    dsimp only [extPermMap, inBits, dFn, bFn, d4, b4, k4, i4, bit4, c4, r04, c04, rLim4]
    by_cases hlt : q (Fin.last 3) < q (Fin.castSucc 0) * q (Fin.castSucc 0) * q (Fin.castSucc 1)
    · rw [dif_pos hlt, if_pos hlt]
      have hb0 : q (Fin.castSucc 1) ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact Nat.not_lt_zero _ hlt
      rw [dif_neg hb0, if_neg hb0]
      dsimp only [kCapped, kFn, dFn]
      by_cases hrc1 : q (Fin.last 3) / q (Fin.castSucc 1) / q (Fin.castSucc 0) <
          q (Fin.castSucc 0) - (q (Fin.castSucc 2) - (q (Fin.castSucc 2) - (q (Fin.castSucc 0) - 1))) - 1
      · by_cases hrc2 : q (Fin.last 3) / q (Fin.castSucc 1) % q (Fin.castSucc 0) <
            q (Fin.castSucc 0) - (q (Fin.castSucc 2) - (q (Fin.castSucc 2) - (q (Fin.castSucc 0) - 1))) - 1
        · rw [dif_pos ⟨hrc1, hrc2⟩]; dsimp only; rw [if_pos hrc1, if_pos hrc2]
        · rw [dif_neg (fun h => hrc2 h.2)]; dsimp only; rw [if_pos hrc1, if_neg hrc2]
      · rw [dif_neg (fun h => hrc1 h.1)]; dsimp only; rw [if_neg hrc1]
    · rw [dif_neg hlt, if_neg hlt]
  let extractMkC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (zeroAndInC n a) (wirePermCircuit (1 + inBits n a) (inBits n a) (extPermMap n a))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 1 + inBits n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [zeroAndInC]
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  have hextractMk : HasParamDirectCircuitGen 3 extractMkC :=
    composeCircuit_inr_id_gen _ _ hzeroAndIn hextPerm (fun n a i => by
      dsimp only [zeroAndInC]
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  have hpows0 : HasParamDirectCircuitGen 3 (fun _ a => intMatPowBatchCircuit (a 0) (a 1)) :=
    intMatPowBatchCircuit_hasParamDirectGen_param dFn bFn hdFn hbFn
  let powsC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (extractMkC n a) (intMatPowBatchCircuit (a 0) (a 1))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < inBits n a := Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs (a 0) (a 1))
        dsimp only [extractMkC]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  have hpowsC : HasParamDirectCircuitGen 3 powsC :=
    composeCircuit_inr_id_gen extractMkC (fun _ a => intMatPowBatchCircuit (a 0) (a 1)) hextractMk hpows0
      (fun n a i => by
        dsimp only [extractMkC, inBits, dFn, bFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs (a 0) (a 1)))
  let extA0 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBits n a) (matBits n a) (fun _ => false)
  have hextA0 : HasParamDirectCircuitGen 3 extA0 :=
    constCircuit_hasParamDirectGen inBits matBits _ hinBits hmatBits
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  let inSafe : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => if a 1 = 0 then 1 else inBits n a
  have hinSafe : IsLogspaceComputableFn 3 inSafe :=
    ls_ifEq hbFn (ls_const 0) (ls_const 1) hinBits
  let extA1Map : (n : ℕ) → (a : Fin 3 → ℕ) → Fin (matBits n a) → Fin (inSafe n a) := fun n a idx =>
    if hb0 : a 1 = 0 then ⟨0, by dsimp only [inSafe]; rw [if_pos hb0]; exact Nat.zero_lt_one⟩
    else
      let cell := idx.1 / bMatFn n a
      let bit := idx.1 % bMatFn n a
      have hcell : cell < a 0 * a 0 := div_lt_of_lt_mul_left idx.2
      have hinEq : inSafe n a = a 0 * a 0 * a 1 := by dsimp only [inSafe, inBits, dFn, bFn]; rw [if_neg hb0]
      if hbit : bit < a 1 then ⟨cell * a 1 + bit, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell hbit) hinEq.symm⟩
      else ⟨cell * a 1 + (a 1 - 1),
        Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)) hinEq.symm⟩
  let extA1 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (inSafe n a) (matBits n a) (extA1Map n a)
  have hextA1 : HasParamDirectCircuitGen 3 extA1 := by
    refine wirePermCircuit_hasParamDirectGen inSafe matBits extA1Map hinSafe hmatBits ?_
    let b4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 1)
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let i4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hb4 : IsLogspaceComputableFn 4 b4 := ls_proj (Fin.castSucc 1)
    have hbMat4 := isLogspaceComputableFn_weakenLast hbMatFn
    have hi4 : IsLogspaceComputableFn 4 i4 := ls_proj (Fin.last 3)
    let cell4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => i4 n q / bMat4 n q
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => i4 n q % bMat4 n q
    have hcell4 := ls_div hi4 hbMat4
    have hbit4 := ls_mod hi4 hbMat4
    have hbr1 := ls_add (ls_mul hcell4 hb4) hbit4
    have hbr2 := ls_add (ls_mul hcell4 hb4) (ls_sub hb4 (ls_const 1))
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt i4 (fun n q => matBits n fun i => q i.castSucc) _ _
        hi4 (isLogspaceComputableFn_weakenLast hmatBits)
        (ls_ifEq hb4 (ls_const 0) (ls_const 0)
          (isLogspaceComputableFn_ifLt bit4 b4 _ _ hbit4 hb4 hbr1 hbr2))
        (ls_const 0))
    dsimp only [extA1Map, matBits, bMatFn, dFn, bFn, b4, bMat4, i4, cell4, bit4]
    by_cases hlt : q (Fin.last 3) < q (Fin.castSucc 0) * q (Fin.castSucc 0) * bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
    · rw [dif_pos hlt, if_pos hlt]
      by_cases hb0 : q (Fin.castSucc 1) = 0
      · rw [dif_pos hb0]; dsimp only; rw [if_pos hb0]
      · rw [dif_neg hb0]; conv_rhs => rw [if_neg hb0]
        split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let extAC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a => if a 1 = 0 then extA0 n a else extA1 n a
  have hextAC : HasParamDirectCircuitGen 3 extAC :=
    hasParamDirectCircuitGen_ite bFn extA0 extA1 hbFn hextA0 hextA1
  let bodyC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (extAC n a) (powsC n a) (by
      dsimp only [extAC, extA0, extA1, inSafe, powsC, extractMkC, zeroAndInC, inBits, dFn, bFn]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
      by_cases hb0 : a 1 = 0
      · rw [if_pos hb0, constCircuit_numInputs]
      · rw [if_neg hb0, wirePermCircuit_numInputs, if_neg hb0])
  have hbodyC : HasParamDirectCircuitGen 3 bodyC :=
    shareParCircuit_preserve_paramDirectGen extAC powsC (fun n a => by
      dsimp only [extAC, extA0, extA1, inSafe, powsC, extractMkC, zeroAndInC, inBits, dFn, bFn]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
      by_cases hb0 : a 1 = 0
      · rw [if_pos hb0, constCircuit_numInputs]
      · rw [if_neg hb0, wirePermCircuit_numInputs, if_neg hb0]) hextAC hpowsC
  let dummyC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBits n a) (matBits n a + dFn n a * matBits n a) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 3 dummyC :=
    constCircuit_hasParamDirectGen inBits (fun n a => matBits n a + dFn n a * matBits n a) _
      hinBits (ls_add hmatBits (ls_mul hdFn hmatBits))
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hite := hasParamDirectCircuitGen_ite dFn dummyC bodyC hdFn hdummyC hbodyC
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hite
  dsimp only [bkzAPowsWrap, dFn]
  by_cases hn0 : a 0 = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [berkowitzAPowsCircuit, bodyC, powsC, extractMkC, zeroAndInC]
    refine shareParCircuit_congr_eq ?_ ?_
    · dsimp only [extAC, extA0, extA1]
      by_cases hb0 : a 1 = 0
      · rw [if_pos hb0, dif_pos hb0]
      · rw [if_neg hb0, dif_neg hb0]
        refine wirePermCircuit_congr_all_bkz (by dsimp only [inSafe, inBits, dFn, bFn]; rw [if_neg hb0]) rfl
          fun idx _ _ => ?_
        dsimp only [extA1Map]; rw [dif_neg hb0]; split_ifs <;> rfl
    · refine composeCircuit_congr_eq ?_ rfl (fun _ _ h => congrArg (Prod.mk 1) h)
      refine composeCircuit_congr_eq rfl ?_ (fun _ _ h => congrArg (Prod.mk 1) h)
      refine wirePermCircuit_congr rfl fun idx _ _ => ?_
      dsimp only [extPermMap]; simp only [hkCapped_eq]

private lemma bkzDotTWrap_gen4 :
    HasParamDirectCircuitGen 4 (fun _ a => bkzDotTWrap (a 0) (a 1) (a 2) (a 3)) := by
  let dFn : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a 1
  let kFn : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a 2
  let tFn : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a 3
  have hdFn : IsLogspaceComputableFn 4 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 4 bFn := ls_proj 1
  have hkFn : IsLogspaceComputableFn 4 kFn := ls_proj 2
  have htFn : IsLogspaceComputableFn 4 tFn := ls_proj 3
  let kCapped : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (dFn n a - 1))
  let tCapped : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => tFn n a - (tFn n a - (dFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 4 kCapped :=
    ls_sub hkFn (ls_sub hkFn (ls_sub hdFn (ls_const 1)))
  have htCapped : IsLogspaceComputableFn 4 tCapped :=
    ls_sub htFn (ls_sub htFn (ls_sub hdFn (ls_const 1)))
  let bMatFn : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => bkzBMat (dFn n a) (bFn n a)
  let bProdFn : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => bkzBProd (dFn n a) (bFn n a)
  have hbMatFn : IsLogspaceComputableFn 4 bMatFn := ls_bkzBMat hdFn hbFn
  have hbProdFn : IsLogspaceComputableFn 4 bProdFn := ls_bkzBProd hdFn hbFn
  let apC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun _ a => bkzAPowsWrap (a 0) (a 1) (a 2)
  have hapC : HasParamDirectCircuitGen 4 apC :=
    hasParamDirectCircuitGen_compVec (fun _ v => bkzAPowsWrap (v 0) (v 1) (v 2))
      bkzAPowsWrap_gen3
      (fun j => match j with | ⟨0, _⟩ => dFn | ⟨1, _⟩ => bFn | ⟨2, _⟩ => kFn)
      (fun j => match j with | ⟨0, _⟩ => hdFn | ⟨1, _⟩ => hbFn | ⟨2, _⟩ => hkFn)
  let apOutFn : ℕ → (Fin 4 → ℕ) → ℕ := fun n a =>
    dFn n a * dFn n a * bMatFn n a + dFn n a * (dFn n a * dFn n a * bMatFn n a)
  have hapOutFn : IsLogspaceComputableFn 4 apOutFn :=
    ls_add (ls_mul (ls_mul hdFn hdFn) hbMatFn) (ls_mul hdFn (ls_mul (ls_mul hdFn hdFn) hbMatFn))
  let zeroMaskC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (apOutFn n a) 1 (fun _ => false))
      (wirePermCircuit (apOutFn n a) (apOutFn n a) id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  have hzeroMaskC : HasParamDirectCircuitGen 4 zeroMaskC := by
    refine shareParCircuit_preserve_paramDirectGen _ _ (fun _ _ => by
      rw [constCircuit_numInputs, wirePermCircuit_numInputs]) ?_ ?_
    · exact constCircuit_hasParamDirectGen apOutFn (fun _ _ => 1) _ hapOutFn (ls_const 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
    · refine wirePermCircuit_hasParamDirectGen apOutFn apOutFn (fun _ _ i => i) hapOutFn hapOutFn ?_
      refine isLogspaceComputableFn_congr (fun _ _ => ?_)
        (isLogspaceComputableFn_ifLt (fun _ q => q (Fin.last 4))
          (fun n q => apOutFn n fun i => q i.castSucc)
          (fun _ q => q (Fin.last 4)) (fun _ _ => 0)
          (ls_proj (Fin.last 4)) (isLogspaceComputableFn_weakenLast hapOutFn)
          (ls_proj (Fin.last 4)) (ls_const 0))
      dsimp only; split_ifs <;> rfl
  let mm1 : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    intMatMulTrunc (dFn n a) 1 (dFn n a) (bMatFn n a) (bMatFn n a)
  have hmm1 : HasParamDirectCircuitGen 4 mm1 :=
    intMatMulTrunc_hasParamDirectGen_param dFn (fun _ _ => 1) dFn bMatFn bMatFn
      hdFn (ls_const 1) hdFn hbMatFn hbMatFn
  let mm1Wire : ∀ n (a : Fin 4 → ℕ), Fin (mm1 n a).numInputs → Fin (zeroMaskC n a).numOutputs := fun n a idx =>
    have hidx_lt : idx.1 < (a 0 * a 0 + a 0 * 1) * bMatFn n a :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs (a 0) 1 (a 0) (bMatFn n a) (bMatFn n a))
    have hn0 : a 0 ≠ 0 := fun h0 =>
      absurd (Nat.lt_of_lt_of_eq hidx_lt (by rw [h0]; simp)) (Nat.not_lt_zero _)
    have hk_lt : kCapped n a < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
    have ht_lt : tCapped n a < a 0 := by dsimp only [tCapped, tFn, dFn]; omega
    have hzm_out : (zeroMaskC n a).numOutputs = 1 + apOutFn n a :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
    if hidx : idx.1 < a 0 * a 0 * bMatFn n a then
      let cell := idx.1 / bMatFn n a; let bit := idx.1 % bMatFn n a
      let row := cell / a 0; let col := cell % a 0
      if hrc : row < a 0 - kCapped n a - 1 ∧ col < a 0 - kCapped n a - 1 then
        ⟨1 + a 0 * a 0 * bMatFn n a + tCapped n a * (a 0 * a 0 * bMatFn n a) +
          (row * a 0 + col) * bMatFn n a + bit, by
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hrow_n : row < a 0 := lt_of_lt_of_le hrc.1 (by omega)
          have hcol_n : col < a 0 := lt_of_lt_of_le hrc.2 (by omega)
          have hmat := Nat.add_lt_add_left
            (mul_add_lt_mul_left ht_lt (mul_add_lt_mul_left (mul_add_lt_mul_left hrow_n hcol_n) hbit))
            (a 0 * a 0 * bMatFn n a)
          rw [hzm_out]; dsimp only [apOutFn, dFn]; omega⟩
      else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzm_out.symm⟩
    else
      let rest := idx.1 - a 0 * a 0 * bMatFn n a
      let u := rest / bMatFn n a; let bit := rest % bMatFn n a
      if hu : u < a 0 - kCapped n a - 1 then
        ⟨1 + ((kCapped n a + 1 + u) * a 0 + kCapped n a) * bMatFn n a + bit, by
          dsimp only [kCapped, kFn, dFn] at hu
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hrow : kCapped n a + 1 + u < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
          have hcell := Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hrow hk_lt) hbit)
            (Nat.le_add_right (a 0 * a 0 * bMatFn n a) (a 0 * (a 0 * a 0 * bMatFn n a)))
          rw [hzm_out]; dsimp only [apOutFn, dFn]; omega⟩
      else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzm_out.symm⟩
  let matColCleanC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (zeroMaskC n a) (mm1 n a) (fun i => Sum.inr (mm1Wire n a i))
  have hmatColCleanC : HasParamDirectCircuitGen 4 matColCleanC := by
    refine composeCircuit_inr_wire_bkz zeroMaskC mm1 mm1Wire hzeroMaskC hmm1 ?_
    let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let k5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => kCapped n fun i => q i.castSucc
    let t5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => tCapped n fun i => q i.castSucc
    let bMat5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let idx5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ q => q (Fin.last 4)
    have hd5 : IsLogspaceComputableFn 5 d5 := ls_proj (Fin.castSucc 0)
    have hk5 := isLogspaceComputableFn_weakenLast hkCapped
    have ht5 := isLogspaceComputableFn_weakenLast htCapped
    have hbMat5 := isLogspaceComputableFn_weakenLast hbMatFn
    have hidx5 : IsLogspaceComputableFn 5 idx5 := ls_proj (Fin.last 4)
    let nnb5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d5 n q * d5 n q * bMat5 n q
    let rLim5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d5 n q - k5 n q - 1
    have hnnb5 := ls_mul (ls_mul hd5 hd5) hbMat5
    have hrLim5 := ls_sub (ls_sub hd5 hk5) (ls_const 1)
    let cell5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => idx5 n q / bMat5 n q
    let bit5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => idx5 n q % bMat5 n q
    let row5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => cell5 n q / d5 n q
    let col5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => cell5 n q % d5 n q
    let rest5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => idx5 n q - nnb5 n q
    let u5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => rest5 n q / bMat5 n q
    let bitR5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => rest5 n q % bMat5 n q
    have hcell5 := ls_div hidx5 hbMat5
    have hbit5 := ls_mod hidx5 hbMat5
    have hrow5 := ls_div hcell5 hd5
    have hcol5 := ls_mod hcell5 hd5
    have hrest5 := ls_sub hidx5 hnnb5
    have hu5 := ls_div hrest5 hbMat5
    have hbitR5 := ls_mod hrest5 hbMat5
    have hbr1 : IsLogspaceComputableFn 5 fun n q =>
        1 + nnb5 n q + t5 n q * nnb5 n q + (row5 n q * d5 n q + col5 n q) * bMat5 n q + bit5 n q :=
      ls_add (ls_add (ls_add (ls_add (ls_const 1) hnnb5) (ls_mul ht5 hnnb5))
        (ls_mul (ls_add (ls_mul hrow5 hd5) hcol5) hbMat5)) hbit5
    have hbr2 : IsLogspaceComputableFn 5 fun n q =>
        1 + ((k5 n q + 1 + u5 n q) * d5 n q + k5 n q) * bMat5 n q + bitR5 n q :=
      ls_add (ls_add (ls_const 1)
        (ls_mul (ls_add (ls_mul (ls_add (ls_add hk5 (ls_const 1)) hu5) hd5) hk5) hbMat5)) hbitR5
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx5 (fun n q => (mm1 n fun i => q i.castSucc).numInputs) _ _
        hidx5 (isLogspaceComputableFn_weakenLast hmm1.numInputs_comp)
        (isLogspaceComputableFn_ifLt idx5 nnb5 _ _ hidx5 hnnb5
          (isLogspaceComputableFn_ifLt row5 rLim5 _ _ hrow5 hrLim5
            (isLogspaceComputableFn_ifLt col5 rLim5 _ _ hcol5 hrLim5 hbr1 (ls_const 0)) (ls_const 0))
          (isLogspaceComputableFn_ifLt u5 rLim5 _ _ hu5 hrLim5 hbr2 (ls_const 0)))
        (ls_const 0))
    dsimp only [mm1Wire, mm1, d5, k5, t5, bMat5, idx5, nnb5, rLim5, cell5, bit5, row5, col5,
      rest5, u5, bitR5, bMatFn, kCapped, kFn, dFn, tCapped, tFn, bFn]
    by_cases hlt : q (Fin.last 4) < (intMatMulTrunc (q (Fin.castSucc 0)) 1 (q (Fin.castSucc 0))
        (bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))
        (bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))).numInputs
    · rw [dif_pos hlt, if_pos hlt]
      by_cases hfirst : q (Fin.last 4) < q (Fin.castSucc 0) * q (Fin.castSucc 0) *
          bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
      · rw [dif_pos hfirst, if_pos hfirst]
        by_cases hrc1 : q (Fin.last 4) / bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / q (Fin.castSucc 0) <
            q (Fin.castSucc 0) - (q (Fin.castSucc 2) - (q (Fin.castSucc 2) - (q (Fin.castSucc 0) - 1))) - 1
        · by_cases hrc2 : q (Fin.last 4) / bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % q (Fin.castSucc 0) <
              q (Fin.castSucc 0) - (q (Fin.castSucc 2) - (q (Fin.castSucc 2) - (q (Fin.castSucc 0) - 1))) - 1
          · rw [dif_pos ⟨hrc1, hrc2⟩]; dsimp only; rw [if_pos hrc1, if_pos hrc2]
          · rw [dif_neg (fun h => hrc2 h.2)]; dsimp only; rw [if_pos hrc1, if_neg hrc2]
        · rw [dif_neg (fun h => hrc1 h.1)]; dsimp only; rw [if_neg hrc1]
      · rw [dif_neg hfirst, if_neg hfirst]; split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let mVecC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (apC n a) (matColCleanC n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < apOutFn n a := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [matColCleanC, zeroMaskC]
        rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      dsimp only [apC, bkzAPowsWrap]; by_cases hn0 : a 0 = 0
      · rw [dif_pos hn0, constCircuit_numOutputs]; exact hi
      · rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact hi⟩)
  have hmVecC : HasParamDirectCircuitGen 4 mVecC :=
    composeCircuit_inr_id_gen apC matColCleanC hapC hmatColCleanC (fun n a i => by
      have hi : i.1 < apOutFn n a := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [matColCleanC, zeroMaskC]
        rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      dsimp only [apC, bkzAPowsWrap]; by_cases hn0 : a 0 = 0
      · rw [dif_pos hn0, constCircuit_numOutputs]; exact hi
      · rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact hi)
  let rAndVecC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (apC n a) (mVecC n a) (by dsimp only [mVecC]; rw [composeCircuit_numInputs])
  have hrAndVecC : HasParamDirectCircuitGen 4 rAndVecC :=
    shareParCircuit_preserve_paramDirectGen apC mVecC
      (fun _ _ => by dsimp only [mVecC]; rw [composeCircuit_numInputs]) hapC hmVecC
  let mm2 : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    intMatMulTrunc 1 1 (dFn n a) (bMatFn n a) (bProdFn n a)
  have hmm2 : HasParamDirectCircuitGen 4 mm2 :=
    intMatMulTrunc_hasParamDirectGen_param (fun _ _ => 1) (fun _ _ => 1) dFn bMatFn bProdFn
      (ls_const 1) (ls_const 1) hdFn hbMatFn hbProdFn
  let mm2Wire : ∀ n (a : Fin 4 → ℕ), Fin (mm2 n a).numInputs → Fin (rAndVecC n a).numOutputs := fun n a idx =>
    have hidx_lt : idx.1 < (1 * a 0 + a 0 * 1) * bMatFn n a :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs 1 1 (a 0) (bMatFn n a) (bProdFn n a))
    have hn0 : a 0 ≠ 0 := fun h0 =>
      absurd (Nat.lt_of_lt_of_eq hidx_lt (by rw [h0]; simp)) (Nat.not_lt_zero _)
    have hn_pos : 0 < a 0 := Nat.pos_of_ne_zero hn0
    have hk_lt : kCapped n a < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
    have hr_out : (rAndVecC n a).numOutputs = apOutFn n a + a 0 * bMatFn n a := by
      have hap_out : (apC n a).numOutputs = apOutFn n a := by
        dsimp only [apC, bkzAPowsWrap, apOutFn, dFn]; rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]
      have hm_out : (mVecC n a).numOutputs = a 0 * bMatFn n a := by
        dsimp only [mVecC, matColCleanC, mm1, dFn]
        rw [composeCircuit_numOutputs, composeCircuit_numOutputs, intMatMulTrunc_numOutputs, mul_one]
      dsimp only [rAndVecC]
      exact (shareParCircuit_numOutputs _ _ _).trans (congrArg₂ (· + ·) hap_out hm_out)
    if hidx : idx.1 < a 0 * bMatFn n a then
      let v := idx.1 / bMatFn n a; let bit := idx.1 % bMatFn n a
      if hv : v < a 0 - kCapped n a - 1 then
        ⟨(kCapped n a * a 0 + (kCapped n a + 1 + v)) * bMatFn n a + bit, by
          dsimp only [kCapped, kFn, dFn] at hv
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hcol : kCapped n a + 1 + v < a 0 := by dsimp only [kCapped, kFn, dFn]; omega
          have h1 := lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hk_lt hcol) hbit)
            (Nat.le_add_right (a 0 * a 0 * bMatFn n a) (a 0 * (a 0 * a 0 * bMatFn n a)))
          rw [hr_out]; dsimp only [apOutFn, dFn]; omega⟩
      else
        ⟨apOutFn n a + (a 0 - 1) * bMatFn n a + bit, by
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have htail : (a 0 - 1) * bMatFn n a + bit < a 0 * bMatFn n a :=
            mul_add_lt_mul_left (Nat.sub_lt hn_pos Nat.zero_lt_one) hbit
          rw [hr_out]; omega⟩
    else ⟨apOutFn n a + (idx.1 - a 0 * bMatFn n a), by
      have hidx_lt2 : idx.1 < a 0 * bMatFn n a + a 0 * bMatFn n a := by simpa [add_mul] using hidx_lt
      rw [hr_out]; omega⟩
  let dotPosC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (rAndVecC n a) (mm2 n a) (fun i => Sum.inr (mm2Wire n a i))
  have hdotPosC : HasParamDirectCircuitGen 4 dotPosC := by
    refine composeCircuit_inr_wire_bkz rAndVecC mm2 mm2Wire hrAndVecC hmm2 ?_
    let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let k5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => kCapped n fun i => q i.castSucc
    let bMat5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let apOut5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => apOutFn n fun i => q i.castSucc
    let idx5 : ℕ → (Fin 5 → ℕ) → ℕ := fun _ q => q (Fin.last 4)
    have hd5 : IsLogspaceComputableFn 5 d5 := ls_proj (Fin.castSucc 0)
    have hk5 := isLogspaceComputableFn_weakenLast hkCapped
    have hbMat5 := isLogspaceComputableFn_weakenLast hbMatFn
    have hapOut5 := isLogspaceComputableFn_weakenLast hapOutFn
    have hidx5 : IsLogspaceComputableFn 5 idx5 := ls_proj (Fin.last 4)
    let nb5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d5 n q * bMat5 n q
    let rLim5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d5 n q - k5 n q - 1
    let v5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => idx5 n q / bMat5 n q
    let bit5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => idx5 n q % bMat5 n q
    have hnb5 := ls_mul hd5 hbMat5
    have hrLim5 := ls_sub (ls_sub hd5 hk5) (ls_const 1)
    have hv5 := ls_div hidx5 hbMat5
    have hbit5 := ls_mod hidx5 hbMat5
    have hbr1 : IsLogspaceComputableFn 5 fun n q =>
        (k5 n q * d5 n q + (k5 n q + 1 + v5 n q)) * bMat5 n q + bit5 n q :=
      ls_add (ls_mul (ls_add (ls_mul hk5 hd5) (ls_add (ls_add hk5 (ls_const 1)) hv5)) hbMat5) hbit5
    have hbr2 : IsLogspaceComputableFn 5 fun n q =>
        apOut5 n q + (d5 n q - 1) * bMat5 n q + bit5 n q :=
      ls_add (ls_add hapOut5 (ls_mul (ls_sub hd5 (ls_const 1)) hbMat5)) hbit5
    have hbr3 : IsLogspaceComputableFn 5 fun n q =>
        apOut5 n q + (idx5 n q - nb5 n q) :=
      ls_add hapOut5 (ls_sub hidx5 hnb5)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx5 (fun n q => (mm2 n fun i => q i.castSucc).numInputs) _ _
        hidx5 (isLogspaceComputableFn_weakenLast hmm2.numInputs_comp)
        (isLogspaceComputableFn_ifLt idx5 nb5 _ _ hidx5 hnb5
          (isLogspaceComputableFn_ifLt v5 rLim5 _ _ hv5 hrLim5 hbr1 hbr2) hbr3)
        (ls_const 0))
    dsimp only [mm2, d5, k5, bMat5, apOut5, idx5, nb5, rLim5, v5, bit5, dFn, bFn]
    by_cases hlt : q (Fin.last 4) < (intMatMulTrunc 1 1 (q (Fin.castSucc 0))
        (bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))
        (bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))).numInputs
    · rw [dif_pos hlt, if_pos hlt]
      dsimp only [mm2Wire, bMatFn, dFn, bFn]
      split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let negC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (dotPosC n a) (negTwosCircuit (bProdFn n a))
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs _))
        (by dsimp only [dotPosC, mm2]; rw [composeCircuit_numOutputs, intMatMulTrunc_numOutputs]; simp)⟩)
  have hnegC : HasParamDirectCircuitGen 4 negC :=
    composeCircuit_inr_id_gen dotPosC (fun n a => negTwosCircuit (bProdFn n a)) hdotPosC
      (negTwosCircuit_hasParamDirectGen_param bProdFn hbProdFn)
      (fun n a i => by
        dsimp only [dotPosC, mm2]; rw [composeCircuit_numOutputs, intMatMulTrunc_numOutputs]
        simpa [negTwosCircuit_numInputs] using i.2)
  let dummyC : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun _ a =>
    constCircuit (a 0 * a 0 * a 1) (bkzBProd (a 0) (a 1)) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 4 dummyC :=
    constCircuit_hasParamDirectGen (fun _ a => a 0 * a 0 * a 1) bProdFn _
      (ls_mul (ls_mul hdFn hdFn) hbFn) hbProdFn
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hite := hasParamDirectCircuitGen_ite dFn dummyC negC hdFn hdummyC hnegC
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hite
  dsimp only [bkzDotTWrap, dFn]
  by_cases hn0 : a 0 = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    have hk' : kCapped n a = min (a 2) (a 0 - 1) := by dsimp only [kCapped, kFn, dFn]; omega
    have ht' : tCapped n a = min (a 3) (a 0 - 1) := by dsimp only [tCapped, tFn, dFn]; omega
    have hap_eq : apC n a = berkowitzAPowsCircuit (a 0) (a 1) hn0
        ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
      dsimp only [apC, bkzAPowsWrap]; rw [dif_neg hn0]
    have hapOut_eq : apOutFn n a = (berkowitzAPowsCircuit (a 0) (a 1) hn0
        ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs :=
      (berkowitzAPowsCircuit_numOutputs (a 0) (a 1) hn0 _).symm
    have hzm_eq : zeroMaskC n a = shareParCircuit
        (constCircuit (berkowitzAPowsCircuit (a 0) (a 1) hn0
          ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs 1 (fun _ => false))
        (wirePermCircuit (berkowitzAPowsCircuit (a 0) (a 1) hn0
          ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs
          (berkowitzAPowsCircuit (a 0) (a 1) hn0
            ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]) := by
      dsimp only [zeroMaskC]; exact shareParCircuit_congr_eq (by rw [hapOut_eq]) (by rw [hapOut_eq])
    dsimp only [berkowitzDotTCircuit, negC, dotPosC, rAndVecC, mVecC, matColCleanC, mm2, mm1]
    refine composeCircuit_congr_eq (composeCircuit_congr_eq (shareParCircuit_congr_eq hap_eq ?_) rfl ?_) rfl (fun _ _ h => congrArg (Prod.mk 1) h)
    · refine composeCircuit_congr_eq hap_eq (composeCircuit_congr_eq hzm_eq rfl ?_) (fun _ _ h => congrArg (Prod.mk 1) h)
      intro i1 i2 hi; dsimp only [mm1Wire, bMatFn, dFn, bFn]; simp only [hk', ht', hi]; split_ifs <;> rfl
    · intro i1 i2 hi; dsimp only [mm2Wire, bMatFn, dFn, bFn]; simp only [hk', hi, hapOut_eq]
      by_cases h1 : i2.1 < a 0 * bkzBMat (a 0) (a 1)
      · by_cases h2 : i2.1 / bkzBMat (a 0) (a 1) < a 0 - min (a 2) (a 0 - 1) - 1
        · simp only [dif_pos h1, dif_pos h2]
        · simp only [dif_pos h1, dif_neg h2]
      · simp only [dif_neg h1]

private lemma bkzStepMatWrap_gen3 :
    HasParamDirectCircuitGen 3 (fun _ a => bkzStepMatWrap (a 0) (a 1) (a 2)) := by
  let dFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 1
  let kFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 2
  have hdFn : IsLogspaceComputableFn 3 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 3 bFn := ls_proj 1
  have hkFn : IsLogspaceComputableFn 3 kFn := ls_proj 2
  let kCapped : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (dFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 3 kCapped :=
    ls_sub hkFn (ls_sub hkFn (ls_sub hdFn (ls_const 1)))
  let bMatFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bkzBMat (dFn n a) (bFn n a)
  let bProdFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bkzBProd (dFn n a) (bFn n a)
  have hbMatFn : IsLogspaceComputableFn 3 bMatFn := ls_bkzBMat hdFn hbFn
  have hbProdFn : IsLogspaceComputableFn 3 bProdFn := ls_bkzBProd hdFn hbFn
  let inBits : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bFn n a
  let prodMatBits : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => (dFn n a + 1) * (dFn n a + 1) * bProdFn n a
  have hinBits : IsLogspaceComputableFn 3 inBits := ls_mul (ls_mul hdFn hdFn) hbFn
  have hprodMatBits : IsLogspaceComputableFn 3 prodMatBits :=
    ls_mul (ls_mul (ls_add hdFn (ls_const 1)) (ls_add hdFn (ls_const 1))) hbProdFn
  let apC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun _ a => bkzAPowsWrap (a 0) (a 1) (a 2)
  have hapC : HasParamDirectCircuitGen 3 apC := bkzAPowsWrap_gen3
  let apSafe : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    if a 0 = 0 then constCircuit (inBits n a) 1 (fun _ => false) else apC n a
  have hapSafe : HasParamDirectCircuitGen 3 apSafe :=
    hasParamDirectCircuitGen_ite dFn (fun n a => constCircuit (inBits n a) 1 (fun _ => false)) apC
      hdFn (constCircuit_hasParamDirectGen inBits (fun _ _ => 1) _ hinBits (ls_const 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))) hapC
  let negWire : ∀ n (a : Fin 3 → ℕ), Fin (negTwosCircuit (bMatFn n a)).numInputs → Fin (apSafe n a).numOutputs := fun n a bit =>
    have hbit : bit.1 < bMatFn n a := Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numInputs _)
    if hn0 : a 0 = 0 then ⟨0, by dsimp only [apSafe]; rw [if_pos hn0, constCircuit_numOutputs]; exact Nat.zero_lt_one⟩
    else
      let k' : Fin (a 0) := ⟨kCapped n a, by dsimp only [kCapped, kFn, dFn]; omega⟩
      ⟨(k'.1 * a 0 + k'.1) * bMatFn n a + bit.1, by
        have h1 : (k'.1 * a 0 + k'.1) * bMatFn n a + bit.1 <
            a 0 * a 0 * bMatFn n a + a 0 * (a 0 * a 0 * bMatFn n a) :=
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k'.2 k'.2) hbit) (Nat.le_add_right _ _)
        dsimp only [apSafe, apC, bkzAPowsWrap]; rw [if_neg hn0, dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact h1⟩
  let negDiagC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (apSafe n a) (negTwosCircuit (bMatFn n a)) (fun i => Sum.inr (negWire n a i))
  have hnegDiagC : HasParamDirectCircuitGen 3 negDiagC := by
    refine composeCircuit_inr_wire_bkz apSafe (fun n a => negTwosCircuit (bMatFn n a)) negWire
      hapSafe (negTwosCircuit_hasParamDirectGen_param bMatFn hbMatFn) ?_
    let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => kCapped n fun i => q i.castSucc
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hd4 : IsLogspaceComputableFn 4 d4 := ls_proj (Fin.castSucc 0)
    have hk4 := isLogspaceComputableFn_weakenLast hkCapped
    have hbMat4 := isLogspaceComputableFn_weakenLast hbMatFn
    have hbit4 : IsLogspaceComputableFn 4 bit4 := ls_proj (Fin.last 3)
    have hbr : IsLogspaceComputableFn 4 fun n q => (k4 n q * d4 n q + k4 n q) * bMat4 n q + bit4 n q :=
      ls_add (ls_mul (ls_add (ls_mul hk4 hd4) hk4) hbMat4) hbit4
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt bit4 bMat4 _ _ hbit4 hbMat4
        (ls_ifEq hd4 (ls_const 0) (ls_const 0) hbr) (ls_const 0))
    dsimp only [negWire, d4, k4, bMat4, bit4, bMatFn, dFn, bFn]
    by_cases hlt : q (Fin.last 3) < bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
    · have hlt' : q (Fin.last 3) < (negTwosCircuit (bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))).numInputs := hlt
      rw [dif_pos hlt', if_pos hlt]
      by_cases hn0 : q (Fin.castSucc 0) = 0
      · rw [dif_pos hn0]; dsimp only; rw [if_pos hn0]
      · rw [dif_neg hn0]; dsimp only; rw [if_neg hn0]
    · have hlt' : ¬ q (Fin.last 3) < (negTwosCircuit (bkzBMat (q (Fin.castSucc 0)) (q (Fin.castSucc 1)))).numInputs := hlt
      rw [dif_neg hlt', if_neg hlt]
  let negExtPerm : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (bMatFn n a) (bProdFn n a) fun bit =>
      if hbit : bit.1 < bMatFn n a then ⟨bit.1, hbit⟩
      else ⟨bMatFn n a - 1, Nat.sub_lt (by dsimp only [bMatFn, bkzBMat]; omega) Nat.zero_lt_one⟩
  have hnegExtPerm : HasParamDirectCircuitGen 3 negExtPerm := by
    refine wirePermCircuit_hasParamDirectGen bMatFn bProdFn _ hbMatFn hbProdFn ?_
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMatFn n fun i => q i.castSucc
    let bProd4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bProdFn n fun i => q i.castSucc
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hbMat4 := isLogspaceComputableFn_weakenLast hbMatFn
    have hbProd4 := isLogspaceComputableFn_weakenLast hbProdFn
    have hbit4 : IsLogspaceComputableFn 4 bit4 := ls_proj (Fin.last 3)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt bit4 bProd4 _ _ hbit4 hbProd4
        (isLogspaceComputableFn_ifLt bit4 bMat4 _ _ hbit4 hbMat4 hbit4 (ls_sub hbMat4 (ls_const 1)))
        (ls_const 0))
    dsimp only [bMat4, bProd4, bit4, bMatFn, bProdFn]; split_ifs <;> rfl
  let negDiagExtC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (negDiagC n a) (negExtPerm n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < bMatFn n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [negDiagC]; rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]; exact hi⟩)
  have hnegDiagExtC : HasParamDirectCircuitGen 3 negDiagExtC :=
    composeCircuit_inr_id_gen negDiagC negExtPerm hnegDiagC hnegExtPerm (fun n a i => by
      dsimp only [negDiagC]; rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let allDotsC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (inBits n a) (bProdFn n a) (a 0) (fun t => bkzDotTWrap (a 0) (a 1) (a 2) t.1)
      (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [inBits, dFn, bFn])
      (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [bProdFn, dFn, bFn])
  have hallDotsC : HasParamDirectCircuitGen 3 allDotsC :=
    shareParArrayCircuit_preserve_paramDirectGen inBits bProdFn dFn
      (fun _ q => bkzDotTWrap (q 0) (q 1) (q 2) (q 3))
      hinBits hbProdFn hdFn bkzDotTWrap_gen4
      (fun _ a t => by
        have h0 : Fin.snoc (α := fun _ => ℕ) a t.1 0 = a 0 := by
          rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl, Fin.snoc_castSucc]
        have h1 : Fin.snoc (α := fun _ => ℕ) a t.1 1 = a 1 := by
          rw [show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl, Fin.snoc_castSucc]
        dsimp only [bkzDotTWrap]; rw [h0, h1]; split_ifs <;> simp [inBits, dFn, bFn])
      (fun _ a t => by
        have h0 : Fin.snoc (α := fun _ => ℕ) a t.1 0 = a 0 := by
          rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl, Fin.snoc_castSucc]
        have h1 : Fin.snoc (α := fun _ => ℕ) a t.1 1 = a 1 := by
          rw [show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl, Fin.snoc_castSucc]
        dsimp only [bkzDotTWrap]; rw [h0, h1]; split_ifs <;> simp [bProdFn, dFn, bFn])
  let bundleC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (negDiagExtC n a) (allDotsC n a) (by
      dsimp only [negDiagExtC, negDiagC, apSafe, apC, bkzAPowsWrap, allDotsC]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParArrayCircuit_numInputs]
      split_ifs <;> simp [inBits, dFn, bFn])
  have hbundleC : HasParamDirectCircuitGen 3 bundleC :=
    shareParCircuit_preserve_paramDirectGen negDiagExtC allDotsC (fun n a => by
      dsimp only [negDiagExtC, negDiagC, apSafe, apC, bkzAPowsWrap, allDotsC]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParArrayCircuit_numInputs]
      split_ifs <;> simp [inBits, dFn, bFn]) hnegDiagExtC hallDotsC
  let constPairC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (inBits n a) (bProdFn n a) (fun _ => false))
      (constCircuit (inBits n a) (bProdFn n a) (fun bit => decide (bit.1 = 0)))
      (by rw [constCircuit_numInputs, constCircuit_numInputs])
  have hconstPairC : HasParamDirectCircuitGen 3 constPairC :=
    shareParCircuit_preserve_paramDirectGen _ _ (fun _ _ => by rw [constCircuit_numInputs, constCircuit_numInputs])
      (constCircuit_hasParamDirectGen inBits bProdFn _ hinBits hbProdFn
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0)))
      (constCircuit_hasParamDirectGen inBits bProdFn _ hinBits hbProdFn (by
        refine isLogspaceComputableFn_congr (fun n q => ?_)
          (isLogspaceComputableFn_ifLt (fun _ q => q (Fin.last 3)) (fun n q => bProdFn n fun i => q i.castSucc) _ _
            (ls_proj (Fin.last 3)) (isLogspaceComputableFn_weakenLast hbProdFn)
            (ls_ifEq (ls_proj (Fin.last 3)) (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
        dsimp only
        by_cases hlt : q (Fin.last 3) < bProdFn n fun i => q i.castSucc
        · rw [dif_pos hlt, if_pos hlt]; simp
        · rw [dif_neg hlt, if_neg hlt]))
  let withConstsC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (bundleC n a) (constPairC n a) (by
      dsimp only [bundleC, negDiagExtC, negDiagC, constPairC]
      rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
        shareParCircuit_numInputs, constCircuit_numInputs]
      dsimp only [apSafe, apC, bkzAPowsWrap]; split_ifs <;> simp [inBits, dFn, bFn])
  have hwithConstsC : HasParamDirectCircuitGen 3 withConstsC :=
    shareParCircuit_preserve_paramDirectGen bundleC constPairC (fun n a => by
      dsimp only [bundleC, negDiagExtC, negDiagC, constPairC]
      rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
        shareParCircuit_numInputs, constCircuit_numInputs]
      dsimp only [apSafe, apC, bkzAPowsWrap]; split_ifs <;> simp [inBits, dFn, bFn]) hbundleC hconstPairC
  let wcOutFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a =>
    bProdFn n a + dFn n a * bProdFn n a + (bProdFn n a + bProdFn n a)
  have hwcOutFn : IsLogspaceComputableFn 3 wcOutFn :=
    ls_add (ls_add hbProdFn (ls_mul hdFn hbProdFn)) (ls_add hbProdFn hbProdFn)
  let outPermMap : (n : ℕ) → (a : Fin 3 → ℕ) → Fin (prodMatBits n a) → Fin (wcOutFn n a) := fun n a idx =>
    let bp := bProdFn n a
    let cell := idx.1 / bp; let bit := idx.1 % bp
    have hbit : bit < bp := Nat.mod_lt _ (by dsimp only [bp, bProdFn, bkzBProd]; omega)
    let i := cell / (a 0 + 1); let j := cell % (a 0 + 1)
    if hn0 : a 0 = 0 then ⟨bp + a 0 * bp + bit, by dsimp only [wcOutFn, bp, dFn]; omega⟩
    else if i ≤ a 0 - kCapped n a ∧ j < a 0 - kCapped n a ∧ j ≤ i then
      if i = j then ⟨bp + a 0 * bp + bp + bit, by dsimp only [wcOutFn, bp, dFn]; omega⟩
      else if i = j + 1 then ⟨bit, by dsimp only [wcOutFn, bp, dFn]; omega⟩
      else
        let t := min (i - j - 2) (a 0 - 1)
        have ht : t < a 0 := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)
        ⟨bp + t * bp + bit, by have htb := mul_add_lt_mul_left ht hbit; dsimp only [wcOutFn, bp, dFn] at htb ⊢; omega⟩
    else ⟨bp + a 0 * bp + bit, by dsimp only [wcOutFn, bp, dFn]; omega⟩
  have houtPerm : HasParamDirectCircuitGen 3
      (fun n a => wirePermCircuit (wcOutFn n a) (prodMatBits n a) (outPermMap n a)) := by
    refine wirePermCircuit_hasParamDirectGen wcOutFn prodMatBits outPermMap hwcOutFn hprodMatBits ?_
    let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => kCapped n fun i => q i.castSucc
    let bp4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bProdFn n fun i => q i.castSucc
    let idx4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hd4 : IsLogspaceComputableFn 4 d4 := ls_proj (Fin.castSucc 0)
    have hk4 := isLogspaceComputableFn_weakenLast hkCapped
    have hbp4 := isLogspaceComputableFn_weakenLast hbProdFn
    have hidx4 : IsLogspaceComputableFn 4 idx4 := ls_proj (Fin.last 3)
    let cell4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => idx4 n q / bp4 n q
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => idx4 n q % bp4 n q
    let dp1_4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d4 n q + 1
    let i4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => cell4 n q / dp1_4 n q
    let j4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => cell4 n q % dp1_4 n q
    have hcell4 := ls_div hidx4 hbp4
    have hbit4 := ls_mod hidx4 hbp4
    have hdp1_4 := ls_add hd4 (ls_const 1)
    have hi4 := ls_div hcell4 hdp1_4
    have hj4 := ls_mod hcell4 hdp1_4
    let diffIJ2 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => i4 n q - j4 n q - 2
    let dm1_4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d4 n q - 1
    let t4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => diffIJ2 n q - (diffIJ2 n q - dm1_4 n q)
    have ht4 := ls_sub (ls_sub (ls_sub hi4 hj4) (ls_const 2))
      (ls_sub (ls_sub (ls_sub hi4 hj4) (ls_const 2)) (ls_sub hd4 (ls_const 1)))
    have hbrOne : IsLogspaceComputableFn 4 fun n q => bp4 n q + d4 n q * bp4 n q + bp4 n q + bit4 n q :=
      ls_add (ls_add (ls_add hbp4 (ls_mul hd4 hbp4)) hbp4) hbit4
    have hbrDot : IsLogspaceComputableFn 4 fun n q => bp4 n q + t4 n q * bp4 n q + bit4 n q :=
      ls_add (ls_add hbp4 (ls_mul ht4 hbp4)) hbit4
    have hbrZero : IsLogspaceComputableFn 4 fun n q => bp4 n q + d4 n q * bp4 n q + bit4 n q :=
      ls_add (ls_add hbp4 (ls_mul hd4 hbp4)) hbit4
    let lim4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d4 n q - k4 n q
    have hlim4 := ls_sub hd4 hk4
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx4 (fun n q => prodMatBits n fun i => q i.castSucc) _ _
        hidx4 (isLogspaceComputableFn_weakenLast hprodMatBits)
        (ls_ifEq hd4 (ls_const 0) hbrZero
          (isLogspaceComputableFn_ifLe i4 lim4 _ _ hi4 hlim4
            (isLogspaceComputableFn_ifLt j4 lim4 _ _ hj4 hlim4
              (isLogspaceComputableFn_ifLe j4 i4 _ _ hj4 hi4
                (ls_ifEq hi4 hj4 hbrOne
                  (ls_ifEq hi4 (ls_add hj4 (ls_const 1)) hbit4 hbrDot))
                hbrZero)
              hbrZero)
            hbrZero))
        (ls_const 0))
    dsimp only [outPermMap, prodMatBits, bp4, bProdFn, d4, k4, idx4, cell4, bit4, dp1_4, i4, j4, t4, diffIJ2, dm1_4, lim4, dFn, bFn]
    by_cases hlt : q (Fin.last 3) < (q (Fin.castSucc 0) + 1) * (q (Fin.castSucc 0) + 1) *
        bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
    · rw [dif_pos hlt, if_pos hlt]
      by_cases hn0 : q (Fin.castSucc 0) = 0
      · rw [dif_pos hn0, if_pos hn0]
      · rw [dif_neg hn0, if_neg hn0]
        have ht_eq : (q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1) -
            q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1) - 2) -
            ((q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1) -
              q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1) - 2) -
              (q (Fin.castSucc 0) - 1)) =
            min (q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1) -
              q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1) - 2)
              (q (Fin.castSucc 0) - 1) := by omega
        simp only [apply_ite Fin.val]
        by_cases h1 : q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1) ≤
            q (Fin.castSucc 0) - kCapped n fun i => q i.castSucc
        · by_cases h2 : q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1) <
              q (Fin.castSucc 0) - kCapped n fun i => q i.castSucc
          · by_cases h3 : q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1) ≤
                q (Fin.last 3) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1)
            · simp only [h1, h2, h3, and_self, ↓reduceIte]; split_ifs <;> simp_all
            · simp only [h1, h2, h3, and_false, ↓reduceIte]
          · simp only [h1, h2, false_and, and_false, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  let bodyC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (withConstsC n a) (wirePermCircuit (wcOutFn n a) (prodMatBits n a) (outPermMap n a))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < wcOutFn n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [withConstsC, bundleC, constPairC, negDiagExtC, negDiagC, allDotsC, wcOutFn, dFn]
        rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, shareParCircuit_numOutputs,
          composeCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs,
          constCircuit_numOutputs, constCircuit_numOutputs]
        exact hi⟩)
  have hbodyC : HasParamDirectCircuitGen 3 bodyC :=
    composeCircuit_inr_id_gen withConstsC _ hwithConstsC houtPerm (fun n a i => by
      dsimp only [withConstsC, bundleC, constPairC, negDiagExtC, negDiagC, allDotsC, wcOutFn, dFn]
      rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, shareParCircuit_numOutputs,
        composeCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs,
        constCircuit_numOutputs, constCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let dummyC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBits n a) (prodMatBits n a) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 3 dummyC :=
    constCircuit_hasParamDirectGen inBits prodMatBits _ hinBits hprodMatBits
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (ls_const 0))
  have hite := hasParamDirectCircuitGen_ite dFn dummyC bodyC hdFn hdummyC hbodyC
  refine hasParamDirectCircuitGen_congr (fun n a => ?_) hite
  dsimp only [bkzStepMatWrap, dFn]
  by_cases hn0 : a 0 = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [berkowitzStepMatCircuit, bodyC, withConstsC, constPairC, bundleC, allDotsC,
      negDiagExtC, negExtPerm, negDiagC, apSafe, apC]
    have hap_eq : bkzAPowsWrap (a 0) (a 1) (a 2) = berkowitzAPowsCircuit (a 0) (a 1) hn0
        ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
      dsimp only [bkzAPowsWrap]; rw [dif_neg hn0]
    have hk' : kCapped n a = min (a 2) (a 0 - 1) := by dsimp only [kCapped, kFn, dFn]; omega
    have hdots_eq : shareParArrayCircuit (inBits n a) (bProdFn n a) (a 0)
          (fun t => bkzDotTWrap (a 0) (a 1) (a 2) t.1)
          (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [inBits, dFn, bFn])
          (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [bProdFn, dFn, bFn]) =
        shareParArrayCircuit (a 0 * a 0 * a 1) (bkzBProd (a 0) (a 1)) (a 0)
          (berkowitzDotTCircuit (a 0) (a 1) hn0
            ⟨min (a 2) (a 0 - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩)
          (fun t => berkowitzDotTCircuit_numInputs (a 0) (a 1) hn0 _ t)
          (fun t => berkowitzDotTCircuit_numOutputs (a 0) (a 1) hn0 _ t) :=
      shareParArrayCircuit_congr (a 0 * a 0 * a 1) (bkzBProd (a 0) (a 1)) (a 0) _ _ _ _ _ _ fun t => by
        dsimp only [bkzDotTWrap]; rw [dif_neg hn0]; congr 1; exact Fin.ext (min_eq_left (by omega))
    refine composeCircuit_congr_eq ?_ (wirePermCircuit_congr_all_bkz ?_ rfl fun idx _ _ => ?_) (fun _ _ h => congrArg (Prod.mk 1) h)
    · refine shareParCircuit_congr_eq (shareParCircuit_congr_eq ?_ hdots_eq) ?_
      · refine composeCircuit_congr_eq ?_ (wirePermCircuit_congr rfl fun _ _ _ => rfl) (fun _ _ h => congrArg (Prod.mk 1) h)
        have hapSafe_eq : apSafe n a = berkowitzAPowsCircuit (a 0) (a 1) hn0 ⟨min (a 2) (a 0 - 1),
            lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
          dsimp only [apSafe]; rw [if_neg hn0]; exact hap_eq
        refine composeCircuit_congr_eq hapSafe_eq rfl fun bit1 bit2 hbit => ?_
        dsimp only [negWire, bMatFn, dFn, bFn]; rw [dif_neg hn0]; simp only [hk', hbit]
      · refine shareParCircuit_congr_eq ?_ ?_ <;>
          rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
            berkowitzAPowsCircuit_numInputs]
    · dsimp only [wcOutFn, bProdFn, dFn]
      rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, composeCircuit_numOutputs,
        wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs, shareParCircuit_numOutputs,
        constCircuit_numOutputs, constCircuit_numOutputs]
    · dsimp only [outPermMap, bProdFn, dFn]; rw [dif_neg hn0]; simp only [hk']; split_ifs <;> rfl

lemma berkowitzDetNeZeroCircuit_hasParamDirectGen_2 :
    HasParamDirectCircuitGen 2 (fun _ a => berkowitzDetNeZeroCircuit (a 0) (a 1)) := by
  let dFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  have hdFn : IsLogspaceComputableFn 2 dFn := ls_proj 0
  have hbFn : IsLogspaceComputableFn 2 bFn := ls_proj 1
  let bProdFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bkzBProd (dFn n a) (bFn n a)
  have hbProdFn : IsLogspaceComputableFn 2 bProdFn := ls_bkzBProd hdFn hbFn
  let inBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => dFn n a * dFn n a * bFn n a
  let prodMatBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => (dFn n a + 1) * (dFn n a + 1) * bProdFn n a
  have hinBits : IsLogspaceComputableFn 2 inBits := ls_mul (ls_mul hdFn hdFn) hbFn
  have hprodMatBits : IsLogspaceComputableFn 2 prodMatBits :=
    ls_mul (ls_mul (ls_add hdFn (ls_const 1)) (ls_add hdFn (ls_const 1))) hbProdFn
  let allStepsC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (inBits n a) (prodMatBits n a) (a 0) (fun k => bkzStepMatWrap (a 0) (a 1) k.1)
      (fun k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [inBits, dFn, bFn])
      (fun k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [prodMatBits, bProdFn, dFn, bFn])
  have hallStepsC : HasParamDirectCircuitGen 2 allStepsC :=
    shareParArrayCircuit_preserve_paramDirectGen inBits prodMatBits dFn
      (fun _ q => bkzStepMatWrap (q 0) (q 1) (q 2))
      hinBits hprodMatBits hdFn bkzStepMatWrap_gen3
      (fun _ a k => by
        have h0 : Fin.snoc (α := fun _ => ℕ) a k.1 0 = a 0 := by
          rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
        have h1 : Fin.snoc (α := fun _ => ℕ) a k.1 1 = a 1 := by
          rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
        dsimp only [bkzStepMatWrap]; rw [h0, h1]; split_ifs <;> simp [inBits, dFn, bFn])
      (fun _ a k => by
        have h0 : Fin.snoc (α := fun _ => ℕ) a k.1 0 = a 0 := by
          rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, Fin.snoc_castSucc]
        have h1 : Fin.snoc (α := fun _ => ℕ) a k.1 1 = a 1 := by
          rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
        dsimp only [bkzStepMatWrap]; rw [h0, h1]; split_ifs <;> simp [prodMatBits, bProdFn, dFn, bFn])
  let mulTruncProdC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    intMatMulTrunc (a 0 + 1) (a 0 + 1) (a 0 + 1) (bProdFn n a) (bProdFn n a)
  have hmulTruncProdC : HasParamDirectCircuitGen 2 mulTruncProdC :=
    intMatMulTrunc_hasParamDirectGen_param
      (fun _ a => a 0 + 1) (fun _ a => a 0 + 1) (fun _ a => a 0 + 1) bProdFn bProdFn
      (ls_add hdFn (ls_const 1)) (ls_add hdFn (ls_const 1)) (ls_add hdFn (ls_const 1)) hbProdFn hbProdFn
  let idProdBitsFn : ∀ n (a : Fin 2 → ℕ), Fin (prodMatBits n a) → Bool := fun n a idx =>
    let cell := idx.1 / bProdFn n a; let bit := idx.1 % bProdFn n a
    decide (cell / (a 0 + 1) = cell % (a 0 + 1) ∧ bit = 0)
  let treeC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    binaryTreeCombineCircuit (a 0) (prodMatBits n a) (mulTruncProdC n a)
      (by dsimp only [mulTruncProdC, prodMatBits, dFn]; rw [intMatMulTrunc_numInputs]; ring)
      (by dsimp only [mulTruncProdC, prodMatBits, dFn]; rw [intMatMulTrunc_numOutputs])
      (idProdBitsFn n a)
  have htreeC : HasParamDirectCircuitGen 2 treeC := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 2 dFn prodMatBits mulTruncProdC _ _ idProdBitsFn
      hdFn hprodMatBits hmulTruncProdC ?_
    let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let bp3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bProdFn n fun i => q i.castSucc
    let idx3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj (Fin.castSucc 0)
    have hbp3 := isLogspaceComputableFn_weakenLast hbProdFn
    have hidx3 : IsLogspaceComputableFn 3 idx3 := ls_proj (Fin.last 2)
    let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q / bp3 n q
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => idx3 n q % bp3 n q
    let dp1_3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => d3 n q + 1
    let r3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q / dp1_3 n q
    let c3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q % dp1_3 n q
    have hcell3 := ls_div hidx3 hbp3
    have hbit3 := ls_mod hidx3 hbp3
    have hdp1_3 := ls_add hd3 (ls_const 1)
    have hr3 := ls_div hcell3 hdp1_3
    have hc3 := ls_mod hcell3 hdp1_3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt idx3 (fun n q => prodMatBits n fun i => q i.castSucc) _ _
        hidx3 (isLogspaceComputableFn_weakenLast hprodMatBits)
        (ls_ifEq hr3 hc3
          (ls_ifEq hbit3 (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
        (ls_const 0))
    dsimp only [idProdBitsFn, prodMatBits, bp3, bProdFn, d3, idx3, cell3, bit3, dp1_3, r3, c3, dFn, bFn]
    by_cases hlt : q (Fin.last 2) < (q (Fin.castSucc 0) + 1) * (q (Fin.castSucc 0) + 1) *
        bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1))
    · rw [dif_pos hlt, if_pos hlt]
      by_cases hrc : q (Fin.last 2) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) / (q (Fin.castSucc 0) + 1) =
          q (Fin.last 2) / bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) % (q (Fin.castSucc 0) + 1)
      · rw [if_pos hrc]
        by_cases h0 : q (Fin.last 2) % bkzBProd (q (Fin.castSucc 0)) (q (Fin.castSucc 1)) = 0
        · rw [if_pos h0]; simp only [hrc, h0, and_self, decide_true, ↓reduceIte]
        · rw [if_neg h0]; simp only [h0, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · rw [if_neg hrc]; simp only [hrc, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  let prodAllC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (allStepsC n a) (treeC n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < a 0 * prodMatBits n a := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      dsimp only [allStepsC]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have hprodAllC : HasParamDirectCircuitGen 2 prodAllC :=
    composeCircuit_inr_id_gen allStepsC treeC hallStepsC htreeC (fun n a i => by
      dsimp only [allStepsC, treeC]; rw [shareParArrayCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _))
  let entryPerm : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (prodMatBits n a) (bProdFn n a) fun bit =>
      ⟨(a 0 * (a 0 + 1) + 0) * bProdFn n a + bit.1, mul_add_lt_mul_left (by nlinarith) bit.2⟩
  have hentryPerm : HasParamDirectCircuitGen 2 entryPerm := by
    refine wirePermCircuit_hasParamDirectGen prodMatBits bProdFn _ hprodMatBits hbProdFn ?_
    let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let bp3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bProdFn n fun i => q i.castSucc
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj (Fin.castSucc 0)
    have hbp3 := isLogspaceComputableFn_weakenLast hbProdFn
    have hbit3 : IsLogspaceComputableFn 3 bit3 := ls_proj (Fin.last 2)
    have hbr : IsLogspaceComputableFn 3 fun n q => (d3 n q * (d3 n q + 1) + 0) * bp3 n q + bit3 n q :=
      ls_add (ls_mul (ls_add (ls_mul hd3 (ls_add hd3 (ls_const 1))) (ls_const 0)) hbp3) hbit3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (isLogspaceComputableFn_ifLt bit3 bp3 _ _ hbit3 hbp3 hbr (ls_const 0))
    dsimp only [d3, bp3, bProdFn, bit3, dFn, bFn]; split_ifs <;> rfl
  let entryN0C : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (prodAllC n a) (entryPerm n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < prodMatBits n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [prodAllC, treeC]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; exact hi⟩)
  have hentryN0C : HasParamDirectCircuitGen 2 entryN0C :=
    composeCircuit_inr_id_gen prodAllC entryPerm hprodAllC hentryPerm (fun n a i => by
      dsimp only [prodAllC, treeC, entryPerm]
      rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let isZeroC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (entryN0C n a) (isZeroCircuit (bProdFn n a)) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < bProdFn n a := Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs _)
      dsimp only [entryN0C, entryPerm]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  have hisZeroC : HasParamDirectCircuitGen 2 isZeroC :=
    composeCircuit_inr_id_gen entryN0C (fun n a => isZeroCircuit (bProdFn n a)) hentryN0C
      (isZeroCircuit_hasParamDirectGen_param bProdFn hbProdFn) (fun n a i => by
        dsimp only [entryN0C, entryPerm]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs _))
  let notC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (isZeroC n a) (bitwiseNotCircuit 1) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 1 := Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)
      dsimp only [isZeroC]; rw [composeCircuit_numOutputs, isZeroCircuit_numOutputs]; exact hi⟩)
  have hnotC : HasParamDirectCircuitGen 2 notC :=
    composeCircuit_inr_id_gen isZeroC (fun _ _ => bitwiseNotCircuit 1) hisZeroC
      (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1)) (fun n a i => by
        dsimp only [isZeroC]; rw [composeCircuit_numOutputs, isZeroCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1))
  let zeroBaseC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun _ _ => constCircuit 0 1 (fun _ => true)
  have hzeroBaseC : HasParamDirectCircuitGen 2 zeroBaseC :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 1) _ (ls_const 0) (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ q => by by_cases hlt : q (Fin.last 2) < 1 <;> simp)
        (isLogspaceComputableFn_ifLt (fun _ q => q (Fin.last 2)) (fun _ _ => 1) _ _
          (ls_proj (Fin.last 2)) (ls_const 1) (ls_const 1) (ls_const 0)))
  have hite := hasParamDirectCircuitGen_ite dFn zeroBaseC notC hdFn hzeroBaseC hnotC
  refine hasParamDirectCircuitGen_congr (fun _ a => ?_) hite
  dsimp only [berkowitzDetNeZeroCircuit, dFn]
  by_cases hn0 : a 0 = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [notC, isZeroC, entryN0C, entryPerm, prodAllC, treeC, allStepsC, mulTruncProdC,
      idProdBitsFn, prodMatBits, bProdFn, dFn, bFn]
    refine composeCircuit_congr_eq (composeCircuit_congr_eq (composeCircuit_congr_eq
      (composeCircuit_congr_eq ?_ rfl (fun _ _ h => congrArg (Prod.mk 1) h)) rfl (fun _ _ h => congrArg (Prod.mk 1) h)) rfl (fun _ _ h => congrArg (Prod.mk 1) h)) rfl (fun _ _ h => congrArg (Prod.mk 1) h)
    exact shareParArrayCircuit_congr (a 0 * a 0 * a 1) ((a 0 + 1) * (a 0 + 1) * bkzBProd (a 0) (a 1)) (a 0)
      _ _ _ _ _ _ fun k => bkzStepMatWrap_eq hn0 k

lemma berkowitzDetNeZeroCircuit_hasParamDirectGen_param {k : ℕ}
    (d b : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k d) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n a => berkowitzDetNeZeroCircuit (d n a) (b n a)) :=
  hasParamDirectCircuitGen_compVec (fun _ p => berkowitzDetNeZeroCircuit (p 0) (p 1))
    berkowitzDetNeZeroCircuit_hasParamDirectGen_2
    (fun j => match j with | ⟨0, _⟩ => d | ⟨1, _⟩ => b)
    (fun j => match j with | ⟨0, _⟩ => hd | ⟨1, _⟩ => hb)

end RealCorankOneMonoids

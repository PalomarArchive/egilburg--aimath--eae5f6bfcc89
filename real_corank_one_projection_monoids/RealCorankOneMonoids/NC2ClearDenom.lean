module

public import RealCorankOneMonoids.NC2ParamGen

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

@[reducible] def clearDenomOut (d m B : ℕ) : ℕ :=
  m + d * m * (d * d * B + B + 5) + m * d * (d * d * B + B + 5) +
  m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) +
  m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) + m * m


@[reducible] def cdNi (d m B : ℕ) : ℕ :=
  m * d * d * (2 * B + 1)

@[reducible] def cdWInt (d B : ℕ) : ℕ :=
  d * d * B + B + 5

@[reducible] def cdWithConstsOut (d m B : ℕ) : ℕ :=
  1 + d * d * (B + 2) + cdNi d m B

def clearDenomWithConstsCircuit (d m B : ℕ) (_hm0 : m ≠ 0) (_hd0 : d ≠ 0) (_hb0 : B ≠ 0)
    (i : Fin m) : BoolCircuit :=
  let ni := cdNi d m B
  let wFac := B + 2
  let signedNums := shareParArrayCircuit ni wFac (d * d)
    (fun rc =>
      let base := (i.1 * d * d + rc.1) * (2 * B + 1)
      have hrcdd : i.1 * d * d + rc.1 < m * d * d := by
        have h1 := mul_add_lt_mul_left i.2 rc.2
        rw [← mul_assoc, ← mul_assoc] at h1
        exact h1
      let magWires := wirePermCircuit ni B fun k => ⟨base + 1 + k.1, by
        have hk : 1 + k.1 < 2 * B + 1 := by omega
        have h1 := mul_add_lt_mul_left hrcdd hk
        dsimp only [base, ni, cdNi]; omega⟩
      let magPad := constCircuit ni 2 (fun _ => false)
      let magIn := shareParCircuit magWires magPad
        (wirePermCircuit_numInputs_eq.trans constCircuit_numInputs_eq.symm)
      have hmagIn_in : magIn.numInputs = ni :=
        shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq
      have hmagIn_out : magIn.numOutputs = wFac :=
        shareParCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq constCircuit_numOutputs_eq
      let mag := composeCircuit magIn (wirePermCircuit (B + 2) wFac id)
        (fun k => Sum.inr ⟨k.1, Nat.lt_of_lt_of_eq k.2 hmagIn_out.symm⟩)
      have hmag_in : mag.numInputs = ni := composeCircuit_numInputs_eq hmagIn_in
      have hmag_out : mag.numOutputs = wFac := composeCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq
      let negMag := composeCircuit mag (negTwosCircuit wFac)
        (fun k => Sum.inr ⟨k.1,
          Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wFac)) hmag_out.symm⟩)
      have hnegMag_in : negMag.numInputs = ni := composeCircuit_numInputs_eq hmag_in
      have hnegMag_out : negMag.numOutputs = wFac :=
        composeCircuit_numOutputs_eq (negTwosCircuit_numOutputs wFac)
      let muxPair := shareParCircuit negMag mag (hnegMag_in.trans hmag_in.symm)
      have hmuxPair_in : muxPair.numInputs = ni := shareParCircuit_numInputs_eq hnegMag_in
      have hmuxPair_out : muxPair.numOutputs = wFac + wFac :=
        shareParCircuit_numOutputs_eq hnegMag_out hmag_out
      composeCircuit muxPair (muxCircuit wFac) fun k =>
        have hk2 : k.1 < 1 + 2 * wFac := Nat.lt_of_lt_of_eq k.2 (muxCircuit_numInputs wFac)
        if hk0 : k.1 = 0 then Sum.inl ⟨base, Nat.lt_of_lt_of_eq (by
          have h := mul_add_lt_mul_left hrcdd (Nat.zero_lt_succ (2 * B))
          dsimp only [base, ni, cdNi]; omega) hmuxPair_in.symm⟩
        else Sum.inr ⟨k.1 - 1, Nat.lt_of_lt_of_eq (by omega) hmuxPair_out.symm⟩)
    (fun _ => composeCircuit_numInputs_eq (shareParCircuit_numInputs_eq
      (composeCircuit_numInputs_eq (composeCircuit_numInputs_eq
        (shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq)))))
    (fun _ => composeCircuit_numOutputs_eq (muxCircuit_numOutputs wFac))
  let zeroC := constCircuit ni 1 (fun _ => false)
  let zeroAndSN := shareParCircuit zeroC signedNums
    (constCircuit_numInputs_eq.trans shareParArrayCircuit_numInputs_eq.symm)
  let idWire := wirePermCircuit ni ni id
  shareParCircuit zeroAndSN idWire
    ((shareParCircuit_numInputs_eq constCircuit_numInputs_eq).trans wirePermCircuit_numInputs_eq.symm)

@[simp] lemma clearDenomWithConstsCircuit_numInputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).numInputs = cdNi d m B := by
  dsimp only [clearDenomWithConstsCircuit]
  exact shareParCircuit_numInputs_eq (shareParCircuit_numInputs_eq constCircuit_numInputs_eq)

@[simp] lemma clearDenomWithConstsCircuit_numOutputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).numOutputs = cdWithConstsOut d m B := by
  dsimp only [clearDenomWithConstsCircuit]
  exact shareParCircuit_numOutputs_eq
    (shareParCircuit_numOutputs_eq constCircuit_numOutputs_eq shareParArrayCircuit_numOutputs_eq)
    wirePermCircuit_numOutputs_eq

def clearDenomDEntriesSC (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) : SC (cdNi d m B) (cdWInt d B + d * d * cdWInt d B) :=
  let ni := cdNi d m B
  let wInt := cdWInt d B
  let wFac := B + 2
  let wMul := max (d * d * wFac) 2
  let wc : SC ni (1 + d * d * wFac + ni) :=
    scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
      (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
      (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i)
  let iterMulSC := scOf (iterMulCircuit (d * d) wFac)
    (iterMulCircuit_numInputs (d * d) wFac) (iterMulCircuit_numOutputs (d * d) wFac)
  let extSC := scOf (extendSignCircuit wMul wInt)
    (extendSignCircuit_numInputs wMul wInt) (extendSignCircuit_numOutputs wMul wInt)
  let qProdRaw := scPipe wc iterMulSC fun idx =>
    let rc' := idx.1 / wFac
    let bit := idx.1 % wFac
    have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
    if hbit : bit < B then
      ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
        have hrcdd : i.1 * d * d + rc' < m * d * d := by
          have h1 := mul_add_lt_mul_left i.2 hrc'
          rw [← mul_assoc, ← mul_assoc] at h1
          exact h1
        have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
        dsimp only [ni, cdNi]; omega⟩
    else ⟨0, by dsimp only [ni, cdNi]; omega⟩
  let qProd := scPipeDirect qProdRaw extSC
  let subSC := scOf (subTwosCircuit wInt)
    (subTwosCircuit_numInputs wInt) (subTwosCircuit_numOutputs wInt)
  let negSC := scOf (negTwosCircuit wInt)
    (negTwosCircuit_numInputs wInt) (negTwosCircuit_numOutputs wInt)
  let dEntry (rc : Fin (d * d)) : SC ni wInt :=
    let r := rc.1 / d
    let c := rc.1 % d
    let qpRaw := scPipe wc iterMulSC fun idx =>
      let rc' := idx.1 / wFac
      let bit := idx.1 % wFac
      have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
      if hEq : rc' = rc.1 then
        ⟨1 + (rc.1 * wFac + bit), by
          have hbit : bit < wFac := Nat.mod_lt _ (Nat.succ_pos _)
          have h1 := mul_add_lt_mul_left rc.2 hbit
          omega⟩
      else if hbit : bit < B then
        ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
          have hrcdd : i.1 * d * d + rc' < m * d * d := by
            have h1 := mul_add_lt_mul_left i.2 hrc'
            rw [← mul_assoc, ← mul_assoc] at h1
            exact h1
          have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
          dsimp only [ni, cdNi]; omega⟩
      else ⟨0, by dsimp only [ni, cdNi]; omega⟩
    let qp := scPipeDirect qpRaw extSC
    if r = c then
      scPipeDirect (scCastOut (two_mul wInt).symm (scShare qProd qp)) subSC
    else
      scPipeDirect qp negSC
  let dEntries := scArray ni wInt (d * d) dEntry
  scShare qProd dEntries

private def clearDenomDEntriesCircuit (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) : BoolCircuit :=
  (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c

@[simp] private lemma clearDenomDEntriesCircuit_numInputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomDEntriesCircuit d m B hm0 hd0 hb0 i).numInputs = cdNi d m B :=
  (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).hIn

@[simp] private lemma clearDenomDEntriesCircuit_numOutputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomDEntriesCircuit d m B hm0 hd0 hb0 i).numOutputs =
      cdWInt d B + d * d * cdWInt d B :=
  (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).hOut

def clearDenomPivotSC (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) : SC (cdNi d m B) (1 + (d + d)) :=
  let ni := cdNi d m B
  let wInt := cdWInt d B
  let qd : SC ni (wInt + d * d * wInt) := clearDenomDEntriesSC d m B hm0 hd0 hb0 i
  let isZeroSC := scOf (isZeroCircuit wInt)
    (isZeroCircuit_numInputs wInt) (isZeroCircuit_numOutputs wInt)
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let treeSC := scOf (balancedBoolTreeCircuit (d * d) false)
    (balancedBoolTreeCircuit_numInputs (d * d) false)
    (balancedBoolTreeCircuit_numOutputs (d * d) false)
  let prioSC := scOf (priorityFirstCircuit d)
    (priorityFirstCircuit_numInputs d) (priorityFirstCircuit_numOutputs d)
  let maskSC := scOf (maskCircuit d) (maskCircuit_numInputs d) (maskCircuit_numOutputs d)
  let isIdChecks := scArray ni 1 (d * d) fun rc =>
    scPipe qd isZeroSC fun k =>
      have hProd := mul_add_lt_mul_left rc.2 k.2
      ⟨wInt + rc.1 * wInt + k.1, by omega⟩
  let isIdMatI := scPipeDirect (scCastOut (mul_one (d * d)) isIdChecks) treeSC
  let pivotFlags := scArray ni 1 d fun p =>
    let diagZero := scPipe qd isZeroSC fun k =>
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 p.2) k.2
      ⟨wInt + (p.1 * d + p.1) * wInt + k.1, by omega⟩
    scPipeDirect diagZero not1SC
  let pivotOneHot := scPipeDirect (scCastOut (mul_one d) pivotFlags) prioSC
  let notId := scPipeDirect isIdMatI not1SC
  let activePivot := scPipeDirect (scShare notId pivotOneHot) maskSC
  scShare isIdMatI (scShare pivotOneHot activePivot)

private def clearDenomPivotCircuit (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) : BoolCircuit :=
  (clearDenomPivotSC d m B hm0 hd0 hb0 i).c

@[simp] private lemma clearDenomPivotCircuit_numInputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomPivotCircuit d m B hm0 hd0 hb0 i).numInputs = cdNi d m B :=
  (clearDenomPivotSC d m B hm0 hd0 hb0 i).hIn

@[simp] private lemma clearDenomPivotCircuit_numOutputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomPivotCircuit d m B hm0 hd0 hb0 i).numOutputs = 1 + (d + d) :=
  (clearDenomPivotSC d m B hm0 hd0 hb0 i).hOut

def clearDenomPerMatSC (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) :
    SC (cdNi d m B)
      (1 + d * (d * d * B + B + 5) + d * (d * d * B + B + 5) + (d * d * B + B + 5) +
        (d * d * B + B + 5)) :=
  let ni := cdNi d m B
  let wInt := cdWInt d B
  let qd : SC ni (wInt + d * d * wInt) := clearDenomDEntriesSC d m B hm0 hd0 hb0 i
  let pv : SC ni (1 + (d + d)) := clearDenomPivotSC d m B hm0 hd0 hb0 i
  let qProd := scPipe qd (scWire wInt wInt id) fun k => ⟨k.1, by omega⟩
  let isIdMatI := scPipe pv (scWire 1 1 id) fun _ => ⟨0, by omega⟩
  let pivotOneHot := scPipe pv (scWire d d id) fun k => ⟨1 + k.1, by omega⟩
  let activePivot := scPipe pv (scWire d d id) fun k => ⟨1 + d + k.1, by omega⟩
  let selSC := scOf (selectOneHotCircuit d wInt)
    (selectOneHotCircuit_numInputs d wInt) (selectOneHotCircuit_numOutputs d wInt)
  let muxSC := scOf (muxCircuit wInt) (muxCircuit_numInputs wInt) (muxCircuit_numOutputs wInt)
  let uCol := scArray ni wInt d fun r =>
    let cands := scArray ni wInt d fun p =>
      scPipe qd (scWire wInt wInt id) fun k =>
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 p.2) k.2
        ⟨wInt + (r.1 * d + p.1) * wInt + k.1, by omega⟩
    scPipeDirect (scShare activePivot cands) selSC
  let fRow := scArray ni wInt d fun c =>
    let cands := scArray ni wInt d fun p =>
      scPipe qd (scWire wInt wInt id) fun k =>
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 c.2) k.2
        ⟨wInt + (p.1 * d + c.1) * wInt + k.1, by omega⟩
    scPipeDirect (scShare activePivot cands) selSC
  let diagCands := scArray ni wInt d fun p =>
    scPipe qd (scWire wInt wInt id) fun k =>
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 p.2) k.2
      ⟨wInt + (p.1 * d + p.1) * wInt + k.1, by omega⟩
  let nonIdDiag := scPipeDirect (scShare pivotOneHot diagCands) selSC
  let oneAndDiag := scShare (scConst ni wInt (fun b => decide (b.1 = 0))) nonIdDiag
  let diagSel :=
    scPipeDirect (scCastOut (congrArg (1 + ·) (two_mul wInt).symm) (scShare isIdMatI oneAndDiag))
      muxSC
  scCastOut (by dsimp only [wInt, cdWInt]; ring)
    (scShare isIdMatI (scShare uCol (scShare fRow (scShare diagSel qProd))))

private def clearDenomPerMatCircuit (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (i : Fin m) : BoolCircuit :=
  (clearDenomPerMatSC d m B hm0 hd0 hb0 i).c

@[simp] private lemma clearDenomPerMatCircuit_numInputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomPerMatCircuit d m B hm0 hd0 hb0 i).numInputs = m * d * d * (2 * B + 1) :=
  (clearDenomPerMatSC d m B hm0 hd0 hb0 i).hIn

@[simp] private lemma clearDenomPerMatCircuit_numOutputs (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) (i : Fin m) :
    (clearDenomPerMatCircuit d m B hm0 hd0 hb0 i).numOutputs =
      1 + d * (d * d * B + B + 5) + d * (d * d * B + B + 5) + (d * d * B + B + 5) + (d * d * B + B + 5) :=
  (clearDenomPerMatSC d m B hm0 hd0 hb0 i).hOut

/-- Cleared-denominator rational-to-integer preprocessing stage for `(d, m, B)` payload
(`m * d * d * (2 * B + 1)` bits): outputs `isId` (`m` bits), `U_int` (`d * m * wInt`),
`F_int` (`m * d * wInt`), `T_num` (`m * m * wT`), `T_den` (`m * m * wT`), and `contactArc` (`m * m` bits),
where `wInt = d * d * B + B + 5` and `wT = 2 * wInt + Nat.log 2 (d + 1) + 2`. -/
def clearDenomStageSC (d m B : ℕ) :
    SC (m * d * d * (2 * B + 1))
      (m + d * m * (d * d * B + B + 5) + m * d * (d * d * B + B + 5) +
        m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) +
        m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) + m * m) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let outLen := m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + m * m
  if hdeg : m = 0 ∨ d = 0 ∨ B = 0 then scConst ni outLen (fun _ => false)
  else
    let hm0 : m ≠ 0 := fun h => hdeg (Or.inl h)
    let hd0 : d ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
    let hb0 : B ≠ 0 := fun h => hdeg (Or.inr (Or.inr h))
    let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
    let allMats := scArray ni pmStride m (clearDenomPerMatSC d m B hm0 hd0 hb0)
    let isIdVec := scPipe allMats (scWire m m id) fun i =>
      ⟨i.1 * pmStride, by
        have hpos : 0 < pmStride :=
          Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _) _
        exact mul_add_lt_mul_left i.2 hpos⟩
    let uMat := scPipe allMats (scWire (d * m * wInt) (d * m * wInt) id) fun k =>
      let cell := k.1 / wInt
      let bit := k.1 % wInt
      let r := cell / m
      let i := cell % m
      have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
      have hr : r < d := div_div_lt_of_lt_mul3 k.2
      have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
      ⟨i * pmStride + (1 + r * wInt + bit), by
        have hrw : r * wInt + bit < d * wInt := mul_add_lt_mul_left hr hbit
        have hloc : 1 + r * wInt + bit < pmStride := by dsimp only [pmStride]; omega
        exact mul_add_lt_mul_left hi hloc⟩
    let fMat := scPipe allMats (scWire (m * d * wInt) (m * d * wInt) id) fun k =>
      let cell := k.1 / wInt
      let bit := k.1 % wInt
      let i := cell / d
      let c := cell % d
      have hc : c < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
      have hi : i < m := div_div_lt_of_lt_mul3 k.2
      have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
      ⟨i * pmStride + (1 + d * wInt + c * wInt + bit), by
        have hcw : c * wInt + bit < d * wInt := mul_add_lt_mul_left hc hbit
        have hloc : 1 + d * wInt + c * wInt + bit < pmStride := by dsimp only [pmStride]; omega
        exact mul_add_lt_mul_left hi hloc⟩
    let fAndU := scCastOut (add_mul (m * d) (d * m) wInt).symm (scShare fMat uMat)
    let intMulSC := scOf (intMatMulCircuit m m d wInt)
      (intMatMulCircuit_numInputs m m d wInt) (intMatMulCircuit_numOutputs m m d wInt)
    let tNum := scPipeDirect fAndU intMulSC
    let mulSC := scOf (mulCircuit wInt) (mulCircuit_numInputs wInt) (mulCircuit_numOutputs wInt)
    let ext2SC := scOf (extendSignCircuit (2 * wInt) wT)
      (extendSignCircuit_numInputs (2 * wInt) wT) (extendSignCircuit_numOutputs (2 * wInt) wT)
    let tDen := scArray ni wT (m * m) fun ij =>
      let i := ij.1 / m
      let j := ij.1 % m
      have hi : i < m := div_lt_of_lt_mul_left ij.2
      have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
      let diagMul := scPipe allMats mulSC fun k =>
        if hk : k.1 < wInt then
          ⟨i * pmStride + (1 + d * wInt + d * wInt + k.1), by
            have hloc : 1 + d * wInt + d * wInt + k.1 < pmStride := by dsimp only [pmStride]; omega
            exact mul_add_lt_mul_left hi hloc⟩
        else
          ⟨j * pmStride + (1 + d * wInt + d * wInt + wInt + (k.1 - wInt)), by
            have hloc : 1 + d * wInt + d * wInt + wInt + (k.1 - wInt) < pmStride := by
              dsimp only [pmStride]; omega
            exact mul_add_lt_mul_left hj hloc⟩
      scPipeDirect diagMul ext2SC
    let isZeroSC := scOf (isZeroCircuit wT) (isZeroCircuit_numInputs wT) (isZeroCircuit_numOutputs wT)
    let not1SC := scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
    let contactArc := scArray ni 1 (m * m) fun ij =>
      let isZ := scPipe tNum isZeroSC fun k =>
        ⟨ij.1 * wT + k.1, mul_add_lt_mul_left ij.2 k.2⟩
      scPipeDirect isZ not1SC
    scCastOut (by dsimp only [wInt, wT]; ring)
      (scShare isIdVec (scShare uMat (scShare fMat
        (scShare tNum (scShare tDen (scCastOut (mul_one (m * m)) contactArc))))))

def clearDenomStageCircuit (d m B : ℕ) : BoolCircuit :=
  (clearDenomStageSC d m B).c

@[simp] lemma clearDenomStageCircuit_numInputs (d m B : ℕ) :
    (clearDenomStageCircuit d m B).numInputs = m * d * d * (2 * B + 1) :=
  (clearDenomStageSC d m B).hIn

@[simp] lemma clearDenomStageCircuit_numOutputs (d m B : ℕ) :
    (clearDenomStageCircuit d m B).numOutputs =
      m + d * m * (d * d * B + B + 5) + m * d * (d * d * B + B + 5) +
      m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) +
      m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) + m * m :=
  (clearDenomStageSC d m B).hOut


/-! ### Auxiliary Bitvector, Encoding, and Pivot Lemmas -/

private lemma eval_unfold {C₁ C₂ : BoolCircuit} (h : C₁ = C₂)
    (x : Fin C₁.numInputs → Bool) (o : Fin C₁.numOutputs) :
    C₁.eval x o = C₂.eval (fun i => x ⟨i.1, h ▸ i.2⟩) ⟨o.1, h ▸ o.2⟩ :=
  boolCircuit_eval_congr h _ _ (fun _ _ _ => rfl) _ _ rfl

private def scEval {ni no : ℕ} (a : SC ni no) (x : Fin ni → Bool) (o : Fin no) : Bool :=
  a.c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 a.hIn⟩)
    ⟨o.1, Nat.lt_of_lt_of_eq o.2 a.hOut.symm⟩

private lemma scEval_of {ni no : ℕ} (c : BoolCircuit) (hi : c.numInputs = ni) (ho : c.numOutputs = no)
    (x : Fin ni → Bool) (o : Fin no) :
    scEval (scOf c hi ho) x o =
      c.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hi⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

private lemma scEval_castOut {ni no no' : ℕ} (h : no = no') (a : SC ni no)
    (x : Fin ni → Bool) (o : Fin no') :
    scEval (scCastOut h a) x o = scEval a x ⟨o.1, h ▸ o.2⟩ := rfl

private lemma scEval_const {ni no : ℕ} (v : Fin no → Bool) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scConst ni no v) x o = v o := by
  dsimp only [scEval]; exact scConst_eval v _ _

private lemma scEval_wire {ni no : ℕ} (w : Fin no → Fin ni) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scWire ni no w) x o = x (w o) := by
  dsimp only [scEval]; exact scWire_eval w _ _

private lemma scEval_share {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scShare a b) x o =
      if h : o.1 < no₁ then scEval a x ⟨o.1, h⟩ else scEval b x ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval]
  rw [scShare_eval]

private lemma scEval_pipe {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin no₁) (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipe a b w) x o = scEval b (fun k => scEval a x (w k)) o := by
  dsimp only [scEval]
  rw [scPipe_eval]
  exact boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 =>
    boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl

private lemma scEval_pipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipeDirect a b) x o = scEval b (fun k => scEval a x k) o :=
  scEval_pipe a b id x o

private lemma scEval_array {ni ho cnt : ℕ} (f : Fin cnt → SC ni ho)
    (x : Fin ni → Bool) (o : Fin (cnt * ho)) :
    have hho : 0 < ho := by
      by_contra h0; push Not at h0
      have h0' : ho = 0 := by omega
      subst h0'; exact Fin.elim0 (o.cast (Nat.mul_zero cnt))
    scEval (scArray ni ho cnt f) x o =
      scEval (f ⟨o.1 / ho, div_lt_of_lt_mul_left o.2⟩) x ⟨o.1 % ho, Nat.mod_lt _ hho⟩ := by
  intro hho
  dsimp only [scEval]
  rw [scArray_eval]

private lemma sharePar_eval_clean {ni no₁ no₂ : ℕ} (C₁ C₂ : BoolCircuit)
    (h₁ : C₁.numInputs = ni) (h₂ : C₂.numInputs = ni)
    (ho₁ : C₁.numOutputs = no₁) (ho₂ : C₂.numOutputs = no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    (shareParCircuit C₁ C₂ (h₁.trans h₂.symm)).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (shareParCircuit_numInputs_eq h₁)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (shareParCircuit_numOutputs_eq ho₁ ho₂).symm⟩ =
    if h : o.1 < no₁ then
      C₁.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 h₁⟩) ⟨o.1, Nat.lt_of_lt_of_eq h ho₁.symm⟩
    else
      C₂.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 h₂⟩) ⟨o.1 - no₁, Nat.lt_of_lt_of_eq (by omega) ho₂.symm⟩ := by
  rw [shareParCircuit_eval]
  by_cases h : o.1 < no₁
  · rw [dif_pos (by dsimp only; rw [ho₁]; exact h), dif_pos h]
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  · rw [dif_neg (by dsimp only; rw [ho₁]; exact h), dif_neg h]
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; rw [ho₁])

private lemma int_eq_of_signed_window_emod_eq {M x y : ℤ} (hx1 : -M ≤ x) (hx2 : x < M)
    (hy1 : -M ≤ y) (hy2 : y < M) (hmod : x % (2 * M) = y % (2 * M)) : x = y := by
  have hx' : (x + M) % (2 * M) = x + M := Int.emod_eq_of_lt (by omega) (by omega)
  have hy' : (y + M) % (2 * M) = y + M := Int.emod_eq_of_lt (by omega) (by omega)
  have heq : (x + M) % (2 * M) = (y + M) % (2 * M) := by
    rw [Int.add_emod, hmod, ← Int.add_emod]
  rw [hx', hy'] at heq
  omega

private lemma bitsToInt_eq_of_zmod {b : ℕ} (hb : 1 ≤ b) (v : Fin b → Bool) (z : ℤ)
    (hz1 : -(2 ^ (b - 1) : ℤ) ≤ z) (hz2 : z < (2 ^ (b - 1) : ℤ))
    (hzm : (bitsToNat v : ZMod (2 ^ b)) = (z : ZMod (2 ^ b))) :
    bitsToInt v = z := by
  have hb_pos : 0 < b := by omega
  have hvb := bitsToInt_bounds hb_pos v
  have hpow : (2 ^ b : ℤ) = 2 * (2 ^ (b - 1) : ℤ) := by
    have : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
    conv_lhs => rw [this, pow_succ']
  have hzm' : ((bitsToInt v : ℤ) : ZMod (2 ^ b)) = (z : ZMod (2 ^ b)) := by
    have h1 : ((bitsToInt v : ℤ) : ZMod (2 ^ b)) = ((bitsToInt v % (2 ^ b : ℤ) : ℤ) : ZMod (2 ^ b)) := by
      rw [show (2 ^ b : ℤ) = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, ZMod.intCast_mod]
    rw [h1, bitsToInt_emod_eq_bitsToNat hb_pos v, Int.cast_natCast, hzm]
  have hdvd : ((2 ^ b : ℕ) : ℤ) ∣ (bitsToInt v - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hzm']
  have hmod : bitsToInt v % (2 ^ b : ℤ) = z % (2 ^ b : ℤ) := by
    have h2 : (2 ^ b : ℤ) ∣ (bitsToInt v - z) := by exact_mod_cast hdvd
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h2)
  rw [hpow] at hmod
  exact int_eq_of_signed_window_emod_eq hvb.1 hvb.2 hz1 hz2 hmod

private lemma bitsToInt_signExt_add {wIn : ℕ} (hw : 1 ≤ wIn) (v : Fin wIn → Bool) (k : ℕ) :
    bitsToInt (fun i : Fin (wIn + k) => if h : i.1 < wIn then v ⟨i.1, h⟩ else v ⟨wIn - 1, by omega⟩) =
      bitsToInt v := by
  induction k with
  | zero =>
    refine bitsToInt_congr (Nat.add_zero wIn) _ v fun i h1 h2 => ?_
    dsimp only; rw [dif_pos h2]
  | succ k ih =>
    let u : Fin (wIn + k) → Bool := fun i =>
      if h : i.1 < wIn then v ⟨i.1, h⟩ else v ⟨wIn - 1, by omega⟩
    have hstep := bitsToInt_signExt_succ (by omega : 1 ≤ wIn + k) u
    have hcongr : bitsToInt (fun i : Fin (wIn + (k + 1)) =>
        if h : i.1 < wIn then v ⟨i.1, h⟩ else v ⟨wIn - 1, by omega⟩) =
        bitsToInt (fun i : Fin (wIn + k + 1) =>
          if h : i.1 < wIn + k then u ⟨i.1, h⟩ else u ⟨wIn + k - 1, by omega⟩) := by
      refine bitsToInt_congr (Nat.add_assoc wIn k 1).symm _ _ fun i h1 h2 => ?_
      dsimp only [u]
      by_cases hi1 : i < wIn
      · rw [dif_pos hi1, dif_pos (by omega), dif_pos hi1]
      · rw [dif_neg hi1]
        by_cases hi2 : i < wIn + k
        · rw [dif_pos hi2, dif_neg hi1]
        · rw [dif_neg hi2]
          by_cases hk0 : k = 0
          · subst hk0
            rw [dif_pos (by omega)]
            exact congrArg v (Fin.ext (by dsimp only; omega))
          · rw [dif_neg (by omega)]
    rw [hcongr, hstep, ih]

private lemma bitsToNat_eq_sum_range {n : ℕ} (v : Fin n → Bool) :
    bitsToNat v = ∑ i ∈ Finset.range n, if h : i < n then (if v ⟨i, h⟩ then 2 ^ i else 0) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < n then (if v ⟨i, h⟩ then 2 ^ i else 0) else 0) n]
  unfold bitsToNat
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

private lemma bitsToNat_trunc_emod {wOut wIn : ℕ} (hle : wOut ≤ wIn) (v : Fin wIn → Bool) :
    bitsToNat v % 2 ^ wOut = bitsToNat (fun o : Fin wOut => v ⟨o.1, lt_of_lt_of_le o.2 hle⟩) := by
  have hsplit_aux : ∀ k (hk : wOut + k ≤ wIn),
      (∑ i ∈ Finset.range (wOut + k), if h : i < wIn then (if v ⟨i, h⟩ then 2 ^ i else 0) else 0) =
      bitsToNat (fun o : Fin wOut => v ⟨o.1, lt_of_lt_of_le o.2 hle⟩) +
      ∑ i ∈ Finset.range k, if h : wOut + i < wIn then (if v ⟨wOut + i, h⟩ then 2 ^ (wOut + i) else 0) else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [bitsToNat_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < wOut := Finset.mem_range.mp hi
      rw [dif_pos (lt_of_lt_of_le hi' hle), dif_pos hi']
    | succ k ih =>
      rw [show wOut + (k + 1) = (wOut + k) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (by omega), add_assoc]
  have hsplit : bitsToNat v =
      bitsToNat (fun o : Fin wOut => v ⟨o.1, lt_of_lt_of_le o.2 hle⟩) +
      ∑ i ∈ Finset.range (wIn - wOut),
        if h : wOut + i < wIn then (if v ⟨wOut + i, h⟩ then 2 ^ (wOut + i) else 0) else 0 := by
    rw [bitsToNat_eq_sum_range]
    have hsum := hsplit_aux (wIn - wOut) (by omega)
    have hrange : Finset.range wIn = Finset.range (wOut + (wIn - wOut)) := by
      congr 1; omega
    rw [hrange]
    exact hsum
  have hdvd : 2 ^ wOut ∣ ∑ i ∈ Finset.range (wIn - wOut),
      if h : wOut + i < wIn then (if v ⟨wOut + i, h⟩ then 2 ^ (wOut + i) else 0) else 0 := by
    refine Finset.dvd_sum fun i _ => ?_
    split_ifs
    · rw [pow_add]; exact dvd_mul_right _ _
    · exact dvd_zero _
    · exact dvd_zero _
  rw [hsplit, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (bitsToNat_lt_two_pow _)]

/-- `extendSignCircuit wIn wOut` preserves `bitsToInt` in both regimes (`wIn ≤ wOut` sign-extension
and `wOut < wIn` truncation) whenever `bitsToInt v` fits in signed `wOut`-bit range. -/
private lemma bitsToInt_extendSign_eq (wIn wOut : ℕ) (hwIn : 1 ≤ wIn) (hwOut : 1 ≤ wOut)
    (v : Fin wIn → Bool)
    (hlo : -(2 ^ (wOut - 1) : ℤ) ≤ bitsToInt v)
    (hhi : bitsToInt v < (2 ^ (wOut - 1) : ℤ)) :
    bitsToInt (fun o : Fin wOut =>
      (extendSignCircuit wIn wOut).eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (extendSignCircuit_numInputs wIn wOut)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (extendSignCircuit_numOutputs wIn wOut).symm⟩) =
      bitsToInt v := by
  have heval : (fun o : Fin wOut =>
      (extendSignCircuit wIn wOut).eval
        (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (extendSignCircuit_numInputs wIn wOut)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (extendSignCircuit_numOutputs wIn wOut).symm⟩) =
      fun o : Fin wOut => if h : o.1 < wIn then v ⟨o.1, h⟩ else v ⟨wIn - 1, by omega⟩ := by
    funext o; exact extendSignCircuit_eval wIn wOut hwIn v o
  rw [heval]
  by_cases hle : wIn ≤ wOut
  · have hsum : wOut = wIn + (wOut - wIn) := (Nat.add_sub_of_le hle).symm
    have hcongr := bitsToInt_congr hsum
      (fun o : Fin wOut => if h : o.1 < wIn then v ⟨o.1, h⟩ else v ⟨wIn - 1, by omega⟩)
      (fun o : Fin (wIn + (wOut - wIn)) => if h : o.1 < wIn then v ⟨o.1, h⟩ else v ⟨wIn - 1, by omega⟩)
      (fun _ _ _ => rfl)
    rw [hcongr]
    exact bitsToInt_signExt_add hwIn v (wOut - wIn)
  · have hlt : wOut ≤ wIn := by omega
    let out : Fin wOut → Bool := fun o => v ⟨o.1, lt_of_lt_of_le o.2 hlt⟩
    have hout_eq : (fun o : Fin wOut => if h : o.1 < wIn then v ⟨o.1, h⟩ else v ⟨wIn - 1, by omega⟩) = out := by
      funext o; dsimp only [out]; rw [dif_pos (lt_of_lt_of_le o.2 hlt)]
    rw [hout_eq]
    have hvb := bitsToInt_bounds (by omega : 0 < wOut) out
    have hpow : (2 ^ wOut : ℤ) = 2 * (2 ^ (wOut - 1) : ℤ) := by
      have : wOut = (wOut - 1) + 1 := (Nat.sub_add_cancel hwOut).symm
      conv_lhs => rw [this, pow_succ']
    have hdvd : (2 ^ wOut : ℤ) ∣ (2 ^ wIn : ℤ) := by
      rw [show wIn = wOut + (wIn - wOut) by omega, pow_add]
      exact dvd_mul_right _ _
    have hmod_v : bitsToInt v % (2 ^ wOut : ℤ) = (bitsToNat out : ℤ) := by
      have h1 : bitsToInt v % (2 ^ wOut : ℤ) = (bitsToInt v % (2 ^ wIn : ℤ)) % (2 ^ wOut : ℤ) :=
        (Int.emod_emod_of_dvd (bitsToInt v) hdvd).symm
      rw [h1, bitsToInt_emod_eq_bitsToNat (by omega : 0 < wIn) v]
      have h2 := bitsToNat_trunc_emod hlt v
      exact_mod_cast h2
    have hmod_eq : bitsToInt out % (2 ^ wOut : ℤ) = bitsToInt v % (2 ^ wOut : ℤ) := by
      rw [bitsToInt_emod_eq_bitsToNat (by omega : 0 < wOut) out, hmod_v]
    rw [hpow] at hmod_eq
    exact int_eq_of_signed_window_emod_eq hvb.1 hvb.2 hlo hhi hmod_eq

private lemma bitsToInt_zero_pad {b B : ℕ} (hB : B + 1 ≤ b) (v : Fin b → Bool) (x : ℕ)
    (hx : x < 2 ^ B)
    (hlo : ∀ k : Fin B, v ⟨k.1, by omega⟩ = decide ((x / 2 ^ k.1) % 2 = 1))
    (hhi : ∀ k : Fin b, B ≤ k.1 → v k = false) :
    bitsToInt v = (x : ℤ) := by
  have hb_pos : 0 < b := by omega
  have hmsb : v ⟨b - 1, by omega⟩ = false := hhi ⟨b - 1, by omega⟩ (by dsimp only; omega)
  rw [bitsToInt_msb_false hb_pos v hmsb]
  have hnat : bitsToNat v = x := by
    have htrunc := bitsToNat_trunc_emod (by omega : B ≤ b) v
    have hsub : bitsToNat v < 2 ^ B := by
      have h1 : bitsToNat v = bitsToNat (fun o : Fin B => v ⟨o.1, by omega⟩) := by
        rw [bitsToNat_eq_sum_range, bitsToNat_eq_sum_range]
        have hsum_all : ∀ k (hk : B + k ≤ b),
            (∑ i ∈ Finset.range (B + k), if h : i < b then (if v ⟨i, h⟩ then 2 ^ i else 0) else 0) =
            ∑ i ∈ Finset.range B, if h : i < B then (if v ⟨i, by omega⟩ then 2 ^ i else 0) else 0 := by
          intro k hk
          induction k with
          | zero =>
            simp only [Nat.add_zero]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i < B := Finset.mem_range.mp hi
            rw [dif_pos (by omega), dif_pos hi']
          | succ k ih =>
            rw [show B + (k + 1) = (B + k) + 1 by omega, Finset.sum_range_succ, ih (by omega)]
            rw [dif_pos (by omega), hhi ⟨B + k, by omega⟩ (by dsimp only; omega)]
            simp
        have hrange : Finset.range b = Finset.range (B + (b - B)) := by congr 1; omega
        rw [hrange]
        exact hsum_all (b - B) (by omega)
      rw [h1]; exact bitsToNat_lt_two_pow _
    rw [Nat.mod_eq_of_lt hsub] at htrunc
    rw [htrunc]
    have hfun : (fun o : Fin B => v ⟨o.1, by omega⟩) = fun o : Fin B => decide ((x / 2 ^ o.1) % 2 = 1) := by
      funext o; exact hlo o
    rw [hfun]
    exact bitsToNat_encode x hx
  rw [hnat]

private lemma bitsToInt_one_const {b : ℕ} (hb : 2 ≤ b) :
    bitsToInt (fun k : Fin b => decide (k.1 = 0)) = 1 := by
  have hmsb : (fun k : Fin b => decide (k.1 = 0)) ⟨b - 1, by omega⟩ = false := by
    simp only [decide_eq_false_iff_not]; omega
  rw [bitsToInt_msb_false (by omega : 0 < b) _ hmsb]
  have hnat : bitsToNat (fun k : Fin b => decide (k.1 = 0)) = 1 := by
    unfold bitsToNat
    have h0 : (⟨0, by omega⟩ : Fin b) ∈ (Finset.univ : Finset (Fin b)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hne
      have hk0 : k.1 ≠ 0 := fun h => hne (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd h0 h
  rw [hnat]; rfl

private lemma length_flatMap_constLen {α β : Type*} (l : List α) (f : α → List β) (L : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = L) :
    (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hlen a List.mem_cons_self, ih (fun x hx => hlen x (List.mem_cons_of_mem a hx))]
    ring

private lemma getElem_flatMap_constLen {α β : Type*} (l : List α) (f : α → List β) (L : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = L)
    (i : ℕ) (hi : i < l.length) (j : ℕ) (hj : j < L) :
    (l.flatMap f)[i * L + j]'(by
      rw [length_flatMap_constLen l f L hlen]
      exact mul_add_lt_mul_left hi hj) =
    (f (l[i]'hi))[j]'(by rw [hlen _ (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons]
    have haL : (f a).length = L := hlen a List.mem_cons_self
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [haL]; exact hj)
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hge : (f a).length ≤ (i' + 1) * L + j := by rw [haL]; nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (i' + 1) * L + j - (f a).length = i' * L + j := by
        rw [haL, add_mul, one_mul]; omega
      simp only [hidx]
      exact ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) i' (Nat.lt_of_succ_lt_succ hi)

private lemma encodeRatEntry_length (B : ℕ) (q : ℚ) :
    (encodeRatEntry B q).length = 2 * B + 1 := by
  unfold encodeRatEntry encodeNatBits
  simp; omega

private lemma encodePayload_length (d m B : ℕ) (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    (encodePayload d m B P).length = m * d * d * (2 * B + 1) := by
  unfold encodePayload
  rw [length_flatMap_constLen (List.finRange m) _ (d * (d * (2 * B + 1)))]
  · simp [mul_assoc]
  · intro i _
    rw [length_flatMap_constLen (List.finRange d) _ (d * (2 * B + 1))]
    · simp
    · intro r _
      rw [length_flatMap_constLen (List.finRange d) _ (2 * B + 1)]
      · simp
      · intro c _; exact encodeRatEntry_length B (P i r c)

private lemma encodePayload_getElem (d m B : ℕ) (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (i : Fin m) (rc : Fin (d * d)) (t : ℕ) (ht : t < 2 * B + 1) :
    let r : Fin d := ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩
    let c : Fin d := ⟨rc.1 % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 rc))⟩
    (encodePayload d m B P)[(i.1 * d * d + rc.1) * (2 * B + 1) + t]'(by
      rw [encodePayload_length]
      have h1 : i.1 * d * d + rc.1 < m * d * d := by
        have h := mul_add_lt_mul_left i.2 rc.2
        rw [← mul_assoc, ← mul_assoc] at h; exact h
      exact mul_add_lt_mul_left h1 ht) =
      (encodeRatEntry B (P i r c))[t]'(by rw [encodeRatEntry_length]; exact ht) := by
  intro r c
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 rc)
  have hrc_eq : r.1 * d + c.1 = rc.1 := by
    dsimp only [r, c]; rw [mul_comm]; exact Nat.div_add_mod rc.1 d
  have hlen_c : ∀ (i' : Fin m) (r' : Fin d),
      ((List.finRange d).flatMap fun c' => encodeRatEntry B (P i' r' c')).length = d * (2 * B + 1) := by
    intro i' r'
    rw [length_flatMap_constLen _ _ (2 * B + 1) (fun c' _ => encodeRatEntry_length B _)]
    simp
  have hlen_r : ∀ (i' : Fin m),
      ((List.finRange d).flatMap fun r' =>
        (List.finRange d).flatMap fun c' => encodeRatEntry B (P i' r' c')).length = d * (d * (2 * B + 1)) := by
    intro i'
    rw [length_flatMap_constLen _ _ (d * (2 * B + 1)) (fun r' _ => hlen_c i' r')]
    simp
  have hidx1 : (i.1 * d * d + rc.1) * (2 * B + 1) + t =
      i.1 * (d * (d * (2 * B + 1))) + (r.1 * (d * (2 * B + 1)) + (c.1 * (2 * B + 1) + t)) := by
    rw [← hrc_eq]; ring
  have hlt_c : c.1 * (2 * B + 1) + t < d * (2 * B + 1) := mul_add_lt_mul_left c.2 ht
  have hlt_r : r.1 * (d * (2 * B + 1)) + (c.1 * (2 * B + 1) + t) < d * (d * (2 * B + 1)) :=
    mul_add_lt_mul_left r.2 hlt_c
  unfold encodePayload
  have h1 := getElem_flatMap_constLen (List.finRange m)
    (fun i' => (List.finRange d).flatMap fun r' =>
      (List.finRange d).flatMap fun c' => encodeRatEntry B (P i' r' c'))
    (d * (d * (2 * B + 1))) (fun a _ => hlen_r a)
    i.1 (by simp) (r.1 * (d * (2 * B + 1)) + (c.1 * (2 * B + 1) + t)) hlt_r
  have h2 := getElem_flatMap_constLen (List.finRange d)
    (fun r' => (List.finRange d).flatMap fun c' => encodeRatEntry B (P i r' c'))
    (d * (2 * B + 1)) (fun a _ => hlen_c i a)
    r.1 (by simp) (c.1 * (2 * B + 1) + t) hlt_c
  have h3 := getElem_flatMap_constLen (List.finRange d)
    (fun c' => encodeRatEntry B (P i r c'))
    (2 * B + 1) (fun a _ => encodeRatEntry_length B _)
    c.1 (by simp) t ht
  simp only [List.getElem_finRange] at h1 h2 h3
  have hget : ∀ (l : List Bool) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
      a = b → l[a]'ha = l[b]'hb := fun l a b ha hb hab => by subst hab; rfl
  exact (hget _ _ _ _ _ hidx1).trans (h1.trans (h2.trans h3))

private lemma encodeRatEntry_sign (B : ℕ) (q : ℚ) :
    (encodeRatEntry B q)[0]'(by rw [encodeRatEntry_length]; omega) = decide (q.num < 0) := by
  simp [encodeRatEntry]

private lemma encodeRatEntry_num (B : ℕ) (q : ℚ) (k : Fin B) :
    (encodeRatEntry B q)[1 + k.1]'(by rw [encodeRatEntry_length]; omega) =
      decide ((q.num.natAbs / 2 ^ k.1) % 2 = 1) := by
  unfold encodeRatEntry
  rw [List.getElem_append_left (by simp [encodeNatBits]; omega)]
  rw [List.getElem_append_right (by simp)]
  simp [encodeNatBits]

private lemma encodeRatEntry_den (B : ℕ) (q : ℚ) (k : Fin B) :
    (encodeRatEntry B q)[1 + B + k.1]'(by rw [encodeRatEntry_length]; omega) =
      decide ((q.den / 2 ^ k.1) % 2 = 1) := by
  unfold encodeRatEntry
  have hlen : ([decide (q.num < 0)] ++ encodeNatBits B q.num.natAbs).length = 1 + B := by
    simp [encodeNatBits]; omega
  rw [List.getElem_append_right (by rw [hlen]; omega)]
  simp only [encodeNatBits, List.getElem_map, List.getElem_range]
  have hsub : 1 + B + k.1 - ([decide (q.num < 0)] ++
      List.map (fun i => decide (q.num.natAbs / 2 ^ i % 2 = 1)) (List.range B)).length = k.1 := by
    simp; omega
  rw [hsub]

private lemma fin_mul_prod_eq {d : ℕ} {α : Type*} [CommMonoid α] (f : Fin d → Fin d → α) :
    (∏ rc : Fin (d * d), f ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩
      ⟨rc.1 % d, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 rc))⟩) =
      ∏ r : Fin d, ∏ c : Fin d, f r c := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [← Fintype.prod_prod_type']
    refine Fintype.prod_equiv (finProdFinEquiv.symm) _ _ fun rc => ?_
    simp [finProdFinEquiv, Fin.divNat, Fin.modNat]

private lemma prod_lt_pow_of_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hne : s.Nonempty) (hf : ∀ a ∈ s, f a < M) :
    (∏ a ∈ s, f a) < M ^ s.card := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, pow_succ']
    by_cases ht : t.Nonempty
    · have ha_lt : f a < M := hf a (Finset.mem_insert_self a t)
      have ht_lt : (∏ x ∈ t, f x) < M ^ t.card :=
        ih ht (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      have hM_pos : 0 < M := Nat.zero_lt_of_lt ha_lt
      calc f a * ∏ x ∈ t, f x
          ≤ f a * M ^ t.card := Nat.mul_le_mul_left _ (le_of_lt ht_lt)
        _ < M * M ^ t.card := Nat.mul_lt_mul_of_pos_right ha_lt (pow_pos hM_pos _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp [hf a (Finset.mem_insert_self a _)]

private lemma pivotIdx_char {d : ℕ} [NeZero d] (D : Matrix (Fin d) (Fin d) ℚ)
    (hex : ∃ k : Fin d, D k k ≠ 0) (p : Fin d) :
    (D p p ≠ 0 ∧ ∀ q : Fin d, q.1 < p.1 → D q q = 0) ↔ p = pivotIdx D := by
  have hsome : ((List.finRange d).find? fun k => decide (D k k ≠ 0)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨k, hk⟩ := hex
    exact ⟨k, List.mem_finRange k, decide_eq_true hk⟩
  obtain ⟨p0, hp0⟩ := Option.isSome_iff_exists.mp hsome
  have hpiv : pivotIdx D = p0 := by rw [pivotIdx, hp0, Option.getD_some]
  rw [hpiv]
  have hp0_ne : D p0 p0 ≠ 0 :=
    of_decide_eq_true (List.find?_some (p := fun k => decide (D k k ≠ 0)) hp0)
  have hp0_min : ∀ q : Fin d, q.1 < p0.1 → D q q = 0 := by
    intro q hq
    obtain ⟨_, l₁, l₂, hcat, hnone⟩ := List.find?_eq_some_iff_append.mp hp0
    have hq_mem : q ∈ l₁ := by
      have hp0_idx : l₁.length = p0.1 := by
        have hlen_lt : l₁.length < (List.finRange d).length := by
          rw [hcat]; simp
        have hget : (List.finRange d)[l₁.length]'hlen_lt = p0 := by
          have := congrArg (fun l => l[l₁.length]?) hcat
          simp at this
          rw [List.getElem?_eq_getElem hlen_lt] at this
          exact Option.some.inj this
        have hfr : (List.finRange d)[l₁.length]'hlen_lt = ⟨l₁.length, by simpa using hlen_lt⟩ := by simp
        exact congrArg Fin.val (hfr.symm.trans hget)
      have hq_lt : q.1 < l₁.length := hp0_idx ▸ hq
      have hq_get : l₁[q.1]'hq_lt = q := by
        have h1 : (List.finRange d)[q.1]'(by simp) = l₁[q.1]'hq_lt := by
          have := congrArg (fun l => l[q.1]?) hcat
          rw [List.getElem?_eq_getElem (by simp : q.1 < (List.finRange d).length),
            List.getElem?_append_left hq_lt, List.getElem?_eq_getElem hq_lt] at this
          exact Option.some.inj this
        exact h1.symm.trans (by simp)
      rw [← hq_get]
      exact List.getElem_mem hq_lt
    have hf := hnone q hq_mem
    simpa [decide_eq_true_eq] using hf
  constructor
  · rintro ⟨hp_ne, hp_min⟩
    by_contra hne
    have hval : p.1 ≠ p0.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact hp_ne (hp0_min p hlt)
    · exact hp0_ne (hp_min p0 hgt)
  · rintro rfl
    exact ⟨hp0_ne, hp0_min⟩

/-! ### Layer-by-Layer Functional Correctness -/

private lemma shareParCircuit_eval_safe (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs)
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

private lemma shareParArrayCircuit_eval_at (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho)
    (x : Fin (shareParArrayCircuit ni ho k C hni hho).numInputs → Bool)
    (o : Fin (shareParArrayCircuit ni ho k C hni hho).numOutputs)
    (idx : Fin k) (loc : Fin ho)
    (hdiv : o.1 / ho = idx.1) (hmod : o.1 % ho = loc.1) :
    (shareParArrayCircuit ni ho k C hni hho).eval x o =
      (C idx).eval
        (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq j.2 (hni idx))
          (shareParArrayCircuit_numInputs ni ho k C hni hho).symm⟩)
        ⟨loc.1, Nat.lt_of_lt_of_eq loc.2 (hho idx).symm⟩ := by
  refine (shareParArrayCircuit_eval ni ho k C hni hho x o).trans ?_
  dsimp only
  have hidx : (⟨o.1 / ho, by
      have ho_lt := o.2; simp only [shareParArrayCircuit_numOutputs] at ho_lt
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho_lt)⟩ : Fin k) = idx := Fin.ext hdiv
  refine boolCircuit_eval_congr (congrArg C hidx) _ _ (fun _ _ _ => rfl) _ _ hmod

private lemma signedNumCell_eval (ni B : ℕ) (hb0 : B ≠ 0) (base : ℕ)
    (hbase : base + (2 * B + 1) ≤ ni)
    (x : Fin ni → Bool) (q : ℚ) (hq : IsBoundedRat B q)
    (hsign : x ⟨base, by omega⟩ = decide (q.num < 0))
    (hmag : ∀ k : Fin B, x ⟨base + 1 + k.1, by omega⟩ = decide ((q.num.natAbs / 2 ^ k.1) % 2 = 1)) :
    let wFac := B + 2
    let magWires := wirePermCircuit ni B fun k => ⟨base + 1 + k.1, by omega⟩
    let magPad := constCircuit ni 2 (fun _ => false)
    let magIn := shareParCircuit magWires magPad
      (wirePermCircuit_numInputs_eq.trans constCircuit_numInputs_eq.symm)
    let mag := composeCircuit magIn (wirePermCircuit (B + 2) wFac id)
      (fun k => Sum.inr ⟨k.1, Nat.lt_of_lt_of_eq k.2
        (shareParCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq constCircuit_numOutputs_eq).symm⟩)
    let negMag := composeCircuit mag (negTwosCircuit wFac)
      (fun k => Sum.inr ⟨k.1,
        Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wFac))
          (composeCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq).symm⟩)
    let muxPair := shareParCircuit negMag mag
      ((composeCircuit_numInputs_eq (composeCircuit_numInputs_eq
          (shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq))).trans
        (composeCircuit_numInputs_eq
          (shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq)).symm)
    let cell := composeCircuit muxPair (muxCircuit wFac) fun k =>
      if _ : k.1 = 0 then Sum.inl ⟨base, Nat.lt_of_lt_of_eq (by omega)
        (shareParCircuit_numInputs_eq (composeCircuit_numInputs_eq (composeCircuit_numInputs_eq
          (shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq)))).symm⟩
      else Sum.inr ⟨k.1 - 1, Nat.lt_of_lt_of_eq
        (by have hk2 : k.1 < 1 + 2 * wFac := Nat.lt_of_lt_of_eq k.2 (muxCircuit_numInputs wFac); omega)
        (shareParCircuit_numOutputs_eq
          (composeCircuit_numOutputs_eq (negTwosCircuit_numOutputs wFac))
          (composeCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq)).symm⟩
    bitsToInt (fun b : Fin wFac =>
      cell.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2
        (composeCircuit_numInputs_eq (shareParCircuit_numInputs_eq
          (composeCircuit_numInputs_eq (composeCircuit_numInputs_eq
            (shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq)))))⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (composeCircuit_numOutputs_eq (muxCircuit_numOutputs wFac)).symm⟩) =
      q.num := by
  intro wFac magWires magPad magIn mag negMag muxPair cell
  have hmagIn_in : magIn.numInputs = ni :=
    shareParCircuit_numInputs_eq wirePermCircuit_numInputs_eq
  have hmagIn_out : magIn.numOutputs = wFac :=
    shareParCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq constCircuit_numOutputs_eq
  have hmag_in : mag.numInputs = ni := composeCircuit_numInputs_eq hmagIn_in
  have hmag_out : mag.numOutputs = wFac := composeCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq
  have hnegMag_in : negMag.numInputs = ni := composeCircuit_numInputs_eq hmag_in
  have hnegMag_out : negMag.numOutputs = wFac :=
    composeCircuit_numOutputs_eq (negTwosCircuit_numOutputs wFac)
  have hmuxPair_in : muxPair.numInputs = ni := shareParCircuit_numInputs_eq hnegMag_in
  have hmuxPair_out : muxPair.numOutputs = wFac + wFac :=
    shareParCircuit_numOutputs_eq hnegMag_out hmag_out
  have hB : 1 ≤ B := Nat.pos_of_ne_zero hb0
  let magVec : Fin wFac → Bool := fun b =>
    if hb : b.1 < B then decide ((q.num.natAbs / 2 ^ b.1) % 2 = 1) else false
  have hmag_int : bitsToInt magVec = (q.num.natAbs : ℤ) := by
    refine bitsToInt_zero_pad (by dsimp [wFac]; omega : B + 1 ≤ wFac) magVec q.num.natAbs hq.1 ?_ ?_
    · intro k; dsimp only [magVec]; rw [dif_pos k.2]
    · intro k hk; dsimp only [magVec]; rw [dif_neg (by omega)]
  let negVec : Fin wFac → Bool := fun b =>
    (negTwosCircuit wFac).eval
      (fun k => magVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wFac)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (negTwosCircuit_numOutputs wFac).symm⟩
  have hneg_int : bitsToInt negVec = -(q.num.natAbs : ℤ) := by
    have hzm := negTwosCircuit_eval_zmod wFac (by dsimp [wFac]; omega : 1 ≤ wFac) magVec
    rw [hmag_int] at hzm
    have hlt : (q.num.natAbs : ℤ) < (2 ^ B : ℤ) := by exact_mod_cast hq.1
    have hpow : (2 ^ B : ℤ) ≤ (2 ^ (wFac - 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [wFac]; omega)
    refine bitsToInt_eq_of_zmod (by dsimp [wFac]; omega : 1 ≤ wFac) negVec (-(q.num.natAbs : ℤ))
      (by omega) (by omega) ?_
    simpa [negVec] using hzm
  have hmagIn_eval : ∀ u : Fin wFac,
      magIn.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 hmagIn_in⟩)
        ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmagIn_out.symm⟩ = magVec u := by
    intro u
    dsimp only [magIn]
    rw [shareParCircuit_eval_safe]
    dsimp only [magVec]
    by_cases hu : u.1 < B
    · rw [dif_pos (by rw [wirePermCircuit_numOutputs]; exact hu), dif_pos hu]
      dsimp only [magWires]
      rw [wirePermCircuit_eval]
      exact hmag ⟨u.1, hu⟩
    · rw [dif_neg (by rw [wirePermCircuit_numOutputs]; exact hu), dif_neg hu]
      dsimp only [magPad]
      rw [constCircuit_eval]
  have hmag_eval : ∀ u : Fin wFac,
      mag.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 hmag_in⟩)
        ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmag_out.symm⟩ = magVec u := by
    intro u
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    refine (wirePermCircuit_eval _ _ _ _ _).trans ?_
    exact hmagIn_eval u
  have hnegMag_eval : ∀ u : Fin wFac,
      negMag.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 hnegMag_in⟩)
        ⟨u.1, Nat.lt_of_lt_of_eq u.2 hnegMag_out.symm⟩ = negVec u := by
    intro u
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    dsimp only [negVec]
    refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
    exact hmag_eval ⟨k, Nat.lt_of_lt_of_eq hk1 (negTwosCircuit_numInputs wFac)⟩
  have hmuxPair_eval : ∀ u : Fin (wFac + wFac),
      muxPair.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 hmuxPair_in⟩)
        ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmuxPair_out.symm⟩ =
      if hu : u.1 < wFac then negVec ⟨u.1, hu⟩ else magVec ⟨u.1 - wFac, by omega⟩ := by
    intro u
    refine (shareParCircuit_eval_safe _ _ _ _ _).trans ?_
    by_cases hu : u.1 < wFac
    · rw [dif_pos (by rw [hnegMag_out]; exact hu), dif_pos hu]
      exact hnegMag_eval ⟨u.1, hu⟩
    · rw [dif_neg (by rw [hnegMag_out]; exact hu), dif_neg hu]
      have hsub : u.1 - negMag.numOutputs = u.1 - wFac := by rw [hnegMag_out]
      refine (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _
        ⟨u.1 - wFac, Nat.lt_of_lt_of_eq (by omega) hmag_out.symm⟩ hsub).trans ?_
      exact hmag_eval ⟨u.1 - wFac, by omega⟩
  have hcell_eval : (fun b : Fin wFac =>
      cell.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (composeCircuit_numInputs_eq hmuxPair_in)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (composeCircuit_numOutputs_eq (muxCircuit_numOutputs wFac)).symm⟩) =
      fun b : Fin wFac => if decide (q.num < 0) then negVec b else magVec b := by
    funext b
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    let muxIn : Fin (1 + 2 * wFac) → Bool := fun k =>
      if hk0 : k.1 = 0 then decide (q.num < 0)
      else if hk1 : k.1 - 1 < wFac then negVec ⟨k.1 - 1, hk1⟩
      else magVec ⟨k.1 - 1 - wFac, by omega⟩
    have hmux := muxCircuit_eval wFac muxIn b
    refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl).trans (hmux.trans ?_)
    · have hk_lt : k < 1 + 2 * wFac := Nat.lt_of_lt_of_eq hk1 (muxCircuit_numInputs wFac)
      dsimp only [muxIn]
      by_cases hk0 : k = 0
      · rw [dif_pos hk0, dif_pos hk0]; exact hsign
      · rw [dif_neg hk0, dif_neg hk0]
        exact hmuxPair_eval ⟨k - 1, by omega⟩
    · dsimp only [muxIn]
      have h1 : ¬ (1 + b.1 = 0) := by omega
      have h2 : 1 + b.1 - 1 < wFac := by omega
      have h3 : ¬ (1 + wFac + b.1 = 0) := by omega
      have h4 : ¬ (1 + wFac + b.1 - 1 < wFac) := by omega
      simp only [↓reduceDIte, h1, h2, h3, h4]
      split_ifs
      · congr 1; ext; dsimp only; omega
      · congr 1; ext; dsimp only; omega
  rw [hcell_eval]
  by_cases hneg : q.num < 0
  · simp only [decide_eq_true hneg, ↓reduceIte]
    rw [hneg_int]
    rcases Int.natAbs_eq q.num with h | h <;> omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    rw [hmag_int]
    rcases Int.natAbs_eq q.num with h | h <;> omega

private lemma clearDenomWithConstsCircuit_eval
    (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (cdNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by rw [encodePayload_length]; exact k.2))
    (i : Fin m) :
    let out := (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)⟩)
    out ⟨0, by rw [clearDenomWithConstsCircuit_numOutputs]; dsimp [cdWithConstsOut]; omega⟩ = false ∧
    (∀ rc : Fin (d * d),
      bitsToInt (fun b : Fin (B + 2) =>
        out ⟨1 + rc.1 * (B + 2) + b.1, by
          rw [clearDenomWithConstsCircuit_numOutputs]
          have := mul_add_lt_mul_left rc.2 b.2
          dsimp [cdWithConstsOut]; omega⟩) =
        (P i ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩
             ⟨rc.1 % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)⟩).num) ∧
    (∀ k : Fin (cdNi d m B),
      out ⟨1 + d * d * (B + 2) + k.1, by
        rw [clearDenomWithConstsCircuit_numOutputs]; dsimp [cdWithConstsOut]; omega⟩ = x k) := by
  intro out
  have hB : 1 ≤ B := Nat.pos_of_ne_zero hb0
  let ni := cdNi d m B
  let wFac := B + 2
  refine ⟨?_, ?_, ?_⟩
  · -- bit 0 = false
    refine (boolCircuit_eval_congr (clearDenomWithConstsCircuit.eq_1 d m B hm0 hd0 hb0 i) _
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (by rw [shareParCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) _
      ⟨0, by rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs, wirePermCircuit_numOutputs]; omega⟩
      rfl).trans ?_
    rw [shareParCircuit_eval_safe,
      dif_pos (by dsimp only; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs]; omega)]
    rw [shareParCircuit_eval_safe,
      dif_pos (by dsimp only; rw [constCircuit_numOutputs]; omega), constCircuit_eval]
  · -- signedNums block rc
    intro rc
    let r : Fin d := ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩
    let c : Fin d := ⟨rc.1 % d, Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)⟩
    let q := P i r c
    let base := (i.1 * d * d + rc.1) * (2 * B + 1)
    have hrcdd : i.1 * d * d + rc.1 < m * d * d := by
      have h1 := mul_add_lt_mul_left i.2 rc.2
      rw [← mul_assoc, ← mul_assoc] at h1; exact h1
    have hbase : base + (2 * B + 1) ≤ ni := by
      have h1 := mul_add_lt_mul_left hrcdd (by omega : 2 * B < 2 * B + 1)
      dsimp only [base, ni, cdNi]; omega
    have hsign : x ⟨base, by omega⟩ = decide (q.num < 0) := by
      rw [hx]
      have he := encodePayload_getElem d m B P i rc 0 (by omega)
      have he2 := encodeRatEntry_sign B q
      have hget : ∀ (l : List Bool) (a b' : ℕ) (ha : a < l.length) (hb' : b' < l.length),
          a = b' → l[a]'ha = l[b']'hb' := fun l a b' ha hb' hab => by subst hab; rfl
      exact (hget _ _ _ _ _ (by dsimp only [base]; omega)).trans (he.trans he2)
    have hmag : ∀ k : Fin B,
        x ⟨base + 1 + k.1, by omega⟩ = decide ((q.num.natAbs / 2 ^ k.1) % 2 = 1) := by
      intro k
      rw [hx]
      have he := encodePayload_getElem d m B P i rc (1 + k.1) (by omega)
      have he2 := encodeRatEntry_num B q k
      have hget : ∀ (l : List Bool) (a b' : ℕ) (ha : a < l.length) (hb' : b' < l.length),
          a = b' → l[a]'ha = l[b']'hb' := fun l a b' ha hb' hab => by subst hab; rfl
      exact (hget _ _ _ _ _ (by dsimp only [base]; omega)).trans (he.trans he2)
    have hcell := signedNumCell_eval ni B hb0 base hbase x q (hbnd i r c) hsign hmag
    refine Eq.trans (congrArg bitsToInt (funext fun b => ?_)) hcell
    have hlt1 : 1 + rc.1 * wFac + b.1 < 1 + d * d * wFac := by
      have := mul_add_lt_mul_left rc.2 b.2; dsimp only [wFac]; omega
    refine (boolCircuit_eval_congr (clearDenomWithConstsCircuit.eq_1 d m B hm0 hd0 hb0 i) _
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (by rw [shareParCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) _
      ⟨1 + rc.1 * wFac + b.1, by rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs, wirePermCircuit_numOutputs]; dsimp only [wFac] at hlt1 ⊢; omega⟩
      rfl).trans ?_
    refine (shareParCircuit_eval_safe _ _ _ _ _).trans ?_
    refine (dif_pos (by dsimp only; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs]; exact hlt1)).trans ?_
    refine (shareParCircuit_eval_safe _ _ _ _ _).trans ?_
    refine (dif_neg (by dsimp only; rw [constCircuit_numOutputs]; omega)).trans ?_
    have hsub : 1 + rc.1 * wFac + b.1 - (constCircuit (cdNi d m B) 1 fun _ => false).numOutputs =
        rc.1 * wFac + b.1 := by rw [constCircuit_numOutputs]; omega
    have hdiv : (1 + rc.1 * wFac + b.1 - (constCircuit (cdNi d m B) 1 fun _ => false).numOutputs) / wFac = rc.1 := by
      rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by dsimp [wFac]; omega),
        Nat.div_eq_of_lt b.2, zero_add]
    have hmod : (1 + rc.1 * wFac + b.1 - (constCircuit (cdNi d m B) 1 fun _ => false).numOutputs) % wFac = b.1 := by
      rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    refine (shareParArrayCircuit_eval_at _ _ _ _ _ _ _ _ rc b hdiv hmod).trans ?_
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  · -- trailing identity wire block
    intro k
    refine (boolCircuit_eval_congr (clearDenomWithConstsCircuit.eq_1 d m B hm0 hd0 hb0 i) _
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (by rw [shareParCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) _
      ⟨1 + d * d * (B + 2) + k.1, by rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs, wirePermCircuit_numOutputs]; omega⟩
      rfl).trans ?_
    rw [shareParCircuit_eval_safe,
      dif_neg (by dsimp only; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs]; omega)]
    rw [wirePermCircuit_eval]
    refine congrArg x (Fin.ext ?_)
    change 1 + d * d * (B + 2) + k.1 - _ = k.1
    rw [shareParCircuit_numOutputs, constCircuit_numOutputs, shareParArrayCircuit_numOutputs]
    omega

set_option maxHeartbeats 800000 in
private lemma clearDenomDEntriesSC_eval
    (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (cdNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by rw [encodePayload_length]; exact k.2))
    (i : Fin m) :
    let wInt := cdWInt d B
    let out := scEval (clearDenomDEntriesSC d m B hm0 hd0 hb0 i) x
    let Q : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    1 ≤ Q ∧
    bitsToInt (fun b : Fin wInt => out ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right _ _)⟩) = Q ∧
    ∀ (r c : Fin d),
      let dVal := bitsToInt (fun b : Fin wInt =>
        out ⟨wInt + (r.1 * d + c.1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 c.2) b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      (dVal : ℚ) = (Q : ℚ) * (1 - P i) r c ∧ dVal.natAbs < 2 ^ (d * d * B + 1) := by
  intro wInt out Q
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hB_pos : 0 < B := Nat.pos_of_ne_zero hb0
  have hdd_pos : 0 < d * d := Nat.mul_pos hd_pos hd_pos
  have hwInt_ge : d * d * B + 2 ≤ wInt - 1 := by dsimp only [wInt, cdWInt]; omega
  let wFac := B + 2
  let wMul := max (d * d * wFac) 2
  have hwMul_pos : 1 ≤ wMul := le_trans (by decide : 1 ≤ 2) (le_max_right _ _)
  have hwInt_pos : 1 ≤ wInt := by dsimp only [wInt, cdWInt]; omega
  obtain ⟨hwc0, hwcNum, hwcId⟩ := clearDenomWithConstsCircuit_eval d m B hm0 hd0 hb0 P hbnd x hx i
  have hQ_eq : Q = ∏ rc : Fin (d * d),
      ((P i ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩ ⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩).den : ℤ) :=
    (fin_mul_prod_eq fun r c => ((P i r c).den : ℤ)).symm
  have hQ_ge1 : 1 ≤ Q := by
    rw [hQ_eq, ← Nat.cast_prod]
    exact_mod_cast (Finset.one_le_prod' fun (rc : Fin (d * d)) _ =>
      (P i ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩ ⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩).den_pos)
  have hQ_lt : Q < (2 ^ (d * d * B) : ℤ) := by
    have hnat : (∏ rc : Fin (d * d),
        (P i ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩ ⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩).den) <
        (2 ^ B) ^ (d * d) := by
      have hne : (Finset.univ : Finset (Fin (d * d))).Nonempty :=
        ⟨⟨0, hdd_pos⟩, Finset.mem_univ _⟩
      have hlt := prod_lt_pow_of_lt Finset.univ
        (fun rc : Fin (d * d) => (P i ⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩ ⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩).den)
        (2 ^ B) hne (fun rc _ => (hbnd i _ _).2)
      simpa [Finset.card_univ, Fintype.card_fin] using hlt
    rw [hQ_eq, ← Nat.cast_prod]
    rw [← pow_mul, mul_comm B (d * d)] at hnat
    exact_mod_cast hnat
  have hden_vec : ∀ rc' : Fin (d * d),
      bitsToInt (fun bit : Fin wFac =>
        if hbit : bit.1 < B then
          x ⟨(i.1 * d * d + rc'.1) * (2 * B + 1) + 1 + B + bit.1, by
            have hrcdd : i.1 * d * d + rc'.1 < m * d * d := by
              have h1 := mul_add_lt_mul_left i.2 rc'.2
              rw [← mul_assoc, ← mul_assoc] at h1; exact h1
            have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit.1 < 2 * B + 1)
            dsimp only [cdNi]; omega⟩
        else false) =
      ((P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den : ℤ) := by
    intro rc'
    let r' : Fin d := ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩
    let c' : Fin d := ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩
    refine bitsToInt_zero_pad (by dsimp [wFac]; omega : B + 1 ≤ wFac) _ (P i r' c').den (hbnd i r' c').2 ?_ ?_
    · intro k
      rw [dif_pos k.2, hx]
      have he := encodePayload_getElem d m B P i rc' (1 + B + k.1) (by omega)
      have he2 := encodeRatEntry_den B (P i r' c') k
      have hget : ∀ (l : List Bool) (a b' : ℕ) (ha : a < l.length) (hb' : b' < l.length),
          a = b' → l[a]'ha = l[b']'hb' := fun l a b' ha hb' hab => by subst hab; rfl
      exact (hget _ _ _ _ _ (by dsimp only; omega)).trans (he.trans he2)
    · intro k hk; rw [dif_neg (by omega)]
  have hqProd_eq : bitsToInt (fun b : Fin wInt =>
      out ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right _ _)⟩) = Q := by
    let xIn : Fin (d * d * wFac) → Bool := fun idx =>
      let rc' := idx.1 / wFac
      let bit := idx.1 % wFac
      have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
      if hbit : bit < B then
        x ⟨(i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit, by
          have hrcdd : i.1 * d * d + rc' < m * d * d := by
            have h1 := mul_add_lt_mul_left i.2 hrc'
            rw [← mul_assoc, ← mul_assoc] at h1; exact h1
          have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
          dsimp only [cdNi]; omega⟩
      else false
    let rawVec : Fin wMul → Bool := fun b =>
      (iterMulCircuit (d * d) wFac).eval
        (fun k => xIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (iterMulCircuit_numInputs (d * d) wFac)⟩)
        ⟨b.1, Nat.lt_of_lt_of_eq b.2 (iterMulCircuit_numOutputs (d * d) wFac).symm⟩
    have hraw_int : bitsToInt rawVec = Q := by
      have him := iterMulCircuit_correct_and_uniform.1 (d * d) wFac xIn (by dsimp [wFac]; omega)
      have hcongr : bitsToInt rawVec =
          bitsToInt ((iterMulCircuit (d * d) wFac).eval
            (fun k => xIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (iterMulCircuit_numInputs (d * d) wFac)⟩)) :=
        bitsToInt_congr (iterMulCircuit_numOutputs (d * d) wFac).symm rawVec _ (fun _ _ _ => rfl)
      rw [hcongr, him, hQ_eq]
      refine Finset.prod_congr rfl fun rc' _ => ?_
      have hblk : (fun bit : Fin wFac => xIn ⟨rc'.1 * wFac + bit.1, mul_add_lt_mul_left rc'.2 bit.2⟩) =
          fun bit : Fin wFac =>
            if hbit : bit.1 < B then
              x ⟨(i.1 * d * d + rc'.1) * (2 * B + 1) + 1 + B + bit.1, by
                have hrcdd : i.1 * d * d + rc'.1 < m * d * d := by
                  have h1 := mul_add_lt_mul_left i.2 rc'.2
                  rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit.1 < 2 * B + 1)
                dsimp only [cdNi]; omega⟩
            else false := by
        funext bit
        dsimp only [xIn]
        have hdiv : (rc'.1 * wFac + bit.1) / wFac = rc'.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by dsimp [wFac]; omega),
            Nat.div_eq_of_lt bit.2, zero_add]
        have hmod : (rc'.1 * wFac + bit.1) % wFac = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
        simp only [hdiv, hmod]
      rw [hblk]
      exact hden_vec rc'
    have hpow_le : (2 ^ (d * d * B) : ℤ) ≤ (2 ^ (wInt - 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have hext := bitsToInt_extendSign_eq wMul wInt hwMul_pos hwInt_pos rawVec
      (by rw [hraw_int]; omega) (by rw [hraw_int]; omega)
    rw [hraw_int] at hext
    rw [← hext]
    refine bitsToInt_congr rfl _ _ fun b hb1 hb2 => ?_
    dsimp only [out]
    rw [clearDenomDEntriesSC.eq_1]
    dsimp only
    rw [scEval_share, dif_pos hb1, scEval_pipeDirect, scEval_of]
    refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
    rw [scEval_pipe, scEval_of]
    dsimp only [rawVec]
    refine boolCircuit_eval_congr rfl _ _ (fun idx hi1 hi2 => ?_) _ _ rfl
    rw [scEval_of]
    dsimp only [xIn]
    have hidx_lt : idx < d * d * wFac := Nat.lt_of_lt_of_eq hi1 (iterMulCircuit_numInputs (d * d) wFac)
    by_cases hbit : idx % wFac < B
    · rw [dif_pos hbit, dif_pos hbit]
      have hrc' : idx / wFac < d * d := div_lt_of_lt_mul_left hidx_lt
      have hrcdd : i.1 * d * d + idx / wFac < m * d * d := by
        have h1 := mul_add_lt_mul_left i.2 hrc'
        rw [← mul_assoc, ← mul_assoc] at h1; exact h1
      have hk_lt : (i.1 * d * d + idx / wFac) * (2 * B + 1) + 1 + B + idx % wFac < cdNi d m B := by
        have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + idx % wFac < 2 * B + 1)
        dsimp only [cdNi]; omega
      exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans
        (hwcId ⟨(i.1 * d * d + idx / wFac) * (2 * B + 1) + 1 + B + idx % wFac, hk_lt⟩)
    · rw [dif_neg hbit, dif_neg hbit]
      exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans hwc0
  refine ⟨hQ_ge1, hqProd_eq, ?_⟩
  intro r c
  let rc : Fin (d * d) := ⟨r.1 * d + c.1, mul_add_lt_mul_left r.2 c.2⟩
  have hrc_div : rc.1 / d = r.1 := by
    dsimp only [rc]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt c.2, zero_add]
  have hrc_mod : rc.1 % d = c.1 := by
    dsimp only [rc]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
  have hrc_r : (⟨rc.1 / d, div_lt_of_lt_mul_left rc.2⟩ : Fin d) = r := Fin.ext hrc_div
  have hrc_c : (⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩ : Fin d) = c := Fin.ext hrc_mod
  let wcOut := (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).eval
    (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)⟩)
  let qpIn : Fin (d * d * wFac) → Bool := fun idx =>
    let rc' := idx.1 / wFac
    let bit := idx.1 % wFac
    have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
    if hEq : rc' = rc.1 then
      wcOut ⟨1 + (rc.1 * wFac + bit), by
        rw [clearDenomWithConstsCircuit_numOutputs]
        have hbit : bit < wFac := Nat.mod_lt _ (by dsimp [wFac]; omega)
        have := mul_add_lt_mul_left rc.2 hbit
        dsimp [cdWithConstsOut, wFac] at this ⊢; omega⟩
    else if hbit : bit < B then
      x ⟨(i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit, by
        have hrcdd : i.1 * d * d + rc' < m * d * d := by
          have h1 := mul_add_lt_mul_left i.2 hrc'
          rw [← mul_assoc, ← mul_assoc] at h1; exact h1
        have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
        dsimp only [cdNi]; omega⟩
    else false
  let qpRawVec : Fin wMul → Bool := fun b =>
    (iterMulCircuit (d * d) wFac).eval
      (fun k => qpIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (iterMulCircuit_numInputs (d * d) wFac)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (iterMulCircuit_numOutputs (d * d) wFac).symm⟩
  let qpVal : ℤ := (P i r c).num *
    ∏ rc' ∈ Finset.univ.erase rc,
      ((P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den : ℤ)
  have hqpRaw_int : bitsToInt qpRawVec = qpVal := by
    have him := iterMulCircuit_correct_and_uniform.1 (d * d) wFac qpIn (by dsimp [wFac]; omega)
    have hcongr : bitsToInt qpRawVec =
        bitsToInt ((iterMulCircuit (d * d) wFac).eval
          (fun k => qpIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (iterMulCircuit_numInputs (d * d) wFac)⟩)) :=
      bitsToInt_congr (iterMulCircuit_numOutputs (d * d) wFac).symm qpRawVec _ (fun _ _ _ => rfl)
    rw [hcongr, him, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rc)]
    dsimp only [qpVal]
    congr 1
    · have hblk : (fun bit : Fin wFac => qpIn ⟨rc.1 * wFac + bit.1, mul_add_lt_mul_left rc.2 bit.2⟩) =
          fun bit : Fin wFac => wcOut ⟨1 + rc.1 * wFac + bit.1, by
            rw [clearDenomWithConstsCircuit_numOutputs]
            have := mul_add_lt_mul_left rc.2 bit.2
            dsimp [cdWithConstsOut, wFac] at this ⊢; omega⟩ := by
        funext bit
        dsimp only [qpIn]
        have hdiv : (rc.1 * wFac + bit.1) / wFac = rc.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by dsimp [wFac]; omega),
            Nat.div_eq_of_lt bit.2, zero_add]
        have hmod : (rc.1 * wFac + bit.1) % wFac = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
        simp only [hdiv, hmod, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      rw [hblk, hwcNum rc, hrc_r, hrc_c]
    · refine Finset.prod_congr rfl fun rc' hrc'_mem => ?_
      have hne : rc'.1 ≠ rc.1 := fun h => (Finset.mem_erase.mp hrc'_mem).1 (Fin.ext h)
      have hblk : (fun bit : Fin wFac => qpIn ⟨rc'.1 * wFac + bit.1, mul_add_lt_mul_left rc'.2 bit.2⟩) =
          fun bit : Fin wFac =>
            if hbit : bit.1 < B then
              x ⟨(i.1 * d * d + rc'.1) * (2 * B + 1) + 1 + B + bit.1, by
                have hrcdd : i.1 * d * d + rc'.1 < m * d * d := by
                  have h1 := mul_add_lt_mul_left i.2 rc'.2
                  rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit.1 < 2 * B + 1)
                dsimp only [cdNi]; omega⟩
            else false := by
        funext bit
        dsimp only [qpIn]
        have hdiv : (rc'.1 * wFac + bit.1) / wFac = rc'.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by dsimp [wFac]; omega),
            Nat.div_eq_of_lt bit.2, zero_add]
        have hmod : (rc'.1 * wFac + bit.1) % wFac = bit.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
        simp only [hdiv, hmod, hne, ↓reduceDIte]
      rw [hblk]
      exact hden_vec rc'
  have hqpVal_abs : qpVal.natAbs < 2 ^ (d * d * B) := by
    dsimp only [qpVal]
    rw [Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast]
    have hprod_le : (∏ rc' ∈ Finset.univ.erase rc,
        (P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den) ≤
        (2 ^ B) ^ (d * d - 1) := by
      calc (∏ rc' ∈ Finset.univ.erase rc,
            (P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den)
          ≤ ∏ _rc' ∈ Finset.univ.erase rc, 2 ^ B := by
            refine Finset.prod_le_prod' fun rc' _ => le_of_lt (hbnd i _ _).2
        _ = (2 ^ B) ^ (d * d - 1) := by
            simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ rc)]
    have hpow_eq : 2 ^ B * (2 ^ B) ^ (d * d - 1) = 2 ^ (d * d * B) := by
      rw [← pow_succ', Nat.sub_add_cancel hdd_pos, ← pow_mul, mul_comm B (d * d)]
    calc (P i r c).num.natAbs *
          (∏ rc' ∈ Finset.univ.erase rc,
            (P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den)
        ≤ (P i r c).num.natAbs * (2 ^ B) ^ (d * d - 1) := Nat.mul_le_mul_left _ hprod_le
      _ < 2 ^ B * (2 ^ B) ^ (d * d - 1) :=
          Nat.mul_lt_mul_of_pos_right (hbnd i r c).1 (pow_pos (pow_pos (by decide) B) _)
      _ = 2 ^ (d * d * B) := hpow_eq
  have hqpVal_rat : (qpVal : ℚ) = (Q : ℚ) * P i r c := by
    have hQ_split : Q = ((P i r c).den : ℤ) *
        ∏ rc' ∈ Finset.univ.erase rc,
          ((P i ⟨rc'.1 / d, div_lt_of_lt_mul_left rc'.2⟩ ⟨rc'.1 % d, Nat.mod_lt _ hd_pos⟩).den : ℤ) := by
      rw [hQ_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ rc), hrc_r, hrc_c]
    have hmul : qpVal * ((P i r c).den : ℤ) = Q * (P i r c).num := by
      dsimp only [qpVal]; rw [hQ_split]; ring
    have hden_ne : ((P i r c).den : ℚ) ≠ 0 := by exact_mod_cast (P i r c).den_nz
    have hrat : (qpVal : ℚ) * ((P i r c).den : ℚ) = (Q : ℚ) * ((P i r c).num : ℚ) := by
      exact_mod_cast hmul
    rw [← Rat.num_div_den (P i r c)]
    field_simp [hden_ne]
    linarith
  have hpow_le : (2 ^ (d * d * B) : ℤ) ≤ (2 ^ (wInt - 1) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hpow_le1 : (2 ^ (d * d * B + 1) : ℤ) ≤ (2 ^ (wInt - 1) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hqp_bnds : -(2 ^ (d * d * B) : ℤ) < qpVal ∧ qpVal < (2 ^ (d * d * B) : ℤ) := by
    have h2 : (qpVal.natAbs : ℤ) < (2 ^ (d * d * B) : ℤ) := by exact_mod_cast hqpVal_abs
    rcases Int.natAbs_eq qpVal with h | h <;> omega
  let qpVec : Fin wInt → Bool := fun b =>
    (extendSignCircuit wMul wInt).eval
      (fun k => qpRawVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (extendSignCircuit_numInputs wMul wInt)⟩)
      ⟨b.1, Nat.lt_of_lt_of_eq b.2 (extendSignCircuit_numOutputs wMul wInt).symm⟩
  have hqpVec_int : bitsToInt qpVec = qpVal := by
    have := bitsToInt_extendSign_eq wMul wInt hwMul_pos hwInt_pos qpRawVec
      (by rw [hqpRaw_int]; omega) (by rw [hqpRaw_int]; omega)
    rwa [hqpRaw_int] at this
  let qProdVec : Fin wInt → Bool := fun b =>
    out ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_add_right _ _)⟩
  let dVec : Fin wInt → Bool := fun b =>
    out ⟨wInt + (r.1 * d + c.1) * wInt + b.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 c.2) b.2
      dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
  have hdVec_eval : ∀ b : Fin wInt,
      dVec b =
        if r = c then
          (subTwosCircuit wInt).eval
            (fun k =>
              have hk : k.1 < 2 * wInt := Nat.lt_of_lt_of_eq k.2 (subTwosCircuit_numInputs wInt)
              if h : k.1 < wInt then qProdVec ⟨k.1, h⟩ else qpVec ⟨k.1 - wInt, by omega⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (subTwosCircuit_numOutputs wInt).symm⟩
        else
          (negTwosCircuit wInt).eval
            (fun k => qpVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wInt)⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (negTwosCircuit_numOutputs wInt).symm⟩ := by
    intro b
    have hsub_w : wInt + (r.1 * d + c.1) * wInt + b.1 - wInt = (r.1 * d + c.1) * wInt + b.1 := by omega
    have hdiv_sub : (wInt + (r.1 * d + c.1) * wInt + b.1 - wInt) / wInt = rc.1 := by
      rw [hsub_w]; dsimp only [rc]
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt b.2, zero_add]
    have hmod_sub : (wInt + (r.1 * d + c.1) * wInt + b.1 - wInt) % wInt = b.1 := by
      rw [hsub_w, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    have hqp_match : ∀ (rcArg : Fin (d * d)), rcArg = rc → ∀ (k : Fin wInt),
        scEval (scPipeDirect (scPipe (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
            (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
            (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
          (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs (d * d) wFac)
            (iterMulCircuit_numOutputs (d * d) wFac))
          (fun idx =>
            let rc' := idx.1 / wFac
            let bit := idx.1 % wFac
            have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
            if hEq : rc' = rcArg.1 then
              ⟨1 + (rcArg.1 * wFac + bit), by
                have hbit : bit < wFac := Nat.mod_lt _ (Nat.succ_pos _)
                have h1 := mul_add_lt_mul_left rcArg.2 hbit
                dsimp only [wFac, cdWithConstsOut] at h1 ⊢; omega⟩
            else if hbit : bit < B then
              ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                have hrcdd : i.1 * d * d + rc' < m * d * d := by
                  have h1 := mul_add_lt_mul_left i.2 hrc'
                  rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                dsimp only [wFac, cdWithConstsOut, cdNi] at h1 ⊢; omega⟩
            else ⟨0, by dsimp only [wFac, cdWithConstsOut]; omega⟩))
          (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs wMul wInt)
            (extendSignCircuit_numOutputs wMul wInt))) x k =
        qpVec k := by
      rintro rcArg rfl k
      rw [scEval_pipeDirect, scEval_of]
      dsimp only [qpVec]
      refine boolCircuit_eval_congr rfl _ _ (fun u hu1 hu2 => ?_) _ _ rfl
      rw [scEval_pipe, scEval_of]
      dsimp only [qpRawVec]
      refine boolCircuit_eval_congr rfl _ _ (fun idx hi1 hi2 => ?_) _ _ rfl
      rw [scEval_of]
      dsimp only [qpIn]
      have hidx_lt : idx < d * d * wFac := Nat.lt_of_lt_of_eq hi1 (iterMulCircuit_numInputs (d * d) wFac)
      by_cases hEq : idx / wFac = rc.1
      · rw [dif_pos hEq, dif_pos hEq]
      · rw [dif_neg hEq, dif_neg hEq]
        by_cases hbit : idx % wFac < B
        · rw [dif_pos hbit, dif_pos hbit]
          have hrc' : idx / wFac < d * d := div_lt_of_lt_mul_left hidx_lt
          have hrcdd : i.1 * d * d + idx / wFac < m * d * d := by
            have h1 := mul_add_lt_mul_left i.2 hrc'
            rw [← mul_assoc, ← mul_assoc] at h1; exact h1
          have hkl : (i.1 * d * d + idx / wFac) * (2 * B + 1) + 1 + B + idx % wFac < cdNi d m B := by
            have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + idx % wFac < 2 * B + 1)
            dsimp only [cdNi]; omega
          exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans
            (hwcId ⟨(i.1 * d * d + idx / wFac) * (2 * B + 1) + 1 + B + idx % wFac, hkl⟩)
        · rw [dif_neg hbit, dif_neg hbit]
          exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans hwc0
    dsimp only [dVec, out]
    rw [clearDenomDEntriesSC.eq_1]
    dsimp only
    rw [scEval_share, dif_neg (by dsimp only [wInt, cdWInt]; omega)]
    rw [scEval_array]
    have hfin_rc : (⟨(wInt + (r.1 * d + c.1) * wInt + b.1 - wInt) / wInt,
        div_lt_of_lt_mul_left (by have := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 c.2) b.2; dsimp only [wInt, cdWInt] at this ⊢; omega)⟩ : Fin (d * d)) = rc :=
      Fin.ext hdiv_sub
    have hfin_b : (⟨(wInt + (r.1 * d + c.1) * wInt + b.1 - wInt) % wInt,
        Nat.mod_lt _ hwInt_pos⟩ : Fin wInt) = b := Fin.ext hmod_sub
    have hstep : ∀ (rcArg : Fin (d * d)) (bArg : Fin wInt), rcArg = rc → bArg = b →
        scEval (if rcArg.1 / d = rcArg.1 % d then
          scPipeDirect (scCastOut (two_mul wInt).symm
            (scShare
              (scPipeDirect (scPipe (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
                  (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
                  (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
                (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs (d * d) wFac)
                  (iterMulCircuit_numOutputs (d * d) wFac))
                (fun idx =>
                  let rc' := idx.1 / wFac; let bit := idx.1 % wFac
                  have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
                  if hbit : bit < B then
                    ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                      have hrcdd : i.1 * d * d + rc' < m * d * d := by
                        have h1 := mul_add_lt_mul_left i.2 hrc'; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                      have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                      dsimp only [wFac, cdWithConstsOut, cdNi] at h1 ⊢; omega⟩
                  else ⟨0, by dsimp only [wFac, cdWithConstsOut]; omega⟩))
                (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs wMul wInt)
                  (extendSignCircuit_numOutputs wMul wInt)))
              (scPipeDirect (scPipe (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
                  (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
                  (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
                (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs (d * d) wFac)
                  (iterMulCircuit_numOutputs (d * d) wFac))
                (fun idx =>
                  let rc' := idx.1 / wFac; let bit := idx.1 % wFac
                  have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
                  if hEq : rc' = rcArg.1 then
                    ⟨1 + (rcArg.1 * wFac + bit), by
                      have hbit : bit < wFac := Nat.mod_lt _ (Nat.succ_pos _)
                      have h1 := mul_add_lt_mul_left rcArg.2 hbit
                      dsimp only [wFac, cdWithConstsOut] at h1 ⊢; omega⟩
                  else if hbit : bit < B then
                    ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                      have hrcdd : i.1 * d * d + rc' < m * d * d := by
                        have h1 := mul_add_lt_mul_left i.2 hrc'; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                      have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                      dsimp only [wFac, cdWithConstsOut, cdNi] at h1 ⊢; omega⟩
                  else ⟨0, by dsimp only [wFac, cdWithConstsOut]; omega⟩))
                (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs wMul wInt)
                  (extendSignCircuit_numOutputs wMul wInt)))))
            (scOf (subTwosCircuit wInt) (subTwosCircuit_numInputs wInt) (subTwosCircuit_numOutputs wInt))
        else
          scPipeDirect
            (scPipeDirect (scPipe (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
                (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
                (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
              (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs (d * d) wFac)
                (iterMulCircuit_numOutputs (d * d) wFac))
              (fun idx =>
                let rc' := idx.1 / wFac; let bit := idx.1 % wFac
                have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
                if hEq : rc' = rcArg.1 then
                  ⟨1 + (rcArg.1 * wFac + bit), by
                    have hbit : bit < wFac := Nat.mod_lt _ (Nat.succ_pos _)
                    have h1 := mul_add_lt_mul_left rcArg.2 hbit
                    dsimp only [wFac, cdWithConstsOut] at h1 ⊢; omega⟩
                else if hbit : bit < B then
                  ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                    have hrcdd : i.1 * d * d + rc' < m * d * d := by
                      have h1 := mul_add_lt_mul_left i.2 hrc'; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                    have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                    dsimp only [wFac, cdWithConstsOut, cdNi] at h1 ⊢; omega⟩
                else ⟨0, by dsimp only [wFac, cdWithConstsOut]; omega⟩))
              (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs wMul wInt)
                (extendSignCircuit_numOutputs wMul wInt)))
            (scOf (negTwosCircuit wInt) (negTwosCircuit_numInputs wInt) (negTwosCircuit_numOutputs wInt))) x bArg =
        if r = c then
          (subTwosCircuit wInt).eval
            (fun k =>
              have hk : k.1 < 2 * wInt := Nat.lt_of_lt_of_eq k.2 (subTwosCircuit_numInputs wInt)
              if h : k.1 < wInt then qProdVec ⟨k.1, h⟩ else qpVec ⟨k.1 - wInt, by omega⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (subTwosCircuit_numOutputs wInt).symm⟩
        else
          (negTwosCircuit wInt).eval
            (fun k => qpVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wInt)⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (negTwosCircuit_numOutputs wInt).symm⟩ := by
      rintro rcArg bArg rfl rfl
      by_cases hrc : r = c
      · have hrc' : rc.1 / d = rc.1 % d := by rw [hrc_div, hrc_mod]; exact congrArg Fin.val hrc
        rw [if_pos hrc, if_pos hrc', scEval_pipeDirect, scEval_of]
        refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
        rw [scEval_castOut, scEval_share]
        by_cases hk : k < wInt
        · rw [dif_pos hk, dif_pos hk]
          dsimp only [qProdVec, out]
          symm
          rw [clearDenomDEntriesSC.eq_1]
          dsimp only
          rw [scEval_share, dif_pos hk] <;> simp only [wFac, wMul, wInt]
        · rw [dif_neg hk, dif_neg hk]
          have hk2' : k - wInt < wInt := by
            have := Nat.lt_of_lt_of_eq hk1 (subTwosCircuit_numInputs wInt); omega
          exact hqp_match rc rfl ⟨k - wInt, hk2'⟩
      · have hrc' : ¬ (rc.1 / d = rc.1 % d) := by
          rw [hrc_div, hrc_mod]; exact fun h => hrc (Fin.ext h)
        rw [if_neg hrc, if_neg hrc', scEval_pipeDirect, scEval_of]
        refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
        have hk2' : k < wInt := Nat.lt_of_lt_of_eq hk1 (negTwosCircuit_numInputs wInt)
        exact hqp_match rc rfl ⟨k, hk2'⟩
    exact hstep _ _ hfin_rc hfin_b
  by_cases hrc : r = c
  · have hd_int : bitsToInt dVec = Q - qpVal := by
      let pairIn : Fin (2 * wInt) → Bool := fun k =>
        if h : k.1 < wInt then qProdVec ⟨k.1, h⟩ else qpVec ⟨k.1 - wInt, by omega⟩
      have hzm := subTwosCircuit_eval_zmod wInt hwInt_pos pairIn
      have hL : (fun k : Fin wInt => pairIn ⟨k.1, by omega⟩) = qProdVec := by
        funext k; dsimp only [pairIn]; rw [dif_pos k.2]
      have hR : (fun k : Fin wInt => pairIn ⟨wInt + k.1, by omega⟩) = qpVec := by
        funext k; dsimp only [pairIn]; rw [dif_neg (by omega)]
        congr 1; ext; dsimp only; omega
      dsimp only at hzm
      rw [hL, hR, hqProd_eq, hqpVec_int] at hzm
      have hd_eq_sub : dVec = fun b : Fin wInt =>
          (subTwosCircuit wInt).eval
            (fun k => pairIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (subTwosCircuit_numInputs wInt)⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (subTwosCircuit_numOutputs wInt).symm⟩ := by
        funext b; rw [hdVec_eval b, if_pos hrc]
      rw [hd_eq_sub]
      have hpow2 : (2 ^ (d * d * B + 1) : ℤ) = 2 * (2 ^ (d * d * B) : ℤ) := by rw [pow_succ']
      refine bitsToInt_eq_of_zmod hwInt_pos _ (Q - qpVal) (by omega) (by omega) ?_
      push_cast; exact hzm
    change (bitsToInt dVec : ℚ) = (Q : ℚ) * (1 - P i) r c ∧ (bitsToInt dVec).natAbs < 2 ^ (d * d * B + 1)
    rw [hd_int]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.sub_apply, Matrix.one_apply, hrc, ↓reduceIte, Int.cast_sub, hqpVal_rat]
      ring
    · have hQ_nat : Q.natAbs < 2 ^ (d * d * B) := by
        have h1 : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (by omega)
        exact_mod_cast (h1.symm ▸ hQ_lt)
      have hsub_le : (Q - qpVal).natAbs ≤ Q.natAbs + qpVal.natAbs := Int.natAbs_sub_le Q qpVal
      rw [pow_succ']; omega
  · have hd_int : bitsToInt dVec = -qpVal := by
      have hzm := negTwosCircuit_eval_zmod wInt hwInt_pos qpVec
      rw [hqpVec_int] at hzm
      have hd_eq_neg : dVec = fun b : Fin wInt =>
          (negTwosCircuit wInt).eval
            (fun k => qpVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (negTwosCircuit_numInputs wInt)⟩)
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (negTwosCircuit_numOutputs wInt).symm⟩ := by
        funext b; rw [hdVec_eval b, if_neg hrc]
      rw [hd_eq_neg]
      refine bitsToInt_eq_of_zmod hwInt_pos _ (-qpVal) (by omega) (by omega) ?_
      push_cast; exact hzm
    change (bitsToInt dVec : ℚ) = (Q : ℚ) * (1 - P i) r c ∧ (bitsToInt dVec).natAbs < 2 ^ (d * d * B + 1)
    rw [hd_int]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.sub_apply, Matrix.one_apply, hrc, ↓reduceIte, Int.cast_neg, hqpVal_rat]
      ring
    · rw [Int.natAbs_neg, pow_succ']; omega

private lemma clearDenomPivotSC_eval
    (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (cdNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by rw [encodePayload_length]; exact k.2))
    (i : Fin m) :
    letI : NeZero d := ⟨hd0⟩
    let out := scEval (clearDenomPivotSC d m B hm0 hd0 hb0 i) x
    out ⟨0, by omega⟩ = isIdMat (P i) ∧
    (∀ p : Fin d, out ⟨1 + p.1, by omega⟩ =
      if isIdMat (P i) then false else decide (p = pivotIdx (1 - P i))) ∧
    (∀ p : Fin d, out ⟨1 + d + p.1, by omega⟩ =
      if isIdMat (P i) then false else decide (p = pivotIdx (1 - P i))) := by
  have : NeZero d := ⟨hd0⟩
  intro out
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let wInt := cdWInt d B
  have hwInt_pos : 0 < wInt := by dsimp only [wInt, cdWInt]; omega
  obtain ⟨hQ_ge1, _, hD_eval⟩ := clearDenomDEntriesSC_eval d m B hm0 hd0 hb0 P hbnd x hx i
  let Q : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
  have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  let qd := clearDenomDEntriesSC d m B hm0 hd0 hb0 i
  let qdOut := scEval qd x
  have hdZero_iff : ∀ r c : Fin d,
      (isZeroCircuit wInt).eval
        (fun k => qdOut ⟨wInt + (r.1 * d + c.1) * wInt + k.1, by
          have hk : k.1 < wInt := Nat.lt_of_lt_of_eq k.2 (isZeroCircuit_numInputs wInt)
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 c.2) hk
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
        ⟨0, by simp⟩ = true ↔ (1 - P i) r c = 0 := by
    intro r c
    let v : Fin wInt → Bool := fun k => qdOut ⟨wInt + (r.1 * d + c.1) * wInt + k.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 c.2) k.2
      dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
    have hiz := isZeroCircuit_eval wInt v
    have heq_in : (isZeroCircuit wInt).eval
        (fun k => qdOut ⟨wInt + (r.1 * d + c.1) * wInt + k.1, _⟩) ⟨0, by simp⟩ =
        (isZeroCircuit wInt).eval (fun k => v ⟨k.1, Nat.lt_of_lt_of_eq k.2 (isZeroCircuit_numInputs wInt)⟩) ⟨0, by simp⟩ :=
      boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    rw [heq_in, hiz, ← bitsToInt_eq_zero_iff hwInt_pos v]
    have hrat := (hD_eval r c).1
    constructor
    · intro h0
      have h0q : (bitsToInt v : ℚ) = 0 := by exact_mod_cast h0
      rw [hrat] at h0q
      exact (mul_eq_zero.mp h0q).resolve_left hQ_ne
    · intro h0
      have h0q : (bitsToInt v : ℚ) = 0 := by rw [hrat, h0, mul_zero]
      exact_mod_cast h0q
  have hisId_eq : out ⟨0, by omega⟩ = isIdMat (P i) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [out]
    rw [clearDenomPivotSC.eq_1]
    dsimp only
    rw [scEval_share, dif_pos (by dsimp only; omega), scEval_pipeDirect, scEval_of]
    rw [balancedBoolTreeCircuit_eval]
    simp only [Bool.false_eq_true, ↓reduceIte, isIdMat, decide_eq_true_eq]
    constructor
    · intro hall
      ext r c
      have hrc := hall ⟨r.1 * d + c.1, by rw [balancedBoolTreeCircuit_numInputs]; exact mul_add_lt_mul_left r.2 c.2⟩
      rw [scEval_castOut, scEval_array] at hrc
      simp only [Nat.div_one, Nat.mod_one] at hrc
      rw [scEval_pipe, scEval_of] at hrc
      have hz := (hdZero_iff r c).mp (by
        refine (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans hrc)
      simp only [Matrix.sub_apply, sub_eq_zero] at hz
      exact hz.symm
    · intro hP1 rc
      have hrc_lt : rc.1 < d * d := Nat.lt_of_lt_of_eq rc.2 (balancedBoolTreeCircuit_numInputs (d * d) false)
      let r : Fin d := ⟨rc.1 / d, div_lt_of_lt_mul_left hrc_lt⟩
      let c : Fin d := ⟨rc.1 % d, Nat.mod_lt _ hd_pos⟩
      have hrc_eq : r.1 * d + c.1 = rc.1 := by
        dsimp only [r, c]; rw [mul_comm]; exact Nat.div_add_mod rc.1 d
      rw [scEval_castOut, scEval_array]
      simp only [Nat.div_one, Nat.mod_one]
      rw [scEval_pipe, scEval_of]
      have hz : (1 - P i) r c = 0 := by rw [hP1, sub_self]; rfl
      have hiz := (hdZero_iff r c).mpr hz
      refine (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl).trans hiz
      congr 1; ext; dsimp only; rw [hrc_eq]
  have hpivot_eq : ∀ p : Fin d,
      out ⟨1 + p.1, by omega⟩ =
        if isIdMat (P i) then false else decide (p = pivotIdx (1 - P i)) := by
    intro p
    let pFlags : Fin d → Bool := fun q => decide ((1 - P i) q q ≠ 0)
    have hp_iff : out ⟨1 + p.1, by omega⟩ = true ↔
        (pFlags p = true ∧ ∀ q : Fin d, q.1 < p.1 → pFlags q = false) := by
      have hprio := priorityFirstCircuit_eval d pFlags p
      rw [← hprio]
      dsimp only [out]
      rw [clearDenomPivotSC.eq_1]
      dsimp only
      rw [scEval_share, dif_neg (by dsimp only; omega)]
      have hsub1 : 1 + p.1 - 1 = p.1 := by omega
      rw [scEval_share, dif_pos (by dsimp only; omega)]
      rw [scEval_pipeDirect, scEval_of]
      refine iff_of_eq (congrArg (· = true)
        (boolCircuit_eval_congr rfl _ _ (fun q hq1 hq2 => ?_) _ _ (by dsimp only; exact hsub1)))
      have hq_lt : q < d := Nat.lt_of_lt_of_eq hq1 (priorityFirstCircuit_numInputs d)
      rw [scEval_castOut, scEval_array]
      simp only [Nat.div_one, Nat.mod_one]
      rw [scEval_pipeDirect, scEval_of, bitwiseNotCircuit_eval, scEval_pipe, scEval_of]
      dsimp only [pFlags]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_true_eq]
      have hiz := hdZero_iff ⟨q, hq_lt⟩ ⟨q, hq_lt⟩
      have hce : (isZeroCircuit wInt).eval
          (fun k => qdOut ⟨wInt + (q * d + q) * wInt + k.1, by
            have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left hq_lt hq_lt) (Nat.lt_of_lt_of_eq k.2 (isZeroCircuit_numInputs wInt))
            dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩) ⟨0, by simp⟩ = false ↔ (1 - P i) ⟨q, hq_lt⟩ ⟨q, hq_lt⟩ ≠ 0 := by
        constructor
        · intro hf h0; exact Bool.false_ne_true (hf.symm.trans (hiz.mpr h0))
        · intro hne
          cases hb : (isZeroCircuit wInt).eval _ ⟨0, by simp⟩
          · rfl
          · exact absurd (hiz.mp hb) hne
      rw [← hce]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hP_ne_one : ratMatToEnd (P i) ≠ 1 := by
        intro h1
        have := (isIdMat_eq_true_iff (P i)).mpr h1
        rw [hid] at this; exact Bool.false_ne_true this
      have hcorank : IsCorankOneProj (ratMatToEnd (P i)) :=
        (hvalid.2 i).resolve_left hP_ne_one
      have hden_ne : pivotDenom (P i) ≠ 0 := (corankOne_trace_one_and_pivot hcorank).2.1
      have hex : ∃ k : Fin d, (1 - P i) k k ≠ 0 := by
        refine ⟨pivotIdx (1 - P i), ?_⟩
        simpa [pivotDenom, hid] using hden_ne
      apply Bool.eq_iff_iff.mpr
      rw [hp_iff]
      simp only [decide_eq_true_eq, pFlags, decide_eq_false_iff_not, not_not]
      exact pivotIdx_char (1 - P i) hex p
    · simp only [↓reduceIte]
      have hP1 : P i = 1 := of_decide_eq_true hid
      apply Bool.eq_iff_iff.mpr
      rw [hp_iff]
      simp [pFlags, hP1]
  have hactive_eq : ∀ p : Fin d,
      out ⟨1 + d + p.1, by omega⟩ =
        if isIdMat (P i) then false else decide (p = pivotIdx (1 - P i)) := by
    intro p
    let maskIn : Fin (1 + d) → Bool := fun k =>
      if k.1 = 0 then !isIdMat (P i)
      else if isIdMat (P i) then false else decide (⟨k.1 - 1, by omega⟩ = pivotIdx (1 - P i))
    have hmask := maskCircuit_eval d maskIn p
    have hcongr : out ⟨1 + d + p.1, by omega⟩ =
        (maskCircuit d).eval
          (fun k => maskIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (maskCircuit_numInputs d)⟩)
          ⟨p.1, Nat.lt_of_lt_of_eq p.2 (maskCircuit_numOutputs d).symm⟩ := by
      dsimp only [out]
      rw [clearDenomPivotSC.eq_1]
      dsimp only
      rw [scEval_share, dif_neg (by dsimp only; omega)]
      rw [scEval_share, dif_neg (by dsimp only; omega)]
      rw [scEval_pipeDirect, scEval_of]
      refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ (by dsimp only; omega)
      have hk_lt : k < 1 + d := Nat.lt_of_lt_of_eq hk1 (maskCircuit_numInputs d)
      rw [scEval_share]
      dsimp only [maskIn]
      by_cases hk0 : k = 0
      · subst hk0
        rw [dif_pos (by omega), if_pos rfl, scEval_pipeDirect, scEval_of, bitwiseNotCircuit_eval]
        congr 1
        have h0 := hisId_eq
        dsimp only [out] at h0
        rw [clearDenomPivotSC.eq_1] at h0
        dsimp only at h0
        rw [scEval_share, dif_pos (by dsimp only; omega)] at h0
        exact h0
      · rw [dif_neg (by omega), if_neg hk0]
        have hp := hpivot_eq ⟨k - 1, by omega⟩
        dsimp only [out] at hp
        rw [clearDenomPivotSC.eq_1] at hp
        dsimp only at hp
        rw [scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_pos (by dsimp only; omega)] at hp
        have hidx : (⟨1 + (k - 1) - 1, by omega⟩ : Fin d) = ⟨k - 1, by omega⟩ := by ext; dsimp only; omega
        rw [hidx] at hp
        exact hp
    rw [hcongr, hmask]
    dsimp only [maskIn]
    have hne : ¬ (1 + p.1 = 0) := by omega
    simp only [↓reduceIte, hne, Nat.add_sub_cancel_left]
    cases isIdMat (P i) <;> simp
  exact ⟨hisId_eq, hpivot_eq, hactive_eq⟩

private lemma clearDenomPerMatSC_eval
    (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (cdNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by rw [encodePayload_length]; exact k.2))
    (i : Fin m) :
    letI : NeZero d := ⟨hd0⟩
    let wInt := cdWInt d B
    let out := scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
    let Q : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    let Ddiag : ℤ :=
      if isIdMat (P i) then 1
      else Q * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
    1 ≤ Q ∧ Ddiag ≠ 0 ∧
    (Ddiag : ℚ) = (if isIdMat (P i) then 1 else (Q : ℚ) * pivotDenom (P i)) ∧
    out ⟨0, by omega⟩ = isIdMat (P i) ∧
    (∀ r : Fin d,
      let uVal := bitsToInt (fun b : Fin wInt =>
        out ⟨1 + r.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left r.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      (uVal : ℚ) = (Q : ℚ) * pivotCol (P i) r ∧ uVal.natAbs < 2 ^ (d * d * B + 1)) ∧
    (∀ c : Fin d,
      let fVal := bitsToInt (fun b : Fin wInt =>
        out ⟨1 + d * wInt + c.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left c.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      (fVal : ℚ) = (Q : ℚ) * rawPivotRow (P i) c ∧ fVal.natAbs < 2 ^ (d * d * B + 1)) ∧
    bitsToInt (fun b : Fin wInt =>
      out ⟨1 + d * wInt + d * wInt + b.1, by
        have h1 := b.2; dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩) = Ddiag ∧
    bitsToInt (fun b : Fin wInt =>
      out ⟨1 + d * wInt + d * wInt + wInt + b.1, by
        have h1 := b.2; dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩) = Q := by
  have : NeZero d := ⟨hd0⟩
  intro wInt out Q Ddiag
  have hwInt_pos : 0 < wInt := by dsimp only [wInt, cdWInt]; omega
  obtain ⟨hQ_ge1, hqProd_eval, hD_eval⟩ := clearDenomDEntriesSC_eval d m B hm0 hd0 hb0 P hbnd x hx i
  obtain ⟨hisId_pv, hpivot_pv, hactive_pv⟩ := clearDenomPivotSC_eval d m B hm0 hd0 hb0 P hvalid hbnd x hx i
  let qd := clearDenomDEntriesSC d m B hm0 hd0 hb0 i
  let pv := clearDenomPivotSC d m B hm0 hd0 hb0 i
  let qdOut := scEval qd x
  let pvOut := scEval pv x
  have hsel_eval : ∀ (sel : Fin d → Bool) (cands : Fin d → Fin wInt → Bool),
      (∀ p : Fin d, sel p = if isIdMat (P i) then false else decide (p = pivotIdx (1 - P i))) →
      ∀ b : Fin wInt,
        (selectOneHotCircuit d wInt).eval
          (fun k =>
            have hk : k.1 < d + d * wInt := Nat.lt_of_lt_of_eq k.2 (selectOneHotCircuit_numInputs d wInt)
            if h : k.1 < d then sel ⟨k.1, h⟩
            else cands ⟨(k.1 - d) / wInt, div_lt_of_lt_mul_left (by omega)⟩
              ⟨(k.1 - d) % wInt, Nat.mod_lt _ hwInt_pos⟩)
          ⟨b.1, Nat.lt_of_lt_of_eq b.2 (selectOneHotCircuit_numOutputs d wInt).symm⟩ =
        if isIdMat (P i) then false else cands (pivotIdx (1 - P i)) b := by
    intro sel cands hsel b
    let xSel : Fin (d + d * wInt) → Bool := fun k =>
      if h : k.1 < d then sel ⟨k.1, h⟩
      else cands ⟨(k.1 - d) / wInt, div_lt_of_lt_mul_left (by omega)⟩
        ⟨(k.1 - d) % wInt, Nat.mod_lt _ hwInt_pos⟩
    have hs := selectOneHotCircuit_eval d wInt xSel b
    apply Bool.eq_iff_iff.mpr
    have heq : (selectOneHotCircuit d wInt).eval _ _ =
        (selectOneHotCircuit d wInt).eval
          (fun k => xSel ⟨k.1, Nat.lt_of_lt_of_eq k.2 (selectOneHotCircuit_numInputs d wInt)⟩)
          ⟨b.1, Nat.lt_of_lt_of_eq b.2 (selectOneHotCircuit_numOutputs d wInt).symm⟩ :=
      boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    rw [heq, hs]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let p0 := pivotIdx (1 - P i)
      have hsub : d + p0.1 * wInt + b.1 - d = p0.1 * wInt + b.1 := by omega
      have hdiv : (d + p0.1 * wInt + b.1 - d) / wInt = p0.1 := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos,
          Nat.div_eq_of_lt b.2, zero_add]
      have hmod : (d + p0.1 * wInt + b.1 - d) % wInt = b.1 := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      constructor
      · rintro ⟨j, hj1, hj2⟩
        dsimp only [xSel] at hj1 hj2
        rw [dif_pos j.2, hsel j, hid] at hj1
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hj1
        subst hj1
        rw [dif_neg (by omega)] at hj2
        simpa [p0, hdiv, hmod] using hj2
      · intro hval
        refine ⟨p0, ?_, ?_⟩
        · dsimp only [xSel]
          rw [dif_pos p0.2, hsel p0, hid]
          simp [p0]
        · dsimp only [xSel]
          rw [dif_neg (by omega)]
          simpa [p0, hdiv, hmod] using hval
    · simp only [↓reduceIte, Bool.false_eq_true, iff_false, not_exists]
      intro j ⟨hj1, _⟩
      dsimp only [xSel] at hj1
      rw [dif_pos j.2, hsel j, hid] at hj1
      simp at hj1
  have hDdiag_rat : (Ddiag : ℚ) = if isIdMat (P i) then 1 else (Q : ℚ) * pivotDenom (P i) := by
    dsimp only [Ddiag]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let p0 := pivotIdx (1 - P i)
      let dDiagVal := bitsToInt (fun b : Fin wInt =>
        qdOut ⟨wInt + (p0.1 * d + p0.1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left p0.2 p0.2) b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      have hd_rat : (dDiagVal : ℚ) = (Q : ℚ) * pivotDenom (P i) := by
        have h1 := (hD_eval p0 p0).1
        have hpiv_eq : pivotDenom (P i) = (1 - P i) p0 p0 := by
          simp [pivotDenom, hid, p0]
        rw [hpiv_eq]
        exact h1
      have hmul_q : ((dDiagVal * ((pivotDenom (P i)).den : ℤ) : ℤ) : ℚ) =
          ((Q * ((pivotDenom (P i)).num : ℤ) : ℤ) : ℚ) := by
        have hdn : ((pivotDenom (P i)).den : ℚ) ≠ 0 := by exact_mod_cast (pivotDenom (P i)).den_nz
        have hq : pivotDenom (P i) * ((pivotDenom (P i)).den : ℚ) = ((pivotDenom (P i)).num : ℚ) := by
          conv_lhs => arg 1; rw [← Rat.num_div_den (pivotDenom (P i))]
          exact div_mul_cancel₀ _ hdn
        push_cast
        rw [hd_rat, mul_assoc, hq]
      have hmul_z : dDiagVal * ((pivotDenom (P i)).den : ℤ) = Q * ((pivotDenom (P i)).num : ℤ) :=
        Int.cast_injective hmul_q
      have hdiv_z : Q * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ) = dDiagVal := by
        rw [← hmul_z, Int.mul_ediv_cancel _ (by exact_mod_cast (pivotDenom (P i)).den_nz)]
      rw [hdiv_z, hd_rat]
    · simp
  have hDdiag_ne : Ddiag ≠ 0 := by
    intro h0
    have hq0 : (Ddiag : ℚ) = 0 := by exact_mod_cast h0
    rw [hDdiag_rat] at hq0
    cases hid : isIdMat (P i)
    · rw [hid] at hq0; simp only [Bool.false_eq_true, ↓reduceIte] at hq0
      have hP_ne_one : ratMatToEnd (P i) ≠ 1 := by
        intro h1; have := (isIdMat_eq_true_iff (P i)).mpr h1; rw [hid] at this; exact Bool.false_ne_true this
      have hden_ne : pivotDenom (P i) ≠ 0 :=
        (corankOne_trace_one_and_pivot ((hvalid.2 i).resolve_left hP_ne_one)).2.1
      have hQ_ne : (Q : ℚ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
      exact mul_ne_zero hQ_ne hden_ne hq0
    · rw [hid] at hq0; simp at hq0
  -- 1. isId bit
  have hisId_out : out ⟨0, by omega⟩ = isIdMat (P i) := by
    dsimp only [out]
    rw [clearDenomPerMatSC.eq_1]
    dsimp only
    rw [scEval_castOut, scEval_share, dif_pos (by dsimp only; omega), scEval_pipe, scEval_wire]
    exact hisId_pv
  -- 2. uCol block
  have huCol_out : ∀ r : Fin d,
      let uVal := bitsToInt (fun b : Fin wInt =>
        out ⟨1 + r.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left r.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      (uVal : ℚ) = (Q : ℚ) * pivotCol (P i) r ∧ uVal.natAbs < 2 ^ (d * d * B + 1) := by
    intro r
    have hbit : ∀ b : Fin wInt,
        out ⟨1 + r.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left r.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩ =
        if isIdMat (P i) then false
        else qdOut ⟨wInt + (r.1 * d + (pivotIdx (1 - P i)).1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 (pivotIdx (1 - P i)).2) b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩ := by
      intro b
      let sel : Fin d → Bool := fun p => pvOut ⟨1 + d + p.1, by omega⟩
      let cands : Fin d → Fin wInt → Bool := fun p k =>
        qdOut ⟨wInt + (r.1 * d + p.1) * wInt + k.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 p.2) k.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
      have hs := hsel_eval sel cands hactive_pv b
      dsimp only [out]
      rw [clearDenomPerMatSC.eq_1]
      dsimp only
      rw [scEval_castOut, scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      have hsub1 : 1 + r.1 * wInt + b.1 - 1 = r.1 * wInt + b.1 := by omega
      have hlt_dw : 1 + r.1 * wInt + b.1 - 1 < d * wInt := by
        rw [hsub1]; exact mul_add_lt_mul_left r.2 b.2
      rw [scEval_share, dif_pos (by dsimp only [wInt] at hlt_dw ⊢; exact hlt_dw), scEval_array]
      have hdiv : (1 + r.1 * wInt + b.1 - 1) / wInt = r.1 := by
        rw [hsub1, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos,
          Nat.div_eq_of_lt b.2, zero_add]
      have hmod : (1 + r.1 * wInt + b.1 - 1) % wInt = b.1 := by
        rw [hsub1, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      rw [scEval_pipeDirect, scEval_of]
      refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ (by dsimp only [wInt] at hmod ⊢; exact hmod)).trans hs
      rw [scEval_share]
      dsimp only
      by_cases hk : k < d
      · rw [dif_pos hk, dif_pos hk, scEval_pipe, scEval_wire]; rfl
      · rw [dif_neg hk, dif_neg hk, scEval_array, scEval_pipe, scEval_wire]
        dsimp only [cands, qdOut]
        congr 1; ext; dsimp only [wInt, id] at hdiv ⊢
        exact congrArg (fun t => cdWInt d B + (t * d + (k - d) / cdWInt d B) * cdWInt d B + (k - d) % cdWInt d B) hdiv
    dsimp only
    have hfun : (fun b : Fin wInt => out ⟨1 + r.1 * wInt + b.1, _⟩) =
        fun b : Fin wInt => if isIdMat (P i) then false
          else qdOut ⟨wInt + (r.1 * d + (pivotIdx (1 - P i)).1) * wInt + b.1, _⟩ := funext hbit
    rw [hfun]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte, pivotCol, hid]
      exact hD_eval r (pivotIdx (1 - P i))
    · simp only [↓reduceIte, pivotCol, hid, mul_zero]
      have hz : bitsToInt (fun _ : Fin wInt => false) = 0 :=
        (bitsToInt_eq_zero_iff hwInt_pos _).mpr (fun _ => rfl)
      rw [hz]
      exact ⟨rfl, pow_pos (by decide) _⟩
  -- 3. fRow block
  have hfRow_out : ∀ c : Fin d,
      let fVal := bitsToInt (fun b : Fin wInt =>
        out ⟨1 + d * wInt + c.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left c.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩)
      (fVal : ℚ) = (Q : ℚ) * rawPivotRow (P i) c ∧ fVal.natAbs < 2 ^ (d * d * B + 1) := by
    intro c
    have hbit : ∀ b : Fin wInt,
        out ⟨1 + d * wInt + c.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left c.2 b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩ =
        if isIdMat (P i) then false
        else qdOut ⟨wInt + ((pivotIdx (1 - P i)).1 * d + c.1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left (pivotIdx (1 - P i)).2 c.2) b.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩ := by
      intro b
      let sel : Fin d → Bool := fun p => pvOut ⟨1 + d + p.1, by omega⟩
      let cands : Fin d → Fin wInt → Bool := fun p k =>
        qdOut ⟨wInt + (p.1 * d + c.1) * wInt + k.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 c.2) k.2
          dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
      have hs := hsel_eval sel cands hactive_pv b
      dsimp only [out]
      rw [clearDenomPerMatSC.eq_1]
      dsimp only
      rw [scEval_castOut, scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      have hsub : 1 + d * wInt + c.1 * wInt + b.1 - 1 - d * wInt = c.1 * wInt + b.1 := by omega
      have hlt_dw : 1 + d * wInt + c.1 * wInt + b.1 - 1 - d * wInt < d * wInt := by
        rw [hsub]; exact mul_add_lt_mul_left c.2 b.2
      rw [scEval_share, dif_pos (by dsimp only [wInt] at hlt_dw ⊢; exact hlt_dw), scEval_array]
      have hdiv : (1 + d * wInt + c.1 * wInt + b.1 - 1 - d * wInt) / wInt = c.1 := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos,
          Nat.div_eq_of_lt b.2, zero_add]
      have hmod : (1 + d * wInt + c.1 * wInt + b.1 - 1 - d * wInt) % wInt = b.1 := by
        rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      rw [scEval_pipeDirect, scEval_of]
      refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ (by dsimp only [wInt] at hmod ⊢; exact hmod)).trans hs
      rw [scEval_share]
      dsimp only
      by_cases hk : k < d
      · rw [dif_pos hk, dif_pos hk, scEval_pipe, scEval_wire]; rfl
      · rw [dif_neg hk, dif_neg hk, scEval_array, scEval_pipe, scEval_wire]
        dsimp only [cands, qdOut]
        congr 1; ext; dsimp only [wInt, id] at hdiv ⊢
        exact congrArg (fun t => cdWInt d B + ((k - d) / cdWInt d B * d + t) * cdWInt d B + (k - d) % cdWInt d B) hdiv
    dsimp only
    have hfun : (fun b : Fin wInt => out ⟨1 + d * wInt + c.1 * wInt + b.1, _⟩) =
        fun b : Fin wInt => if isIdMat (P i) then false
          else qdOut ⟨wInt + ((pivotIdx (1 - P i)).1 * d + c.1) * wInt + b.1, _⟩ := funext hbit
    rw [hfun]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte, rawPivotRow, hid]
      exact hD_eval (pivotIdx (1 - P i)) c
    · simp only [↓reduceIte, rawPivotRow, hid, mul_zero]
      have hz : bitsToInt (fun _ : Fin wInt => false) = 0 :=
        (bitsToInt_eq_zero_iff hwInt_pos _).mpr (fun _ => rfl)
      rw [hz]
      exact ⟨rfl, pow_pos (by decide) _⟩
  -- 4. diagSel block
  have hdiag_out : bitsToInt (fun b : Fin wInt =>
      out ⟨1 + d * wInt + d * wInt + b.1, by
        have h1 := b.2; dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩) = Ddiag := by
    let p0 := pivotIdx (1 - P i)
    let nonIdVec : Fin wInt → Bool := fun b =>
      if isIdMat (P i) then false
      else qdOut ⟨wInt + (p0.1 * d + p0.1) * wInt + b.1, by
        have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left p0.2 p0.2) b.2
        dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
    have hbit : ∀ b : Fin wInt,
        out ⟨1 + d * wInt + d * wInt + b.1, by
          have h1 := b.2; dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩ =
        if isIdMat (P i) then decide (b.1 = 0) else nonIdVec b := by
      intro b
      let muxIn : Fin (1 + 2 * wInt) → Bool := fun k =>
        if k.1 = 0 then isIdMat (P i)
        else if k.1 - 1 < wInt then decide (k.1 - 1 = 0)
        else nonIdVec ⟨k.1 - 1 - wInt, by omega⟩
      have hmux := muxCircuit_eval wInt muxIn b
      dsimp only [out]
      rw [clearDenomPerMatSC.eq_1]
      dsimp only
      rw [scEval_castOut, scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
      rw [scEval_share, dif_pos (by dsimp only [wInt]; omega)]
      rw [scEval_pipeDirect, scEval_of]
      refine (boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ (by dsimp only [wInt]; omega)).trans (hmux.trans ?_)
      · have hk_lt : k < 1 + 2 * wInt := Nat.lt_of_lt_of_eq hk1 (muxCircuit_numInputs wInt)
        rw [scEval_castOut, scEval_share]
        dsimp only [muxIn]
        by_cases hk0 : k = 0
        · subst hk0
          rw [dif_pos (by omega), if_pos rfl, scEval_pipe, scEval_wire]
          exact hisId_pv
        · rw [dif_neg (by omega), if_neg hk0, scEval_share]
          dsimp only
          by_cases hk1' : k - 1 < wInt
          · rw [dif_pos (by dsimp only [wInt] at hk1' ⊢; exact hk1'), if_pos hk1', scEval_const]
          · rw [dif_neg (by dsimp only [wInt] at hk1' ⊢; exact hk1'), if_neg hk1', scEval_pipeDirect, scEval_of]
            let sel : Fin d → Bool := fun p => pvOut ⟨1 + p.1, by omega⟩
            let cands : Fin d → Fin wInt → Bool := fun p u =>
              qdOut ⟨wInt + (p.1 * d + p.1) * wInt + u.1, by
                have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 p.2) u.2
                dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩
            have hs := hsel_eval sel cands hpivot_pv ⟨k - 1 - wInt, by omega⟩
            refine (boolCircuit_eval_congr rfl _ _ (fun u hu1 hu2 => ?_) _ _ rfl).trans hs
            rw [scEval_share]
            dsimp only
            by_cases hu : u < d
            · rw [dif_pos hu, dif_pos hu, scEval_pipe, scEval_wire]; rfl
            · rw [dif_neg hu, dif_neg hu, scEval_array, scEval_pipe, scEval_wire]; rfl
      · dsimp only [muxIn]
        have h1 : ¬ (1 + b.1 = 0) := by omega
        have h3 : ¬ (1 + wInt + b.1 = 0) := by omega
        have h4 : ¬ (1 + wInt + b.1 - 1 < wInt) := by omega
        simp only [↓reduceIte, h1, h3, h4, b.2, Nat.add_sub_cancel_left]
        split_ifs
        · rfl
        · exact congrArg nonIdVec (Fin.ext (by dsimp only; omega))
    have hfun : (fun b : Fin wInt => out ⟨1 + d * wInt + d * wInt + b.1, _⟩) =
        fun b : Fin wInt => if isIdMat (P i) then decide (b.1 = 0) else nonIdVec b := funext hbit
    rw [hfun]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte, nonIdVec, hid]
      have hrat : (bitsToInt (fun b : Fin wInt =>
          qdOut ⟨wInt + (p0.1 * d + p0.1) * wInt + b.1, by
            have := mul_add_lt_mul_left (mul_add_lt_mul_left p0.2 p0.2) b.2
            dsimp only [wInt, cdWInt] at this ⊢; omega⟩) : ℚ) = (Ddiag : ℚ) := by
        rw [hDdiag_rat, hid]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpiv_eq : pivotDenom (P i) = (1 - P i) p0 p0 := by simp [pivotDenom, hid, p0]
        rw [hpiv_eq]
        exact (hD_eval p0 p0).1
      exact Int.cast_injective hrat
    · simp only [↓reduceIte, Ddiag, hid]
      exact bitsToInt_one_const (by dsimp [wInt, cdWInt]; omega)
  -- 5. qProd block
  have hqProd_out : bitsToInt (fun b : Fin wInt =>
      out ⟨1 + d * wInt + d * wInt + wInt + b.1, by
        have h1 := b.2; dsimp only [wInt, cdWInt] at h1 ⊢; omega⟩) = Q := by
    change bitsToInt _ = ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    rw [← hqProd_eval]
    refine bitsToInt_congr rfl _ _ fun b hb1 hb2 => ?_
    dsimp only [out]
    rw [clearDenomPerMatSC.eq_1]
    dsimp only
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only [wInt]; omega)]
    rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
    rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
    rw [scEval_share, dif_neg (by dsimp only [wInt]; omega)]
    rw [scEval_pipe, scEval_wire]
    congr 1; ext; dsimp only [wInt, id]; omega
  exact ⟨hQ_ge1, hDdiag_ne, hDdiag_rat, hisId_out, huCol_out, hfRow_out, hdiag_out, hqProd_out⟩

private lemma scEval_share6 {ni a b c d e f tot : ℕ}
    (htot : a + (b + (c + (d + (e + f)))) = tot)
    (A : SC ni a) (B : SC ni b) (C : SC ni c) (D : SC ni d) (E : SC ni e) (F : SC ni f)
    (x : Fin ni → Bool) :
    let S := scCastOut htot (scShare A (scShare B (scShare C (scShare D (scShare E F)))))
    (∀ (k : Fin a), scEval S x ⟨k.1, by omega⟩ = scEval A x k) ∧
    (∀ (k : Fin b) (idx : Fin tot), idx.1 = a + k.1 → scEval S x idx = scEval B x k) ∧
    (∀ (k : Fin c) (idx : Fin tot), idx.1 = a + b + k.1 → scEval S x idx = scEval C x k) ∧
    (∀ (k : Fin d) (idx : Fin tot), idx.1 = a + b + c + k.1 → scEval S x idx = scEval D x k) ∧
    (∀ (k : Fin e) (idx : Fin tot), idx.1 = a + b + c + d + k.1 → scEval S x idx = scEval E x k) ∧
    (∀ (k : Fin f) (idx : Fin tot), idx.1 = a + b + c + d + e + k.1 → scEval S x idx = scEval F x k) := by
  intro S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_pos k.2]
  · intro k idx hidx
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_pos (by dsimp only; omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro k idx hidx
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_pos (by dsimp only; omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro k idx hidx
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_pos (by dsimp only; omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro k idx hidx
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_pos (by dsimp only; omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro k idx hidx
    dsimp only [S]
    rw [scEval_castOut, scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_neg (by dsimp only; omega), scEval_share, dif_neg (by dsimp only; omega),
      scEval_share, dif_neg (by dsimp only; omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)

/-- Full functional specification of `clearDenomStageCircuit d m B`, exposing exact cleared-denominator
relations for all six output blocks (`isId`, `U_int`, `F_int`, `T_num`, `T_den`, `contactArc`) and
magnitude bounds for `U_int` and `F_int`. -/
lemma clearDenomStageCircuit_eval_full
    (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (m * d * d * (2 * B + 1)) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      omega)) :
    letI : NeZero d := ⟨by omega⟩
    let wInt := d * d * B + B + 5
    let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
    let out := (clearDenomStageCircuit d m B).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (clearDenomStageCircuit_numInputs d m B)⟩)
    let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    let Ddiag (i : Fin m) : ℤ :=
      if isIdMat (P i) then 1
      else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
    (∀ i : Fin m, 1 ≤ Q i) ∧
    (∀ i : Fin m, Ddiag i ≠ 0) ∧
    (∀ i : Fin m, out ⟨i.1, by simp; omega⟩ = isIdMat (P i)) ∧
    (∀ (r : Fin d) (j : Fin m),
      let uVal := bitsToInt (fun b : Fin wInt =>
        out ⟨m + (r.1 * m + j.1) * wInt + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt] at hOut hProd ⊢
          omega⟩)
      (uVal : ℚ) = (Q j : ℚ) * U_mat P r j ∧ uVal.natAbs < 2 ^ (d * d * B + 1)) ∧
    (∀ (i : Fin m) (c : Fin d),
      let fVal := bitsToInt (fun b : Fin wInt =>
        out ⟨m + d * m * wInt + (i.1 * d + c.1) * wInt + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt] at hOut hProd ⊢
          omega⟩)
      (fVal : ℚ) = (Q i : ℚ) * F_mat P i c ∧ fVal.natAbs < 2 ^ (d * d * B + 1)) ∧
    (∀ i j : Fin m,
      (bitsToInt (fun b : Fin wT =>
        out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut hProd ⊢
          omega⟩) : ℚ) =
        (Ddiag i : ℚ) * (Q j : ℚ) * contactArray P i j) ∧
    (∀ i j : Fin m,
      bitsToInt (fun b : Fin wT =>
        out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + (i.1 * m + j.1) * wT + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut hProd ⊢
          omega⟩) = Ddiag i * Q j) ∧
    (∀ i j : Fin m,
      out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + i.1 * m + j.1, by
        have hProd := mul_add_lt_mul_left i.2 j.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut ⊢
        omega⟩ = contactArc P i j) := by
  have : NeZero d := ⟨by omega⟩
  intro wInt wT out Q Ddiag
  have hm0 : m ≠ 0 := by omega
  have hd0 : d ≠ 0 := by omega
  have hb0 : B ≠ 0 := by omega
  have hdeg : ¬ (m = 0 ∨ d = 0 ∨ B = 0) := by omega
  have hwInt_pos : 0 < wInt := by dsimp only [wInt]; omega
  have hwT_pos : 0 < wT := by dsimp only [wT, wInt]; omega
  have hpm_pos : 0 < 1 + d * wInt + d * wInt + wInt + wInt := by omega
  let ni := m * d * d * (2 * B + 1)
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  let allMats := scArray ni pmStride m (clearDenomPerMatSC d m B hm0 hd0 hb0)
  let isIdVec := scPipe allMats (scWire m m id) fun i =>
    ⟨i.1 * pmStride, by
      have hpos : 0 < pmStride :=
        Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _) _
      exact mul_add_lt_mul_left i.2 hpos⟩
  let uMat := scPipe allMats (scWire (d * m * wInt) (d * m * wInt) id) fun k =>
    let cell := k.1 / wInt; let bit := k.1 % wInt; let r := cell / m; let i := cell % m
    have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    have hr : r < d := div_div_lt_of_lt_mul3 k.2
    have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
    ⟨i * pmStride + (1 + r * wInt + bit), by
      have hrw : r * wInt + bit < d * wInt := mul_add_lt_mul_left hr hbit
      have hloc : 1 + r * wInt + bit < pmStride := by dsimp only [pmStride]; omega
      exact mul_add_lt_mul_left hi hloc⟩
  let fMat := scPipe allMats (scWire (m * d * wInt) (m * d * wInt) id) fun k =>
    let cell := k.1 / wInt; let bit := k.1 % wInt; let i := cell / d; let c := cell % d
    have hc : c < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
    have hi : i < m := div_div_lt_of_lt_mul3 k.2
    have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
    ⟨i * pmStride + (1 + d * wInt + c * wInt + bit), by
      have hcw : c * wInt + bit < d * wInt := mul_add_lt_mul_left hc hbit
      have hloc : 1 + d * wInt + c * wInt + bit < pmStride := by dsimp only [pmStride]; omega
      exact mul_add_lt_mul_left hi hloc⟩
  let fAndU := scCastOut (add_mul (m * d) (d * m) wInt).symm (scShare fMat uMat)
  let intMulSC := scOf (intMatMulCircuit m m d wInt)
    (intMatMulCircuit_numInputs m m d wInt) (intMatMulCircuit_numOutputs m m d wInt)
  let tNum := scPipeDirect fAndU intMulSC
  let mulSC := scOf (mulCircuit wInt) (mulCircuit_numInputs wInt) (mulCircuit_numOutputs wInt)
  let ext2SC := scOf (extendSignCircuit (2 * wInt) wT)
    (extendSignCircuit_numInputs (2 * wInt) wT) (extendSignCircuit_numOutputs (2 * wInt) wT)
  let tDen := scArray ni wT (m * m) fun ij =>
    let i := ij.1 / m; let j := ij.1 % m
    have hi : i < m := div_lt_of_lt_mul_left ij.2
    have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    let diagMul := scPipe allMats mulSC fun k =>
      if hk : k.1 < wInt then
        ⟨i * pmStride + (1 + d * wInt + d * wInt + k.1), by
          have hloc : 1 + d * wInt + d * wInt + k.1 < pmStride := by dsimp only [pmStride]; omega
          exact mul_add_lt_mul_left hi hloc⟩
      else
        ⟨j * pmStride + (1 + d * wInt + d * wInt + wInt + (k.1 - wInt)), by
          have hloc : 1 + d * wInt + d * wInt + wInt + (k.1 - wInt) < pmStride := by
            dsimp only [pmStride]; omega
          exact mul_add_lt_mul_left hj hloc⟩
    scPipeDirect diagMul ext2SC
  let isZeroSC := scOf (isZeroCircuit wT) (isZeroCircuit_numInputs wT) (isZeroCircuit_numOutputs wT)
  let not1SC := scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let contactArcSC := scArray ni 1 (m * m) fun ij =>
    let isZ := scPipe tNum isZeroSC fun k =>
      ⟨ij.1 * wT + k.1, mul_add_lt_mul_left ij.2 k.2⟩
    scPipeDirect isZ not1SC
  have htot_stage :
      m + (d * m * wInt + (m * d * wInt + (m * m * wT + (m * m * wT + m * m)))) =
      m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + m * m := by
    dsimp only [wInt, wT]; ring
  have hstage_eq : clearDenomStageSC d m B =
      scCastOut htot_stage
        (scShare isIdVec (scShare uMat (scShare fMat
          (scShare tNum (scShare tDen (scCastOut (mul_one _) contactArcSC)))))) := by
    rw [clearDenomStageSC.eq_1, dif_neg hdeg]
  have hS := scEval_share6 htot_stage
    isIdVec uMat fMat tNum tDen (scCastOut (mul_one _) contactArcSC) x
  let allOut := scEval allMats x
  have hpm := fun i : Fin m =>
    clearDenomPerMatSC_eval d m B hm0 hd0 hb0 P hvalid hbnd x hx i
  have hall_get : ∀ (i : Fin m) (off : ℕ) (hoff : off < pmStride),
      allOut ⟨i.1 * pmStride + off, mul_add_lt_mul_left i.2 hoff⟩ =
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x ⟨off, hoff⟩ := by
    intro i off hoff
    dsimp only [allOut, allMats]
    rw [scEval_array]
    have hdiv : (i.1 * pmStride + off) / pmStride = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt hoff, zero_add]
    have hmod : (i.1 * pmStride + off) % pmStride = off := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]
    have hfin1 : (⟨(i.1 * pmStride + off) / pmStride, div_lt_of_lt_mul_left (mul_add_lt_mul_left i.2 hoff)⟩ : Fin m) = i :=
      Fin.ext hdiv
    have hfin2 : (⟨(i.1 * pmStride + off) % pmStride, Nat.mod_lt _ hpm_pos⟩ : Fin pmStride) = ⟨off, hoff⟩ :=
      Fin.ext hmod
    rw [hfin1, hfin2]
  have hout_sc : ∀ (idx : ℕ) (h1 : idx < (clearDenomStageCircuit d m B).numOutputs)
      (h2 : idx < m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + m * m),
      out ⟨idx, h1⟩ = scEval (clearDenomStageSC d m B) x ⟨idx, h2⟩ := fun _ _ _ => rfl
  have hQ_ge1 : ∀ i : Fin m, 1 ≤ Q i := fun i => (hpm i).1
  have hDdiag_ne : ∀ i : Fin m, Ddiag i ≠ 0 := fun i => (hpm i).2.1
  have hDdiag_rat : ∀ i : Fin m, (Ddiag i : ℚ) = if isIdMat (P i) then 1 else (Q i : ℚ) * pivotDenom (P i) :=
    fun i => (hpm i).2.2.1
  -- 1. isId block
  have hisId_out : ∀ i : Fin m, out ⟨i.1, by simp; omega⟩ = isIdMat (P i) := by
    intro i
    rw [hout_sc i.1 _ (by omega), hstage_eq]
    refine (hS.1 i).trans ?_
    dsimp only [isIdVec]
    rw [scEval_pipe, scEval_wire]
    have hg := hall_get i 0 hpm_pos
    simpa [allOut, allMats, add_zero] using hg.trans (hpm i).2.2.2.1
  -- 2. U_int and F_int blocks
  let U_int : Matrix (Fin d) (Fin m) ℤ := fun r j =>
    bitsToInt (fun b : Fin wInt =>
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j) x
        ⟨1 + r.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left r.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩)
  let F_int : Matrix (Fin m) (Fin d) ℤ := fun i c =>
    bitsToInt (fun b : Fin wInt =>
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
        ⟨1 + d * wInt + c.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left c.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩)
  have huMat_bit : ∀ (r : Fin d) (j : Fin m) (b : Fin wInt),
      out ⟨m + (r.1 * m + j.1) * wInt + b.1, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) b.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt] at hOut hProd ⊢; omega⟩ =
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j) x
        ⟨1 + r.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left r.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩ := by
    intro r j b
    have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) b.2
    rw [hout_sc _ _ (by dsimp only [wInt, wT] at hProd ⊢; omega), hstage_eq]
    refine (hS.2.1 ⟨(r.1 * m + j.1) * wInt + b.1, hProd⟩ _ (by dsimp only [wInt]; omega)).trans ?_
    dsimp only [uMat]
    rw [scEval_pipe, scEval_wire]
    have hdiv1 : ((r.1 * m + j.1) * wInt + b.1) / wInt = r.1 * m + j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt b.2, zero_add]
    have hmod1 : ((r.1 * m + j.1) * wInt + b.1) % wInt = b.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    have hdiv2 : (r.1 * m + j.1) / m = r.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt j.2, zero_add]
    have hmod2 : (r.1 * m + j.1) % m = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hg := hall_get j (1 + r.1 * wInt + b.1) (by have := mul_add_lt_mul_left r.2 b.2; dsimp [pmStride]; omega)
    refine (congrArg allOut (Fin.ext ?_)).trans hg
    change ((r.1 * m + j.1) * wInt + b.1) / wInt % m * pmStride +
      (1 + ((r.1 * m + j.1) * wInt + b.1) / wInt / m * wInt +
        ((r.1 * m + j.1) * wInt + b.1) % wInt) = j.1 * pmStride + (1 + r.1 * wInt + b.1)
    rw [hdiv1, hmod1, hdiv2, hmod2]
  have hfMat_bit : ∀ (i : Fin m) (c : Fin d) (b : Fin wInt),
      out ⟨m + d * m * wInt + (i.1 * d + c.1) * wInt + b.1, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) b.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt] at hOut hProd ⊢; omega⟩ =
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
        ⟨1 + d * wInt + c.1 * wInt + b.1, by
          have h1 := mul_add_lt_mul_left c.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩ := by
    intro i c b
    have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) b.2
    rw [hout_sc _ _ (by dsimp only [wInt, wT] at hProd ⊢; omega), hstage_eq]
    refine (hS.2.2.1 ⟨(i.1 * d + c.1) * wInt + b.1, hProd⟩ _ (by dsimp only [wInt]; omega)).trans ?_
    dsimp only [fMat]
    rw [scEval_pipe, scEval_wire]
    have hdiv1 : ((i.1 * d + c.1) * wInt + b.1) / wInt = i.1 * d + c.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt b.2, zero_add]
    have hmod1 : ((i.1 * d + c.1) * wInt + b.1) % wInt = b.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    have hdiv2 : (i.1 * d + c.1) / d = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt c.2, zero_add]
    have hmod2 : (i.1 * d + c.1) % d = c.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    have hg := hall_get i (1 + d * wInt + c.1 * wInt + b.1) (by have := mul_add_lt_mul_left c.2 b.2; dsimp [pmStride]; omega)
    refine (congrArg allOut (Fin.ext ?_)).trans hg
    change ((i.1 * d + c.1) * wInt + b.1) / wInt / d * pmStride +
      (1 + d * wInt + ((i.1 * d + c.1) * wInt + b.1) / wInt % d * wInt +
        ((i.1 * d + c.1) * wInt + b.1) % wInt) =
      i.1 * pmStride + (1 + d * wInt + c.1 * wInt + b.1)
    rw [hdiv1, hmod1, hdiv2, hmod2]
  have huMat_out : ∀ (r : Fin d) (j : Fin m),
      let uVal := bitsToInt (fun b : Fin wInt =>
        out ⟨m + (r.1 * m + j.1) * wInt + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt] at hOut hProd ⊢; omega⟩)
      (uVal : ℚ) = (Q j : ℚ) * U_mat P r j ∧ uVal.natAbs < 2 ^ (d * d * B + 1) := by
    intro r j
    have heq : (fun b : Fin wInt => out ⟨m + (r.1 * m + j.1) * wInt + b.1, _⟩) =
        fun b : Fin wInt =>
          scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j) x
            ⟨1 + r.1 * wInt + b.1, by have h1 := mul_add_lt_mul_left r.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩ :=
      funext (huMat_bit r j)
    dsimp only; rw [heq]
    exact (hpm j).2.2.2.2.1 r
  have hfMat_out : ∀ (i : Fin m) (c : Fin d),
      let fVal := bitsToInt (fun b : Fin wInt =>
        out ⟨m + d * m * wInt + (i.1 * d + c.1) * wInt + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt] at hOut hProd ⊢; omega⟩)
      (fVal : ℚ) = (Q i : ℚ) * F_mat P i c ∧ fVal.natAbs < 2 ^ (d * d * B + 1) := by
    intro i c
    have heq : (fun b : Fin wInt => out ⟨m + d * m * wInt + (i.1 * d + c.1) * wInt + b.1, _⟩) =
        fun b : Fin wInt =>
          scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
            ⟨1 + d * wInt + c.1 * wInt + b.1, by have h1 := mul_add_lt_mul_left c.2 b.2; dsimp only [wInt] at h1 ⊢; omega⟩ :=
      funext (hfMat_bit i c)
    dsimp only; rw [heq]
    exact (hpm i).2.2.2.2.2.1 c
  -- 3. T_num block via intMatMulCircuit_eval
  let fuIn : Fin ((m * d + d * m) * wInt) → Bool := fun k =>
    if hk : k.1 < m * d * wInt then
      let cell := k.1 / wInt; let bit := k.1 % wInt; let i := cell / d; let c := cell % d
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 ⟨i, div_div_lt_of_lt_mul3 hk⟩) x
        ⟨1 + d * wInt + c * wInt + bit, by
          have hc : c < d := Nat.mod_lt _ (by omega)
          have hbit : bit < wInt := Nat.mod_lt _ hwInt_pos
          have h1 := mul_add_lt_mul_left hc hbit; dsimp only [wInt] at h1 ⊢; omega⟩
    else
      let rest := k.1 - m * d * wInt
      have hrest : rest < d * m * wInt := by
        have hmul : (m * d + d * m) * wInt = m * d * wInt + d * m * wInt := add_mul (m * d) (d * m) wInt
        have hk2 := k.2
        omega
      let cell := rest / wInt; let bit := rest % wInt; let r := cell / m; let j := cell % m
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 ⟨j, Nat.mod_lt _ (by omega)⟩) x
        ⟨1 + r * wInt + bit, by
          have hr : r < d := div_div_lt_of_lt_mul3 hrest
          have hbit : bit < wInt := Nat.mod_lt _ hwInt_pos
          have h1 := mul_add_lt_mul_left hr hbit; dsimp only [wInt] at h1 ⊢; omega⟩
  have hfuIn_F : ∀ (i : Fin m) (c : Fin d),
      bitsToInt (fun bit : Fin wInt => fuIn ⟨(i.1 * d + c.1) * wInt + bit.1,
        lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) bit.2)
          (Nat.mul_le_mul_right wInt (Nat.le_add_right _ _))⟩) = F_int i c := by
    intro i c
    refine bitsToInt_congr rfl _ _ fun bit hb1 hb2 => ?_
    dsimp only [fuIn]
    have hlt : (i.1 * d + c.1) * wInt + bit < m * d * wInt :=
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) hb1
    rw [dif_pos hlt]
    have hdiv1 : ((i.1 * d + c.1) * wInt + bit) / wInt = i.1 * d + c.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt hb1, zero_add]
    have hmod1 : ((i.1 * d + c.1) * wInt + bit) % wInt = bit := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
    have hdiv2 : (i.1 * d + c.1) / d = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt c.2, zero_add]
    have hmod2 : (i.1 * d + c.1) % d = c.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
    have hsc : ∀ (i' : Fin m) (_ : i' = i) (o' : Fin pmStride),
        o'.1 = 1 + d * wInt + c.1 * wInt + bit →
        scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i') x o' =
        scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
          ⟨1 + d * wInt + c.1 * wInt + bit, by have := mul_add_lt_mul_left c.2 hb1; dsimp only [wInt] at this ⊢; omega⟩ := by
      rintro _ rfl o' ho'; congr 1; exact Fin.ext ho'
    exact hsc _ (Fin.ext (by change ((i.1 * d + c.1) * wInt + bit) / wInt / d = i.1; rw [hdiv1, hdiv2])) _
      (by change 1 + d * wInt + ((i.1 * d + c.1) * wInt + bit) / wInt % d * wInt +
            ((i.1 * d + c.1) * wInt + bit) % wInt = 1 + d * wInt + c.1 * wInt + bit
          rw [hdiv1, hmod1, hmod2])
  have hfuIn_U : ∀ (r : Fin d) (j : Fin m),
      bitsToInt (fun bit : Fin wInt => fuIn ⟨m * d * wInt + (r.1 * m + j.1) * wInt + bit.1, by
        have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) bit.2
        calc m * d * wInt + (r.1 * m + j.1) * wInt + bit.1
            = m * d * wInt + ((r.1 * m + j.1) * wInt + bit.1) := by ring
          _ < m * d * wInt + d * m * wInt := Nat.add_lt_add_left h1 _
          _ = (m * d + d * m) * wInt := by ring⟩) = U_int r j := by
    intro r j
    refine bitsToInt_congr rfl _ _ fun bit hb1 hb2 => ?_
    dsimp only [fuIn]
    rw [dif_neg (by omega)]
    have hsub : m * d * wInt + (r.1 * m + j.1) * wInt + bit - m * d * wInt = (r.1 * m + j.1) * wInt + bit := by omega
    have hdiv1 : ((r.1 * m + j.1) * wInt + bit) / wInt = r.1 * m + j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt hb1, zero_add]
    have hmod1 : ((r.1 * m + j.1) * wInt + bit) % wInt = bit := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
    have hdiv2 : (r.1 * m + j.1) / m = r.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt j.2, zero_add]
    have hmod2 : (r.1 * m + j.1) % m = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    have hsc : ∀ (j' : Fin m) (_ : j' = j) (o' : Fin pmStride),
        o'.1 = 1 + r.1 * wInt + bit →
        scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j') x o' =
        scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j) x
          ⟨1 + r.1 * wInt + bit, by have := mul_add_lt_mul_left r.2 hb1; dsimp only [wInt] at this ⊢; omega⟩ := by
      rintro _ rfl o' ho'; congr 1; exact Fin.ext ho'
    exact hsc _ (Fin.ext (by change (m * d * wInt + (r.1 * m + j.1) * wInt + bit - m * d * wInt) / wInt % m = j.1
                             rw [hsub, hdiv1, hmod2])) _
      (by change 1 + (m * d * wInt + (r.1 * m + j.1) * wInt + bit - m * d * wInt) / wInt / m * wInt +
            (m * d * wInt + (r.1 * m + j.1) * wInt + bit - m * d * wInt) % wInt = 1 + r.1 * wInt + bit
          rw [hsub, hdiv1, hmod1, hdiv2])
  have htNum_sc_eq : ∀ (i j : Fin m) (b : Fin wT),
      out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩ =
      scEval tNum x ⟨(i.1 * m + j.1) * wT + b.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2⟩ := by
    intro i j b
    have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
    rw [hout_sc _ _ (by dsimp only [wInt, wT] at hProd ⊢; omega), hstage_eq]
    exact hS.2.2.2.1 ⟨(i.1 * m + j.1) * wT + b.1, hProd⟩ _ (by dsimp only [wInt, wT]; omega)
  have htNum_bit : ∀ (i j : Fin m) (b : Fin wT),
      out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩ =
      (intMatMulCircuit m m d wInt).eval
        (fun k => fuIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (intMatMulCircuit_numInputs m m d wInt)⟩)
        ⟨(i.1 * m + j.1) * wT + b.1,
          Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2)
            (intMatMulCircuit_numOutputs m m d wInt).symm⟩ := by
    intro i j b
    refine (htNum_sc_eq i j b).trans ?_
    dsimp only [tNum, intMulSC, fAndU]
    rw [scEval_pipeDirect, scEval_of]
    refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
    rw [scEval_castOut, scEval_share]
    dsimp only [fuIn]
    by_cases hk : k < m * d * wInt
    · rw [dif_pos (by dsimp only [wInt] at hk ⊢; exact hk), dif_pos hk]
      dsimp only [fMat]
      rw [scEval_pipe, scEval_wire]
      have hc : k / wInt % d < d := Nat.mod_lt _ (by omega)
      have hi : k / wInt / d < m := div_div_lt_of_lt_mul3 hk
      have hbit : k % wInt < wInt := Nat.mod_lt _ hwInt_pos
      exact hall_get ⟨k / wInt / d, hi⟩ (1 + d * wInt + k / wInt % d * wInt + k % wInt)
        (by have := mul_add_lt_mul_left hc hbit; dsimp [pmStride]; omega)
    · rw [dif_neg (by dsimp only [wInt] at hk ⊢; exact hk), dif_neg hk]
      dsimp only [uMat]
      rw [scEval_pipe, scEval_wire]
      have hk_lt : k < (m * d + d * m) * wInt := Nat.lt_of_lt_of_eq hk1 (intMatMulCircuit_numInputs m m d wInt)
      have hrest : k - m * d * wInt < d * m * wInt := by rw [add_mul] at hk_lt; omega
      have hr : (k - m * d * wInt) / wInt / m < d := div_div_lt_of_lt_mul3 hrest
      have hj : (k - m * d * wInt) / wInt % m < m := Nat.mod_lt _ (by omega)
      have hbit : (k - m * d * wInt) % wInt < wInt := Nat.mod_lt _ hwInt_pos
      exact hall_get ⟨(k - m * d * wInt) / wInt % m, hj⟩
        (1 + (k - m * d * wInt) / wInt / m * wInt + (k - m * d * wInt) % wInt)
        (by have := mul_add_lt_mul_left hr hbit; dsimp [pmStride]; omega)
  have htNum_int : ∀ i j : Fin m,
      bitsToInt (fun b : Fin wT =>
        out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩) = (F_int * U_int) i j := by
    intro i j
    have hmm := intMatMulCircuit_eval m m d wInt F_int U_int fuIn (by dsimp [wInt]; omega) hfuIn_F hfuIn_U i j
    rw [← hmm]
    refine bitsToInt_congr rfl _ _ fun b hb1 hb2 => ?_
    exact htNum_bit i j ⟨b, hb1⟩
  have htNum_out : ∀ i j : Fin m,
      (bitsToInt (fun b : Fin wT =>
        out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩) : ℚ) =
        (Ddiag i : ℚ) * (Q j : ℚ) * contactArray P i j := by
    intro i j
    rw [htNum_int i j, Matrix.mul_apply]
    push_cast
    have hsum : (∑ k : Fin d, (F_int i k : ℚ) * (U_int k j : ℚ)) =
        (Q i : ℚ) * (Q j : ℚ) * ∑ k : Fin d, rawPivotRow (P i) k * pivotCol (P j) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hF : (F_int i k : ℚ) = (Q i : ℚ) * rawPivotRow (P i) k := (hpm i).2.2.2.2.2.1 k |>.1
      have hU : (U_int k j : ℚ) = (Q j : ℚ) * pivotCol (P j) k := (hpm j).2.2.2.2.1 k |>.1
      rw [hF, hU]; ring
    rw [hsum, hDdiag_rat i]
    cases hid : isIdMat (P i)
    · simp only [Bool.false_eq_true, ↓reduceIte, contactArray, pivotRow]
      have hP_ne_one : ratMatToEnd (P i) ≠ 1 := by
        intro h1; have := (isIdMat_eq_true_iff (P i)).mpr h1; rw [hid] at this; exact Bool.false_ne_true this
      have hden_ne : pivotDenom (P i) ≠ 0 :=
        (corankOne_trace_one_and_pivot ((hvalid.2 i).resolve_left hP_ne_one)).2.1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp [hden_ne]
    · simp only [↓reduceIte, contactArray, pivotRow, rawPivotRow, hid, zero_div, zero_mul,
        Finset.sum_const_zero, mul_zero]
  -- 4. T_den block
  have htDen_out : ∀ i j : Fin m,
      bitsToInt (fun b : Fin wT =>
        out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + (i.1 * m + j.1) * wT + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩) = Ddiag i * Q j := by
    intro i j
    let diagVec : Fin wInt → Bool := fun k =>
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 i) x
        ⟨1 + d * wInt + d * wInt + k.1, by have hk := k.2; dsimp only [wInt] at hk ⊢; omega⟩
    let qVec : Fin wInt → Bool := fun k =>
      scEval (clearDenomPerMatSC d m B hm0 hd0 hb0 j) x
        ⟨1 + d * wInt + d * wInt + wInt + k.1, by have hk := k.2; dsimp only [wInt] at hk ⊢; omega⟩
    let mulIn : Fin (2 * wInt) → Bool := fun k =>
      if h : k.1 < wInt then diagVec ⟨k.1, h⟩ else qVec ⟨k.1 - wInt, by omega⟩
    let mulOut : Fin (2 * wInt) → Bool := fun k =>
      (mulCircuit wInt).eval
        (fun u => mulIn ⟨u.1, Nat.lt_of_lt_of_eq u.2 (mulCircuit_numInputs wInt)⟩)
        ⟨k.1, Nat.lt_of_lt_of_eq k.2 (mulCircuit_numOutputs wInt).symm⟩
    have hmul_int : bitsToInt mulOut = Ddiag i * Q j := by
      have hm_ev := mulCircuit_correct_and_uniform.1 wInt mulIn (by dsimp [wInt]; omega)
      have hL : (fun k : Fin wInt => mulIn ⟨k.1, by omega⟩) = diagVec := by
        funext k; dsimp only [mulIn]; rw [dif_pos k.2]
      have hR : (fun k : Fin wInt => mulIn ⟨wInt + k.1, by omega⟩) = qVec := by
        funext k; dsimp only [mulIn]; rw [dif_neg (by omega)]; congr 1; ext; dsimp only; omega
      dsimp only at hm_ev
      rw [hL, hR, (hpm i).2.2.2.2.2.2.1, (hpm j).2.2.2.2.2.2.2] at hm_ev
      exact (bitsToInt_congr (mulCircuit_numOutputs wInt).symm mulOut _ (fun _ _ _ => rfl)).trans hm_ev
    have hmul_bnds := bitsToInt_bounds (by omega : 0 < 2 * wInt) mulOut
    have hpow_le : (2 ^ (2 * wInt - 1) : ℤ) ≤ (2 ^ (wT - 1) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [wT, wInt]; omega)
    have hext := bitsToInt_extendSign_eq (2 * wInt) wT (by omega) (by omega) mulOut
      (by omega) (by omega)
    rw [hmul_int] at hext
    rw [← hext]
    refine bitsToInt_congr rfl _ _ fun b hb1 hb2 => ?_
    have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) hb1
    rw [hout_sc _ _ (by dsimp only [wInt, wT] at hProd ⊢; omega), hstage_eq]
    refine (hS.2.2.2.2.1 ⟨(i.1 * m + j.1) * wT + b, hProd⟩ _ (by dsimp only [wInt, wT]; omega)).trans ?_
    dsimp only [tDen]
    rw [scEval_array]
    have hdiv1 : ((i.1 * m + j.1) * wT + b) / wT = i.1 * m + j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwT_pos, Nat.div_eq_of_lt hb1, zero_add]
    have hmod1 : ((i.1 * m + j.1) * wT + b) % wT = b := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
    have hdiv2 : (i.1 * m + j.1) / m = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m), Nat.div_eq_of_lt j.2, zero_add]
    have hmod2 : (i.1 * m + j.1) % m = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
    dsimp only [ext2SC, mulSC]
    rw [scEval_pipeDirect, scEval_of]
    refine boolCircuit_eval_congr rfl _ _ (fun u hu1 hu2 => ?_) _ _ (by dsimp only [wInt, wT] at hmod1 ⊢; exact hmod1)
    rw [scEval_pipe, scEval_of]
    dsimp only [mulOut]
    refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
    have hk_lt : k < 2 * wInt := Nat.lt_of_lt_of_eq hk1 (mulCircuit_numInputs wInt)
    by_cases hk : k < wInt
    · have hrhs : mulIn ⟨k, Nat.lt_of_lt_of_eq hk1 (mulCircuit_numInputs wInt)⟩ = diagVec ⟨k, hk⟩ := by
        dsimp only [mulIn]; rw [dif_pos hk]
      refine Eq.trans ?_ hrhs.symm
      have hg := hall_get i (1 + d * wInt + d * wInt + k) (by dsimp [pmStride]; omega)
      refine (congrArg allOut (Fin.ext ?_)).trans hg
      rw [dif_pos hk]
      change ((i.1 * m + j.1) * wT + b) / wT / m * pmStride + (1 + d * wInt + d * wInt + k) =
        i.1 * pmStride + (1 + d * wInt + d * wInt + k)
      rw [hdiv1, hdiv2]
    · have hrhs : mulIn ⟨k, Nat.lt_of_lt_of_eq hk1 (mulCircuit_numInputs wInt)⟩ = qVec ⟨k - wInt, by omega⟩ := by
        dsimp only [mulIn]; rw [dif_neg hk]
      refine Eq.trans ?_ hrhs.symm
      have hg := hall_get j (1 + d * wInt + d * wInt + wInt + (k - wInt)) (by dsimp [pmStride]; omega)
      refine (congrArg allOut (Fin.ext ?_)).trans hg
      rw [dif_neg hk]
      change ((i.1 * m + j.1) * wT + b) / wT % m * pmStride + (1 + d * wInt + d * wInt + wInt + (k - wInt)) =
        j.1 * pmStride + (1 + d * wInt + d * wInt + wInt + (k - wInt))
      rw [hdiv1, hmod2]
  -- 5. contactArc block
  have harc_out : ∀ i j : Fin m,
      out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + i.1 * m + j.1, by
        have hProd := mul_add_lt_mul_left i.2 j.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut ⊢; omega⟩ = contactArc P i j := by
    intro i j
    let tNumVec : Fin wT → Bool := fun b =>
      out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut hProd ⊢; omega⟩
    have hbit_eq : out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + i.1 * m + j.1, by
        have hProd := mul_add_lt_mul_left i.2 j.2
        have hOut := clearDenomStageCircuit_numOutputs d m B
        dsimp only [wInt, wT] at hOut ⊢; omega⟩ =
        !((isZeroCircuit wT).eval
          (fun k => tNumVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (isZeroCircuit_numInputs wT)⟩) ⟨0, by simp⟩) := by
      have hProd := mul_add_lt_mul_left i.2 j.2
      rw [hout_sc _ _ (by dsimp only [wInt, wT] at hProd ⊢; omega), hstage_eq]
      refine (hS.2.2.2.2.2 ⟨i.1 * m + j.1, hProd⟩ _ (by dsimp only [wInt, wT]; omega)).trans ?_
      dsimp only [contactArcSC, not1SC, isZeroSC]
      rw [scEval_castOut, scEval_array]
      simp only [Nat.div_one, Nat.mod_one]
      rw [scEval_pipeDirect, scEval_of, bitwiseNotCircuit_eval, scEval_pipe, scEval_of]
      congr 1
      refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
      have hk_lt : k < wT := Nat.lt_of_lt_of_eq hk1 (isZeroCircuit_numInputs wT)
      exact (htNum_sc_eq i j ⟨k, hk_lt⟩).symm
    rw [hbit_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true']
    have hiz_iff : (isZeroCircuit wT).eval
        (fun k => tNumVec ⟨k.1, Nat.lt_of_lt_of_eq k.2 (isZeroCircuit_numInputs wT)⟩) ⟨0, by simp⟩ = false ↔
        bitsToInt tNumVec ≠ 0 := by
      have h1 := isZeroCircuit_eval wT tNumVec
      have h2 := bitsToInt_eq_zero_iff hwT_pos tNumVec
      constructor
      · intro hf h0; exact Bool.false_ne_true (hf.symm.trans (h1.mpr (h2.mp h0)))
      · intro hne
        cases hb : (isZeroCircuit wT).eval _ ⟨0, by simp⟩
        · rfl
        · exact absurd (h2.mpr (h1.mp hb)) hne
    rw [hiz_iff]
    have hrat := htNum_out i j
    have hD_q : (Ddiag i : ℚ) ≠ 0 := by exact_mod_cast hDdiag_ne i
    have hQ_q : (Q j : ℚ) ≠ 0 := by exact_mod_cast (show Q j ≠ 0 by have := hQ_ge1 j; omega)
    have hne_iff : bitsToInt tNumVec ≠ 0 ↔ contactArray P i j ≠ 0 := by
      constructor
      · intro hne h0
        have hq0 : (bitsToInt tNumVec : ℚ) = 0 := by rw [hrat, h0, mul_zero]
        exact hne (by exact_mod_cast hq0)
      · intro hne h0
        have hq0 : (bitsToInt tNumVec : ℚ) = 0 := by exact_mod_cast h0
        rw [hrat] at hq0
        exact hne ((mul_eq_zero.mp hq0).resolve_left (mul_ne_zero hD_q hQ_q))
    rw [hne_iff]
    dsimp only [contactArc]
    cases hi : isIdMat (P i)
    · cases hj : isIdMat (P j)
      · simp
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, iff_false]
        simp [contactArray, pivotCol, hj]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false]
      simp [contactArray, pivotRow, rawPivotRow, hi]
  exact ⟨hQ_ge1, hDdiag_ne, hisId_out, huMat_out, hfMat_out, htNum_out, htDen_out, harc_out⟩

/-! ### Modular Size Bounds -/

private lemma clearDenomWithConstsCircuit_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).size ≤ p.eval (d + m + B) := by
  obtain ⟨pNeg, hpNeg⟩ := negTwosCircuit_size
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let qWFac : Polynomial ℕ := X + C 2
  let qNi : Polynomial ℕ := X ^ 3 * (C 2 * X + C 1)
  refine ⟨C 1 + X ^ 2 * (C 2 * X + C 20 + C 16 * qWFac + pNeg.comp qWFac) + qNi, ?_⟩
  intro d m B hm0 hd0 hb0 i
  let M := d + m + B
  change (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).size ≤
    (C 1 + X ^ 2 * (C 2 * X + C 20 + C 16 * qWFac + pNeg.comp qWFac) + qNi).eval M
  have hdd : d * d ≤ M ^ 2 := by
    calc d * d ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hwFacM : B + 2 ≤ qWFac.eval M := by dsimp [qWFac, X, C, M]; simp
  have hniM : cdNi d m B ≤ qNi.eval M := by
    dsimp [cdNi, qNi, X, C]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have h1 : m * d * d ≤ M ^ 3 := by
      calc m * d * d ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = M ^ 3 := by ring
    exact Nat.mul_le_mul h1 (by omega)
  dsimp only [clearDenomWithConstsCircuit]
  rw [shareParCircuit_size, shareParCircuit_size, constCircuit_size, wirePermCircuit_size]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (shareParArrayCircuit_size_le _ _ _ _ _ _
      (2 * M + 19 + 16 * qWFac.eval M + (pNeg.comp qWFac).eval M) fun rc => ?_) 1) _) ?_
  · rw [composeCircuit_size, shareParCircuit_size, composeCircuit_size, composeCircuit_size,
      shareParCircuit_size, wirePermCircuit_size, constCircuit_size, wirePermCircuit_size]
    have hn := le_trans (hpNeg (B + 2)) (nat_poly_eval_mono pNeg hwFacM)
    rw [← Polynomial.eval_comp] at hn
    have hmx := muxCircuit_size (B + 2)
    omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, X, C]
    have hmul : d * d * (2 * M + 19 + 16 * qWFac.eval M + (pNeg.comp qWFac).eval M + 1) ≤
        M ^ 2 * (2 * M + 20 + 16 * qWFac.eval M + (pNeg.comp qWFac).eval M) :=
      Nat.mul_le_mul hdd (by omega)
    omega

private lemma clearDenomDEntriesSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pWC, hpWC⟩ := clearDenomWithConstsCircuit_size
  obtain ⟨pIM, hpIM⟩ := iterMulCircuit_correct_and_uniform.2.2.1
  obtain ⟨pSub, hpSub⟩ := subTwosCircuit_size
  obtain ⟨pNeg, hpNeg⟩ := negTwosCircuit_size
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let qWFac : Polynomial ℕ := X + C 2
  let qWInt : Polynomial ℕ := X ^ 3 + X + C 5
  let qIMArg : Polynomial ℕ := X ^ 2 * qWFac + X ^ 2 + qWFac
  let qBase : Polynomial ℕ := pWC + pIM.comp qIMArg + qWInt
  refine ⟨qBase + X ^ 2 * (C 2 * qBase + pSub.comp qWInt + pNeg.comp qWInt + C 1), ?_⟩
  intro d m B hm0 hd0 hb0 i
  let M := d + m + B
  change (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.size ≤
    (qBase + X ^ 2 * (C 2 * qBase + pSub.comp qWInt + pNeg.comp qWInt + C 1)).eval M
  have hdd : d * d ≤ M ^ 2 := by
    calc d * d ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hwFacM : B + 2 ≤ qWFac.eval M := by dsimp [qWFac, X, C, M]; simp
  have hwIntM : cdWInt d B ≤ qWInt.eval M := by
    dsimp [cdWInt, qWInt, X, C]; simp
    have h1 : d * d * B ≤ M ^ 3 := by
      calc d * d * B ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = M ^ 3 := by ring
    omega
  have him_le : (iterMulCircuit (d * d) (B + 2)).size ≤ (pIM.comp qIMArg).eval M := by
    rw [Polynomial.eval_comp]
    refine le_trans (hpIM (d * d) (B + 2)) (nat_poly_eval_mono pIM ?_)
    dsimp [qIMArg, X, C]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have := Nat.mul_le_mul hdd hwFacM; omega
  have hsub_le : (subTwosCircuit (cdWInt d B)).size ≤ (pSub.comp qWInt).eval M := by
    rw [Polynomial.eval_comp]; exact le_trans (hpSub _) (nat_poly_eval_mono pSub hwIntM)
  have hneg_le : (negTwosCircuit (cdWInt d B)).size ≤ (pNeg.comp qWInt).eval M := by
    rw [Polynomial.eval_comp]; exact le_trans (hpNeg _) (nat_poly_eval_mono pNeg hwIntM)
  have hwc_le : (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).size ≤ pWC.eval M :=
    hpWC d m B hm0 hd0 hb0 i
  have hbase : (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).size +
      (iterMulCircuit (d * d) (B + 2)).size +
      (extendSignCircuit (max (d * d * (B + 2)) 2) (cdWInt d B)).size ≤ qBase.eval M := by
    rw [extendSignCircuit_size]
    dsimp [qBase]; simp only [Polynomial.eval_add]; omega
  dsimp only [clearDenomDEntriesSC]
  rw [scShare_size, scPipeDirect_size, scPipe_size]
  refine le_trans (Nat.add_le_add hbase
    (scArray_size_le _ _ _ _ (2 * qBase.eval M + (pSub.comp qWInt).eval M + (pNeg.comp qWInt).eval M) fun rc => ?_)) ?_
  · split_ifs
    · rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipe_size,
        scPipeDirect_size, scPipe_size]
      dsimp [scOf]; omega
    · rw [scPipeDirect_size, scPipeDirect_size, scPipe_size]
      dsimp [scOf]; omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, X, C]
    have hmul := Nat.mul_le_mul hdd (le_refl (2 * qBase.eval M + (pSub.comp qWInt).eval M + (pNeg.comp qWInt).eval M + 1))
    omega

private lemma clearDenomPivotSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pDE, hpDE⟩ := clearDenomDEntriesSC_size
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let qWInt : Polynomial ℕ := X ^ 3 + X + C 5
  let qIsId : Polynomial ℕ := X ^ 2 * (pDE + C 4 * (qWInt + C 1) + C 3) + C 4 * (X ^ 2 + C 1)
  let qPiv : Polynomial ℕ := X * (pDE + C 4 * (qWInt + C 1) + C 5) + (C 6 * X ^ 2 + C 10 * X)
  refine ⟨qIsId + qPiv + (qIsId + C 2 + qPiv + C 6 * X), ?_⟩
  intro d m B hm0 hd0 hb0 i
  let M := d + m + B
  change (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.size ≤
    (qIsId + qPiv + (qIsId + C 2 + qPiv + C 6 * X)).eval M
  have hdd : d * d ≤ M ^ 2 := by
    calc d * d ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hwIntM : cdWInt d B ≤ qWInt.eval M := by
    dsimp [cdWInt, qWInt, X, C]; simp
    have h1 : d * d * B ≤ M ^ 3 := by
      calc d * d * B ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = M ^ 3 := by ring
    omega
  have hde : (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.size ≤ pDE.eval M := hpDE d m B hm0 hd0 hb0 i
  have hiz : (isZeroCircuit (cdWInt d B)).size ≤ 4 * (qWInt.eval M + 1) + 2 := by
    have := isZeroCircuit_size (cdWInt d B); omega
  have hbt : (balancedBoolTreeCircuit (d * d) false).size ≤ 4 * (M ^ 2 + 1) := by
    have := balancedBoolTreeCircuit_size (d * d) false; omega
  have hpr : (priorityFirstCircuit d).size ≤ 6 * M ^ 2 + 10 * M := by
    have := priorityFirstCircuit_size d
    have h1 : 6 * d * d ≤ 6 * M ^ 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left 6 hdd
    omega
  have hmk : (maskCircuit d).size ≤ 6 * M := by
    have := maskCircuit_size d; omega
  have hisId_le : ∀ (f : Fin (d * d) → Fin (cdWInt d B) → Fin (cdWInt d B + d * d * cdWInt d B)),
      (scPipeDirect (scCastOut (mul_one (d * d))
        (scArray (cdNi d m B) 1 (d * d) fun rc => scPipe (clearDenomDEntriesSC d m B hm0 hd0 hb0 i)
          (scOf (isZeroCircuit (cdWInt d B)) (isZeroCircuit_numInputs _) (isZeroCircuit_numOutputs _)) (f rc)))
        (scOf (balancedBoolTreeCircuit (d * d) false) (balancedBoolTreeCircuit_numInputs _ _)
          (balancedBoolTreeCircuit_numOutputs _ _))).c.size ≤ qIsId.eval M := by
    intro f
    rw [scPipeDirect_size, scCastOut_size]
    refine le_trans (Nat.add_le_add (le_trans (scArray_size_le _ _ _ _ (pDE.eval M + 4 * (qWInt.eval M + 1) + 2) fun rc => by
      rw [scPipe_size]; dsimp [scOf]; omega) (Nat.mul_le_mul hdd le_rfl)) hbt) ?_
    dsimp only [qIsId, X, C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Nat.add_assoc, Nat.reduceAdd]
    omega
  have hpiv_le : ∀ (f : Fin d → Fin (cdWInt d B) → Fin (cdWInt d B + d * d * cdWInt d B)),
      (scPipeDirect (scCastOut (mul_one d)
        (scArray (cdNi d m B) 1 d fun p => scPipeDirect
          (scPipe (clearDenomDEntriesSC d m B hm0 hd0 hb0 i)
            (scOf (isZeroCircuit (cdWInt d B)) (isZeroCircuit_numInputs _) (isZeroCircuit_numOutputs _)) (f p))
          (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))))
        (scOf (priorityFirstCircuit d) (priorityFirstCircuit_numInputs d) (priorityFirstCircuit_numOutputs d))).c.size ≤
        qPiv.eval M := by
    intro f
    rw [scPipeDirect_size, scCastOut_size]
    refine le_trans (Nat.add_le_add (le_trans (scArray_size_le _ _ _ _ (pDE.eval M + 4 * (qWInt.eval M + 1) + 4) fun p => by
      rw [scPipeDirect_size, scPipe_size]; dsimp [scOf]; rw [bitwiseNotCircuit_size]; omega)
      (Nat.mul_le_mul (by omega : d ≤ M) le_rfl)) hpr) ?_
    dsimp only [qPiv, X, C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Nat.add_assoc, Nat.reduceAdd]
    omega
  dsimp only [clearDenomPivotSC]
  rw [scShare_size, scShare_size]
  refine le_trans (Nat.add_le_add (hisId_le _) (Nat.add_le_add (hpiv_le _)
    (show _ ≤ qIsId.eval M + 2 + qPiv.eval M + 6 * M by
      rw [scPipeDirect_size, scShare_size, scPipeDirect_size]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hisId_le _)
        (by dsimp [scOf]; rw [bitwiseNotCircuit_size])) (hpiv_le _)) hmk))) ?_
  dsimp only [X, C]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

set_option maxHeartbeats 800000 in
private lemma clearDenomPerMatSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomPerMatSC d m B hm0 hd0 hb0 i).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pDE, hpDE⟩ := clearDenomDEntriesSC_size
  obtain ⟨pPV, hpPV⟩ := clearDenomPivotSC_size
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let qWInt : Polynomial ℕ := X ^ 3 + X + C 5
  let qSel : Polynomial ℕ := X * (C 7 * qWInt + C 3) + qWInt * (C 4 * (X + C 1) + C 1)
  let qOne : Polynomial ℕ := (pPV + X) + X * (pDE + qWInt + C 1) + qSel
  refine ⟨(pPV + C 1) + X * (qOne + C 1) + X * (qOne + C 1) +
    ((pPV + C 1) + qWInt + qOne + C 12 * qWInt + C 12) + (pDE + qWInt), ?_⟩
  intro d m B hm0 hd0 hb0 i
  let M := d + m + B
  change (clearDenomPerMatSC d m B hm0 hd0 hb0 i).c.size ≤
    ((pPV + C 1) + X * (qOne + C 1) + X * (qOne + C 1) +
      ((pPV + C 1) + qWInt + qOne + C 12 * qWInt + C 12) + (pDE + qWInt)).eval M
  have hdM : d ≤ M := by omega
  have hwIntM : cdWInt d B ≤ qWInt.eval M := by
    dsimp [cdWInt, qWInt, X, C]; simp
    have h1 : d * d * B ≤ M ^ 3 := by
      calc d * d * B ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = M ^ 3 := by ring
    omega
  have hde : (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.size ≤ pDE.eval M := hpDE d m B hm0 hd0 hb0 i
  have hpv : (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.size ≤ pPV.eval M := hpPV d m B hm0 hd0 hb0 i
  have hsel : (selectOneHotCircuit d (cdWInt d B)).size ≤ qSel.eval M := by
    have hs := selectOneHotCircuit_size d (cdWInt d B)
    dsimp only [qSel, X, C]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 : d * (7 * cdWInt d B + 3) ≤ M * (7 * qWInt.eval M + 3) := Nat.mul_le_mul hdM (by omega)
    have h2 : cdWInt d B * (4 * (d + 1) + 1) ≤ qWInt.eval M * (4 * (M + 1) + 1) := Nat.mul_le_mul hwIntM (by omega)
    omega
  have hmx : (muxCircuit (cdWInt d B)).size ≤ 12 * qWInt.eval M + 12 := by
    have := muxCircuit_size (cdWInt d B); omega
  have hselBlock : ∀ (w : Fin d → Fin (1 + (d + d)))
      (f : Fin d → SC (cdNi d m B) (cdWInt d B)),
      (∀ p, (f p).c.size ≤ pDE.eval M + qWInt.eval M) →
      (scPipeDirect (scShare (scPipe (clearDenomPivotSC d m B hm0 hd0 hb0 i) (scWire d d id) w)
          (scArray (cdNi d m B) (cdWInt d B) d f))
        (scOf (selectOneHotCircuit d (cdWInt d B))
          (selectOneHotCircuit_numInputs d (cdWInt d B))
          (selectOneHotCircuit_numOutputs d (cdWInt d B)))).c.size ≤ qOne.eval M := by
    intro w f hf
    rw [scPipeDirect_size, scShare_size, scPipe_size, scWire_size]
    have hc : (scArray (cdNi d m B) (cdWInt d B) d f).c.size ≤ M * (pDE.eval M + qWInt.eval M + 1) :=
      le_trans (scArray_size_le _ _ _ _ _ hf) (Nat.mul_le_mul hdM le_rfl)
    dsimp only [qOne, scOf, X, C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hselArr : ∀ (w : Fin d → Fin (1 + (d + d)))
      (g : Fin d → Fin d → SC (cdNi d m B) (cdWInt d B)),
      (∀ r p, (g r p).c.size ≤ pDE.eval M + qWInt.eval M) →
      (scArray (cdNi d m B) (cdWInt d B) d fun r =>
        scPipeDirect (scShare (scPipe (clearDenomPivotSC d m B hm0 hd0 hb0 i) (scWire d d id) w)
            (scArray (cdNi d m B) (cdWInt d B) d (g r)))
          (scOf (selectOneHotCircuit d (cdWInt d B))
            (selectOneHotCircuit_numInputs d (cdWInt d B))
            (selectOneHotCircuit_numOutputs d (cdWInt d B)))).c.size ≤ M * (qOne.eval M + 1) := fun w g hg =>
    le_trans (scArray_size_le _ _ _ _ (qOne.eval M) fun r => hselBlock w (g r) (hg r)) (Nat.mul_le_mul hdM le_rfl)
  dsimp only [clearDenomPerMatSC]
  rw [scCastOut_size, scShare_size, scShare_size, scShare_size, scShare_size]
  refine le_trans (Nat.add_le_add
    (show _ ≤ pPV.eval M + 1 by rw [scPipe_size, scWire_size]; exact Nat.add_le_add hpv le_rfl)
    (Nat.add_le_add
      (hselArr _ _ fun r p => by rw [scPipe_size, scWire_size]; omega)
      (Nat.add_le_add
        (hselArr _ _ fun c p => by rw [scPipe_size, scWire_size]; omega)
        (Nat.add_le_add
          (show _ ≤ pPV.eval M + 1 + (qWInt.eval M + qOne.eval M) + (12 * qWInt.eval M + 12) by
            rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scWire_size, scShare_size, scConst_size]
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpv le_rfl)
              (Nat.add_le_add hwIntM (hselBlock _ _ fun p => by rw [scPipe_size, scWire_size]; omega))) hmx)
          (show _ ≤ pDE.eval M + qWInt.eval M by rw [scPipe_size, scWire_size]; omega))))) ?_
  dsimp only [X, C]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma clearDenomStageCircuit_size :
    ∃ p : Polynomial ℕ, ∀ d m B, (clearDenomStageCircuit d m B).size ≤ p.eval (d + m + B) := by
  obtain ⟨pPM, hpPM⟩ := clearDenomPerMatSC_size
  obtain ⟨pMM, hpMM⟩ := intMatMulCircuit_size
  obtain ⟨pMul, hpMul⟩ := mulCircuit_correct_and_uniform.2.2.1
  let X : Polynomial ℕ := Polynomial.X
  let C : ℕ → Polynomial ℕ := Polynomial.C
  let qWInt : Polynomial ℕ := X ^ 3 + X + C 5
  let qWT : Polynomial ℕ := C 2 * qWInt + X + C 3
  let qAll : Polynomial ℕ := X * (pPM + C 1)
  let qU : Polynomial ℕ := qAll + X ^ 2 * qWInt
  let qF : Polynomial ℕ := qAll + X ^ 2 * qWInt
  let qTNum : Polynomial ℕ := qF + qU + pMM.comp (C 3 * X + qWInt)
  let qTDen : Polynomial ℕ := X ^ 2 * (qAll + pMul.comp qWInt + qWT + C 1)
  let qArc : Polynomial ℕ := X ^ 2 * (qTNum + C 4 * (qWT + C 1) + C 5)
  let qDeg : Polynomial ℕ := X + X ^ 2 * qWInt + X ^ 2 * qWInt + X ^ 2 * qWT + X ^ 2 * qWT + X ^ 2
  refine ⟨(qAll + X) + qU + qF + qTNum + qTDen + qArc + qDeg, fun d m B => ?_⟩
  let M := d + m + B
  change (clearDenomStageCircuit d m B).size ≤
    ((qAll + X) + qU + qF + qTNum + qTDen + qArc + qDeg).eval M
  have hmM : m ≤ M := by omega
  have hdm : d * m ≤ M ^ 2 := by
    calc d * m ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hmd : m * d ≤ M ^ 2 := by
    calc m * d ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hmm : m * m ≤ M ^ 2 := by
    calc m * m ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
      _ = M ^ 2 := by ring
  have hwIntM : d * d * B + B + 5 ≤ qWInt.eval M := by
    dsimp [qWInt, X, C]; simp
    have h1 : d * d * B ≤ M ^ 3 := by
      calc d * d * B ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = M ^ 3 := by ring
    omega
  have hwTM : 2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2 ≤ qWT.eval M := by
    dsimp [qWT, X, C]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hlog : Nat.log 2 (d + 1) ≤ d + 1 := Nat.log_le_self 2 (d + 1)
    omega
  have hdmW : d * m * (d * d * B + B + 5) ≤ M ^ 2 * qWInt.eval M := Nat.mul_le_mul hdm hwIntM
  have hmdW : m * d * (d * d * B + B + 5) ≤ M ^ 2 * qWInt.eval M := Nat.mul_le_mul hmd hwIntM
  have hmmWT : m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) ≤ M ^ 2 * qWT.eval M :=
    Nat.mul_le_mul hmm hwTM
  by_cases hdeg : m = 0 ∨ d = 0 ∨ B = 0
  · dsimp only [clearDenomStageCircuit, clearDenomStageSC]
    rw [dif_pos hdeg, scConst_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, qDeg, X]
    omega
  · have hm0 : m ≠ 0 := fun h => hdeg (Or.inl h)
    have hd0 : d ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
    have hb0 : B ≠ 0 := fun h => hdeg (Or.inr (Or.inr h))
    dsimp only [clearDenomStageCircuit, clearDenomStageSC]
    rw [dif_neg hdeg, scCastOut_size, scShare_size, scShare_size, scShare_size, scShare_size, scShare_size]
    have hall : (scArray (m * d * d * (2 * B + 1))
        (1 + d * (d * d * B + B + 5) + d * (d * d * B + B + 5) + (d * d * B + B + 5) + (d * d * B + B + 5)) m
        (clearDenomPerMatSC d m B hm0 hd0 hb0)).c.size ≤ qAll.eval M := by
      dsimp only [qAll, X, C]; simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact le_trans (scArray_size_le _ _ _ _ (pPM.eval M) (hpPM d m B hm0 hd0 hb0)) (Nat.mul_le_mul hmM le_rfl)
    have hmm_le : (intMatMulCircuit m m d (d * d * B + B + 5)).size ≤ (pMM.comp (C 3 * X + qWInt)).eval M := by
      rw [Polynomial.eval_comp]
      refine le_trans (hpMM m m d (d * d * B + B + 5)) (nat_poly_eval_mono pMM ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, X, C]; omega
    have hmul_le : (mulCircuit (d * d * B + B + 5)).size ≤ (pMul.comp qWInt).eval M := by
      rw [Polynomial.eval_comp]; exact le_trans (hpMul _) (nat_poly_eval_mono pMul hwIntM)
    refine le_trans (Nat.add_le_add
      (show _ ≤ qAll.eval M + M by rw [scPipe_size, scWire_size]; exact Nat.add_le_add hall hmM)
      (Nat.add_le_add
        (show _ ≤ qU.eval M by
          rw [scPipe_size, scWire_size]
          dsimp only [qU, X]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
          omega)
        (Nat.add_le_add
          (show _ ≤ qF.eval M by
            rw [scPipe_size, scWire_size]
            dsimp only [qF, X]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
            omega)
          (Nat.add_le_add
            (show _ ≤ qTNum.eval M by
              rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scWire_size, scPipe_size, scWire_size]
              dsimp only [qTNum, qF, qU, X, C, scOf] at hmm_le ⊢
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
              omega)
            (Nat.add_le_add
              (show _ ≤ qTDen.eval M by
                dsimp only [qTDen, X, C]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
                refine le_trans (scArray_size_le _ _ _ _ (qAll.eval M + (pMul.comp qWInt).eval M + qWT.eval M) fun ij => ?_)
                  (Nat.mul_le_mul hmm le_rfl)
                rw [scPipeDirect_size, scPipe_size]; dsimp [scOf]; rw [extendSignCircuit_size]; omega)
              (show _ ≤ qArc.eval M by
                rw [scCastOut_size]
                dsimp only [qArc, X, C]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
                refine le_trans (scArray_size_le _ _ _ _ (qTNum.eval M + 4 * (qWT.eval M + 1) + 4) fun ij => ?_)
                  (Nat.mul_le_mul hmm le_rfl)
                rw [scPipeDirect_size, scPipe_size, scPipeDirect_size, scCastOut_size, scShare_size,
                  scPipe_size, scWire_size, scPipe_size, scWire_size]
                dsimp [scOf]
                have hiz := isZeroCircuit_size (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2)
                rw [bitwiseNotCircuit_size]
                dsimp only [qTNum, qF, qU, X, C] at hmm_le ⊢
                simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
                omega)))))) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, X]; omega

/-! ### Modular Depth Bounds -/

private lemma log2_le_mul_of_le_pow (n X k : ℕ) (hX : 2 ≤ X) (hn : n ≤ X ^ k) :
    Nat.log 2 n ≤ 2 * k * Nat.log 2 X := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlogX : 1 ≤ Nat.log 2 X := Nat.log_pos (by decide) hX
    by_cases hk0 : k = 0
    · subst hk0; simp only [pow_zero] at hn
      have hn1 : n = 1 := by omega
      subst hn1; simp
    · have hX_lt : X < 2 ^ (2 * Nat.log 2 X) :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) X)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hpow_lt : n < 2 ^ (2 * k * Nat.log 2 X) := by
        calc n ≤ X ^ k := hn
          _ < (2 ^ (2 * Nat.log 2 X)) ^ k := Nat.pow_lt_pow_left hX_lt hk0
          _ = 2 ^ (2 * k * Nat.log 2 X) := by rw [← pow_mul]; ring_nf
      have hlt := Nat.log_lt_of_lt_pow hn0 hpow_lt
      omega

private lemma cd_log_bounds (d m B : ℕ) (hd0 : d ≠ 0) (hm0 : m ≠ 0) (hb0 : B ≠ 0) :
    let X := d * m * B + d + m + B + 2
    let L := Nat.log 2 X
    let wInt := cdWInt d B
    let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
    1 ≤ L ∧ L ≤ L ^ 2 ∧
    Nat.log 2 (B + 2 + 2) ≤ 2 * L ∧
    Nat.log 2 (d + 1) ≤ 2 * L ∧
    Nat.log 2 (d * d + 2) ≤ 4 * L ∧
    Nat.log 2 (d * d * (B + 2) + 2) ≤ 8 * L ∧
    Nat.log 2 (wInt + 2) ≤ 8 * L ∧
    Nat.log 2 (d + wInt + 2) ≤ 8 * L ∧
    Nat.log 2 (wT + 1) ≤ 8 * L := by
  intro X L wInt wT
  have hX2 : 2 ≤ X := by dsimp [X]; omega
  have hX6 : 6 ≤ X := by
    have : 1 ≤ d * m * B := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hm0)) (Nat.pos_of_ne_zero hb0)
    dsimp [X]; omega
  have hL1 : 1 ≤ L := Nat.log_pos (by decide) hX2
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hdX : d ≤ X := by dsimp [X]; omega
  have hBX : B ≤ X := by dsimp [X]; omega
  have hX_le_X3 : X ≤ X ^ 3 := by
    have h1 : 1 ≤ X * X := by nlinarith
    calc X = X * 1 := by ring
      _ ≤ X * (X * X) := Nat.mul_le_mul_left X h1
      _ = X ^ 3 := by ring
  have hX3_ge : 216 ≤ X ^ 3 := by
    calc 216 = 6 ^ 3 := by decide
      _ ≤ X ^ 3 := Nat.pow_le_pow_left hX6 3
  have hX4 : 6 * X ^ 3 ≤ X ^ 4 := by
    calc 6 * X ^ 3 ≤ X * X ^ 3 := Nat.mul_le_mul_right _ hX6
      _ = X ^ 4 := by ring
  have hddB : d * d * B ≤ X ^ 3 := by
    calc d * d * B ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hdX hdX) hBX
      _ = X ^ 3 := by ring
  have hlog_B4 : Nat.log 2 (B + 2 + 2) ≤ 2 * L := by
    simpa using log2_le_mul_of_le_pow (B + 4) X 1 hX2 (by simp [X]; omega)
  have hlog_d1 : Nat.log 2 (d + 1) ≤ 2 * L := by
    simpa using log2_le_mul_of_le_pow (d + 1) X 1 hX2 (by simp [X]; omega)
  have hlog_dd2 : Nat.log 2 (d * d + 2) ≤ 4 * L := by
    have hd2 : d + 2 ≤ X := by dsimp [X]; omega
    simpa using log2_le_mul_of_le_pow (d * d + 2) X 2 hX2 (by nlinarith)
  have hlog_ddb : Nat.log 2 (d * d * (B + 2) + 2) ≤ 8 * L := by
    have hB2 : B + 2 ≤ X := by dsimp [X]; omega
    have h1 : d * d * (B + 2) ≤ X ^ 3 := by
      calc d * d * (B + 2) ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hdX hdX) hB2
        _ = X ^ 3 := by ring
    simpa using log2_le_mul_of_le_pow (d * d * (B + 2) + 2) X 4 hX2 (by omega)
  have hlog_wInt2 : Nat.log 2 (wInt + 2) ≤ 8 * L := by
    have h1 : wInt + 2 ≤ X ^ 4 := by dsimp [wInt, cdWInt]; omega
    simpa using log2_le_mul_of_le_pow (wInt + 2) X 4 hX2 h1
  have hlog_dwInt : Nat.log 2 (d + wInt + 2) ≤ 8 * L := by
    have h1 : d + wInt + 2 ≤ X ^ 4 := by dsimp [wInt, cdWInt]; omega
    simpa using log2_le_mul_of_le_pow (d + wInt + 2) X 4 hX2 h1
  have hlog_wT1 : Nat.log 2 (wT + 1) ≤ 8 * L := by
    have hlog_le : Nat.log 2 (d + 1) ≤ d + 1 := Nat.log_le_self 2 (d + 1)
    have h1 : wT + 1 ≤ X ^ 4 := by dsimp [wT, wInt, cdWInt]; omega
    simpa using log2_le_mul_of_le_pow (wT + 1) X 4 hX2 h1
  exact ⟨hL1, hLsq, hlog_B4, hlog_d1, hlog_dd2, hlog_ddb, hlog_wInt2, hlog_dwInt, hlog_wT1⟩

private lemma clearDenomWithConstsCircuit_circuitDepth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).circuitDepth ≤
        c * Nat.log 2 (d * m * B + d + m + B + 2) := by
  obtain ⟨cNeg, hcNeg⟩ := negTwosCircuit_circuitDepth
  refine ⟨2 * cNeg + 16, fun d m B hm0 hd0 hb0 i => ?_⟩
  obtain ⟨hL1, _, hlog_B4, _⟩ := cd_log_bounds d m B hd0 hm0 hb0
  let L := Nat.log 2 (d * m * B + d + m + B + 2)
  change (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).circuitDepth ≤ (2 * cNeg + 16) * L
  dsimp only [clearDenomWithConstsCircuit]
  refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ (by rw [wirePermCircuit_circuitDepth]; exact Nat.zero_le _))
  refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le (by rw [constCircuit_circuitDepth]; exact Nat.zero_le _) ?_)
  refine shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ ((2 * cNeg + 16) * L) fun rc => ?_
  have hmx : (muxCircuit (B + 2)).circuitDepth ≤ 6 := muxCircuit_circuitDepth (B + 2)
  have hneg_b := hcNeg (B + 2)
  have hn_le : cNeg * Nat.log 2 (B + 2 + 2) ≤ 2 * cNeg * L := by
    have := Nat.mul_le_mul_left cNeg hlog_B4; linarith
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right ?_ 1) hmx) (by nlinarith : (2 * cNeg * L + 2) + 1 + 6 ≤ (2 * cNeg + 16) * L)
  refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (show _ ≤ 1 from ?_) 1) (le_trans hneg_b hn_le)) (by omega)
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (show _ ≤ 0 from
      le_trans (shareParCircuit_circuitDepth _ _ _)
        (by rw [wirePermCircuit_circuitDepth, constCircuit_circuitDepth]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)) 1) 0) (by omega)
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (show _ ≤ 0 from
      le_trans (shareParCircuit_circuitDepth _ _ _)
        (by rw [wirePermCircuit_circuitDepth, constCircuit_circuitDepth]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)) 1) 0) (by omega)

set_option maxHeartbeats 800000 in
private lemma clearDenomDEntriesSC_circuitDepth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤
        c * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := by
  obtain ⟨cWC, hcWC⟩ := clearDenomWithConstsCircuit_circuitDepth
  obtain ⟨cIM, hcIM⟩ := iterMulCircuit_correct_and_uniform.2.2.2
  obtain ⟨cSub, hcSub⟩ := subTwosCircuit_circuitDepth
  obtain ⟨cNeg, hcNeg⟩ := negTwosCircuit_circuitDepth
  refine ⟨cWC + 32 * cIM + 8 * cSub + 8 * cNeg + 10, fun d m B hm0 hd0 hb0 i => ?_⟩
  obtain ⟨hL1, hLsq, _, _, hlog_dd2, hlog_ddb, hlog_wInt2, _⟩ := cd_log_bounds d m B hd0 hm0 hb0
  let L := Nat.log 2 (d * m * B + d + m + B + 2)
  change (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤
    (cWC + 32 * cIM + 8 * cSub + 8 * cNeg + 10) * L ^ 2
  have hwc : (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i).circuitDepth ≤ cWC * L :=
    hcWC d m B hm0 hd0 hb0 i
  have him_le : (iterMulCircuit (d * d) (B + 2)).circuitDepth ≤ 32 * cIM * L ^ 2 := by
    have h1 := hcIM (d * d) (B + 2)
    have h2 : Nat.log 2 (d * d + 2) * Nat.log 2 (d * d * (B + 2) + 2) ≤ (4 * L) * (8 * L) :=
      Nat.mul_le_mul hlog_dd2 hlog_ddb
    have h3 := Nat.mul_le_mul_left cIM h2
    nlinarith
  have hsub_le : (subTwosCircuit (cdWInt d B)).circuitDepth ≤ 8 * cSub * L := by
    have h1 := hcSub (cdWInt d B); have h2 := Nat.mul_le_mul_left cSub hlog_wInt2; nlinarith
  have hneg_le : (negTwosCircuit (cdWInt d B)).circuitDepth ≤ 8 * cNeg * L := by
    have h1 := hcNeg (cdWInt d B); have h2 := Nat.mul_le_mul_left cNeg hlog_wInt2; nlinarith
  have hqP_dp : ∀ (w : Fin (d * d * (B + 2)) → Fin (1 + d * d * (B + 2) + cdNi d m B)),
      (scPipeDirect (scPipe (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
          (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
          (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
        (scOf (iterMulCircuit (d * d) (B + 2)) (iterMulCircuit_numInputs (d * d) (B + 2))
          (iterMulCircuit_numOutputs (d * d) (B + 2))) w)
        (scOf (extendSignCircuit (max (d * d * (B + 2)) 2) (cdWInt d B))
          (extendSignCircuit_numInputs _ _) (extendSignCircuit_numOutputs _ _))).c.circuitDepth ≤
        cWC * L + 32 * cIM * L ^ 2 + 2 := by
    intro w
    refine le_trans (scPipeDirect_depth _ _) ?_
    have h1 := scPipe_depth
      (scOf (clearDenomWithConstsCircuit d m B hm0 hd0 hb0 i)
        (clearDenomWithConstsCircuit_numInputs d m B hm0 hd0 hb0 i)
        (clearDenomWithConstsCircuit_numOutputs d m B hm0 hd0 hb0 i))
      (scOf (iterMulCircuit (d * d) (B + 2))
        (iterMulCircuit_numInputs (d * d) (B + 2))
        (iterMulCircuit_numOutputs (d * d) (B + 2))) w
    dsimp [scOf] at h1 ⊢
    rw [extendSignCircuit_circuitDepth]; omega
  dsimp only [clearDenomDEntriesSC]
  refine le_trans (scShare_depth _ _) (max_le ?_ ?_)
  · refine le_trans (hqP_dp _) ?_; nlinarith
  · refine scArray_depth_le _ _ _ _ ((cWC + 32 * cIM + 8 * cSub + 8 * cNeg + 10) * L ^ 2) fun rc => ?_
    split_ifs
    · refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right
        (le_trans (scShare_depth _ _) (max_le (hqP_dp _) (hqP_dp _))) 1) hsub_le) ?_
      nlinarith
    · refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right (hqP_dp _) 1) hneg_le) ?_
      nlinarith

private lemma clearDenomPivotSC_circuitDepth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤
        c * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := by
  obtain ⟨cDE, hcDE⟩ := clearDenomDEntriesSC_circuitDepth
  refine ⟨cDE + 32, fun d m B hm0 hd0 hb0 i => ?_⟩
  obtain ⟨hL1, hLsq, _, hlog_d1, hlog_dd2, _, hlog_wInt2, _⟩ := cd_log_bounds d m B hd0 hm0 hb0
  let L := Nat.log 2 (d * m * B + d + m + B + 2)
  change (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤ (cDE + 32) * L ^ 2
  have hde : (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤ cDE * L ^ 2 :=
    hcDE d m B hm0 hd0 hb0 i
  have hiz : (isZeroCircuit (cdWInt d B)).circuitDepth ≤ 8 * L + 4 := by
    have h1 := isZeroCircuit_circuitDepth (cdWInt d B)
    have h2 : Nat.log 2 (cdWInt d B + 1) ≤ Nat.log 2 (cdWInt d B + 2) := Nat.log_mono_right (by omega)
    omega
  have hbt : (balancedBoolTreeCircuit (d * d) false).circuitDepth ≤ 4 * L + 2 := by
    have h1 := balancedBoolTreeCircuit_circuitDepth (d * d) false
    have h2 : Nat.log 2 (d * d + 1) ≤ Nat.log 2 (d * d + 2) := Nat.log_mono_right (by omega)
    omega
  have hnot : (bitwiseNotCircuit 1).circuitDepth ≤ 1 := bitwiseNotCircuit_circuitDepth 1
  have hpr : (priorityFirstCircuit d).circuitDepth ≤ 2 * L + 7 := by
    have := priorityFirstCircuit_circuitDepth d; omega
  have hmk : (maskCircuit d).circuitDepth ≤ 2 := maskCircuit_circuitDepth d
  have hisId_dp : ∀ (f : Fin (d * d) → Fin (cdWInt d B) → Fin (cdWInt d B + d * d * cdWInt d B)),
      (scPipeDirect (scCastOut (mul_one (d * d))
        (scArray (cdNi d m B) 1 (d * d) fun rc => scPipe (clearDenomDEntriesSC d m B hm0 hd0 hb0 i)
          (scOf (isZeroCircuit (cdWInt d B)) (isZeroCircuit_numInputs _) (isZeroCircuit_numOutputs _)) (f rc)))
        (scOf (balancedBoolTreeCircuit (d * d) false) (balancedBoolTreeCircuit_numInputs _ _)
          (balancedBoolTreeCircuit_numOutputs _ _))).c.circuitDepth ≤
        cDE * L ^ 2 + 12 * L + 8 := by
    intro f
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      (scArray_depth_le _ _ _ _ (cDE * L ^ 2 + 8 * L + 5) fun rc =>
        le_trans (scPipe_depth _ _ _) (by dsimp [scOf]; omega)) 1) hbt) (by omega)
  have hpiv_dp : ∀ (f : Fin d → Fin (cdWInt d B) → Fin (cdWInt d B + d * d * cdWInt d B)),
      (scPipeDirect (scCastOut (mul_one d)
        (scArray (cdNi d m B) 1 d fun p => scPipeDirect
          (scPipe (clearDenomDEntriesSC d m B hm0 hd0 hb0 i)
            (scOf (isZeroCircuit (cdWInt d B)) (isZeroCircuit_numInputs _) (isZeroCircuit_numOutputs _)) (f p))
          (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))))
        (scOf (priorityFirstCircuit d) (priorityFirstCircuit_numInputs d) (priorityFirstCircuit_numOutputs d))).c.circuitDepth ≤
        cDE * L ^ 2 + 10 * L + 15 := by
    intro f
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      (scArray_depth_le _ _ _ _ (cDE * L ^ 2 + 8 * L + 7) fun p =>
        le_trans (scPipeDirect_depth _ _)
          (le_trans (Nat.add_le_add (Nat.add_le_add_right
            (le_trans (scPipe_depth _ _ _) (by dsimp only [scOf]; exact Nat.add_le_add (Nat.add_le_add_right hde 1) hiz)) 1) hnot) (by omega))) 1)
      hpr) (by omega)
  dsimp only [clearDenomPivotSC]
  refine le_trans (scShare_depth _ _) (max_le ?_ (le_trans (scShare_depth _ _) (max_le ?_ ?_)))
  · refine le_trans (hisId_dp _) ?_; nlinarith
  · refine le_trans (hpiv_dp _) ?_; nlinarith
  · refine le_trans (scPipeDirect_depth _ _) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le
        (le_trans (scPipeDirect_depth _ _) (le_trans (Nat.add_le_add (Nat.add_le_add_right (hisId_dp _) 1) hnot) (by omega : _ ≤ cDE * L ^ 2 + 12 * L + 15)))
        (le_trans (hpiv_dp _) (by omega : _ ≤ cDE * L ^ 2 + 12 * L + 15)))) 1) hmk) ?_
    nlinarith

set_option maxHeartbeats 800000 in
private lemma clearDenomPerMatSC_circuitDepth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (i : Fin m),
      (clearDenomPerMatSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤
        c * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := by
  obtain ⟨cDE, hcDE⟩ := clearDenomDEntriesSC_circuitDepth
  obtain ⟨cPV, hcPV⟩ := clearDenomPivotSC_circuitDepth
  refine ⟨max cDE cPV + 20, fun d m B hm0 hd0 hb0 i => ?_⟩
  obtain ⟨hL1, hLsq, _, hlog_d1, _⟩ := cd_log_bounds d m B hd0 hm0 hb0
  let L := Nat.log 2 (d * m * B + d + m + B + 2)
  let cB := max cDE cPV
  change (clearDenomPerMatSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤ (cB + 20) * L ^ 2
  have hde : (clearDenomDEntriesSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤ cB * L ^ 2 :=
    le_trans (hcDE d m B hm0 hd0 hb0 i) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hpv : (clearDenomPivotSC d m B hm0 hd0 hb0 i).c.circuitDepth ≤ cB * L ^ 2 :=
    le_trans (hcPV d m B hm0 hd0 hb0 i) (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hsel : (selectOneHotCircuit d (cdWInt d B)).circuitDepth ≤ 2 * L + 6 := by
    have := selectOneHotCircuit_circuitDepth d (cdWInt d B); omega
  have hmx : (muxCircuit (cdWInt d B)).circuitDepth ≤ 6 := muxCircuit_circuitDepth (cdWInt d B)
  have hselBlock : ∀ (f : Fin d → SC (cdNi d m B) (cdWInt d B)),
      (∀ p, (f p).c.circuitDepth ≤ cB * L ^ 2 + 1) →
      ∀ (w : Fin d → Fin (1 + (d + d))),
        (scPipeDirect (scShare (scPipe (clearDenomPivotSC d m B hm0 hd0 hb0 i) (scWire d d id) w)
          (scArray (cdNi d m B) (cdWInt d B) d f))
          (scOf (selectOneHotCircuit d (cdWInt d B))
            (selectOneHotCircuit_numInputs d (cdWInt d B))
            (selectOneHotCircuit_numOutputs d (cdWInt d B)))).c.circuitDepth ≤
          cB * L ^ 2 + 2 * L + 8 := by
    intro f hf w
    refine le_trans (scPipeDirect_depth _ _) ?_
    have h2 : (scPipe (clearDenomPivotSC d m B hm0 hd0 hb0 i) (scWire d d id) w).c.circuitDepth ≤ cB * L ^ 2 + 1 := by
      refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; omega
    have h3 : (scArray (cdNi d m B) (cdWInt d B) d f).c.circuitDepth ≤ cB * L ^ 2 + 1 :=
      scArray_depth_le _ _ _ _ _ hf
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (le_trans (scShare_depth _ _) (max_le h2 h3)) 1) hsel) (by omega)
  dsimp only [clearDenomPerMatSC]
  rw [scCastOut_depth]
  refine le_trans (scShare_depth _ _) (max_le ?_ (le_trans (scShare_depth _ _) (max_le ?_
    (le_trans (scShare_depth _ _) (max_le ?_ (le_trans (scShare_depth _ _) (max_le ?_ ?_)))))))
  · refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; nlinarith
  · refine scArray_depth_le _ _ _ _ ((cB + 20) * L ^ 2) fun r => ?_
    refine le_trans (hselBlock _ (fun p => by refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; omega) _) ?_
    nlinarith
  · refine scArray_depth_le _ _ _ _ ((cB + 20) * L ^ 2) fun c => ?_
    refine le_trans (hselBlock _ (fun p => by refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; omega) _) ?_
    nlinarith
  · refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le
        (le_trans (scPipe_depth _ _ _) (by rw [scWire_depth]; omega : _ ≤ cB * L ^ 2 + 2 * L + 8))
        (le_trans (scShare_depth _ _) (max_le
          (by rw [scConst_depth]; exact Nat.zero_le _)
          (hselBlock _ (fun p => by refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; omega) _))))) 1) hmx) ?_
    nlinarith
  · refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; nlinarith

set_option maxHeartbeats 800000 in
private lemma clearDenomStageCircuit_circuitDepth :
    ∃ c : ℕ, ∀ d m B, (clearDenomStageCircuit d m B).circuitDepth ≤
      c * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := by
  obtain ⟨cPM, hcPM⟩ := clearDenomPerMatSC_circuitDepth
  obtain ⟨cMM, hcMM⟩ := intMatMulCircuit_circuitDepth
  obtain ⟨cMul, hcMul⟩ := mulCircuit_correct_and_uniform.2.2.2
  refine ⟨cPM + 8 * cMM + 8 * cMul + 30, fun d m B => ?_⟩
  let L := Nat.log 2 (d * m * B + d + m + B + 2)
  change (clearDenomStageCircuit d m B).circuitDepth ≤ (cPM + 8 * cMM + 8 * cMul + 30) * L ^ 2
  by_cases hdeg : m = 0 ∨ d = 0 ∨ B = 0
  · dsimp only [clearDenomStageCircuit, clearDenomStageSC]
    rw [dif_pos hdeg, scConst_depth]
    exact Nat.zero_le _
  · have hm0 : m ≠ 0 := fun h => hdeg (Or.inl h)
    have hd0 : d ≠ 0 := fun h => hdeg (Or.inr (Or.inl h))
    have hb0 : B ≠ 0 := fun h => hdeg (Or.inr (Or.inr h))
    obtain ⟨hL1, hLsq, _, _, _, _, hlog_wInt2, hlog_dwInt, hlog_wT1⟩ := cd_log_bounds d m B hd0 hm0 hb0
    let wInt := d * d * B + B + 5
    let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
    have hall : (scArray (m * d * d * (2 * B + 1)) (1 + d * wInt + d * wInt + wInt + wInt) m
        (clearDenomPerMatSC d m B hm0 hd0 hb0)).c.circuitDepth ≤ cPM * L ^ 2 :=
      scArray_depth_le _ _ _ _ _ (hcPM d m B hm0 hd0 hb0)
    have hmm_le : (intMatMulCircuit m m d wInt).circuitDepth ≤ 8 * cMM * L := by
      have h1 := hcMM m m d wInt; have h2 := Nat.mul_le_mul_left cMM hlog_dwInt
      dsimp only [wInt, cdWInt] at h1 h2 ⊢; nlinarith
    have hmul_le : (mulCircuit wInt).circuitDepth ≤ 8 * cMul * L := by
      have h1 := hcMul wInt; have h2 := Nat.mul_le_mul_left cMul hlog_wInt2
      dsimp only [wInt, cdWInt] at h1 h2 ⊢; nlinarith
    have hiz_le : (isZeroCircuit wT).circuitDepth ≤ 8 * L + 4 := by
      have h1 := isZeroCircuit_circuitDepth wT
      dsimp only [wT, wInt, cdWInt] at hlog_wT1 h1 ⊢; omega
    have hnot : (bitwiseNotCircuit 1).circuitDepth ≤ 1 := bitwiseNotCircuit_circuitDepth 1
    have hpipe_wire : ∀ {no : ℕ} (w : Fin no → Fin (m * (1 + d * wInt + d * wInt + wInt + wInt))),
        (scPipe (scArray (m * d * d * (2 * B + 1)) (1 + d * wInt + d * wInt + wInt + wInt) m
          (clearDenomPerMatSC d m B hm0 hd0 hb0)) (scWire no no id) w).c.circuitDepth ≤ cPM * L ^ 2 + 1 := by
      intro no w
      refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; omega
    have htNum_dp : ∀ (wF : Fin (m * d * wInt) → Fin (m * (1 + d * wInt + d * wInt + wInt + wInt)))
        (wU : Fin (d * m * wInt) → Fin (m * (1 + d * wInt + d * wInt + wInt + wInt))),
        (scPipeDirect (scCastOut (add_mul (m * d) (d * m) wInt).symm
          (scShare
            (scPipe (scArray (m * d * d * (2 * B + 1)) (1 + d * wInt + d * wInt + wInt + wInt) m
              (clearDenomPerMatSC d m B hm0 hd0 hb0)) (scWire (m * d * wInt) (m * d * wInt) id) wF)
            (scPipe (scArray (m * d * d * (2 * B + 1)) (1 + d * wInt + d * wInt + wInt + wInt) m
              (clearDenomPerMatSC d m B hm0 hd0 hb0)) (scWire (d * m * wInt) (d * m * wInt) id) wU)))
          (scOf (intMatMulCircuit m m d wInt) (intMatMulCircuit_numInputs _ _ _ _) (intMatMulCircuit_numOutputs _ _ _ _))).c.circuitDepth ≤
          cPM * L ^ 2 + 8 * cMM * L + 2 := by
      intro wF wU
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right
        (le_trans (scShare_depth _ _) (max_le (hpipe_wire wF) (hpipe_wire wU))) 1) hmm_le) (by omega)
    dsimp only [clearDenomStageCircuit, clearDenomStageSC]
    rw [dif_neg hdeg, scCastOut_depth]
    refine le_trans (scShare_depth _ _) (max_le ?_ (le_trans (scShare_depth _ _) (max_le ?_
      (le_trans (scShare_depth _ _) (max_le ?_ (le_trans (scShare_depth _ _) (max_le ?_
        (le_trans (scShare_depth _ _) (max_le ?_ ?_)))))))))
    · refine le_trans (hpipe_wire _) ?_; nlinarith
    · refine le_trans (hpipe_wire _) ?_; nlinarith
    · refine le_trans (hpipe_wire _) ?_; nlinarith
    · refine le_trans (htNum_dp _ _) ?_; nlinarith
    · refine scArray_depth_le _ _ _ _ ((cPM + 8 * cMM + 8 * cMul + 30) * L ^ 2) fun ij => ?_
      refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right
        (show _ ≤ cPM * L ^ 2 + 1 + 8 * cMul * L by
          refine le_trans (scPipe_depth _ _ _) ?_
          dsimp only [scOf, wInt] at hall hmul_le ⊢; omega) 1)
        (by dsimp [scOf]; rw [extendSignCircuit_circuitDepth])) ?_
      nlinarith
    · rw [scCastOut_depth]
      have hscOf_dp : ∀ {ni no : ℕ} (c : BoolCircuit) (hi : c.numInputs = ni) (ho : c.numOutputs = no),
          (scOf c hi ho).c.circuitDepth = c.circuitDepth := fun _ _ _ => rfl
      refine scArray_depth_le _ _ _ _ ((cPM + 8 * cMM + 8 * cMul + 30) * L ^ 2) fun ij => ?_
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [hscOf_dp (bitwiseNotCircuit 1)]
      refine le_trans (Nat.add_le_add (Nat.add_le_add_right ?_ 1) hnot)
        (by nlinarith : ((cPM * L ^ 2 + 8 * cMM * L + 2) + 1 + (8 * L + 4) + 1) + 1 ≤ _)
      refine le_trans (scPipe_depth _ _ _) ?_
      rw [hscOf_dp (isZeroCircuit wT)]
      refine Nat.add_le_add (Nat.add_le_add_right ?_ 1) hiz_le
      exact htNum_dp _ _

/-! ### Parameterized Uniformity -/

private def cdNZ (x : ℕ) : ℕ := if x = 0 then 1 else x

private lemma cdNZ_ne_zero (x : ℕ) : cdNZ x ≠ 0 := by
  dsimp only [cdNZ]; split_ifs <;> omega

private lemma cdNZ_pos (x : ℕ) : 0 < cdNZ x :=
  Nat.pos_of_ne_zero (cdNZ_ne_zero x)

private lemma cdNZ_eq_self {x : ℕ} (hx : x ≠ 0) : cdNZ x = x := by
  dsimp only [cdNZ]; rw [if_neg hx]

private def cdFin (x n : ℕ) (hn : 0 < n) : Fin n :=
  if h : x < n then ⟨x, h⟩ else ⟨0, hn⟩

private lemma cdFin_val {x n : ℕ} (hn : 0 < n) :
    (cdFin x n hn).1 = if x < n then x else 0 := by
  dsimp only [cdFin]; split_ifs <;> rfl

private lemma cdFin_of_lt {x n : ℕ} (hn : 0 < n) (h : x < n) :
    cdFin x n hn = ⟨x, h⟩ := by
  dsimp only [cdFin]; rw [dif_pos h]

private lemma ls_cdNZ {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ} (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n p => cdNZ (f n p)) :=
  ls_ite0 hf hf (ls_const 1)

private lemma ls_cdFin {k : ℕ} {x bound : ℕ → (Fin k → ℕ) → ℕ}
    (hpos : ∀ n p, 0 < bound n p)
    (hx : IsLogspaceComputableFn k x) (hb : IsLogspaceComputableFn k bound) :
    IsLogspaceComputableFn k (fun n p => (cdFin (x n p) (bound n p) (hpos n p)).1) :=
  isLogspaceComputableFn_congr (fun n p => cdFin_val (hpos n p))
    (isLogspaceComputableFn_ifLt x bound x (fun _ _ => 0) hx hb hx (ls_const 0))

private lemma hasParamDirectCircuitGen_weakenLast {k : ℕ} {C : ℕ → (Fin k → ℕ) → BoolCircuit}
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen (k + 1) (fun n q => C n (fun j => q j.castSucc)) :=
  hasParamDirectCircuitGen_compVec C hC (fun j _ q => q j.castSucc) (fun j => ls_proj j.castSucc)

private lemma scWireId_hasParamDirectGen {k : ℕ} (w : ℕ → (Fin k → ℕ) → ℕ)
    (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => (scWire (w n p) (w n p) id).c) := by
  refine wirePermCircuit_hasParamDirectGen w w (fun _ _ => id) hw hw ?_
  exact isLogspaceComputableFn_congr (fun n a => by dsimp only; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast hw)
      (ls_proj (Fin.last k)) (ls_const 0))

private lemma scCastOut_hasParamDirectGen {k : ℕ} {ni no no' : ℕ → (Fin k → ℕ) → ℕ}
    (ho : ∀ n p, no n p = no' n p) (a : ∀ n p, SC (ni n p) (no n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scCastOut (ho n p) (a n p)).c) := ha

private lemma scOf_hasParamDirectGen {k : ℕ} {ni no : ℕ → (Fin k → ℕ) → ℕ}
    (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hIn : ∀ n p, (C n p).numInputs = ni n p)
    (hOut : ∀ n p, (C n p).numOutputs = no n p)
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen k (fun n p => (scOf (C n p) (hIn n p) (hOut n p)).c) := hC

private lemma scArray_hasParamDirectGen_clamped {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (hcnt_pos : ∀ n p, 0 < cnt n p)
    (f : ∀ n p, Fin (cnt n p) → SC (ni n p) (ho n p))
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hf : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p : Fin k → ℕ := fun j => q j.castSucc
      (f n p (cdFin (q (Fin.last k)) (cnt n p) (hcnt_pos n p))).c)) :
    HasParamDirectCircuitGen k (fun n p => (scArray (ni n p) (ho n p) (cnt n p) (f n p)).c) := by
  refine scArray_hasParamDirectGen ni ho cnt f _ hni hho hcnt hf fun n p i => ?_
  have hgen : ∀ (p' : Fin k → ℕ) (_ : p' = p) (x' : ℕ) (_ : x' = i.1),
      (f n p' (cdFin x' (cnt n p') (hcnt_pos n p'))).c = (f n p i).c := by
    rintro _ rfl _ rfl
    rw [cdFin_of_lt (hcnt_pos n _) i.2]
  exact hgen _ (funext fun j => Fin.snoc_castSucc _ _ j) _ (Fin.snoc_last _ _)

private lemma shareParArray_hasParamDirectGen_clamped {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (hcnt_pos : ∀ n p, 0 < cnt n p)
    (f : ∀ n p, Fin (cnt n p) → BoolCircuit)
    (hf_in : ∀ n p i, (f n p i).numInputs = ni n p)
    (hf_out : ∀ n p i, (f n p i).numOutputs = ho n p)
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hf : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p : Fin k → ℕ := fun j => q j.castSucc
      f n p (cdFin (q (Fin.last k)) (cnt n p) (hcnt_pos n p)))) :
    HasParamDirectCircuitGen k (fun n p =>
      shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (f n p) (hf_in n p) (hf_out n p)) := by
  have hC_eq : ∀ n p (i : Fin (cnt n p)),
      (let p' : Fin k → ℕ := fun j => Fin.snoc (α := fun _ => ℕ) p i.1 j.castSucc
       f n p' (cdFin (Fin.snoc (α := fun _ => ℕ) p i.1 (Fin.last k)) (cnt n p') (hcnt_pos n p'))) = f n p i := by
    intro n p i
    have hgen : ∀ (p' : Fin k → ℕ) (_ : p' = p) (x' : ℕ) (_ : x' = i.1),
        f n p' (cdFin x' (cnt n p') (hcnt_pos n p')) = f n p i := by
      rintro _ rfl _ rfl; rw [cdFin_of_lt (hcnt_pos n _) i.2]
    exact hgen _ (funext fun j => Fin.snoc_castSucc _ _ j) _ (Fin.snoc_last _ _)
  refine hasParamDirectCircuitGen_congr (fun n p => ?_)
    (shareParArrayCircuit_preserve_paramDirectGen ni ho cnt _ hni hho hcnt hf
      (fun n p i => by rw [hC_eq]; exact hf_in n p i)
      (fun n p i => by rw [hC_eq]; exact hf_out n p i))
  exact shareParArrayCircuit_congr (ni n p) (ho n p) (cnt n p) _ (f n p) _ _ (hf_in n p) (hf_out n p) (hC_eq n p)

private lemma clearDenomWithConstsCircuit_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      clearDenomWithConstsCircuit (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
        (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
        (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1)))) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 0)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 1)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 2)
  let dd4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => d4 0 q * d4 0 q
  let ni4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNi (d4 0 q) (m4 0 q) (B4 0 q)
  let wFac4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => B4 0 q + 2
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_cdNZ (ls_proj 0)
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_cdNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_cdNZ (ls_proj 2)
  have hdd4 : IsLogspaceComputableFn 4 dd4 := ls_mul hd4 hd4
  have hni4 : IsLogspaceComputableFn 4 ni4 :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwFac4 : IsLogspaceComputableFn 4 wFac4 := ls_add hB4 (ls_const 2)
  dsimp only [clearDenomWithConstsCircuit]
  refine shareParCircuit_preserve_paramDirectGen _ _ _
    (shareParCircuit_preserve_paramDirectGen _ _ _
      (constCircuit_hasParamDirectGen ni4 (fun _ _ => 1) _ hni4 (ls_const 1)
        (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; simp) (ls_const 0)))
      ?_)
    (scWireId_hasParamDirectGen ni4 hni4)
  refine shareParArray_hasParamDirectGen_clamped ni4 wFac4 dd4
    (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) _ _ _ hni4 hwFac4 hdd4 ?_
  -- Arity 5 body: weakened from arity 4 + rc = q (Fin.last 4)
  let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d4 n (fun j => q j.castSucc)
  let m5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => m4 n (fun j => q j.castSucc)
  let B5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => B4 n (fun j => q j.castSucc)
  let dd5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => dd4 n (fun j => q j.castSucc)
  let ni5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => ni4 n (fun j => q j.castSucc)
  let wFac5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wFac4 n (fun j => q j.castSucc)
  let i5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.castSucc 3)) (m5 n q) (cdNZ_pos _)).1
  let rc5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 4)) (dd5 n q) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1
  let base5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (i5 n q * d5 n q * d5 n q + rc5 n q) * (2 * B5 n q + 1)
  have hd5 : IsLogspaceComputableFn 5 d5 := isLogspaceComputableFn_weakenLast hd4
  have hm5 : IsLogspaceComputableFn 5 m5 := isLogspaceComputableFn_weakenLast hm4
  have hB5 : IsLogspaceComputableFn 5 B5 := isLogspaceComputableFn_weakenLast hB4
  have hdd5 : IsLogspaceComputableFn 5 dd5 := isLogspaceComputableFn_weakenLast hdd4
  have hni5 : IsLogspaceComputableFn 5 ni5 := isLogspaceComputableFn_weakenLast hni4
  have hwFac5 : IsLogspaceComputableFn 5 wFac5 := isLogspaceComputableFn_weakenLast hwFac4
  have hi5 : IsLogspaceComputableFn 5 i5 := ls_cdFin (fun _ q => cdNZ_pos _) (ls_proj (Fin.castSucc 3)) hm5
  have hrc5 : IsLogspaceComputableFn 5 rc5 :=
    ls_cdFin (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) (ls_proj (Fin.last 4)) hdd5
  have hbase5 : IsLogspaceComputableFn 5 base5 :=
    ls_mul (ls_add (ls_mul (ls_mul hi5 hd5) hd5) hrc5) (ls_add (ls_mul (ls_const 2) hB5) (ls_const 1))
  dsimp only
  have hmag : HasParamDirectCircuitGen 5 (fun n q =>
      let p : Fin 4 → ℕ := fun j => q j.castSucc
      let ni := cdNi (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
      let i := cdFin (p 3) (cdNZ (p 1)) (cdNZ_pos (p 1))
      let rc := cdFin (q (Fin.last 4)) (dd4 n p) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))
      let base := (i.1 * cdNZ (p 0) * cdNZ (p 0) + rc.1) * (2 * cdNZ (p 2) + 1)
      let magWires := wirePermCircuit ni (cdNZ (p 2)) fun k => ⟨base + 1 + k.1, by
        have hrcdd : i.1 * cdNZ (p 0) * cdNZ (p 0) + rc.1 < cdNZ (p 1) * cdNZ (p 0) * cdNZ (p 0) := by
          have h1 := mul_add_lt_mul_left i.2 rc.2; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
        have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + k.1 < 2 * cdNZ (p 2) + 1)
        dsimp only [base, ni, cdNi]; omega⟩
      let magPad := constCircuit ni 2 (fun _ => false)
      let magIn := shareParCircuit magWires magPad
        (wirePermCircuit_numInputs_eq.trans constCircuit_numInputs_eq.symm)
      composeCircuit magIn (wirePermCircuit (cdNZ (p 2) + 2) (cdNZ (p 2) + 2) id)
        (fun k => Sum.inr ⟨k.1, Nat.lt_of_lt_of_eq k.2
          (shareParCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq constCircuit_numOutputs_eq).symm⟩)) := by
    refine composeCircuit_inr_id_hasParamDirectGen _ _ ?_ (scWireId_hasParamDirectGen wFac5 hwFac5) _
    refine shareParCircuit_preserve_paramDirectGen _ _ _ ?_
      (constCircuit_hasParamDirectGen ni5 (fun _ _ => 2) _ hni5 (ls_const 2)
        (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; simp) (ls_const 0)))
    refine wirePermCircuit_hasParamDirectGen ni5 B5 _ hni5 hB5 ?_
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [B5, B4, base5, i5, rc5, d5, d4, m5, m4, dd5, dd4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 5)) (isLogspaceComputableFn_weakenLast hB5)
        (ls_add (ls_add (isLogspaceComputableFn_weakenLast hbase5) (ls_const 1)) (ls_proj (Fin.last 5))) (ls_const 0))
  refine composeCircuit_preserve_paramDirectGen _ _ _
    (shareParCircuit_preserve_paramDirectGen _ _ _
      (composeCircuit_inr_id_hasParamDirectGen _ _ hmag (negTwosCircuit_hasParamDirectGen_param wFac5 hwFac5) _)
      hmag)
    (muxCircuit_hasParamDirectGen wFac5 hwFac5) ?_ ?_
  · refine isLogspaceComputableFn_congr (fun _ a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 5))
        (ls_add (ls_const 1) (ls_mul (ls_const 2) (isLogspaceComputableFn_weakenLast hwFac5)))
        (ls_ite0 (ls_proj (Fin.last 5)) (ls_const 1) (ls_const 0)) (ls_const 0))
    dsimp only [wFac5, wFac4, B5, B4]
    by_cases h1 : a (Fin.last 5) < 1 + 2 * (cdNZ (a (Fin.castSucc 2).castSucc) + 2)
    · have h2 : a (Fin.last (4 + 1)) < (muxCircuit (cdNZ (a (Fin.castSucc 2).castSucc) + 2)).numInputs := by
        rw [muxCircuit_numInputs]; exact h1
      rw [dif_pos h2, if_pos h1]
      split_ifs <;> rfl
    · have h2 : ¬ (a (Fin.last (4 + 1)) < (muxCircuit (cdNZ (a (Fin.castSucc 2).castSucc) + 2)).numInputs) := by
        rw [muxCircuit_numInputs]; exact h1
      rw [dif_neg h2, if_neg h1]
  · refine isLogspaceComputableFn_congr (fun _ a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 5))
        (ls_add (ls_const 1) (ls_mul (ls_const 2) (isLogspaceComputableFn_weakenLast hwFac5)))
        (ls_ite0 (ls_proj (Fin.last 5))
          (ls_sub (ls_proj (Fin.last 5)) (ls_const 1))
          (isLogspaceComputableFn_weakenLast hbase5))
        (ls_const 0))
    dsimp only [wFac5, wFac4, B5, B4, base5, i5, rc5, d5, d4, m5, m4, dd5, dd4]
    by_cases h1 : a (Fin.last 5) < 1 + 2 * (cdNZ (a (Fin.castSucc 2).castSucc) + 2)
    · have h2 : a (Fin.last (4 + 1)) < (muxCircuit (cdNZ (a (Fin.castSucc 2).castSucc) + 2)).numInputs := by
        rw [muxCircuit_numInputs]; exact h1
      rw [dif_pos h2, if_pos h1]
      split_ifs <;> rfl
    · have h2 : ¬ (a (Fin.last (4 + 1)) < (muxCircuit (cdNZ (a (Fin.castSucc 2).castSucc) + 2)).numInputs) := by
        rw [muxCircuit_numInputs]; exact h1
      rw [dif_neg h2, if_neg h1]

set_option maxHeartbeats 800000 in
private lemma clearDenomDEntriesSC_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      (clearDenomDEntriesSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
        (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
        (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1)))).c) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 0)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 1)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 2)
  let i4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1))).1
  let dd4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => d4 0 q * d4 0 q
  let ni4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNi (d4 0 q) (m4 0 q) (B4 0 q)
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdWInt (d4 0 q) (B4 0 q)
  let wFac4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => B4 0 q + 2
  let wMul4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => max (dd4 0 q * wFac4 0 q) 2
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_cdNZ (ls_proj 0)
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_cdNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_cdNZ (ls_proj 2)
  have hi4 : IsLogspaceComputableFn 4 i4 := ls_cdFin (fun _ q => cdNZ_pos (q 1)) (ls_proj 3) hm4
  have hdd4 : IsLogspaceComputableFn 4 dd4 := ls_mul hd4 hd4
  have hni4 : IsLogspaceComputableFn 4 ni4 :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwInt4 : IsLogspaceComputableFn 4 wInt4 := ls_add (ls_add (ls_mul hdd4 hB4) hB4) (ls_const 5)
  have hwFac4 : IsLogspaceComputableFn 4 wFac4 := ls_add hB4 (ls_const 2)
  have hwMul4 : IsLogspaceComputableFn 4 wMul4 := ls_max (ls_mul hdd4 hwFac4) (ls_const 2)
  have hqProd4 : HasParamDirectCircuitGen 4 (fun _ q =>
      let d := cdNZ (q 0); let m := cdNZ (q 1); let B := cdNZ (q 2)
      let i := cdFin (q 3) m (cdNZ_pos (q 1))
      let wFac := B + 2; let wMul := max (d * d * wFac) 2; let wInt := cdWInt d B
      (scPipeDirect
        (scPipe
          (scOf (clearDenomWithConstsCircuit d m B (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2)) i)
            (clearDenomWithConstsCircuit_numInputs _ _ _ _ _ _ _)
            (clearDenomWithConstsCircuit_numOutputs _ _ _ _ _ _ _))
          (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs _ _) (iterMulCircuit_numOutputs _ _))
          (fun idx =>
            let rc' := idx.1 / wFac; let bit := idx.1 % wFac
            have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
            if hbit : bit < B then
              ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                have hrcdd : i.1 * d * d + rc' < m * d * d := by
                  have h1 := mul_add_lt_mul_left i.2 hrc'; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                dsimp only [cdWithConstsOut, cdNi, wFac]; omega⟩
            else ⟨0, by dsimp only [cdWithConstsOut]; omega⟩))
        (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs _ _) (extendSignCircuit_numOutputs _ _))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_ (extendSignCircuit_hasParamDirectGen wMul4 wInt4 hwMul4 hwInt4)
    refine scPipe_hasParamDirectGen _ _ _ clearDenomWithConstsCircuit_hasParamDirectGen_4
      (iterMulCircuit_hasParamDirectGen_param dd4 wFac4 hdd4 hwFac4) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd4
    have hBW := isLogspaceComputableFn_weakenLast hB4
    have hiW := isLogspaceComputableFn_weakenLast hi4
    have hddW := isLogspaceComputableFn_weakenLast hdd4
    have hwFacW := isLogspaceComputableFn_weakenLast hwFac4
    have hidx := ls_proj (Fin.last 4)
    have hrc' := ls_div hidx hwFacW
    have hbit := ls_mod hidx hwFacW
    refine isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [d4, m4, B4, i4, dd4, wFac4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hidx (ls_mul hddW hwFacW)
        (isLogspaceComputableFn_ifLt _ _ _ _ hbit hBW
          (ls_add (ls_add (ls_const 1) (ls_mul hddW hwFacW))
            (ls_add (ls_add (ls_add (ls_mul (ls_add (ls_mul (ls_mul hiW hdW) hdW) hrc')
              (ls_add (ls_mul (ls_const 2) hBW) (ls_const 1))) (ls_const 1)) hBW) hbit))
          (ls_const 0))
        (ls_const 0))
  dsimp only [clearDenomDEntriesSC]
  refine scShare_hasParamDirectGen _ _ hqProd4 ?_
  refine scArray_hasParamDirectGen_clamped ni4 wInt4 dd4
    (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) _ hni4 hwInt4 hdd4 ?_
  -- Arity 5 body: weakened from arity 4 + rc = q (Fin.last 4)
  let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d4 n (fun j => q j.castSucc)
  let m5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => m4 n (fun j => q j.castSucc)
  let B5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => B4 n (fun j => q j.castSucc)
  let i5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => i4 n (fun j => q j.castSucc)
  let dd5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => dd4 n (fun j => q j.castSucc)
  let wInt5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wInt4 n (fun j => q j.castSucc)
  let wFac5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wFac4 n (fun j => q j.castSucc)
  let wMul5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wMul4 n (fun j => q j.castSucc)
  let rc5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 4)) (dd5 n q) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1
  have hd5 : IsLogspaceComputableFn 5 d5 := isLogspaceComputableFn_weakenLast hd4
  have hB5 : IsLogspaceComputableFn 5 B5 := isLogspaceComputableFn_weakenLast hB4
  have hi5 : IsLogspaceComputableFn 5 i5 := isLogspaceComputableFn_weakenLast hi4
  have hdd5 : IsLogspaceComputableFn 5 dd5 := isLogspaceComputableFn_weakenLast hdd4
  have hwInt5 : IsLogspaceComputableFn 5 wInt5 := isLogspaceComputableFn_weakenLast hwInt4
  have hwFac5 : IsLogspaceComputableFn 5 wFac5 := isLogspaceComputableFn_weakenLast hwFac4
  have hwMul5 : IsLogspaceComputableFn 5 wMul5 := isLogspaceComputableFn_weakenLast hwMul4
  have hrc5 : IsLogspaceComputableFn 5 rc5 :=
    ls_cdFin (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) (ls_proj (Fin.last 4)) hdd5
  have hwc5 : HasParamDirectCircuitGen 5 _ := hasParamDirectCircuitGen_weakenLast clearDenomWithConstsCircuit_hasParamDirectGen_4
  have hqProd5 : HasParamDirectCircuitGen 5 _ := hasParamDirectCircuitGen_weakenLast hqProd4
  have hqp5 : HasParamDirectCircuitGen 5 (fun n q =>
      let p : Fin 4 → ℕ := fun j => q j.castSucc
      let d := cdNZ (p 0); let m := cdNZ (p 1); let B := cdNZ (p 2)
      let i := cdFin (p 3) m (cdNZ_pos (p 1))
      let rc := cdFin (q (Fin.last 4)) (dd4 n p) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))
      let wFac := B + 2; let wMul := max (d * d * wFac) 2; let wInt := cdWInt d B
      (scPipeDirect
        (scPipe
          (scOf (clearDenomWithConstsCircuit d m B (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2)) i)
            (clearDenomWithConstsCircuit_numInputs _ _ _ _ _ _ _)
            (clearDenomWithConstsCircuit_numOutputs _ _ _ _ _ _ _))
          (scOf (iterMulCircuit (d * d) wFac) (iterMulCircuit_numInputs _ _) (iterMulCircuit_numOutputs _ _))
          (fun idx =>
            let rc' := idx.1 / wFac; let bit := idx.1 % wFac
            have hrc' : rc' < d * d := div_lt_of_lt_mul_left idx.2
            if hEq : rc' = rc.1 then
              ⟨1 + (rc.1 * wFac + bit), by
                have hbit : bit < wFac := Nat.mod_lt _ (Nat.succ_pos _)
                have h1 := mul_add_lt_mul_left rc.2 hbit
                dsimp only [cdWithConstsOut, wFac, dd4, d4, d] at h1 ⊢; omega⟩
            else if hbit : bit < B then
              ⟨1 + d * d * wFac + ((i.1 * d * d + rc') * (2 * B + 1) + 1 + B + bit), by
                have hrcdd : i.1 * d * d + rc' < m * d * d := by
                  have h1 := mul_add_lt_mul_left i.2 hrc'; rw [← mul_assoc, ← mul_assoc] at h1; exact h1
                have h1 := mul_add_lt_mul_left hrcdd (by omega : 1 + B + bit < 2 * B + 1)
                dsimp only [cdWithConstsOut, cdNi, wFac]; omega⟩
            else ⟨0, by dsimp only [cdWithConstsOut]; omega⟩))
        (scOf (extendSignCircuit wMul wInt) (extendSignCircuit_numInputs _ _) (extendSignCircuit_numOutputs _ _))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_ (extendSignCircuit_hasParamDirectGen wMul5 wInt5 hwMul5 hwInt5)
    refine scPipe_hasParamDirectGen _ _ _ hwc5 (iterMulCircuit_hasParamDirectGen_param dd5 wFac5 hdd5 hwFac5) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd5
    have hBW := isLogspaceComputableFn_weakenLast hB5
    have hiW := isLogspaceComputableFn_weakenLast hi5
    have hrcW := isLogspaceComputableFn_weakenLast hrc5
    have hddW := isLogspaceComputableFn_weakenLast hdd5
    have hwFacW := isLogspaceComputableFn_weakenLast hwFac5
    have hidx := ls_proj (Fin.last 5)
    have hrc' := ls_div hidx hwFacW
    have hbit := ls_mod hidx hwFacW
    refine isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [d5, d4, m5, m4, B5, B4, i5, i4, rc5, dd5, dd4, wFac5, wFac4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hidx (ls_mul hddW hwFacW)
        (isLogspaceComputableFn_ifEq _ _ _ _ hrc' hrcW
          (ls_add (ls_const 1) (ls_add (ls_mul hrcW hwFacW) hbit))
          (isLogspaceComputableFn_ifLt _ _ _ _ hbit hBW
            (ls_add (ls_add (ls_const 1) (ls_mul hddW hwFacW))
              (ls_add (ls_add (ls_add (ls_mul (ls_add (ls_mul (ls_mul hiW hdW) hdW) hrc')
                (ls_add (ls_mul (ls_const 2) hBW) (ls_const 1))) (ls_const 1)) hBW) hbit))
            (ls_const 0)))
        (ls_const 0))
  have hdiag : HasParamDirectCircuitGen 5 _ :=
    scPipeDirect_hasParamDirectGen _ _
      (scCastOut_hasParamDirectGen (fun n q => (two_mul (wInt5 n q)).symm) _
        (scShare_hasParamDirectGen _ _ hqProd5 hqp5))
      (scOf_hasParamDirectGen _ (fun _ _ => subTwosCircuit_numInputs _) (fun _ _ => subTwosCircuit_numOutputs _)
        (subTwosCircuit_hasParamDirectGen_param wInt5 hwInt5))
  have hoff : HasParamDirectCircuitGen 5 _ :=
    scPipeDirect_hasParamDirectGen _ _ hqp5
      (scOf_hasParamDirectGen _ (fun _ _ => negTwosCircuit_numInputs _) (fun _ _ => negTwosCircuit_numOutputs _)
        (negTwosCircuit_hasParamDirectGen_param wInt5 hwInt5))
  let r5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => rc5 n q / d5 n q
  let c5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => rc5 n q % d5 n q
  have hcond : IsLogspaceComputableFn 5 (fun n q => (r5 n q - c5 n q) + (c5 n q - r5 n q)) :=
    ls_add (ls_sub (ls_div hrc5 hd5) (ls_mod hrc5 hd5)) (ls_sub (ls_mod hrc5 hd5) (ls_div hrc5 hd5))
  refine hasParamDirectCircuitGen_congr (fun n q => ?_) (hasParamDirectCircuitGen_ite _ _ _ hcond hdiag hoff)
  dsimp only [r5, c5, rc5, dd5, d5, d4]
  by_cases hrc : (cdFin (q (Fin.last 4)) (dd4 n fun j => q j.castSucc) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1 / cdNZ (q (Fin.castSucc 0)) =
      (cdFin (q (Fin.last 4)) (dd4 n fun j => q j.castSucc) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1 % cdNZ (q (Fin.castSucc 0))
  · rw [if_pos (by omega), if_pos hrc]
  · rw [if_neg (by omega), if_neg hrc]

private lemma clearDenomPivotSC_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      (clearDenomPivotSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
        (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
        (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1)))).c) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 0)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 1)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 2)
  let dd4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => d4 0 q * d4 0 q
  let ni4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNi (d4 0 q) (m4 0 q) (B4 0 q)
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdWInt (d4 0 q) (B4 0 q)
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_cdNZ (ls_proj 0)
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_cdNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_cdNZ (ls_proj 2)
  have hdd4 : IsLogspaceComputableFn 4 dd4 := ls_mul hd4 hd4
  have hni4 : IsLogspaceComputableFn 4 ni4 :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwInt4 : IsLogspaceComputableFn 4 wInt4 := ls_add (ls_add (ls_mul hdd4 hB4) hB4) (ls_const 5)
  have hisId4 : HasParamDirectCircuitGen 4 (fun _ q =>
      let d := cdNZ (q 0); let m := cdNZ (q 1); let B := cdNZ (q 2)
      let i := cdFin (q 3) m (cdNZ_pos (q 1)); let wInt := cdWInt d B
      (scPipeDirect (scCastOut (mul_one (d * d))
        (scArray (cdNi d m B) 1 (d * d) fun rc =>
          scPipe (clearDenomDEntriesSC d m B (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2)) i)
            (scOf (isZeroCircuit wInt) (isZeroCircuit_numInputs wInt) (isZeroCircuit_numOutputs wInt))
            (fun k => ⟨wInt + rc.1 * wInt + k.1, by have := mul_add_lt_mul_left rc.2 k.2; dsimp only [wInt] at this ⊢; omega⟩)))
        (scOf (balancedBoolTreeCircuit (d * d) false)
          (balancedBoolTreeCircuit_numInputs _ _) (balancedBoolTreeCircuit_numOutputs _ _))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_
      (scOf_hasParamDirectGen _ (fun _ _ => balancedBoolTreeCircuit_numInputs _ _) (fun _ _ => balancedBoolTreeCircuit_numOutputs _ _)
        (balancedBoolTreeCircuit_hasParamDirectGen dd4 false hdd4))
    dsimp only [scCastOut]
    refine scArray_hasParamDirectGen_clamped ni4 (fun _ _ => 1) dd4
      (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) _ hni4 (ls_const 1) hdd4 ?_
    let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d4 n (fun j => q j.castSucc)
    let B5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => B4 n (fun j => q j.castSucc)
    let dd5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => dd4 n (fun j => q j.castSucc)
    let wInt5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wInt4 n (fun j => q j.castSucc)
    let rc5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 4)) (dd5 n q) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1
    have hdd5 : IsLogspaceComputableFn 5 dd5 := isLogspaceComputableFn_weakenLast hdd4
    have hwInt5 : IsLogspaceComputableFn 5 wInt5 := isLogspaceComputableFn_weakenLast hwInt4
    have hrc5 : IsLogspaceComputableFn 5 rc5 :=
      ls_cdFin (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) (ls_proj (Fin.last 4)) hdd5
    refine scPipe_hasParamDirectGen _ _ _
      (hasParamDirectCircuitGen_weakenLast clearDenomDEntriesSC_hasParamDirectGen_4)
      (scOf_hasParamDirectGen _ (fun _ _ => isZeroCircuit_numInputs _) (fun _ _ => isZeroCircuit_numOutputs _)
        (isZeroCircuit_hasParamDirectGen_param wInt5 hwInt5)) ?_
    have hwW := isLogspaceComputableFn_weakenLast hwInt5
    have hrcW := isLogspaceComputableFn_weakenLast hrc5
    have hk := ls_proj (Fin.last 5)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [wInt5, wInt4, rc5, dd5, dd4, d5, d4, B5, B4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW (ls_add (ls_add hwW (ls_mul hrcW hwW)) hk) (ls_const 0))
  have hpiv4 : HasParamDirectCircuitGen 4 (fun _ q =>
      let d := cdNZ (q 0); let m := cdNZ (q 1); let B := cdNZ (q 2)
      let i := cdFin (q 3) m (cdNZ_pos (q 1)); let wInt := cdWInt d B
      (scPipeDirect (scCastOut (mul_one d)
        (scArray (cdNi d m B) 1 d fun p =>
          scPipeDirect
            (scPipe (clearDenomDEntriesSC d m B (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2)) i)
              (scOf (isZeroCircuit wInt) (isZeroCircuit_numInputs wInt) (isZeroCircuit_numOutputs wInt))
              (fun k => ⟨wInt + (p.1 * d + p.1) * wInt + k.1, by
                have := mul_add_lt_mul_left (mul_add_lt_mul_left p.2 p.2) k.2; dsimp only [wInt] at this ⊢; omega⟩))
            (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))))
        (scOf (priorityFirstCircuit d) (priorityFirstCircuit_numInputs d) (priorityFirstCircuit_numOutputs d))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_
      (scOf_hasParamDirectGen _ (fun _ _ => priorityFirstCircuit_numInputs _) (fun _ _ => priorityFirstCircuit_numOutputs _)
        (priorityFirstCircuit_hasParamDirectGen d4 hd4))
    dsimp only [scCastOut]
    refine scArray_hasParamDirectGen_clamped ni4 (fun _ _ => 1) d4
      (fun _ q => cdNZ_pos (q 0)) _ hni4 (ls_const 1) hd4 ?_
    let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d4 n (fun j => q j.castSucc)
    let B5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => B4 n (fun j => q j.castSucc)
    let wInt5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wInt4 n (fun j => q j.castSucc)
    let p5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 4)) (d5 n q) (cdNZ_pos _)).1
    have hd5 : IsLogspaceComputableFn 5 d5 := isLogspaceComputableFn_weakenLast hd4
    have hwInt5 : IsLogspaceComputableFn 5 wInt5 := isLogspaceComputableFn_weakenLast hwInt4
    have hp5 : IsLogspaceComputableFn 5 p5 := ls_cdFin (fun _ q => cdNZ_pos _) (ls_proj (Fin.last 4)) hd5
    refine scPipeDirect_hasParamDirectGen _ _ ?_
      (scOf_hasParamDirectGen _ (fun _ _ => bitwiseNotCircuit_numInputs 1) (fun _ _ => bitwiseNotCircuit_numOutputs 1)
        (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1)))
    refine scPipe_hasParamDirectGen _ _ _
      (hasParamDirectCircuitGen_weakenLast clearDenomDEntriesSC_hasParamDirectGen_4)
      (scOf_hasParamDirectGen _ (fun _ _ => isZeroCircuit_numInputs _) (fun _ _ => isZeroCircuit_numOutputs _)
        (isZeroCircuit_hasParamDirectGen_param wInt5 hwInt5)) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd5
    have hwW := isLogspaceComputableFn_weakenLast hwInt5
    have hpW := isLogspaceComputableFn_weakenLast hp5
    have hk := ls_proj (Fin.last 5)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [wInt5, wInt4, p5, d5, d4, B5, B4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW
        (ls_add (ls_add hwW (ls_mul (ls_add (ls_mul hpW hdW) hpW) hwW)) hk) (ls_const 0))
  dsimp only [clearDenomPivotSC]
  refine scShare_hasParamDirectGen _ _ hisId4 (scShare_hasParamDirectGen _ _ hpiv4 ?_)
  refine scPipeDirect_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (scPipeDirect_hasParamDirectGen _ _ hisId4
        (scOf_hasParamDirectGen _ (fun _ _ => bitwiseNotCircuit_numInputs 1) (fun _ _ => bitwiseNotCircuit_numOutputs 1)
          (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))))
      hpiv4)
    (scOf_hasParamDirectGen _ (fun _ _ => maskCircuit_numInputs _) (fun _ _ => maskCircuit_numOutputs _)
      (maskCircuit_hasParamDirectGen d4 hd4))

private lemma clearDenomPerMatSC_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      (clearDenomPerMatSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
        (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
        (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1)))).c) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 0)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 1)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q 2)
  let ni4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNi (d4 0 q) (m4 0 q) (B4 0 q)
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdWInt (d4 0 q) (B4 0 q)
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_cdNZ (ls_proj 0)
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_cdNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_cdNZ (ls_proj 2)
  have hni4 : IsLogspaceComputableFn 4 ni4 :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwInt4 : IsLogspaceComputableFn 4 wInt4 := ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
  have hqProd4 : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipe (clearDenomDEntriesSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
          (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
          (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1))))
        (scWire (cdWInt (cdNZ (q 0)) (cdNZ (q 2))) (cdWInt (cdNZ (q 0)) (cdNZ (q 2))) id)
        (fun k => ⟨k.1, by omega⟩)).c) := by
    refine scPipe_hasParamDirectGen _ _ _ clearDenomDEntriesSC_hasParamDirectGen_4
      (scWireId_hasParamDirectGen wInt4 hwInt4) ?_
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only [wInt4, d4, B4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 4)) (isLogspaceComputableFn_weakenLast hwInt4)
        (ls_proj (Fin.last 4)) (ls_const 0))
  have hisId4 : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipe (clearDenomPivotSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
          (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
          (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1))))
        (scWire 1 1 id) (fun _ => ⟨0, by omega⟩)).c) := by
    refine scPipe_hasParamDirectGen _ _ _ clearDenomPivotSC_hasParamDirectGen_4
      (scWireId_hasParamDirectGen (fun _ _ => 1) (ls_const 1)) ?_
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl) (ls_const 0)
  have hpivOH4 : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipe (clearDenomPivotSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
          (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
          (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1))))
        (scWire (cdNZ (q 0)) (cdNZ (q 0)) id) (fun k => ⟨1 + k.1, by omega⟩)).c) := by
    refine scPipe_hasParamDirectGen _ _ _ clearDenomPivotSC_hasParamDirectGen_4
      (scWireId_hasParamDirectGen d4 hd4) ?_
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only [d4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 4)) (isLogspaceComputableFn_weakenLast hd4)
        (ls_add (ls_const 1) (ls_proj (Fin.last 4))) (ls_const 0))
  have hactPiv4 : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipe (clearDenomPivotSC (cdNZ (q 0)) (cdNZ (q 1)) (cdNZ (q 2))
          (cdNZ_ne_zero (q 1)) (cdNZ_ne_zero (q 0)) (cdNZ_ne_zero (q 2))
          (cdFin (q 3) (cdNZ (q 1)) (cdNZ_pos (q 1))))
        (scWire (cdNZ (q 0)) (cdNZ (q 0)) id) (fun k => ⟨1 + cdNZ (q 0) + k.1, by omega⟩)).c) := by
    refine scPipe_hasParamDirectGen _ _ _ clearDenomPivotSC_hasParamDirectGen_4
      (scWireId_hasParamDirectGen d4 hd4) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd4
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only [d4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 4)) hdW
        (ls_add (ls_add (ls_const 1) hdW) (ls_proj (Fin.last 4))) (ls_const 0))
  -- Reusable arity-5 parameter helpers weakened from arity 4
  let d5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => d4 n (fun j => q j.castSucc)
  let B5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => B4 n (fun j => q j.castSucc)
  let ni5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => ni4 n (fun j => q j.castSucc)
  let wInt5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => wInt4 n (fun j => q j.castSucc)
  have hd5 : IsLogspaceComputableFn 5 d5 := isLogspaceComputableFn_weakenLast hd4
  have hni5 : IsLogspaceComputableFn 5 ni5 := isLogspaceComputableFn_weakenLast hni4
  have hwInt5 : IsLogspaceComputableFn 5 wInt5 := isLogspaceComputableFn_weakenLast hwInt4
  -- Reusable arity-6 parameter helpers weakened from arity 5
  let d6 : ℕ → (Fin 6 → ℕ) → ℕ := fun n q => d5 n (fun j => q j.castSucc)
  let B6 : ℕ → (Fin 6 → ℕ) → ℕ := fun n q => B5 n (fun j => q j.castSucc)
  let wInt6 : ℕ → (Fin 6 → ℕ) → ℕ := fun n q => wInt5 n (fun j => q j.castSucc)
  let x6 : ℕ → (Fin 6 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.castSucc (Fin.last 4))) (d6 n q) (cdNZ_pos _)).1
  let y6 : ℕ → (Fin 6 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 5)) (d6 n q) (cdNZ_pos _)).1
  have hd6 : IsLogspaceComputableFn 6 d6 := isLogspaceComputableFn_weakenLast hd5
  have hwInt6 : IsLogspaceComputableFn 6 wInt6 := isLogspaceComputableFn_weakenLast hwInt5
  have hx6 : IsLogspaceComputableFn 6 x6 := ls_cdFin (fun _ q => cdNZ_pos _) (ls_proj (Fin.castSucc (Fin.last 4))) hd6
  have hy6 : IsLogspaceComputableFn 6 y6 := ls_cdFin (fun _ q => cdNZ_pos _) (ls_proj (Fin.last 5)) hd6
  have hqd6 : HasParamDirectCircuitGen 6 _ :=
    hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast clearDenomDEntriesSC_hasParamDirectGen_4)
  dsimp only [clearDenomPerMatSC, scCastOut]
  refine scShare_hasParamDirectGen _ _ hisId4
    (scShare_hasParamDirectGen _ _ ?_
      (scShare_hasParamDirectGen _ _ ?_
        (scShare_hasParamDirectGen _ _ ?_ hqProd4)))
  · -- uCol
    refine scArray_hasParamDirectGen_clamped ni4 wInt4 d4 (fun _ q => cdNZ_pos (q 0)) _ hni4 hwInt4 hd4 ?_
    refine scPipeDirect_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast hactPiv4) ?_)
      (selectOneHotCircuit_hasParamDirectGen d5 wInt5 hd5 hwInt5)
    refine scArray_hasParamDirectGen_clamped ni5 wInt5 d5 (fun _ q => cdNZ_pos _) _ hni5 hwInt5 hd5 ?_
    refine scPipe_hasParamDirectGen _ _ _ hqd6 (scWireId_hasParamDirectGen wInt6 hwInt6) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd6
    have hwW := isLogspaceComputableFn_weakenLast hwInt6
    have hxW := isLogspaceComputableFn_weakenLast hx6
    have hyW := isLogspaceComputableFn_weakenLast hy6
    have hk := ls_proj (Fin.last 6)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [wInt6, wInt5, wInt4, x6, y6, d6, d5, d4, B6, B5, B4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW
        (ls_add (ls_add hwW (ls_mul (ls_add (ls_mul hxW hdW) hyW) hwW)) hk) (ls_const 0))
  · -- fRow
    refine scArray_hasParamDirectGen_clamped ni4 wInt4 d4 (fun _ q => cdNZ_pos (q 0)) _ hni4 hwInt4 hd4 ?_
    refine scPipeDirect_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast hactPiv4) ?_)
      (selectOneHotCircuit_hasParamDirectGen d5 wInt5 hd5 hwInt5)
    refine scArray_hasParamDirectGen_clamped ni5 wInt5 d5 (fun _ q => cdNZ_pos _) _ hni5 hwInt5 hd5 ?_
    refine scPipe_hasParamDirectGen _ _ _ hqd6 (scWireId_hasParamDirectGen wInt6 hwInt6) ?_
    have hdW := isLogspaceComputableFn_weakenLast hd6
    have hwW := isLogspaceComputableFn_weakenLast hwInt6
    have hxW := isLogspaceComputableFn_weakenLast hx6
    have hyW := isLogspaceComputableFn_weakenLast hy6
    have hk := ls_proj (Fin.last 6)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [wInt6, wInt5, wInt4, x6, y6, d6, d5, d4, B6, B5, B4]; split_ifs <;> rfl)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW
        (ls_add (ls_add hwW (ls_mul (ls_add (ls_mul hyW hdW) hxW) hwW)) hk) (ls_const 0))
  · -- diagSel
    refine scPipeDirect_hasParamDirectGen _ _ ?_ (muxCircuit_hasParamDirectGen wInt4 hwInt4)
    dsimp only [scCastOut]
    refine scShare_hasParamDirectGen _ _ hisId4 (scShare_hasParamDirectGen _ _ ?_ ?_)
    · refine constCircuit_hasParamDirectGen ni4 wInt4 _ hni4 hwInt4 ?_
      refine isLogspaceComputableFn_congr (fun _ a => ?_)
        (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 4)) (isLogspaceComputableFn_weakenLast hwInt4)
          (ls_ite0 (ls_proj (Fin.last 4)) (ls_const 0) (ls_const 1)) (ls_const 0))
      dsimp only [wInt4, d4, B4]; split_ifs <;> simp_all
    · refine scPipeDirect_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hpivOH4 ?_)
        (selectOneHotCircuit_hasParamDirectGen d4 wInt4 hd4 hwInt4)
      refine scArray_hasParamDirectGen_clamped ni4 wInt4 d4 (fun _ q => cdNZ_pos (q 0)) _ hni4 hwInt4 hd4 ?_
      let p5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n q => (cdFin (q (Fin.last 4)) (d5 n q) (cdNZ_pos _)).1
      have hp5 : IsLogspaceComputableFn 5 p5 := ls_cdFin (fun _ q => cdNZ_pos _) (ls_proj (Fin.last 4)) hd5
      refine scPipe_hasParamDirectGen _ _ _
        (hasParamDirectCircuitGen_weakenLast clearDenomDEntriesSC_hasParamDirectGen_4)
        (scWireId_hasParamDirectGen wInt5 hwInt5) ?_
      have hdW := isLogspaceComputableFn_weakenLast hd5
      have hwW := isLogspaceComputableFn_weakenLast hwInt5
      have hpW := isLogspaceComputableFn_weakenLast hp5
      have hk := ls_proj (Fin.last 5)
      exact isLogspaceComputableFn_congr
        (fun _ a => by dsimp only [wInt5, wInt4, p5, d5, d4, B5, B4]; split_ifs <;> rfl)
        (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW
          (ls_add (ls_add hwW (ls_mul (ls_add (ls_mul hpW hdW) hpW) hwW)) hk) (ls_const 0))

private def cdStageAllMats (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1))
      (m * (1 + d * (d * d * B + B + 5) + d * (d * d * B + B + 5) +
        (d * d * B + B + 5) + (d * d * B + B + 5))) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  scArray ni pmStride m (clearDenomPerMatSC d m B hm0 hd0 hb0)

private def cdStageIsId (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1)) m :=
  let wInt := d * d * B + B + 5
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  scPipe (cdStageAllMats d m B hm0 hd0 hb0) (scWire m m id) fun i =>
    ⟨i.1 * pmStride, by
      have hpos : 0 < pmStride :=
        Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _) _
      exact mul_add_lt_mul_left i.2 hpos⟩

private def cdStageUMat (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1)) (d * m * (d * d * B + B + 5)) :=
  let wInt := d * d * B + B + 5
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  scPipe (cdStageAllMats d m B hm0 hd0 hb0) (scWire (d * m * wInt) (d * m * wInt) id) fun k =>
    let cell := k.1 / wInt
    let bit := k.1 % wInt
    let r := cell / m
    let i := cell % m
    have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    have hr : r < d := div_div_lt_of_lt_mul3 k.2
    have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
    ⟨i * pmStride + (1 + r * wInt + bit), by
      have hrw : r * wInt + bit < d * wInt := mul_add_lt_mul_left hr hbit
      have hloc : 1 + r * wInt + bit < pmStride := by dsimp only [pmStride]; omega
      exact mul_add_lt_mul_left hi hloc⟩

private def cdStageFMat (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1)) (m * d * (d * d * B + B + 5)) :=
  let wInt := d * d * B + B + 5
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  scPipe (cdStageAllMats d m B hm0 hd0 hb0) (scWire (m * d * wInt) (m * d * wInt) id) fun k =>
    let cell := k.1 / wInt
    let bit := k.1 % wInt
    let i := cell / d
    let c := cell % d
    have hc : c < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
    have hi : i < m := div_div_lt_of_lt_mul3 k.2
    have hbit : bit < wInt := Nat.mod_lt _ (Nat.succ_pos _)
    ⟨i * pmStride + (1 + d * wInt + c * wInt + bit), by
      have hcw : c * wInt + bit < d * wInt := mul_add_lt_mul_left hc hbit
      have hloc : 1 + d * wInt + c * wInt + bit < pmStride := by dsimp only [pmStride]; omega
      exact mul_add_lt_mul_left hi hloc⟩

private def cdStageTNum (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1))
      (m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2)) :=
  let wInt := d * d * B + B + 5
  let fAndU := scCastOut (add_mul (m * d) (d * m) wInt).symm
    (scShare (cdStageFMat d m B hm0 hd0 hb0) (cdStageUMat d m B hm0 hd0 hb0))
  let intMulSC := scOf (intMatMulCircuit m m d wInt)
    (intMatMulCircuit_numInputs m m d wInt) (intMatMulCircuit_numOutputs m m d wInt)
  scPipeDirect fAndU intMulSC

private def cdStageTDenCell (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (ij : Fin (m * m)) :
    SC (m * d * d * (2 * B + 1)) (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) :=
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let pmStride := 1 + d * wInt + d * wInt + wInt + wInt
  let mulSC := scOf (mulCircuit wInt) (mulCircuit_numInputs wInt) (mulCircuit_numOutputs wInt)
  let ext2SC := scOf (extendSignCircuit (2 * wInt) wT)
    (extendSignCircuit_numInputs (2 * wInt) wT) (extendSignCircuit_numOutputs (2 * wInt) wT)
  let i := ij.1 / m
  let j := ij.1 % m
  have hi : i < m := div_lt_of_lt_mul_left ij.2
  have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let diagMul := scPipe (cdStageAllMats d m B hm0 hd0 hb0) mulSC fun k =>
    if hk : k.1 < wInt then
      ⟨i * pmStride + (1 + d * wInt + d * wInt + k.1), by
        have hloc : 1 + d * wInt + d * wInt + k.1 < pmStride := by dsimp only [pmStride]; omega
        exact mul_add_lt_mul_left hi hloc⟩
    else
      ⟨j * pmStride + (1 + d * wInt + d * wInt + wInt + (k.1 - wInt)), by
        have hloc : 1 + d * wInt + d * wInt + wInt + (k.1 - wInt) < pmStride := by
          dsimp only [pmStride]; omega
        exact mul_add_lt_mul_left hj hloc⟩
  scPipeDirect diagMul ext2SC

private def cdStageTDen (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1))
      (m * m * (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2)) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  scArray ni wT (m * m) (cdStageTDenCell d m B hm0 hd0 hb0)

private def cdStageContactArc (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1)) (m * m * 1) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let isZeroSC := scOf (isZeroCircuit wT) (isZeroCircuit_numInputs wT) (isZeroCircuit_numOutputs wT)
  let not1SC := scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  scArray ni 1 (m * m) fun ij =>
    let isZ := scPipe (cdStageTNum d m B hm0 hd0 hb0) isZeroSC fun k =>
      ⟨ij.1 * wT + k.1, mul_add_lt_mul_left ij.2 k.2⟩
    scPipeDirect isZ not1SC

private lemma cdStage_nonDeg_eq (d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    (scShare (cdStageIsId d m B hm0 hd0 hb0)
      (scShare (cdStageUMat d m B hm0 hd0 hb0)
        (scShare (cdStageFMat d m B hm0 hd0 hb0)
          (scShare (cdStageTNum d m B hm0 hd0 hb0)
            (scShare (cdStageTDen d m B hm0 hd0 hb0)
              (scCastOut (mul_one (m * m)) (cdStageContactArc d m B hm0 hd0 hb0))))))).c =
    clearDenomStageCircuit d m B := by
  dsimp only [clearDenomStageCircuit, clearDenomStageSC]
  rw [dif_neg (by tauto)]
  dsimp only [scCastOut]
  rfl

private lemma cdStageAllMats_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageAllMats (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => m3 0 p * d3 0 p * d3 0 p * (2 * B3 0 p + 1)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let pmStride3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p =>
    1 + d3 0 p * wInt3 0 p + d3 0 p * wInt3 0 p + wInt3 0 p + wInt3 0 p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hpm3 : IsLogspaceComputableFn 3 pmStride3 :=
    ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hd3 hwInt3)) (ls_mul hd3 hwInt3)) hwInt3) hwInt3
  dsimp only [cdStageAllMats]
  exact scArray_hasParamDirectGen_clamped ni3 pmStride3 m3 (fun _ p => cdNZ_pos (p 1)) _ hni3 hpm3 hm3
    clearDenomPerMatSC_hasParamDirectGen_4

private lemma cdStageIsId_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageIsId (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let pmStride3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p =>
    1 + d3 0 p * wInt3 0 p + d3 0 p * wInt3 0 p + wInt3 0 p + wInt3 0 p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hpm3 : IsLogspaceComputableFn 3 pmStride3 :=
    ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hd3 hwInt3)) (ls_mul hd3 hwInt3)) hwInt3) hwInt3
  dsimp only [cdStageIsId]
  refine scPipe_hasParamDirectGen _ _ _ cdStageAllMats_hasParamDirectGen_3
    (scWireId_hasParamDirectGen m3 hm3) ?_
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [m3, pmStride3, d3, B3, wInt3]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 3)) (isLogspaceComputableFn_weakenLast hm3)
      (ls_mul (ls_proj (Fin.last 3)) (isLogspaceComputableFn_weakenLast hpm3)) (ls_const 0))

private lemma cdStageUMat_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageUMat (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let pmStride3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p =>
    1 + d3 0 p * wInt3 0 p + d3 0 p * wInt3 0 p + wInt3 0 p + wInt3 0 p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hpm3 : IsLogspaceComputableFn 3 pmStride3 :=
    ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hd3 hwInt3)) (ls_mul hd3 hwInt3)) hwInt3) hwInt3
  dsimp only [cdStageUMat]
  refine scPipe_hasParamDirectGen _ _ _ cdStageAllMats_hasParamDirectGen_3
    (scWireId_hasParamDirectGen _ (ls_mul (ls_mul hd3 hm3) hwInt3)) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd3
  have hmW := isLogspaceComputableFn_weakenLast hm3
  have hwW := isLogspaceComputableFn_weakenLast hwInt3
  have hpmW := isLogspaceComputableFn_weakenLast hpm3
  have hk := ls_proj (Fin.last 3)
  have hcell := ls_div hk hwW; have hbit := ls_mod hk hwW
  have hr := ls_div hcell hmW; have hi := ls_mod hcell hmW
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d3, m3, B3, wInt3, pmStride3]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ hk (ls_mul (ls_mul hdW hmW) hwW)
      (ls_add (ls_mul hi hpmW) (ls_add (ls_add (ls_const 1) (ls_mul hr hwW)) hbit)) (ls_const 0))

private lemma cdStageFMat_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageFMat (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let pmStride3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p =>
    1 + d3 0 p * wInt3 0 p + d3 0 p * wInt3 0 p + wInt3 0 p + wInt3 0 p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hpm3 : IsLogspaceComputableFn 3 pmStride3 :=
    ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hd3 hwInt3)) (ls_mul hd3 hwInt3)) hwInt3) hwInt3
  dsimp only [cdStageFMat]
  refine scPipe_hasParamDirectGen _ _ _ cdStageAllMats_hasParamDirectGen_3
    (scWireId_hasParamDirectGen _ (ls_mul (ls_mul hm3 hd3) hwInt3)) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd3
  have hmW := isLogspaceComputableFn_weakenLast hm3
  have hwW := isLogspaceComputableFn_weakenLast hwInt3
  have hpmW := isLogspaceComputableFn_weakenLast hpm3
  have hk := ls_proj (Fin.last 3)
  have hcell := ls_div hk hwW; have hbit := ls_mod hk hwW
  have hi := ls_div hcell hdW; have hc := ls_mod hcell hdW
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d3, m3, B3, wInt3, pmStride3]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ hk (ls_mul (ls_mul hmW hdW) hwW)
      (ls_add (ls_mul hi hpmW) (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hdW hwW)) (ls_mul hc hwW)) hbit)) (ls_const 0))

private lemma cdStageTNum_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageTNum (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  dsimp only [cdStageTNum]
  exact scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen
      (fun _ p => (add_mul (m3 0 p * d3 0 p) (d3 0 p * m3 0 p) (wInt3 0 p)).symm) _
      (scShare_hasParamDirectGen _ _ cdStageFMat_hasParamDirectGen_3 cdStageUMat_hasParamDirectGen_3))
    (scOf_hasParamDirectGen _ (fun _ _ => intMatMulCircuit_numInputs _ _ _ _)
      (fun _ _ => intMatMulCircuit_numOutputs _ _ _ _)
      (intMatMulCircuit_hasParamDirectGen_param m3 m3 d3 wInt3 hm3 hm3 hd3 hwInt3))

private lemma cdStageTDenCell_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      let p : Fin 3 → ℕ := fun j => q j.castSucc
      (cdStageTDenCell (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))
        (cdFin (q (Fin.last 3)) (cdNZ (p 1) * cdNZ (p 1))
          (Nat.mul_pos (cdNZ_pos (p 1)) (cdNZ_pos (p 1))))).c) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q (0 : Fin 3).castSucc)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q (1 : Fin 3).castSucc)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => cdNZ (q (2 : Fin 3).castSucc)
  let mm4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => m4 0 q * m4 0 q
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => d4 0 q * d4 0 q * B4 0 q + B4 0 q + 5
  let wT4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => 2 * wInt4 0 q + Nat.log 2 (d4 0 q + 1) + 2
  let pm4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q =>
    1 + d4 0 q * wInt4 0 q + d4 0 q * wInt4 0 q + wInt4 0 q + wInt4 0 q
  let ij4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q =>
    (cdFin (q (Fin.last 3)) (mm4 0 q)
      (Nat.mul_pos (cdNZ_pos (q (1 : Fin 3).castSucc)) (cdNZ_pos (q (1 : Fin 3).castSucc)))).1
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_cdNZ (ls_proj (0 : Fin 3).castSucc)
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_cdNZ (ls_proj (1 : Fin 3).castSucc)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_cdNZ (ls_proj (2 : Fin 3).castSucc)
  have hmm4 : IsLogspaceComputableFn 4 mm4 := ls_mul hm4 hm4
  have hwInt4 : IsLogspaceComputableFn 4 wInt4 :=
    ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
  have hwT4 : IsLogspaceComputableFn 4 wT4 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
  have hpm4 : IsLogspaceComputableFn 4 pm4 :=
    ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hd4 hwInt4)) (ls_mul hd4 hwInt4)) hwInt4) hwInt4
  have hij4 : IsLogspaceComputableFn 4 ij4 :=
    ls_cdFin (fun _ q => Nat.mul_pos (cdNZ_pos (q (1 : Fin 3).castSucc)) (cdNZ_pos (q (1 : Fin 3).castSucc)))
      (ls_proj (Fin.last 3)) hmm4
  dsimp only [cdStageTDenCell]
  refine scPipeDirect_hasParamDirectGen _ _ ?_
    (scOf_hasParamDirectGen _
      (fun _ _ => extendSignCircuit_numInputs _ _)
      (fun _ _ => extendSignCircuit_numOutputs _ _)
      (extendSignCircuit_hasParamDirectGen (fun n q => 2 * wInt4 n q) wT4 (ls_mul (ls_const 2) hwInt4) hwT4))
  refine scPipe_hasParamDirectGen _ _ _
    (hasParamDirectCircuitGen_weakenLast cdStageAllMats_hasParamDirectGen_3)
    (scOf_hasParamDirectGen _
      (fun _ _ => mulCircuit_numInputs _)
      (fun _ _ => mulCircuit_numOutputs _)
      (mulCircuit_hasParamDirectGen_param wInt4 hwInt4)) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd4
  have hmW := isLogspaceComputableFn_weakenLast hm4
  have hwW := isLogspaceComputableFn_weakenLast hwInt4
  have hpmW := isLogspaceComputableFn_weakenLast hpm4
  have hijW := isLogspaceComputableFn_weakenLast hij4
  have hk := ls_proj (Fin.last 4)
  have hiW := ls_div hijW hmW
  have hjW := ls_mod hijW hmW
  refine isLogspaceComputableFn_congr (fun _ a => ?_)
    (isLogspaceComputableFn_ifLt _ _ _ _ hk (ls_mul (ls_const 2) hwW)
      (isLogspaceComputableFn_ifLt _ _ _ _ hk hwW
        (ls_add (ls_mul hiW hpmW) (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hdW hwW)) (ls_mul hdW hwW)) hk))
        (ls_add (ls_mul hjW hpmW) (ls_add (ls_add (ls_add (ls_add (ls_const 1) (ls_mul hdW hwW)) (ls_mul hdW hwW)) hwW) (ls_sub hk hwW))))
      (ls_const 0))
  dsimp only [d4, m4, B4, mm4, wInt4, pm4, ij4]
  by_cases h1 : a (Fin.last 4) <
      2 * (cdNZ (a (0 : Fin 3).castSucc.castSucc) * cdNZ (a (0 : Fin 3).castSucc.castSucc) *
        cdNZ (a (2 : Fin 3).castSucc.castSucc) + cdNZ (a (2 : Fin 3).castSucc.castSucc) + 5)
  · rw [if_pos h1, dif_pos h1]
    by_cases h2 : a (Fin.last 4) <
        cdNZ (a (0 : Fin 3).castSucc.castSucc) * cdNZ (a (0 : Fin 3).castSucc.castSucc) *
          cdNZ (a (2 : Fin 3).castSucc.castSucc) + cdNZ (a (2 : Fin 3).castSucc.castSucc) + 5
    · rw [if_pos h2, dif_pos h2]
    · rw [if_neg h2, dif_neg h2]
  · rw [if_neg h1, dif_neg h1]

private lemma cdStageTDen_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageTDen (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let mm3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => m3 0 p * m3 0 p
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => m3 0 p * d3 0 p * d3 0 p * (2 * B3 0 p + 1)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => 2 * wInt3 0 p + Nat.log 2 (d3 0 p + 1) + 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hmm3 : IsLogspaceComputableFn 3 mm3 := ls_mul hm3 hm3
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  dsimp only [cdStageTDen]
  exact scArray_hasParamDirectGen_clamped ni3 wT3 mm3
    (fun _ p => Nat.mul_pos (cdNZ_pos (p 1)) (cdNZ_pos (p 1))) _ hni3 hwT3 hmm3
    cdStageTDenCell_hasParamDirectGen_4

private lemma cdStageContactArc_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (cdStageContactArc (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 0)
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => cdNZ (p 2)
  let mm3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => m3 0 p * m3 0 p
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => m3 0 p * d3 0 p * d3 0 p * (2 * B3 0 p + 1)
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => d3 0 p * d3 0 p * B3 0 p + B3 0 p + 5
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => 2 * wInt3 0 p + Nat.log 2 (d3 0 p + 1) + 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_cdNZ (ls_proj 0)
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_cdNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_cdNZ (ls_proj 2)
  have hmm3 : IsLogspaceComputableFn 3 mm3 := ls_mul hm3 hm3
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  dsimp only [cdStageContactArc]
  refine scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) mm3
    (fun _ p => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) _ hni3 (ls_const 1) hmm3 ?_
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d3 n (fun j => q j.castSucc)
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => m3 n (fun j => q j.castSucc)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => B3 n (fun j => q j.castSucc)
  let mm4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => mm3 n (fun j => q j.castSucc)
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => wInt3 n (fun j => q j.castSucc)
  let wT4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => wT3 n (fun j => q j.castSucc)
  let ij4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q =>
    (cdFin (q (Fin.last 3)) (mm4 n q) (Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _))).1
  have hmm4 : IsLogspaceComputableFn 4 mm4 := isLogspaceComputableFn_weakenLast hmm3
  have hwT4 : IsLogspaceComputableFn 4 wT4 := isLogspaceComputableFn_weakenLast hwT3
  have hij4 : IsLogspaceComputableFn 4 ij4 :=
    ls_cdFin (fun _ q => Nat.mul_pos (cdNZ_pos _) (cdNZ_pos _)) (ls_proj (Fin.last 3)) hmm4
  refine scPipeDirect_hasParamDirectGen _ _ ?_ (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  refine scPipe_hasParamDirectGen _ _ _
    (hasParamDirectCircuitGen_weakenLast cdStageTNum_hasParamDirectGen_3)
    (isZeroCircuit_hasParamDirectGen_param wT4 hwT4) ?_
  have hwTW := isLogspaceComputableFn_weakenLast hwT4
  have hijW := isLogspaceComputableFn_weakenLast hij4
  have hk := ls_proj (Fin.last 4)
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d4, d3, m4, m3, B4, B3, mm4, mm3, wInt4, wInt3, wT4, wT3, ij4]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ hk hwTW (ls_add (ls_mul hijW hwTW) hk) (ls_const 0))

private lemma clearDenomStageCircuit_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => clearDenomStageCircuit (p 0) (p 1) (p 2)) := by
  let d0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 1
  let B0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  have hd0 : IsLogspaceComputableFn 3 d0 := ls_proj 0
  have hm0 : IsLogspaceComputableFn 3 m0 := ls_proj 1
  have hB0 : IsLogspaceComputableFn 3 B0 := ls_proj 2
  let ni0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 1 * p 0 * p 0 * (2 * p 2 + 1)
  let wInt0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0 * p 0 * p 2 + p 2 + 5
  let wT0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => 2 * wInt0 0 p + Nat.log 2 (p 0 + 1) + 2
  let out0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p =>
    p 1 + p 0 * p 1 * wInt0 0 p + p 1 * p 0 * wInt0 0 p + p 1 * p 1 * wT0 0 p + p 1 * p 1 * wT0 0 p + p 1 * p 1
  have hni0 : IsLogspaceComputableFn 3 ni0 :=
    ls_mul (ls_mul (ls_mul hm0 hd0) hd0) (ls_add (ls_mul (ls_const 2) hB0) (ls_const 1))
  have hwInt0 : IsLogspaceComputableFn 3 wInt0 := ls_add (ls_add (ls_mul (ls_mul hd0 hd0) hB0) hB0) (ls_const 5)
  have hwT0 : IsLogspaceComputableFn 3 wT0 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt0) (ls_log2 (ls_add hd0 (ls_const 1)))) (ls_const 2)
  have hout0 : IsLogspaceComputableFn 3 out0 :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm0
      (ls_mul (ls_mul hd0 hm0) hwInt0))
      (ls_mul (ls_mul hm0 hd0) hwInt0))
      (ls_mul (ls_mul hm0 hm0) hwT0))
      (ls_mul (ls_mul hm0 hm0) hwT0))
      (ls_mul hm0 hm0)
  have hdegC : HasParamDirectCircuitGen 3 (fun _ p => constCircuit (ni0 0 p) (out0 0 p) (fun _ => false)) :=
    constCircuit_hasParamDirectGen ni0 out0 _ hni0 hout0
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; simp) (ls_const 0))
  have hnonDeg : HasParamDirectCircuitGen 3
      (fun _ p => clearDenomStageCircuit (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))) := by
    refine hasParamDirectCircuitGen_congr (fun _ p =>
      cdStage_nonDeg_eq (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))
        (cdNZ_ne_zero (p 1)) (cdNZ_ne_zero (p 0)) (cdNZ_ne_zero (p 2))) ?_
    refine scShare_hasParamDirectGen _ _ cdStageIsId_hasParamDirectGen_3
      (scShare_hasParamDirectGen _ _ cdStageUMat_hasParamDirectGen_3
        (scShare_hasParamDirectGen _ _ cdStageFMat_hasParamDirectGen_3
          (scShare_hasParamDirectGen _ _ cdStageTNum_hasParamDirectGen_3
            (scShare_hasParamDirectGen _ _ cdStageTDen_hasParamDirectGen_3
              (scCastOut_hasParamDirectGen (fun _ p => mul_one (cdNZ (p 1) * cdNZ (p 1))) _
                cdStageContactArc_hasParamDirectGen_3)))))
  have hcomb : HasParamDirectCircuitGen 3 (fun n p =>
      if p 1 = 0 then constCircuit (ni0 0 p) (out0 0 p) (fun _ => false)
      else if p 0 = 0 then constCircuit (ni0 0 p) (out0 0 p) (fun _ => false)
      else if p 2 = 0 then constCircuit (ni0 0 p) (out0 0 p) (fun _ => false)
      else clearDenomStageCircuit (cdNZ (p 0)) (cdNZ (p 1)) (cdNZ (p 2))) :=
    hasParamDirectCircuitGen_ite m0 _ _ hm0 hdegC
      (hasParamDirectCircuitGen_ite d0 _ _ hd0 hdegC
        (hasParamDirectCircuitGen_ite B0 _ _ hB0 hdegC hnonDeg))
  refine hasParamDirectCircuitGen_congr (fun _ p => ?_) hcomb
  by_cases hm : p 1 = 0
  · rw [if_pos hm]; dsimp only [clearDenomStageCircuit, clearDenomStageSC]; rw [dif_pos (Or.inl hm)]; rfl
  · rw [if_neg hm]
    by_cases hd : p 0 = 0
    · rw [if_pos hd]; dsimp only [clearDenomStageCircuit, clearDenomStageSC]; rw [dif_pos (Or.inr (Or.inl hd))]; rfl
    · rw [if_neg hd]
      by_cases hB : p 2 = 0
      · rw [if_pos hB]; dsimp only [clearDenomStageCircuit, clearDenomStageSC]; rw [dif_pos (Or.inr (Or.inr hB))]; rfl
      · rw [if_neg hB, cdNZ_eq_self hd, cdNZ_eq_self hm, cdNZ_eq_self hB]

lemma clearDenomStageCircuit_hasParamDirectGen_param {k : ℕ}
    (d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun N p => clearDenomStageCircuit (d N p) (m N p) (B N p)) := by
  let fs : Fin 3 → ℕ → (Fin k → ℕ) → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => d
    | ⟨1, _⟩ => m
    | ⟨2, _⟩ => B
  have hfs : ∀ j : Fin 3, IsLogspaceComputableFn k (fs j) := by
    intro j
    fin_cases j
    · exact hd
    · exact hm
    · exact hB
  exact hasParamDirectCircuitGen_compVec _ clearDenomStageCircuit_hasParamDirectGen_3 fs hfs

/-- `clearDenomStageCircuit d m B` computes exact cleared-denominator integer representations
`isId`, `U_int`, `F_int`, `T_num`, `T_den`, and `contactArc` in polynomial size, `O(log² N)`
depth, and `HasParamDirectCircuitGen 2`.
*Proof hint*: Show `Q_i = ∏ den` and `|Q_i * P_{i,r,c}| < 2^{d^2 B} < 2^{wInt - 1}` so no
`iterMulCircuit`, `subTwosCircuit`, `intMatMulCircuit`, or `mulCircuit` overflows, then apply
`iterMulCircuit_correct_and_uniform`, `intMatPowBatchCircuit_correct_and_uniform`, and
`combinators_preserve_paramDirectGen`. -/
lemma clearDenomStageCircuit_correct_and_uniform :
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (_hvalid : IsValidRatInput d m P) (_hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (x : Fin (m * d * d * (2 * B + 1)) → Bool),
      (∀ k, x k = (encodePayload d m B P)[k.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        simp only [encodeRatInput, encLen, List.length_append] at hlen
        omega)) →
      letI : NeZero d := ⟨by omega⟩
      let wInt := d * d * B + B + 5
      let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
      let out := (clearDenomStageCircuit d m B).eval
        (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (clearDenomStageCircuit_numInputs d m B)⟩)
      let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
      let _Ddiag (i : Fin m) : ℤ := Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
      (∀ i : Fin m, out ⟨i.1, by simp; omega⟩ = isIdMat (P i)) ∧
      (∀ i j : Fin m,
        out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + m * m * wT + i.1 * m + j.1, by
          have hProd := mul_add_lt_mul_left i.2 j.2
          have hOut := clearDenomStageCircuit_numOutputs d m B
          dsimp only [wInt, wT] at hOut ⊢
          omega⟩ =
          contactArc P i j) ∧
      (∀ i j : Fin m,
        (bitsToInt (fun b : Fin wT =>
          out ⟨m + d * m * wInt + m * d * wInt + (i.1 * m + j.1) * wT + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            have hOut := clearDenomStageCircuit_numOutputs d m B
            dsimp only [wInt, wT] at hOut hProd ⊢
            omega⟩) : ℚ) =
        contactArray P i j *
          (bitsToInt (fun b : Fin wT =>
            out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + (i.1 * m + j.1) * wT + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              have hOut := clearDenomStageCircuit_numOutputs d m B
              dsimp only [wInt, wT] at hOut hProd ⊢
              omega⟩) : ℚ) ∧
        bitsToInt (fun b : Fin wT =>
          out ⟨m + d * m * wInt + m * d * wInt + m * m * wT + (i.1 * m + j.1) * wT + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            have hOut := clearDenomStageCircuit_numOutputs d m B
            dsimp only [wInt, wT] at hOut hProd ⊢
            omega⟩) ≠ 0)) ∧
    HasParamDirectCircuitGen 2 (fun d p => clearDenomStageCircuit d (p 0) (p 1)) ∧
    (∃ p : Polynomial ℕ, ∀ d m B, (clearDenomStageCircuit d m B).size ≤ p.eval (d + m + B)) ∧
    (∃ c : ℕ, ∀ d m B, (clearDenomStageCircuit d m B).circuitDepth ≤
      c * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2) := by
  refine ⟨?_, ?_, clearDenomStageCircuit_size, clearDenomStageCircuit_circuitDepth⟩
  · intro d m B hd hm hB P hvalid hbnd x hx
    obtain ⟨hQ, hD, hisId, _, _, htNum, htDen, harc⟩ :=
      clearDenomStageCircuit_eval_full d m B hd hm hB P hvalid hbnd x hx
    refine ⟨hisId, harc, fun i j => ?_⟩
    rw [htNum i j, htDen i j]
    refine ⟨by push_cast; ring, mul_ne_zero (hD i) (by have := hQ j; omega)⟩
  · exact clearDenomStageCircuit_hasParamDirectGen_param
      (fun d _ => d) (fun _ p => p 0) (fun _ p => p 1)
      ls_n (ls_proj 0) (ls_proj 1)


end RealCorankOneMonoids

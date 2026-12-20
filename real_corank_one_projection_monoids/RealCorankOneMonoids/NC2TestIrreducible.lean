module

public import RealCorankOneMonoids.NC2ClearDenom
public import RealCorankOneMonoids.NC2BerkowitzGen

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-- Schema circuit for **Section 5 `testIrreducible`** parameterized by `(N, d, m, B)`:
checks `d = 1` or (`∃ i₀, !isId i₀` ∧ `contactReach` all-pairs ∧ `det(U*Uᵀ) ≠ 0` ∧ `det(Fᵀ*F) ≠ 0`). -/
def schemaTestIrreducibleSC (_N d m B : ℕ) : SC (m * d * d * (2 * B + 1)) 1 :=
  let ni := m * d * d * (2 * B + 1)
  if hd1 : d = 1 then scConst ni 1 (fun _ => true)
  else if hm0 : m = 0 then scConst ni 1 (fun _ => false)
  else
    let hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let wInt := d * d * B + B + 5
    let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
    let uOffset := m
    let fOffset := m + d * m * wInt
    let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
    let prepOut := contactOffset + m * m
    let prep : SC ni prepOut := clearDenomStageSC d m B
    let sliceIsId : SC prepOut m :=
      scWire prepOut m fun i => ⟨i.1, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
    let notIsId : SC prepOut m :=
      scPipeDirect sliceIsId
        (scOf (bitwiseNotCircuit m) (bitwiseNotCircuit_numInputs m) (bitwiseNotCircuit_numOutputs m))
    let existsNonId : SC prepOut 1 :=
      scPipeDirect notIsId
        (scOf (balancedBoolTreeCircuit m true)
          (balancedBoolTreeCircuit_numInputs m true)
          (balancedBoolTreeCircuit_numOutputs m true))
    let hasNonId : SC ni 1 := scPipeDirect prep existsNonId
    let reach : SC ni ((m + 1) * (m * m)) :=
      scPipe prep
        (scOf (boolMatPowBatchCircuit m)
          (boolMatPowBatchCircuit_numInputs m)
          (boolMatPowBatchCircuit_numOutputs m))
        fun i =>
          have hi : i.1 < m * m := i.2
          ⟨contactOffset + i.1, by dsimp only [prepOut]; omega⟩
    let allSCC : SC ni 1 :=
      let withR := scShare prep reach
      let and2SC : SC (bitwiseOpCircuit 1 true).numInputs 1 :=
        scOf (bitwiseOpCircuit 1 true) rfl (bitwiseOpCircuit_numOutputs 1 true)
      let or3SC : SC 3 1 :=
        scOf (balancedBoolTreeCircuit 3 true)
          (balancedBoolTreeCircuit_numInputs 3 true)
          (balancedBoolTreeCircuit_numOutputs 3 true)
      let pairsOkRaw := scArray ni 1 (m * m) fun ij =>
        let i := ij.1 / m
        let j := ij.1 % m
        have hi : i < m := div_lt_of_lt_mul_left ij.2
        have hj : j < m := Nat.mod_lt _ hm_pos
        let bothReach : SC ni 1 := scPipe withR and2SC fun b =>
          have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
          if b.1 = 0 then
            have hProd := mul_add_lt_mul_left hi hj
            ⟨prepOut + m * (m * m) + i * m + j, by omega⟩
          else
            have hProd := mul_add_lt_mul_left hj hi
            ⟨prepOut + m * (m * m) + j * m + i, by omega⟩
        let pairIn := scShare prep bothReach
        scPipe pairIn or3SC fun b =>
          if b.1 = 0 then ⟨i, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
          else if b.1 = 1 then ⟨j, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
          else ⟨prepOut, by omega⟩
      let pairsOk : SC ni (m * m) := scCastOut (mul_one (m * m)) pairsOkRaw
      scPipeDirect pairsOk
        (scOf (balancedBoolTreeCircuit (m * m) false)
          (balancedBoolTreeCircuit_numInputs (m * m) false)
          (balancedBoolTreeCircuit_numOutputs (m * m) false))
    let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
    let intMulSC : SC ((d * m + m * d) * wInt) (d * d * wGram) :=
      scOf (intMatMulCircuit d d m wInt)
        (intMatMulCircuit_numInputs d d m wInt)
        (intMatMulCircuit_numOutputs d d m wInt)
    let detSC : SC (d * d * wGram) 1 :=
      scOf (berkowitzDetNeZeroCircuit d wGram)
        (berkowitzDetNeZeroCircuit_numInputs d wGram)
        (berkowitzDetNeZeroCircuit_numOutputs d wGram)
    let gramU : SC ni (d * d * wGram) := scPipe prep intMulSC fun i =>
      have hi2 : i.1 < d * m * wInt + m * d * wInt :=
        Nat.lt_of_lt_of_eq i.2 (Nat.add_mul (d * m) (m * d) wInt)
      if hi : i.1 < d * m * wInt then
        ⟨uOffset + i.1, by dsimp only [prepOut, contactOffset, fOffset, uOffset]; omega⟩
      else
        let rest := i.1 - d * m * wInt
        let cell := rest / wInt
        let bit := rest % wInt
        let j := cell / d
        let r := cell % d
        if hd0 : d = 0 then False.elim (by simp [hd0] at hi2)
        else
          have hrest : rest < m * d * wInt := by omega
          have hj : j < m := div_div_lt_of_lt_mul3 hrest
          have hr : r < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
          have hbit : bit < wInt := Nat.mod_lt _ (by dsimp [wInt]; omega)
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hr hj) hbit
          ⟨uOffset + (r * m + j) * wInt + bit,
            by dsimp only [prepOut, contactOffset, fOffset, uOffset]; omega⟩
    let detU : SC ni 1 := scPipeDirect gramU detSC
    let gramF : SC ni (d * d * wGram) := scPipe prep intMulSC fun i =>
      have hi2 : i.1 < d * m * wInt + m * d * wInt :=
        Nat.lt_of_lt_of_eq i.2 (Nat.add_mul (d * m) (m * d) wInt)
      if hi : i.1 < d * m * wInt then
        let cell := i.1 / wInt
        let bit := i.1 % wInt
        let r := cell / m
        let j := cell % m
        have hr : r < d := div_div_lt_of_lt_mul3 hi
        have hj : j < m := Nat.mod_lt _ hm_pos
        have hbit : bit < wInt := Nat.mod_lt _ (by dsimp [wInt]; omega)
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hr) hbit
        ⟨fOffset + (j * d + r) * wInt + bit,
          by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
      else
        let rest := i.1 - d * m * wInt
        have hrest : rest < m * d * wInt := by omega
        ⟨fOffset + rest, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
    let detF : SC ni 1 := scPipeDirect gramF detSC
    let detBoth := scShare detU detF
    let sccDet := scShare allSCC detBoth
    let all4 := scShare hasNonId sccDet
    scPipe all4
      (scOf (balancedBoolTreeCircuit 4 false)
        (balancedBoolTreeCircuit_numInputs 4 false)
        (balancedBoolTreeCircuit_numOutputs 4 false))
      fun k => ⟨k.1, by omega⟩

/-- Schema circuit for **Section 5 `testIrreducible`** parameterized by `(N, d, m, B)`:
checks `d = 1` or (`∃ i₀, !isId i₀` ∧ `contactReach` all-pairs ∧ `det(U*Uᵀ) ≠ 0` ∧ `det(Fᵀ*F) ≠ 0`). -/
def schemaTestIrreducibleCircuit (N d m B : ℕ) : BoolCircuit :=
  (schemaTestIrreducibleSC N d m B).c

@[simp] lemma schemaTestIrreducibleCircuit_numInputs (N d m B : ℕ) :
    (schemaTestIrreducibleCircuit N d m B).numInputs = m * d * d * (2 * B + 1) :=
  (schemaTestIrreducibleSC N d m B).hIn

@[simp] lemma schemaTestIrreducibleCircuit_numOutputs (N d m B : ℕ) :
    (schemaTestIrreducibleCircuit N d m B).numOutputs = 1 :=
  (schemaTestIrreducibleSC N d m B).hOut

private def scEval {ni no : ℕ} (s : SC ni no) (x : Fin ni → Bool) (o : Fin no) : Bool :=
  s.c.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 s.hIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 s.hOut.symm⟩

private lemma scEval_scCastOut {ni no no' : ℕ} (ho : no = no') (a : SC ni no)
    (x : Fin ni → Bool) (o : Fin no') :
    scEval (scCastOut ho a) x o = scEval a x ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

private lemma scEval_scWire {ni no : ℕ} (w : Fin no → Fin ni) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scWire ni no w) x o = x (w o) := by
  dsimp only [scEval]
  rw [scWire_eval]

private lemma scEval_scConst {ni no : ℕ} (v : Fin no → Bool) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scConst ni no v) x o = v o := by
  dsimp only [scEval]
  rw [scConst_eval]

private lemma scEval_scShare {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scShare a b) x o =
      if ho : o.1 < no₁ then scEval a x ⟨o.1, ho⟩
      else scEval b x ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval]
  rw [scShare_eval]

private lemma scEval_scPipe {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin no₁) (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipe a b w) x o = scEval b (fun i => scEval a x (w i)) o := by
  dsimp only [scEval]
  rw [scPipe_eval]
  rfl

private lemma scEval_scPipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipeDirect a b) x o = scEval b (fun i => scEval a x i) o :=
  scEval_scPipe a b id x o

private lemma scEval_scArray_one {ni k : ℕ} (f : Fin k → SC ni 1)
    (x : Fin ni → Bool) (o : Fin (k * 1)) :
    scEval (scArray ni 1 k f) x o = scEval (f ⟨o.1, by omega⟩) x ⟨0, by decide⟩ := by
  dsimp only [scEval]
  refine (scArray_eval ni 1 k f _ _).trans ?_
  dsimp only
  have hidx : (⟨o.1 / 1, div_lt_of_lt_mul_left (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq o.2 (scArray ni 1 k f).hOut.symm) (scArray ni 1 k f).hOut)⟩ : Fin k) = ⟨o.1, by omega⟩ := by
    ext; dsimp only; exact Nat.div_one _
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ (Nat.mod_one _)

private lemma scEval_bitwiseNot (m : ℕ) (x : Fin m → Bool) (o : Fin m) :
    scEval (scOf (bitwiseNotCircuit m) (bitwiseNotCircuit_numInputs m) (bitwiseNotCircuit_numOutputs m)) x o =
      !(x o) := by
  dsimp only [scEval, scOf]
  rw [bitwiseNotCircuit_eval]

private lemma scEval_and1_rfl (x : Fin (bitwiseOpCircuit 1 true).numInputs → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 true) rfl (bitwiseOpCircuit_numOutputs 1 true)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]
  rw [bitwiseOpCircuit_eval]
  rfl

private lemma scEval_treeOr (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k true)
      (balancedBoolTreeCircuit_numInputs k true) (balancedBoolTreeCircuit_numOutputs k true)) x ⟨0, by decide⟩ = true ↔
      ∃ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]
  rw [balancedBoolTreeCircuit_eval]
  simp only [↓reduceIte]
  exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k true)⟩, hj⟩,
         fun ⟨j, hj⟩ => ⟨⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩, hj⟩⟩

private lemma scEval_treeAnd (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k false)
      (balancedBoolTreeCircuit_numInputs k false) (balancedBoolTreeCircuit_numOutputs k false)) x ⟨0, by decide⟩ = true ↔
      ∀ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]
  rw [balancedBoolTreeCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h j => h ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩,
         fun h j => h ⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k false)⟩⟩

private lemma scEval_intMatMul (r c k b : ℕ) (hb : 2 ≤ b)
    (A : Matrix (Fin r) (Fin k) ℤ) (B : Matrix (Fin k) (Fin c) ℤ)
    (x : Fin ((r * k + k * c) * b) → Bool)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * k + j.1) * b + bit.1,
      lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩) = A i j)
    (hB : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨r * k * b + (i.1 * c + j.1) * b + bit.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
      calc r * k * b + (i.1 * c + j.1) * b + bit.1
          = r * k * b + ((i.1 * c + j.1) * b + bit.1) := by ring
        _ < r * k * b + (k * c) * b := Nat.add_lt_add_left h1 _
        _ = (r * k + k * c) * b := by ring⟩) = B i j)
    (i : Fin r) (j : Fin c) :
    bitsToInt (fun bit : Fin (2 * b + Nat.log 2 (k + 1) + 2) =>
      scEval (scOf (intMatMulCircuit r c k b)
        (intMatMulCircuit_numInputs r c k b) (intMatMulCircuit_numOutputs r c k b)) x
        ⟨(i.1 * c + j.1) * (2 * b + Nat.log 2 (k + 1) + 2) + bit.1,
          mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = (A * B) i j :=
  intMatMulCircuit_eval r c k b A B x hb hA hB i j

private lemma scEval_berkowitz (n b : ℕ) (hb : 2 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) :
    scEval (scOf (berkowitzDetNeZeroCircuit n b)
      (berkowitzDetNeZeroCircuit_numInputs n b) (berkowitzDetNeZeroCircuit_numOutputs n b)) x ⟨0, by decide⟩ = true ↔
      A.det ≠ 0 :=
  berkowitzDetNeZeroCircuit_correct_and_uniform.1 n b A x hb hA

private lemma gram_det_ne_zero_col_scale {d m : ℕ}
    (U_int : Matrix (Fin d) (Fin m) ℤ) (U : Matrix (Fin d) (Fin m) ℚ)
    (Q : Fin m → ℤ) (hQ : ∀ j, 1 ≤ Q j)
    (hU : ∀ r j, (U_int r j : ℚ) = (Q j : ℚ) * U r j) :
    (U_int * U_intᵀ).det ≠ 0 ↔ (U * Uᵀ).det ≠ 0 := by
  let U_intQ : Matrix (Fin d) (Fin m) ℚ := U_int.map (Int.cast : ℤ → ℚ)
  have hcast : ((U_int * U_intᵀ).det : ℚ) = (U_intQ * U_intQᵀ).det := by
    have h := (Int.castRingHom ℚ).map_det (U_int * U_intᵀ)
    change ((U_int * U_intᵀ).det : ℚ) = ((U_int * U_intᵀ).map (Int.castRingHom ℚ)).det at h
    rw [h]
    congr 1
    ext r c
    simp [U_intQ, Matrix.mul_apply]
  have hZ_iff_Q : (U_int * U_intᵀ).det ≠ 0 ↔ (U_intQ * U_intQᵀ).det ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℚ), hcast]
  rw [hZ_iff_Q, gram_det_ne_zero_iff_span_top U_intQ, gram_det_ne_zero_iff_span_top U]
  have hspan_eq :
      Submodule.span ℝ (Set.range fun j : Fin m => fun r : Fin d => (U_intQ r j : ℝ)) =
      Submodule.span ℝ (Set.range fun j : Fin m => fun r : Fin d => (U r j : ℝ)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hcol : (fun r : Fin d => (U_intQ r j : ℝ)) = (Q j : ℝ) • (fun r : Fin d => (U r j : ℝ)) := by
        ext r
        simp only [U_intQ, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, hU r j, Rat.cast_mul,
          Rat.cast_intCast]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      have hQj_ne : (Q j : ℝ) ≠ 0 := by
        have h1 : (1 : ℝ) ≤ (Q j : ℝ) := by exact_mod_cast hQ j
        linarith
      have hcol : (fun r : Fin d => (U r j : ℝ)) = (Q j : ℝ)⁻¹ • (fun r : Fin d => (U_intQ r j : ℝ)) := by
        ext r
        simp only [U_intQ, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
        rw [hU r j, Rat.cast_mul, Rat.cast_intCast, ← mul_assoc, inv_mul_cancel₀ hQj_ne, one_mul]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspan_eq]

private lemma gram_det_ne_zero_row_scale {d m : ℕ}
    (F_int : Matrix (Fin m) (Fin d) ℤ) (F : Matrix (Fin m) (Fin d) ℚ)
    (Q : Fin m → ℤ) (hQ : ∀ i, 1 ≤ Q i)
    (hF : ∀ i c, (F_int i c : ℚ) = (Q i : ℚ) * F i c) :
    (F_intᵀ * F_int).det ≠ 0 ↔ (Fᵀ * F).det ≠ 0 := by
  let F_intQ : Matrix (Fin m) (Fin d) ℚ := F_int.map (Int.cast : ℤ → ℚ)
  have hcast : ((F_intᵀ * F_int).det : ℚ) = (F_intQᵀ * F_intQ).det := by
    have h := (Int.castRingHom ℚ).map_det (F_intᵀ * F_int)
    change ((F_intᵀ * F_int).det : ℚ) = ((F_intᵀ * F_int).map (Int.castRingHom ℚ)).det at h
    rw [h]
    congr 1
    ext r c
    simp [F_intQ, Matrix.mul_apply]
  have hZ_iff_Q : (F_intᵀ * F_int).det ≠ 0 ↔ (F_intQᵀ * F_intQ).det ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℚ), hcast]
  rw [hZ_iff_Q, gram_det_ne_zero_iff_sep F_intQ, gram_det_ne_zero_iff_sep F]
  have hrow : ∀ (x : Fin d → ℝ) (i : Fin m),
      (∑ c : Fin d, (F_intQ i c : ℝ) * x c = 0) ↔ (∑ c : Fin d, (F i c : ℝ) * x c = 0) := by
    intro x i
    have hQi_ne : (Q i : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) ≤ (Q i : ℝ) := by exact_mod_cast hQ i
      linarith
    have hsum : ∑ c : Fin d, (F_intQ i c : ℝ) * x c = (Q i : ℝ) * ∑ c : Fin d, (F i c : ℝ) * x c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [F_intQ, Matrix.map_apply, hF i c, Rat.cast_mul, Rat.cast_intCast, mul_assoc]
    rw [hsum, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hQi_ne, fun h => Or.inr h⟩
  constructor
  · intro h x hx
    exact h x fun i => (hrow x i).mpr (hx i)
  · intro h x hx
    exact h x fun i => (hrow x i).mp (hx i)

/-! ### Named sub-pieces of the non-degenerate (`d ≠ 1 ∧ m ≠ 0`) branch -/

private def tiHasNonIdSC (d m B : ℕ) : SC (m * d * d * (2 * B + 1)) 1 :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let fOffset := m + d * m * wInt
  let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
  let prepOut := contactOffset + m * m
  let prep : SC ni prepOut := clearDenomStageSC d m B
  let sliceIsId : SC prepOut m :=
    scWire prepOut m fun i => ⟨i.1, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
  let notIsId : SC prepOut m :=
    scPipeDirect sliceIsId
      (scOf (bitwiseNotCircuit m) (bitwiseNotCircuit_numInputs m) (bitwiseNotCircuit_numOutputs m))
  let existsNonId : SC prepOut 1 :=
    scPipeDirect notIsId
      (scOf (balancedBoolTreeCircuit m true)
        (balancedBoolTreeCircuit_numInputs m true)
        (balancedBoolTreeCircuit_numOutputs m true))
  scPipeDirect prep existsNonId

private def tiReachSC (d m B : ℕ) : SC (m * d * d * (2 * B + 1)) ((m + 1) * (m * m)) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let fOffset := m + d * m * wInt
  let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
  let prepOut := contactOffset + m * m
  let prep : SC ni prepOut := clearDenomStageSC d m B
  scPipe prep
    (scOf (boolMatPowBatchCircuit m)
      (boolMatPowBatchCircuit_numInputs m)
      (boolMatPowBatchCircuit_numOutputs m))
    fun i =>
      have hi : i.1 < m * m := i.2
      ⟨contactOffset + i.1, by dsimp only [prepOut]; omega⟩

private def tiPairOkSC (d m B : ℕ) (hm0 : m ≠ 0) (ij : Fin (m * m)) :
    SC (m * d * d * (2 * B + 1)) 1 :=
  let hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let fOffset := m + d * m * wInt
  let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
  let prepOut := contactOffset + m * m
  let prep : SC ni prepOut := clearDenomStageSC d m B
  let withR := scShare prep (tiReachSC d m B)
  let and2SC : SC (bitwiseOpCircuit 1 true).numInputs 1 :=
    scOf (bitwiseOpCircuit 1 true) rfl (bitwiseOpCircuit_numOutputs 1 true)
  let or3SC : SC 3 1 :=
    scOf (balancedBoolTreeCircuit 3 true)
      (balancedBoolTreeCircuit_numInputs 3 true)
      (balancedBoolTreeCircuit_numOutputs 3 true)
  let i := ij.1 / m
  let j := ij.1 % m
  have hi : i < m := div_lt_of_lt_mul_left ij.2
  have hj : j < m := Nat.mod_lt _ hm_pos
  let bothReach : SC ni 1 := scPipe withR and2SC fun b =>
    have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
    if b.1 = 0 then
      have hProd := mul_add_lt_mul_left hi hj
      ⟨prepOut + m * (m * m) + i * m + j, by omega⟩
    else
      have hProd := mul_add_lt_mul_left hj hi
      ⟨prepOut + m * (m * m) + j * m + i, by omega⟩
  let pairIn := scShare prep bothReach
  scPipe pairIn or3SC fun b =>
    if b.1 = 0 then ⟨i, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
    else if b.1 = 1 then ⟨j, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
    else ⟨prepOut, by omega⟩

private def tiAllSCCSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (m * d * d * (2 * B + 1)) 1 :=
  let ni := m * d * d * (2 * B + 1)
  let pairsOkRaw := scArray ni 1 (m * m) (tiPairOkSC d m B hm0)
  let pairsOk : SC ni (m * m) := scCastOut (mul_one (m * m)) pairsOkRaw
  scPipeDirect pairsOk
    (scOf (balancedBoolTreeCircuit (m * m) false)
      (balancedBoolTreeCircuit_numInputs (m * m) false)
      (balancedBoolTreeCircuit_numOutputs (m * m) false))

private def tiGramUSC (d m B : ℕ) :
    SC (m * d * d * (2 * B + 1)) (d * d * (2 * (d * d * B + B + 5) + Nat.log 2 (m + 1) + 2)) :=
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let uOffset := m
  let fOffset := m + d * m * wInt
  let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
  let prepOut := contactOffset + m * m
  let prep : SC ni prepOut := clearDenomStageSC d m B
  let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
  let intMulSC : SC ((d * m + m * d) * wInt) (d * d * wGram) :=
    scOf (intMatMulCircuit d d m wInt)
      (intMatMulCircuit_numInputs d d m wInt)
      (intMatMulCircuit_numOutputs d d m wInt)
  scPipe prep intMulSC fun i =>
    have hi2 : i.1 < d * m * wInt + m * d * wInt :=
      Nat.lt_of_lt_of_eq i.2 (Nat.add_mul (d * m) (m * d) wInt)
    if hi : i.1 < d * m * wInt then
      ⟨uOffset + i.1, by dsimp only [prepOut, contactOffset, fOffset, uOffset]; omega⟩
    else
      let rest := i.1 - d * m * wInt
      let cell := rest / wInt
      let bit := rest % wInt
      let j := cell / d
      let r := cell % d
      if hd0 : d = 0 then False.elim (by simp [hd0] at hi2)
      else
        have hrest : rest < m * d * wInt := by omega
        have hj : j < m := div_div_lt_of_lt_mul3 hrest
        have hr : r < d := Nat.mod_lt _ (Nat.pos_of_ne_zero hd0)
        have hbit : bit < wInt := Nat.mod_lt _ (by dsimp [wInt]; omega)
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hr hj) hbit
        ⟨uOffset + (r * m + j) * wInt + bit,
          by dsimp only [prepOut, contactOffset, fOffset, uOffset]; omega⟩

private def tiDetUSC (d m B : ℕ) : SC (m * d * d * (2 * B + 1)) 1 :=
  let wInt := d * d * B + B + 5
  let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
  let detSC : SC (d * d * wGram) 1 :=
    scOf (berkowitzDetNeZeroCircuit d wGram)
      (berkowitzDetNeZeroCircuit_numInputs d wGram)
      (berkowitzDetNeZeroCircuit_numOutputs d wGram)
  scPipeDirect (tiGramUSC d m B) detSC

private def tiGramFSC (d m B : ℕ) (hm0 : m ≠ 0) :
    SC (m * d * d * (2 * B + 1)) (d * d * (2 * (d * d * B + B + 5) + Nat.log 2 (m + 1) + 2)) :=
  let hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let ni := m * d * d * (2 * B + 1)
  let wInt := d * d * B + B + 5
  let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
  let fOffset := m + d * m * wInt
  let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
  let prepOut := contactOffset + m * m
  let prep : SC ni prepOut := clearDenomStageSC d m B
  let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
  let intMulSC : SC ((d * m + m * d) * wInt) (d * d * wGram) :=
    scOf (intMatMulCircuit d d m wInt)
      (intMatMulCircuit_numInputs d d m wInt)
      (intMatMulCircuit_numOutputs d d m wInt)
  scPipe prep intMulSC fun i =>
    have hi2 : i.1 < d * m * wInt + m * d * wInt :=
      Nat.lt_of_lt_of_eq i.2 (Nat.add_mul (d * m) (m * d) wInt)
    if hi : i.1 < d * m * wInt then
      let cell := i.1 / wInt
      let bit := i.1 % wInt
      let r := cell / m
      let j := cell % m
      have hr : r < d := div_div_lt_of_lt_mul3 hi
      have hj : j < m := Nat.mod_lt _ hm_pos
      have hbit : bit < wInt := Nat.mod_lt _ (by dsimp [wInt]; omega)
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hr) hbit
      ⟨fOffset + (j * d + r) * wInt + bit,
        by dsimp only [prepOut, contactOffset, fOffset]; omega⟩
    else
      let rest := i.1 - d * m * wInt
      have hrest : rest < m * d * wInt := by omega
      ⟨fOffset + rest, by dsimp only [prepOut, contactOffset, fOffset]; omega⟩

private def tiDetFSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (m * d * d * (2 * B + 1)) 1 :=
  let wInt := d * d * B + B + 5
  let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
  let detSC : SC (d * d * wGram) 1 :=
    scOf (berkowitzDetNeZeroCircuit d wGram)
      (berkowitzDetNeZeroCircuit_numInputs d wGram)
      (berkowitzDetNeZeroCircuit_numOutputs d wGram)
  scPipeDirect (tiGramFSC d m B hm0) detSC

private def tiNonDegSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (m * d * d * (2 * B + 1)) 1 :=
  let detBoth := scShare (tiDetUSC d m B) (tiDetFSC d m B hm0)
  let sccDet := scShare (tiAllSCCSC d m B hm0) detBoth
  let all4 := scShare (tiHasNonIdSC d m B) sccDet
  scPipe all4
    (scOf (balancedBoolTreeCircuit 4 false)
      (balancedBoolTreeCircuit_numInputs 4 false)
      (balancedBoolTreeCircuit_numOutputs 4 false))
    fun k => ⟨k.1, by omega⟩

private lemma schemaTestIrreducibleSC_nonDeg (N d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0) :
    schemaTestIrreducibleSC N d m B = tiNonDegSC d m B hm0 := by
  dsimp only [schemaTestIrreducibleSC]
  rw [dif_neg hd1, dif_neg hm0]
  rfl

/-! ### Part 1: Functional Correctness -/

private lemma schemaTestIrreducibleCircuit_eval :
    ∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
      IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
      ∀ (x : Fin (m * d * d * (2 * B + 1)) → Bool),
      (∀ k, x k = (encodePayload d m B P)[k.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        simp only [encodeRatInput, encLen, List.length_append] at hlen
        omega)) →
      letI : NeZero d := ⟨by omega⟩
      let N := encLen d m B
      (schemaTestIrreducibleCircuit N d m B).eval
        (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaTestIrreducibleCircuit_numInputs N d m B)⟩)
        ⟨0, by simp⟩ = testIrreducible P := by
  intro d m B hd hm hB P hvalid hbnd x hx
  have : NeZero d := ⟨by omega⟩
  dsimp only
  let N := encLen d m B
  change scEval (schemaTestIrreducibleSC N d m B) x ⟨0, by decide⟩ = testIrreducible P
  by_cases hd1 : d = 1
  · rw [show schemaTestIrreducibleSC N d m B = scConst (m * d * d * (2 * B + 1)) 1 (fun _ => true) by
      dsimp only [schemaTestIrreducibleSC]; rw [dif_pos hd1]]
    rw [scEval_scConst, testIrreducible, if_pos hd1]
  · have hm0 : m ≠ 0 := by omega
    have hm_pos : 0 < m := by omega
    have hd_pos : 0 < d := by omega
    have hd0 : d ≠ 0 := by omega
    rw [schemaTestIrreducibleSC_nonDeg N d m B hd1 hm0]
    let wInt := d * d * B + B + 5
    let wT := 2 * wInt + Nat.log 2 (d + 1) + 2
    let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
    let uOffset := m
    let fOffset := m + d * m * wInt
    let contactOffset := fOffset + m * d * wInt + m * m * wT + m * m * wT
    let prepOut := contactOffset + m * m
    have hwInt_ge2 : 2 ≤ wInt := by dsimp only [wInt]; omega
    have hwInt_pos : 0 < wInt := by omega
    have hwGram_ge2 : 2 ≤ wGram := by dsimp only [wGram]; omega
    obtain ⟨hQ, _hD, hisId, hU_full, hF_full, _htNum, _htDen, harc⟩ :=
      clearDenomStageCircuit_eval_full d m B hd hm hB P hvalid hbnd x hx
    let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    have hprep_isId : ∀ (i : Fin m) (hi : i.1 < clearDenomOut d m B),
        scEval (clearDenomStageSC d m B) x ⟨i.1, hi⟩ = isIdMat (P i) := fun i hi => hisId i
    have hprep_arc : ∀ (i j : Fin m) (hij : contactOffset + (i.1 * m + j.1) < clearDenomOut d m B),
        scEval (clearDenomStageSC d m B) x ⟨contactOffset + (i.1 * m + j.1), hij⟩ = contactArc P i j := by
      intro i j hij
      refine Eq.trans ?_ (harc i j)
      dsimp only [scEval]
      exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _
        (by dsimp only [contactOffset, fOffset, wInt, wT]; omega)
    -- 1. `tiHasNonIdSC`
    have hHasNonId : scEval (tiHasNonIdSC d m B) x ⟨0, by decide⟩ = true ↔
        ∃ i₀ : Fin m, isIdMat (P i₀) = false := by
      dsimp only [tiHasNonIdSC]
      rw [scEval_scPipeDirect, scEval_scPipeDirect, scEval_treeOr]
      constructor
      · rintro ⟨i₀, hi₀⟩
        rw [scEval_scPipeDirect, scEval_bitwiseNot, scEval_scWire] at hi₀
        have h1 : scEval (clearDenomStageSC d m B) x ⟨i₀.1, by omega⟩ = isIdMat (P i₀) :=
          hprep_isId i₀ _
        rw [h1] at hi₀
        exact ⟨i₀, by cases h : isIdMat (P i₀) <;> simp_all⟩
      · rintro ⟨i₀, hi₀⟩
        refine ⟨i₀, ?_⟩
        rw [scEval_scPipeDirect, scEval_bitwiseNot, scEval_scWire]
        have h1 : scEval (clearDenomStageSC d m B) x ⟨i₀.1, by omega⟩ = isIdMat (P i₀) :=
          hprep_isId i₀ _
        rw [h1, hi₀]; rfl
    -- 2. `tiReachSC`
    have hReach : ∀ i j : Fin m,
        scEval (tiReachSC d m B) x
          ⟨m * (m * m) + i.1 * m + j.1, by
            have h1 := mul_add_lt_mul_left i.2 j.2
            have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            omega⟩ = contactReach P i j := by
      intro i j
      dsimp only [tiReachSC]
      rw [scEval_scPipe]
      have hspec := (boolMatPowBatchCircuit_correct_and_uniform.1 m (contactArc P)
        (fun k : Fin (m * m) => scEval (clearDenomStageSC d m B) x ⟨contactOffset + k.1, by
          have hk := k.2; dsimp only [clearDenomOut, contactOffset, fOffset, wInt, wT]; omega⟩)
        (fun a b => hprep_arc a b _)).2 i j
      exact hspec
    -- 3. `tiAllSCCSC`
    have hAllSCC : scEval (tiAllSCCSC d m B hm0) x ⟨0, by decide⟩ = true ↔
        ∀ i j : Fin m, isIdMat (P i) = false → isIdMat (P j) = false → contactReach P i j = true := by
      dsimp only [tiAllSCCSC]
      rw [scEval_scPipeDirect, scEval_treeAnd]
      have hpair : ∀ ij : Fin (m * m),
          scEval (tiPairOkSC d m B hm0 ij) x ⟨0, by decide⟩ = true ↔
            let i : Fin m := ⟨ij.1 / m, div_lt_of_lt_mul_left ij.2⟩
            let j : Fin m := ⟨ij.1 % m, Nat.mod_lt _ hm_pos⟩
            isIdMat (P i) = true ∨ isIdMat (P j) = true ∨
              (contactReach P i j = true ∧ contactReach P j i = true) := by
        intro ij
        let i : Fin m := ⟨ij.1 / m, div_lt_of_lt_mul_left ij.2⟩
        let j : Fin m := ⟨ij.1 % m, Nat.mod_lt _ hm_pos⟩
        dsimp only [tiPairOkSC]
        rw [scEval_scPipe, scEval_treeOr]
        have h0 : ∀ (s : SC (m * d * d * (2 * B + 1)) 1) (h : i.1 < clearDenomOut d m B + 1),
            scEval (scShare (clearDenomStageSC d m B) s) x ⟨i.1, h⟩ = isIdMat (P i) := by
          intro s h
          rw [scEval_scShare, dif_pos (by dsimp only [clearDenomOut]; omega)]
          exact hprep_isId i _
        have h1 : ∀ (s : SC (m * d * d * (2 * B + 1)) 1) (h : j.1 < clearDenomOut d m B + 1),
            scEval (scShare (clearDenomStageSC d m B) s) x ⟨j.1, h⟩ = isIdMat (P j) := by
          intro s h
          rw [scEval_scShare, dif_pos (by dsimp only [clearDenomOut]; omega)]
          exact hprep_isId j _
        let bothReach : SC (m * d * d * (2 * B + 1)) 1 :=
          scPipe (scShare (clearDenomStageSC d m B) (tiReachSC d m B))
            (scOf (bitwiseOpCircuit 1 true) rfl (bitwiseOpCircuit_numOutputs 1 true)) fun b =>
            have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            if b.1 = 0 then
              have hProd := mul_add_lt_mul_left i.2 j.2
              ⟨prepOut + m * (m * m) + i.1 * m + j.1, by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega⟩
            else
              have hProd := mul_add_lt_mul_left j.2 i.2
              ⟨prepOut + m * (m * m) + j.1 * m + i.1, by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega⟩
        have h2 : scEval (scShare (clearDenomStageSC d m B) bothReach) x
            ⟨prepOut, by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega⟩ =
            (contactReach P i j && contactReach P j i) := by
          rw [scEval_scShare, dif_neg (by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega)]
          have hsub0 : prepOut - clearDenomOut d m B = 0 := by
            dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega
          have hpipe : scEval bothReach x ⟨prepOut - clearDenomOut d m B, by omega⟩ =
              scEval bothReach x ⟨0, by decide⟩ := congrArg (scEval bothReach x) (Fin.ext hsub0)
          rw [hpipe]
          dsimp only [bothReach]
          rw [scEval_scPipe, scEval_and1_rfl]
          simp only [↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
          rw [scEval_scShare, dif_neg (by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega)]
          rw [scEval_scShare, dif_neg (by dsimp only [prepOut, contactOffset, fOffset, wInt, wT, clearDenomOut]; omega)]
          have hpo_eq : prepOut = clearDenomOut d m B := rfl
          have ha : scEval (tiReachSC d m B) x
              ⟨prepOut + m * (m * m) + i.1 * m + j.1 - clearDenomOut d m B, by
                have h1' := mul_add_lt_mul_left i.2 j.2
                have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
                rw [hpo_eq]; omega⟩ =
              contactReach P i j := by
            refine Eq.trans (congrArg (scEval (tiReachSC d m B) x) (Fin.ext ?_)) (hReach i j)
            dsimp only; rw [hpo_eq]; omega
          have hb : scEval (tiReachSC d m B) x
              ⟨prepOut + m * (m * m) + j.1 * m + i.1 - clearDenomOut d m B, by
                have h1' := mul_add_lt_mul_left j.2 i.2
                have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
                rw [hpo_eq]; omega⟩ =
              contactReach P j i := by
            refine Eq.trans (congrArg (scEval (tiReachSC d m B) x) (Fin.ext ?_)) (hReach j i)
            dsimp only; rw [hpo_eq]; omega
          rw [ha, hb]
        constructor
        · rintro ⟨b, hb⟩
          fin_cases b
          · left; simpa only [↓reduceIte] using (h0 _ _).symm.trans hb
          · right; left; simpa only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte] using (h1 _ _).symm.trans hb
          · right; right
            have hb' : (contactReach P i j && contactReach P j i) = true := by
              simpa only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] using h2.symm.trans hb
            exact (Bool.and_eq_true _ _).mp hb'
        · rintro (hi | hj | ⟨hij, hji⟩)
          · exact ⟨⟨0, by decide⟩, by simpa only [↓reduceIte] using (h0 _ _).trans hi⟩
          · exact ⟨⟨1, by decide⟩, by simpa only [show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte] using (h1 _ _).trans hj⟩
          · exact ⟨⟨2, by decide⟩, by
              simpa only [show ¬ (2 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte] using
                h2.trans ((Bool.and_eq_true _ _).mpr ⟨hij, hji⟩)⟩
      constructor
      · intro h i j hi hj
        have hij := h ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩
        rw [scEval_scCastOut, scEval_scArray_one, hpair] at hij
        have hdiv : (i.1 * m + j.1) / m = i.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt j.2, zero_add]
        have hmod : (i.1 * m + j.1) % m = j.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
        have hi_eq : (⟨(i.1 * m + j.1) / m, div_lt_of_lt_mul_left (mul_add_lt_mul_left i.2 j.2)⟩ : Fin m) = i :=
          Fin.ext hdiv
        have hj_eq : (⟨(i.1 * m + j.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j :=
          Fin.ext hmod
        dsimp only at hij
        rw [hi_eq, hj_eq, hi, hj] at hij
        rcases hij with h1 | h2 | ⟨h3, _⟩
        · exact Bool.noConfusion h1
        · exact Bool.noConfusion h2
        · exact h3
      · intro h ij
        rw [scEval_scCastOut, scEval_scArray_one, hpair]
        dsimp only
        let i : Fin m := ⟨ij.1 / m, div_lt_of_lt_mul_left ij.2⟩
        let j : Fin m := ⟨ij.1 % m, Nat.mod_lt _ hm_pos⟩
        change isIdMat (P i) = true ∨ isIdMat (P j) = true ∨
          (contactReach P i j = true ∧ contactReach P j i = true)
        cases hi : isIdMat (P i)
        · cases hj : isIdMat (P j)
          · exact Or.inr (Or.inr ⟨h i j hi hj, h j i hj hi⟩)
          · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
    -- 4. `tiDetUSC`
    let U_int : Matrix (Fin d) (Fin m) ℤ := fun r j =>
      bitsToInt (fun b : Fin wInt =>
        scEval (clearDenomStageSC d m B) x ⟨uOffset + (r.1 * m + j.1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) b.2
          dsimp only [clearDenomOut, uOffset, wInt] at h1 ⊢; omega⟩)
    have hDetU : scEval (tiDetUSC d m B) x ⟨0, by decide⟩ = true ↔
        (U_mat P * (U_mat P)ᵀ).det ≠ 0 := by
      have hgramU : ∀ (r₁ r₂ : Fin d),
          bitsToInt (fun bit : Fin wGram =>
            scEval (tiGramUSC d m B) x ⟨(r₁.1 * d + r₂.1) * wGram + bit.1,
              mul_add_lt_mul_left (mul_add_lt_mul_left r₁.2 r₂.2) bit.2⟩) = (U_int * U_intᵀ) r₁ r₂ := by
        intro r₁ r₂
        dsimp only [tiGramUSC]
        simp_rw [scEval_scPipe]
        refine scEval_intMatMul d d m wInt hwInt_ge2 U_int U_intᵀ _ ?_ ?_ r₁ r₂
        · intro r j
          dsimp only [U_int]
          refine congrArg bitsToInt (funext fun bit => ?_)
          rw [dif_pos (mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) bit.2)]
          exact congrArg (scEval (clearDenomStageSC d m B) x) (Fin.ext (by dsimp only [uOffset, wInt]; omega))
        · intro j r
          rw [Matrix.transpose_apply]
          dsimp only [U_int]
          refine congrArg bitsToInt (funext fun bit => ?_)
          rw [dif_neg (by dsimp only [wInt]; omega)]
          rw [dif_neg hd0]
          have hrest : d * m * wInt + (j.1 * d + r.1) * wInt + bit.1 - d * m * wInt =
              (j.1 * d + r.1) * wInt + bit.1 := by omega
          have hcell : ((j.1 * d + r.1) * wInt + bit.1) / wInt = j.1 * d + r.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt bit.2, zero_add]
          have hbit_eq : ((j.1 * d + r.1) * wInt + bit.1) % wInt = bit.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
          have hj_eq : (j.1 * d + r.1) / d = j.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt r.2, zero_add]
          have hr_eq : (j.1 * d + r.1) % d = r.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
          refine congrArg (scEval (clearDenomStageSC d m B) x) (Fin.ext ?_)
          change m + ((((d * m * wInt + (j.1 * d + r.1) * wInt + bit.1 - d * m * wInt) / wInt) % d) * m +
              ((d * m * wInt + (j.1 * d + r.1) * wInt + bit.1 - d * m * wInt) / wInt) / d) * wInt +
              (d * m * wInt + (j.1 * d + r.1) * wInt + bit.1 - d * m * wInt) % wInt =
            m + (r.1 * m + j.1) * wInt + bit.1
          rw [hrest, hcell, hbit_eq, hj_eq, hr_eq]
      dsimp only [tiDetUSC]
      rw [scEval_scPipeDirect]
      refine Iff.trans (scEval_berkowitz d wGram hwGram_ge2 (U_int * U_intᵀ) _ hgramU) ?_
      exact gram_det_ne_zero_col_scale U_int (U_mat P) Q hQ (fun r j => (hU_full r j).1)
    -- 5. `tiDetFSC`
    let F_int : Matrix (Fin m) (Fin d) ℤ := fun i c =>
      bitsToInt (fun b : Fin wInt =>
        scEval (clearDenomStageSC d m B) x ⟨fOffset + (i.1 * d + c.1) * wInt + b.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 c.2) b.2
          dsimp only [clearDenomOut, fOffset, wInt] at h1 ⊢; omega⟩)
    have hDetF : scEval (tiDetFSC d m B hm0) x ⟨0, by decide⟩ = true ↔
        ((F_mat P)ᵀ * F_mat P).det ≠ 0 := by
      have hgramF : ∀ (r₁ r₂ : Fin d),
          bitsToInt (fun bit : Fin wGram =>
            scEval (tiGramFSC d m B hm0) x ⟨(r₁.1 * d + r₂.1) * wGram + bit.1,
              mul_add_lt_mul_left (mul_add_lt_mul_left r₁.2 r₂.2) bit.2⟩) = (F_intᵀ * F_int) r₁ r₂ := by
        intro r₁ r₂
        dsimp only [tiGramFSC]
        simp_rw [scEval_scPipe]
        refine scEval_intMatMul d d m wInt hwInt_ge2 F_intᵀ F_int _ ?_ ?_ r₁ r₂
        · intro r j
          rw [Matrix.transpose_apply]
          dsimp only [F_int]
          refine congrArg bitsToInt (funext fun bit => ?_)
          rw [dif_pos (mul_add_lt_mul_left (mul_add_lt_mul_left r.2 j.2) bit.2)]
          have hcell : ((r.1 * m + j.1) * wInt + bit.1) / wInt = r.1 * m + j.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwInt_pos, Nat.div_eq_of_lt bit.2, zero_add]
          have hbit_eq : ((r.1 * m + j.1) * wInt + bit.1) % wInt = bit.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bit.2]
          have hr_eq : (r.1 * m + j.1) / m = r.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt j.2, zero_add]
          have hj_eq : (r.1 * m + j.1) % m = j.1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
          refine congrArg (scEval (clearDenomStageSC d m B) x) (Fin.ext ?_)
          change fOffset + ((((r.1 * m + j.1) * wInt + bit.1) / wInt % m) * d +
              ((r.1 * m + j.1) * wInt + bit.1) / wInt / m) * wInt +
              ((r.1 * m + j.1) * wInt + bit.1) % wInt =
            fOffset + (j.1 * d + r.1) * wInt + bit.1
          rw [hcell, hbit_eq, hr_eq, hj_eq]
        · intro j c
          dsimp only [F_int]
          refine congrArg bitsToInt (funext fun bit => ?_)
          rw [dif_neg (by dsimp only [wInt]; omega)]
          exact congrArg (scEval (clearDenomStageSC d m B) x) (Fin.ext (by dsimp only [fOffset, wInt]; omega))
      dsimp only [tiDetFSC]
      rw [scEval_scPipeDirect]
      refine Iff.trans (scEval_berkowitz d wGram hwGram_ge2 (F_intᵀ * F_int) _ hgramF) ?_
      exact gram_det_ne_zero_row_scale F_int (F_mat P) Q hQ (fun i c => (hF_full i c).1)
    -- 6. Combine the 4 conditions
    apply Bool.eq_iff_iff.mpr
    dsimp only [tiNonDegSC]
    rw [scEval_scPipe, scEval_treeAnd, testIrreducible, if_neg hd1]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      have h0 := hall ⟨0, by decide⟩
      have h1 := hall ⟨1, by decide⟩
      have h2 := hall ⟨2, by decide⟩
      have h3 := hall ⟨3, by decide⟩
      simp only [scEval_scShare, show (0 : ℕ) < 1 by decide, show ¬ (1 : ℕ) < 1 by decide,
        show ¬ (2 : ℕ) < 1 by decide, show ¬ (3 : ℕ) < 1 by decide, ↓reduceDIte] at h0 h1 h2 h3
      exact ⟨⟨⟨hHasNonId.mp h0, hAllSCC.mp h1⟩, hDetU.mp h2⟩, hDetF.mp h3⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ k
      fin_cases k
      · simpa only [scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte] using hHasNonId.mpr h0
      · simpa only [scEval_scShare, show ¬ (1 : ℕ) < 1 by decide, show (0 : ℕ) < 1 by decide, ↓reduceDIte] using hAllSCC.mpr h1
      · simpa only [scEval_scShare, show ¬ (2 : ℕ) < 1 by decide, show ¬ (1 : ℕ) < 1 by decide, show (0 : ℕ) < 1 by decide, ↓reduceDIte] using hDetU.mpr h2
      · simpa only [scEval_scShare, show ¬ (3 : ℕ) < 1 by decide, show ¬ (2 : ℕ) < 1 by decide, show ¬ (1 : ℕ) < 1 by decide, ↓reduceDIte] using hDetF.mpr h3

/-! ### Part 2: Parameterized Logspace Uniformity -/

private def tiNZ (x : ℕ) : ℕ := if x = 0 then 1 else x

private lemma tiNZ_ne_zero (x : ℕ) : tiNZ x ≠ 0 := by
  dsimp only [tiNZ]; split_ifs <;> omega

private lemma tiNZ_pos (x : ℕ) : 0 < tiNZ x :=
  Nat.pos_of_ne_zero (tiNZ_ne_zero x)

private lemma tiNZ_eq_self {x : ℕ} (hx : x ≠ 0) : tiNZ x = x := by
  dsimp only [tiNZ]; rw [if_neg hx]

private def tiFin (x n : ℕ) (hn : 0 < n) : Fin n :=
  if h : x < n then ⟨x, h⟩ else ⟨0, hn⟩

private lemma tiFin_val {x n : ℕ} (hn : 0 < n) :
    (tiFin x n hn).1 = if x < n then x else 0 := by
  dsimp only [tiFin]; split_ifs <;> rfl

private lemma tiFin_of_lt {x n : ℕ} (hn : 0 < n) (h : x < n) :
    tiFin x n hn = ⟨x, h⟩ := by
  dsimp only [tiFin]; rw [dif_pos h]

private lemma ls_tiNZ {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ} (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n p => tiNZ (f n p)) :=
  ls_ite0 hf hf (ls_const 1)

private lemma ls_tiFin {k : ℕ} {x bound : ℕ → (Fin k → ℕ) → ℕ}
    (hpos : ∀ n p, 0 < bound n p)
    (hx : IsLogspaceComputableFn k x) (hb : IsLogspaceComputableFn k bound) :
    IsLogspaceComputableFn k (fun n p => (tiFin (x n p) (bound n p) (hpos n p)).1) :=
  isLogspaceComputableFn_congr (fun n p => tiFin_val (hpos n p))
    (isLogspaceComputableFn_ifLt x bound x (fun _ _ => 0) hx hb hx (ls_const 0))

private lemma hasParamDirectCircuitGen_weakenLast_ti {k : ℕ} {C : ℕ → (Fin k → ℕ) → BoolCircuit}
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen (k + 1) (fun n q => C n (fun j => q j.castSucc)) :=
  hasParamDirectCircuitGen_compVec C hC (fun j _ q => q j.castSucc) (fun j => ls_proj j.castSucc)

private lemma scOf_hasParamDirectGen_ti {k : ℕ} {ni no : ℕ → (Fin k → ℕ) → ℕ}
    (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hIn : ∀ n p, (C n p).numInputs = ni n p)
    (hOut : ∀ n p, (C n p).numOutputs = no n p)
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen k (fun n p => (scOf (C n p) (hIn n p) (hOut n p)).c) := hC

private lemma scCastOut_hasParamDirectGen_ti {k : ℕ} {ni no no' : ℕ → (Fin k → ℕ) → ℕ}
    (ho : ∀ n p, no n p = no' n p) (a : ∀ n p, SC (ni n p) (no n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scCastOut (ho n p) (a n p)).c) := ha

private lemma scArray_hasParamDirectGen_clamped_ti {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (hcnt_pos : ∀ n p, 0 < cnt n p)
    (f : ∀ n p, Fin (cnt n p) → SC (ni n p) (ho n p))
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hf : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p : Fin k → ℕ := fun j => q j.castSucc
      (f n p (tiFin (q (Fin.last k)) (cnt n p) (hcnt_pos n p))).c)) :
    HasParamDirectCircuitGen k (fun n p => (scArray (ni n p) (ho n p) (cnt n p) (f n p)).c) := by
  refine scArray_hasParamDirectGen ni ho cnt f _ hni hho hcnt hf fun n p i => ?_
  have hgen : ∀ (p' : Fin k → ℕ) (_ : p' = p) (x' : ℕ) (_ : x' = i.1),
      (f n p' (tiFin x' (cnt n p') (hcnt_pos n p'))).c = (f n p i).c := by
    rintro _ rfl _ rfl
    rw [tiFin_of_lt (hcnt_pos n _) i.2]
  exact hgen _ (funext fun j => Fin.snoc_castSucc _ _ j) _ (Fin.snoc_last _ _)

private lemma tiPrep_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (clearDenomStageSC (p 0) (tiNZ (p 1)) (p 2)).c) :=
  clearDenomStageCircuit_hasParamDirectGen_param
    (fun _ p => p 0) (fun _ p => tiNZ (p 1)) (fun _ p => p 2)
    (ls_proj 0) (ls_tiNZ (ls_proj 1)) (ls_proj 2)

private lemma tiHasNonId_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (tiHasNonIdSC (p 0) (tiNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => 2 * wInt3 n p + Nat.log 2 (d3 n p + 1) + 2
  let prepOut3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p =>
    m3 n p + d3 n p * m3 n p * wInt3 n p + m3 n p * d3 n p * wInt3 n p +
      m3 n p * m3 n p * wT3 n p + m3 n p * m3 n p * wT3 n p + m3 n p * m3 n p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hprepOut3 : IsLogspaceComputableFn 3 prepOut3 :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm3
      (ls_mul (ls_mul hd3 hm3) hwInt3))
      (ls_mul (ls_mul hm3 hd3) hwInt3))
      (ls_mul (ls_mul hm3 hm3) hwT3))
      (ls_mul (ls_mul hm3 hm3) hwT3))
      (ls_mul hm3 hm3)
  dsimp only [tiHasNonIdSC]
  refine scPipeDirect_hasParamDirectGen _ _ tiPrep_hasParamDirectGen_3 ?_
  refine scPipeDirect_hasParamDirectGen _ _ ?_
    (scOf_hasParamDirectGen_ti _ (fun _ _ => balancedBoolTreeCircuit_numInputs _ true)
      (fun _ _ => balancedBoolTreeCircuit_numOutputs _ true)
      (balancedBoolTreeCircuit_hasParamDirectGen m3 true hm3))
  refine scPipeDirect_hasParamDirectGen _ _ ?_
    (scOf_hasParamDirectGen_ti _ (fun _ _ => bitwiseNotCircuit_numInputs _)
      (fun _ _ => bitwiseNotCircuit_numOutputs _)
      (bitwiseNotCircuit_hasParamDirectGen m3 hm3))
  refine wirePermCircuit_hasParamDirectGen prepOut3 m3 _ hprepOut3 hm3 ?_
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [m3]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 3)) (isLogspaceComputableFn_weakenLast hm3)
      (ls_proj (Fin.last 3)) (ls_const 0))

private lemma tiReach_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (tiReachSC (p 0) (tiNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => 2 * wInt3 n p + Nat.log 2 (d3 n p + 1) + 2
  let contactOff3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p =>
    m3 n p + d3 n p * m3 n p * wInt3 n p + m3 n p * d3 n p * wInt3 n p +
      m3 n p * m3 n p * wT3 n p + m3 n p * m3 n p * wT3 n p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hco3 : IsLogspaceComputableFn 3 contactOff3 :=
    ls_add (ls_add (ls_add (ls_add hm3
      (ls_mul (ls_mul hd3 hm3) hwInt3))
      (ls_mul (ls_mul hm3 hd3) hwInt3))
      (ls_mul (ls_mul hm3 hm3) hwT3))
      (ls_mul (ls_mul hm3 hm3) hwT3)
  dsimp only [tiReachSC]
  refine scPipe_hasParamDirectGen _ _ _ tiPrep_hasParamDirectGen_3
    (scOf_hasParamDirectGen_ti _ (fun _ _ => boolMatPowBatchCircuit_numInputs _)
      (fun _ _ => boolMatPowBatchCircuit_numOutputs _)
      (boolMatPowBatchCircuit_hasParamDirectGen_param m3 hm3)) ?_
  have hmW := isLogspaceComputableFn_weakenLast hm3
  have hcoW := isLogspaceComputableFn_weakenLast hco3
  have hk := ls_proj (Fin.last 3)
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d3, m3, B3, wInt3, wT3, contactOff3]; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ hk (ls_mul hmW hmW) (ls_add hcoW hk) (ls_const 0))

private lemma tiPairOk_hasParamDirectGen_4 :
    HasParamDirectCircuitGen 4 (fun _ q =>
      let p : Fin 3 → ℕ := fun j => q j.castSucc
      (tiPairOkSC (p 0) (tiNZ (p 1)) (p 2) (tiNZ_ne_zero (p 1))
        (tiFin (q (Fin.last 3)) (tiNZ (p 1) * tiNZ (p 1))
          (Nat.mul_pos (tiNZ_pos (p 1)) (tiNZ_pos (p 1))))).c) := by
  let d4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (0 : Fin 3).castSucc
  let m4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => tiNZ (q (1 : Fin 3).castSucc)
  let B4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (2 : Fin 3).castSucc
  let mm4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => m4 n q * m4 n q
  let wInt4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => d4 n q * d4 n q * B4 n q + B4 n q + 5
  let wT4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => 2 * wInt4 n q + Nat.log 2 (d4 n q + 1) + 2
  let prepOut4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q =>
    m4 n q + d4 n q * m4 n q * wInt4 n q + m4 n q * d4 n q * wInt4 n q +
      m4 n q * m4 n q * wT4 n q + m4 n q * m4 n q * wT4 n q + m4 n q * m4 n q
  let ij4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q =>
    (tiFin (q (Fin.last 3)) (mm4 n q)
      (Nat.mul_pos (tiNZ_pos (q (1 : Fin 3).castSucc)) (tiNZ_pos (q (1 : Fin 3).castSucc)))).1
  have hd4 : IsLogspaceComputableFn 4 d4 := ls_proj (0 : Fin 3).castSucc
  have hm4 : IsLogspaceComputableFn 4 m4 := ls_tiNZ (ls_proj (1 : Fin 3).castSucc)
  have hB4 : IsLogspaceComputableFn 4 B4 := ls_proj (2 : Fin 3).castSucc
  have hmm4 : IsLogspaceComputableFn 4 mm4 := ls_mul hm4 hm4
  have hwInt4 : IsLogspaceComputableFn 4 wInt4 :=
    ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
  have hwT4 : IsLogspaceComputableFn 4 wT4 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
  have hprepOut4 : IsLogspaceComputableFn 4 prepOut4 :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm4
      (ls_mul (ls_mul hd4 hm4) hwInt4))
      (ls_mul (ls_mul hm4 hd4) hwInt4))
      (ls_mul (ls_mul hm4 hm4) hwT4))
      (ls_mul (ls_mul hm4 hm4) hwT4))
      (ls_mul hm4 hm4)
  have hij4 : IsLogspaceComputableFn 4 ij4 :=
    ls_tiFin (fun _ q => Nat.mul_pos (tiNZ_pos (q (1 : Fin 3).castSucc)) (tiNZ_pos (q (1 : Fin 3).castSucc)))
      (ls_proj (Fin.last 3)) hmm4
  have hprep4 := hasParamDirectCircuitGen_weakenLast_ti tiPrep_hasParamDirectGen_3
  have hreach4 := hasParamDirectCircuitGen_weakenLast_ti tiReach_hasParamDirectGen_3
  dsimp only [tiPairOkSC]
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ hprep4 ?_)
    (scOf_hasParamDirectGen_ti _ (fun _ _ => balancedBoolTreeCircuit_numInputs 3 true)
      (fun _ _ => balancedBoolTreeCircuit_numOutputs 3 true)
      (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) true (ls_const 3))) ?_
  · refine scPipe_hasParamDirectGen _ _ _
      (scShare_hasParamDirectGen _ _ hprep4 hreach4)
      (scOf_hasParamDirectGen_ti _ (fun _ _ => rfl) (fun _ _ => bitwiseOpCircuit_numOutputs 1 true)
        (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))) ?_
    have hmW := isLogspaceComputableFn_weakenLast hm4
    have hpoW := isLogspaceComputableFn_weakenLast hprepOut4
    have hijW := isLogspaceComputableFn_weakenLast hij4
    have hb := ls_proj (Fin.last 4)
    have hiW := ls_div hijW hmW
    have hjW := ls_mod hijW hmW
    have hm3W := ls_mul hmW (ls_mul hmW hmW)
    refine isLogspaceComputableFn_congr (fun _ a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hb (ls_const 2)
        (isLogspaceComputableFn_ifEq _ _ _ _ hb (ls_const 0)
          (ls_add (ls_add (ls_add hpoW hm3W) (ls_mul hiW hmW)) hjW)
          (ls_add (ls_add (ls_add hpoW hm3W) (ls_mul hjW hmW)) hiW))
        (ls_const 0))
    dsimp only [d4, m4, B4, mm4, wInt4, wT4, prepOut4, ij4]
    have hni_eq : (bitwiseOpCircuit 1 true).numInputs = 2 := rfl
    by_cases h1 : a (Fin.last 4) < 2
    · rw [if_pos h1, dif_pos (hni_eq.symm ▸ h1)]
      split_ifs <;> rfl
    · rw [if_neg h1, dif_neg (hni_eq.symm ▸ h1)]
  · have hmW := isLogspaceComputableFn_weakenLast hm4
    have hpoW := isLogspaceComputableFn_weakenLast hprepOut4
    have hijW := isLogspaceComputableFn_weakenLast hij4
    have hb := ls_proj (Fin.last 4)
    have hiW := ls_div hijW hmW
    have hjW := ls_mod hijW hmW
    refine isLogspaceComputableFn_congr (fun _ a => ?_)
      (isLogspaceComputableFn_ifLt _ _ _ _ hb (ls_const 3)
        (isLogspaceComputableFn_ifEq _ _ _ _ hb (ls_const 0) hiW
          (isLogspaceComputableFn_ifEq _ _ _ _ hb (ls_const 1) hjW hpoW))
        (ls_const 0))
    dsimp only [d4, m4, B4, mm4, wInt4, wT4, prepOut4, ij4]
    by_cases h1 : a (Fin.last 4) < 3
    · rw [if_pos h1, dif_pos h1]
      split_ifs <;> rfl
    · rw [if_neg h1, dif_neg h1]

private lemma tiAllSCC_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (tiAllSCCSC (p 0) (tiNZ (p 1)) (p 2) (tiNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => m3 n p * d3 n p * d3 n p * (2 * B3 n p + 1)
  let mm3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => m3 n p * m3 n p
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hmm3 : IsLogspaceComputableFn 3 mm3 := ls_mul hm3 hm3
  dsimp only [tiAllSCCSC]
  refine scPipeDirect_hasParamDirectGen _ _ ?_
    (scOf_hasParamDirectGen_ti _ (fun _ _ => balancedBoolTreeCircuit_numInputs _ false)
      (fun _ _ => balancedBoolTreeCircuit_numOutputs _ false)
      (balancedBoolTreeCircuit_hasParamDirectGen mm3 false hmm3))
  exact scCastOut_hasParamDirectGen_ti (fun _ p => mul_one (mm3 0 p)) _
    (scArray_hasParamDirectGen_clamped_ti ni3 (fun _ _ => 1) mm3
      (fun _ p => Nat.mul_pos (tiNZ_pos (p 1)) (tiNZ_pos (p 1))) _
      hni3 (ls_const 1) hmm3 tiPairOk_hasParamDirectGen_4)

private lemma tiGramU_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (tiGramUSC (p 0) (tiNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  dsimp only [tiGramUSC]
  refine scPipe_hasParamDirectGen _ _ _ tiPrep_hasParamDirectGen_3
    (scOf_hasParamDirectGen_ti _ (fun _ _ => intMatMulCircuit_numInputs _ _ _ _)
      (fun _ _ => intMatMulCircuit_numOutputs _ _ _ _)
      (intMatMulCircuit_hasParamDirectGen_param d3 d3 m3 wInt3 hd3 hd3 hm3 hwInt3)) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd3
  have hmW := isLogspaceComputableFn_weakenLast hm3
  have hwW := isLogspaceComputableFn_weakenLast hwInt3
  have hi := ls_proj (Fin.last 3)
  have hdmw := ls_mul (ls_mul hdW hmW) hwW
  have htot := ls_mul (ls_add (ls_mul hdW hmW) (ls_mul hmW hdW)) hwW
  have hrest := ls_sub hi hdmw
  have hcell := ls_div hrest hwW
  have hbit := ls_mod hrest hwW
  have hj := ls_div hcell hdW
  have hr := ls_mod hcell hdW
  refine isLogspaceComputableFn_congr (fun _ a => ?_)
    (isLogspaceComputableFn_ifLt _ _ _ _ hi htot
      (isLogspaceComputableFn_ifLt _ _ _ _ hi hdmw
        (ls_add hmW hi)
        (ls_add (ls_add hmW (ls_mul (ls_add (ls_mul hr hmW) hj) hwW)) hbit))
      (ls_const 0))
  dsimp only [d3, m3, B3, wInt3]
  by_cases h1 : a (Fin.last 3) <
      (a (0 : Fin 3).castSucc * tiNZ (a (1 : Fin 3).castSucc) +
        tiNZ (a (1 : Fin 3).castSucc) * a (0 : Fin 3).castSucc) *
      (a (0 : Fin 3).castSucc * a (0 : Fin 3).castSucc * a (2 : Fin 3).castSucc +
        a (2 : Fin 3).castSucc + 5)
  · rw [if_pos h1, dif_pos h1]
    by_cases h2 : a (Fin.last 3) <
        a (0 : Fin 3).castSucc * tiNZ (a (1 : Fin 3).castSucc) *
        (a (0 : Fin 3).castSucc * a (0 : Fin 3).castSucc * a (2 : Fin 3).castSucc +
          a (2 : Fin 3).castSucc + 5)
    · rw [if_pos h2, dif_pos h2]
    · rw [if_neg h2, dif_neg h2]
      have hd0 : a (0 : Fin 3).castSucc ≠ 0 := by
        intro h0; change a 0 = 0 at h0; simp [h0] at h1
      rw [dif_neg hd0]
  · rw [if_neg h1, dif_neg h1]

private lemma tiDetU_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (tiDetUSC (p 0) (tiNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  let wGram3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => 2 * wInt3 n p + Nat.log 2 (m3 n p + 1) + 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwGram3 : IsLogspaceComputableFn 3 wGram3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hm3 (ls_const 1)))) (ls_const 2)
  dsimp only [tiDetUSC]
  exact scPipeDirect_hasParamDirectGen _ _ tiGramU_hasParamDirectGen_3
    (scOf_hasParamDirectGen_ti _ (fun _ _ => berkowitzDetNeZeroCircuit_numInputs _ _)
      (fun _ _ => berkowitzDetNeZeroCircuit_numOutputs _ _)
      (berkowitzDetNeZeroCircuit_hasParamDirectGen_param d3 wGram3 hd3 hwGram3))

private lemma tiGramF_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (tiGramFSC (p 0) (tiNZ (p 1)) (p 2) (tiNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  dsimp only [tiGramFSC]
  refine scPipe_hasParamDirectGen _ _ _ tiPrep_hasParamDirectGen_3
    (scOf_hasParamDirectGen_ti _ (fun _ _ => intMatMulCircuit_numInputs _ _ _ _)
      (fun _ _ => intMatMulCircuit_numOutputs _ _ _ _)
      (intMatMulCircuit_hasParamDirectGen_param d3 d3 m3 wInt3 hd3 hd3 hm3 hwInt3)) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd3
  have hmW := isLogspaceComputableFn_weakenLast hm3
  have hwW := isLogspaceComputableFn_weakenLast hwInt3
  have hi := ls_proj (Fin.last 3)
  have hdmw := ls_mul (ls_mul hdW hmW) hwW
  have hfOff := ls_add hmW hdmw
  have htot := ls_mul (ls_add (ls_mul hdW hmW) (ls_mul hmW hdW)) hwW
  have hcell := ls_div hi hwW
  have hbit := ls_mod hi hwW
  have hr := ls_div hcell hmW
  have hj := ls_mod hcell hmW
  have hrest := ls_sub hi hdmw
  refine isLogspaceComputableFn_congr (fun _ a => ?_)
    (isLogspaceComputableFn_ifLt _ _ _ _ hi htot
      (isLogspaceComputableFn_ifLt _ _ _ _ hi hdmw
        (ls_add (ls_add hfOff (ls_mul (ls_add (ls_mul hj hdW) hr) hwW)) hbit)
        (ls_add hfOff hrest))
      (ls_const 0))
  dsimp only [d3, m3, B3, wInt3]
  by_cases h1 : a (Fin.last 3) <
      (a (0 : Fin 3).castSucc * tiNZ (a (1 : Fin 3).castSucc) +
        tiNZ (a (1 : Fin 3).castSucc) * a (0 : Fin 3).castSucc) *
      (a (0 : Fin 3).castSucc * a (0 : Fin 3).castSucc * a (2 : Fin 3).castSucc +
        a (2 : Fin 3).castSucc + 5)
  · rw [if_pos h1, dif_pos h1]
    by_cases h2 : a (Fin.last 3) <
        a (0 : Fin 3).castSucc * tiNZ (a (1 : Fin 3).castSucc) *
        (a (0 : Fin 3).castSucc * a (0 : Fin 3).castSucc * a (2 : Fin 3).castSucc +
          a (2 : Fin 3).castSucc + 5)
    · rw [if_pos h2, dif_pos h2]
    · rw [if_neg h2, dif_neg h2]
  · rw [if_neg h1, dif_neg h1]

private lemma tiDetF_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (tiDetFSC (p 0) (tiNZ (p 1)) (p 2) (tiNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => tiNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => d3 n p * d3 n p * B3 n p + B3 n p + 5
  let wGram3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n p => 2 * wInt3 n p + Nat.log 2 (m3 n p + 1) + 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_tiNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwGram3 : IsLogspaceComputableFn 3 wGram3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hm3 (ls_const 1)))) (ls_const 2)
  dsimp only [tiDetFSC]
  exact scPipeDirect_hasParamDirectGen _ _ tiGramF_hasParamDirectGen_3
    (scOf_hasParamDirectGen_ti _ (fun _ _ => berkowitzDetNeZeroCircuit_numInputs _ _)
      (fun _ _ => berkowitzDetNeZeroCircuit_numOutputs _ _)
      (berkowitzDetNeZeroCircuit_hasParamDirectGen_param d3 wGram3 hd3 hwGram3))

private lemma tiNonDeg_hasParamDirectGen_3 :
    HasParamDirectCircuitGen 3 (fun _ p =>
      (tiNonDegSC (p 0) (tiNZ (p 1)) (p 2) (tiNZ_ne_zero (p 1))).c) := by
  dsimp only [tiNonDegSC]
  refine scPipe_hasParamDirectGen _ _ _
    (scShare_hasParamDirectGen _ _ tiHasNonId_hasParamDirectGen_3
      (scShare_hasParamDirectGen _ _ tiAllSCC_hasParamDirectGen_3
        (scShare_hasParamDirectGen _ _ tiDetU_hasParamDirectGen_3 tiDetF_hasParamDirectGen_3)))
    (scOf_hasParamDirectGen_ti _ (fun _ _ => balancedBoolTreeCircuit_numInputs 4 false)
      (fun _ _ => balancedBoolTreeCircuit_numOutputs 4 false)
      (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 4) false (ls_const 4))) ?_
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only; split_ifs <;> rfl)
    (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 3)) (ls_const 4)
      (ls_proj (Fin.last 3)) (ls_const 0))

private lemma schemaTestIrreducibleCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 3 (fun N p => schemaTestIrreducibleCircuit N (p 0) (p 1) (p 2)) := by
  let d0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 1
  let B0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni0 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 1 * p 0 * p 0 * (2 * p 2 + 1)
  have hd0 : IsLogspaceComputableFn 3 d0 := ls_proj 0
  have hm0 : IsLogspaceComputableFn 3 m0 := ls_proj 1
  have hB0 : IsLogspaceComputableFn 3 B0 := ls_proj 2
  have hni0 : IsLogspaceComputableFn 3 ni0 :=
    ls_mul (ls_mul (ls_mul hm0 hd0) hd0) (ls_add (ls_mul (ls_const 2) hB0) (ls_const 1))
  have hconstTrue : HasParamDirectCircuitGen 3 (fun _ p => constCircuit (ni0 0 p) 1 (fun _ => true)) :=
    constCircuit_hasParamDirectGen ni0 (fun _ _ => 1) _ hni0 (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ a => by dsimp only; by_cases h : a (Fin.last 3) < 1 <;> simp)
        (isLogspaceComputableFn_ifLt _ _ _ _ (ls_proj (Fin.last 3)) (ls_const 1) (ls_const 1) (ls_const 0)))
  have hconstFalse : HasParamDirectCircuitGen 3 (fun _ p => constCircuit (ni0 0 p) 1 (fun _ => false)) :=
    constCircuit_hasParamDirectGen ni0 (fun _ _ => 1) _ hni0 (ls_const 1)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; simp) (ls_const 0))
  let condD1 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => if p 0 = 1 then 0 else 1
  have hcondD1 : IsLogspaceComputableFn 3 condD1 :=
    isLogspaceComputableFn_ifEq d0 (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      hd0 (ls_const 1) (ls_const 0) (ls_const 1)
  have hcomb := hasParamDirectCircuitGen_ite condD1 _ _ hcondD1 hconstTrue
    (hasParamDirectCircuitGen_ite m0 _ _ hm0 hconstFalse tiNonDeg_hasParamDirectGen_3)
  refine hasParamDirectCircuitGen_congr (fun N p => ?_) hcomb
  dsimp only [condD1, m0]
  by_cases hd1 : p 0 = 1
  · simp only [hd1, ↓reduceIte]
    dsimp only [schemaTestIrreducibleCircuit, schemaTestIrreducibleSC]
    rw [dif_pos rfl]
    dsimp only [ni0, scConst]
    rw [hd1]
  · simp only [hd1, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    by_cases hm : p 1 = 0
    · rw [if_pos hm]
      dsimp only [schemaTestIrreducibleCircuit, schemaTestIrreducibleSC]
      rw [dif_neg hd1, dif_pos hm]; rfl
    · rw [if_neg hm]
      dsimp only [schemaTestIrreducibleCircuit]
      rw [schemaTestIrreducibleSC_nonDeg N (p 0) (p 1) (p 2) hd1 hm]
      have hcongr : ∀ {m1 m2 : ℕ} (h : m1 = m2) (h1 : m1 ≠ 0) (h2 : m2 ≠ 0),
          (tiNonDegSC (p 0) m1 (p 2) h1).c = (tiNonDegSC (p 0) m2 (p 2) h2).c := by
        rintro _ _ rfl _ _; rfl
      exact hcongr (tiNZ_eq_self hm) (tiNZ_ne_zero (p 1)) hm

/-! ### Part 3: Polynomial Size Bound -/

private lemma schemaTestIrreducibleCircuit_size :
    ∃ pS : Polynomial ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestIrreducibleCircuit N d m B).size ≤ pS.eval N := by
  obtain ⟨pCD, hpCD⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  obtain ⟨pBMP, hpBMP⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.1
  obtain ⟨pMM, hpMM⟩ := intMatMulCircuit_size
  obtain ⟨pDet, hpDet⟩ := berkowitzDetNeZeroCircuit_correct_and_uniform.2.2.1
  let qCD : Polynomial ℕ := pCD.comp (Polynomial.C 3 * Polynomial.X)
  let qMM : Polynomial ℕ := pMM.comp (Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5)
  let qDet : Polynomial ℕ := pDet.comp (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X + Polynomial.C 13)
  let pS : Polynomial ℕ :=
    Polynomial.C 3 * qCD + Polynomial.C 7 * Polynomial.X +
    Polynomial.X ^ 2 * (Polynomial.C 3 * qCD + pBMP + Polynomial.C 24) +
    Polynomial.C 2 * (qMM + qDet) + Polynomial.C 30
  refine ⟨pS, fun N d m B hd hm hB hN => ?_⟩
  have hlen := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 0)
  have hdN : d ≤ N := hN ▸ hlen.2.1
  have hmN : m ≤ N := hN ▸ hlen.2.2.1
  have hBN : B ≤ N := hN ▸ hlen.2.2.2.1
  by_cases hd1 : d = 1
  · dsimp only [schemaTestIrreducibleCircuit, schemaTestIrreducibleSC]
    rw [dif_pos hd1, scConst_size]
    simp only [pS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · have hm0 : m ≠ 0 := by omega
    dsimp only [schemaTestIrreducibleCircuit]
    rw [schemaTestIrreducibleSC_nonDeg N d m B hd1 hm0]
    let wInt := d * d * B + B + 5
    let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
    have hcd : (clearDenomStageSC d m B).c.size ≤ qCD.eval N := by
      dsimp only [qCD]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact le_trans (hpCD d m B) (nat_poly_eval_mono pCD (by omega))
    have hbmp : (boolMatPowBatchCircuit m).size ≤ pBMP.eval N :=
      le_trans (hpBMP m) (nat_poly_eval_mono pBMP hmN)
    have hd2B : d * d * B ≤ N ^ 3 := by
      calc d * d * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hdN hdN) hBN
        _ = N ^ 3 := by ring
    have hwInt : wInt ≤ N ^ 3 + N + 5 := by dsimp only [wInt]; omega
    have hlogm : Nat.log 2 (m + 1) ≤ N + 1 :=
      le_trans (Nat.log_le_self 2 (m + 1)) (by omega)
    have hwGram : wGram ≤ 2 * N ^ 3 + 3 * N + 13 := by dsimp only [wGram]; omega
    have hmm_sz : (intMatMulCircuit d d m wInt).size ≤ qMM.eval N := by
      simp only [qMM, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact le_trans (hpMM d d m wInt) (nat_poly_eval_mono pMM (by omega))
    have hdet_sz : (berkowitzDetNeZeroCircuit d wGram).size ≤ qDet.eval N := by
      simp only [qDet, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      exact le_trans (hpDet d wGram) (nat_poly_eval_mono pDet (by omega))
    have hhasNonId : (tiHasNonIdSC d m B).c.size ≤ qCD.eval N + 7 * N + 4 := by
      dsimp only [tiHasNonIdSC]
      rw [scPipeDirect_size, scPipeDirect_size, scPipeDirect_size, scWire_size]
      dsimp only [scOf]
      have hnot := bitwiseNotCircuit_size m
      have htree := balancedBoolTreeCircuit_size m true
      omega
    have hreach : (tiReachSC d m B).c.size ≤ qCD.eval N + pBMP.eval N := by
      dsimp only [tiReachSC]
      rw [scPipe_size]; dsimp only [scOf]; omega
    have hpair : ∀ ij : Fin (m * m), (tiPairOkSC d m B hm0 ij).c.size ≤ 3 * qCD.eval N + pBMP.eval N + 19 := by
      intro ij
      dsimp only [tiPairOkSC]
      rw [scPipe_size, scShare_size, scPipe_size, scShare_size]
      dsimp only [scOf]
      have hand := bitwiseOpCircuit_size 1 true
      have hor := balancedBoolTreeCircuit_size 3 true
      omega
    have hallSCC : (tiAllSCCSC d m B hm0).c.size ≤ N ^ 2 * (3 * qCD.eval N + pBMP.eval N + 24) + 4 := by
      dsimp only [tiAllSCCSC]
      rw [scPipeDirect_size, scCastOut_size]
      dsimp only [scOf]
      have harr := scArray_size_le _ _ (m * m) (tiPairOkSC d m B hm0)
        (3 * qCD.eval N + pBMP.eval N + 19) hpair
      have htree := balancedBoolTreeCircuit_size (m * m) false
      have hm2 : m * m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hmN hmN
      have hmul : m * m * (3 * qCD.eval N + pBMP.eval N + 19 + 1) ≤
          N ^ 2 * (3 * qCD.eval N + pBMP.eval N + 20) := Nat.mul_le_mul_right _ hm2
      nlinarith
    have hdetU : (tiDetUSC d m B).c.size ≤ qCD.eval N + qMM.eval N + qDet.eval N := by
      dsimp only [tiDetUSC, tiGramUSC]
      rw [scPipeDirect_size, scPipe_size]; dsimp only [scOf]
      dsimp only [wInt, wGram] at hmm_sz hdet_sz; omega
    have hdetF : (tiDetFSC d m B hm0).c.size ≤ qCD.eval N + qMM.eval N + qDet.eval N := by
      dsimp only [tiDetFSC, tiGramFSC]
      rw [scPipeDirect_size, scPipe_size]; dsimp only [scOf]
      dsimp only [wInt, wGram] at hmm_sz hdet_sz; omega
    dsimp only [tiNonDegSC]
    rw [scPipe_size, scShare_size, scShare_size, scShare_size]
    dsimp only [scOf]
    have htree4 := balancedBoolTreeCircuit_size 4 false
    simp only [pS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega

/-! ### Part 4: `O(log² N)` Depth Bound -/

private lemma log2_le_of_lt_pow {N x k : ℕ} (hL : 1 ≤ Nat.log 2 (N + 2))
    (hx : x < (N + 2) ^ k) : Nat.log 2 x ≤ 2 * k * Nat.log 2 (N + 2) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hlt1 : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (N + 2)
    have hpow : (N + 2) ^ k ≤ (2 ^ (Nat.log 2 (N + 2) + 1)) ^ k :=
      Nat.pow_le_pow_left (le_of_lt hlt1) k
    have hxlt : x < 2 ^ (k * (Nat.log 2 (N + 2) + 1)) := by
      calc x < (N + 2) ^ k := hx
        _ ≤ (2 ^ (Nat.log 2 (N + 2) + 1)) ^ k := hpow
        _ = 2 ^ ((Nat.log 2 (N + 2) + 1) * k) := (pow_mul 2 _ k).symm
        _ = 2 ^ (k * (Nat.log 2 (N + 2) + 1)) := by rw [mul_comm]
    have hlog := (Nat.log_lt_iff_lt_pow (by decide) hx0).mpr hxlt
    have hk : k * (Nat.log 2 (N + 2) + 1) ≤ 2 * k * Nat.log 2 (N + 2) := by nlinarith
    omega

private lemma schemaTestIrreducibleCircuit_circuitDepth :
    ∃ dS : ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestIrreducibleCircuit N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cCD, hcCD⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.2
  obtain ⟨cBMP, hcBMP⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.2
  obtain ⟨cMM, hcMM⟩ := intMatMulCircuit_circuitDepth
  obtain ⟨cDet, hcDet⟩ := berkowitzDetNeZeroCircuit_correct_and_uniform.2.2.2
  refine ⟨36 * cCD + cBMP + 6 * cMM + 100 * cDet + 30, fun N d m B hd hm hB hN => ?_⟩
  have hlen := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 0)
  have hdN : d ≤ N := hN ▸ hlen.2.1
  have hmN : m ≤ N := hN ▸ hlen.2.2.1
  have hBN : B ≤ N := hN ▸ hlen.2.2.2.1
  let L := Nat.log 2 (N + 2)
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hL_le_sq : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left L hL
  have h1_le_sq : 1 ≤ L ^ 2 := le_trans hL hL_le_sq
  by_cases hd1 : d = 1
  · dsimp only [schemaTestIrreducibleCircuit, schemaTestIrreducibleSC]
    rw [dif_pos hd1, scConst_depth]
    exact Nat.zero_le _
  · have hm0 : m ≠ 0 := by omega
    dsimp only [schemaTestIrreducibleCircuit]
    rw [schemaTestIrreducibleSC_nonDeg N d m B hd1 hm0]
    let wInt := d * d * B + B + 5
    let wGram := 2 * wInt + Nat.log 2 (m + 1) + 2
    have hlogCD : Nat.log 2 (d * m * B + d + m + B + 2) ≤ 6 * L := by
      have hdmB : d * m * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hdN hmN) hBN
      have hN3 : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
      have hlt : d * m * B + d + m + B + 2 < (N + 2) ^ 3 := by omega
      exact log2_le_of_lt_pow hL hlt
    have hcd : (clearDenomStageSC d m B).c.circuitDepth ≤ 36 * cCD * L ^ 2 := by
      have h1 := hcCD d m B
      have hsq : (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 ≤ 36 * L ^ 2 := by
        calc (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2
            = Nat.log 2 (d * m * B + d + m + B + 2) * Nat.log 2 (d * m * B + d + m + B + 2) := sq _
          _ ≤ (6 * L) * (6 * L) := Nat.mul_le_mul hlogCD hlogCD
          _ = 36 * L ^ 2 := by ring
      calc (clearDenomStageSC d m B).c.circuitDepth
          ≤ cCD * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := h1
        _ ≤ cCD * (36 * L ^ 2) := Nat.mul_le_mul_left cCD hsq
        _ = 36 * cCD * L ^ 2 := by ring
    have hbmp : (boolMatPowBatchCircuit m).circuitDepth ≤ cBMP * L ^ 2 := by
      have hlogm : Nat.log 2 (m + 2) ≤ L := Nat.log_mono_right (by omega)
      have hsq : (Nat.log 2 (m + 2)) ^ 2 ≤ L ^ 2 := by
        rw [sq, sq]; exact Nat.mul_le_mul hlogm hlogm
      exact le_trans (hcBMP m) (Nat.mul_le_mul_left cBMP hsq)
    have hlogMM : Nat.log 2 (m + wInt + 2) ≤ 6 * L := by
      have hd2B : d * d * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hdN hdN) hBN
      have hN3 : (N + 2) ^ 3 = N * N * N + 6 * (N * N) + 12 * N + 8 := by ring
      have hlt : m + wInt + 2 < (N + 2) ^ 3 := by dsimp only [wInt]; omega
      exact log2_le_of_lt_pow hL hlt
    have hmm_d : (intMatMulCircuit d d m wInt).circuitDepth ≤ 6 * cMM * L ^ 2 := by
      calc (intMatMulCircuit d d m wInt).circuitDepth
          ≤ cMM * Nat.log 2 (m + wInt + 2) := hcMM d d m wInt
        _ ≤ cMM * (6 * L) := Nat.mul_le_mul_left cMM hlogMM
        _ ≤ cMM * (6 * L ^ 2) := Nat.mul_le_mul_left cMM (Nat.mul_le_mul_left 6 hL_le_sq)
        _ = 6 * cMM * L ^ 2 := by ring
    have hlogDet : Nat.log 2 (d * wGram + d + 2) ≤ 10 * L := by
      have hd2B : d * d * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hdN hdN) hBN
      have hlogm : Nat.log 2 (m + 1) ≤ N + 1 := le_trans (Nat.log_le_self 2 (m + 1)) (by omega)
      have hwG : wGram ≤ 2 * (N * N * N) + 3 * N + 13 := by dsimp only [wGram, wInt]; omega
      have hdwG : d * wGram ≤ N * (2 * (N * N * N) + 3 * N + 13) := Nat.mul_le_mul hdN hwG
      have hlt : d * wGram + d + 2 < (N + 2) ^ 5 := by
        have hN5 : (N + 2) ^ 5 = N ^ 5 + 10 * N ^ 4 + 40 * N ^ 3 + 80 * N ^ 2 + 80 * N + 32 := by ring
        have hN4 : N * (2 * (N * N * N) + 3 * N + 13) = 2 * N ^ 4 + 3 * N ^ 2 + 13 * N := by ring
        omega
      exact log2_le_of_lt_pow hL hlt
    have hdet_d : (berkowitzDetNeZeroCircuit d wGram).circuitDepth ≤ 100 * cDet * L ^ 2 := by
      have h1 := hcDet d wGram
      have hsq : (Nat.log 2 (d * wGram + d + 2)) ^ 2 ≤ 100 * L ^ 2 := by
        calc (Nat.log 2 (d * wGram + d + 2)) ^ 2
            = Nat.log 2 (d * wGram + d + 2) * Nat.log 2 (d * wGram + d + 2) := sq _
          _ ≤ (10 * L) * (10 * L) := Nat.mul_le_mul hlogDet hlogDet
          _ = 100 * L ^ 2 := by ring
      calc (berkowitzDetNeZeroCircuit d wGram).circuitDepth
          ≤ cDet * (Nat.log 2 (d * wGram + d + 2)) ^ 2 := h1
        _ ≤ cDet * (100 * L ^ 2) := Nat.mul_le_mul_left cDet hsq
        _ = 100 * cDet * L ^ 2 := by ring
    let D := 36 * cCD * L ^ 2 + cBMP * L ^ 2 + 6 * cMM * L ^ 2 + 100 * cDet * L ^ 2 + 20 * L ^ 2
    have hhasNonId : (tiHasNonIdSC d m B).c.circuitDepth ≤ D := by
      dsimp only [tiHasNonIdSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_left (scPipeDirect_depth _ _) _) ?_
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) _) ?_
      rw [scWire_depth]
      dsimp only [scOf]
      have hnot := bitwiseNotCircuit_circuitDepth m
      have htree := balancedBoolTreeCircuit_circuitDepth m true
      have hlogm : Nat.log 2 (m + 1) ≤ L := Nat.log_mono_right (by omega)
      dsimp only [D]; omega
    have hreach : (tiReachSC d m B).c.circuitDepth ≤ 36 * cCD * L ^ 2 + cBMP * L ^ 2 + 1 := by
      dsimp only [tiReachSC]
      refine le_trans (scPipe_depth _ _ _) ?_
      dsimp only [scOf]
      omega
    have hallSCC : (tiAllSCCSC d m B hm0).c.circuitDepth ≤ D := by
      dsimp only [tiAllSCCSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      dsimp only [scOf]
      have htree := balancedBoolTreeCircuit_circuitDepth (m * m) false
      have hlogm2 : Nat.log 2 (m * m + 1) ≤ 4 * L := by
        have hm2 : m * m ≤ N * N := Nat.mul_le_mul hmN hmN
        have hN2 : (N + 2) ^ 2 = N * N + 4 * N + 4 := by ring
        have hlt : m * m + 1 < (N + 2) ^ 2 := by omega
        exact log2_le_of_lt_pow hL hlt
      have harr : (scArray _ 1 (m * m) (tiPairOkSC d m B hm0)).c.circuitDepth ≤
          36 * cCD * L ^ 2 + cBMP * L ^ 2 + 9 := by
        refine scArray_depth_le _ _ _ _ _ fun ij => ?_
        dsimp only [tiPairOkSC]
        refine le_trans (scPipe_depth _ _ _) ?_
        dsimp only [scOf]
        have hand := bitwiseOpCircuit_circuitDepth 1 true
        have hor3 := balancedBoolTreeCircuit_circuitDepth 3 true
        have hlog4 : Nat.log 2 (3 + 1) = 2 := by decide
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (max_le (c := 36 * cCD * L ^ 2 + cBMP * L ^ 2 + 3) (by omega) ?_) 1) _) ?_
        · refine le_trans (scPipe_depth _ _ _) ?_
          dsimp only [scOf]
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
          have hmax1 : max (clearDenomStageSC d m B).c.circuitDepth (tiReachSC d m B).c.circuitDepth ≤
              36 * cCD * L ^ 2 + cBMP * L ^ 2 + 1 := max_le (by omega) hreach
          omega
        · omega
      dsimp only [D]; omega
    have hdetU : (tiDetUSC d m B).c.circuitDepth ≤ D := by
      dsimp only [tiDetUSC, tiGramUSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
      dsimp only [scOf]
      dsimp only [wInt, wGram] at hmm_d hdet_d
      dsimp only [D]; omega
    have hdetF : (tiDetFSC d m B hm0).c.circuitDepth ≤ D := by
      dsimp only [tiDetFSC, tiGramFSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
      dsimp only [scOf]
      dsimp only [wInt, wGram] at hmm_d hdet_d
      dsimp only [D]; omega
    dsimp only [tiNonDegSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    dsimp only [scOf]
    have htree4 := balancedBoolTreeCircuit_circuitDepth 4 false
    have hlog5 : Nat.log 2 (4 + 1) = 2 := by decide
    have hall4 : (scShare (tiHasNonIdSC d m B) (scShare (tiAllSCCSC d m B hm0)
        (scShare (tiDetUSC d m B) (tiDetFSC d m B hm0)))).c.circuitDepth ≤ D :=
      le_trans (scShare_depth _ _) (max_le hhasNonId
        (le_trans (scShare_depth _ _) (max_le hallSCC
          (le_trans (scShare_depth _ _) (max_le hdetU hdetF)))))
    have hD_eq : (36 * cCD + cBMP + 6 * cMM + 100 * cDet + 30) * L ^ 2 = D + 10 * L ^ 2 := by
      dsimp only [D]; ring
    rw [show (36 * cCD + cBMP + 6 * cMM + 100 * cDet + 30) * (Nat.log 2 (N + 2)) ^ 2 = D + 10 * L ^ 2 from hD_eq]
    omega

/-- Correctness, polynomial size, `O(log² N)` depth, and parameterized logspace uniformity for
`schemaTestIrreducibleCircuit` (without any finiteness promise).
*Proof hint*: Show scaling columns of `U` by `Q_j ≠ 0` and rows of `F` by `D_i ≠ 0` preserves
`det(U * Uᵀ) ≠ 0` and `det(Fᵀ * F) ≠ 0`, then apply `clearDenomStageCircuit_correct_and_uniform`,
`boolMatPowBatchCircuit_correct_and_uniform`, `berkowitzDetNeZeroCircuit_correct_and_uniform`,
and `testIrreducible_iff`. -/
lemma schemaTestIrreducibleCircuit_correct_and_uniform :
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (x : Fin (m * d * d * (2 * B + 1)) → Bool),
      (∀ k, x k = (encodePayload d m B P)[k.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        simp only [encodeRatInput, encLen, List.length_append] at hlen
        omega)) →
      letI : NeZero d := ⟨by omega⟩
      let N := encLen d m B
      (schemaTestIrreducibleCircuit N d m B).eval
        (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaTestIrreducibleCircuit_numInputs N d m B)⟩)
        ⟨0, by simp⟩ = testIrreducible P) ∧
    HasParamDirectCircuitGen 3 (fun N p => schemaTestIrreducibleCircuit N (p 0) (p 1) (p 2)) ∧
    (∃ pS : Polynomial ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestIrreducibleCircuit N d m B).size ≤ pS.eval N) ∧
    (∃ dS : ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestIrreducibleCircuit N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) :=
  ⟨schemaTestIrreducibleCircuit_eval,
   schemaTestIrreducibleCircuit_hasParamDirectGen,
   schemaTestIrreducibleCircuit_size,
   schemaTestIrreducibleCircuit_circuitDepth⟩

end RealCorankOneMonoids

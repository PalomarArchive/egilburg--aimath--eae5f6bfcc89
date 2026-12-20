module

public import RealCorankOneMonoids.NC2ShortestPathTree
public import RealCorankOneMonoids.NC2ClearDenom
public import RealCorankOneMonoids.NC2PropEquiv

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-! ### Dimension Aliases and Basic SC / Bit / Log2 / Logspace Helpers -/

@[reducible] def finNi (d m B : ℕ) : ℕ := m * d * d * (2 * B + 1)

@[reducible] def finWInt (d B : ℕ) : ℕ := d * d * B + B + 5

@[reducible] def finWT (d B : ℕ) : ℕ := 2 * finWInt d B + Nat.log 2 (d + 1) + 2

@[reducible] def finTNumOff (d m B : ℕ) : ℕ :=
  m + d * m * finWInt d B + m * d * finWInt d B

@[reducible] def finTDenOff (d m B : ℕ) : ℕ :=
  finTNumOff d m B + m * m * finWT d B

@[reducible] def finArcOff (d m B : ℕ) : ℕ :=
  finTDenOff d m B + m * m * finWT d B

@[reducible] def finWCnt (m : ℕ) : ℕ := Nat.log 2 (2 * m + 2) + 2

@[reducible] def finGraphOut (d m B : ℕ) : ℕ :=
  m + m + clearDenomOut d m B

@[reducible] def finGsOut (d m B : ℕ) : ℕ :=
  finGraphOut d m B + 1 + 1 + (m + m) + sparseSptOut (m + m)

@[reducible] def finWEdge (d B : ℕ) : ℕ :=
  (2 * (d * d * B + B + 5) + Nat.log 2 (d + 1) + 2) + 2

@[reducible] def finWScale (d m B : ℕ) : ℕ :=
  (2 * m) * finWEdge d B

@[reducible] def finWProd3 (d m B : ℕ) : ℕ :=
  max (3 * finWScale d m B) 2

private def scEval {ni no : ℕ} (s : SC ni no) (x : Fin ni → Bool) (o : Fin no) : Bool :=
  s.c.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 s.hIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 s.hOut.symm⟩

private lemma scEval_of {ni no : ℕ} (c : BoolCircuit) (hi : c.numInputs = ni) (ho : c.numOutputs = no)
    (x : Fin ni → Bool) (o : Fin no) :
    scEval (scOf c hi ho) x o =
      c.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 hi⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

private lemma scEval_castOut {ni no no' : ℕ} (ho : no = no') (a : SC ni no)
    (x : Fin ni → Bool) (o : Fin no') :
    scEval (scCastOut ho a) x o = scEval a x ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

private lemma scEval_const {ni no : ℕ} (v : Fin no → Bool) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scConst ni no v) x o = v o := by
  dsimp only [scEval]; exact scConst_eval v _ _

private lemma scEval_wire {ni no : ℕ} (w : Fin no → Fin ni) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scWire ni no w) x o = x (w o) := by
  dsimp only [scEval]; exact scWire_eval w _ _

private lemma scEval_share {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scShare a b) x o =
      if ho : o.1 < no₁ then scEval a x ⟨o.1, ho⟩
      else scEval b x ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval]; rw [scShare_eval]

private lemma scEval_share_left {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) (ho : o.1 < no₁) :
    scEval (scShare a b) x o = scEval a x ⟨o.1, ho⟩ := by
  rw [scEval_share, dif_pos ho]

private lemma scEval_share_right {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) (ho : ¬ o.1 < no₁) :
    scEval (scShare a b) x o = scEval b x ⟨o.1 - no₁, by omega⟩ := by
  rw [scEval_share, dif_neg ho]

private lemma scEval_pipe {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin no₁) (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipe a b w) x o = scEval b (fun k => scEval a x (w k)) o := by
  dsimp only [scEval]
  rw [scPipe_eval]
  exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl

private lemma scEval_pipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipeDirect a b) x o = scEval b (fun k => scEval a x k) o :=
  scEval_pipe a b id x o

private lemma scEval_array_one {ni k : ℕ} (f : Fin k → SC ni 1)
    (x : Fin ni → Bool) (o : Fin (k * 1)) :
    scEval (scArray ni 1 k f) x o = scEval (f ⟨o.1, by omega⟩) x ⟨0, by decide⟩ := by
  dsimp only [scEval]
  refine (scArray_eval ni 1 k f _ _).trans ?_
  dsimp only
  have hidx : (⟨o.1 / 1, div_lt_of_lt_mul_left (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq o.2 (scArray ni 1 k f).hOut.symm) (scArray ni 1 k f).hOut)⟩ : Fin k) = ⟨o.1, by omega⟩ := by
    ext; dsimp only; exact Nat.div_one _
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ (Nat.mod_one _)

private lemma scEval_array_w {ni w k : ℕ} (hw : 0 < w) (f : Fin k → SC ni w)
    (x : Fin ni → Bool) (idx : Fin k) (b : Fin w) :
    scEval (scArray ni w k f) x ⟨idx.1 * w + b.1, mul_add_lt_mul_left idx.2 b.2⟩ =
      scEval (f idx) x b := by
  dsimp only [scEval]
  refine (scArray_eval ni w k f _ _).trans ?_
  dsimp only
  have hdiv : (idx.1 * w + b.1) / w = idx.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt b.2, zero_add]
  have hmod : (idx.1 * w + b.1) % w = b.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have hidx : (⟨(idx.1 * w + b.1) / w, div_lt_of_lt_mul_left (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq (mul_add_lt_mul_left idx.2 b.2) (scArray ni w k f).hOut.symm) (scArray ni w k f).hOut)⟩ : Fin k) = idx :=
    Fin.ext hdiv
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ hmod

private lemma scEval_and1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

private lemma scEval_or1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ || x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

private lemma scEval_not1 (x : Fin 1 → Bool) :
    scEval (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)) x ⟨0, by decide⟩ =
      !(x ⟨0, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseNotCircuit_eval]

private lemma scEval_treeAnd (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k false)
      (balancedBoolTreeCircuit_numInputs k false) (balancedBoolTreeCircuit_numOutputs k false)) x ⟨0, by decide⟩ = true ↔
      ∀ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]; rw [balancedBoolTreeCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h j => h ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩,
         fun h j => h ⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k false)⟩⟩

private lemma scEval_treeOr (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k true)
      (balancedBoolTreeCircuit_numInputs k true) (balancedBoolTreeCircuit_numOutputs k true)) x ⟨0, by decide⟩ = true ↔
      ∃ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]; rw [balancedBoolTreeCircuit_eval]
  simp only [↓reduceIte]
  exact ⟨fun ⟨j, hj⟩ => ⟨⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k true)⟩, hj⟩,
         fun ⟨j, hj⟩ => ⟨⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩, hj⟩⟩

private lemma scEval_eqBits_nat (b : ℕ) (x : Fin (2 * b) → Bool) :
    scEval (scOf (eqBitsCircuit b) (eqBitsCircuit_numInputs b) (eqBitsCircuit_numOutputs b)) x ⟨0, by decide⟩ = true ↔
      bitsToNat (fun k : Fin b => x ⟨k.1, by omega⟩) = bitsToNat (fun k : Fin b => x ⟨b + k.1, by omega⟩) := by
  dsimp only [scEval, scOf]
  refine (eqBitsCircuit_eval b x).trans ?_
  rw [bitsToNat_eq_iff]
  exact ⟨fun h => funext h, fun h k => congrFun h k⟩

private lemma scEval_eqBits_int (b : ℕ) (hb : 1 ≤ b) (x : Fin (2 * b) → Bool) :
    scEval (scOf (eqBitsCircuit b) (eqBitsCircuit_numInputs b) (eqBitsCircuit_numOutputs b)) x ⟨0, by decide⟩ = true ↔
      bitsToInt (fun k : Fin b => x ⟨k.1, by omega⟩) = bitsToInt (fun k : Fin b => x ⟨b + k.1, by omega⟩) := by
  dsimp only [scEval, scOf]
  refine (eqBitsCircuit_eval b x).trans ?_
  constructor
  · intro h; congr 1; funext k; exact h k
  · intro h
    have hmod_eq : bitsToInt (fun k : Fin b => x ⟨k.1, by omega⟩) % (2 ^ b : ℤ) =
        bitsToInt (fun k : Fin b => x ⟨b + k.1, by omega⟩) % (2 ^ b : ℤ) := by rw [h]
    rw [bitsToInt_emod_eq_bitsToNat hb, bitsToInt_emod_eq_bitsToNat hb] at hmod_eq
    have heq := (bitsToNat_eq_iff _ _).mp (Int.ofNat.inj hmod_eq)
    intro k; exact congrFun heq k

private lemma scEval_mux (w : ℕ) (x : Fin (1 + 2 * w) → Bool) (o : Fin w) :
    scEval (scOf (muxCircuit w) (muxCircuit_numInputs w) (muxCircuit_numOutputs w)) x o =
      if x ⟨0, by omega⟩ then x ⟨1 + o.1, by omega⟩ else x ⟨1 + w + o.1, by omega⟩ := by
  dsimp only [scEval, scOf]; exact muxCircuit_eval w x o

private lemma scEval_xor1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (xorBitsCircuit 1) (xorBitsCircuit_numInputs 1) (xorBitsCircuit_numOutputs 1)) x ⟨0, by decide⟩ =
      xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]
  exact xorBitsCircuit_eval 1 _ ⟨0, by rw [xorBitsCircuit_numOutputs]; decide⟩

private lemma log2_le_mul_log2 (k c x y : ℕ) (hy : y ≤ c * (x + 2) ^ k) :
    Nat.log 2 (y + 2) ≤ (2 * k + Nat.log 2 (c + 2) + 1) * Nat.log 2 (x + 2) := by
  set L := Nat.log 2 (x + 2)
  have hL : 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hx : x + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (x + 2)
  have hx2 : x + 2 ≤ 2 ^ (2 * L) := by
    exact le_trans (le_of_lt hx) (Nat.pow_le_pow_right (by decide) (by omega))
  have hxk : (x + 2) ^ k ≤ 2 ^ (2 * k * L) := by
    calc (x + 2) ^ k ≤ (2 ^ (2 * L)) ^ k := Nat.pow_le_pow_left hx2 k
      _ = 2 ^ (2 * L * k) := (Nat.pow_mul 2 (2 * L) k).symm
      _ = 2 ^ (2 * k * L) := by congr 1; ring
  have hc : c + 2 < 2 ^ (Nat.log 2 (c + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (c + 2)
  have hy2 : y + 2 ≤ (c + 2) * (x + 2) ^ k := by
    have h1 : 1 ≤ (x + 2) ^ k := Nat.one_le_pow k (x + 2) (by omega)
    nlinarith
  have hlt : y + 2 < 2 ^ (Nat.log 2 (c + 2) + 1 + 2 * k * L) := by
    rw [pow_add]
    exact lt_of_le_of_lt hy2 (Nat.mul_lt_mul_of_lt_of_le' hc hxk (by positivity))
  have hlog_lt := (Nat.log_lt_iff_lt_pow (by decide) (by omega : y + 2 ≠ 0)).mpr hlt
  have hmul_ge : Nat.log 2 (c + 2) + 1 + 2 * k * L ≤ (2 * k + Nat.log 2 (c + 2) + 1) * L := by
    nlinarith
  omega

private lemma log2_sq_ge_log2 (x : ℕ) : Nat.log 2 (x + 2) ≤ (Nat.log 2 (x + 2)) ^ 2 := by
  have h1 : 1 ≤ Nat.log 2 (x + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  simpa [sq] using Nat.mul_le_mul_left (Nat.log 2 (x + 2)) h1

private lemma log2_sq_ge_one (x : ℕ) : 1 ≤ (Nat.log 2 (x + 2)) ^ 2 :=
  Nat.one_le_pow 2 _ (Nat.le_log_of_pow_le (by decide) (by omega))

private lemma finWInt_le (d m B : ℕ) :
    finWInt d B ≤ (d + m + B) ^ 3 + (d + m + B) + 5 := by
  dsimp only [finWInt]
  have h1 : d * d * B ≤ (d + m + B) ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  omega

private lemma finWT_le (d m B : ℕ) :
    finWT d B ≤ 2 * (d + m + B) ^ 3 + 3 * (d + m + B) + 13 := by
  dsimp only [finWT]
  have h1 := finWInt_le d m B
  have h2 : Nat.log 2 (d + 1) ≤ d + 1 := Nat.log_le_self 2 (d + 1)
  omega

private lemma finWEdge_le (d m B : ℕ) :
    finWEdge d B ≤ 2 * (d + m + B) ^ 3 + 3 * (d + m + B) + 15 := by
  have h := finWT_le d m B; dsimp only [finWEdge, finWT, finWInt] at h ⊢; omega

private lemma finWScale_le (d m B : ℕ) :
    finWScale d m B ≤ 2 * (d + m + B) * (2 * (d + m + B) ^ 3 + 3 * (d + m + B) + 15) := by
  dsimp only [finWScale]
  exact Nat.mul_le_mul (by omega) (finWEdge_le d m B)

private lemma finWCnt_le (d m B : ℕ) :
    finWCnt m ≤ 2 * (d + m + B) + 4 := by
  dsimp only [finWCnt]
  have h : Nat.log 2 (2 * m + 2) ≤ 2 * m + 2 := Nat.log_le_self 2 (2 * m + 2)
  omega

private lemma sptW_2m_le (d m B : ℕ) :
    sptW (m + m) ≤ 2 * (d + m + B) + 3 := by
  dsimp only [sptW]
  have h : Nat.log 2 (m + m + 2) ≤ m + m + 2 := Nat.log_le_self 2 (m + m + 2)
  omega

private def finNZ (m : ℕ) : ℕ := if m = 0 then 1 else m

private lemma finNZ_pos (m : ℕ) : 0 < finNZ m := by dsimp only [finNZ]; split_ifs <;> omega

private lemma finNZ_ne_zero (m : ℕ) : finNZ m ≠ 0 := Nat.ne_of_gt (finNZ_pos m)

private lemma finNZ_eq_self {m : ℕ} (hm : m ≠ 0) : finNZ m = m := if_neg hm

private lemma ls_finNZ {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ} (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n p => finNZ (f n p)) :=
  ls_ite0 hf hf (ls_const 1)

private def finClamp (x n : ℕ) (hn : 0 < n) : Fin n :=
  if h : x < n then ⟨x, h⟩ else ⟨0, hn⟩

private lemma finClamp_val (x n : ℕ) (hn : 0 < n) :
    (finClamp x n hn).1 = if x < n then x else 0 := by
  dsimp only [finClamp]; split_ifs <;> rfl

private lemma finClamp_of_lt {x n : ℕ} (hn : 0 < n) (hx : x < n) :
    finClamp x n hn = ⟨x, hx⟩ := by
  dsimp only [finClamp]; rw [dif_pos hx]

private lemma ls_finClamp {k : ℕ} {x n : ℕ → (Fin k → ℕ) → ℕ} (hn_pos : ∀ N p, 0 < n N p)
    (hx : IsLogspaceComputableFn k x) (hn : IsLogspaceComputableFn k n) :
    IsLogspaceComputableFn k (fun N p => (finClamp (x N p) (n N p) (hn_pos N p)).1) := by
  refine isLogspaceComputableFn_congr (fun N p => finClamp_val _ _ _)
    (isLogspaceComputableFn_ifLt x n x (fun _ _ => 0) hx hn hx (ls_const 0))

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

private lemma hasParamDirectCircuitGen_weakenLast {k : ℕ}
    {C : ℕ → (Fin k → ℕ) → BoolCircuit}
    (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen (k + 1) (fun n q => C n (fun j => q j.castSucc)) :=
  hasParamDirectCircuitGen_compVec C hC (fun j _ q => q j.castSucc) (fun j => ls_proj j.castSucc)

private lemma scCastOut_hasParamDirectGen {k : ℕ} {ni no no' : ℕ → (Fin k → ℕ) → ℕ}
    (ho : ∀ n p, no n p = no' n p) (a : ∀ n p, SC (ni n p) (no n p))
    (ha : HasParamDirectCircuitGen k (fun n p => (a n p).c)) :
    HasParamDirectCircuitGen k (fun n p => (scCastOut (ho n p) (a n p)).c) := ha

private lemma scArray_hasParamDirectGen_clamped {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (hcnt_pos : ∀ n p, 0 < cnt n p)
    (f : ∀ n p, Fin (cnt n p) → SC (ni n p) (ho n p))
    (hni : IsLogspaceComputableFn k ni) (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hf : HasParamDirectCircuitGen (k + 1) (fun n q =>
      let p : Fin k → ℕ := fun j => q j.castSucc
      (f n p (finClamp (q (Fin.last k)) (cnt n p) (hcnt_pos n p))).c)) :
    HasParamDirectCircuitGen k (fun n p => (scArray (ni n p) (ho n p) (cnt n p) (f n p)).c) := by
  refine scArray_hasParamDirectGen ni ho cnt f _ hni hho hcnt hf fun n p i => ?_
  have hgen : ∀ (p' : Fin k → ℕ) (_ : p' = p) (x' : ℕ) (_ : x' = i.1),
      (f n p' (finClamp x' (cnt n p') (hcnt_pos n p'))).c = (f n p i).c := by
    rintro _ rfl _ rfl
    rw [finClamp_of_lt (hcnt_pos n _) i.2]
  exact hgen _ (funext fun j => Fin.snoc_castSucc _ _ j) _ (Fin.snoc_last _ _)

private lemma scConst_hasParamDirectGen_const {k : ℕ}
    (ni no : ℕ → (Fin k → ℕ) → ℕ) (b : Bool)
    (hni : IsLogspaceComputableFn k ni) (hno : IsLogspaceComputableFn k no) :
    HasParamDirectCircuitGen k (fun n p => (scConst (ni n p) (no n p) (fun _ => b)).c) := by
  refine constCircuit_hasParamDirectGen ni no (fun _ _ _ => b) hni hno ?_
  cases b
  · exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; simp) (ls_const 0)
  · exact isLogspaceComputableFn_congr (fun n a => by
        dsimp only
        by_cases h : a (Fin.last k) < no n fun i => a i.castSucc
        · rw [dif_pos h, if_pos h]; rfl
        · rw [dif_neg h, if_neg h])
      (ls_ifLt (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast hno) (ls_const 1) (ls_const 0))

/-! ### Stage 1: Deduplication, Sparsity Check, Bipartite Graph, and Shortest-Path Tree -/

def finInAllSC (d m B : ℕ) : SC (finNi d m B) m :=
  let prep := clearDenomStageSC d m B
  let sliceIsId : SC (clearDenomOut d m B) m :=
    scWire (clearDenomOut d m B) m fun i => ⟨i.1, by dsimp only [clearDenomOut]; omega⟩
  scPipeDirect prep
    (scPipeDirect sliceIsId
      (scOf (bitwiseNotCircuit m) (bitwiseNotCircuit_numInputs m) (bitwiseNotCircuit_numOutputs m)))

def finInPrepSC (d m B : ℕ) : SC (finNi d m B) (m + clearDenomOut d m B) :=
  scShare (finInAllSC d m B) (clearDenomStageSC d m B)

def finRowPropSC (d m B : ℕ) : SC (finNi d m B) (m * m) :=
  scPipe (finInPrepSC d m B) (propEquivSC m (finWT d B)) fun b =>
    if hb : b.1 < m then ⟨b.1, by omega⟩
    else ⟨m + finTNumOff d m B + (b.1 - m), by
      have hb2 := b.2
      dsimp only [clearDenomOut, finTNumOff, finWT, finWInt] at hb2 ⊢; omega⟩

def finColPropSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) (m * m) :=
  let hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let wT := finWT d B
  scPipe (finInPrepSC d m B) (propEquivSC m wT) fun b =>
    if hb : b.1 < m then ⟨b.1, by omega⟩
    else
      let rest := b.1 - m
      let ij := rest / wT
      let bit := rest % wT
      let i := ij / m
      let j := ij % m
      have hrest : rest < m * m * wT := by omega
      have hi : i < m := div_div_lt_of_lt_mul3 hrest
      have hj : j < m := Nat.mod_lt _ hm_pos
      have hbit : bit < wT := Nat.mod_lt _ (by dsimp [wT, finWT, finWInt]; omega)
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hj hi) hbit
      ⟨m + finTNumOff d m B + (j * m + i) * wT + bit,
        by dsimp only [clearDenomOut, finTNumOff, wT, finWT, finWInt] at hProd ⊢; omega⟩

def finIsRowRepCellSC (d m B : ℕ) (i : Fin m) : SC (finNi d m B) 1 :=
  let pfSC : SC m m :=
    scOf (priorityFirstCircuit m) (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  let and1SC : SC (2 * 1) 1 :=
    scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let slice : SC (finNi d m B) m :=
    scPipeDirect (finRowPropSC d m B) (scWire (m * m) m fun j => ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩)
  let r : SC (finNi d m B) m := scPipeDirect slice pfSC
  let pairIR : SC (finNi d m B) (m + m) := scShare (finInAllSC d m B) r
  scPipe pairIR and1SC fun b =>
    if b.1 = 0 then ⟨i.1, by omega⟩ else ⟨m + i.1, by omega⟩

def finIsRowRepSC (d m B : ℕ) : SC (finNi d m B) m :=
  scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finIsRowRepCellSC d m B))

def finIsColRepCellSC (d m B : ℕ) (hm0 : m ≠ 0) (j : Fin m) : SC (finNi d m B) 1 :=
  let pfSC : SC m m :=
    scOf (priorityFirstCircuit m) (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  let and1SC : SC (2 * 1) 1 :=
    scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let slice : SC (finNi d m B) m :=
    scPipeDirect (finColPropSC d m B hm0) (scWire (m * m) m fun i => ⟨j.1 * m + i.1, mul_add_lt_mul_left j.2 i.2⟩)
  let c : SC (finNi d m B) m := scPipeDirect slice pfSC
  let pairIC : SC (finNi d m B) (m + m) := scShare (finInAllSC d m B) c
  scPipe pairIC and1SC fun b =>
    if b.1 = 0 then ⟨j.1, by omega⟩ else ⟨m + j.1, by omega⟩

def finIsColRepSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) m :=
  scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finIsColRepCellSC d m B hm0))

def finGraphBaseSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) (finGraphOut d m B) :=
  scCastOut (Nat.add_assoc m m (clearDenomOut d m B)).symm
    (scShare (finIsColRepSC d m B hm0) (scShare (finIsRowRepSC d m B) (clearDenomStageSC d m B)))

def finKerDegHitSC (d m B : ℕ) (hm0 : m ≠ 0) (j i : Fin m) : SC (finNi d m B) 1 :=
  let and1SC : SC (2 * 1) 1 :=
    scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scPipe (finGraphBaseSC d m B hm0) and1SC fun b =>
    if b.1 = 0 then ⟨m + i.1, by dsimp only [finGraphOut, clearDenomOut]; omega⟩
    else
      have hProd := mul_add_lt_mul_left i.2 j.2
      ⟨m + m + finArcOff d m B + i.1 * m + j.1,
        by dsimp only [finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega⟩

def finKerDegCellSC (d m B : ℕ) (hm0 : m ≠ 0) (j : Fin m) : SC (finNi d m B) 1 :=
  let wCnt := finWCnt m
  let hits : SC (finNi d m B) m :=
    scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finKerDegHitSC d m B hm0 j))
  let deg : SC (finNi d m B) wCnt :=
    scPipeDirect hits (scOf (popcountCircuit m wCnt) (popcountCircuit_numInputs m wCnt) (popcountCircuit_numOutputs m wCnt))
  let threeConst : SC (finNi d m B) wCnt := scConst (finNi d m B) wCnt (fun b => decide ((3 / 2 ^ b.1) % 2 = 1))
  let le2 : SC (finNi d m B) 1 :=
    scPipeDirect (scCastOut (two_mul wCnt).symm (scShare deg threeConst))
      (scOf (ltNatCircuit wCnt) (ltNatCircuit_numInputs wCnt) (ltNatCircuit_numOutputs wCnt))
  let colJ : SC (finNi d m B) 1 := scPipeDirect (finIsColRepSC d m B hm0) (scWire m 1 (fun _ => j))
  let notCol : SC (finNi d m B) 1 :=
    scPipeDirect colJ (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notCol le2))
    (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))

def finKerDegOkSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finKerDegCellSC d m B hm0)))
    (scOf (balancedBoolTreeCircuit m false)
      (balancedBoolTreeCircuit_numInputs m false)
      (balancedBoolTreeCircuit_numOutputs m false))

def finImgDegHitSC (d m B : ℕ) (hm0 : m ≠ 0) (i j : Fin m) : SC (finNi d m B) 1 :=
  let and1SC : SC (2 * 1) 1 :=
    scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  scPipe (finGraphBaseSC d m B hm0) and1SC fun b =>
    if b.1 = 0 then ⟨j.1, by dsimp only [finGraphOut, clearDenomOut]; omega⟩
    else
      have hProd := mul_add_lt_mul_left i.2 j.2
      ⟨m + m + finArcOff d m B + i.1 * m + j.1,
        by dsimp only [finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega⟩

def finImgDegCellSC (d m B : ℕ) (hm0 : m ≠ 0) (i : Fin m) : SC (finNi d m B) 1 :=
  let wCnt := finWCnt m
  let hits : SC (finNi d m B) m :=
    scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finImgDegHitSC d m B hm0 i))
  let deg : SC (finNi d m B) wCnt :=
    scPipeDirect hits (scOf (popcountCircuit m wCnt) (popcountCircuit_numInputs m wCnt) (popcountCircuit_numOutputs m wCnt))
  let threeConst : SC (finNi d m B) wCnt := scConst (finNi d m B) wCnt (fun b => decide ((3 / 2 ^ b.1) % 2 = 1))
  let le2 : SC (finNi d m B) 1 :=
    scPipeDirect (scCastOut (two_mul wCnt).symm (scShare deg threeConst))
      (scOf (ltNatCircuit wCnt) (ltNatCircuit_numInputs wCnt) (ltNatCircuit_numOutputs wCnt))
  let rowI : SC (finNi d m B) 1 := scPipeDirect (finIsRowRepSC d m B) (scWire m 1 (fun _ => i))
  let notRow : SC (finNi d m B) 1 :=
    scPipeDirect rowI (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notRow le2))
    (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))

def finImgDegOkSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finImgDegCellSC d m B hm0)))
    (scOf (balancedBoolTreeCircuit m false)
      (balancedBoolTreeCircuit_numInputs m false)
      (balancedBoolTreeCircuit_numOutputs m false))

def finSparseOkSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare (finKerDegOkSC d m B hm0) (finImgDegOkSC d m B hm0)))
    (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))

def finBipAdjEdgeSC (d m B : ℕ) (hm0 : m ≠ 0) (j i : Fin m) : SC (finNi d m B) 1 :=
  let treeAnd3SC : SC 3 1 :=
    scOf (balancedBoolTreeCircuit 3 false)
      (balancedBoolTreeCircuit_numInputs 3 false)
      (balancedBoolTreeCircuit_numOutputs 3 false)
  scPipe (finGraphBaseSC d m B hm0) treeAnd3SC fun k =>
    if k.1 = 0 then ⟨j.1, by dsimp only [finGraphOut, clearDenomOut]; omega⟩
    else if k.1 = 1 then ⟨m + i.1, by dsimp only [finGraphOut, clearDenomOut]; omega⟩
    else
      have hProd := mul_add_lt_mul_left i.2 j.2
      ⟨m + m + finArcOff d m B + i.1 * m + j.1,
        by dsimp only [finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega⟩

def finBipAdjCellSC (d m B : ℕ) (hm0 : m ≠ 0) (ab : Fin ((m + m) * (m + m))) : SC (finNi d m B) 1 :=
  let hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let a := ab.1 / (m + m)
  let b := ab.1 % (m + m)
  have ha_lt : a < m + m := div_lt_of_lt_mul_left ab.2
  have hb_lt : b < m + m := Nat.mod_lt ab.1 (by omega : 0 < m + m)
  if ha : a < m then
    if hb : b < m then scConst (finNi d m B) 1 (fun _ => false)
    else finBipAdjEdgeSC d m B hm0 ⟨a, ha⟩ ⟨b - m, by omega⟩
  else
    if hb : b < m then finBipAdjEdgeSC d m B hm0 ⟨b, hb⟩ ⟨a - m, by omega⟩
    else scConst (finNi d m B) 1 (fun _ => false)

def finBipAdjSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) ((m + m) * (m + m)) :=
  scCastOut (mul_one _) (scArray (finNi d m B) 1 ((m + m) * (m + m)) (finBipAdjCellSC d m B hm0))

def finBipRootLSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) m :=
  scPipeDirect (finIsColRepSC d m B hm0)
    (scOf (priorityFirstCircuit m) (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m))

def finHasRootSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  scPipeDirect (finBipRootLSC d m B hm0)
    (scOf (balancedBoolTreeCircuit m true)
      (balancedBoolTreeCircuit_numInputs m true)
      (balancedBoolTreeCircuit_numOutputs m true))

def finBipRootSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) (m + m) :=
  scShare (finBipRootLSC d m B hm0) (scConst (finNi d m B) m (fun _ => false))

def finSptSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) (sparseSptOut (m + m)) :=
  scPipeDirect (scShare (finBipAdjSC d m B hm0) (finBipRootSC d m B hm0))
    (scOf (shortestPathTreeCircuit (m + m))
      (shortestPathTreeCircuit_numInputs (m + m))
      (shortestPathTreeCircuit_numOutputs (m + m)))

def finGraphAndSptSC (d m B : ℕ) (hm0 : m ≠ 0) :
    SC (finNi d m B) (finGsOut d m B) :=
  let b1 := scShare (finGraphBaseSC d m B hm0) (finSparseOkSC d m B hm0)
  let b2 := scShare b1 (finHasRootSC d m B hm0)
  let b3 := scShare b2 (finBipRootSC d m B hm0)
  scCastOut rfl (scShare b3 (finSptSC d m B hm0))

private def schemaFinGraphAndSptSC (d m B : ℕ) (_hd1 : d ≠ 1) (hm0 : m ≠ 0) (_hb0 : B ≠ 0) :
    SC (finNi d m B) (finGsOut d m B) :=
  finGraphAndSptSC d m B hm0

private def schemaFinGraphAndSptCircuit (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0) (hb0 : B ≠ 0) :
    BoolCircuit :=
  (schemaFinGraphAndSptSC d m B hd1 hm0 hb0).c

@[simp] private lemma schemaFinGraphAndSptCircuit_numInputs (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaFinGraphAndSptCircuit d m B hd1 hm0 hb0).numInputs = m * d * d * (2 * B + 1) :=
  (schemaFinGraphAndSptSC d m B hd1 hm0 hb0).hIn

@[simp] private lemma schemaFinGraphAndSptCircuit_numOutputs (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaFinGraphAndSptCircuit d m B hd1 hm0 hb0).numOutputs = finGsOut d m B :=
  (schemaFinGraphAndSptSC d m B hd1 hm0 hb0).hOut

/-! #### Stage 1 Size, Depth, Uniformity, and Correctness -/

private lemma finInAllSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B, (finInAllSC d m B).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pcd, hpcd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  refine ⟨pcd + Polynomial.C 3 * Polynomial.X, fun d m B => ?_⟩
  dsimp only [finInAllSC]
  rw [scPipeDirect_size, scPipeDirect_size, scWire_size]
  dsimp only [scOf]; rw [bitwiseNotCircuit_size]
  have h1 := hpcd d m B
  dsimp only [clearDenomStageCircuit] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma clearDenomStageSC_depth_S :
    ∃ c : ℕ, ∀ d m B, (clearDenomStageSC d m B).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.2
  refine ⟨100 * ccd, fun d m B => ?_⟩
  have harg : d * m * B + d + m + B ≤ 2 * (d + m + B + 2) ^ 3 := by
    have h1 : d * m * B ≤ (d + m + B + 2) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have h2 : d + m + B ≤ (d + m + B + 2) ^ 3 := by
      have : d + m + B + 2 ≤ (d + m + B + 2) ^ 3 :=
        Nat.le_self_pow (by decide) (d + m + B + 2)
      omega
    omega
  have hlog := log2_le_mul_log2 3 2 (d + m + B) (d * m * B + d + m + B) harg
  have hlog9 : Nat.log 2 (d * m * B + d + m + B + 2) ≤ 10 * Nat.log 2 (d + m + B + 2) := by
    have hc4 : Nat.log 2 (2 + 2) = 2 := by decide
    rw [hc4] at hlog; omega
  have hsq : (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 ≤ 100 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have := Nat.mul_le_mul hlog9 hlog9
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using this
  calc (clearDenomStageSC d m B).c.circuitDepth
      = (clearDenomStageCircuit d m B).circuitDepth := rfl
    _ ≤ ccd * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := hccd d m B
    _ ≤ ccd * (100 * (Nat.log 2 (d + m + B + 2)) ^ 2) := Nat.mul_le_mul_left ccd hsq
    _ = 100 * ccd * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring

private lemma finInAllSC_depth :
    ∃ c : ℕ, ∀ d m B, (finInAllSC d m B).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageSC_depth_S
  refine ⟨ccd + 5, fun d m B => ?_⟩
  dsimp only [finInAllSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  refine le_trans (Nat.add_le_add_left (scPipeDirect_depth _ _) _) ?_
  rw [scWire_depth]; dsimp only [scOf]
  have hnot := bitwiseNotCircuit_circuitDepth m
  have hcd := hccd d m B
  have h1sq := log2_sq_ge_one (d + m + B)
  have hmul : (ccd + 5) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      ccd * (Nat.log 2 (d + m + B + 2)) ^ 2 + 5 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  omega

private lemma finGraphBaseSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finGraphBaseSC d m B hm0).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pcd, hpcd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  obtain ⟨pin, hpin⟩ := finInAllSC_size
  obtain ⟨ppe, hppe⟩ := propEquivCircuit_size
  let wTPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 13
  let pePoly : Polynomial ℕ := ppe.comp (Polynomial.X + wTPoly)
  let rpPoly : Polynomial ℕ := pin + pcd + pePoly
  let repCellPoly : Polynomial ℕ :=
    pin + rpPoly + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X + Polynomial.C 3
  let repPoly : Polynomial ℕ := Polynomial.X * (repCellPoly + Polynomial.C 1)
  refine ⟨repPoly + repPoly + pcd, fun d m B hm0 => ?_⟩
  have hwT_le : m + finWT d B ≤ (Polynomial.X + wTPoly).eval (d + m + B) := by
    have h := finWT_le d m B
    simp only [wTPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hpe_le : (propEquivSC m (finWT d B)).c.size ≤ pePoly.eval (d + m + B) := by
    have h1 : (propEquivSC m (finWT d B)).c.size ≤ ppe.eval (m + finWT d B) := hppe m (finWT d B)
    have h2 := nat_poly_eval_mono ppe hwT_le
    simpa only [pePoly, Polynomial.eval_comp] using le_trans h1 h2
  have hcd_le : (clearDenomStageSC d m B).c.size ≤ pcd.eval (d + m + B) := hpcd d m B
  have hrowProp : (finRowPropSC d m B).c.size ≤ rpPoly.eval (d + m + B) := by
    dsimp only [finRowPropSC, finInPrepSC]
    rw [scPipe_size, scShare_size]
    have h1 := hpin d m B
    simp only [rpPoly, Polynomial.eval_add]; omega
  have hcolProp : (finColPropSC d m B hm0).c.size ≤ rpPoly.eval (d + m + B) := by
    dsimp only [finColPropSC, finInPrepSC]
    rw [scPipe_size, scShare_size]
    have h1 := hpin d m B
    simp only [rpPoly, Polynomial.eval_add]; omega
  have hpf := priorityFirstCircuit_size m
  have hmsq : m * m ≤ (d + m + B) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h6msq : 6 * m * m ≤ 6 * (d + m + B) ^ 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left 6 hmsq
  have hrowRep : (finIsRowRepSC d m B).c.size ≤ repPoly.eval (d + m + B) := by
    dsimp only [finIsRowRepSC]
    rw [scCastOut_size]
    refine le_trans (scArray_size_le _ _ _ _ (repCellPoly.eval (d + m + B)) fun i => ?_) ?_
    · dsimp only [finIsRowRepCellSC]
      rw [scPipe_size, scShare_size, scPipeDirect_size, scPipeDirect_size, scWire_size]
      dsimp only [scOf]; rw [bitwiseOpCircuit_size]
      have h1 := hpin d m B
      simp only [repCellPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
    · simp only [repPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ (by omega)
  have hcolRep : (finIsColRepSC d m B hm0).c.size ≤ repPoly.eval (d + m + B) := by
    dsimp only [finIsColRepSC]
    rw [scCastOut_size]
    refine le_trans (scArray_size_le _ _ _ _ (repCellPoly.eval (d + m + B)) fun j => ?_) ?_
    · dsimp only [finIsColRepCellSC]
      rw [scPipe_size, scShare_size, scPipeDirect_size, scPipeDirect_size, scWire_size]
      dsimp only [scOf]; rw [bitwiseOpCircuit_size]
      have h1 := hpin d m B
      simp only [repCellPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      omega
    · simp only [repPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ (by omega)
  dsimp only [finGraphBaseSC]
  rw [scCastOut_size, scShare_size, scShare_size]
  simp only [Polynomial.eval_add]; omega

private lemma finGraphBaseSC_depth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finGraphBaseSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 ∧
      (finIsColRepSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 ∧
      (finIsRowRepSC d m B).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageSC_depth_S
  obtain ⟨cin, hcin⟩ := finInAllSC_depth
  obtain ⟨cpe, hcpe⟩ := propEquivCircuit_circuitDepth
  refine ⟨max ccd cin + 15 * cpe + 20, fun d m B hm0 => ?_⟩
  have hL1 : 1 ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_one (d + m + B)
  have hLle : Nat.log 2 (d + m + B + 2) ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_log2 (d + m + B)
  have hcd := hccd d m B
  have hin := hcin d m B
  have hm_wT_le : m + finWT d B ≤ 20 * (d + m + B + 2) ^ 3 := by
    have h1 := finWT_le d m B
    have h2 : d + m + B + 2 ≤ (d + m + B + 2) ^ 3 := Nat.le_self_pow (by decide) (d + m + B + 2)
    have h3 : (d + m + B) ^ 3 ≤ (d + m + B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : 1 ≤ (d + m + B + 2) ^ 3 := Nat.one_le_pow 3 (d + m + B + 2) (by omega)
    omega
  have hlog_pe : Nat.log 2 (m + finWT d B + 2) ≤ 15 * Nat.log 2 (d + m + B + 2) := by
    have h := log2_le_mul_log2 3 20 (d + m + B) (m + finWT d B) hm_wT_le
    have hc : Nat.log 2 (20 + 2) ≤ 5 := by decide
    have hmul : (2 * 3 + Nat.log 2 (20 + 2) + 1) * Nat.log 2 (d + m + B + 2) ≤
        15 * Nat.log 2 (d + m + B + 2) := Nat.mul_le_mul_right _ (by omega)
    exact le_trans h hmul
  have hpe : (propEquivSC m (finWT d B)).c.circuitDepth ≤ 15 * cpe * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    calc (propEquivSC m (finWT d B)).c.circuitDepth
        = (propEquivCircuit m (finWT d B)).circuitDepth := rfl
      _ ≤ cpe * Nat.log 2 (m + finWT d B + 2) := hcpe m (finWT d B)
      _ ≤ cpe * (15 * Nat.log 2 (d + m + B + 2)) := Nat.mul_le_mul_left cpe hlog_pe
      _ ≤ cpe * (15 * (Nat.log 2 (d + m + B + 2)) ^ 2) := Nat.mul_le_mul_left cpe (Nat.mul_le_mul_left 15 hLle)
      _ = 15 * cpe * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hlog_m : Nat.log 2 (m + 1) ≤ Nat.log 2 (d + m + B + 2) := Nat.log_mono_right (by omega)
  have hinPrep : (finInPrepSC d m B).c.circuitDepth ≤ max ccd cin * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finInPrepSC]
    refine le_trans (scShare_depth _ _) (max_le ?_ ?_)
    · exact le_trans hin (Nat.mul_le_mul_right _ (le_max_right _ _))
    · exact le_trans hcd (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hrowProp : (finRowPropSC d m B).c.circuitDepth ≤
      (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finRowPropSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    have hexp : (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
        max ccd cin * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        15 * cpe * (Nat.log 2 (d + m + B + 2)) ^ 2 + (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hcolProp : (finColPropSC d m B hm0).c.circuitDepth ≤
      (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finColPropSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    have hexp : (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
        max ccd cin * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        15 * cpe * (Nat.log 2 (d + m + B + 2)) ^ 2 + (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hpf := priorityFirstCircuit_circuitDepth m
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  have hexpAll : (max ccd cin + 15 * cpe + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      19 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hin_le : (finInAllSC d m B).c.circuitDepth ≤
      (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h1 := Nat.mul_le_mul_right ((Nat.log 2 (d + m + B + 2)) ^ 2) (le_max_right ccd cin)
    have hmul : (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
        max ccd cin * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        (15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hrowRep : (finIsRowRepSC d m B).c.circuitDepth ≤
      (max ccd cin + 15 * cpe + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finIsRowRepSC]; rw [scCastOut_depth]
    refine scArray_depth_le _ _ _ _ _ fun i => ?_
    dsimp only [finIsRowRepCellSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (max_le (c := (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        Nat.log 2 (d + m + B + 2) + 9) (by omega) ?_) _) _) ?_
    · refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
      rw [scWire_depth]; dsimp only [scOf]; omega
    · dsimp only [scOf]; omega
  have hcolRep : (finIsColRepSC d m B hm0).c.circuitDepth ≤
      (max ccd cin + 15 * cpe + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finIsColRepSC]; rw [scCastOut_depth]
    refine scArray_depth_le _ _ _ _ _ fun j => ?_
    dsimp only [finIsColRepCellSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (max_le (c := (max ccd cin + 15 * cpe + 1) * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        Nat.log 2 (d + m + B + 2) + 9) (by omega) ?_) _) _) ?_
    · refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
      rw [scWire_depth]; dsimp only [scOf]; omega
    · dsimp only [scOf]; omega
  refine ⟨?_, hcolRep, hrowRep⟩
  dsimp only [finGraphBaseSC]; rw [scCastOut_depth]
  refine le_trans (scShare_depth _ _) (max_le hcolRep (le_trans (scShare_depth _ _) (max_le hrowRep ?_)))
  have h1 := Nat.mul_le_mul_right ((Nat.log 2 (d + m + B + 2)) ^ 2) (le_max_left ccd cin)
  have h2 : (max ccd cin + 15 * cpe + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      max ccd cin * (Nat.log 2 (d + m + B + 2)) ^ 2 + (15 * cpe + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  omega

private lemma finGraphAndSptSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finGraphAndSptSC d m B hm0).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pgb, hpgb⟩ := finGraphBaseSC_size
  obtain ⟨ppop, hppop⟩ := popcountCircuit_size
  obtain ⟨plt, hplt⟩ := ltNatCircuit_size
  obtain ⟨pspt, hpspt⟩ := shortestPathTreeCircuit_correct_and_uniform.2.2.1
  let wCntPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  let popPoly : Polynomial ℕ := ppop.comp (Polynomial.X + wCntPoly)
  let ltPoly : Polynomial ℕ := plt.comp wCntPoly
  let degCellPoly : Polynomial ℕ :=
    Polynomial.X * (pgb + Polynomial.C 4) + popPoly + wCntPoly + ltPoly + pgb + Polynomial.C 7
  let degOkPoly : Polynomial ℕ :=
    Polynomial.X * (degCellPoly + Polynomial.C 1) + Polynomial.C 4 * (Polynomial.X + Polynomial.C 1)
  let sparsePoly : Polynomial ℕ := degOkPoly + degOkPoly + Polynomial.C 3
  let bipAdjPoly : Polynomial ℕ :=
    (Polynomial.C 4 * Polynomial.X ^ 2) * (pgb + Polynomial.C 17)
  let rootLPoly : Polynomial ℕ := pgb + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 10 * Polynomial.X
  let hasRootPoly : Polynomial ℕ := rootLPoly + Polynomial.C 4 * (Polynomial.X + Polynomial.C 1)
  let bipRootPoly : Polynomial ℕ := rootLPoly + Polynomial.X
  let sptPoly : Polynomial ℕ := bipAdjPoly + bipRootPoly + pspt.comp (Polynomial.C 2 * Polynomial.X)
  refine ⟨pgb + sparsePoly + hasRootPoly + bipRootPoly + sptPoly, fun d m B hm0 => ?_⟩
  have hgb := hpgb d m B hm0
  have hisCol_le : (finIsColRepSC d m B hm0).c.size ≤ pgb.eval (d + m + B) := by
    have h := hgb; dsimp only [finGraphBaseSC] at h
    rw [scCastOut_size, scShare_size, scShare_size] at h; omega
  have hisRow_le : (finIsRowRepSC d m B).c.size ≤ pgb.eval (d + m + B) := by
    have h := hgb; dsimp only [finGraphBaseSC] at h
    rw [scCastOut_size, scShare_size, scShare_size] at h; omega
  have hwCnt := finWCnt_le d m B
  have hpop_le : (popcountCircuit m (finWCnt m)).size ≤ popPoly.eval (d + m + B) := by
    have h := nat_poly_eval_mono ppop (show m + finWCnt m ≤ (d + m + B) + (2 * (d + m + B) + 4) by omega)
    have h1 := hppop m (finWCnt m)
    simpa only [popPoly, wCntPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C] using le_trans h1 h
  have hlt_le : (ltNatCircuit (finWCnt m)).size ≤ ltPoly.eval (d + m + B) := by
    have h := nat_poly_eval_mono plt (show finWCnt m ≤ 2 * (d + m + B) + 4 by omega)
    have h1 := hplt (finWCnt m)
    simpa only [ltPoly, wCntPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C] using le_trans h1 h
  have hkerOk : (finKerDegOkSC d m B hm0).c.size ≤ degOkPoly.eval (d + m + B) := by
    dsimp only [finKerDegOkSC]
    rw [scPipeDirect_size, scCastOut_size]; dsimp only [scOf]
    have hbt := balancedBoolTreeCircuit_size m false
    have harr := scArray_size_le _ _ _ (finKerDegCellSC d m B hm0) (degCellPoly.eval (d + m + B)) fun j => by
      dsimp only [finKerDegCellSC]
      rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipeDirect_size,
        scWire_size, scPipeDirect_size, scCastOut_size, scShare_size, scConst_size,
        scPipeDirect_size, scCastOut_size]
      dsimp only [scOf]; rw [bitwiseOpCircuit_size, bitwiseNotCircuit_size]
      have hhits := scArray_size_le _ _ _ (finKerDegHitSC d m B hm0 j) (pgb.eval (d + m + B) + 3) fun i => by
        dsimp only [finKerDegHitSC]; rw [scPipe_size]; dsimp only [scOf]; rw [bitwiseOpCircuit_size]; omega
      have hmul : m * (pgb.eval (d + m + B) + 3 + 1) ≤ (d + m + B) * (pgb.eval (d + m + B) + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [degCellPoly, wCntPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
    have hmul : m * (degCellPoly.eval (d + m + B) + 1) ≤ (d + m + B) * (degCellPoly.eval (d + m + B) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [degOkPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have himgOk : (finImgDegOkSC d m B hm0).c.size ≤ degOkPoly.eval (d + m + B) := by
    dsimp only [finImgDegOkSC]
    rw [scPipeDirect_size, scCastOut_size]; dsimp only [scOf]
    have hbt := balancedBoolTreeCircuit_size m false
    have harr := scArray_size_le _ _ _ (finImgDegCellSC d m B hm0) (degCellPoly.eval (d + m + B)) fun i => by
      dsimp only [finImgDegCellSC]
      rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipeDirect_size,
        scWire_size, scPipeDirect_size, scCastOut_size, scShare_size, scConst_size,
        scPipeDirect_size, scCastOut_size]
      dsimp only [scOf]; rw [bitwiseOpCircuit_size, bitwiseNotCircuit_size]
      have hhits := scArray_size_le _ _ _ (finImgDegHitSC d m B hm0 i) (pgb.eval (d + m + B) + 3) fun j => by
        dsimp only [finImgDegHitSC]; rw [scPipe_size]; dsimp only [scOf]; rw [bitwiseOpCircuit_size]; omega
      have hmul : m * (pgb.eval (d + m + B) + 3 + 1) ≤ (d + m + B) * (pgb.eval (d + m + B) + 4) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [degCellPoly, wCntPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
    have hmul : m * (degCellPoly.eval (d + m + B) + 1) ≤ (d + m + B) * (degCellPoly.eval (d + m + B) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [degOkPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hsparse : (finSparseOkSC d m B hm0).c.size ≤ sparsePoly.eval (d + m + B) := by
    dsimp only [finSparseOkSC]
    rw [scPipeDirect_size, scCastOut_size, scShare_size]; dsimp only [scOf]; rw [bitwiseOpCircuit_size]
    simp only [sparsePoly, Polynomial.eval_add, Polynomial.eval_C]; omega
  have hbipAdj : (finBipAdjSC d m B hm0).c.size ≤ bipAdjPoly.eval (d + m + B) := by
    dsimp only [finBipAdjSC]; rw [scCastOut_size]
    have hcell : ∀ ab, (finBipAdjCellSC d m B hm0 ab).c.size ≤ pgb.eval (d + m + B) + 16 := fun ab => by
      dsimp only [finBipAdjCellSC]
      split_ifs
      · rw [scConst_size]; omega
      · dsimp only [finBipAdjEdgeSC]; rw [scPipe_size]; dsimp only [scOf]
        have hbt := balancedBoolTreeCircuit_size 3 false; omega
      · dsimp only [finBipAdjEdgeSC]; rw [scPipe_size]; dsimp only [scOf]
        have hbt := balancedBoolTreeCircuit_size 3 false; omega
      · rw [scConst_size]; omega
    have harr := scArray_size_le _ _ _ (finBipAdjCellSC d m B hm0) (pgb.eval (d + m + B) + 16) hcell
    have hsq : (m + m) * (m + m) ≤ 4 * (d + m + B) ^ 2 := by
      have : (m + m) * (m + m) = 4 * (m * m) := by ring
      rw [this, sq]; exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))
    simp only [bipAdjPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    exact le_trans harr (Nat.mul_le_mul hsq (by omega))
  have hrootL : (finBipRootLSC d m B hm0).c.size ≤ rootLPoly.eval (d + m + B) := by
    dsimp only [finBipRootLSC]; rw [scPipeDirect_size]; dsimp only [scOf]
    have hpf := priorityFirstCircuit_size m
    have hmsq : m * m ≤ (d + m + B) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h6msq : 6 * m * m ≤ 6 * (d + m + B) ^ 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left 6 hmsq
    simp only [rootLPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hhasRoot : (finHasRootSC d m B hm0).c.size ≤ hasRootPoly.eval (d + m + B) := by
    dsimp only [finHasRootSC]; rw [scPipeDirect_size]; dsimp only [scOf]
    have hbt := balancedBoolTreeCircuit_size m true
    simp only [hasRootPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have hbipRoot : (finBipRootSC d m B hm0).c.size ≤ bipRootPoly.eval (d + m + B) := by
    dsimp only [finBipRootSC]; rw [scShare_size, scConst_size]
    simp only [bipRootPoly, Polynomial.eval_add, Polynomial.eval_X]; omega
  have hspt : (finSptSC d m B hm0).c.size ≤ sptPoly.eval (d + m + B) := by
    dsimp only [finSptSC]; rw [scPipeDirect_size, scShare_size]; dsimp only [scOf]
    have hs1 := hpspt (m + m)
    have hs2 := nat_poly_eval_mono pspt (show m + m ≤ 2 * (d + m + B) by omega)
    have hs3 : (shortestPathTreeCircuit (m + m)).size ≤
        (pspt.comp (Polynomial.C 2 * Polynomial.X)).eval (d + m + B) := by
      simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using le_trans hs1 hs2
    simp only [sptPoly, Polynomial.eval_add]; omega
  dsimp only [finGraphAndSptSC]
  rw [scCastOut_size, scShare_size, scShare_size, scShare_size, scShare_size]
  simp only [Polynomial.eval_add]; omega

private lemma finGraphAndSptSC_depth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finGraphAndSptSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨cgb, hcgb⟩ := finGraphBaseSC_depth
  obtain ⟨cpop, hcpop⟩ := popcountCircuit_circuitDepth
  obtain ⟨clt, hclt⟩ := ltNatCircuit_circuitDepth
  obtain ⟨cspt, hcspt⟩ := shortestPathTreeCircuit_correct_and_uniform.2.2.2
  refine ⟨cgb + 6 * cpop + 6 * clt + 25 * cspt + 30, fun d m B hm0 => ?_⟩
  have hL1 : 1 ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_one (d + m + B)
  have hLle : Nat.log 2 (d + m + B + 2) ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_log2 (d + m + B)
  obtain ⟨hgb, hcol, hrow⟩ := hcgb d m B hm0
  have hlog_m1 : Nat.log 2 (m + 1) ≤ Nat.log 2 (d + m + B + 2) := Nat.log_mono_right (by omega)
  have hlog_m4 : Nat.log 2 (m + 4) ≤ 5 * Nat.log 2 (d + m + B + 2) := by
    have h := log2_le_mul_log2 1 2 (d + m + B) (m + 2) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (2 + 2) = 2 := by decide
    rw [hc] at h
    have heq : m + 4 = (m + 2) + 2 := by omega
    rw [heq]; exact le_trans h (Nat.mul_le_mul_right _ (by decide))
  have hlog_wCnt : Nat.log 2 (finWCnt m + 2) ≤ 6 * Nat.log 2 (d + m + B + 2) := by
    have hw := finWCnt_le d m B
    have h := log2_le_mul_log2 1 4 (d + m + B) (finWCnt m) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (4 + 2) ≤ 3 := by decide
    exact le_trans h (Nat.mul_le_mul_right _ (by omega))
  have hlog_2m2 : Nat.log 2 (m + m + 2) ≤ 5 * Nat.log 2 (d + m + B + 2) := by
    have h := log2_le_mul_log2 1 2 (d + m + B) (m + m) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (2 + 2) = 2 := by decide
    rw [hc] at h; exact le_trans h (Nat.mul_le_mul_right _ (by decide))
  have hpop : (popcountCircuit m (finWCnt m)).circuitDepth ≤ 6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 + 3 := by
    have h := hcpop m (finWCnt m)
    have hm1 : cpop * Nat.log 2 (m + 4) ≤ cpop * (6 * (Nat.log 2 (d + m + B + 2)) ^ 2) :=
      Nat.mul_le_mul_left cpop (le_trans hlog_m4 (by have := Nat.mul_le_mul_left 5 hLle; omega))
    have hm2 : cpop * (6 * (Nat.log 2 (d + m + B + 2)) ^ 2) = 6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hlt : (ltNatCircuit (finWCnt m)).circuitDepth ≤ 6 * clt * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h := hclt (finWCnt m)
    have hm1 : clt * Nat.log 2 (finWCnt m + 2) ≤ clt * (6 * (Nat.log 2 (d + m + B + 2)) ^ 2) :=
      Nat.mul_le_mul_left clt (le_trans hlog_wCnt (Nat.mul_le_mul_left 6 hLle))
    have hm2 : clt * (6 * (Nat.log 2 (d + m + B + 2)) ^ 2) = 6 * clt * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  have hor := bitwiseOpCircuit_circuitDepth 1 false
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have hbtM := balancedBoolTreeCircuit_circuitDepth m false
  have hbtMOr := balancedBoolTreeCircuit_circuitDepth m true
  have hbt3 := balancedBoolTreeCircuit_circuitDepth 3 false
  have hpf := priorityFirstCircuit_circuitDepth m
  have hexp10 : (cgb + 6 * cpop + 6 * clt + 10) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      6 * clt * (Nat.log 2 (d + m + B + 2)) ^ 2 + 10 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexp20 : (cgb + 6 * cpop + 6 * clt + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (cgb + 6 * cpop + 6 * clt + 10) * (Nat.log 2 (d + m + B + 2)) ^ 2 + 10 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexp25 : (cgb + 6 * cpop + 6 * clt + 25) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (cgb + 6 * cpop + 6 * clt + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 + 5 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexp28 : (cgb + 6 * cpop + 6 * clt + 28) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (cgb + 6 * cpop + 6 * clt + 25) * (Nat.log 2 (d + m + B + 2)) ^ 2 + 3 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hkerOk : (finKerDegOkSC d m B hm0).c.circuitDepth ≤
      (cgb + 6 * cpop + 6 * clt + 25) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finKerDegOkSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]; dsimp only [scOf]
    have harr := scArray_depth_le _ _ _ (finKerDegCellSC d m B hm0)
        ((cgb + 6 * cpop + 6 * clt + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2) fun j => by
      dsimp only [finKerDegCellSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]; dsimp only [scOf]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := (cgb + 6 * cpop + 6 * clt + 10) * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ ?_) _) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
        rw [scWire_depth]; dsimp only [scOf]; omega
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]; dsimp only [scOf]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
        rw [scConst_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (max_le (c := cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 +
            6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 + 6) ?_ (Nat.zero_le _)) _) _) ?_
        · refine le_trans (scPipeDirect_depth _ _) ?_
          rw [scCastOut_depth]; dsimp only [scOf]
          have ha := scArray_depth_le _ _ _ (finKerDegHitSC d m B hm0 j)
              (cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 2) fun i => by
            dsimp only [finKerDegHitSC]; refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]; omega
          omega
        · omega
      · omega
    omega
  have himgOk : (finImgDegOkSC d m B hm0).c.circuitDepth ≤
      (cgb + 6 * cpop + 6 * clt + 25) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finImgDegOkSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]; dsimp only [scOf]
    have harr := scArray_depth_le _ _ _ (finImgDegCellSC d m B hm0)
        ((cgb + 6 * cpop + 6 * clt + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2) fun i => by
      dsimp only [finImgDegCellSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]; dsimp only [scOf]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := (cgb + 6 * cpop + 6 * clt + 10) * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ ?_) _) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
        rw [scWire_depth]; dsimp only [scOf]; omega
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]; dsimp only [scOf]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
        rw [scConst_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (max_le (c := cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 +
            6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 + 6) ?_ (Nat.zero_le _)) _) _) ?_
        · refine le_trans (scPipeDirect_depth _ _) ?_
          rw [scCastOut_depth]; dsimp only [scOf]
          have ha := scArray_depth_le _ _ _ (finImgDegHitSC d m B hm0 i)
              (cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 2) fun j => by
            dsimp only [finImgDegHitSC]; refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]; omega
          omega
        · omega
      · omega
    omega
  have hsparse : (finSparseOkSC d m B hm0).c.circuitDepth ≤
      (cgb + 6 * cpop + 6 * clt + 28) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finSparseOkSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]; dsimp only [scOf]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (max_le hkerOk himgOk) _) _) ?_
    omega
  have hbipAdj : (finBipAdjSC d m B hm0).c.circuitDepth ≤ cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 6 := by
    dsimp only [finBipAdjSC]; rw [scCastOut_depth]
    refine scArray_depth_le _ _ _ _ _ fun ab => ?_
    dsimp only [finBipAdjCellSC]
    split_ifs
    · rw [scConst_depth]; omega
    · dsimp only [finBipAdjEdgeSC]; refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]
      have : Nat.log 2 (3 + 1) = 2 := by decide
      omega
    · dsimp only [finBipAdjEdgeSC]; refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]
      have : Nat.log 2 (3 + 1) = 2 := by decide
      omega
    · rw [scConst_depth]; omega
  have hrootL : (finBipRootLSC d m B hm0).c.circuitDepth ≤
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + Nat.log 2 (d + m + B + 2) + 8 := by
    dsimp only [finBipRootLSC]; refine le_trans (scPipeDirect_depth _ _) ?_; dsimp only [scOf]; omega
  have hhasRoot : (finHasRootSC d m B hm0).c.circuitDepth ≤
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 2 * Nat.log 2 (d + m + B + 2) + 11 := by
    dsimp only [finHasRootSC]; refine le_trans (scPipeDirect_depth _ _) ?_; dsimp only [scOf]; omega
  have hbipRoot : (finBipRootSC d m B hm0).c.circuitDepth ≤
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + Nat.log 2 (d + m + B + 2) + 8 := by
    dsimp only [finBipRootSC]; refine le_trans (scShare_depth _ _) ?_
    rw [scConst_depth]; exact max_le hrootL (Nat.zero_le _)
  have hspt : (finSptSC d m B hm0).c.circuitDepth ≤
      (cgb + 25 * cspt + 15) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finSptSC]; refine le_trans (scPipeDirect_depth _ _) ?_; dsimp only [scOf]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    have hmax : max (finBipAdjSC d m B hm0).c.circuitDepth (finBipRootSC d m B hm0).c.circuitDepth ≤
        cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + Nat.log 2 (d + m + B + 2) + 8 := max_le (by omega) hbipRoot
    have hspt0 := hcspt (m + m)
    have hsq : (Nat.log 2 (m + m + 2)) ^ 2 ≤ 25 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
      have := Nat.mul_le_mul hlog_2m2 hlog_2m2
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using this
    have hspt1 : (shortestPathTreeCircuit (m + m)).circuitDepth ≤
        25 * cspt * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
      calc (shortestPathTreeCircuit (m + m)).circuitDepth
          ≤ cspt * (Nat.log 2 (m + m + 2)) ^ 2 := hspt0
        _ ≤ cspt * (25 * (Nat.log 2 (d + m + B + 2)) ^ 2) := Nat.mul_le_mul_left cspt hsq
        _ = 25 * cspt * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    have hexp : (cgb + 25 * cspt + 15) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
        cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 25 * cspt * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        15 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hexpTot : (cgb + 6 * cpop + 6 * clt + 25 * cspt + 30) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 6 * cpop * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      6 * clt * (Nat.log 2 (d + m + B + 2)) ^ 2 + 25 * cspt * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      30 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexpSpt : (cgb + 25 * cspt + 15) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgb * (Nat.log 2 (d + m + B + 2)) ^ 2 + 25 * cspt * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  dsimp only [finGraphAndSptSC]; rw [scCastOut_depth]
  refine le_trans (scShare_depth _ _) (max_le ?_ (by omega))
  refine le_trans (scShare_depth _ _) (max_le ?_ (by omega))
  refine le_trans (scShare_depth _ _) (max_le ?_ (by omega))
  refine le_trans (scShare_depth _ _) (max_le (by omega) (by omega))

private lemma finInAllSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finInAllSC (p 0) (finNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWInt (d3 0 p) (B3 0 p)
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWT (d3 0 p) (B3 0 p)
  let out3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => clearDenomOut (d3 0 p) (m3 0 p) (B3 0 p)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 := ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hout3 : IsLogspaceComputableFn 3 out3 :=
    ls_add (ls_add (ls_add (ls_add (ls_add hm3 (ls_mul (ls_mul hd3 hm3) hwInt3))
      (ls_mul (ls_mul hm3 hd3) hwInt3)) (ls_mul (ls_mul hm3 hm3) hwT3))
      (ls_mul (ls_mul hm3 hm3) hwT3)) (ls_mul hm3 hm3)
  dsimp only [finInAllSC]
  refine scPipeDirect_hasParamDirectGen _ _
    (clearDenomStageCircuit_hasParamDirectGen_param d3 m3 B3 hd3 hm3 hB3) ?_
  refine scPipeDirect_hasParamDirectGen _ _ ?_ (bitwiseNotCircuit_hasParamDirectGen m3 hm3)
  refine wirePermCircuit_hasParamDirectGen out3 m3 _ hout3 hm3 ?_
  have hi := ls_proj (k := 4) (Fin.last 3)
  have hm4 := isLogspaceComputableFn_weakenLast hm3
  exact isLogspaceComputableFn_congr (fun _ a => by dsimp only [m3]; split_ifs <;> rfl)
    (ls_ifLt hi hm4 hi (ls_const 0))

private lemma finInPrepSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finInPrepSC (p 0) (finNZ (p 1)) (p 2)).c) :=
  scShare_hasParamDirectGen _ _ finInAllSC_gen_3
    (clearDenomStageCircuit_hasParamDirectGen_param _ _ _ (ls_proj 0) (ls_finNZ (ls_proj 1)) (ls_proj 2))

private lemma finRowPropSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finRowPropSC (p 0) (finNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWInt (d3 0 p) (B3 0 p)
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWT (d3 0 p) (B3 0 p)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 := ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  dsimp only [finRowPropSC]
  refine scPipe_hasParamDirectGen _ _ _ finInPrepSC_gen_3 (propEquivCircuit_hasParamDirectGen m3 wT3 hm3 hwT3) ?_
  have hd4 := isLogspaceComputableFn_weakenLast hd3
  have hm4 := isLogspaceComputableFn_weakenLast hm3
  have hwInt4 := isLogspaceComputableFn_weakenLast hwInt3
  have hwT4 := isLogspaceComputableFn_weakenLast hwT3
  have hb := ls_proj (k := 4) (Fin.last 3)
  have htNum4 := ls_add (ls_add hm4 (ls_mul (ls_mul hd4 hm4) hwInt4)) (ls_mul (ls_mul hm4 hd4) hwInt4)
  have hni4 := ls_add hm4 (ls_mul (ls_mul hm4 hm4) hwT4)
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d3, m3, B3, wInt3, wT3, finTNumOff, finWInt, finWT]; split_ifs <;> rfl)
    (ls_ifLt hb hni4 (ls_ifLt hb hm4 hb (ls_add (ls_add hm4 htNum4) (ls_sub hb hm4))) (ls_const 0))

private lemma finColPropSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finColPropSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  let wInt3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWInt (d3 0 p) (B3 0 p)
  let wT3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finWT (d3 0 p) (B3 0 p)
  have hwInt3 : IsLogspaceComputableFn 3 wInt3 := ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 wT3 :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  dsimp only [finColPropSC]
  refine scPipe_hasParamDirectGen _ _ _ finInPrepSC_gen_3 (propEquivCircuit_hasParamDirectGen m3 wT3 hm3 hwT3) ?_
  have hd4 := isLogspaceComputableFn_weakenLast hd3
  have hm4 := isLogspaceComputableFn_weakenLast hm3
  have hwInt4 := isLogspaceComputableFn_weakenLast hwInt3
  have hwT4 := isLogspaceComputableFn_weakenLast hwT3
  have hb := ls_proj (k := 4) (Fin.last 3)
  have htNum4 := ls_add (ls_add hm4 (ls_mul (ls_mul hd4 hm4) hwInt4)) (ls_mul (ls_mul hm4 hd4) hwInt4)
  have hni4 := ls_add hm4 (ls_mul (ls_mul hm4 hm4) hwT4)
  have hrest := ls_sub hb hm4
  have hij := ls_div hrest hwT4
  have hbit := ls_mod hrest hwT4
  have hi := ls_div hij hm4
  have hj := ls_mod hij hm4
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [d3, m3, B3, wInt3, wT3, finTNumOff, finWInt, finWT]; split_ifs <;> rfl)
    (ls_ifLt hb hni4
      (ls_ifLt hb hm4 hb
        (ls_add (ls_add (ls_add hm4 htNum4) (ls_mul (ls_add (ls_mul hj hm4) hi) hwT4)) hbit))
      (ls_const 0))

private lemma finIsRowRepSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finIsRowRepSC (p 0) (finNZ (p 1)) (p 2)).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  dsimp only [finIsRowRepSC]
  refine scCastOut_hasParamDirectGen _ _ ?_
  refine scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) m3 (fun _ p => finNZ_pos (p 1)) _
    hni3 (ls_const 1) hm3 ?_
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hi4 : IsLogspaceComputableFn 4 (fun _ q => (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1) :=
    ls_finClamp (fun _ q => finNZ_pos (q 1)) (ls_proj (Fin.last 3)) hm4
  dsimp only [finIsRowRepCellSC]
  have hslice : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipeDirect (finRowPropSC (q 0) (finNZ (q 1)) (q 2))
        (scWire (finNZ (q 1) * finNZ (q 1)) (finNZ (q 1)) fun j =>
          ⟨(finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1 * finNZ (q 1) + j.1,
            mul_add_lt_mul_left (finClamp _ _ _).2 j.2⟩)).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finRowPropSC_gen_3) ?_
    refine wirePermCircuit_hasParamDirectGen _ _ _ (ls_mul hm4 hm4) hm4 ?_
    have hm5 := isLogspaceComputableFn_weakenLast hm4
    have hi5 := isLogspaceComputableFn_weakenLast hi4
    have hj5 := ls_proj (k := 5) (Fin.last 4)
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hj5 hm5 (ls_add (ls_mul hi5 hm5) hj5) (ls_const 0))
  have hr := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (priorityFirstCircuit (finNZ (q 1)))
      (priorityFirstCircuit_numInputs _) (priorityFirstCircuit_numOutputs _))
    hslice (priorityFirstCircuit_hasParamDirectGen _ hm4)
  have hpair := scShare_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finInAllSC_gen_3) hr
  refine scPipe_hasParamDirectGen _ _ _ hpair (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm5 := isLogspaceComputableFn_weakenLast hm4
  have hi5 := isLogspaceComputableFn_weakenLast hi4
  have hb5 := ls_proj (k := 5) (Fin.last 4)
  exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb5 (ls_const 2) (ls_ifEq hb5 (ls_const 0) hi5 (ls_add hm5 hi5)) (ls_const 0))

private lemma finIsColRepSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finIsColRepSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  dsimp only [finIsColRepSC]
  refine scCastOut_hasParamDirectGen _ _ ?_
  refine scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) m3 (fun _ p => finNZ_pos (p 1)) _
    hni3 (ls_const 1) hm3 ?_
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hj4 : IsLogspaceComputableFn 4 (fun _ q => (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1) :=
    ls_finClamp (fun _ q => finNZ_pos (q 1)) (ls_proj (Fin.last 3)) hm4
  dsimp only [finIsColRepCellSC]
  have hslice : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipeDirect (finColPropSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)))
        (scWire (finNZ (q 1) * finNZ (q 1)) (finNZ (q 1)) fun i =>
          ⟨(finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1 * finNZ (q 1) + i.1,
            mul_add_lt_mul_left (finClamp _ _ _).2 i.2⟩)).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finColPropSC_gen_3) ?_
    refine wirePermCircuit_hasParamDirectGen _ _ _ (ls_mul hm4 hm4) hm4 ?_
    have hm5 := isLogspaceComputableFn_weakenLast hm4
    have hj5 := isLogspaceComputableFn_weakenLast hj4
    have hi5 := ls_proj (k := 5) (Fin.last 4)
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hi5 hm5 (ls_add (ls_mul hj5 hm5) hi5) (ls_const 0))
  have hc := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (priorityFirstCircuit (finNZ (q 1)))
      (priorityFirstCircuit_numInputs _) (priorityFirstCircuit_numOutputs _))
    hslice (priorityFirstCircuit_hasParamDirectGen _ hm4)
  have hpair := scShare_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finInAllSC_gen_3) hc
  refine scPipe_hasParamDirectGen _ _ _ hpair (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
  have hm5 := isLogspaceComputableFn_weakenLast hm4
  have hj5 := isLogspaceComputableFn_weakenLast hj4
  have hb5 := ls_proj (k := 5) (Fin.last 4)
  exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt hb5 (ls_const 2) (ls_ifEq hb5 (ls_const 0) hj5 (ls_add hm5 hj5)) (ls_const 0))

private lemma finGraphBaseSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finGraphBaseSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) :=
  scCastOut_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _ finIsColRepSC_gen_3
      (scShare_hasParamDirectGen _ _ finIsRowRepSC_gen_3
        (clearDenomStageCircuit_hasParamDirectGen_param _ _ _ (ls_proj 0) (ls_finNZ (ls_proj 1)) (ls_proj 2))))

private lemma finKerDegOkSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finKerDegOkSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  dsimp only [finKerDegOkSC]
  refine scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen _ _
      (scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) m3 (fun _ p => finNZ_pos (p 1)) _
        hni3 (ls_const 1) hm3 ?_))
    (balancedBoolTreeCircuit_hasParamDirectGen m3 false hm3)
  have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
  have hni4 : IsLogspaceComputableFn 4 (fun _ q => finNi (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwCnt4 : IsLogspaceComputableFn 4 (fun _ q => finWCnt (finNZ (q 1))) :=
    ls_add (ls_log2 (ls_add (ls_mul (ls_const 2) hm4) (ls_const 2))) (ls_const 2)
  have hj4 : IsLogspaceComputableFn 4 (fun _ q => (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1) :=
    ls_finClamp (fun _ q => finNZ_pos (q 1)) (ls_proj (Fin.last 3)) hm4
  dsimp only [finKerDegCellSC]
  have hhits : HasParamDirectCircuitGen 4 (fun _ q =>
      (scCastOut (mul_one (finNZ (q 1)))
        (scArray (finNi (q 0) (finNZ (q 1)) (q 2)) 1 (finNZ (q 1))
          (finKerDegHitSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
            (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1)))))).c) := by
    refine scCastOut_hasParamDirectGen _ _
      (scArray_hasParamDirectGen_clamped _ (fun _ _ => 1) _ (fun _ q => finNZ_pos (q 1)) _
        hni4 (ls_const 1) hm4 ?_)
    dsimp only [finKerDegHitSC]
    refine scPipe_hasParamDirectGen _ _ _
      (hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast finGraphBaseSC_gen_3))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
    have hd6 : IsLogspaceComputableFn 6 (fun _ a => a 0) := ls_proj 0
    have hm6 : IsLogspaceComputableFn 6 (fun _ a => finNZ (a 1)) := ls_finNZ (ls_proj 1)
    have hB6 : IsLogspaceComputableFn 6 (fun _ a => a 2) := ls_proj 2
    have hj6 : IsLogspaceComputableFn 6 (fun _ a => (finClamp (a 3) (finNZ (a 1)) (finNZ_pos (a 1))).1) :=
      ls_finClamp (fun _ a => finNZ_pos (a 1)) (ls_proj 3) hm6
    have hi6 : IsLogspaceComputableFn 6 (fun _ a => (finClamp (a 4) (finNZ (a 1)) (finNZ_pos (a 1))).1) :=
      ls_finClamp (fun _ a => finNZ_pos (a 1)) (ls_proj 4) hm6
    have hb6 : IsLogspaceComputableFn 6 (fun _ a => a (Fin.last 5)) := ls_proj (Fin.last 5)
    have hwInt6 := ls_add (ls_add (ls_mul (ls_mul hd6 hd6) hB6) hB6) (ls_const 5)
    have hwT6 := ls_add (ls_add (ls_mul (ls_const 2) hwInt6) (ls_log2 (ls_add hd6 (ls_const 1)))) (ls_const 2)
    have htNum6 := ls_add (ls_add hm6 (ls_mul (ls_mul hd6 hm6) hwInt6)) (ls_mul (ls_mul hm6 hd6) hwInt6)
    have htDen6 := ls_add htNum6 (ls_mul (ls_mul hm6 hm6) hwT6)
    have harc6 := ls_add htDen6 (ls_mul (ls_mul hm6 hm6) hwT6)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; split_ifs <;> rfl)
      (ls_ifLt hb6 (ls_const 2)
        (ls_ifEq hb6 (ls_const 0) (ls_add hm6 hi6)
          (ls_add (ls_add (ls_add (ls_add hm6 hm6) harc6) (ls_mul hi6 hm6)) hj6))
        (ls_const 0))
  have hdeg := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (popcountCircuit (finNZ (q 1)) (finWCnt (finNZ (q 1))))
      (popcountCircuit_numInputs _ _) (popcountCircuit_numOutputs _ _))
    hhits (popcountCircuit_hasParamDirectGen _ _ hm4 hwCnt4)
  have hthree : HasParamDirectCircuitGen 4 (fun _ q =>
      (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) (finWCnt (finNZ (q 1)))
        (fun b => decide ((3 / 2 ^ b.1) % 2 = 1))).c) := by
    refine constCircuit_hasParamDirectGen _ _ _ hni4 hwCnt4 ?_
    have hb5 := ls_proj (k := 5) (Fin.last 4)
    have hw5 := isLogspaceComputableFn_weakenLast hwCnt4
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only; split_ifs with h1 h2 <;> simp_all)
      (ls_ifLt hb5 hw5 (ls_ifEq (ls_bitTest (ls_const 3) hb5) (ls_const 1) (ls_const 1) (ls_const 0)) (ls_const 0))
  have hle2 := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (ltNatCircuit (finWCnt (finNZ (q 1))))
      (ltNatCircuit_numInputs _) (ltNatCircuit_numOutputs _))
    (scCastOut_hasParamDirectGen (fun _ q => (two_mul (finWCnt (finNZ (q 1)))).symm) _
      (scShare_hasParamDirectGen _ _ hdeg hthree))
    (ltNatCircuit_hasParamDirectGen _ hwCnt4)
  have hcolJ : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipeDirect (finIsColRepSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)))
        (scWire (finNZ (q 1)) 1 fun _ => finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1)))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finIsColRepSC_gen_3) ?_
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hm4 (ls_const 1) ?_
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last 4)) (ls_const 1) (isLogspaceComputableFn_weakenLast hj4) (ls_const 0))
  have hnotCol := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    hcolJ (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  exact scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hnotCol hle2))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))

private lemma finImgDegOkSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finImgDegOkSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  dsimp only [finImgDegOkSC]
  refine scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen _ _
      (scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) m3 (fun _ p => finNZ_pos (p 1)) _
        hni3 (ls_const 1) hm3 ?_))
    (balancedBoolTreeCircuit_hasParamDirectGen m3 false hm3)
  have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
  have hni4 : IsLogspaceComputableFn 4 (fun _ q => finNi (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwCnt4 : IsLogspaceComputableFn 4 (fun _ q => finWCnt (finNZ (q 1))) :=
    ls_add (ls_log2 (ls_add (ls_mul (ls_const 2) hm4) (ls_const 2))) (ls_const 2)
  have hi4 : IsLogspaceComputableFn 4 (fun _ q => (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1))).1) :=
    ls_finClamp (fun _ q => finNZ_pos (q 1)) (ls_proj (Fin.last 3)) hm4
  dsimp only [finImgDegCellSC]
  have hhits : HasParamDirectCircuitGen 4 (fun _ q =>
      (scCastOut (mul_one (finNZ (q 1)))
        (scArray (finNi (q 0) (finNZ (q 1)) (q 2)) 1 (finNZ (q 1))
          (finImgDegHitSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
            (finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1)))))).c) := by
    refine scCastOut_hasParamDirectGen _ _
      (scArray_hasParamDirectGen_clamped _ (fun _ _ => 1) _ (fun _ q => finNZ_pos (q 1)) _
        hni4 (ls_const 1) hm4 ?_)
    dsimp only [finImgDegHitSC]
    refine scPipe_hasParamDirectGen _ _ _
      (hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast finGraphBaseSC_gen_3))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)) ?_
    have hd6 : IsLogspaceComputableFn 6 (fun _ a => a 0) := ls_proj 0
    have hm6 : IsLogspaceComputableFn 6 (fun _ a => finNZ (a 1)) := ls_finNZ (ls_proj 1)
    have hB6 : IsLogspaceComputableFn 6 (fun _ a => a 2) := ls_proj 2
    have hi6 : IsLogspaceComputableFn 6 (fun _ a => (finClamp (a 3) (finNZ (a 1)) (finNZ_pos (a 1))).1) :=
      ls_finClamp (fun _ a => finNZ_pos (a 1)) (ls_proj 3) hm6
    have hj6 : IsLogspaceComputableFn 6 (fun _ a => (finClamp (a 4) (finNZ (a 1)) (finNZ_pos (a 1))).1) :=
      ls_finClamp (fun _ a => finNZ_pos (a 1)) (ls_proj 4) hm6
    have hb6 : IsLogspaceComputableFn 6 (fun _ a => a (Fin.last 5)) := ls_proj (Fin.last 5)
    have hwInt6 := ls_add (ls_add (ls_mul (ls_mul hd6 hd6) hB6) hB6) (ls_const 5)
    have hwT6 := ls_add (ls_add (ls_mul (ls_const 2) hwInt6) (ls_log2 (ls_add hd6 (ls_const 1)))) (ls_const 2)
    have htNum6 := ls_add (ls_add hm6 (ls_mul (ls_mul hd6 hm6) hwInt6)) (ls_mul (ls_mul hm6 hd6) hwInt6)
    have htDen6 := ls_add htNum6 (ls_mul (ls_mul hm6 hm6) hwT6)
    have harc6 := ls_add htDen6 (ls_mul (ls_mul hm6 hm6) hwT6)
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; split_ifs <;> rfl)
      (ls_ifLt hb6 (ls_const 2)
        (ls_ifEq hb6 (ls_const 0) hj6
          (ls_add (ls_add (ls_add (ls_add hm6 hm6) harc6) (ls_mul hi6 hm6)) hj6))
        (ls_const 0))
  have hdeg := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (popcountCircuit (finNZ (q 1)) (finWCnt (finNZ (q 1))))
      (popcountCircuit_numInputs _ _) (popcountCircuit_numOutputs _ _))
    hhits (popcountCircuit_hasParamDirectGen _ _ hm4 hwCnt4)
  have hthree : HasParamDirectCircuitGen 4 (fun _ q =>
      (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) (finWCnt (finNZ (q 1)))
        (fun b => decide ((3 / 2 ^ b.1) % 2 = 1))).c) := by
    refine constCircuit_hasParamDirectGen _ _ _ hni4 hwCnt4 ?_
    have hb5 := ls_proj (k := 5) (Fin.last 4)
    have hw5 := isLogspaceComputableFn_weakenLast hwCnt4
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only; split_ifs with h1 h2 <;> simp_all)
      (ls_ifLt hb5 hw5 (ls_ifEq (ls_bitTest (ls_const 3) hb5) (ls_const 1) (ls_const 1) (ls_const 0)) (ls_const 0))
  have hle2 := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (ltNatCircuit (finWCnt (finNZ (q 1))))
      (ltNatCircuit_numInputs _) (ltNatCircuit_numOutputs _))
    (scCastOut_hasParamDirectGen (fun _ q => (two_mul (finWCnt (finNZ (q 1)))).symm) _
      (scShare_hasParamDirectGen _ _ hdeg hthree))
    (ltNatCircuit_hasParamDirectGen _ hwCnt4)
  have hrowI : HasParamDirectCircuitGen 4 (fun _ q =>
      (scPipeDirect (finIsRowRepSC (q 0) (finNZ (q 1)) (q 2))
        (scWire (finNZ (q 1)) 1 fun _ => finClamp (q (Fin.last 3)) (finNZ (q 1)) (finNZ_pos (q 1)))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ (hasParamDirectCircuitGen_weakenLast finIsRowRepSC_gen_3) ?_
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hm4 (ls_const 1) ?_
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last 4)) (ls_const 1) (isLogspaceComputableFn_weakenLast hi4) (ls_const 0))
  have hnotRow := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    hrowI (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  exact scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hnotRow hle2))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))

private lemma finBipAdjEdgeSC_gen_4
    (jFn iFn : ℕ → (Fin 4 → ℕ) → ℕ)
    (hj : IsLogspaceComputableFn 4 jFn) (hi : IsLogspaceComputableFn 4 iFn)
    (hj_lt : ∀ n q, jFn n q < finNZ (q 1)) (hi_lt : ∀ n q, iFn n q < finNZ (q 1)) :
    HasParamDirectCircuitGen 4 (fun n q =>
      (finBipAdjEdgeSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
        ⟨jFn n q, hj_lt n q⟩ ⟨iFn n q, hi_lt n q⟩).c) := by
  dsimp only [finBipAdjEdgeSC]
  refine scPipe_hasParamDirectGen _ _ _ (hasParamDirectCircuitGen_weakenLast finGraphBaseSC_gen_3)
    (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3)) ?_
  have hd5 : IsLogspaceComputableFn 5 (fun _ a => a 0) := ls_proj 0
  have hm5 : IsLogspaceComputableFn 5 (fun _ a => finNZ (a 1)) := ls_finNZ (ls_proj 1)
  have hB5 : IsLogspaceComputableFn 5 (fun _ a => a 2) := ls_proj 2
  have hj5 := isLogspaceComputableFn_weakenLast hj
  have hi5 := isLogspaceComputableFn_weakenLast hi
  have hk5 := ls_proj (k := 5) (Fin.last 4)
  have hwInt5 := ls_add (ls_add (ls_mul (ls_mul hd5 hd5) hB5) hB5) (ls_const 5)
  have hwT5 := ls_add (ls_add (ls_mul (ls_const 2) hwInt5) (ls_log2 (ls_add hd5 (ls_const 1)))) (ls_const 2)
  have htNum5 := ls_add (ls_add hm5 (ls_mul (ls_mul hd5 hm5) hwInt5)) (ls_mul (ls_mul hm5 hd5) hwInt5)
  have htDen5 := ls_add htNum5 (ls_mul (ls_mul hm5 hm5) hwT5)
  have harc5 := ls_add htDen5 (ls_mul (ls_mul hm5 hm5) hwT5)
  exact isLogspaceComputableFn_congr
    (fun _ a => by dsimp only [finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; split_ifs <;> rfl)
    (ls_ifLt hk5 (ls_const 3)
      (ls_ifEq hk5 (ls_const 0) hj5
        (ls_ifEq hk5 (ls_const 1) (ls_add hm5 hi5)
          (ls_add (ls_add (ls_add (ls_add hm5 hm5) harc5) (ls_mul hi5 hm5)) hj5)))
      (ls_const 0))

private lemma finBipAdjSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finBipAdjSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have h2m3 : IsLogspaceComputableFn 3 (fun _ p => m3 0 p + m3 0 p) := ls_add hm3 hm3
  have hcntPos : ∀ (_ : ℕ) (p : Fin 3 → ℕ), 0 < (m3 0 p + m3 0 p) * (m3 0 p + m3 0 p) := fun _ p =>
    Nat.mul_pos (by have := finNZ_pos (p 1); dsimp only [m3]; omega)
      (by have := finNZ_pos (p 1); dsimp only [m3]; omega)
  dsimp only [finBipAdjSC]
  refine scCastOut_hasParamDirectGen _ _
    (scArray_hasParamDirectGen_clamped ni3 (fun _ _ => 1) _ hcntPos _ hni3 (ls_const 1) (ls_mul h2m3 h2m3) ?_)
  have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
  have hni4 : IsLogspaceComputableFn 4 (fun _ q => finNi (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have h2m4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1) + finNZ (q 1)) := ls_add hm4 hm4
  let ab4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q =>
    (finClamp (q (Fin.last 3)) ((finNZ (q 1) + finNZ (q 1)) * (finNZ (q 1) + finNZ (q 1)))
      (hcntPos n (fun j => q j.castSucc))).1
  have hab4 : IsLogspaceComputableFn 4 ab4 :=
    ls_finClamp (fun n q => hcntPos n (fun j => q j.castSucc)) (ls_proj (Fin.last 3)) (ls_mul h2m4 h2m4)
  let a4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => ab4 n q / (finNZ (q 1) + finNZ (q 1))
  let b4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => ab4 n q % (finNZ (q 1) + finNZ (q 1))
  have ha4 : IsLogspaceComputableFn 4 a4 := ls_div hab4 h2m4
  have hb4 : IsLogspaceComputableFn 4 b4 := ls_mod hab4 h2m4
  let aSafe : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if a4 n q < finNZ (q 1) then a4 n q else 0
  let bSubSafe : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if b4 n q - finNZ (q 1) < finNZ (q 1) then b4 n q - finNZ (q 1) else 0
  let bSafe : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if b4 n q < finNZ (q 1) then b4 n q else 0
  let aSubSafe : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if a4 n q - finNZ (q 1) < finNZ (q 1) then a4 n q - finNZ (q 1) else 0
  have haSafe : IsLogspaceComputableFn 4 aSafe := ls_ifLt ha4 hm4 ha4 (ls_const 0)
  have hbSubSafe : IsLogspaceComputableFn 4 bSubSafe := ls_ifLt (ls_sub hb4 hm4) hm4 (ls_sub hb4 hm4) (ls_const 0)
  have hbSafe : IsLogspaceComputableFn 4 bSafe := ls_ifLt hb4 hm4 hb4 (ls_const 0)
  have haSubSafe : IsLogspaceComputableFn 4 aSubSafe := ls_ifLt (ls_sub ha4 hm4) hm4 (ls_sub ha4 hm4) (ls_const 0)
  have hEdge1 := finBipAdjEdgeSC_gen_4 aSafe bSubSafe haSafe hbSubSafe
    (fun _ q => by dsimp only [aSafe]; have := finNZ_pos (q 1); split_ifs <;> omega)
    (fun _ q => by dsimp only [bSubSafe]; have := finNZ_pos (q 1); split_ifs <;> omega)
  have hEdge2 := finBipAdjEdgeSC_gen_4 bSafe aSubSafe hbSafe haSubSafe
    (fun _ q => by dsimp only [bSafe]; have := finNZ_pos (q 1); split_ifs <;> omega)
    (fun _ q => by dsimp only [aSubSafe]; have := finNZ_pos (q 1); split_ifs <;> omega)
  have hFalse : HasParamDirectCircuitGen 4 (fun _ q => (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) 1 (fun _ => false)).c) :=
    scConst_hasParamDirectGen_const _ (fun _ _ => 1) false hni4 (ls_const 1)
  have hcondA : IsLogspaceComputableFn 4 (fun n q => if a4 n q < finNZ (q 1) then 0 else 1) :=
    ls_ifLt ha4 hm4 (ls_const 0) (ls_const 1)
  have hcondB : IsLogspaceComputableFn 4 (fun n q => if b4 n q < finNZ (q 1) then 0 else 1) :=
    ls_ifLt hb4 hm4 (ls_const 0) (ls_const 1)
  have hcomb := hasParamDirectCircuitGen_ite _ _ _ hcondA
    (hasParamDirectCircuitGen_ite _ _ _ hcondB hFalse hEdge1)
    (hasParamDirectCircuitGen_ite _ _ _ hcondB hEdge2 hFalse)
  refine hasParamDirectCircuitGen_congr (fun n q => ?_) hcomb
  have hcongr_edge : ∀ {m1 : ℕ} (hm0 : m1 ≠ 0) (j1 j2 i1 i2 : Fin m1), j1.1 = j2.1 → i1.1 = i2.1 →
      (finBipAdjEdgeSC (q 0) m1 (q 2) hm0 j1 i1).c = (finBipAdjEdgeSC (q 0) m1 (q 2) hm0 j2 i2).c := by
    intro _ _ ⟨j1, _⟩ ⟨j2, _⟩ ⟨i1, _⟩ ⟨i2, _⟩ hj hi
    simp only at hj hi; subst hj; subst hi; rfl
  have ha_lt : a4 n q < finNZ (q 1) + finNZ (q 1) := div_lt_of_lt_mul_left (finClamp _ _ _).2
  have hb_lt : b4 n q < finNZ (q 1) + finNZ (q 1) := Nat.mod_lt _ (by have := finNZ_pos (q 1); omega)
  have hrhs : (finBipAdjCellSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
      (finClamp (q (Fin.last 3)) ((finNZ (q 1) + finNZ (q 1)) * (finNZ (q 1) + finNZ (q 1)))
        (hcntPos n fun j => q j.castSucc))).c =
    if ha : a4 n q < finNZ (q 1) then
      if hb : b4 n q < finNZ (q 1) then (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) 1 (fun _ => false)).c
      else (finBipAdjEdgeSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
        ⟨a4 n q, ha⟩ ⟨b4 n q - finNZ (q 1), by omega⟩).c
    else
      if hb : b4 n q < finNZ (q 1) then
        (finBipAdjEdgeSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
          ⟨b4 n q, hb⟩ ⟨a4 n q - finNZ (q 1), by omega⟩).c
      else (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) 1 (fun _ => false)).c := by
    dsimp only [finBipAdjCellSC, a4, b4, ab4]
    split_ifs <;> rfl
  refine Eq.trans ?_ hrhs.symm
  by_cases ha : a4 n q < finNZ (q 1)
  · simp only [ha, ↓reduceIte, ↓reduceDIte]
    by_cases hb : b4 n q < finNZ (q 1)
    · simp only [hb, ↓reduceIte, ↓reduceDIte]
    · simp only [hb, ↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide]
      refine hcongr_edge _ _ _ _ _ ?_ ?_
      · dsimp only [aSafe]; exact if_pos ha
      · dsimp only [bSubSafe]; exact if_pos (by omega)
  · simp only [ha, ↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hb : b4 n q < finNZ (q 1)
    · simp only [hb, ↓reduceIte, ↓reduceDIte]
      refine hcongr_edge _ _ _ _ _ ?_ ?_
      · dsimp only [bSafe]; exact if_pos hb
      · dsimp only [aSubSafe]; exact if_pos (by omega)
    · simp only [hb, ↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide]

private lemma finGraphAndSptSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finGraphAndSptSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  let ni3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 ni3 :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hsparse : HasParamDirectCircuitGen 3 (fun _ p =>
      (finSparseOkSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finSparseOkSC]
    exact scPipeDirect_hasParamDirectGen _ _
      (scCastOut_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ finKerDegOkSC_gen_3 finImgDegOkSC_gen_3))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))
  have hrootL : HasParamDirectCircuitGen 3 (fun _ p =>
      (finBipRootLSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finBipRootLSC]
    exact scPipeDirect_hasParamDirectGen _ _ finIsColRepSC_gen_3 (priorityFirstCircuit_hasParamDirectGen m3 hm3)
  have hhasRoot : HasParamDirectCircuitGen 3 (fun _ p =>
      (finHasRootSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finHasRootSC]
    exact scPipeDirect_hasParamDirectGen _ _ hrootL (balancedBoolTreeCircuit_hasParamDirectGen m3 true hm3)
  have hbipRoot : HasParamDirectCircuitGen 3 (fun _ p =>
      (finBipRootSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finBipRootSC]
    exact scShare_hasParamDirectGen _ _ hrootL (scConst_hasParamDirectGen_const ni3 m3 false hni3 hm3)
  have hspt : HasParamDirectCircuitGen 3 (fun _ p =>
      (finSptSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finSptSC]
    exact scPipeDirect_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _ finBipAdjSC_gen_3 hbipRoot)
      (shortestPathTreeCircuit_hasParamDirectGen_param _ (ls_add hm3 hm3))
  dsimp only [finGraphAndSptSC]
  exact scCastOut_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _
        (scShare_hasParamDirectGen _ _
          (scShare_hasParamDirectGen _ _ finGraphBaseSC_gen_3 hsparse)
          hhasRoot)
        hbipRoot)
      hspt)




/-! ### Stage 2: Edge Weights and Alternating Tree-Propagated Scales -/

def finAbsEntryEdgeSC (d m B : ℕ) (hm0 : m ≠ 0) (useDen : Bool) (ij : Fin (m * m)) :
    SC (finNi d m B) (finWEdge d B) :=
  let wT := finWT d B
  let wEdge := finWEdge d B
  let offPrep := m + m
  let absSC : SC wT wT :=
    scOf (absTwosCircuit wT) (absTwosCircuit_numInputs wT) (absTwosCircuit_numOutputs wT)
  let extEdgeSC : SC wT wEdge :=
    scOf (zeroExtendCircuit wT wEdge) (zeroExtendCircuit_numInputs wT wEdge) (zeroExtendCircuit_numOutputs wT wEdge)
  let slice : SC (finNi d m B) wT := scPipe (finGraphAndSptSC d m B hm0) absSC fun b =>
    have hProd := mul_add_lt_mul_left ij.2 b.2
    let baseOff := if useDen then finTDenOff d m B else finTNumOff d m B
    ⟨offPrep + baseOff + ij.1 * wT + b.1, by
      dsimp only [baseOff, finGsOut, finGraphOut, clearDenomOut, offPrep, finTDenOff, finTNumOff, wT, finWT, finWInt] at hProd ⊢
      split_ifs <;> omega⟩
  scPipeDirect slice extEdgeSC

def finAbsIJCellSC (d m B : ℕ) (hm0 : m ≠ 0) (ij : Fin (m * m)) :
    SC (finNi d m B) (2 * finWEdge d B) :=
  scCastOut (two_mul (finWEdge d B)).symm
    (scShare (finAbsEntryEdgeSC d m B hm0 false ij) (finAbsEntryEdgeSC d m B hm0 true ij))

def finAbsIJSC (d m B : ℕ) (hm0 : m ≠ 0) :
    SC (finNi d m B) ((m * m) * (2 * finWEdge d B)) :=
  scArray (finNi d m B) (2 * finWEdge d B) (m * m) (finAbsIJCellSC d m B hm0)

def finMatchParentEqSC (d m B : ℕ) (hm0 : m ≠ 0) (c : Fin (m + m)) (target : ℕ) :
    SC (finNi d m B) 1 :=
  let wBip := sptW (m + m)
  let offSpt := finGraphOut d m B + 2 + (m + m)
  let gs := finGraphAndSptSC d m B hm0
  let pConst : SC (finNi d m B) wBip :=
    scConst (finNi d m B) wBip (fun b => decide ((target / 2 ^ b.1) % 2 = 1))
  let eqBipSC : SC (2 * wBip) 1 :=
    scOf (eqBitsCircuit wBip) (eqBitsCircuit_numInputs wBip) (eqBitsCircuit_numOutputs wBip)
  scPipe (scShare gs pConst) eqBipSC fun b =>
    have hb2 : b.1 < 2 * wBip := b.2
    if hb : b.1 < wBip then
      have hProd := mul_add_lt_mul_left c.2 hb
      ⟨offSpt + (m + m) * wBip + c.1 * wBip + b.1,
        by dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩
    else ⟨finGsOut d m B + (b.1 - wBip), by omega⟩

def finMatchEdgeCellSC (d m B : ℕ) (hm0 : m ≠ 0) (c : Fin (m + m)) (ij : Fin (m * m)) :
    SC (finNi d m B) 1 :=
  let i := ij.1 / m
  let j := ij.1 % m
  if c.1 < m then
    if j = c.1 then finMatchParentEqSC d m B hm0 c (m + i)
    else scConst (finNi d m B) 1 (fun _ => false)
  else
    if i = c.1 - m then finMatchParentEqSC d m B hm0 c j
    else scConst (finNi d m B) 1 (fun _ => false)

def finMatchEdgeSC (d m B : ℕ) (hm0 : m ≠ 0) (c : Fin (m + m)) :
    SC (finNi d m B) (m * m) :=
  scCastOut (mul_one (m * m)) (scArray (finNi d m B) 1 (m * m) (finMatchEdgeCellSC d m B hm0 c))

def finEdgeWeightCellSC (d m B : ℕ) (hm0 : m ≠ 0) (c : Fin (m + m)) :
    SC (finNi d m B) (2 * finWEdge d B) :=
  let wEdge := finWEdge d B
  let matchEdge := finMatchEdgeSC d m B hm0 c
  let sel : SC (finNi d m B) (2 * wEdge) :=
    scPipeDirect (scShare matchEdge (finAbsIJSC d m B hm0))
      (scOf (selectOneHotCircuit (m * m) (2 * wEdge))
        (selectOneHotCircuit_numInputs (m * m) (2 * wEdge))
        (selectOneHotCircuit_numOutputs (m * m) (2 * wEdge)))
  let hasM : SC (finNi d m B) 1 :=
    scPipeDirect matchEdge
      (scOf (balancedBoolTreeCircuit (m * m) true)
        (balancedBoolTreeCircuit_numInputs (m * m) true)
        (balancedBoolTreeCircuit_numOutputs (m * m) true))
  let onePair : SC (finNi d m B) (2 * wEdge) :=
    scConst (finNi d m B) (2 * wEdge) (fun b => decide (b.1 = 0 ∨ b.1 = wEdge))
  let muxIn : SC (finNi d m B) (1 + 2 * (2 * wEdge)) :=
    scCastOut (by ring : 1 + (2 * wEdge + 2 * wEdge) = 1 + 2 * (2 * wEdge))
      (scShare hasM (scShare sel onePair))
  scPipeDirect muxIn
    (scOf (muxCircuit (2 * wEdge)) (muxCircuit_numInputs (2 * wEdge)) (muxCircuit_numOutputs (2 * wEdge)))

def finEdgeWeightsSC (d m B : ℕ) (hm0 : m ≠ 0) :
    SC (finNi d m B) ((m + m) * (2 * finWEdge d B)) :=
  scArray (finNi d m B) (2 * finWEdge d B) (m + m) (finEdgeWeightCellSC d m B hm0)

def finFactorCellSC (d m B : ℕ) (hm0 : m ≠ 0) (swapPar : Bool) (v c : Fin (m + m)) :
    SC (finNi d m B) (finWEdge d B) :=
  let wBip := sptW (m + m)
  let wEdge := finWEdge d B
  let gs := finGraphAndSptSC d m B hm0
  let offBipRoot := finGraphOut d m B + 2
  let offSpt := finGraphOut d m B + 2 + (m + m)
  let rootC : SC (finNi d m B) 1 :=
    scPipeDirect gs (scWire (finGsOut d m B) 1 (fun _ =>
      ⟨offBipRoot + c.1, by dsimp only [finGsOut, offBipRoot]; omega⟩))
  let notRootC : SC (finNi d m B) 1 :=
    scPipeDirect rootC (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  let reachCV : SC (finNi d m B) 1 :=
    scPipeDirect gs (scWire (finGsOut d m B) 1 (fun _ =>
      have hProd := mul_add_lt_mul_left c.2 v.2
      ⟨offSpt + (m + m) * wBip + (m + m) * wBip + c.1 * (m + m) + v.1,
        by dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩))
  let inPath : SC (finNi d m B) 1 :=
    scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notRootC reachCV))
      (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
  let xor1SC : SC (2 * 1) 1 :=
    scOf (xorBitsCircuit 1) (xorBitsCircuit_numInputs 1) (xorBitsCircuit_numOutputs 1)
  let diffPar : SC (finNi d m B) 1 := scPipe gs xor1SC fun b =>
    have hwb_pos : 0 < wBip := by dsimp [wBip, sptW]; omega
    if b.1 = 0 then
      have hProd := mul_add_lt_mul_left c.2 hwb_pos
      ⟨offSpt + c.1 * wBip, by dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩
    else
      have hProd := mul_add_lt_mul_left v.2 hwb_pos
      ⟨offSpt + v.1 * wBip, by dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩
  let muxWEdgeSC : SC (1 + 2 * wEdge) wEdge :=
    scOf (muxCircuit wEdge) (muxCircuit_numInputs wEdge) (muxCircuit_numOutputs wEdge)
  let picked : SC (finNi d m B) wEdge := scPipe (scShare diffPar (finEdgeWeightsSC d m B hm0)) muxWEdgeSC fun b =>
    have hb2 : b.1 < 1 + 2 * wEdge := b.2
    if hb0' : b.1 = 0 then ⟨0, by omega⟩
    else if hb : b.1 - 1 < wEdge then
      have hProd := mul_add_lt_mul_left c.2
        (by split_ifs <;> omega : (if swapPar then wEdge + (b.1 - 1) else b.1 - 1) < 2 * wEdge)
      let off := if swapPar then wEdge + (b.1 - 1) else b.1 - 1
      ⟨1 + c.1 * (2 * wEdge) + off, by dsimp only [wEdge, off] at hProd ⊢; omega⟩
    else
      have hProd := mul_add_lt_mul_left c.2
        (by split_ifs <;> omega : (if swapPar then b.1 - 1 - wEdge else wEdge + (b.1 - 1 - wEdge)) < 2 * wEdge)
      let off := if swapPar then b.1 - 1 - wEdge else wEdge + (b.1 - 1 - wEdge)
      ⟨1 + c.1 * (2 * wEdge) + off, by dsimp only [wEdge, off] at hProd ⊢; omega⟩
  let oneConst : SC (finNi d m B) wEdge := scConst (finNi d m B) wEdge (fun b => decide (b.1 = 0))
  let muxIn : SC (finNi d m B) (1 + 2 * wEdge) :=
    scCastOut (by ring : 1 + (wEdge + wEdge) = 1 + 2 * wEdge) (scShare inPath (scShare picked oneConst))
  scPipeDirect muxIn muxWEdgeSC

def finFactorsSC (d m B : ℕ) (hm0 : m ≠ 0) (swapPar : Bool) (v : Fin (m + m)) :
    SC (finNi d m B) ((m + m) * finWEdge d B) :=
  scArray (finNi d m B) (finWEdge d B) (m + m) (finFactorCellSC d m B hm0 swapPar v)

def finVertexScaleSideSC (d m B : ℕ) (hm0 : m ≠ 0) (swapPar : Bool) (v : Fin (m + m)) :
    SC (finNi d m B) (finWScale d m B) :=
  let wEdge := finWEdge d B
  let wScale := finWScale d m B
  let iterMulSC : SC ((m + m) * wEdge) (max ((m + m) * wEdge) 2) :=
    scOf (iterMulCircuit (m + m) wEdge)
      (iterMulCircuit_numInputs (m + m) wEdge)
      (iterMulCircuit_numOutputs (m + m) wEdge)
  have hMax : wScale ≤ max ((m + m) * wEdge) 2 := by
    dsimp [wScale, finWScale]; rw [two_mul]; exact Nat.le_max_left _ _
  let truncSC : SC (max ((m + m) * wEdge) 2) wScale :=
    scWire (max ((m + m) * wEdge) 2) wScale fun b => ⟨b.1, Nat.lt_of_lt_of_le b.2 hMax⟩
  scPipeDirect (scPipeDirect (finFactorsSC d m B hm0 swapPar v) iterMulSC) truncSC

def finVertexScaleSC (d m B : ℕ) (hm0 : m ≠ 0) (v : Fin (m + m)) :
    SC (finNi d m B) (2 * finWScale d m B) :=
  scCastOut (two_mul (finWScale d m B)).symm
    (scShare (finVertexScaleSideSC d m B hm0 false v) (finVertexScaleSideSC d m B hm0 true v))

def finEdgeScalesSC (d m B : ℕ) (hm0 : m ≠ 0) :
    SC (finNi d m B) ((m + m) * (2 * finWScale d m B)) :=
  scArray (finNi d m B) (2 * finWScale d m B) (m + m) (finVertexScaleSC d m B hm0)

private def schemaFinEdgeScalesSC (d m B : ℕ) (_hd1 : d ≠ 1) (hm0 : m ≠ 0) (_hb0 : B ≠ 0) :
    SC (m * d * d * (2 * B + 1)) ((m + m) * (2 * finWScale d m B)) :=
  finEdgeScalesSC d m B hm0

private def schemaFinEdgeScalesCircuit (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0) (hb0 : B ≠ 0) :
    BoolCircuit :=
  (schemaFinEdgeScalesSC d m B hd1 hm0 hb0).c

@[simp] private lemma schemaFinEdgeScalesCircuit_numInputs (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaFinEdgeScalesCircuit d m B hd1 hm0 hb0).numInputs = m * d * d * (2 * B + 1) :=
  (schemaFinEdgeScalesSC d m B hd1 hm0 hb0).hIn

@[simp] private lemma schemaFinEdgeScalesCircuit_numOutputs (d m B : ℕ) (hd1 : d ≠ 1) (hm0 : m ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaFinEdgeScalesCircuit d m B hd1 hm0 hb0).numOutputs =
      (m + m) * (2 * finWScale d m B) :=
  (schemaFinEdgeScalesSC d m B hd1 hm0 hb0).hOut

/-! #### Stage 2 Size, Depth, and Uniformity -/

private lemma finEdgeWeightsSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finEdgeWeightsSC d m B hm0).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pgs, hpgs⟩ := finGraphAndSptSC_size
  obtain ⟨pabs, hpabs⟩ := absTwosCircuit_size
  let wTPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 13
  let wEPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 15
  let wBPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  let absEntryPoly : Polynomial ℕ := pgs + pabs.comp wTPoly + Polynomial.C 1 + wTPoly + wEPoly
  let absIJPoly : Polynomial ℕ := Polynomial.X ^ 2 * (Polynomial.C 2 * absEntryPoly + Polynomial.C 1)
  let matchCellPoly : Polynomial ℕ := pgs + wBPoly + Polynomial.C 16 * wBPoly + Polynomial.C 7
  let matchPoly : Polynomial ℕ := Polynomial.X ^ 2 * (matchCellPoly + Polynomial.C 1)
  let selPoly : Polynomial ℕ :=
    Polynomial.X ^ 2 * (Polynomial.C 14 * wEPoly + Polynomial.C 3) +
    (Polynomial.C 2 * wEPoly) * (Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.C 1) + Polynomial.C 1)
  let cellPoly : Polynomial ℕ :=
    matchPoly + Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.C 1) +
    matchPoly + absIJPoly + selPoly + Polynomial.C 2 * wEPoly +
    Polynomial.C 24 * wEPoly + Polynomial.C 12
  refine ⟨(Polynomial.C 2 * Polynomial.X) * (cellPoly + Polynomial.C 1), fun d m B hm0 => ?_⟩
  have hgs := hpgs d m B hm0
  have hwT := finWT_le d m B
  have hwE := finWEdge_le d m B
  have hwB := sptW_2m_le d m B
  have hmsq : m * m ≤ (d + m + B) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hwT' : finWT d B ≤ wTPoly.eval (d + m + B) := by
    simp only [wTPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; omega
  have hwE' : finWEdge d B ≤ wEPoly.eval (d + m + B) := by
    simp only [wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; omega
  have habs_le : (absTwosCircuit (finWT d B)).size ≤ (pabs.comp wTPoly).eval (d + m + B) := by
    simpa only [Polynomial.eval_comp] using le_trans (hpabs (finWT d B)) (nat_poly_eval_mono pabs hwT')
  have habsEntry : ∀ useDen ij, (finAbsEntryEdgeSC d m B hm0 useDen ij).c.size ≤ absEntryPoly.eval (d + m + B) := by
    intro useDen ij
    dsimp only [finAbsEntryEdgeSC]
    rw [scPipeDirect_size, scPipe_size]; dsimp only [scOf]
    rw [zeroExtendCircuit_size]
    simp only [absEntryPoly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  have habsIJ : (finAbsIJSC d m B hm0).c.size ≤ absIJPoly.eval (d + m + B) := by
    dsimp only [finAbsIJSC]
    refine le_trans (scArray_size_le _ _ _ _ (2 * absEntryPoly.eval (d + m + B)) fun ij => ?_) ?_
    · dsimp only [finAbsIJCellSC]; rw [scCastOut_size, scShare_size]
      have h1 := habsEntry false ij; have h2 := habsEntry true ij; omega
    · simp only [absIJPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ hmsq
  have hmatch : ∀ c, (finMatchEdgeSC d m B hm0 c).c.size ≤ matchPoly.eval (d + m + B) := by
    intro c
    dsimp only [finMatchEdgeSC]; rw [scCastOut_size]
    refine le_trans (scArray_size_le _ _ _ _ (matchCellPoly.eval (d + m + B)) fun ij => ?_) ?_
    · have heqP : ∀ t, (finMatchParentEqSC d m B hm0 c t).c.size ≤ matchCellPoly.eval (d + m + B) := fun t => by
        dsimp only [finMatchParentEqSC]; rw [scPipe_size, scShare_size, scConst_size]; dsimp only [scOf]
        have heq := eqBitsCircuit_size (sptW (m + m))
        simp only [matchCellPoly, wBPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]
        omega
      dsimp only [finMatchEdgeCellSC]
      split_ifs
      · exact heqP _
      · rw [scConst_size]
        simp only [matchCellPoly, wBPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]; omega
      · exact heqP _
      · rw [scConst_size]
        simp only [matchCellPoly, wBPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_C]; omega
    · simp only [matchPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Nat.mul_le_mul_right _ hmsq
  have hsel_le : (selectOneHotCircuit (m * m) (2 * finWEdge d B)).size ≤ selPoly.eval (d + m + B) := by
    have h1 := selectOneHotCircuit_size (m * m) (2 * finWEdge d B)
    have h1a : (m * m) * (7 * (2 * finWEdge d B) + 3) ≤
        (d + m + B) ^ 2 * (14 * wEPoly.eval (d + m + B) + 3) := by
      have hwE' : finWEdge d B ≤ wEPoly.eval (d + m + B) := by
        simp only [wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]; omega
      exact Nat.mul_le_mul hmsq (by omega)
    have h1b : (2 * finWEdge d B) * (4 * (m * m + 1) + 1) ≤
        (2 * wEPoly.eval (d + m + B)) * (4 * ((d + m + B) ^ 2 + 1) + 1) := by
      have hwE' : finWEdge d B ≤ wEPoly.eval (d + m + B) := by
        simp only [wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]; omega
      exact Nat.mul_le_mul (by omega) (by omega)
    simp only [selPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  dsimp only [finEdgeWeightsSC]
  refine le_trans (scArray_size_le _ _ _ _ (cellPoly.eval (d + m + B)) fun c => ?_) ?_
  · dsimp only [finEdgeWeightCellSC]
    rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scShare_size,
      scPipeDirect_size, scShare_size, scConst_size]
    dsimp only [scOf]
    have hm1 := hmatch c
    have hbt := balancedBoolTreeCircuit_size (m * m) true
    have hmux := muxCircuit_size (2 * finWEdge d B)
    have hwE' : finWEdge d B ≤ wEPoly.eval (d + m + B) := by
      simp only [wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]; omega
    simp only [cellPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma finEdgeScalesSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finEdgeScalesSC d m B hm0).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pgs, hpgs⟩ := finGraphAndSptSC_size
  obtain ⟨pew, hpew⟩ := finEdgeWeightsSC_size
  obtain ⟨pim, hpim⟩ := iterMulCircuit_correct_and_uniform.2.2.1
  let wEPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 15
  let wSPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * wEPoly
  let facCellPoly : Polynomial ℕ :=
    pgs + Polynomial.C 3 + pgs + Polynomial.C 4 + pgs + Polynomial.C 12 + pew +
    Polynomial.C 12 * wEPoly + Polynomial.C 12 + wEPoly + Polynomial.C 12 * wEPoly + Polynomial.C 12
  let facPoly : Polynomial ℕ := (Polynomial.C 2 * Polynomial.X) * (facCellPoly + Polynomial.C 1)
  let imArgPoly : Polynomial ℕ := wSPoly + Polynomial.C 2 * Polynomial.X + wEPoly
  let sidePoly : Polynomial ℕ := facPoly + pim.comp imArgPoly + wSPoly
  refine ⟨(Polynomial.C 2 * Polynomial.X) * (Polynomial.C 2 * sidePoly + Polynomial.C 1), fun d m B hm0 => ?_⟩
  have hgs := hpgs d m B hm0
  have hew := hpew d m B hm0
  have hwE := finWEdge_le d m B
  have hwE' : finWEdge d B ≤ wEPoly.eval (d + m + B) := by
    simp only [wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; omega
  have hwS' : finWScale d m B ≤ wSPoly.eval (d + m + B) := by
    have h := finWScale_le d m B
    simp only [wSPoly, wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; exact h
  have him_le : (iterMulCircuit (m + m) (finWEdge d B)).size ≤ (pim.comp imArgPoly).eval (d + m + B) := by
    have h1 := hpim (m + m) (finWEdge d B)
    have harg : (m + m) * finWEdge d B + (m + m) + finWEdge d B ≤ imArgPoly.eval (d + m + B) := by
      have hmul : (m + m) * finWEdge d B ≤ wSPoly.eval (d + m + B) := by
        have : (m + m) * finWEdge d B = finWScale d m B := by dsimp [finWScale]; ring
        rw [this]; exact hwS'
      simp only [imArgPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      omega
    simpa only [Polynomial.eval_comp] using le_trans h1 (nat_poly_eval_mono pim harg)
  have hside : ∀ swapPar v, (finVertexScaleSideSC d m B hm0 swapPar v).c.size ≤ sidePoly.eval (d + m + B) := by
    intro swapPar v
    dsimp only [finVertexScaleSideSC]
    rw [scPipeDirect_size, scPipeDirect_size, scWire_size]; dsimp only [scOf]
    have hfac : (finFactorsSC d m B hm0 swapPar v).c.size ≤ facPoly.eval (d + m + B) := by
      dsimp only [finFactorsSC]
      refine le_trans (scArray_size_le _ _ _ _ (facCellPoly.eval (d + m + B)) fun c => ?_) ?_
      · dsimp only [finFactorCellSC]
        rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scCastOut_size,
          scShare_size, scPipeDirect_size, scPipeDirect_size, scWire_size, scPipeDirect_size,
          scWire_size, scShare_size, scPipe_size, scShare_size, scPipe_size, scConst_size]
        dsimp only [scOf]
        rw [bitwiseNotCircuit_size, bitwiseOpCircuit_size, xorBitsCircuit_size]
        have hmux := muxCircuit_size (finWEdge d B)
        simp only [facCellPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      · simp only [facPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        exact Nat.mul_le_mul_right _ (by omega)
    simp only [sidePoly, Polynomial.eval_add]; omega
  dsimp only [finEdgeScalesSC]
  refine le_trans (scArray_size_le _ _ _ _ (2 * sidePoly.eval (d + m + B)) fun v => ?_) ?_
  · dsimp only [finVertexScaleSC]; rw [scCastOut_size, scShare_size]
    have h1 := hside false v; have h2 := hside true v; omega
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul_right _ (by omega)

private lemma finEdgeWeightsSC_depth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finEdgeWeightsSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨cgs, hcgs⟩ := finGraphAndSptSC_depth
  obtain ⟨cabs, hcabs⟩ := absTwosCircuit_circuitDepth
  refine ⟨cgs + 15 * cabs + 50, fun d m B hm0 => ?_⟩
  have hgs := hcgs d m B hm0
  have hL1 := log2_sq_ge_one (d + m + B)
  have hLle := log2_sq_ge_log2 (d + m + B)
  have hwT_le : finWT d B ≤ 20 * (d + m + B + 2) ^ 3 := by
    have h1 := finWT_le d m B
    have h2 : d + m + B + 2 ≤ (d + m + B + 2) ^ 3 := Nat.le_self_pow (by decide) (d + m + B + 2)
    have h3 : (d + m + B) ^ 3 ≤ (d + m + B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : 1 ≤ (d + m + B + 2) ^ 3 := Nat.one_le_pow 3 (d + m + B + 2) (by omega)
    omega
  have hlog_wT : Nat.log 2 (finWT d B + 2) ≤ 15 * Nat.log 2 (d + m + B + 2) := by
    have h := log2_le_mul_log2 3 20 (d + m + B) (finWT d B) hwT_le
    have hc : Nat.log 2 (20 + 2) ≤ 5 := by decide
    exact le_trans h (Nat.mul_le_mul_right _ (by omega))
  have habs_d : (absTwosCircuit (finWT d B)).circuitDepth ≤ 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    calc (absTwosCircuit (finWT d B)).circuitDepth
        ≤ cabs * Nat.log 2 (finWT d B + 2) := hcabs (finWT d B)
      _ ≤ cabs * (15 * Nat.log 2 (d + m + B + 2)) := Nat.mul_le_mul_left cabs hlog_wT
      _ ≤ cabs * (15 * (Nat.log 2 (d + m + B + 2)) ^ 2) := Nat.mul_le_mul_left cabs (Nat.mul_le_mul_left 15 hLle)
      _ = 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hlog_m2 : Nat.log 2 (m * m + 1) ≤ 6 * Nat.log 2 (d + m + B + 2) := by
    have hm2 : m * m ≤ 1 * (d + m + B + 2) ^ 2 := by
      rw [one_mul, sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h := log2_le_mul_log2 2 1 (d + m + B) (m * m) hm2
    have hc : Nat.log 2 (1 + 2) = 1 := by decide
    have hmono : Nat.log 2 (m * m + 1) ≤ Nat.log 2 (m * m + 2) := Nat.log_mono_right (by omega)
    exact le_trans hmono (le_trans h (Nat.mul_le_mul_right _ (by omega)))
  have hlog_wB : Nat.log 2 (sptW (m + m) + 1) ≤ 6 * Nat.log 2 (d + m + B + 2) := by
    have hw := sptW_2m_le d m B
    have h := log2_le_mul_log2 1 3 (d + m + B) (sptW (m + m)) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (3 + 2) ≤ 3 := by decide
    have hmono : Nat.log 2 (sptW (m + m) + 1) ≤ Nat.log 2 (sptW (m + m) + 2) := Nat.log_mono_right (by omega)
    exact le_trans hmono (le_trans h (Nat.mul_le_mul_right _ (by omega)))
  have habsIJ_d : (finAbsIJSC d m B hm0).c.circuitDepth ≤
      (cgs + 15 * cabs + 5) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finAbsIJSC]
    refine scArray_depth_le _ _ _ _ _ fun ij => ?_
    dsimp only [finAbsIJCellSC]; rw [scCastOut_depth]
    have hentry : ∀ useDen, (finAbsEntryEdgeSC d m B hm0 useDen ij).c.circuitDepth ≤
        (cgs + 15 * cabs + 5) * (Nat.log 2 (d + m + B + 2)) ^ 2 := fun useDen => by
      dsimp only [finAbsEntryEdgeSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) _) _) ?_
      dsimp only [scOf]
      have hz := zeroExtendCircuit_circuitDepth (finWT d B) (finWEdge d B)
      have hexp : (cgs + 15 * cabs + 5) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
          cgs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
          5 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
      omega
    exact le_trans (scShare_depth _ _) (max_le (hentry false) (hentry true))
  have hmatch_d : ∀ c, (finMatchEdgeSC d m B hm0 c).c.circuitDepth ≤
      (cgs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    intro c
    dsimp only [finMatchEdgeSC]; rw [scCastOut_depth]
    refine scArray_depth_le _ _ _ _ _ fun ij => ?_
    have heqP : ∀ t, (finMatchParentEqSC d m B hm0 c t).c.circuitDepth ≤
        (cgs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 := fun t => by
      dsimp only [finMatchParentEqSC]
      refine le_trans (scPipe_depth _ _ _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
      rw [scConst_depth]; dsimp only [scOf]
      have heq := eqBitsCircuit_circuitDepth (sptW (m + m))
      have hmax := max_le hgs (Nat.zero_le _)
      have hexp : (cgs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
          cgs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 20 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
      omega
    dsimp only [finMatchEdgeCellSC]
    split_ifs
    · exact heqP _
    · rw [scConst_depth]; exact Nat.zero_le _
    · exact heqP _
    · rw [scConst_depth]; exact Nat.zero_le _
  have hsel := selectOneHotCircuit_circuitDepth (m * m) (2 * finWEdge d B)
  have hbt := balancedBoolTreeCircuit_circuitDepth (m * m) true
  have hmux := muxCircuit_circuitDepth (2 * finWEdge d B)
  have hexp1 : (cgs + 15 * cabs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      20 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexp2 : (cgs + 15 * cabs + 38) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (cgs + 15 * cabs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 + 18 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexp3 : (cgs + 15 * cabs + 50) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      (cgs + 15 * cabs + 38) * (Nat.log 2 (d + m + B + 2)) ^ 2 + 12 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexpA : (cgs + 15 * cabs + 5) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      5 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hexpM : (cgs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      cgs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 20 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  dsimp only [finEdgeWeightsSC]
  refine scArray_depth_le _ _ _ _ _ fun c => ?_
  dsimp only [finEdgeWeightCellSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (max_le (c := (cgs + 15 * cabs + 38) * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ ?_) _) _) ?_
  · refine le_trans (scPipeDirect_depth _ _) ?_; dsimp only [scOf]
    have hm := hmatch_d c; omega
  · refine le_trans (scShare_depth _ _) ?_; rw [scConst_depth]
    refine max_le ?_ (Nat.zero_le _)
    refine le_trans (scPipeDirect_depth _ _) ?_; dsimp only [scOf]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    have hm := hmatch_d c
    have hmax := max_le (by omega : (finMatchEdgeSC d m B hm0 c).c.circuitDepth ≤
        (cgs + 15 * cabs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2)
      (by omega : (finAbsIJSC d m B hm0).c.circuitDepth ≤
        (cgs + 15 * cabs + 20) * (Nat.log 2 (d + m + B + 2)) ^ 2)
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right hmax _) _) ?_
    omega
  · omega

private lemma finEdgeScalesSC_depth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finEdgeScalesSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨cgs, hcgs⟩ := finGraphAndSptSC_depth
  obtain ⟨cew, hcew⟩ := finEdgeWeightsSC_depth
  obtain ⟨cim, hcim⟩ := iterMulCircuit_correct_and_uniform.2.2.2
  refine ⟨max cgs cew + 100 * cim + 30, fun d m B hm0 => ?_⟩
  have hgs := hcgs d m B hm0
  have hew := hcew d m B hm0
  have hL1 := log2_sq_ge_one (d + m + B)
  have hLle := log2_sq_ge_log2 (d + m + B)
  have hlog_2m : Nat.log 2 (m + m + 2) ≤ 5 * Nat.log 2 (d + m + B + 2) := by
    have h := log2_le_mul_log2 1 2 (d + m + B) (m + m) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (2 + 2) = 2 := by decide
    rw [hc] at h; exact le_trans h (Nat.mul_le_mul_right _ (by decide))
  have hlog_wS : Nat.log 2 ((m + m) * finWEdge d B + 2) ≤ 20 * Nat.log 2 (d + m + B + 2) := by
    have h1 : (m + m) * finWEdge d B ≤ 40 * (d + m + B + 2) ^ 4 := by
      have hw := finWEdge_le d m B
      have h2 : d + m + B + 2 ≤ (d + m + B + 2) ^ 3 := Nat.le_self_pow (by decide) (d + m + B + 2)
      have h3 : (d + m + B) ^ 3 ≤ (d + m + B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h4 : 1 ≤ (d + m + B + 2) ^ 3 := Nat.one_le_pow 3 (d + m + B + 2) (by omega)
      have hwe : finWEdge d B ≤ 20 * (d + m + B + 2) ^ 3 := by omega
      calc (m + m) * finWEdge d B
          ≤ (2 * (d + m + B + 2)) * (20 * (d + m + B + 2) ^ 3) := Nat.mul_le_mul (by omega) hwe
        _ = 40 * (d + m + B + 2) ^ 4 := by ring
    have h := log2_le_mul_log2 4 40 (d + m + B) ((m + m) * finWEdge d B) h1
    have hc : Nat.log 2 (40 + 2) ≤ 6 := by decide
    exact le_trans h (Nat.mul_le_mul_right _ (by omega))
  have him_d : (iterMulCircuit (m + m) (finWEdge d B)).circuitDepth ≤
      100 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have hprod : Nat.log 2 (m + m + 2) * Nat.log 2 ((m + m) * finWEdge d B + 2) ≤
        100 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
      have h := Nat.mul_le_mul hlog_2m hlog_wS
      simpa [sq, mul_assoc, mul_left_comm, mul_comm] using h
    calc (iterMulCircuit (m + m) (finWEdge d B)).circuitDepth
        ≤ cim * Nat.log 2 (m + m + 2) * Nat.log 2 ((m + m) * finWEdge d B + 2) := hcim (m + m) (finWEdge d B)
      _ = cim * (Nat.log 2 (m + m + 2) * Nat.log 2 ((m + m) * finWEdge d B + 2)) := by ring
      _ ≤ cim * (100 * (Nat.log 2 (d + m + B + 2)) ^ 2) := Nat.mul_le_mul_left cim hprod
      _ = 100 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  have hgs' : (finGraphAndSptSC d m B hm0).c.circuitDepth ≤ max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 :=
    le_trans hgs (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hew' : (finEdgeWeightsSC d m B hm0).c.circuitDepth ≤ max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 :=
    le_trans hew (Nat.mul_le_mul_right _ (le_max_right _ _))
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  have hxor := xorBitsCircuit_circuitDepth 1
  have hmux := muxCircuit_circuitDepth (finWEdge d B)
  have hside : ∀ swapPar v, (finVertexScaleSideSC d m B hm0 swapPar v).c.circuitDepth ≤
      (max cgs cew + 100 * cim + 30) * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    intro swapPar v
    dsimp only [finVertexScaleSideSC]
    refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
    dsimp only [scOf]
    have hfac : (finFactorsSC d m B hm0 swapPar v).c.circuitDepth ≤
        max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 + 25 := by
      dsimp only [finFactorsSC]
      refine scArray_depth_le _ _ _ _ _ fun c => ?_
      dsimp only [finFactorCellSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]; dsimp only [scOf]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 + 15) ?_ ?_) _) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_; rw [scCastOut_depth]; dsimp only [scOf]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (max_le (c := max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 + 5) ?_ ?_) _) _) ?_
        · refine le_trans (scPipeDirect_depth _ _) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
          rw [scWire_depth]; dsimp only [scOf]; omega
        · refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]; omega
        · omega
      · refine le_trans (scShare_depth _ _) ?_; rw [scConst_depth]; refine max_le ?_ (Nat.zero_le _)
        refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (max_le (c := max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 + 7) ?_ (by omega)) _) _) ?_
        · refine le_trans (scPipe_depth _ _ _) ?_; dsimp only [scOf]; omega
        · omega
      · omega
    have hexp : (max cgs cew + 100 * cim + 30) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
        max cgs cew * (Nat.log 2 (d + m + B + 2)) ^ 2 + 100 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        30 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  dsimp only [finEdgeScalesSC]
  refine scArray_depth_le _ _ _ _ _ fun v => ?_
  dsimp only [finVertexScaleSC]; rw [scCastOut_depth]
  exact le_trans (scShare_depth _ _) (max_le (hside false v) (hside true v))

private lemma finAbsIJSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finAbsIJSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  let d3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 0
  let m3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => finNZ (p 1)
  let B3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => p 2
  have hd3 : IsLogspaceComputableFn 3 d3 := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 m3 := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 B3 := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 (fun _ p => finNi (d3 0 p) (m3 0 p) (B3 0 p)) :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 (fun _ p => finWInt (d3 0 p) (B3 0 p)) :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 (fun _ p => finWT (d3 0 p) (B3 0 p)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hwE3 : IsLogspaceComputableFn 3 (fun _ p => finWEdge (d3 0 p) (B3 0 p)) :=
    ls_add hwT3 (ls_const 2)
  have hcntPos : ∀ (_ : ℕ) (p : Fin 3 → ℕ), 0 < m3 0 p * m3 0 p := fun _ p =>
    Nat.mul_pos (finNZ_pos (p 1)) (finNZ_pos (p 1))
  dsimp only [finAbsIJSC]
  refine scArray_hasParamDirectGen_clamped _ _ _ hcntPos _ hni3 (ls_mul (ls_const 2) hwE3) (ls_mul hm3 hm3) ?_
  have hentry : ∀ useDen : Bool, HasParamDirectCircuitGen 4 (fun n q =>
      (finAbsEntryEdgeSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)) useDen
        (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hcntPos n fun j => q j.castSucc))).c) := by
    intro useDen
    have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
    have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
    have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
    have hwInt4 : IsLogspaceComputableFn 4 (fun _ q => finWInt (q 0) (q 2)) :=
      ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
    have hwT4 : IsLogspaceComputableFn 4 (fun _ q => finWT (q 0) (q 2)) :=
      ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
    have hwE4 : IsLogspaceComputableFn 4 (fun _ q => finWEdge (q 0) (q 2)) := ls_add hwT4 (ls_const 2)
    have hij4 : IsLogspaceComputableFn 4 (fun n q =>
        (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hcntPos n fun j => q j.castSucc)).1) :=
      ls_finClamp (fun n q => hcntPos n fun j => q j.castSucc) (ls_proj (Fin.last 3)) (ls_mul hm4 hm4)
    dsimp only [finAbsEntryEdgeSC]
    refine scPipeDirect_hasParamDirectGen _
      (fun _ q => scOf (zeroExtendCircuit (finWT (q 0) (q 2)) (finWEdge (q 0) (q 2)))
        (zeroExtendCircuit_numInputs _ _) (zeroExtendCircuit_numOutputs _ _))
      ?_ (zeroExtendCircuit_hasParamDirectGen _ _ hwT4 hwE4)
    refine scPipe_hasParamDirectGen _
      (fun _ q => scOf (absTwosCircuit (finWT (q 0) (q 2)))
        (absTwosCircuit_numInputs _) (absTwosCircuit_numOutputs _))
      _ (hasParamDirectCircuitGen_weakenLast finGraphAndSptSC_gen_3)
      (absTwosCircuit_hasParamDirectGen_param _ hwT4) ?_
    have hd5 := isLogspaceComputableFn_weakenLast hd4
    have hm5 := isLogspaceComputableFn_weakenLast hm4
    have hwInt5 := isLogspaceComputableFn_weakenLast hwInt4
    have hwT5 := isLogspaceComputableFn_weakenLast hwT4
    have hij5 := isLogspaceComputableFn_weakenLast hij4
    have hb5 := ls_proj (k := 5) (Fin.last 4)
    have htNum5 := ls_add (ls_add hm5 (ls_mul (ls_mul hd5 hm5) hwInt5)) (ls_mul (ls_mul hm5 hd5) hwInt5)
    have htDen5 := ls_add htNum5 (ls_mul (ls_mul hm5 hm5) hwT5)
    cases useDen
    · exact isLogspaceComputableFn_congr
        (fun _ a => by dsimp only [finTDenOff, finTNumOff, finWT, finWInt]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)
        (ls_ifLt hb5 hwT5 (ls_add (ls_add (ls_add (ls_add hm5 hm5) htNum5) (ls_mul hij5 hwT5)) hb5) (ls_const 0))
    · exact isLogspaceComputableFn_congr
        (fun _ a => by dsimp only [finTDenOff, finTNumOff, finWT, finWInt]; simp only [↓reduceIte]; split_ifs <;> rfl)
        (ls_ifLt hb5 hwT5 (ls_add (ls_add (ls_add (ls_add hm5 hm5) htDen5) (ls_mul hij5 hwT5)) hb5) (ls_const 0))
  dsimp only [finAbsIJCellSC]
  exact scCastOut_hasParamDirectGen (fun _ q => (two_mul (finWEdge (q 0) (q 2))).symm) _
    (scShare_hasParamDirectGen _ _ (hentry false) (hentry true))

private lemma finMatchParentEqSC_gen_5
    (cFn tgtFn : ℕ → (Fin 5 → ℕ) → ℕ)
    (hc : IsLogspaceComputableFn 5 cFn) (htgt : IsLogspaceComputableFn 5 tgtFn)
    (hc_lt : ∀ n r, cFn n r < finNZ (r 1) + finNZ (r 1)) :
    HasParamDirectCircuitGen 5 (fun n r =>
      (finMatchParentEqSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1)) ⟨cFn n r, hc_lt n r⟩ (tgtFn n r)).c) := by
  have hd5 : IsLogspaceComputableFn 5 (fun _ r => r 0) := ls_proj 0
  have hm5 : IsLogspaceComputableFn 5 (fun _ r => finNZ (r 1)) := ls_finNZ (ls_proj 1)
  have hB5 : IsLogspaceComputableFn 5 (fun _ r => r 2) := ls_proj 2
  have hni5 : IsLogspaceComputableFn 5 (fun _ r => finNi (r 0) (finNZ (r 1)) (r 2)) :=
    ls_mul (ls_mul (ls_mul hm5 hd5) hd5) (ls_add (ls_mul (ls_const 2) hB5) (ls_const 1))
  have h2m5 := ls_add hm5 hm5
  have hwB5 : IsLogspaceComputableFn 5 (fun _ r => sptW (finNZ (r 1) + finNZ (r 1))) :=
    ls_add (ls_log2 (ls_add h2m5 (ls_const 2))) (ls_const 1)
  have hpConst : HasParamDirectCircuitGen 5 (fun n r =>
      (scConst (finNi (r 0) (finNZ (r 1)) (r 2)) (sptW (finNZ (r 1) + finNZ (r 1)))
        (fun b => decide ((tgtFn n r / 2 ^ b.1) % 2 = 1))).c) := by
    refine constCircuit_hasParamDirectGen _ _ _ hni5 hwB5 ?_
    have hb6 := ls_proj (k := 6) (Fin.last 5)
    have hw6 := isLogspaceComputableFn_weakenLast hwB5
    have ht6 := isLogspaceComputableFn_weakenLast htgt
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only; split_ifs with h1 h2 <;> simp_all)
      (ls_ifLt hb6 hw6 (ls_ifEq (ls_bitTest ht6 hb6) (ls_const 1) (ls_const 1) (ls_const 0)) (ls_const 0))
  dsimp only [finMatchParentEqSC]
  refine scPipe_hasParamDirectGen _
    (fun _ r => scOf (eqBitsCircuit (sptW (finNZ (r 1) + finNZ (r 1))))
      (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
    _
    (scShare_hasParamDirectGen _ _
      (hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast finGraphAndSptSC_gen_3))
      hpConst)
    (eqBitsCircuit_hasParamDirectGen _ hwB5) ?_
  have hd6 := isLogspaceComputableFn_weakenLast hd5
  have hm6 := isLogspaceComputableFn_weakenLast hm5
  have hB6 := isLogspaceComputableFn_weakenLast hB5
  have h2m6 := ls_add hm6 hm6
  have hwB6 := isLogspaceComputableFn_weakenLast hwB5
  have hc6 := isLogspaceComputableFn_weakenLast hc
  have hb6 := ls_proj (k := 6) (Fin.last 5)
  have hwInt6 := ls_add (ls_add (ls_mul (ls_mul hd6 hd6) hB6) hB6) (ls_const 5)
  have hwT6 := ls_add (ls_add (ls_mul (ls_const 2) hwInt6) (ls_log2 (ls_add hd6 (ls_const 1)))) (ls_const 2)
  have hcdOut6 := ls_add (ls_add (ls_add (ls_add (ls_add hm6 (ls_mul (ls_mul hd6 hm6) hwInt6))
    (ls_mul (ls_mul hm6 hd6) hwInt6)) (ls_mul (ls_mul hm6 hm6) hwT6))
    (ls_mul (ls_mul hm6 hm6) hwT6)) (ls_mul hm6 hm6)
  have hgb6 := ls_add (ls_add hm6 hm6) hcdOut6
  have hsptOut6 := ls_add (ls_add (ls_mul h2m6 hwB6) (ls_mul h2m6 hwB6)) (ls_mul h2m6 h2m6)
  have hgsOut6 := ls_add (ls_add (ls_add (ls_add hgb6 (ls_const 1)) (ls_const 1)) h2m6) hsptOut6
  have hoffSpt6 := ls_add (ls_add hgb6 (ls_const 2)) h2m6
  exact isLogspaceComputableFn_congr
    (fun _ a => by
      dsimp only [finGsOut, finGraphOut, clearDenomOut, sparseSptOut, finWT, finWInt, sptW]
      split_ifs <;> rfl)
    (ls_ifLt hb6 (ls_mul (ls_const 2) hwB6)
      (ls_ifLt hb6 hwB6
        (ls_add (ls_add (ls_add hoffSpt6 (ls_mul h2m6 hwB6)) (ls_mul hc6 hwB6)) hb6)
        (ls_add hgsOut6 (ls_sub hb6 hwB6)))
      (ls_const 0))

private lemma finEdgeWeightsSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finEdgeWeightsSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  have hd3 : IsLogspaceComputableFn 3 (fun _ p => p 0) := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 (fun _ p => finNZ (p 1)) := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 (fun _ p => p 2) := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 (fun _ p => finNi (p 0) (finNZ (p 1)) (p 2)) :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 (fun _ p => finWInt (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 (fun _ p => finWT (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hwE3 : IsLogspaceComputableFn 3 (fun _ p => finWEdge (p 0) (p 2)) := ls_add hwT3 (ls_const 2)
  have h2mPos : ∀ (_ : ℕ) (p : Fin 3 → ℕ), 0 < finNZ (p 1) + finNZ (p 1) := fun _ p => by
    have := finNZ_pos (p 1); omega
  dsimp only [finEdgeWeightsSC]
  refine scArray_hasParamDirectGen_clamped _ _ _ h2mPos _ hni3 (ls_mul (ls_const 2) hwE3) (ls_add hm3 hm3) ?_
  have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
  have hni4 : IsLogspaceComputableFn 4 (fun _ q => finNi (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwInt4 : IsLogspaceComputableFn 4 (fun _ q => finWInt (q 0) (q 2)) :=
    ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
  have hwT4 : IsLogspaceComputableFn 4 (fun _ q => finWT (q 0) (q 2)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
  have hwE4 : IsLogspaceComputableFn 4 (fun _ q => finWEdge (q 0) (q 2)) := ls_add hwT4 (ls_const 2)
  have hmmPos : ∀ (_ : ℕ) (q : Fin 4 → ℕ), 0 < finNZ (q 1) * finNZ (q 1) := fun _ q =>
    Nat.mul_pos (finNZ_pos (q 1)) (finNZ_pos (q 1))
  have hmatch : HasParamDirectCircuitGen 4 (fun n q =>
      (finMatchEdgeSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1))
        (finClamp (q (Fin.last 3)) (finNZ (q 1) + finNZ (q 1)) (h2mPos n fun j => q j.castSucc))).c) := by
    dsimp only [finMatchEdgeSC]
    refine scCastOut_hasParamDirectGen (fun _ q => mul_one (finNZ (q 1) * finNZ (q 1))) _
      (scArray_hasParamDirectGen_clamped _ (fun _ _ => 1) _ hmmPos _ hni4 (ls_const 1) (ls_mul hm4 hm4) ?_)
    have hd5 : IsLogspaceComputableFn 5 (fun _ r => r 0) := ls_proj 0
    have hm5 : IsLogspaceComputableFn 5 (fun _ r => finNZ (r 1)) := ls_finNZ (ls_proj 1)
    have hB5 : IsLogspaceComputableFn 5 (fun _ r => r 2) := ls_proj 2
    have hni5 : IsLogspaceComputableFn 5 (fun _ r => finNi (r 0) (finNZ (r 1)) (r 2)) :=
      ls_mul (ls_mul (ls_mul hm5 hd5) hd5) (ls_add (ls_mul (ls_const 2) hB5) (ls_const 1))
    let c5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n r =>
      (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).1
    let ij5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n r =>
      (finClamp (r (Fin.last 4)) (finNZ (r 1) * finNZ (r 1)) (hmmPos n fun j => r j.castSucc)).1
    have hc5 : IsLogspaceComputableFn 5 c5 :=
      ls_finClamp (fun n r => h2mPos n fun j => (fun k => r k.castSucc) j.castSucc) (ls_proj 3) (ls_add hm5 hm5)
    have hij5 : IsLogspaceComputableFn 5 ij5 :=
      ls_finClamp (fun n r => hmmPos n fun j => r j.castSucc) (ls_proj (Fin.last 4)) (ls_mul hm5 hm5)
    have hc5_lt : ∀ n r, c5 n r < finNZ (r 1) + finNZ (r 1) := fun _ _ => (finClamp _ _ _).2
    let i5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n r => ij5 n r / finNZ (r 1)
    let j5 : ℕ → (Fin 5 → ℕ) → ℕ := fun n r => ij5 n r % finNZ (r 1)
    have hi5 : IsLogspaceComputableFn 5 i5 := ls_div hij5 hm5
    have hj5 : IsLogspaceComputableFn 5 j5 := ls_mod hij5 hm5
    have hEq1 := finMatchParentEqSC_gen_5 c5 (fun n r => finNZ (r 1) + i5 n r) hc5 (ls_add hm5 hi5) hc5_lt
    have hEq2 := finMatchParentEqSC_gen_5 c5 j5 hc5 hj5 hc5_lt
    have hFalse := scConst_hasParamDirectGen_const _ (fun _ _ => 1) false hni5 (ls_const 1)
    have hcondC : IsLogspaceComputableFn 5 (fun n r => if c5 n r < finNZ (r 1) then 0 else 1) :=
      ls_ifLt hc5 hm5 (ls_const 0) (ls_const 1)
    have hcondJ : IsLogspaceComputableFn 5 (fun n r => if j5 n r = c5 n r then 0 else 1) :=
      ls_ifEq hj5 hc5 (ls_const 0) (ls_const 1)
    have hcondI : IsLogspaceComputableFn 5 (fun n r => if i5 n r = c5 n r - finNZ (r 1) then 0 else 1) :=
      ls_ifEq hi5 (ls_sub hc5 hm5) (ls_const 0) (ls_const 1)
    have hcomb := hasParamDirectCircuitGen_ite _ _ _ hcondC
      (hasParamDirectCircuitGen_ite _ _ _ hcondJ hEq1 hFalse)
      (hasParamDirectCircuitGen_ite _ _ _ hcondI hEq2 hFalse)
    refine hasParamDirectCircuitGen_congr (fun n r => ?_) hcomb
    have hrhs : (finMatchEdgeCellSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1))
        (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc))
        (finClamp (r (Fin.last 4)) (finNZ (r 1) * finNZ (r 1)) (hmmPos n fun j => r j.castSucc))).c =
      if c5 n r < finNZ (r 1) then
        if j5 n r = c5 n r then (finMatchParentEqSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1))
          ⟨c5 n r, hc5_lt n r⟩ (finNZ (r 1) + i5 n r)).c
        else (scConst (finNi (r 0) (finNZ (r 1)) (r 2)) 1 (fun _ => false)).c
      else
        if i5 n r = c5 n r - finNZ (r 1) then (finMatchParentEqSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1))
          ⟨c5 n r, hc5_lt n r⟩ (j5 n r)).c
        else (scConst (finNi (r 0) (finNZ (r 1)) (r 2)) 1 (fun _ => false)).c := by
      dsimp only [finMatchEdgeCellSC, i5, j5, ij5, c5]
      split_ifs <;> rfl
    refine Eq.trans ?_ hrhs.symm
    by_cases hc : c5 n r < finNZ (r 1)
    · simp only [hc, ↓reduceIte]
      by_cases hj : j5 n r = c5 n r
      · simp only [hj, ↓reduceIte]
      · simp only [hj, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    · simp only [hc, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      by_cases hi : i5 n r = c5 n r - finNZ (r 1)
      · simp only [hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
  dsimp only [finEdgeWeightCellSC]
  have hsel := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (selectOneHotCircuit (finNZ (q 1) * finNZ (q 1)) (2 * finWEdge (q 0) (q 2)))
      (selectOneHotCircuit_numInputs _ _) (selectOneHotCircuit_numOutputs _ _))
    (scShare_hasParamDirectGen _ _ hmatch (hasParamDirectCircuitGen_weakenLast finAbsIJSC_gen_3))
    (selectOneHotCircuit_hasParamDirectGen _ _ (ls_mul hm4 hm4) (ls_mul (ls_const 2) hwE4))
  have hhasM := scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (balancedBoolTreeCircuit (finNZ (q 1) * finNZ (q 1)) true)
      (balancedBoolTreeCircuit_numInputs _ true) (balancedBoolTreeCircuit_numOutputs _ true))
    hmatch (balancedBoolTreeCircuit_hasParamDirectGen _ true (ls_mul hm4 hm4))
  have honePair : HasParamDirectCircuitGen 4 (fun _ q =>
      (scConst (finNi (q 0) (finNZ (q 1)) (q 2)) (2 * finWEdge (q 0) (q 2))
        (fun b => decide (b.1 = 0 ∨ b.1 = finWEdge (q 0) (q 2)))).c) := by
    refine constCircuit_hasParamDirectGen _ _ _ hni4 (ls_mul (ls_const 2) hwE4) ?_
    have hb5 := ls_proj (k := 5) (Fin.last 4)
    have hwE5 := isLogspaceComputableFn_weakenLast hwE4
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only; split_ifs <;> simp_all)
      (ls_ifLt hb5 (ls_mul (ls_const 2) hwE5)
        (ls_ifEq hb5 (ls_const 0) (ls_const 1) (ls_ifEq hb5 hwE5 (ls_const 1) (ls_const 0)))
        (ls_const 0))
  exact scPipeDirect_hasParamDirectGen _
    (fun _ q => scOf (muxCircuit (2 * finWEdge (q 0) (q 2)))
      (muxCircuit_numInputs _) (muxCircuit_numOutputs _))
    (scCastOut_hasParamDirectGen (fun _ q => by ring) _
      (scShare_hasParamDirectGen _ _ hhasM (scShare_hasParamDirectGen _ _ hsel honePair)))
    (muxCircuit_hasParamDirectGen _ (ls_mul (ls_const 2) hwE4))

private lemma finEdgeScalesSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finEdgeScalesSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  have hd3 : IsLogspaceComputableFn 3 (fun _ p => p 0) := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 (fun _ p => finNZ (p 1)) := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 (fun _ p => p 2) := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 (fun _ p => finNi (p 0) (finNZ (p 1)) (p 2)) :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 (fun _ p => finWInt (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 (fun _ p => finWT (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have hwE3 : IsLogspaceComputableFn 3 (fun _ p => finWEdge (p 0) (p 2)) := ls_add hwT3 (ls_const 2)
  have hwS3 : IsLogspaceComputableFn 3 (fun _ p => finWScale (p 0) (finNZ (p 1)) (p 2)) :=
    ls_mul (ls_mul (ls_const 2) hm3) hwE3
  have h2mPos : ∀ (_ : ℕ) (p : Fin 3 → ℕ), 0 < finNZ (p 1) + finNZ (p 1) := fun _ p => by
    have := finNZ_pos (p 1); omega
  dsimp only [finEdgeScalesSC]
  refine scArray_hasParamDirectGen_clamped _ _ _ h2mPos _ hni3 (ls_mul (ls_const 2) hwS3) (ls_add hm3 hm3) ?_
  have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
  have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
  have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
  have hni4 : IsLogspaceComputableFn 4 (fun _ q => finNi (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_mul hm4 hd4) hd4) (ls_add (ls_mul (ls_const 2) hB4) (ls_const 1))
  have hwInt4 : IsLogspaceComputableFn 4 (fun _ q => finWInt (q 0) (q 2)) :=
    ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
  have hwT4 : IsLogspaceComputableFn 4 (fun _ q => finWT (q 0) (q 2)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
  have hwE4 : IsLogspaceComputableFn 4 (fun _ q => finWEdge (q 0) (q 2)) := ls_add hwT4 (ls_const 2)
  have hwS4 : IsLogspaceComputableFn 4 (fun _ q => finWScale (q 0) (finNZ (q 1)) (q 2)) :=
    ls_mul (ls_mul (ls_const 2) hm4) hwE4
  have h2mPos4 : ∀ (_ : ℕ) (q : Fin 4 → ℕ), 0 < finNZ (q 1) + finNZ (q 1) := fun _ q => by
    have := finNZ_pos (q 1); omega
  have hside : ∀ swapPar : Bool, HasParamDirectCircuitGen 4 (fun n q =>
      (finVertexScaleSideSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)) swapPar
        (finClamp (q (Fin.last 3)) (finNZ (q 1) + finNZ (q 1)) (h2mPos n fun j => q j.castSucc))).c) := by
    intro swapPar
    have hfac : HasParamDirectCircuitGen 4 (fun n q =>
        (finFactorsSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)) swapPar
          (finClamp (q (Fin.last 3)) (finNZ (q 1) + finNZ (q 1)) (h2mPos n fun j => q j.castSucc))).c) := by
      dsimp only [finFactorsSC]
      refine scArray_hasParamDirectGen_clamped _ _ _ h2mPos4 _ hni4 hwE4 (ls_add hm4 hm4) ?_
      have hd5 : IsLogspaceComputableFn 5 (fun _ r => r 0) := ls_proj 0
      have hm5 : IsLogspaceComputableFn 5 (fun _ r => finNZ (r 1)) := ls_finNZ (ls_proj 1)
      have hB5 : IsLogspaceComputableFn 5 (fun _ r => r 2) := ls_proj 2
      have hni5 : IsLogspaceComputableFn 5 (fun _ r => finNi (r 0) (finNZ (r 1)) (r 2)) :=
        ls_mul (ls_mul (ls_mul hm5 hd5) hd5) (ls_add (ls_mul (ls_const 2) hB5) (ls_const 1))
      have hwInt5 : IsLogspaceComputableFn 5 (fun _ r => finWInt (r 0) (r 2)) :=
        ls_add (ls_add (ls_mul (ls_mul hd5 hd5) hB5) hB5) (ls_const 5)
      have hwT5 : IsLogspaceComputableFn 5 (fun _ r => finWT (r 0) (r 2)) :=
        ls_add (ls_add (ls_mul (ls_const 2) hwInt5) (ls_log2 (ls_add hd5 (ls_const 1)))) (ls_const 2)
      have hwE5 : IsLogspaceComputableFn 5 (fun _ r => finWEdge (r 0) (r 2)) := ls_add hwT5 (ls_const 2)
      have h2m5 := ls_add hm5 hm5
      have hwB5 : IsLogspaceComputableFn 5 (fun _ r => sptW (finNZ (r 1) + finNZ (r 1))) :=
        ls_add (ls_log2 (ls_add h2m5 (ls_const 2))) (ls_const 1)
      have hcdOut5 := ls_add (ls_add (ls_add (ls_add (ls_add hm5 (ls_mul (ls_mul hd5 hm5) hwInt5))
        (ls_mul (ls_mul hm5 hd5) hwInt5)) (ls_mul (ls_mul hm5 hm5) hwT5))
        (ls_mul (ls_mul hm5 hm5) hwT5)) (ls_mul hm5 hm5)
      have hgb5 := ls_add (ls_add hm5 hm5) hcdOut5
      have hsptOut5 := ls_add (ls_add (ls_mul h2m5 hwB5) (ls_mul h2m5 hwB5)) (ls_mul h2m5 h2m5)
      have hgsOut5 : IsLogspaceComputableFn 5 (fun _ r => finGsOut (r 0) (finNZ (r 1)) (r 2)) :=
        ls_add (ls_add (ls_add (ls_add hgb5 (ls_const 1)) (ls_const 1)) h2m5) hsptOut5
      have hv5 : IsLogspaceComputableFn 5 (fun n r =>
          (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).1) :=
        ls_finClamp (fun n r => h2mPos n fun j => (fun k => r k.castSucc) j.castSucc) (ls_proj 3) h2m5
      have hc5 : IsLogspaceComputableFn 5 (fun n r =>
          (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1) :=
        ls_finClamp (fun n r => h2mPos4 n fun j => r j.castSucc) (ls_proj (Fin.last 4)) h2m5
      have hgs5 := hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast finGraphAndSptSC_gen_3)
      dsimp only [finFactorCellSC]
      have hrootC : HasParamDirectCircuitGen 5 (fun n r =>
          (scPipeDirect (finGraphAndSptSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1)))
            (scWire (finGsOut (r 0) (finNZ (r 1)) (r 2)) 1 fun _ =>
              ⟨finGraphOut (r 0) (finNZ (r 1)) (r 2) + 2 +
                (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1,
                by
                  have hlt := (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).2
                  dsimp only [finGsOut]; omega⟩)).c) := by
        refine scPipeDirect_hasParamDirectGen _ _ hgs5 ?_
        refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hgsOut5 (ls_const 1) ?_
        exact isLogspaceComputableFn_congr (fun _ a => by dsimp only [finGraphOut, clearDenomOut, finWT, finWInt]; split_ifs <;> rfl)
          (ls_ifLt (ls_proj (Fin.last 5)) (ls_const 1)
            (ls_add (ls_add (isLogspaceComputableFn_weakenLast hgb5) (ls_const 2))
              (isLogspaceComputableFn_weakenLast hc5))
            (ls_const 0))
      have hnotRootC := scPipeDirect_hasParamDirectGen _
        (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
        hrootC (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
      have hreachCV : HasParamDirectCircuitGen 5 (fun n r =>
          (scPipeDirect (finGraphAndSptSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1)))
            (scWire (finGsOut (r 0) (finNZ (r 1)) (r 2)) 1 fun _ =>
              have hProd := mul_add_lt_mul_left
                (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).2
                (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).2
              ⟨finGraphOut (r 0) (finNZ (r 1)) (r 2) + 2 + (finNZ (r 1) + finNZ (r 1)) +
                (finNZ (r 1) + finNZ (r 1)) * sptW (finNZ (r 1) + finNZ (r 1)) +
                (finNZ (r 1) + finNZ (r 1)) * sptW (finNZ (r 1) + finNZ (r 1)) +
                (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1 * (finNZ (r 1) + finNZ (r 1)) +
                (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).1,
                by dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩)).c) := by
        refine scPipeDirect_hasParamDirectGen _ _ hgs5 ?_
        refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hgsOut5 (ls_const 1) ?_
        have hgb6 := isLogspaceComputableFn_weakenLast hgb5
        have h2m6 := isLogspaceComputableFn_weakenLast h2m5
        have hwB6 := isLogspaceComputableFn_weakenLast hwB5
        have hc6 := isLogspaceComputableFn_weakenLast hc5
        have hv6 := isLogspaceComputableFn_weakenLast hv5
        exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finGraphOut, clearDenomOut, finWT, finWInt, sptW]; split_ifs <;> rfl)
          (ls_ifLt (ls_proj (Fin.last 5)) (ls_const 1)
            (ls_add (ls_add (ls_add (ls_add (ls_add (ls_add hgb6 (ls_const 2)) h2m6)
              (ls_mul h2m6 hwB6)) (ls_mul h2m6 hwB6)) (ls_mul hc6 h2m6)) hv6)
            (ls_const 0))
      have hinPath := scPipeDirect_hasParamDirectGen _
        (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
        (scCastOut_hasParamDirectGen (fun _ _ => by decide) _ (scShare_hasParamDirectGen _ _ hnotRootC hreachCV))
        (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
      let diffParSC : ∀ (n : ℕ) (r : Fin 5 → ℕ), SC (finNi (r 0) (finNZ (r 1)) (r 2)) 1 := fun n r =>
        scPipe (finGraphAndSptSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1)))
          (scOf (xorBitsCircuit 1) (xorBitsCircuit_numInputs 1) (xorBitsCircuit_numOutputs 1)) fun b =>
          have hwb_pos : 0 < sptW (finNZ (r 1) + finNZ (r 1)) := by dsimp [sptW]; omega
          if b.1 = 0 then
            have hProd := mul_add_lt_mul_left
              (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).2 hwb_pos
            ⟨finGraphOut (r 0) (finNZ (r 1)) (r 2) + 2 + (finNZ (r 1) + finNZ (r 1)) +
              (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1 * sptW (finNZ (r 1) + finNZ (r 1)),
              by dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
          else
            have hProd := mul_add_lt_mul_left
              (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).2 hwb_pos
            ⟨finGraphOut (r 0) (finNZ (r 1)) (r 2) + 2 + (finNZ (r 1) + finNZ (r 1)) +
              (finClamp (r 3) (finNZ (r 1) + finNZ (r 1)) (h2mPos n fun j => (fun k => r k.castSucc) j.castSucc)).1 * sptW (finNZ (r 1) + finNZ (r 1)),
              by dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
      have hdiffPar : HasParamDirectCircuitGen 5 (fun n r => (diffParSC n r).c) := by
        dsimp only [diffParSC]
        refine scPipe_hasParamDirectGen _ _ _ hgs5 (xorBitsCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1)) ?_
        have hgb6 := isLogspaceComputableFn_weakenLast hgb5
        have h2m6 := isLogspaceComputableFn_weakenLast h2m5
        have hwB6 := isLogspaceComputableFn_weakenLast hwB5
        have hc6 := isLogspaceComputableFn_weakenLast hc5
        have hv6 := isLogspaceComputableFn_weakenLast hv5
        have hb6 := ls_proj (k := 6) (Fin.last 5)
        have hoff6 := ls_add (ls_add hgb6 (ls_const 2)) h2m6
        exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finGraphOut, clearDenomOut, finWT, finWInt, sptW]; split_ifs <;> rfl)
          (ls_ifLt hb6 (ls_const 2)
            (ls_ifEq hb6 (ls_const 0) (ls_add hoff6 (ls_mul hc6 hwB6)) (ls_add hoff6 (ls_mul hv6 hwB6)))
            (ls_const 0))
      have hpicked : HasParamDirectCircuitGen 5 (fun n r =>
          (scPipe (scShare (diffParSC n r)
              (finEdgeWeightsSC (r 0) (finNZ (r 1)) (r 2) (finNZ_ne_zero (r 1))))
            (scOf (muxCircuit (finWEdge (r 0) (r 2))) (muxCircuit_numInputs _) (muxCircuit_numOutputs _))
            fun b =>
              have hb2 : b.1 < 1 + 2 * finWEdge (r 0) (r 2) := b.2
              if hb0' : b.1 = 0 then ⟨0, by omega⟩
              else if hb : b.1 - 1 < finWEdge (r 0) (r 2) then
                have hProd := mul_add_lt_mul_left
                  (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).2
                  (by split_ifs <;> omega : (if swapPar then finWEdge (r 0) (r 2) + (b.1 - 1) else b.1 - 1) < 2 * finWEdge (r 0) (r 2))
                ⟨1 + (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1 * (2 * finWEdge (r 0) (r 2)) +
                  (if swapPar then finWEdge (r 0) (r 2) + (b.1 - 1) else b.1 - 1), by omega⟩
              else
                have hProd := mul_add_lt_mul_left
                  (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).2
                  (by split_ifs <;> omega : (if swapPar then b.1 - 1 - finWEdge (r 0) (r 2) else finWEdge (r 0) (r 2) + (b.1 - 1 - finWEdge (r 0) (r 2))) < 2 * finWEdge (r 0) (r 2))
                ⟨1 + (finClamp (r (Fin.last 4)) (finNZ (r 1) + finNZ (r 1)) (h2mPos4 n fun j => r j.castSucc)).1 * (2 * finWEdge (r 0) (r 2)) +
                  (if swapPar then b.1 - 1 - finWEdge (r 0) (r 2) else finWEdge (r 0) (r 2) + (b.1 - 1 - finWEdge (r 0) (r 2))), by omega⟩).c) := by
        refine scPipe_hasParamDirectGen _ _ _
          (scShare_hasParamDirectGen _ _ hdiffPar
            (hasParamDirectCircuitGen_weakenLast (hasParamDirectCircuitGen_weakenLast finEdgeWeightsSC_gen_3)))
          (muxCircuit_hasParamDirectGen _ hwE5) ?_
        have hwE6 := isLogspaceComputableFn_weakenLast hwE5
        have hc6 := isLogspaceComputableFn_weakenLast hc5
        have hb6 := ls_proj (k := 6) (Fin.last 5)
        have hbase6 := ls_add (ls_const 1) (ls_mul hc6 (ls_mul (ls_const 2) hwE6))
        have hb1 := ls_sub hb6 (ls_const 1)
        cases swapPar
        · exact isLogspaceComputableFn_congr
            (fun _ a => by dsimp only [finWEdge]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)
            (ls_ifLt hb6 (ls_add (ls_const 1) (ls_mul (ls_const 2) hwE6))
              (ls_ifEq hb6 (ls_const 0) (ls_const 0)
                (ls_ifLt hb1 hwE6 (ls_add hbase6 hb1) (ls_add hbase6 (ls_add hwE6 (ls_sub hb1 hwE6)))))
              (ls_const 0))
        · exact isLogspaceComputableFn_congr
            (fun _ a => by dsimp only [finWEdge]; simp only [↓reduceIte]; split_ifs <;> rfl)
            (ls_ifLt hb6 (ls_add (ls_const 1) (ls_mul (ls_const 2) hwE6))
              (ls_ifEq hb6 (ls_const 0) (ls_const 0)
                (ls_ifLt hb1 hwE6 (ls_add hbase6 (ls_add hwE6 hb1)) (ls_add hbase6 (ls_sub hb1 hwE6))))
              (ls_const 0))
      have honeConst : HasParamDirectCircuitGen 5 (fun _ r =>
          (scConst (finNi (r 0) (finNZ (r 1)) (r 2)) (finWEdge (r 0) (r 2)) (fun b => decide (b.1 = 0))).c) := by
        refine constCircuit_hasParamDirectGen _ _ _ hni5 hwE5 ?_
        have hb6 := ls_proj (k := 6) (Fin.last 5)
        have hwE6 := isLogspaceComputableFn_weakenLast hwE5
        exact isLogspaceComputableFn_congr
          (fun _ a => by
            dsimp only
            by_cases h1 : a (Fin.last 5) < finWEdge (a (Fin.castSucc 0)) (a (Fin.castSucc 2))
            · rw [dif_pos h1, if_pos h1]
              by_cases h2 : a (Fin.last 5) = 0
              · rw [if_pos h2]; simp only [h2, decide_true, ↓reduceIte]
              · rw [if_neg h2]; simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            · rw [dif_neg h1, if_neg h1])
          (ls_ifLt hb6 hwE6 (ls_ifEq hb6 (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
      exact scPipeDirect_hasParamDirectGen _
        (fun _ r => scOf (muxCircuit (finWEdge (r 0) (r 2))) (muxCircuit_numInputs _) (muxCircuit_numOutputs _))
        (scCastOut_hasParamDirectGen (fun _ r => by ring) _
          (scShare_hasParamDirectGen _ _ hinPath (scShare_hasParamDirectGen _ _ hpicked honeConst)))
        (muxCircuit_hasParamDirectGen _ hwE5)
    dsimp only [finVertexScaleSideSC]
    have him := scPipeDirect_hasParamDirectGen _
      (fun _ q => scOf (iterMulCircuit (finNZ (q 1) + finNZ (q 1)) (finWEdge (q 0) (q 2)))
        (iterMulCircuit_numInputs _ _) (iterMulCircuit_numOutputs _ _))
      hfac (iterMulCircuit_hasParamDirectGen_param _ _ (ls_add hm4 hm4) hwE4)
    have hmax4 : IsLogspaceComputableFn 4 (fun _ q => max ((finNZ (q 1) + finNZ (q 1)) * finWEdge (q 0) (q 2)) 2) :=
      ls_max (ls_mul (ls_add hm4 hm4) hwE4) (ls_const 2)
    refine scPipeDirect_hasParamDirectGen _ _ him ?_
    refine wirePermCircuit_hasParamDirectGen _ _ _ hmax4 hwS4 ?_
    have hb5 := ls_proj (k := 5) (Fin.last 4)
    have hwS5 := isLogspaceComputableFn_weakenLast hwS4
    exact isLogspaceComputableFn_congr (fun _ a => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt hb5 hwS5 hb5 (ls_const 0))
  dsimp only [finVertexScaleSC]
  exact scCastOut_hasParamDirectGen (fun _ q => (two_mul (finWScale (q 0) (finNZ (q 1)) (q 2))).symm) _
    (scShare_hasParamDirectGen _ _ (hside false) (hside true))


/-! ### Stage 3: Edge Unit-Scaling Checks and Final Decision -/

def finAbsEntryScaleSC (d m B : ℕ) (hm0 : m ≠ 0) (useDen : Bool) (ji : Fin (m * m)) :
    SC (finNi d m B) (finWScale d m B) :=
  let wT := finWT d B
  let wScale := finWScale d m B
  let offPrep := m + m
  let j := ji.1 / m
  let i := ji.1 % m
  have hj : j < m := div_lt_of_lt_mul_left ji.2
  have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let absSC : SC wT wT :=
    scOf (absTwosCircuit wT) (absTwosCircuit_numInputs wT) (absTwosCircuit_numOutputs wT)
  let extScaleSC : SC wT wScale :=
    scOf (zeroExtendCircuit wT wScale)
      (zeroExtendCircuit_numInputs wT wScale)
      (zeroExtendCircuit_numOutputs wT wScale)
  let slice : SC (finNi d m B) wT := scPipe (finGraphAndSptSC d m B hm0) absSC fun b =>
    have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hi hj) b.2
    let baseOff := if useDen then finTDenOff d m B else finTNumOff d m B
    ⟨offPrep + baseOff + (i * m + j) * wT + b.1, by
      dsimp only [baseOff, finGsOut, finGraphOut, clearDenomOut, offPrep, finTDenOff, finTNumOff,
        wT, finWT, finWInt] at hProd ⊢
      split_ifs <;> omega⟩
  scPipeDirect slice extScaleSC

def finEdgeSideProdSC (d m B : ℕ) (hm0 : m ≠ 0) (useDen : Bool) (ji : Fin (m * m)) :
    SC (finNi d m B) (finWProd3 d m B) :=
  let wScale := finWScale d m B
  let scOut := (m + m) * (2 * wScale)
  have hwScale_pos : 0 < wScale :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hm0))
      (by dsimp [finWEdge, finWT, finWInt]; omega)
  let j := ji.1 / m
  let i := ji.1 % m
  have hj : j < m := div_lt_of_lt_mul_left ji.2
  have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let mul3SC : SC (3 * wScale) (finWProd3 d m B) :=
    scOf (iterMulCircuit 3 wScale) (iterMulCircuit_numInputs 3 wScale) (iterMulCircuit_numOutputs 3 wScale)
  scPipe (scShare (finEdgeScalesSC d m B hm0) (finAbsEntryScaleSC d m B hm0 useDen ji)) mul3SC fun b =>
    let idx := b.1 / wScale
    let bit := b.1 % wScale
    have hbit : bit < wScale := Nat.mod_lt _ hwScale_pos
    let sideOff := if useDen then wScale else 0
    if idx = 0 then
      have hProd := mul_add_lt_mul_left (by omega : j < m + m)
        (by dsimp only [sideOff]; split_ifs <;> omega : sideOff + bit < 2 * wScale)
      ⟨j * (2 * wScale) + sideOff + bit, by dsimp only [scOut, sideOff, wScale] at hProd ⊢; omega⟩
    else if idx = 1 then
      have hProd := mul_add_lt_mul_left (by omega : m + i < m + m)
        (by dsimp only [sideOff]; split_ifs <;> omega : sideOff + bit < 2 * wScale)
      ⟨(m + i) * (2 * wScale) + sideOff + bit, by dsimp only [scOut, sideOff, wScale] at hProd ⊢; omega⟩
    else ⟨scOut + bit, by dsimp only [scOut, wScale] at hbit ⊢; omega⟩

def finEdgeCheckCellSC (d m B : ℕ) (hm0 : m ≠ 0) (ji : Fin (m * m)) :
    SC (finNi d m B) 1 :=
  let wProd3 := finWProd3 d m B
  let j := ji.1 / m
  let i := ji.1 % m
  have hj : j < m := div_lt_of_lt_mul_left ji.2
  have hi : i < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let eqSides : SC (finNi d m B) 1 :=
    scPipeDirect
      (scCastOut (two_mul wProd3).symm
        (scShare (finEdgeSideProdSC d m B hm0 false ji) (finEdgeSideProdSC d m B hm0 true ji)))
      (scOf (eqBitsCircuit wProd3) (eqBitsCircuit_numInputs wProd3) (eqBitsCircuit_numOutputs wProd3))
  let isEdge : SC (finNi d m B) 1 :=
    scPipe (finGraphAndSptSC d m B hm0)
      (scOf (balancedBoolTreeCircuit 3 false)
        (balancedBoolTreeCircuit_numInputs 3 false)
        (balancedBoolTreeCircuit_numOutputs 3 false))
      fun b =>
        if b.1 = 0 then ⟨j, by dsimp only [finGsOut, finGraphOut]; omega⟩
        else if b.1 = 1 then ⟨m + i, by dsimp only [finGsOut, finGraphOut]; omega⟩
        else
          have hProd := mul_add_lt_mul_left hi hj
          ⟨m + m + finArcOff d m B + i * m + j,
            by dsimp only [finGsOut, finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega⟩
  let notEdge : SC (finNi d m B) 1 :=
    scPipeDirect isEdge (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notEdge eqSides))
    (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))

def finAllEdgesOkSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  scPipeDirect
    (scCastOut (mul_one (m * m)) (scArray (finNi d m B) 1 (m * m) (finEdgeCheckCellSC d m B hm0)))
    (scOf (balancedBoolTreeCircuit (m * m) false)
      (balancedBoolTreeCircuit_numInputs (m * m) false)
      (balancedBoolTreeCircuit_numOutputs (m * m) false))

def finMainSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (finNi d m B) 1 :=
  let gs := finGraphAndSptSC d m B hm0
  let sparseIn : SC (finNi d m B) 1 :=
    scPipeDirect gs (scWire (finGsOut d m B) 1 fun _ => ⟨finGraphOut d m B, by dsimp only [finGsOut]; omega⟩)
  let mainOk : SC (finNi d m B) 1 :=
    scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare sparseIn (finAllEdgesOkSC d m B hm0)))
      (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
  let hasRootWire : SC (finNi d m B) 1 :=
    scPipeDirect gs (scWire (finGsOut d m B) 1 fun _ => ⟨finGraphOut d m B + 1, by dsimp only [finGsOut]; omega⟩)
  let notHasRoot : SC (finNi d m B) 1 :=
    scPipeDirect hasRootWire (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notHasRoot mainOk))
    (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))

def schemaTestFiniteIfIrreducibleSC (_N d m B : ℕ) : SC (m * d * d * (2 * B + 1)) 1 :=
  let ni := m * d * d * (2 * B + 1)
  if d = 1 then scConst ni 1 (fun _ => true)
  else if hm0 : m = 0 then scConst ni 1 (fun _ => true)
  else if B = 0 then scConst ni 1 (fun _ => false)
  else finMainSC d m B hm0

def schemaTestFiniteIfIrreducibleCircuit (N d m B : ℕ) : BoolCircuit :=
  (schemaTestFiniteIfIrreducibleSC N d m B).c

@[simp] lemma schemaTestFiniteIfIrreducibleCircuit_numInputs (N d m B : ℕ) :
    (schemaTestFiniteIfIrreducibleCircuit N d m B).numInputs = m * d * d * (2 * B + 1) :=
  (schemaTestFiniteIfIrreducibleSC N d m B).hIn

@[simp] lemma schemaTestFiniteIfIrreducibleCircuit_numOutputs (N d m B : ℕ) :
    (schemaTestFiniteIfIrreducibleCircuit N d m B).numOutputs = 1 :=
  (schemaTestFiniteIfIrreducibleSC N d m B).hOut

/-! #### Stage 3 Size, Depth, and Uniformity -/

private lemma finMainSC_size :
    ∃ p : Polynomial ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finMainSC d m B hm0).c.size ≤ p.eval (d + m + B) := by
  obtain ⟨pgs, hpgs⟩ := finGraphAndSptSC_size
  obtain ⟨pes, hpes⟩ := finEdgeScalesSC_size
  obtain ⟨pabs, hpabs⟩ := absTwosCircuit_size
  obtain ⟨pim, hpim⟩ := iterMulCircuit_correct_and_uniform.2.2.1
  let wTPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 13
  let wEPoly : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X + Polynomial.C 15
  let wSPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * wEPoly
  let wP3Poly : Polynomial ℕ := Polynomial.C 3 * wSPoly + Polynomial.C 2
  let im3ArgPoly : Polynomial ℕ := Polynomial.C 4 * wSPoly + Polynomial.C 3
  let absScalePoly : Polynomial ℕ := pgs + pabs.comp wTPoly + wTPoly + wSPoly + Polynomial.C 1
  let sideProdPoly : Polynomial ℕ := pes + absScalePoly + pim.comp im3ArgPoly + Polynomial.C 1
  let edgeCellPoly : Polynomial ℕ :=
    Polynomial.C 2 * sideProdPoly + Polynomial.C 16 * wP3Poly + pgs + Polynomial.C 30
  let allEdgesPoly : Polynomial ℕ :=
    Polynomial.X ^ 2 * (edgeCellPoly + Polynomial.C 1) + Polynomial.C 4 * (Polynomial.X ^ 2 + Polynomial.C 1)
  refine ⟨pgs + pgs + allEdgesPoly + Polynomial.C 20, fun d m B hm0 => ?_⟩
  have hgs := hpgs d m B hm0
  have hes := hpes d m B hm0
  have hwT := finWT_le d m B
  have hwT' : finWT d B ≤ wTPoly.eval (d + m + B) := by
    simp only [wTPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; omega
  have hwS' : finWScale d m B ≤ wSPoly.eval (d + m + B) := by
    have h := finWScale_le d m B
    simp only [wSPoly, wEPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; exact h
  have hwP3 : finWProd3 d m B ≤ wP3Poly.eval (d + m + B) := by
    dsimp only [finWProd3]
    simp only [wP3Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  have habs_le : (absTwosCircuit (finWT d B)).size ≤ (pabs.comp wTPoly).eval (d + m + B) := by
    simpa only [Polynomial.eval_comp] using le_trans (hpabs (finWT d B)) (nat_poly_eval_mono pabs hwT')
  have him3_le : (iterMulCircuit 3 (finWScale d m B)).size ≤ (pim.comp im3ArgPoly).eval (d + m + B) := by
    have h1 := hpim 3 (finWScale d m B)
    have harg : 3 * finWScale d m B + 3 + finWScale d m B ≤ im3ArgPoly.eval (d + m + B) := by
      simp only [im3ArgPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
    simpa only [Polynomial.eval_comp] using le_trans h1 (nat_poly_eval_mono pim harg)
  have hmsq : m * m ≤ (d + m + B) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have habsScale : ∀ useDen ji, (finAbsEntryScaleSC d m B hm0 useDen ji).c.size ≤ absScalePoly.eval (d + m + B) := by
    intro useDen ji
    dsimp only [finAbsEntryScaleSC]
    rw [scPipeDirect_size, scPipe_size]; dsimp only [scOf]
    rw [zeroExtendCircuit_size]
    simp only [absScalePoly, Polynomial.eval_add, Polynomial.eval_C]; omega
  have hsideProd : ∀ useDen ji, (finEdgeSideProdSC d m B hm0 useDen ji).c.size ≤ sideProdPoly.eval (d + m + B) := by
    intro useDen ji
    dsimp only [finEdgeSideProdSC]
    rw [scPipe_size, scShare_size]; dsimp only [scOf]
    have ha := habsScale useDen ji
    simp only [sideProdPoly, Polynomial.eval_add, Polynomial.eval_C]; omega
  have hallEdges : (finAllEdgesOkSC d m B hm0).c.size ≤ allEdgesPoly.eval (d + m + B) := by
    dsimp only [finAllEdgesOkSC]
    rw [scPipeDirect_size, scCastOut_size]; dsimp only [scOf]
    have hbt := balancedBoolTreeCircuit_size (m * m) false
    have harr := scArray_size_le _ _ _ (finEdgeCheckCellSC d m B hm0) (edgeCellPoly.eval (d + m + B)) fun ji => by
      dsimp only [finEdgeCheckCellSC]
      rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipe_size,
        scPipeDirect_size, scCastOut_size, scShare_size]
      dsimp only [scOf]
      rw [bitwiseOpCircuit_size, bitwiseNotCircuit_size]
      have hbt3 := balancedBoolTreeCircuit_size 3 false
      have heq := eqBitsCircuit_size (finWProd3 d m B)
      have hs0 := hsideProd false ji; have hs1 := hsideProd true ji
      simp only [edgeCellPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
    have hmul : m * m * (edgeCellPoly.eval (d + m + B) + 1) ≤
        (d + m + B) ^ 2 * (edgeCellPoly.eval (d + m + B) + 1) := Nat.mul_le_mul_right _ hmsq
    simp only [allEdgesPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; omega
  dsimp only [finMainSC]
  rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipeDirect_size,
    scWire_size, scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scWire_size]
  dsimp only [scOf]
  rw [bitwiseOpCircuit_size, bitwiseOpCircuit_size, bitwiseNotCircuit_size]
  simp only [Polynomial.eval_add, Polynomial.eval_C]; omega

private lemma finMainSC_depth :
    ∃ c : ℕ, ∀ d m B (hm0 : m ≠ 0),
      (finMainSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
  obtain ⟨cgs, hcgs⟩ := finGraphAndSptSC_depth
  obtain ⟨ces, hces⟩ := finEdgeScalesSC_depth
  obtain ⟨cabs, hcabs⟩ := absTwosCircuit_circuitDepth
  obtain ⟨cim, hcim⟩ := iterMulCircuit_correct_and_uniform.2.2.2
  refine ⟨max cgs ces + 15 * cabs + 256 * cim + 300, fun d m B hm0 => ?_⟩
  have hgs := hcgs d m B hm0
  have hes := hces d m B hm0
  have hL1 : 1 ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_one (d + m + B)
  have hLle : Nat.log 2 (d + m + B + 2) ≤ (Nat.log 2 (d + m + B + 2)) ^ 2 := log2_sq_ge_log2 (d + m + B)
  have hgs' : (finGraphAndSptSC d m B hm0).c.circuitDepth ≤
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 :=
    le_trans hgs (Nat.mul_le_mul_right _ (le_max_left cgs ces))
  have hes' : (finEdgeScalesSC d m B hm0).c.circuitDepth ≤
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 :=
    le_trans hes (Nat.mul_le_mul_right _ (le_max_right cgs ces))
  have hlog_wT : Nat.log 2 (finWT d B + 2) ≤ 12 * Nat.log 2 (d + m + B + 2) := by
    have hw := finWT_le d m B
    have hpoly : finWT d B ≤ 18 * (d + m + B + 2) ^ 3 := by
      have h1 : (d + m + B) ^ 3 ≤ (d + m + B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : d + m + B ≤ (d + m + B + 2) ^ 3 :=
        le_trans (by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) (d + m + B + 2))
      have h3 : 1 ≤ (d + m + B + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
    have h := log2_le_mul_log2 3 18 (d + m + B) (finWT d B) hpoly
    have hc : Nat.log 2 (18 + 2) = 4 := by decide
    exact le_trans h (Nat.mul_le_mul_right _ (by omega))
  have habs_d : (absTwosCircuit (finWT d B)).circuitDepth ≤
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h1 := hcabs (finWT d B)
    have h2 : cabs * Nat.log 2 (finWT d B + 2) ≤ cabs * (15 * (Nat.log 2 (d + m + B + 2)) ^ 2) :=
      Nat.mul_le_mul_left cabs (le_trans hlog_wT (by have := Nat.mul_le_mul_left 12 hLle; omega))
    have h3 : cabs * (15 * (Nat.log 2 (d + m + B + 2)) ^ 2) = 15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
    omega
  have hwS_poly : finWScale d m B ≤ 40 * (d + m + B + 2) ^ 4 := by
    have h := finWScale_le d m B
    have h1 : 2 * (d + m + B) ≤ 2 * (d + m + B + 2) := by omega
    have h2 : 2 * (d + m + B) ^ 3 + 3 * (d + m + B) + 15 ≤ 20 * (d + m + B + 2) ^ 3 := by
      have ha : (d + m + B) ^ 3 ≤ (d + m + B + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hb : d + m + B ≤ (d + m + B + 2) ^ 3 :=
        le_trans (by omega) (Nat.le_self_pow (by decide : 3 ≠ 0) (d + m + B + 2))
      have hc : 1 ≤ (d + m + B + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
      omega
    calc finWScale d m B
        ≤ 2 * (d + m + B) * (2 * (d + m + B) ^ 3 + 3 * (d + m + B) + 15) := h
      _ ≤ (2 * (d + m + B + 2)) * (20 * (d + m + B + 2) ^ 3) := Nat.mul_le_mul h1 h2
      _ = 40 * (d + m + B + 2) ^ 4 := by ring
  have hlog_im3 : Nat.log 2 (3 * finWScale d m B + 3 + finWScale d m B + 2) ≤
      16 * Nat.log 2 (d + m + B + 2) := by
    have hpoly : 3 * finWScale d m B + 3 + finWScale d m B ≤ 165 * (d + m + B + 2) ^ 4 := by
      have h1 : 1 ≤ (d + m + B + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      omega
    have h := log2_le_mul_log2 4 165 (d + m + B) (3 * finWScale d m B + 3 + finWScale d m B) hpoly
    have hc : Nat.log 2 (165 + 2) = 7 := by decide
    exact le_trans h (Nat.mul_le_mul_right _ (by omega))
  have him3_d : (iterMulCircuit 3 (finWScale d m B)).circuitDepth ≤
      256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h1 := hcim 3 (finWScale d m B)
    have hlog3 : Nat.log 2 (3 + 2) = 2 := by decide
    have hlogS : Nat.log 2 (3 * finWScale d m B + 2) ≤ 16 * (Nat.log 2 (d + m + B + 2)) ^ 2 :=
      le_trans (Nat.log_mono_right (by omega))
        (le_trans hlog_im3 (Nat.mul_le_mul_left 16 hLle))
    calc (iterMulCircuit 3 (finWScale d m B)).circuitDepth
        ≤ cim * Nat.log 2 (3 + 2) * Nat.log 2 (3 * finWScale d m B + 2) := h1
      _ ≤ cim * 2 * (16 * (Nat.log 2 (d + m + B + 2)) ^ 2) := by
          rw [hlog3]; exact Nat.mul_le_mul_left _ hlogS
      _ = 32 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
      _ ≤ 256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hlog_p3 : Nat.log 2 (finWProd3 d m B + 1) ≤ 16 * Nat.log 2 (d + m + B + 2) := by
    have hpoly : finWProd3 d m B ≤ 165 * (d + m + B + 2) ^ 4 := by
      dsimp only [finWProd3]
      have h1 : 1 ≤ (d + m + B + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
      omega
    have h := log2_le_mul_log2 4 165 (d + m + B) (finWProd3 d m B) hpoly
    have hc : Nat.log 2 (165 + 2) = 7 := by decide
    have hmono : Nat.log 2 (finWProd3 d m B + 1) ≤ Nat.log 2 (finWProd3 d m B + 2) := Nat.log_mono_right (by omega)
    exact le_trans hmono (le_trans h (Nat.mul_le_mul_right _ (by omega)))
  have heq_d : (eqBitsCircuit (finWProd3 d m B)).circuitDepth ≤
      240 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h1 := eqBitsCircuit_circuitDepth (finWProd3 d m B)
    omega
  have hlog_msq : Nat.log 2 (m * m + 1) ≤ 6 * Nat.log 2 (d + m + B + 2) := by
    have hpoly : m * m ≤ 1 * (d + m + B + 2) ^ 2 := by
      rw [one_mul, sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h := log2_le_mul_log2 2 1 (d + m + B) (m * m) hpoly
    have hc : Nat.log 2 (1 + 2) = 1 := by decide
    exact le_trans (Nat.log_mono_right (by omega)) (le_trans h (Nat.mul_le_mul_right _ (by omega)))
  have hbt_msq : (balancedBoolTreeCircuit (m * m) false).circuitDepth ≤
      12 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    have h1 := balancedBoolTreeCircuit_circuitDepth (m * m) false
    omega
  have hbt3 : (balancedBoolTreeCircuit 3 false).circuitDepth ≤ 6 := by
    have h1 := balancedBoolTreeCircuit_circuitDepth 3 false
    have h2 : Nat.log 2 (3 + 1) = 2 := by decide
    omega
  have hzext := zeroExtendCircuit_circuitDepth (finWT d B) (finWScale d m B)
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  have hor := bitwiseOpCircuit_circuitDepth 1 false
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have habsScale : ∀ useDen ji, (finAbsEntryScaleSC d m B hm0 useDen ji).c.circuitDepth ≤
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 + 5 := fun useDen ji => by
    dsimp only [finAbsEntryScaleSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) _) _) ?_
    dsimp only [scOf]; omega
  have hsideProd : ∀ useDen ji, (finEdgeSideProdSC d m B hm0 useDen ji).c.circuitDepth ≤
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 + 10 := fun useDen ji => by
    dsimp only [finEdgeSideProdSC]
    refine le_trans (scPipe_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    have hm := max_le (le_trans hes' (by omega)) (habsScale useDen ji)
    dsimp only [scOf]; omega
  have hallEdges : (finAllEdgesOkSC d m B hm0).c.circuitDepth ≤
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      280 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by
    dsimp only [finAllEdgesOkSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]; dsimp only [scOf]
    have harr := scArray_depth_le _ _ _ (finEdgeCheckCellSC d m B hm0)
      (max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
       15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
       256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
       265 * (Nat.log 2 (d + m + B + 2)) ^ 2) fun ji => by
      dsimp only [finEdgeCheckCellSC]
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]; dsimp only [scOf]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
          15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
          256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
          260 * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ ?_) _) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) _) _) ?_
        dsimp only [scOf]; omega
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]; dsimp only [scOf]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
        have hm := max_le (hsideProd false ji) (hsideProd true ji)
        omega
      · omega
    omega
  have hexp : (max cgs ces + 15 * cabs + 256 * cim + 300) * (Nat.log 2 (d + m + B + 2)) ^ 2 =
      max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      300 * (Nat.log 2 (d + m + B + 2)) ^ 2 := by ring
  dsimp only [finMainSC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]; dsimp only [scOf]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (max_le (c := max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
      295 * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ ?_) _) _) ?_
  · refine le_trans (scPipeDirect_depth _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) _) _) ?_
    rw [scWire_depth]; dsimp only [scOf]; omega
  · refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]; dsimp only [scOf]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (max_le (c := max cgs ces * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        15 * cabs * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        256 * cim * (Nat.log 2 (d + m + B + 2)) ^ 2 +
        285 * (Nat.log 2 (d + m + B + 2)) ^ 2) ?_ (by omega)) _) _) ?_
    · refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]; omega
    · omega
  · omega

private lemma finMainSC_gen_3 :
    HasParamDirectCircuitGen 3 (fun _ p => (finMainSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
  have hd3 : IsLogspaceComputableFn 3 (fun _ p => p 0) := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 (fun _ p => finNZ (p 1)) := ls_finNZ (ls_proj 1)
  have hB3 : IsLogspaceComputableFn 3 (fun _ p => p 2) := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 (fun _ p => finNi (p 0) (finNZ (p 1)) (p 2)) :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hwInt3 : IsLogspaceComputableFn 3 (fun _ p => finWInt (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_mul hd3 hd3) hB3) hB3) (ls_const 5)
  have hwT3 : IsLogspaceComputableFn 3 (fun _ p => finWT (p 0) (p 2)) :=
    ls_add (ls_add (ls_mul (ls_const 2) hwInt3) (ls_log2 (ls_add hd3 (ls_const 1)))) (ls_const 2)
  have h2m3 := ls_add hm3 hm3
  have hwB3 : IsLogspaceComputableFn 3 (fun _ p => sptW (finNZ (p 1) + finNZ (p 1))) :=
    ls_add (ls_log2 (ls_add h2m3 (ls_const 2))) (ls_const 1)
  have hcdOut3 := ls_add (ls_add (ls_add (ls_add (ls_add hm3 (ls_mul (ls_mul hd3 hm3) hwInt3))
    (ls_mul (ls_mul hm3 hd3) hwInt3)) (ls_mul (ls_mul hm3 hm3) hwT3))
    (ls_mul (ls_mul hm3 hm3) hwT3)) (ls_mul hm3 hm3)
  have hgb3 := ls_add h2m3 hcdOut3
  have hsptOut3 := ls_add (ls_add (ls_mul h2m3 hwB3) (ls_mul h2m3 hwB3)) (ls_mul h2m3 h2m3)
  have hgsOut3 : IsLogspaceComputableFn 3 (fun _ p => finGsOut (p 0) (finNZ (p 1)) (p 2)) :=
    ls_add (ls_add (ls_add (ls_add hgb3 (ls_const 1)) (ls_const 1)) h2m3) hsptOut3
  have hmsqPos : ∀ (_ : ℕ) (p : Fin 3 → ℕ), 0 < finNZ (p 1) * finNZ (p 1) := fun _ p =>
    Nat.mul_pos (finNZ_pos (p 1)) (finNZ_pos (p 1))
  have hallEdges : HasParamDirectCircuitGen 3 (fun _ p =>
      (finAllEdgesOkSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1))).c) := by
    dsimp only [finAllEdgesOkSC]
    refine scPipeDirect_hasParamDirectGen _ _
      (scCastOut_hasParamDirectGen _ _
        (scArray_hasParamDirectGen_clamped _ (fun _ _ => 1) _ hmsqPos _ hni3 (ls_const 1) (ls_mul hm3 hm3) ?_))
      (balancedBoolTreeCircuit_hasParamDirectGen _ false (ls_mul hm3 hm3))
    have hd4 : IsLogspaceComputableFn 4 (fun _ q => q 0) := ls_proj 0
    have hm4 : IsLogspaceComputableFn 4 (fun _ q => finNZ (q 1)) := ls_finNZ (ls_proj 1)
    have hB4 : IsLogspaceComputableFn 4 (fun _ q => q 2) := ls_proj 2
    have hwInt4 : IsLogspaceComputableFn 4 (fun _ q => finWInt (q 0) (q 2)) :=
      ls_add (ls_add (ls_mul (ls_mul hd4 hd4) hB4) hB4) (ls_const 5)
    have hwT4 : IsLogspaceComputableFn 4 (fun _ q => finWT (q 0) (q 2)) :=
      ls_add (ls_add (ls_mul (ls_const 2) hwInt4) (ls_log2 (ls_add hd4 (ls_const 1)))) (ls_const 2)
    have hwE4 : IsLogspaceComputableFn 4 (fun _ q => finWEdge (q 0) (q 2)) := ls_add hwT4 (ls_const 2)
    have hwS4 : IsLogspaceComputableFn 4 (fun _ q => finWScale (q 0) (finNZ (q 1)) (q 2)) :=
      ls_mul (ls_mul (ls_const 2) hm4) hwE4
    have hwP3_4 : IsLogspaceComputableFn 4 (fun _ q => finWProd3 (q 0) (finNZ (q 1)) (q 2)) :=
      ls_max (ls_mul (ls_const 3) hwS4) (ls_const 2)
    have hji4 : IsLogspaceComputableFn 4 (fun n q =>
        (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1) :=
      ls_finClamp (fun n q => hmsqPos n fun j => q j.castSucc) (ls_proj (Fin.last 3)) (ls_mul hm4 hm4)
    have hj4 := ls_div hji4 hm4
    have hi4 := ls_mod hji4 hm4
    have hgs4 := hasParamDirectCircuitGen_weakenLast finGraphAndSptSC_gen_3
    have hes4 := hasParamDirectCircuitGen_weakenLast finEdgeScalesSC_gen_3
    have habsScale : ∀ useDen : Bool, HasParamDirectCircuitGen 4 (fun n q =>
        (finAbsEntryScaleSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)) useDen
          (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc))).c) := by
      intro useDen
      dsimp only [finAbsEntryScaleSC]
      refine scPipeDirect_hasParamDirectGen _
        (fun _ q => scOf (zeroExtendCircuit (finWT (q 0) (q 2)) (finWScale (q 0) (finNZ (q 1)) (q 2)))
          (zeroExtendCircuit_numInputs _ _) (zeroExtendCircuit_numOutputs _ _))
        ?_ (zeroExtendCircuit_hasParamDirectGen _ _ hwT4 hwS4)
      refine scPipe_hasParamDirectGen _ _ _ hgs4 (absTwosCircuit_hasParamDirectGen_param _ hwT4) ?_
      have hd5 := isLogspaceComputableFn_weakenLast hd4
      have hm5 := isLogspaceComputableFn_weakenLast hm4
      have hwInt5 := isLogspaceComputableFn_weakenLast hwInt4
      have hwT5 := isLogspaceComputableFn_weakenLast hwT4
      have hj5 := isLogspaceComputableFn_weakenLast hj4
      have hi5 := isLogspaceComputableFn_weakenLast hi4
      have hb5 := ls_proj (k := 5) (Fin.last 4)
      have htNum5 := ls_add (ls_add hm5 (ls_mul (ls_mul hd5 hm5) hwInt5)) (ls_mul (ls_mul hm5 hd5) hwInt5)
      have htDen5 := ls_add htNum5 (ls_mul (ls_mul hm5 hm5) hwT5)
      cases useDen
      · exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finTDenOff, finTNumOff, finWT, finWInt]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)
          (ls_ifLt hb5 hwT5 (ls_add (ls_add (ls_add (ls_add hm5 hm5) htNum5) (ls_mul (ls_add (ls_mul hi5 hm5) hj5) hwT5)) hb5) (ls_const 0))
      · exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finTDenOff, finTNumOff, finWT, finWInt]; simp only [↓reduceIte]; split_ifs <;> rfl)
          (ls_ifLt hb5 hwT5 (ls_add (ls_add (ls_add (ls_add hm5 hm5) htDen5) (ls_mul (ls_add (ls_mul hi5 hm5) hj5) hwT5)) hb5) (ls_const 0))
    have hsideProd : ∀ useDen : Bool, HasParamDirectCircuitGen 4 (fun n q =>
        (finEdgeSideProdSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)) useDen
          (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc))).c) := by
      intro useDen
      dsimp only [finEdgeSideProdSC]
      refine scPipe_hasParamDirectGen _ _ _
        (scShare_hasParamDirectGen _ _ hes4 (habsScale useDen))
        (iterMulCircuit_hasParamDirectGen_param (fun _ _ => 3) _ (ls_const 3) hwS4) ?_
      have hm5 := isLogspaceComputableFn_weakenLast hm4
      have hwS5 := isLogspaceComputableFn_weakenLast hwS4
      have hj5 := isLogspaceComputableFn_weakenLast hj4
      have hi5 := isLogspaceComputableFn_weakenLast hi4
      have hb5 := ls_proj (k := 5) (Fin.last 4)
      have hidx5 := ls_div hb5 hwS5
      have hbit5 := ls_mod hb5 hwS5
      have h2wS5 := ls_mul (ls_const 2) hwS5
      have hscOut5 := ls_mul (ls_add hm5 hm5) h2wS5
      cases useDen
      · exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finWScale, finWEdge, finWT, finWInt]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl)
          (ls_ifLt hb5 (ls_mul (ls_const 3) hwS5)
            (ls_ifEq hidx5 (ls_const 0)
              (ls_add (ls_add (ls_mul hj5 h2wS5) (ls_const 0)) hbit5)
              (ls_ifEq hidx5 (ls_const 1)
                (ls_add (ls_add (ls_mul (ls_add hm5 hi5) h2wS5) (ls_const 0)) hbit5)
                (ls_add hscOut5 hbit5)))
            (ls_const 0))
      · exact isLogspaceComputableFn_congr
          (fun _ a => by dsimp only [finWScale, finWEdge, finWT, finWInt]; simp only [↓reduceIte]; split_ifs <;> rfl)
          (ls_ifLt hb5 (ls_mul (ls_const 3) hwS5)
            (ls_ifEq hidx5 (ls_const 0)
              (ls_add (ls_add (ls_mul hj5 h2wS5) hwS5) hbit5)
              (ls_ifEq hidx5 (ls_const 1)
                (ls_add (ls_add (ls_mul (ls_add hm5 hi5) h2wS5) hwS5) hbit5)
                (ls_add hscOut5 hbit5)))
            (ls_const 0))
    dsimp only [finEdgeCheckCellSC]
    have heqSides := scPipeDirect_hasParamDirectGen _
      (fun _ q => scOf (eqBitsCircuit (finWProd3 (q 0) (finNZ (q 1)) (q 2)))
        (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
      (scCastOut_hasParamDirectGen (fun _ q => (two_mul (finWProd3 (q 0) (finNZ (q 1)) (q 2))).symm) _
        (scShare_hasParamDirectGen _ _ (hsideProd false) (hsideProd true)))
      (eqBitsCircuit_hasParamDirectGen _ hwP3_4)
    have hisEdge : HasParamDirectCircuitGen 4 (fun n q =>
        (scPipe (finGraphAndSptSC (q 0) (finNZ (q 1)) (q 2) (finNZ_ne_zero (q 1)))
          (scOf (balancedBoolTreeCircuit 3 false)
            (balancedBoolTreeCircuit_numInputs 3 false)
            (balancedBoolTreeCircuit_numOutputs 3 false))
          fun b =>
            if b.1 = 0 then
              ⟨(finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 / finNZ (q 1),
                by have := div_lt_of_lt_mul_left (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).2
                   dsimp only [finGsOut, finGraphOut]; omega⟩
            else if b.1 = 1 then
              ⟨finNZ (q 1) + (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 % finNZ (q 1),
                by have := Nat.mod_lt (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 (finNZ_pos (q 1))
                   dsimp only [finGsOut, finGraphOut]; omega⟩
            else
              have hProd := mul_add_lt_mul_left
                (Nat.mod_lt (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 (finNZ_pos (q 1)))
                (div_lt_of_lt_mul_left (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).2)
              ⟨finNZ (q 1) + finNZ (q 1) + finArcOff (q 0) (finNZ (q 1)) (q 2) +
                ((finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 % finNZ (q 1)) * finNZ (q 1) +
                (finClamp (q (Fin.last 3)) (finNZ (q 1) * finNZ (q 1)) (hmsqPos n fun j => q j.castSucc)).1 / finNZ (q 1),
                by dsimp only [finGsOut, finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega⟩).c) := by
      refine scPipe_hasParamDirectGen _ _ _ hgs4
        (balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 3) false (ls_const 3)) ?_
      have hd5 := isLogspaceComputableFn_weakenLast hd4
      have hm5 := isLogspaceComputableFn_weakenLast hm4
      have hwInt5 := isLogspaceComputableFn_weakenLast hwInt4
      have hwT5 := isLogspaceComputableFn_weakenLast hwT4
      have hj5 := isLogspaceComputableFn_weakenLast hj4
      have hi5 := isLogspaceComputableFn_weakenLast hi4
      have hb5 := ls_proj (k := 5) (Fin.last 4)
      have htNum5 := ls_add (ls_add hm5 (ls_mul (ls_mul hd5 hm5) hwInt5)) (ls_mul (ls_mul hm5 hd5) hwInt5)
      have htDen5 := ls_add htNum5 (ls_mul (ls_mul hm5 hm5) hwT5)
      have harc5 := ls_add htDen5 (ls_mul (ls_mul hm5 hm5) hwT5)
      exact isLogspaceComputableFn_congr
        (fun _ a => by dsimp only [finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; split_ifs <;> rfl)
        (ls_ifLt hb5 (ls_const 3)
          (ls_ifEq hb5 (ls_const 0) hj5
            (ls_ifEq hb5 (ls_const 1) (ls_add hm5 hi5)
              (ls_add (ls_add (ls_add (ls_add hm5 hm5) harc5) (ls_mul hi5 hm5)) hj5)))
          (ls_const 0))
    have hnotEdge := scPipeDirect_hasParamDirectGen _
      (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
      hisEdge (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
    exact scPipeDirect_hasParamDirectGen _ _
      (scCastOut_hasParamDirectGen (fun _ _ => by decide) _ (scShare_hasParamDirectGen _ _ hnotEdge heqSides))
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))
  dsimp only [finMainSC]
  have hsparseIn : HasParamDirectCircuitGen 3 (fun _ p =>
      (scPipeDirect (finGraphAndSptSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1)))
        (scWire (finGsOut (p 0) (finNZ (p 1)) (p 2)) 1 fun _ =>
          ⟨finGraphOut (p 0) (finNZ (p 1)) (p 2), by dsimp only [finGsOut]; omega⟩)).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ finGraphAndSptSC_gen_3 ?_
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hgsOut3 (ls_const 1) ?_
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [finGraphOut, clearDenomOut, finWT, finWInt]; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last 3)) (ls_const 1) (isLogspaceComputableFn_weakenLast hgb3) (ls_const 0))
  have hmainOk := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    (scCastOut_hasParamDirectGen (fun _ _ => by decide) _ (scShare_hasParamDirectGen _ _ hsparseIn hallEdges))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
  have hhasRootWire : HasParamDirectCircuitGen 3 (fun _ p =>
      (scPipeDirect (finGraphAndSptSC (p 0) (finNZ (p 1)) (p 2) (finNZ_ne_zero (p 1)))
        (scWire (finGsOut (p 0) (finNZ (p 1)) (p 2)) 1 fun _ =>
          ⟨finGraphOut (p 0) (finNZ (p 1)) (p 2) + 1, by dsimp only [finGsOut]; omega⟩)).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ finGraphAndSptSC_gen_3 ?_
    refine wirePermCircuit_hasParamDirectGen _ (fun _ _ => 1) _ hgsOut3 (ls_const 1) ?_
    exact isLogspaceComputableFn_congr
      (fun _ a => by dsimp only [finGraphOut, clearDenomOut, finWT, finWInt]; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last 3)) (ls_const 1)
        (ls_add (isLogspaceComputableFn_weakenLast hgb3) (ls_const 1)) (ls_const 0))
  have hnotHasRoot := scPipeDirect_hasParamDirectGen _
    (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    hhasRootWire (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
  exact scPipeDirect_hasParamDirectGen _ _
    (scCastOut_hasParamDirectGen (fun _ _ => by decide) _ (scShare_hasParamDirectGen _ _ hnotHasRoot hmainOk))
    (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))

private lemma finMainSC_congr_m {d m1 m2 B : ℕ} (h1 : m1 ≠ 0) (h2 : m2 ≠ 0) (hm : m1 = m2) :
    (finMainSC d m1 B h1).c = (finMainSC d m2 B h2).c := by
  subst hm; rfl

private lemma schemaTestFiniteIfIrreducibleCircuit_gen_3 :
    HasParamDirectCircuitGen 3 (fun N p => schemaTestFiniteIfIrreducibleCircuit N (p 0) (p 1) (p 2)) := by
  have hd3 : IsLogspaceComputableFn 3 (fun _ p => p 0) := ls_proj 0
  have hm3 : IsLogspaceComputableFn 3 (fun _ p => p 1) := ls_proj 1
  have hB3 : IsLogspaceComputableFn 3 (fun _ p => p 2) := ls_proj 2
  have hni3 : IsLogspaceComputableFn 3 (fun _ p => p 1 * p 0 * p 0 * (2 * p 2 + 1)) :=
    ls_mul (ls_mul (ls_mul hm3 hd3) hd3) (ls_add (ls_mul (ls_const 2) hB3) (ls_const 1))
  have hTrue : HasParamDirectCircuitGen 3 (fun _ p =>
      (scConst (p 1 * p 0 * p 0 * (2 * p 2 + 1)) 1 (fun _ => true)).c) :=
    scConst_hasParamDirectGen_const _ (fun _ _ => 1) true hni3 (ls_const 1)
  have hFalse : HasParamDirectCircuitGen 3 (fun _ p =>
      (scConst (p 1 * p 0 * p 0 * (2 * p 2 + 1)) 1 (fun _ => false)).c) :=
    scConst_hasParamDirectGen_const _ (fun _ _ => 1) false hni3 (ls_const 1)
  have hcondD1 : IsLogspaceComputableFn 3 (fun _ p => if p 0 = 1 then 0 else 1) :=
    ls_ifEq hd3 (ls_const 1) (ls_const 0) (ls_const 1)
  have hcomb := hasParamDirectCircuitGen_ite _ _ _ hcondD1 hTrue
    (hasParamDirectCircuitGen_ite _ _ _ hm3 hTrue
      (hasParamDirectCircuitGen_ite _ _ _ hB3 hFalse finMainSC_gen_3))
  refine hasParamDirectCircuitGen_congr (fun n p => ?_) hcomb
  dsimp only [schemaTestFiniteIfIrreducibleCircuit, schemaTestFiniteIfIrreducibleSC]
  by_cases hd1 : p 0 = 1
  · simp only [hd1, ↓reduceIte]
  · simp only [hd1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    by_cases hm0 : p 1 = 0
    · simp only [hm0, ↓reduceIte, ↓reduceDIte]
    · simp only [hm0, ↓reduceIte, ↓reduceDIte]
      by_cases hb0 : p 2 = 0
      · simp only [hb0, ↓reduceIte]
      · simp only [hb0, ↓reduceIte]
        exact finMainSC_congr_m (finNZ_ne_zero (p 1)) hm0 (finNZ_eq_self hm0)

private lemma schemaTestFiniteIfIrreducibleCircuit_size :
    ∃ pS : Polynomial ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestFiniteIfIrreducibleCircuit N d m B).size ≤ pS.eval N := by
  obtain ⟨pm, hpm⟩ := finMainSC_size
  refine ⟨(pm + Polynomial.C 1).comp (Polynomial.C 3 * Polynomial.X), fun N d m B hd hm hB hN => ?_⟩
  have hbounds := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 1)
  have hsum : d + m + B ≤ 3 * N := by omega
  have hle : pm.eval (d + m + B) + 1 ≤
      ((pm + Polynomial.C 1).comp (Polynomial.C 3 * Polynomial.X)).eval N := by
    have h1 := nat_poly_eval_mono (pm + Polynomial.C 1) hsum
    simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using h1
  dsimp only [schemaTestFiniteIfIrreducibleCircuit, schemaTestFiniteIfIrreducibleSC]
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceIte, scConst_size]; omega
  · have hm0 : m ≠ 0 := by omega
    have hb0 : B ≠ 0 := by omega
    simp only [hd1, hm0, hb0, ↓reduceIte, ↓reduceDIte]
    have := hpm d m B hm0; omega

private lemma schemaTestFiniteIfIrreducibleCircuit_depth :
    ∃ dS : ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestFiniteIfIrreducibleCircuit N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cm, hcm⟩ := finMainSC_depth
  refine ⟨25 * cm, fun N d m B hd hm hB hN => ?_⟩
  have hbounds := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 1)
  have hsum : d + m + B ≤ 3 * N := by omega
  have hlog : Nat.log 2 (d + m + B + 2) ≤ 5 * Nat.log 2 (N + 2) := by
    have h := log2_le_mul_log2 1 3 N (d + m + B) (by rw [pow_one]; omega)
    have hc : Nat.log 2 (3 + 2) = 2 := by decide
    rw [hc] at h; exact le_trans h (Nat.mul_le_mul_right _ (by decide))
  have hsq : (Nat.log 2 (d + m + B + 2)) ^ 2 ≤ 25 * (Nat.log 2 (N + 2)) ^ 2 := by
    have := Nat.mul_le_mul hlog hlog
    simpa [sq, mul_assoc, mul_left_comm, mul_comm] using this
  dsimp only [schemaTestFiniteIfIrreducibleCircuit, schemaTestFiniteIfIrreducibleSC]
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceIte, scConst_depth]; exact Nat.zero_le _
  · have hm0 : m ≠ 0 := by omega
    have hb0 : B ≠ 0 := by omega
    simp only [hd1, hm0, hb0, ↓reduceIte, ↓reduceDIte]
    calc (finMainSC d m B hm0).c.circuitDepth
        ≤ cm * (Nat.log 2 (d + m + B + 2)) ^ 2 := hcm d m B hm0
      _ ≤ cm * (25 * (Nat.log 2 (N + 2)) ^ 2) := Nat.mul_le_mul_left cm hsq
      _ = 25 * cm * (Nat.log 2 (N + 2)) ^ 2 := by ring


/-! ### Functional Correctness (Stages 1–3) -/

private lemma finSumFinEquiv_symm_of_lt {m : ℕ} (v : Fin (m + m)) (hv : v.1 < m) :
    finSumFinEquiv.symm v = Sum.inl ⟨v.1, hv⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext; simp [finSumFinEquiv]

private lemma finSumFinEquiv_symm_of_ge {m : ℕ} (v : Fin (m + m)) (hv : ¬ v.1 < m) :
    finSumFinEquiv.symm v = Sum.inr ⟨v.1 - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext; simp [finSumFinEquiv]; omega

private lemma finBipVerts_eq (m : ℕ) :
    ((List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr : List (Fin m ⊕ Fin m)) =
      (List.finRange (m + m)).map finSumFinEquiv.symm := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  simp only [List.getElem_map, List.getElem_finRange]
  by_cases hk : k < m
  · rw [List.getElem_append_left (by simp [hk])]
    simp only [List.getElem_map, List.getElem_finRange]
    exact (finSumFinEquiv_symm_of_lt ⟨k, by simp at hk2; exact hk2⟩ hk).symm
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    exact (finSumFinEquiv_symm_of_ge ⟨k, by simp at hk2; exact hk2⟩ hk).symm

private lemma list_prod_finRange {n : ℕ} (g : Fin n → ℚ) :
    ((List.finRange n).map g).prod = ∏ k : Fin n, g k := by
  have h : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by rw [Fin.univ_def]
  rw [Finset.prod_eq_multiset_prod, h, Multiset.map_coe, Multiset.prod_coe]

private lemma list_sum_finRange {n : ℕ} (g : Fin n → ℕ) :
    ((List.finRange n).map g).sum = ∑ k : Fin n, g k := by
  have h : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) := by rw [Fin.univ_def]
  rw [Finset.sum_eq_multiset_sum, h, Multiset.map_coe, Multiset.sum_coe]

private lemma length_filter_finRange_eq_sum {m : ℕ} (p : Fin m → Bool) :
    ((List.finRange m).filter p).length = ∑ k : Fin m, if p k then 1 else 0 := by
  have hlen : ∀ l : List (Fin m), (l.filter p).length = (l.map fun k => if p k then 1 else 0).sum := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; exact ih
      · simp only [↓reduceIte, List.length_cons]; omega
  rw [hlen, list_sum_finRange]

private lemma find?_finRange_eq_some_iff {m : ℕ} (p : Fin m → Bool) (t : Fin m) :
    (List.finRange m).find? p = some t ↔ p t = true ∧ ∀ j : Fin m, j.1 < t.1 → p j = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨ht, i, hi, hget, hprev⟩
    have hi_eq : i = t.1 := by
      have := congrArg Fin.val hget
      simpa [List.getElem_finRange] using this
    refine ⟨ht, fun j hj => ?_⟩
    have hlt : j.1 < i := by omega
    have hp := hprev j.1 hlt
    simpa [List.getElem_finRange] using hp
  · rintro ⟨ht, hprev⟩
    refine ⟨ht, t.1, by simp [t.2], by simp [List.getElem_finRange], fun j hj => ?_⟩
    have hj_lt : j < m := lt_trans hj t.2
    have := hprev ⟨j, hj_lt⟩ hj
    simpa [List.getElem_finRange] using this

private lemma bitsToNat_of_nat : ∀ (w n : ℕ), n < 2 ^ w →
    bitsToNat (fun b : Fin w => decide ((n / 2 ^ b.1) % 2 = 1)) = n
  | 0, n, hn => by simp only [pow_zero] at hn; simp [bitsToNat]; omega
  | w + 1, n, hn => by
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    have ih := bitsToNat_of_nat w (n / 2) (by rw [pow_succ] at hn; omega)
    have htail : (∑ i : Fin w, if decide ((n / 2 ^ (i.1 + 1)) % 2 = 1) = true then 2 ^ (i.1 + 1) else 0) =
        2 * bitsToNat (fun i : Fin w => decide ((n / 2 / 2 ^ i.1) % 2 = 1)) := by
      unfold bitsToNat; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : n / 2 ^ (i.1 + 1) = n / 2 / 2 ^ i.1 := by
        rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv, pow_succ']; split_ifs <;> ring
    simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, htail, ih]
    by_cases h : n % 2 = 1
    · simp only [h, decide_true, ↓reduceIte]; omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma bitsToNat_bit0 {w : ℕ} (hw : 0 < w) (v : Fin w → Bool) :
    bitsToNat v % 2 = if v ⟨0, hw⟩ then 1 else 0 := by
  cases w with
  | zero => omega
  | succ w' =>
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    have htail : 2 ∣ ∑ i : Fin w', if v i.succ = true then 2 ^ (i.1 + 1) else 0 := by
      refine Finset.dvd_sum fun i _ => ?_
      split_ifs
      · exact ⟨2 ^ i.1, by rw [pow_succ']⟩
      · exact dvd_zero 2
    obtain ⟨q, hq⟩ := htail
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, hq]
    have h0 : v 0 = v ⟨0, hw⟩ := rfl
    rw [h0]; cases v ⟨0, hw⟩ <;> simp

private lemma bitsToNat_zeroExtend {wIn wOut : ℕ} (hle : wIn ≤ wOut) (v : Fin wIn → Bool) :
    bitsToNat (fun o : Fin wOut => if h : o.1 < wIn then v ⟨o.1, h⟩ else false) = bitsToNat v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold bitsToNat
  rw [Fin.sum_univ_add]
  have hzero : (∑ i : Fin k, if (if h : (Fin.natAdd wIn i).1 < wIn then v ⟨_, h⟩ else false) = true then
      2 ^ (Fin.natAdd wIn i).1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Fin.val_natAdd]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun i _ => by simp [Fin.val_castAdd]

private lemma zeroExtend_absTwos_bitsToInt (wIn wOut : ℕ) (hwIn : 1 ≤ wIn) (hle : wIn + 1 ≤ wOut)
    (v : Fin wIn → Bool) :
    bitsToInt (fun o : Fin wOut =>
      if h : o.1 < wIn then
        (absTwosCircuit wIn).eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs wIn)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq h (absTwosCircuit_numOutputs wIn).symm⟩
      else false) = ((bitsToInt v).natAbs : ℤ) := by
  rw [bitsToInt_msb_false (by omega) _ (by simp [show ¬ (wOut - 1 < wIn) by omega])]
  have hze := bitsToNat_zeroExtend (wIn := wIn) (wOut := wOut) (by omega)
    (fun o : Fin wIn => (absTwosCircuit wIn).eval
      (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 (absTwosCircuit_numInputs wIn)⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq o.2 (absTwosCircuit_numOutputs wIn).symm⟩)
  rw [hze]
  exact congrArg (Nat.cast : ℕ → ℤ) (absTwosCircuit_eval wIn hwIn v)

private lemma bitsToInt_one_const_fin (w : ℕ) (hw : 2 ≤ w) :
    bitsToInt (fun b : Fin w => decide (b.1 = 0)) = 1 := by
  rw [bitsToInt_msb_false (by omega) _ (by simp [show w - 1 ≠ 0 by omega])]
  have h1 : bitsToNat (fun b : Fin w => decide (b.1 = 0)) = 1 := by
    cases w with
    | zero => omega
    | succ w' =>
      unfold bitsToNat; rw [Fin.sum_univ_succ]; simp
  rw [h1]; rfl

private lemma finGraphBaseSC_eval
    (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) (hm0 : m ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (finNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      have hk := k.2; dsimp only [finNi] at hk; omega)) :
    letI : NeZero d := ⟨by omega⟩
    let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    let Ddiag (i : Fin m) : ℤ :=
      if isIdMat (P i) then 1
      else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
    (∀ i : Fin m, 1 ≤ Q i) ∧
    (∀ i : Fin m, Ddiag i ≠ 0) ∧
    (∀ j : Fin m, scEval (finGraphBaseSC d m B hm0) x ⟨j.1, by dsimp only [finGraphOut]; omega⟩ = isColRepAll P j) ∧
    (∀ i : Fin m, scEval (finGraphBaseSC d m B hm0) x ⟨m + i.1, by dsimp only [finGraphOut]; omega⟩ = isRowRepAll P i) ∧
    (∀ i j : Fin m,
      (bitsToInt (fun b : Fin (finWT d B) =>
        scEval (finGraphBaseSC d m B hm0) x
          ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) : ℚ) =
        (Ddiag i : ℚ) * (Q j : ℚ) * contactArray P i j) ∧
    (∀ i j : Fin m,
      bitsToInt (fun b : Fin (finWT d B) =>
        scEval (finGraphBaseSC d m B hm0) x
          ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
        Ddiag i * Q j) ∧
    (∀ i j : Fin m,
      scEval (finGraphBaseSC d m B hm0) x
        ⟨m + m + finArcOff d m B + i.1 * m + j.1, by
          have hProd := mul_add_lt_mul_left i.2 j.2
          dsimp only [finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩ =
        contactArc P i j) := by
  let _ : NeZero d := ⟨by omega⟩
  have hcd := clearDenomStageCircuit_eval_full d m B hd hm hB P hvalid hbnd x hx
  rcases hcd with ⟨hQ_pos, hD_ne, hisId, _, _, hTnum, hTden, hArc⟩
  let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
  let Ddiag (i : Fin m) : ℤ :=
    if isIdMat (P i) then 1
    else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
  let inAll (k : Fin m) : Bool := !isIdMat (P k)
  let cdOut (o : Fin (clearDenomOut d m B)) : Bool :=
    scEval (scOf (clearDenomStageCircuit d m B) (clearDenomStageCircuit_numInputs d m B)
      (clearDenomStageCircuit_numOutputs d m B)) x o
  let TnumInt (i j : Fin m) : ℤ := bitsToInt (fun b : Fin (finWT d B) =>
    cdOut ⟨finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
      have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
      dsimp only [clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩)
  have hTnum_rat : ∀ i j : Fin m, (TnumInt i j : ℚ) = (Ddiag i : ℚ) * (Q j : ℚ) * contactArray P i j :=
    fun i j => hTnum i j
  have hD_rat : ∀ i : Fin m, (Ddiag i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hD_ne i)
  have hQ_rat : ∀ j : Fin m, (Q j : ℚ) ≠ 0 := fun j =>
    Int.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (hQ_pos j)))
  have hinAll_ev : ∀ k : Fin m, scEval (finInAllSC d m B) x k = inAll k := by
    intro k
    dsimp only [finInAllSC]
    rw [scEval_pipeDirect, scEval_pipeDirect, scEval_of, bitwiseNotCircuit_eval]
    simp only [scEval_wire]
    have h2 : scEval (clearDenomStageSC d m B) x ⟨k.1, by omega⟩ = isIdMat (P k) := hisId k
    exact congrArg (!·) h2
  have hrowProp_ev : ∀ i i' : Fin m,
      scEval (finRowPropSC d m B) x ⟨i.1 * m + i'.1, mul_add_lt_mul_left i.2 i'.2⟩ =
        rowPropInC (contactArray P) inAll i i' := by
    intro i i'
    apply Bool.eq_iff_iff.mpr
    dsimp only [finRowPropSC]
    rw [scEval_pipe]
    have hpe := propEquivCircuit_eval m (finWT d B) (by dsimp [finWT, finWInt]; omega) inAll TnumInt
      (fun b => scEval (finInPrepSC d m B) x
        (if hb : b.1 < m then ⟨b.1, by omega⟩ else ⟨m + finTNumOff d m B + (b.1 - m), by
          have := b.2; dsimp only [clearDenomOut, finTNumOff, finWT, finWInt] at this ⊢; omega⟩))
      (fun k => by
        dsimp only [finInPrepSC]
        rw [dif_pos k.2, scEval_share_left _ _ _ _ k.2]; exact hinAll_ev k)
      (fun r c => by
        dsimp only [TnumInt, finInPrepSC]; congr 1; funext b
        have hlt : ¬ m + (r.1 * m + c.1) * finWT d B + b.1 < m := by omega
        rw [dif_neg hlt, scEval_share_right _ _ _ _ (by dsimp only; omega)]
        dsimp only [cdOut]; congr 1; ext; dsimp only; omega)
      i i'
    refine hpe.trans ?_
    simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq]
    rw [and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun j1 j2 =>
      imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
    constructor
    · intro h
      have hq : ((TnumInt i j1 * TnumInt i' j2 : ℤ) : ℚ) = ((TnumInt i j2 * TnumInt i' j1 : ℤ) : ℚ) :=
        congrArg Int.cast h
      simp only [Int.cast_mul, hTnum_rat] at hq
      have hfac : (Ddiag i : ℚ) * (Ddiag i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hD_rat i) (hD_rat i')) (hQ_rat j1)) (hQ_rat j2)
      apply mul_left_cancel₀ hfac
      linarith
    · intro h
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_mul, hTnum_rat]
      calc (Ddiag i : ℚ) * (Q j1 : ℚ) * contactArray P i j1 * ((Ddiag i' : ℚ) * (Q j2 : ℚ) * contactArray P i' j2)
          = (Ddiag i : ℚ) * (Ddiag i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ) * (contactArray P i j1 * contactArray P i' j2) := by ring
        _ = (Ddiag i : ℚ) * (Ddiag i' : ℚ) * (Q j1 : ℚ) * (Q j2 : ℚ) * (contactArray P i j2 * contactArray P i' j1) := by rw [h]
        _ = (Ddiag i : ℚ) * (Q j2 : ℚ) * contactArray P i j2 * ((Ddiag i' : ℚ) * (Q j1 : ℚ) * contactArray P i' j1) := by ring
  have hcolProp_ev : ∀ j j' : Fin m,
      scEval (finColPropSC d m B hm0) x ⟨j.1 * m + j'.1, mul_add_lt_mul_left j.2 j'.2⟩ =
        colPropInC (contactArray P) inAll j j' := by
    intro j j'
    apply Bool.eq_iff_iff.mpr
    dsimp only [finColPropSC]
    rw [scEval_pipe]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hwT_pos : 0 < finWT d B := by dsimp [finWT, finWInt]; omega
    have hpe := propEquivCircuit_eval m (finWT d B) (by dsimp [finWT, finWInt]; omega) inAll
      (fun a b => TnumInt b a)
      (fun b => scEval (finInPrepSC d m B) x
        (if hb : b.1 < m then ⟨b.1, by omega⟩
        else
          let rest := b.1 - m
          let ij := rest / finWT d B
          let bit := rest % finWT d B
          let r := ij / m
          let c := ij % m
          have hij : ij < m * m := by
            have hlt : b.1 - m < m * m * finWT d B := by have := b.2; omega
            dsimp only [rest, ij]; exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm (m * m) (finWT d B)))
          have hr : r < m := div_lt_of_lt_mul_left hij
          have hc : c < m := Nat.mod_lt _ hm_pos
          have hbit : bit < finWT d B := Nat.mod_lt _ hwT_pos
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left hc hr) hbit
          ⟨m + finTNumOff d m B + (c * m + r) * finWT d B + bit,
            by dsimp only [clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩))
      (fun k => by
        dsimp only [finInPrepSC]
        rw [dif_pos k.2, scEval_share_left _ _ _ _ k.2]; exact hinAll_ev k)
      (fun r c => by
        dsimp only [TnumInt, finInPrepSC]; congr 1; funext b
        have hlt : ¬ m + (r.1 * m + c.1) * finWT d B + b.1 < m := by omega
        rw [dif_neg hlt, scEval_share_right _ _ _ _ (by dsimp only; omega)]
        have hrest : m + (r.1 * m + c.1) * finWT d B + b.1 - m = (r.1 * m + c.1) * finWT d B + b.1 := by omega
        have hij : ((r.1 * m + c.1) * finWT d B + b.1) / finWT d B = r.1 * m + c.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwT_pos, Nat.div_eq_of_lt b.2, zero_add]
        have hbit : ((r.1 * m + c.1) * finWT d B + b.1) % finWT d B = b.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
        have hdiv : (r.1 * m + c.1) / m = r.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt c.2, zero_add]
        have hmod : (r.1 * m + c.1) % m = c.1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2]
        dsimp only [cdOut]; congr 1; ext; dsimp only; rw [hrest, hij, hbit, hdiv, hmod]; omega)
      j j'
    refine hpe.trans ?_
    simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq]
    rw [and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun i1 i2 =>
      imp_congr Iff.rfl (imp_congr Iff.rfl ?_)))
    constructor
    · intro h
      have hq : ((TnumInt i1 j * TnumInt i2 j' : ℤ) : ℚ) = ((TnumInt i2 j * TnumInt i1 j' : ℤ) : ℚ) :=
        congrArg Int.cast h
      simp only [Int.cast_mul, hTnum_rat] at hq
      have hfac : (Ddiag i1 : ℚ) * (Ddiag i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (hD_rat i1) (hD_rat i2)) (hQ_rat j)) (hQ_rat j')
      apply mul_left_cancel₀ hfac
      linarith
    · intro h
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_mul, hTnum_rat]
      calc (Ddiag i1 : ℚ) * (Q j : ℚ) * contactArray P i1 j * ((Ddiag i2 : ℚ) * (Q j' : ℚ) * contactArray P i2 j')
          = (Ddiag i1 : ℚ) * (Ddiag i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ) * (contactArray P i1 j * contactArray P i2 j') := by ring
        _ = (Ddiag i1 : ℚ) * (Ddiag i2 : ℚ) * (Q j : ℚ) * (Q j' : ℚ) * (contactArray P i2 j * contactArray P i1 j') := by rw [h]
        _ = (Ddiag i2 : ℚ) * (Q j : ℚ) * contactArray P i2 j * ((Ddiag i1 : ℚ) * (Q j' : ℚ) * contactArray P i1 j') := by ring
  have hisRow_ev : ∀ i : Fin m, scEval (finIsRowRepSC d m B) x i = isRowRepAll P i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    dsimp only [finIsRowRepSC]
    rw [scEval_castOut, scEval_array_one]
    dsimp only [finIsRowRepCellSC]
    rw [scEval_pipe, scEval_and1, Bool.and_eq_true]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [scEval_share_left _ _ _ _ (by dsimp only; exact i.2),
      scEval_share_right _ _ _ _ (by dsimp only; omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [hinAll_ev i, scEval_pipeDirect, scEval_of, priorityFirstCircuit_eval]
    simp only [scEval_pipeDirect, scEval_wire, hrowProp_ev]
    simp only [isRowRepAll, isRowRep, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [rowRepInC]
    refine and_congr_right fun hin => ?_
    constructor
    · rintro ⟨hself, hmin⟩
      rw [(find?_finRange_eq_some_iff _ i).mpr ⟨hself, hmin⟩]; rfl
    · intro hget
      cases hfind : (List.finRange m).find? (fun i' => rowPropInC (contactArray P) inAll i i') with
      | none =>
        exfalso
        have hself : rowPropInC (contactArray P) inAll i i = true := by
          simp only [rowPropInC, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hin, hin⟩, fun j1 j2 _ _ => by ring⟩
        exact absurd (List.find?_eq_none.mp hfind i (List.mem_finRange i)) (by simp [hself])
      | some t =>
        rw [hfind] at hget; dsimp only [Option.getD] at hget; subst t
        exact (find?_finRange_eq_some_iff _ i).mp hfind
  have hisCol_ev : ∀ j : Fin m, scEval (finIsColRepSC d m B hm0) x j = isColRepAll P j := by
    intro j
    apply Bool.eq_iff_iff.mpr
    dsimp only [finIsColRepSC]
    rw [scEval_castOut, scEval_array_one]
    dsimp only [finIsColRepCellSC]
    rw [scEval_pipe, scEval_and1, Bool.and_eq_true]
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
    rw [scEval_share_left _ _ _ _ (by dsimp only; exact j.2),
      scEval_share_right _ _ _ _ (by dsimp only; omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [hinAll_ev j, scEval_pipeDirect, scEval_of, priorityFirstCircuit_eval]
    simp only [scEval_pipeDirect, scEval_wire, hcolProp_ev]
    simp only [isColRepAll, isColRep, Bool.and_eq_true, decide_eq_true_eq]
    dsimp only [colRepInC]
    refine and_congr_right fun hin => ?_
    constructor
    · rintro ⟨hself, hmin⟩
      rw [(find?_finRange_eq_some_iff _ j).mpr ⟨hself, hmin⟩]; rfl
    · intro hget
      cases hfind : (List.finRange m).find? (fun j' => colPropInC (contactArray P) inAll j j') with
      | none =>
        exfalso
        have hself : colPropInC (contactArray P) inAll j j = true := by
          simp only [colPropInC, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hin, hin⟩, fun i1 i2 _ _ => by ring⟩
        exact absurd (List.find?_eq_none.mp hfind j (List.mem_finRange j)) (by simp [hself])
      | some t =>
        rw [hfind] at hget; dsimp only [Option.getD] at hget; subst t
        exact (find?_finRange_eq_some_iff _ j).mp hfind
  refine ⟨hQ_pos, hD_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [finGraphBaseSC]
    rw [scEval_castOut, scEval_share_left _ _ _ _ j.2]; exact hisCol_ev j
  · intro i
    dsimp only [finGraphBaseSC]
    rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega)]
    rw [scEval_share_left _ _ _ _ (by dsimp only; omega)]
    simpa only [Nat.add_sub_cancel_left] using hisRow_ev i
  · intro i j
    have hEq : (fun b : Fin (finWT d B) =>
        scEval (finGraphBaseSC d m B hm0) x
          ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
        (fun b : Fin (finWT d B) =>
          cdOut ⟨finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) := by
      funext b
      dsimp only [finGraphBaseSC]
      rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
        scEval_share_right _ _ _ _ (by dsimp only; omega)]
      dsimp only [cdOut]; congr 1; ext; dsimp only; omega
    rw [hEq]; exact hTnum i j
  · intro i j
    have hEq : (fun b : Fin (finWT d B) =>
        scEval (finGraphBaseSC d m B hm0) x
          ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
        (fun b : Fin (finWT d B) =>
          cdOut ⟨finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) := by
      funext b
      dsimp only [finGraphBaseSC]
      rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
        scEval_share_right _ _ _ _ (by dsimp only; omega)]
      dsimp only [cdOut]; congr 1; ext; dsimp only; omega
    rw [hEq]; exact hTden i j
  · intro i j
    dsimp only [finGraphBaseSC]
    rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
      scEval_share_right _ _ _ _ (by dsimp only; omega)]
    rw [← hArc i j]; dsimp only [scEval, scOf]
    exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _
      (by dsimp only [finArcOff, finTDenOff, finTNumOff, finWT, finWInt]; omega)

private lemma finGraphAndSptSC_eval
    (d m B : ℕ) (hd2 : 2 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) (hm0 : m ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (hirr : IsIrreducibleAct (ratGenSet P))
    (x : Fin (finNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B (by omega) hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      have hk := k.2; dsimp only [finNi] at hk; omega)) :
    letI : NeZero d := ⟨by omega⟩
    let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
    let Ddiag (i : Fin m) : ℤ :=
      if isIdMat (P i) then 1
      else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
    let isValid (v : Fin m ⊕ Fin m) : Prop :=
      (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
      (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
    let offBipRoot := finGraphOut d m B + 2
    let offSpt := finGraphOut d m B + 2 + (m + m)
    let wBip := sptW (m + m)
    ∃ root : Fin m ⊕ Fin m,
      bipRoot? P = some root ∧
      (∀ i : Fin m, 1 ≤ Q i) ∧
      (∀ i : Fin m, Ddiag i ≠ 0) ∧
      (∀ j : Fin m, scEval (finGraphAndSptSC d m B hm0) x ⟨j.1, by dsimp only [finGsOut, finGraphOut]; omega⟩ = isColRepAll P j) ∧
      (∀ i : Fin m, scEval (finGraphAndSptSC d m B hm0) x ⟨m + i.1, by dsimp only [finGsOut, finGraphOut]; omega⟩ = isRowRepAll P i) ∧
      (∀ i j : Fin m,
        (bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) : ℚ) =
          (Ddiag i : ℚ) * (Q j : ℚ) * contactArray P i j) ∧
      (∀ i j : Fin m,
        bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
          Ddiag i * Q j) ∧
      (∀ i j : Fin m,
        scEval (finGraphAndSptSC d m B hm0) x
          ⟨m + m + finArcOff d m B + i.1 * m + j.1, by
            have hProd := mul_add_lt_mul_left i.2 j.2
            dsimp only [finGsOut, finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩ =
          contactArc P i j) ∧
      scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B, by dsimp only [finGsOut]; omega⟩ = isSparseSideAll P ∧
      scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 1, by dsimp only [finGsOut]; omega⟩ = true ∧
      (∀ v : Fin (m + m),
        scEval (finGraphAndSptSC d m B hm0) x ⟨offBipRoot + v.1, by dsimp only [finGsOut, offBipRoot]; omega⟩ =
          decide (v = finSumFinEquiv root)) ∧
      (∀ v : Fin (m + m), isValid (finSumFinEquiv.symm v) →
        bitsToNat (fun b : Fin wBip =>
          scEval (finGraphAndSptSC d m B hm0) x ⟨offSpt + v.1 * wBip + b.1, by
            have hProd := mul_add_lt_mul_left v.2 b.2
            dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩) =
          bipDist P root (finSumFinEquiv.symm v) ∧
        treeScaleDen P root (finSumFinEquiv.symm v) ≠ 0 ∧
        (v ≠ finSumFinEquiv root →
          bipAdj P (bipParent P root (finSumFinEquiv.symm v)) (finSumFinEquiv.symm v) = true ∧
          edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm v)) (finSumFinEquiv.symm v) ≠ 0 ∧
          bitsToNat (fun b : Fin wBip =>
            scEval (finGraphAndSptSC d m B hm0) x ⟨offSpt + (m + m) * wBip + v.1 * wBip + b.1, by
              have hProd := mul_add_lt_mul_left v.2 b.2
              dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩) =
            (finSumFinEquiv (bipParent P root (finSumFinEquiv.symm v))).1) ∧
        (∀ c : Fin (m + m),
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨offSpt + (m + m) * wBip + (m + m) * wBip + c.1 * (m + m) + v.1, by
              have hProd := mul_add_lt_mul_left c.2 v.2
              dsimp only [finGsOut, sparseSptOut, offSpt, wBip] at hProd ⊢; omega⟩ =
            bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) ∧
          (bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true →
            isValid (finSumFinEquiv.symm c)))) := by
  let _ : NeZero d := ⟨by omega⟩
  have hgb := finGraphBaseSC_eval d m B (by omega) hm hB hm0 P hvalid hbnd x hx
  rcases hgb with ⟨hQ_pos, hD_ne, hcol_gb, hrow_gb, hTnum_gb, hTden_gb, hArc_gb⟩
  obtain ⟨root, hroot, hbipProps⟩ := bipDist_and_treeReach_props hvalid hirr hd2
  let isValid (v : Fin m ⊕ Fin m) : Prop :=
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hcol_nonid : ∀ j : Fin m, isColRepAll P j = true → isIdMat (P j) = false := by
    intro j hj
    simp only [isColRepAll, isColRep, Bool.and_eq_true, Bool.not_eq_true'] at hj
    exact hj.1
  have hrow_nonid : ∀ i : Fin m, isRowRepAll P i = true → isIdMat (P i) = false := by
    intro i hi
    simp only [isRowRepAll, isRowRep, Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact hi.1
  have hfit_m : m < 2 ^ finWCnt m := by
    have h1 : 2 * m + 2 < 2 ^ (Nat.log 2 (2 * m + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * m + 2)
    have h2 : 2 ^ (Nat.log 2 (2 * m + 2) + 1) ≤ 2 ^ finWCnt m :=
      Nat.pow_le_pow_right (by decide) (by dsimp [finWCnt]; omega)
    omega
  have hfit_3 : 3 < 2 ^ finWCnt m := by
    have h1 : 2 ^ 2 ≤ 2 ^ finWCnt m := Nat.pow_le_pow_right (by decide) (by dsimp [finWCnt]; omega)
    omega
  have hkerDegOk_ev : scEval (finKerDegOkSC d m B hm0) x ⟨0, by decide⟩ =
      decide (∀ j : Fin m, isColRepAll P j = true → kerDegInC (contactArray P) (fun k => !isIdMat (P k)) j ≤ 2) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [finKerDegOkSC]
    rw [scEval_pipeDirect, scEval_treeAnd]
    simp only [decide_eq_true_eq]
    refine forall_congr' fun j => ?_
    rw [scEval_castOut, scEval_array_one]
    dsimp only [finKerDegCellSC]
    rw [scEval_pipeDirect, scEval_or1, Bool.or_eq_true, scEval_castOut, scEval_castOut]
    rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
    simp only [Nat.sub_self, scEval_pipeDirect, scEval_not1, scEval_wire]
    rw [scEval_of]
    have hcolJ : scEval (finIsColRepSC d m B hm0) x j = isColRepAll P j := by
      have h := hcol_gb j; dsimp only [finGraphBaseSC] at h
      rw [scEval_castOut, scEval_share_left _ _ _ _ j.2] at h; exact h
    rw [hcolJ, Bool.not_eq_true', ltNatCircuit_eval]
    have h3 : ∀ sc : SC (finNi d m B) (finWCnt m), bitsToNat (fun b : Fin (finWCnt m) =>
        scEval (scCastOut (two_mul (finWCnt m)).symm
          (scShare sc (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
          x ⟨finWCnt m + b.1, by omega⟩) = 3 := fun sc => by
      have hfn : (fun b : Fin (finWCnt m) =>
          scEval (scCastOut (two_mul (finWCnt m)).symm
            (scShare sc (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
            x ⟨finWCnt m + b.1, by omega⟩) = (fun b : Fin (finWCnt m) => decide ((3 / 2 ^ b.1) % 2 = 1)) := by
        funext b
        rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega), scEval_const]
        simp only [Nat.add_sub_cancel_left]
      rw [hfn]; exact bitsToNat_of_nat (finWCnt m) 3 hfit_3
    have hdeg : bitsToNat (fun b : Fin (finWCnt m) =>
        scEval (scCastOut (two_mul (finWCnt m)).symm
          (scShare (scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finKerDegHitSC d m B hm0 j)))
              (scOf (popcountCircuit m (finWCnt m)) (popcountCircuit_numInputs m (finWCnt m))
                (popcountCircuit_numOutputs m (finWCnt m))))
            (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
          x ⟨b.1, by omega⟩) =
        ∑ i : Fin m, if isRowRepAll P i && contactArc P i j then 1 else 0 := by
      have hfn : (fun b : Fin (finWCnt m) =>
          scEval (scCastOut (two_mul (finWCnt m)).symm
            (scShare (scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finKerDegHitSC d m B hm0 j)))
                (scOf (popcountCircuit m (finWCnt m)) (popcountCircuit_numInputs m (finWCnt m))
                  (popcountCircuit_numOutputs m (finWCnt m))))
              (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
            x ⟨b.1, by omega⟩) =
          (fun b : Fin (finWCnt m) => (popcountCircuit m (finWCnt m)).eval
            (fun i => (isRowRepAll P ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs m (finWCnt m))⟩ &&
              contactArc P ⟨i.1, Nat.lt_of_lt_of_eq i.2 (popcountCircuit_numInputs m (finWCnt m))⟩ j))
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs m (finWCnt m)).symm⟩) := by
        funext b
        rw [scEval_castOut, scEval_share_left _ _ _ _ b.2, scEval_pipeDirect, scEval_of]
        refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
        have hk_lt : k < m := Nat.lt_of_lt_of_eq hk1 (popcountCircuit_numInputs m (finWCnt m))
        rw [scEval_castOut, scEval_array_one]
        dsimp only [finKerDegHitSC]
        rw [scEval_pipe, scEval_and1]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, hrow_gb ⟨k, hk_lt⟩, hArc_gb ⟨k, hk_lt⟩ j]
      rw [hfn]
      exact popcountCircuit_eval m (finWCnt m) (fun i => isRowRepAll P i && contactArc P i j) hfit_m
    rw [h3, hdeg, decide_eq_true_eq]
    by_cases hj : isColRepAll P j = true
    · simp only [hj, Bool.true_eq_false, false_or, true_imp_iff]
      have hj_nz : isIdMat (P j) = false := hcol_nonid j hj
      have hsum_eq : (∑ i : Fin m, if isRowRepAll P i && contactArc P i j then 1 else 0) =
          kerDegInC (contactArray P) (fun k => !isIdMat (P k)) j := by
        dsimp only [kerDegInC]; rw [length_filter_finRange_eq_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : isRowRepAll P i = true
        · have hi_nz : isIdMat (P i) = false := hrow_nonid i hi
          simp [isRowRepAll, contactArc, hi_nz, hj_nz]
        · have hif : isRowRepAll P i = false := Bool.eq_false_iff.mpr hi
          dsimp only [isRowRepAll] at hif
          simp [isRowRepAll, hif]
      rw [hsum_eq]; omega
    · have hjf : isColRepAll P j = false := Bool.eq_false_iff.mpr hj
      simp [hjf]
  have himgDegOk_ev : scEval (finImgDegOkSC d m B hm0) x ⟨0, by decide⟩ =
      decide (∀ i : Fin m, isRowRepAll P i = true → imgDegInC (contactArray P) (fun k => !isIdMat (P k)) i ≤ 2) := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [finImgDegOkSC]
    rw [scEval_pipeDirect, scEval_treeAnd]
    simp only [decide_eq_true_eq]
    refine forall_congr' fun i => ?_
    rw [scEval_castOut, scEval_array_one]
    dsimp only [finImgDegCellSC]
    rw [scEval_pipeDirect, scEval_or1, Bool.or_eq_true, scEval_castOut, scEval_castOut]
    rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
    simp only [Nat.sub_self, scEval_pipeDirect, scEval_not1, scEval_wire]
    rw [scEval_of]
    have hrowI : scEval (finIsRowRepSC d m B) x i = isRowRepAll P i := by
      have h := hrow_gb i; dsimp only [finGraphBaseSC] at h
      rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
        scEval_share_left _ _ _ _ (by dsimp only; omega)] at h
      simpa only [Nat.add_sub_cancel_left] using h
    rw [hrowI, Bool.not_eq_true', ltNatCircuit_eval]
    have h3 : ∀ sc : SC (finNi d m B) (finWCnt m), bitsToNat (fun b : Fin (finWCnt m) =>
        scEval (scCastOut (two_mul (finWCnt m)).symm
          (scShare sc (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
          x ⟨finWCnt m + b.1, by omega⟩) = 3 := fun sc => by
      have hfn : (fun b : Fin (finWCnt m) =>
          scEval (scCastOut (two_mul (finWCnt m)).symm
            (scShare sc (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
            x ⟨finWCnt m + b.1, by omega⟩) = (fun b : Fin (finWCnt m) => decide ((3 / 2 ^ b.1) % 2 = 1)) := by
        funext b
        rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega), scEval_const]
        simp only [Nat.add_sub_cancel_left]
      rw [hfn]; exact bitsToNat_of_nat (finWCnt m) 3 hfit_3
    have hdeg : bitsToNat (fun b : Fin (finWCnt m) =>
        scEval (scCastOut (two_mul (finWCnt m)).symm
          (scShare (scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finImgDegHitSC d m B hm0 i)))
              (scOf (popcountCircuit m (finWCnt m)) (popcountCircuit_numInputs m (finWCnt m))
                (popcountCircuit_numOutputs m (finWCnt m))))
            (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
          x ⟨b.1, by omega⟩) =
        ∑ j : Fin m, if isColRepAll P j && contactArc P i j then 1 else 0 := by
      have hfn : (fun b : Fin (finWCnt m) =>
          scEval (scCastOut (two_mul (finWCnt m)).symm
            (scShare (scPipeDirect (scCastOut (mul_one m) (scArray (finNi d m B) 1 m (finImgDegHitSC d m B hm0 i)))
                (scOf (popcountCircuit m (finWCnt m)) (popcountCircuit_numInputs m (finWCnt m))
                  (popcountCircuit_numOutputs m (finWCnt m))))
              (scConst (finNi d m B) (finWCnt m) fun b => decide ((3 / 2 ^ b.1) % 2 = 1))))
            x ⟨b.1, by omega⟩) =
          (fun b : Fin (finWCnt m) => (popcountCircuit m (finWCnt m)).eval
            (fun j => (isColRepAll P ⟨j.1, Nat.lt_of_lt_of_eq j.2 (popcountCircuit_numInputs m (finWCnt m))⟩ &&
              contactArc P i ⟨j.1, Nat.lt_of_lt_of_eq j.2 (popcountCircuit_numInputs m (finWCnt m))⟩))
            ⟨b.1, Nat.lt_of_lt_of_eq b.2 (popcountCircuit_numOutputs m (finWCnt m)).symm⟩) := by
        funext b
        rw [scEval_castOut, scEval_share_left _ _ _ _ b.2, scEval_pipeDirect, scEval_of]
        refine boolCircuit_eval_congr rfl _ _ (fun k hk1 hk2 => ?_) _ _ rfl
        have hk_lt : k < m := Nat.lt_of_lt_of_eq hk1 (popcountCircuit_numInputs m (finWCnt m))
        rw [scEval_castOut, scEval_array_one]
        dsimp only [finImgDegHitSC]
        rw [scEval_pipe, scEval_and1]
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, hcol_gb ⟨k, hk_lt⟩, hArc_gb i ⟨k, hk_lt⟩]
      rw [hfn]
      exact popcountCircuit_eval m (finWCnt m) (fun j => isColRepAll P j && contactArc P i j) hfit_m
    rw [h3, hdeg, decide_eq_true_eq]
    by_cases hi : isRowRepAll P i = true
    · simp only [hi, Bool.true_eq_false, false_or, true_imp_iff]
      have hi_nz : isIdMat (P i) = false := hrow_nonid i hi
      have hsum_eq : (∑ j : Fin m, if isColRepAll P j && contactArc P i j then 1 else 0) =
          imgDegInC (contactArray P) (fun k => !isIdMat (P k)) i := by
        dsimp only [imgDegInC]; rw [length_filter_finRange_eq_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : isColRepAll P j = true
        · have hj_nz : isIdMat (P j) = false := hcol_nonid j hj
          simp [isColRepAll, contactArc, hi_nz, hj_nz]
        · have hjf : isColRepAll P j = false := Bool.eq_false_iff.mpr hj
          dsimp only [isColRepAll] at hjf
          simp [isColRepAll, hjf]
      rw [hsum_eq]; omega
    · have hif : isRowRepAll P i = false := Bool.eq_false_iff.mpr hi
      simp [hif]
  have hsparse_ev : scEval (finSparseOkSC d m B hm0) x ⟨0, by decide⟩ = isSparseSideAll P := by
    dsimp only [finSparseOkSC, isSparseSideAll]
    rw [scEval_pipeDirect, scEval_or1, scEval_castOut, scEval_castOut]
    rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
    simp only [Nat.sub_self, hkerDegOk_ev, himgDegOk_ev]
  -- Root evaluation
  have hroot_ex : ∃ j₀ : Fin m, root = Sum.inl j₀ ∧ (List.finRange m).find? (fun j => isColRepAll P j) = some j₀ := by
    dsimp only [bipRoot?] at hroot
    cases hfind : (List.finRange m).find? (fun j => isColRepAll P j) with
    | none => simp [hfind] at hroot
    | some j₀ =>
      simp only [hfind, Option.map_some, Option.some.injEq] at hroot
      exact ⟨j₀, hroot.symm, rfl⟩
  obtain ⟨j₀, hroot_eq, hj₀_find⟩ := hroot_ex
  obtain ⟨hj₀_col, hj₀_min⟩ := (find?_finRange_eq_some_iff _ j₀).mp hj₀_find
  have hrootL_ev : ∀ j : Fin m, scEval (finBipRootLSC d m B hm0) x j = decide (j = j₀) := by
    intro j
    apply Bool.eq_iff_iff.mpr
    dsimp only [finBipRootLSC]
    rw [scEval_pipeDirect, scEval_of, priorityFirstCircuit_eval]
    have hcol : ∀ k : Fin m, scEval (finIsColRepSC d m B hm0) x k = isColRepAll P k := fun k => by
      have h := hcol_gb k; dsimp only [finGraphBaseSC] at h
      rw [scEval_castOut, scEval_share_left _ _ _ _ k.2] at h; exact h
    simp only [hcol, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, hprev⟩
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Bool.false_ne_true ((hj₀_min j hlt).symm.trans hj)
      · exact Bool.false_ne_true ((hprev j₀ hgt).symm.trans hj₀_col)
    · rintro rfl; exact ⟨hj₀_col, hj₀_min⟩
  have hhasRoot_ev : scEval (finHasRootSC d m B hm0) x ⟨0, by decide⟩ = true := by
    dsimp only [finHasRootSC]
    rw [scEval_pipeDirect, scEval_treeOr]
    exact ⟨j₀, by rw [hrootL_ev]; simp⟩
  have hbipRoot_ev : ∀ v : Fin (m + m), scEval (finBipRootSC d m B hm0) x v = decide (v = finSumFinEquiv root) := by
    intro v
    dsimp only [finBipRootSC]
    by_cases hv : v.1 < m
    · rw [scEval_share_left _ _ _ _ hv, hrootL_ev ⟨v.1, hv⟩]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hroot_eq, finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Fin.ext_iff, Fin.val_castAdd]
    · rw [scEval_share_right _ _ _ _ hv, scEval_const]
      symm; rw [decide_eq_false_iff_not]
      intro h; have := congrArg Fin.val h
      simp only [hroot_eq, finSumFinEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Fin.val_castAdd] at this; omega
  -- Bipartite adjacency evaluation
  let adj : Fin (m + m) → Fin (m + m) → Bool := fun a b =>
    bipAdj P (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
  have hbipAdj_ev : ∀ a b : Fin (m + m),
      scEval (finBipAdjSC d m B hm0) x ⟨a.1 * (m + m) + b.1, mul_add_lt_mul_left a.2 b.2⟩ = adj a b := by
    intro a b
    dsimp only [finBipAdjSC]
    rw [scEval_castOut, scEval_array_one]
    have hdiv : (a.1 * (m + m) + b.1) / (m + m) = a.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m + m), Nat.div_eq_of_lt b.2, zero_add]
    have hmod : (a.1 * (m + m) + b.1) % (m + m) = b.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
    dsimp only [finBipAdjCellSC, adj]
    simp only [hdiv, hmod]
    have hedge : ∀ (jj ii : Fin m),
        scEval (finBipAdjEdgeSC d m B hm0 jj ii) x ⟨0, by decide⟩ =
          (isColRepAll P jj && isRowRepAll P ii && decide (contactArray P ii jj ≠ 0)) := fun jj ii => by
      apply Bool.eq_iff_iff.mpr
      dsimp only [finBipAdjEdgeSC]
      rw [scEval_pipe, scEval_treeAnd]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩; have h2 := h ⟨2, by decide⟩
        simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at h0 h1 h2
        rw [hcol_gb jj] at h0; rw [hrow_gb ii] at h1; rw [hArc_gb ii jj] at h2
        simp only [contactArc, Bool.and_eq_true, decide_eq_true_eq] at h2
        exact ⟨⟨h0, h1⟩, h2.2⟩
      · rintro ⟨⟨h0, h1⟩, h2⟩ k
        have h0_nz := hcol_nonid jj h0
        have h1_nz := hrow_nonid ii h1
        fin_cases k
        · simp only [↓reduceIte, hcol_gb jj, h0]
        · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hrow_gb ii, h1]
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
            ↓reduceIte, hArc_gb ii jj, contactArc, h0_nz, h1_nz, Bool.not_false, Bool.true_and, decide_eq_true h2]
    by_cases ha : a.1 < m
    · rw [finSumFinEquiv_symm_of_lt a ha]
      by_cases hb : b.1 < m
      · rw [finSumFinEquiv_symm_of_lt b hb, dif_pos ha, dif_pos hb, scEval_const]; rfl
      · rw [finSumFinEquiv_symm_of_ge b hb, dif_pos ha, dif_neg hb]; exact hedge ⟨a.1, ha⟩ ⟨b.1 - m, by omega⟩
    · rw [finSumFinEquiv_symm_of_ge a ha]
      by_cases hb : b.1 < m
      · rw [finSumFinEquiv_symm_of_lt b hb, dif_neg ha, dif_pos hb]; exact hedge ⟨b.1, hb⟩ ⟨a.1 - m, by omega⟩
      · rw [finSumFinEquiv_symm_of_ge b hb, dif_neg ha, dif_neg hb, scEval_const]; rfl
  -- SPT evaluation
  let r₀ : Fin (m + m) := finSumFinEquiv root
  let sptIn : Fin ((m + m) * (m + m) + (m + m)) → Bool := fun k =>
    scEval (scShare (finBipAdjSC d m B hm0) (finBipRootSC d m B hm0)) x k
  have hspt_hadj : ∀ a b : Fin (m + m),
      sptIn ⟨a.1 * (m + m) + b.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left a.2 b.2) (Nat.le_add_right _ (m + m))⟩ = adj a b := by
    intro a b
    dsimp only [sptIn]
    rw [scEval_share_left _ _ _ _ (mul_add_lt_mul_left a.2 b.2)]
    exact hbipAdj_ev a b
  have hspt_hroot : ∀ r : Fin (m + m), sptIn ⟨(m + m) * (m + m) + r.1, by omega⟩ = decide (r = r₀) := by
    intro r
    dsimp only [sptIn]
    rw [scEval_share_right _ _ _ _ (by dsimp only; omega)]
    simpa only [Nat.add_sub_cancel_left] using hbipRoot_ev r
  have hspt_core := shortestPathTreeCircuit_correct_and_uniform.1 (m + m) adj r₀ sptIn hspt_hadj hspt_hroot
  have hadj_valid : ∀ a b : Fin (m + m), adj a b = true → isValid (finSumFinEquiv.symm a) := by
    intro a b hab
    dsimp only [adj] at hab
    cases ha : finSumFinEquiv.symm a with
    | inl j =>
      cases hb : finSumFinEquiv.symm b with
      | inl _ => simp [ha, hb, bipAdj] at hab
      | inr i =>
        simp only [ha, hb, bipAdj, Bool.and_eq_true] at hab
        exact Or.inl ⟨j, rfl, hab.1.1⟩
    | inr i =>
      cases hb : finSumFinEquiv.symm b with
      | inl j =>
        simp only [ha, hb, bipAdj, Bool.and_eq_true] at hab
        exact Or.inr ⟨i, rfl, hab.1.2⟩
      | inr _ => simp [ha, hb, bipAdj] at hab
  let treeAdjAlg (a b : Fin (m + m)) : Bool :=
    decide (finSumFinEquiv.symm b ≠ root) &&
    decide (bipParent P root (finSumFinEquiv.symm b) = finSumFinEquiv.symm a)
  have htreeAlg_step : ∀ a b : Fin (m + m), isValid (finSumFinEquiv.symm b) → treeAdjAlg a b = true →
      adj a b = true ∧ isValid (finSumFinEquiv.symm a) := by
    intro a b hvb hab
    simp only [treeAdjAlg, Bool.and_eq_true, decide_eq_true_eq] at hab
    have hprop := (hbipProps (finSumFinEquiv.symm b) hvb).2.2 hab.1
    have hadj_ab : adj a b = true := by
      dsimp only [adj]; rw [← hab.2]; exact hprop.1
    exact ⟨hadj_ab, hadj_valid a b hadj_ab⟩
  have htreeAlg_to_adj : ∀ a b : Fin (m + m), DiReach (fun u v => treeAdjAlg u v = true) a b →
      isValid (finSumFinEquiv.symm b) →
      isValid (finSumFinEquiv.symm a) ∧ DiReach (fun u v => adj u v = true) a b := by
    intro a b hreach
    induction hreach with
    | refl => intro hv; exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail p q _ hpq ih =>
      intro hvq
      obtain ⟨hadj_pq, hvp⟩ := htreeAlg_step p q hvq hpq
      obtain ⟨hva, hreach_ap⟩ := ih hvp
      exact ⟨hva, Relation.ReflTransGen.tail hreach_ap hadj_pq⟩
  have hvalid_reach : ∀ v : Fin (m + m), isValid (finSumFinEquiv.symm v) →
      DiReach (fun a b => adj a b = true) r₀ v := by
    intro v hv
    have htr : bipTreeReach P root root (finSumFinEquiv.symm v) = true := (hbipProps _ hv).1
    have htr' : boolMatPow (fun a b => decide (a = b) || treeAdjAlg a b) (m + m) r₀ v = true := by
      simpa only [bipTreeReach, treeAdjAlg, r₀, Equiv.apply_symm_apply] using htr
    have hdi := (boolMatPow_reach_iff_diReach treeAdjAlg r₀ v).mp htr'
    exact (htreeAlg_to_adj r₀ v hdi hv).2
  let sptOutEval : Fin (sparseSptOut (m + m)) → Bool := fun k => scEval (finSptSC d m B hm0) x k
  have hsptOut_eq : ∀ k : Fin (sparseSptOut (m + m)),
      sptOutEval k = (shortestPathTreeCircuit (m + m)).eval
        (fun i => sptIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs (m + m))⟩)
        ⟨k.1, Nat.lt_of_lt_of_eq k.2 (shortestPathTreeCircuit_numOutputs (m + m)).symm⟩ := fun k => by
    dsimp only [sptOutEval, finSptSC]; rw [scEval_pipeDirect, scEval_of]
  have hdist_eq : ∀ v : Fin (m + m), isValid (finSumFinEquiv.symm v) →
      bitsToNat (fun b : Fin (sptW (m + m)) => sptOutEval ⟨v.1 * sptW (m + m) + b.1, by
        have hProd := mul_add_lt_mul_left v.2 b.2
        dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) =
        bipDist P root (finSumFinEquiv.symm v) := by
    intro v hv
    have h1 := hspt_core.1 v (hvalid_reach v hv)
    have h2 : (fun b : Fin (sptW (m + m)) => sptOutEval ⟨v.1 * sptW (m + m) + b.1, by
        have hProd := mul_add_lt_mul_left v.2 b.2
        dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) =
        (fun b : Fin (Nat.log 2 (m + m + 2) + 1) =>
          (shortestPathTreeCircuit (m + m)).eval
            (fun i => sptIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs (m + m))⟩)
            ⟨v.1 * (Nat.log 2 (m + m + 2) + 1) + b.1, by
              have hProd := mul_add_lt_mul_left v.2 b.2
              have hOut := shortestPathTreeCircuit_numOutputs (m + m); omega⟩) := by
      funext b; exact hsptOut_eq _
    rw [h2, h1]; dsimp only [bipDist, adj, r₀]; rw [Equiv.apply_symm_apply]
  have hparent_eq : ∀ v : Fin (m + m), isValid (finSumFinEquiv.symm v) → v ≠ r₀ →
      bitsToNat (fun b : Fin (sptW (m + m)) => sptOutEval ⟨(m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
        have hProd := mul_add_lt_mul_left v.2 b.2
        dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) =
        (finSumFinEquiv (bipParent P root (finSumFinEquiv.symm v))).1 := by
    intro v hv hne
    obtain ⟨p, hp_adj, hp_dist, hp_min, hp_bits⟩ :=
      shortestPathTreeCircuit_eval_parent_min (m + m) adj r₀ sptIn hspt_hadj hspt_hroot v hne (hvalid_reach v hv)
    have h2 : bitsToNat (fun b : Fin (sptW (m + m)) => sptOutEval ⟨(m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
        have hProd := mul_add_lt_mul_left v.2 b.2
        dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) = p.1 := by
      refine Eq.trans (congrArg bitsToNat (funext fun b => hsptOut_eq _)) hp_bits
    rw [h2]
    have hbp : bipParent P root (finSumFinEquiv.symm v) = finSumFinEquiv.symm p := by
      dsimp only [bipParent]
      rw [finBipVerts_eq m, List.find?_map]
      have hpred : (List.finRange (m + m)).find?
          ((fun u => bipAdj P u (finSumFinEquiv.symm v) &&
            decide (bipDist P root u + 1 = bipDist P root (finSumFinEquiv.symm v))) ∘ finSumFinEquiv.symm) = some p := by
        rw [find?_finRange_eq_some_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        have hbd : ∀ z : Fin (m + m), bipDist P root (finSumFinEquiv.symm z) =
            ((List.range (m + m)).find? fun t => boolMatPow adj t r₀ z).getD 0 := fun z => by
          dsimp only [bipDist, adj, r₀]; rw [Equiv.apply_symm_apply]
        refine ⟨⟨hp_adj, by rw [hbd p, hbd v]; exact hp_dist⟩, fun q hq => ?_⟩
        rw [Bool.and_eq_false_iff]; by_contra hnot
        have hnot1 : adj q v ≠ false := fun h => hnot (Or.inl h)
        have hnot2 : decide (bipDist P root (finSumFinEquiv.symm q) + 1 = bipDist P root (finSumFinEquiv.symm v)) ≠ false :=
          fun h => hnot (Or.inr h)
        have h1 : adj q v = true := Bool.eq_true_of_not_eq_false hnot1
        have h2' : ((List.range (m + m)).find? fun t => boolMatPow adj t r₀ q).getD 0 + 1 =
            ((List.range (m + m)).find? fun t => boolMatPow adj t r₀ v).getD 0 := by
          have := Bool.eq_true_of_not_eq_false hnot2
          rw [decide_eq_true_eq, hbd q, hbd v] at this; exact this
        exact hp_min q hq ⟨h1, h2'⟩
      rw [hpred]; rfl
    rw [hbp, Equiv.apply_symm_apply]
  -- Tree reachability equivalence
  let parentVal (v : Fin (m + m)) : ℕ :=
    bitsToNat (fun b : Fin (sptW (m + m)) => (shortestPathTreeCircuit (m + m)).eval
      (fun i => sptIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs (m + m))⟩)
      ⟨(m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
        have hProd := mul_add_lt_mul_left v.2 b.2
        have hOut := shortestPathTreeCircuit_numOutputs (m + m)
        dsimp only [sptW] at hProd ⊢; omega⟩)
  let treeAdjCirc (a b : Fin (m + m)) : Bool :=
    decide (b ≠ r₀) && adj a b && decide (parentVal b = a.1)
  have hstep_iff : ∀ a b : Fin (m + m), isValid (finSumFinEquiv.symm b) →
      (treeAdjCirc a b = true ↔ treeAdjAlg a b = true) := by
    intro a b hvb
    simp only [treeAdjCirc, treeAdjAlg, Bool.and_eq_true, decide_eq_true_eq]
    have hne_iff : b ≠ r₀ ↔ finSumFinEquiv.symm b ≠ root := by
      dsimp only [r₀]; exact ⟨fun h h' => h (by rw [← h', Equiv.apply_symm_apply]),
        fun h h' => h (by rw [h', Equiv.symm_apply_apply])⟩
    constructor
    · rintro ⟨⟨hne, _⟩, hpar⟩
      have hpar' : parentVal b = (finSumFinEquiv (bipParent P root (finSumFinEquiv.symm b))).1 := by
        have hp := hparent_eq b hvb hne
        refine Eq.trans ?_ hp
        dsimp only [parentVal]; congr 1; funext bit
        exact (hsptOut_eq ⟨(m + m) * sptW (m + m) + b.1 * sptW (m + m) + bit.1, by
          have hProd := mul_add_lt_mul_left b.2 bit.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩).symm
      rw [hpar'] at hpar
      have heq_fin : finSumFinEquiv (bipParent P root (finSumFinEquiv.symm b)) = a := Fin.ext hpar
      refine ⟨hne_iff.mp hne, ?_⟩
      rw [← heq_fin, Equiv.symm_apply_apply]
    · rintro ⟨hne', hbp⟩
      have hne : b ≠ r₀ := hne_iff.mpr hne'
      have hadj_ab : adj a b = true := by
        dsimp only [adj]; rw [← hbp]; exact ((hbipProps _ hvb).2.2 hne').1
      have hpar' : parentVal b = (finSumFinEquiv (bipParent P root (finSumFinEquiv.symm b))).1 := by
        have hp := hparent_eq b hvb hne
        refine Eq.trans ?_ hp
        dsimp only [parentVal]; congr 1; funext bit
        exact (hsptOut_eq ⟨(m + m) * sptW (m + m) + b.1 * sptW (m + m) + bit.1, by
          have hProd := mul_add_lt_mul_left b.2 bit.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩).symm
      rw [hpar', hbp, Equiv.apply_symm_apply]
      exact ⟨⟨hne, hadj_ab⟩, rfl⟩
  have hreach_eq : ∀ c v : Fin (m + m), isValid (finSumFinEquiv.symm v) →
      (DiReach (fun a b => treeAdjCirc a b = true) c v ↔ DiReach (fun a b => treeAdjAlg a b = true) c v) ∧
      (DiReach (fun a b => treeAdjAlg a b = true) c v → isValid (finSumFinEquiv.symm c)) := by
    intro c v hvv
    refine ⟨⟨?_, ?_⟩, fun h => (htreeAlg_to_adj c v h hvv).1⟩
    · intro h
      have haux : ∀ a b, DiReach (fun u w => treeAdjCirc u w = true) a b →
          isValid (finSumFinEquiv.symm b) → DiReach (fun u w => treeAdjAlg u w = true) a b := by
        intro a b hab
        induction hab with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          intro hvq
          have halg : treeAdjAlg p q = true := (hstep_iff p q hvq).mp hpq
          have hvp : isValid (finSumFinEquiv.symm p) := (htreeAlg_step p q hvq halg).2
          exact Relation.ReflTransGen.tail (ih hvp) halg
      exact haux c v h hvv
    · intro h
      have haux : ∀ a b, DiReach (fun u w => treeAdjAlg u w = true) a b →
          isValid (finSumFinEquiv.symm b) → DiReach (fun u w => treeAdjCirc u w = true) a b := by
        intro a b hab
        induction hab with
        | refl => intro _; exact Relation.ReflTransGen.refl
        | @tail p q _ hpq ih =>
          intro hvq
          have hcirc : treeAdjCirc p q = true := (hstep_iff p q hvq).mpr hpq
          have hvp : isValid (finSumFinEquiv.symm p) := (htreeAlg_step p q hvq hpq).2
          exact Relation.ReflTransGen.tail (ih hvp) hcirc
      exact haux c v h hvv
  -- Assemble all output projections of finGraphAndSptSC
  have hgs_gb : ∀ k : Fin (finGraphOut d m B),
      scEval (finGraphAndSptSC d m B hm0) x ⟨k.1, by dsimp only [finGsOut]; omega⟩ =
        scEval (finGraphBaseSC d m B hm0) x k := fun k => by
    dsimp only [finGraphAndSptSC]
    rw [scEval_castOut,
      scEval_share_left _ _ _ _ (by dsimp only; omega),
      scEval_share_left _ _ _ _ (by dsimp only; omega),
      scEval_share_left _ _ _ _ (by dsimp only; omega),
      scEval_share_left _ _ _ _ (by dsimp only; exact k.2)]
  have hgs_spt : ∀ k : Fin (sparseSptOut (m + m)),
      scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + k.1, by dsimp only [finGsOut]; omega⟩ =
        sptOutEval k := fun k => by
    dsimp only [finGraphAndSptSC, sptOutEval]
    rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega)]
    congr 1; ext; dsimp only; omega
  refine ⟨root, hroot, hQ_pos, hD_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hgs_gb ⟨j.1, by dsimp only [finGraphOut]; omega⟩]; exact hcol_gb j
  · intro i; rw [hgs_gb ⟨m + i.1, by dsimp only [finGraphOut]; omega⟩]; exact hrow_gb i
  · intro i j
    have hfn : (fun b : Fin (finWT d B) => scEval (finGraphAndSptSC d m B hm0) x
        ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
      (fun b : Fin (finWT d B) => scEval (finGraphBaseSC d m B hm0) x
        ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          dsimp only [finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) :=
      funext fun b => hgs_gb ⟨_, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
        dsimp only [finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
    rw [hfn]; exact hTnum_gb i j
  · intro i j
    have hfn : (fun b : Fin (finWT d B) => scEval (finGraphAndSptSC d m B hm0) x
        ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) =
      (fun b : Fin (finWT d B) => scEval (finGraphBaseSC d m B hm0) x
        ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
          have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
          dsimp only [finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩) :=
      funext fun b => hgs_gb ⟨_, by
        have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
        dsimp only [finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
    rw [hfn]; exact hTden_gb i j
  · intro i j
    rw [hgs_gb ⟨_, by
      have hProd := mul_add_lt_mul_left i.2 j.2
      dsimp only [finGraphOut, clearDenomOut, finArcOff, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩]
    exact hArc_gb i j
  · dsimp only [finGraphAndSptSC]
    rw [scEval_castOut, scEval_share_left _ _ _ _ (by dsimp only; omega), scEval_share_left _ _ _ _ (by dsimp only; omega),
      scEval_share_left _ _ _ _ (by dsimp only; omega), scEval_share_right _ _ _ _ (by dsimp only; omega)]
    simpa only [Nat.sub_self] using hsparse_ev
  · dsimp only [finGraphAndSptSC]
    rw [scEval_castOut, scEval_share_left _ _ _ _ (by dsimp only; omega), scEval_share_left _ _ _ _ (by dsimp only; omega),
      scEval_share_right _ _ _ _ (by dsimp only; omega)]
    have : finGraphOut d m B + 1 - (finGraphOut d m B + 1) = 0 := Nat.sub_self _
    simpa only [this] using hhasRoot_ev
  · intro v
    dsimp only [finGraphAndSptSC]
    rw [scEval_castOut, scEval_share_left _ _ _ _ (by dsimp only; omega), scEval_share_right _ _ _ _ (by dsimp only; omega)]
    convert hbipRoot_ev v using 2; ext; dsimp only; omega
  · intro v hv
    refine ⟨?_, (hbipProps _ hv).2.1, ?_, ?_⟩
    · have hfn : (fun b : Fin (sptW (m + m)) => scEval (finGraphAndSptSC d m B hm0) x
          ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m) + b.1, by
            have hProd := mul_add_lt_mul_left v.2 b.2
            dsimp only [finGsOut, sparseSptOut, sptW] at hProd ⊢; omega⟩) =
        (fun b : Fin (sptW (m + m)) => sptOutEval ⟨v.1 * sptW (m + m) + b.1, by
          have hProd := mul_add_lt_mul_left v.2 b.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) :=
        funext fun b => by
          have h := hgs_spt ⟨v.1 * sptW (m + m) + b.1, by
            have hProd := mul_add_lt_mul_left v.2 b.2
            dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩
          convert h using 2; ext; dsimp only; omega
      rw [hfn]; exact hdist_eq v hv
    · intro hne
      have hne' : finSumFinEquiv.symm v ≠ root := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
      have hp := (hbipProps _ hv).2.2 hne'
      refine ⟨hp.1, hp.2.2, ?_⟩
      have hfn : (fun b : Fin (sptW (m + m)) => scEval (finGraphAndSptSC d m B hm0) x
          ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
            have hProd := mul_add_lt_mul_left v.2 b.2
            dsimp only [finGsOut, sparseSptOut, sptW] at hProd ⊢; omega⟩) =
        (fun b : Fin (sptW (m + m)) => sptOutEval ⟨(m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
          have hProd := mul_add_lt_mul_left v.2 b.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩) :=
        funext fun b => by
          have h := hgs_spt ⟨(m + m) * sptW (m + m) + v.1 * sptW (m + m) + b.1, by
            have hProd := mul_add_lt_mul_left v.2 b.2
            dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩
          convert h using 2; ext; dsimp only; omega
      rw [hfn]; exact hparent_eq v hv hne
    · intro c
      have htr_circ := shortestPathTreeCircuit_eval_treeReach (m + m) adj r₀ sptIn hspt_hadj hspt_hroot c v
      have htr_alg : bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true ↔
          DiReach (fun a b => treeAdjAlg a b = true) c v := by
        dsimp only [bipTreeReach]
        have heq : (fun a b : Fin (m + m) => decide (a = b) ||
            (decide (finSumFinEquiv.symm b ≠ root) &&
              decide (bipParent P root (finSumFinEquiv.symm b) = finSumFinEquiv.symm a))) =
            (fun a b : Fin (m + m) => decide (a = b) || treeAdjAlg a b) := rfl
        rw [heq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact boolMatPow_reach_iff_diReach treeAdjAlg c v
      refine ⟨?_, fun h => (hreach_eq c v hv).2 (htr_alg.mp h)⟩
      apply Bool.eq_iff_iff.mpr
      have h1 : scEval (finGraphAndSptSC d m B hm0) x
          ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + (m + m) * sptW (m + m) + c.1 * (m + m) + v.1, by
            have hProd := mul_add_lt_mul_left c.2 v.2
            dsimp only [finGsOut, sparseSptOut, sptW] at hProd ⊢; omega⟩ =
          (shortestPathTreeCircuit (m + m)).eval
            (fun i => sptIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (shortestPathTreeCircuit_numInputs (m + m))⟩)
            ⟨(m + m) * sptW (m + m) + (m + m) * sptW (m + m) + c.1 * (m + m) + v.1, by
              have hProd := mul_add_lt_mul_left c.2 v.2
              have hOut := shortestPathTreeCircuit_numOutputs (m + m)
              dsimp only [sptW] at hProd ⊢; omega⟩ := by
        have h := hgs_spt ⟨(m + m) * sptW (m + m) + (m + m) * sptW (m + m) + c.1 * (m + m) + v.1, by
          have hProd := mul_add_lt_mul_left c.2 v.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩
        have hs := hsptOut_eq ⟨(m + m) * sptW (m + m) + (m + m) * sptW (m + m) + c.1 * (m + m) + v.1, by
          have hProd := mul_add_lt_mul_left c.2 v.2
          dsimp only [sparseSptOut, sptW] at hProd ⊢; omega⟩
        rw [← hs]
        convert h using 2; ext; dsimp only; omega
      rw [h1]
      exact htr_circ.trans ((hreach_eq c v hv).1.trans htr_alg.symm)

private lemma finEdgeWeightsSC_eval
    (d m B : ℕ) (hd2 : 2 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) (hm0 : m ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (hirr : IsIrreducibleAct (ratGenSet P))
    (x : Fin (finNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B (by omega) hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      have hk := k.2; dsimp only [finNi] at hk; omega))
    (root : Fin m ⊕ Fin m) (hroot : letI : NeZero d := ⟨by omega⟩; bipRoot? P = some root) :
    letI : NeZero d := ⟨by omega⟩
    let isValid (v : Fin m ⊕ Fin m) : Prop :=
      (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
      (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
    ∀ c : Fin (m + m), isValid (finSumFinEquiv.symm c) → c ≠ finSumFinEquiv root →
      let eNum : ℤ := bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + b.1,
          mul_add_lt_mul_left c.2 (by dsimp [finWEdge, finWT, finWInt]; omega)⟩)
      let eDen : ℤ := bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
          by have := mul_add_lt_mul_left c.2 (by dsimp [finWEdge, finWT, finWInt]; omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩)
      (eNum : ℚ) = (eDen : ℚ) * edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm c)) (finSumFinEquiv.symm c) ∧
      (eDen : ℚ) ≠ 0 ∧ (eNum : ℚ) ≠ 0 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨root', hroot', hQ_pos, hD_ne, _, _, hTnum_gs, hTden_gs, _, _, _, hbipRoot_gs, hspt_gs⟩ :=
    finGraphAndSptSC_eval d m B hd2 hm hB hm0 P hvalid hbnd hirr x hx
  have hroot_eq : root' = root := Option.some.inj (hroot'.symm.trans hroot)
  subst root'
  let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
  let Ddiag (i : Fin m) : ℤ :=
    if isIdMat (P i) then 1
    else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
  let isValid (v : Fin m ⊕ Fin m) : Prop :=
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  let r₀ : Fin (m + m) := finSumFinEquiv root
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hwT_ge1 : 1 ≤ finWT d B := by dsimp [finWT, finWInt]; omega
  have hwE_ge : finWT d B + 1 ≤ finWEdge d B := by dsimp [finWEdge, finWT, finWInt]; omega
  have hwE_pos : 0 < finWEdge d B := by dsimp [finWEdge, finWT, finWInt]; omega
  have hwE_ge2 : 2 ≤ finWEdge d B := by dsimp [finWEdge, finWT, finWInt]; omega
  have hD_rat : ∀ i : Fin m, (Ddiag i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hD_ne i)
  have hQ_rat : ∀ j : Fin m, (Q j : ℚ) ≠ 0 := fun j =>
    Int.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (hQ_pos j)))
  -- Step 1: absEntryEdgeSC evaluates to |Tnum| / |Tden|
  have habsEdge_num : ∀ (i j : Fin m),
      (bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finAbsEntryEdgeSC d m B hm0 false ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) : ℚ) =
        |(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j| := by
    intro i j
    have h1 : bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finAbsEntryEdgeSC d m B hm0 false ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) =
        ((bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩)).natAbs : ℤ) := by
      let vBits : Fin (finWT d B) → Bool := fun b =>
        scEval (finGraphAndSptSC d m B hm0) x
          ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
      have hfn : (fun b : Fin (finWEdge d B) =>
          scEval (finAbsEntryEdgeSC d m B hm0 false ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) =
          (fun b : Fin (finWEdge d B) =>
            if h : b.1 < finWT d B then
              (absTwosCircuit (finWT d B)).eval
                (fun k => vBits ⟨k.1, Nat.lt_of_lt_of_eq k.2 (absTwosCircuit_numInputs (finWT d B))⟩)
                ⟨b.1, Nat.lt_of_lt_of_eq h (absTwosCircuit_numOutputs (finWT d B)).symm⟩
            else false) := by
        funext b
        dsimp only [finAbsEntryEdgeSC]
        rw [scEval_pipeDirect, scEval_of, zeroExtendCircuit_eval]
        by_cases h : b.1 < finWT d B
        · rw [dif_pos h, dif_pos h, scEval_pipe, scEval_of]
          exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; rfl) _ _ rfl
        · rw [dif_neg h, dif_neg h]
      rw [hfn]; exact zeroExtend_absTwos_bitsToInt (finWT d B) (finWEdge d B) hwT_ge1 hwE_ge vBits
    rw [h1]
    have habs_q : ∀ z : ℤ, ((z.natAbs : ℤ) : ℚ) = |(z : ℚ)| := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [habs_q, hTnum_gs i j, abs_mul]
  have habsEdge_den : ∀ (i j : Fin m),
      (bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finAbsEntryEdgeSC d m B hm0 true ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) : ℚ) =
        |(Ddiag i : ℚ) * (Q j : ℚ)| := by
    intro i j
    have h1 : bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finAbsEntryEdgeSC d m B hm0 true ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) =
        ((bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩)).natAbs : ℤ) := by
      let vBits : Fin (finWT d B) → Bool := fun b =>
        scEval (finGraphAndSptSC d m B hm0) x
          ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
      have hfn : (fun b : Fin (finWEdge d B) =>
          scEval (finAbsEntryEdgeSC d m B hm0 true ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩) x b) =
          (fun b : Fin (finWEdge d B) =>
            if h : b.1 < finWT d B then
              (absTwosCircuit (finWT d B)).eval
                (fun k => vBits ⟨k.1, Nat.lt_of_lt_of_eq k.2 (absTwosCircuit_numInputs (finWT d B))⟩)
                ⟨b.1, Nat.lt_of_lt_of_eq h (absTwosCircuit_numOutputs (finWT d B)).symm⟩
            else false) := by
        funext b
        dsimp only [finAbsEntryEdgeSC]
        rw [scEval_pipeDirect, scEval_of, zeroExtendCircuit_eval]
        by_cases h : b.1 < finWT d B
        · rw [dif_pos h, dif_pos h, scEval_pipe, scEval_of]
          exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => by simp only [↓reduceIte]; rfl) _ _ rfl
        · rw [dif_neg h, dif_neg h]
      rw [hfn]; exact zeroExtend_absTwos_bitsToInt (finWT d B) (finWEdge d B) hwT_ge1 hwE_ge vBits
    rw [h1]
    have habs_q : ∀ z : ℤ, ((z.natAbs : ℤ) : ℚ) = |(z : ℚ)| := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [habs_q, hTden_gs i j, Int.cast_mul]
  -- Step 2: edgeWeightsSC evaluation for valid non-root vertices c
  have hfit_2m : ∀ t : ℕ, t < m + m → t < 2 ^ sptW (m + m) := fun t ht => by
    have h1 : m + m + 2 < 2 ^ (Nat.log 2 (m + m + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (m + m + 2)
    dsimp only [sptW]; omega
  have hedgeWeight_ev : ∀ c : Fin (m + m), isValid (finSumFinEquiv.symm c) → c ≠ r₀ →
      let eNum : ℤ := bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + b.1,
          mul_add_lt_mul_left c.2 (by omega)⟩)
      let eDen : ℤ := bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
          by have := mul_add_lt_mul_left c.2 (by omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩)
      (eNum : ℚ) = (eDen : ℚ) * edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm c)) (finSumFinEquiv.symm c) ∧
      (eDen : ℚ) ≠ 0 ∧ (eNum : ℚ) ≠ 0 := by
    intro c hvc hc_ne
    obtain ⟨_, _, hp_all, _⟩ := hspt_gs c hvc
    obtain ⟨hp_adj, hp_w_ne, hp_val⟩ := hp_all hc_ne
    let p : Fin (m + m) := finSumFinEquiv (bipParent P root (finSumFinEquiv.symm c))
    have hmatchParent : ∀ t : ℕ, t < m + m →
        scEval (finMatchParentEqSC d m B hm0 c t) x ⟨0, by decide⟩ = decide (p.1 = t) := fun t ht => by
      apply Bool.eq_iff_iff.mpr
      dsimp only [finMatchParentEqSC]
      rw [scEval_pipe, scEval_eqBits_nat, decide_eq_true_eq]
      have hL : bitsToNat (fun k : Fin (sptW (m + m)) =>
          scEval (scShare (finGraphAndSptSC d m B hm0)
            (scConst (finNi d m B) (sptW (m + m)) fun b => decide ((t / 2 ^ b.1) % 2 = 1))) x
            (if hb : k.1 < sptW (m + m) then
              ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + c.1 * sptW (m + m) + k.1, by
                have hProd := mul_add_lt_mul_left c.2 hb
                dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
            else ⟨finGsOut d m B + (k.1 - sptW (m + m)), by omega⟩)) = p.1 := by
        have hfn : (fun k : Fin (sptW (m + m)) =>
            scEval (scShare (finGraphAndSptSC d m B hm0)
              (scConst (finNi d m B) (sptW (m + m)) fun b => decide ((t / 2 ^ b.1) % 2 = 1))) x
              (if hb : k.1 < sptW (m + m) then
                ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + c.1 * sptW (m + m) + k.1, by
                  have hProd := mul_add_lt_mul_left c.2 hb
                  dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
              else ⟨finGsOut d m B + (k.1 - sptW (m + m)), by omega⟩)) =
            (fun k : Fin (sptW (m + m)) => scEval (finGraphAndSptSC d m B hm0) x
              ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + c.1 * sptW (m + m) + k.1, by
                have hProd := mul_add_lt_mul_left c.2 k.2
                dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩) := by
          funext k; rw [dif_pos k.2, scEval_share_left _ _ _ _ (by
            have hProd := mul_add_lt_mul_left c.2 k.2
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega)]
        rw [hfn]; exact hp_val
      have hR : bitsToNat (fun k : Fin (sptW (m + m)) =>
          scEval (scShare (finGraphAndSptSC d m B hm0)
            (scConst (finNi d m B) (sptW (m + m)) fun b => decide ((t / 2 ^ b.1) % 2 = 1))) x
            (if hb : sptW (m + m) + k.1 < sptW (m + m) then
              ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + c.1 * sptW (m + m) + (sptW (m + m) + k.1), by
                have hProd := mul_add_lt_mul_left c.2 hb
                dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
            else ⟨finGsOut d m B + (sptW (m + m) + k.1 - sptW (m + m)), by omega⟩)) = t := by
        have hfn : (fun k : Fin (sptW (m + m)) =>
            scEval (scShare (finGraphAndSptSC d m B hm0)
              (scConst (finNi d m B) (sptW (m + m)) fun b => decide ((t / 2 ^ b.1) % 2 = 1))) x
              (if hb : sptW (m + m) + k.1 < sptW (m + m) then
                ⟨finGraphOut d m B + 2 + (m + m) + (m + m) * sptW (m + m) + c.1 * sptW (m + m) + (sptW (m + m) + k.1), by
                  have hProd := mul_add_lt_mul_left c.2 hb
                  dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩
              else ⟨finGsOut d m B + (sptW (m + m) + k.1 - sptW (m + m)), by omega⟩)) =
            (fun k : Fin (sptW (m + m)) => decide ((t / 2 ^ k.1) % 2 = 1)) := by
          funext k
          rw [dif_neg (by omega), scEval_share_right _ _ _ _ (by dsimp only; omega), scEval_const]
          have hsub : finGsOut d m B + (sptW (m + m) + k.1 - sptW (m + m)) - finGsOut d m B = k.1 := by omega
          simp only [hsub]
        rw [hfn]; exact bitsToNat_of_nat (sptW (m + m)) t (hfit_2m t ht)
      rw [hL, hR]
    -- Find unique (i₀, j₀) matching edge (p, c)
    have hpair : ∃ (i₀ j₀ : Fin m),
        edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm c)) (finSumFinEquiv.symm c) = |contactArray P i₀ j₀| ∧
        (∀ ij : Fin (m * m), scEval (finMatchEdgeSC d m B hm0 c) x ij = decide (ij = ⟨i₀.1 * m + j₀.1, mul_add_lt_mul_left i₀.2 j₀.2⟩)) := by
      by_cases hc : c.1 < m
      · have hvc_inl : finSumFinEquiv.symm c = Sum.inl ⟨c.1, hc⟩ := finSumFinEquiv_symm_of_lt c hc
        have hp_ge : ¬ p.1 < m := by
          intro hlt
          have hp_inl : bipParent P root (finSumFinEquiv.symm c) = Sum.inl ⟨p.1, hlt⟩ := by
            rw [← Equiv.symm_apply_apply finSumFinEquiv (bipParent P root (finSumFinEquiv.symm c))]
            exact finSumFinEquiv_symm_of_lt p hlt
          rw [hp_inl, hvc_inl] at hp_adj; simp [bipAdj] at hp_adj
        let i₀ : Fin m := ⟨p.1 - m, by omega⟩
        let j₀ : Fin m := ⟨c.1, hc⟩
        have hp_inr : bipParent P root (finSumFinEquiv.symm c) = Sum.inr i₀ := by
          rw [← Equiv.symm_apply_apply finSumFinEquiv (bipParent P root (finSumFinEquiv.symm c))]
          exact finSumFinEquiv_symm_of_ge p hp_ge
        refine ⟨i₀, j₀, by rw [hp_inr, hvc_inl]; rfl, fun ij => ?_⟩
        dsimp only [finMatchEdgeSC]; rw [scEval_castOut, scEval_array_one]
        dsimp only [finMatchEdgeCellSC]; rw [if_pos hc]
        have hi_lt : ij.1 / m < m := div_lt_of_lt_mul_left ij.2
        have hj_lt : ij.1 % m < m := Nat.mod_lt _ hm_pos
        by_cases hjeq : ij.1 % m = c.1
        · rw [if_pos hjeq, hmatchParent (m + ij.1 / m) (by omega)]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Fin.ext_iff]
          constructor
          · intro hp_eq; have hdiv_eq : ij.1 / m = p.1 - m := by omega
            have hdm := Nat.div_add_mod ij.1 m
            dsimp only [i₀, j₀]; nlinarith
          · intro hij_eq
            have hdiv_eq : ij.1 / m = i₀.1 := by
              rw [hij_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt j₀.2, zero_add]
            dsimp only [i₀] at hdiv_eq; omega
        · rw [if_neg hjeq, scEval_const]; symm; rw [decide_eq_false_iff_not]
          intro hij_eq; apply hjeq
          have hval := congrArg Fin.val hij_eq; dsimp only [j₀] at hval
          rw [hval, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      · have hvc_inr : finSumFinEquiv.symm c = Sum.inr ⟨c.1 - m, by omega⟩ := finSumFinEquiv_symm_of_ge c hc
        have hp_lt : p.1 < m := by
          by_contra hge
          have hp_inr : bipParent P root (finSumFinEquiv.symm c) = Sum.inr ⟨p.1 - m, by omega⟩ := by
            rw [← Equiv.symm_apply_apply finSumFinEquiv (bipParent P root (finSumFinEquiv.symm c))]
            exact finSumFinEquiv_symm_of_ge p hge
          rw [hp_inr, hvc_inr] at hp_adj; simp [bipAdj] at hp_adj
        let i₀ : Fin m := ⟨c.1 - m, by omega⟩
        let j₀ : Fin m := ⟨p.1, hp_lt⟩
        have hp_inl : bipParent P root (finSumFinEquiv.symm c) = Sum.inl j₀ := by
          rw [← Equiv.symm_apply_apply finSumFinEquiv (bipParent P root (finSumFinEquiv.symm c))]
          exact finSumFinEquiv_symm_of_lt p hp_lt
        refine ⟨i₀, j₀, by rw [hp_inl, hvc_inr]; rfl, fun ij => ?_⟩
        dsimp only [finMatchEdgeSC]; rw [scEval_castOut, scEval_array_one]
        dsimp only [finMatchEdgeCellSC]; rw [if_neg hc]
        have hj_lt : ij.1 % m < m := Nat.mod_lt _ hm_pos
        by_cases hieq : ij.1 / m = c.1 - m
        · rw [if_pos hieq, hmatchParent (ij.1 % m) (by omega)]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, Fin.ext_iff]
          constructor
          · intro hp_eq
            have hdm := Nat.div_add_mod ij.1 m
            dsimp only [i₀, j₀]; nlinarith
          · intro hij_eq
            have hmod_eq : ij.1 % m = j₀.1 := by
              rw [hij_eq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₀.2]
            dsimp only [j₀] at hmod_eq; omega
        · rw [if_neg hieq, scEval_const]; symm; rw [decide_eq_false_iff_not]
          intro hij_eq; apply hieq
          have hval := congrArg Fin.val hij_eq; dsimp only [i₀, j₀] at hval
          rw [hval, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hp_lt, zero_add]
    obtain ⟨i₀, j₀, hw_eq, hmatch_ev⟩ := hpair
    let ij₀ : Fin (m * m) := ⟨i₀.1 * m + j₀.1, mul_add_lt_mul_left i₀.2 j₀.2⟩
    have hcell_ev : ∀ o : Fin (2 * finWEdge d B),
        scEval (finEdgeWeightCellSC d m B hm0 c) x o = scEval (finAbsIJCellSC d m B hm0 ij₀) x o := by
      intro o
      dsimp only [finEdgeWeightCellSC]
      rw [scEval_pipeDirect, scEval_mux]
      have hhasM : ∀ sc : SC (finNi d m B) (2 * finWEdge d B + 2 * finWEdge d B),
          scEval (scCastOut (by ring : 1 + (2 * finWEdge d B + 2 * finWEdge d B) = 1 + 2 * (2 * finWEdge d B))
            (scShare (scPipeDirect (finMatchEdgeSC d m B hm0 c)
                (scOf (balancedBoolTreeCircuit (m * m) true) (balancedBoolTreeCircuit_numInputs (m * m) true)
                  (balancedBoolTreeCircuit_numOutputs (m * m) true))) sc)) x ⟨0, by omega⟩ = true := fun sc => by
        rw [scEval_castOut, scEval_share_left _ _ _ _ (by decide : 0 < 1), scEval_pipeDirect, scEval_treeOr]
        exact ⟨ij₀, by rw [hmatch_ev ij₀]; simp; rfl⟩
      rw [hhasM, if_pos rfl]
      rw [scEval_castOut, scEval_share_right _ _ _ _ (by omega : ¬ 1 + o.1 < 1),
        scEval_share_left _ _ _ _ (by omega : 1 + o.1 - 1 < 2 * finWEdge d B)]
      have hsub : 1 + o.1 - 1 = o.1 := by omega
      simp only [hsub, scEval_pipeDirect, scEval_of]
      apply Bool.eq_iff_iff.mpr
      rw [selectOneHotCircuit_eval]
      constructor
      · rintro ⟨ij, h1, h2⟩
        rw [scEval_share_left _ _ _ _ ij.2, hmatch_ev ij, decide_eq_true_eq] at h1
        subst h1
        rw [scEval_share_right _ _ _ _ (by dsimp only; omega)] at h2
        dsimp only [finAbsIJSC] at h2
        have hidx : m * m + ij₀.1 * (2 * finWEdge d B) + o.1 - m * m = ij₀.1 * (2 * finWEdge d B) + o.1 := by omega
        have h2' : scEval (scArray (finNi d m B) (2 * finWEdge d B) (m * m) (finAbsIJCellSC d m B hm0)) x
            ⟨ij₀.1 * (2 * finWEdge d B) + o.1, mul_add_lt_mul_left ij₀.2 o.2⟩ = true := by
          convert h2 using 2; ext; exact hidx.symm
        rw [scEval_array_w (by omega)] at h2'; exact h2'
      · intro h2
        refine ⟨ij₀, ?_, ?_⟩
        · rw [scEval_share_left _ _ _ _ ij₀.2, hmatch_ev ij₀]; simp; rfl
        · rw [scEval_share_right _ _ _ _ (by dsimp only; omega)]
          dsimp only [finAbsIJSC]
          have hidx : m * m + ij₀.1 * (2 * finWEdge d B) + o.1 - m * m = ij₀.1 * (2 * finWEdge d B) + o.1 := by omega
          have h2' : scEval (scArray (finNi d m B) (2 * finWEdge d B) (m * m) (finAbsIJCellSC d m B hm0)) x
              ⟨ij₀.1 * (2 * finWEdge d B) + o.1, mul_add_lt_mul_left ij₀.2 o.2⟩ = true := by
            rw [scEval_array_w (by omega)]; exact h2
          convert h2' using 2; ext; exact hidx
    have heNum_eq : (bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + b.1,
          mul_add_lt_mul_left c.2 (by omega)⟩) : ℚ) = |(Ddiag i₀ : ℚ) * (Q j₀ : ℚ)| * |contactArray P i₀ j₀| := by
      have hfn : (fun b : Fin (finWEdge d B) =>
          scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + b.1,
            mul_add_lt_mul_left c.2 (by omega)⟩) =
          (fun b : Fin (finWEdge d B) => scEval (finAbsEntryEdgeSC d m B hm0 false ij₀) x b) := by
        funext b
        dsimp only [finEdgeWeightsSC]
        have h1 := scEval_array_w (by omega : 0 < 2 * finWEdge d B) (finEdgeWeightCellSC d m B hm0) x c ⟨b.1, by omega⟩
        rw [hcell_ev] at h1
        dsimp only [finAbsIJCellSC] at h1
        rw [scEval_castOut, scEval_share_left _ _ _ _ b.2] at h1
        exact h1
      rw [hfn]; exact habsEdge_num i₀ j₀
    have heDen_eq : (bitsToInt (fun b : Fin (finWEdge d B) =>
        scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
          by have := mul_add_lt_mul_left c.2 (by omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩) : ℚ) =
        |(Ddiag i₀ : ℚ) * (Q j₀ : ℚ)| := by
      have hfn : (fun b : Fin (finWEdge d B) =>
          scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
            by have := mul_add_lt_mul_left c.2 (by omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩) =
          (fun b : Fin (finWEdge d B) => scEval (finAbsEntryEdgeSC d m B hm0 true ij₀) x b) := by
        funext b
        dsimp only [finEdgeWeightsSC]
        have h1 := scEval_array_w (by omega : 0 < 2 * finWEdge d B) (finEdgeWeightCellSC d m B hm0) x c ⟨finWEdge d B + b.1, by omega⟩
        rw [hcell_ev] at h1
        dsimp only [finAbsIJCellSC] at h1
        rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega)] at h1
        simp only [Nat.add_sub_cancel_left] at h1
        convert h1 using 2; ext; dsimp only; omega
      rw [hfn]; exact habsEdge_den i₀ j₀
    have hDQ_ne : |(Ddiag i₀ : ℚ) * (Q j₀ : ℚ)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero (hD_rat i₀) (hQ_rat j₀))
    dsimp only
    rw [heNum_eq, heDen_eq, hw_eq]
    refine ⟨rfl, hDQ_ne, ?_⟩
    rw [hw_eq] at hp_w_ne
    exact mul_ne_zero hDQ_ne hp_w_ne
  exact hedgeWeight_ev

private lemma finEdgeScalesSC_eval
    (d m B : ℕ) (hd2 : 2 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) (hm0 : m ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (hirr : IsIrreducibleAct (ratGenSet P))
    (x : Fin (finNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B (by omega) hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      have hk := k.2; dsimp only [finNi] at hk; omega))
    (root : Fin m ⊕ Fin m) (hroot : letI : NeZero d := ⟨by omega⟩; bipRoot? P = some root) :
    letI : NeZero d := ⟨by omega⟩
    let isValid (v : Fin m ⊕ Fin m) : Prop :=
      (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
      (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
    let wScale := finWScale d m B
    ∀ v : Fin (m + m), isValid (finSumFinEquiv.symm v) →
      let sNum : ℤ := bitsToInt (fun b : Fin wScale =>
        scEval (finEdgeScalesSC d m B hm0) x ⟨v.1 * (2 * wScale) + b.1,
          mul_add_lt_mul_left v.2 (by dsimp [wScale]; omega)⟩)
      let sDen : ℤ := bitsToInt (fun b : Fin wScale =>
        scEval (finEdgeScalesSC d m B hm0) x ⟨v.1 * (2 * wScale) + wScale + b.1,
          by have h := mul_add_lt_mul_left v.2 (by dsimp [wScale]; omega : wScale + b.1 < 2 * wScale); dsimp [wScale] at h ⊢; omega⟩)
      (sNum : ℚ) * treeScaleDen P root (finSumFinEquiv.symm v) =
        treeScaleNum P root (finSumFinEquiv.symm v) * (sDen : ℚ) ∧
      (sDen : ℚ) ≠ 0 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨root', hroot', _, _, _, _, _, _, _, _, _, hbipRoot_gs, hspt_gs⟩ :=
    finGraphAndSptSC_eval d m B hd2 hm hB hm0 P hvalid hbnd hirr x hx
  have hroot_eq : root' = root := Option.some.inj (hroot'.symm.trans hroot)
  subst root'
  have hedgeWeight_ev := finEdgeWeightsSC_eval d m B hd2 hm hB hm0 P hvalid hbnd hirr x hx root hroot
  let isValid (v : Fin m ⊕ Fin m) : Prop :=
    (∃ j, v = Sum.inl j ∧ isColRepAll P j = true) ∨
    (∃ i, v = Sum.inr i ∧ isRowRepAll P i = true)
  let r₀ : Fin (m + m) := finSumFinEquiv root
  have hwE_pos : 0 < finWEdge d B := by dsimp [finWEdge, finWT, finWInt]; omega
  have hwE_ge2 : 2 ≤ finWEdge d B := by dsimp [finWEdge, finWT, finWInt]; omega
  -- Step 3: finEdgeScalesSC evaluation for any valid vertex v
  dsimp only
  intro v hv
  obtain ⟨hv_dist, _, _, hv_reach⟩ := hspt_gs v hv
  let numFac (c : Fin (m + m)) : ℚ :=
    if finSumFinEquiv.symm c ≠ root ∧ bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true ∧
        bipDist P root (finSumFinEquiv.symm c) % 2 ≠ bipDist P root (finSumFinEquiv.symm v) % 2 then
      edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm c)) (finSumFinEquiv.symm c)
    else 1
  let denFac (c : Fin (m + m)) : ℚ :=
    if finSumFinEquiv.symm c ≠ root ∧ bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true ∧
        bipDist P root (finSumFinEquiv.symm c) % 2 = bipDist P root (finSumFinEquiv.symm v) % 2 then
      edgeAbsWeight P (bipParent P root (finSumFinEquiv.symm c)) (finSumFinEquiv.symm c)
    else 1
  have hfac_rel : ∀ c : Fin (m + m),
      let fN : ℤ := bitsToInt (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 false v c) x b)
      let fD : ℤ := bitsToInt (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 true v c) x b)
      (fN : ℚ) * denFac c = numFac c * (fD : ℚ) ∧ (fD : ℚ) ≠ 0 := by
    intro c
    have hcell_bits : ∀ (swapPar : Bool) (b : Fin (finWEdge d B)),
        scEval (finFactorCellSC d m B hm0 swapPar v c) x b =
          if (!(decide (c = r₀)) && bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v)) then
            let diff := xor
              (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + c.1 * sptW (m + m), by
                have hwb : 0 < sptW (m + m) := by dsimp [sptW]; omega
                have hProd := mul_add_lt_mul_left c.2 hwb
                dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩)
              (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m), by
                have hwb : 0 < sptW (m + m) := by dsimp [sptW]; omega
                have hProd := mul_add_lt_mul_left v.2 hwb
                dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩)
            if diff then
              scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) +
                (if swapPar then finWEdge d B + b.1 else b.1), by
                have hProd := mul_add_lt_mul_left c.2 (by split_ifs <;> omega : (if swapPar then finWEdge d B + b.1 else b.1) < 2 * finWEdge d B)
                omega⟩
            else
              scEval (finEdgeWeightsSC d m B hm0) x ⟨c.1 * (2 * finWEdge d B) +
                (if swapPar then b.1 else finWEdge d B + b.1), by
                have hProd := mul_add_lt_mul_left c.2 (by split_ifs <;> omega : (if swapPar then b.1 else finWEdge d B + b.1) < 2 * finWEdge d B)
                omega⟩
          else decide (b.1 = 0) := by
      intro swapPar b
      dsimp only [finFactorCellSC]
      rw [scEval_pipeDirect, scEval_mux]
      have hinP : ∀ (scR : SC (finNi d m B) (finWEdge d B + finWEdge d B))
          (scNot scTr : SC (finNi d m B) 1),
          scEval scNot x ⟨0, by decide⟩ = !(decide (c = r₀)) →
          scEval scTr x ⟨0, by decide⟩ = bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) →
          scEval (scCastOut (by ring : 1 + (finWEdge d B + finWEdge d B) = 1 + 2 * finWEdge d B)
            (scShare (scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare scNot scTr))
              (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)))
              scR)) x ⟨0, by omega⟩ =
          (!(decide (c = r₀)) && bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v)) := by
        intro scR scNot scTr hNot hTr
        rw [scEval_castOut, scEval_share_left _ _ _ _ (by decide : 0 < 1), scEval_pipeDirect, scEval_and1,
          scEval_castOut, scEval_castOut, scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
        simp only [Nat.sub_self, hNot, hTr]
      rw [hinP _ _ _ (by simp only [scEval_pipeDirect, scEval_not1, scEval_wire, hbipRoot_gs c]; rfl)
        (by simp only [scEval_pipeDirect, scEval_wire, (hv_reach c).1])]
      cases hcond : !(decide (c = r₀)) && bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v)
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
          scEval_share_right _ _ _ _ (by dsimp only; omega), scEval_const]
        have hsub : 1 + finWEdge d B + b.1 - 1 - finWEdge d B = b.1 := by omega
        simp only [hsub]
      · rw [if_pos rfl, if_pos rfl]
        rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega),
          scEval_share_left _ _ _ _ (by dsimp only; omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [scEval_pipe, scEval_mux]
        simp only [show (1 + b.1 ≠ 0) by omega, Nat.add_sub_cancel_left, b.2, ↓reduceDIte,
          show ¬ (1 + finWEdge d B + b.1 = 0) by omega,
          show ¬ (1 + finWEdge d B + b.1 - 1 < finWEdge d B) by omega]
        rw [scEval_share_left _ _ _ _ (by dsimp only; omega),
          scEval_share_right _ _ _ _ (by dsimp only; omega),
          scEval_share_right _ _ _ _ (by dsimp only; omega)]
        have hite : ∀ (p q a1 a2 b1 b2 : Bool), p = q → a1 = a2 → b1 = b2 →
            (if p = true then a1 else b1) = (if q = true then a2 else b2) := by
          rintro p _ a1 _ b1 _ rfl rfl rfl; rfl
        refine hite _ _ _ _ _ _ ?_ ?_ ?_
        · dsimp only; rw [scEval_pipe, scEval_xor1]
          simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        · congr 1; ext; dsimp only; omega
        · have hsub1 : 1 + finWEdge d B + b.1 - 1 - finWEdge d B = b.1 := by omega
          simp only [hsub1]
          congr 1; ext; dsimp only; omega
    have hne_iff : c ≠ r₀ ↔ finSumFinEquiv.symm c ≠ root := by
      dsimp only [r₀]; exact ⟨fun h h' => h (by rw [← h', Equiv.apply_symm_apply]),
        fun h h' => h (by rw [h', Equiv.symm_apply_apply])⟩
    by_cases hin : (!(decide (c = r₀)) && bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v)) = true
    · have hc_ne : c ≠ r₀ := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hin; exact hin.1
      have htr_cv : bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true := by
        simp only [Bool.and_eq_true] at hin; exact hin.2
      have hvc : isValid (finSumFinEquiv.symm c) := (hv_reach c).2 htr_cv
      have hc_dist := (hspt_gs c hvc).1
      have hw_c := hedgeWeight_ev c hvc hc_ne
      have hwb_pos : 0 < sptW (m + m) := by dsimp [sptW]; omega
      have hbit_c : bipDist P root (finSumFinEquiv.symm c) % 2 =
          if scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + c.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left c.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩ then 1 else 0 := by
        rw [← hc_dist, bitsToNat_bit0 hwb_pos]; simp only [add_zero]
      have hbit_v : bipDist P root (finSumFinEquiv.symm v) % 2 =
          if scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left v.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩ then 1 else 0 := by
        rw [← hv_dist, bitsToNat_bit0 hwb_pos]; simp only [add_zero]
      have hpar_iff : xor
          (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + c.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left c.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩)
          (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left v.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩) = true ↔
          bipDist P root (finSumFinEquiv.symm c) % 2 ≠ bipDist P root (finSumFinEquiv.symm v) % 2 := by
        rw [hbit_c, hbit_v]
        cases scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + c.1 * sptW (m + m), _⟩ <;>
        cases scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m), _⟩ <;>
        decide
      by_cases hdiff : xor
          (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + c.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left c.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩)
          (scEval (finGraphAndSptSC d m B hm0) x ⟨finGraphOut d m B + 2 + (m + m) + v.1 * sptW (m + m), by
            have hProd := mul_add_lt_mul_left v.2 hwb_pos
            dsimp only [finGsOut, sparseSptOut] at hProd ⊢; omega⟩) = true
      · have hne_par := hpar_iff.mp hdiff
        have hN : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 false v c) x b) =
            (fun b : Fin (finWEdge d B) => scEval (finEdgeWeightsSC d m B hm0) x
              ⟨c.1 * (2 * finWEdge d B) + b.1, mul_add_lt_mul_left c.2 (by omega)⟩) := by
          funext b; rw [hcell_bits false b, if_pos hin]; simp only [hdiff, ↓reduceIte, Bool.false_eq_true]
        have hD : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 true v c) x b) =
            (fun b : Fin (finWEdge d B) => scEval (finEdgeWeightsSC d m B hm0) x
              ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
                by have := mul_add_lt_mul_left c.2 (by omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩) := by
          funext b; rw [hcell_bits true b, if_pos hin]; simp only [hdiff, ↓reduceIte]; congr 1; ext; dsimp only; omega
        dsimp only [numFac, denFac]
        rw [if_neg (by intro h; exact hne_par h.2.2), if_pos ⟨hne_iff.mp hc_ne, htr_cv, hne_par⟩, hN, hD]
        exact ⟨by rw [mul_one, hw_c.1, mul_comm], hw_c.2.1⟩
      · have heq_par : bipDist P root (finSumFinEquiv.symm c) % 2 = bipDist P root (finSumFinEquiv.symm v) % 2 :=
          by_contra fun h => hdiff (hpar_iff.mpr h)
        have hN : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 false v c) x b) =
            (fun b : Fin (finWEdge d B) => scEval (finEdgeWeightsSC d m B hm0) x
              ⟨c.1 * (2 * finWEdge d B) + finWEdge d B + b.1,
                by have := mul_add_lt_mul_left c.2 (by omega : finWEdge d B + b.1 < 2 * finWEdge d B); omega⟩) := by
          funext b; rw [hcell_bits false b, if_pos hin]; simp only [hdiff, ↓reduceIte, Bool.false_eq_true]; congr 1; ext; dsimp only; omega
        have hD : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 true v c) x b) =
            (fun b : Fin (finWEdge d B) => scEval (finEdgeWeightsSC d m B hm0) x
              ⟨c.1 * (2 * finWEdge d B) + b.1, mul_add_lt_mul_left c.2 (by omega)⟩) := by
          funext b; rw [hcell_bits true b, if_pos hin]; simp only [hdiff, ↓reduceIte, Bool.false_eq_true]
        dsimp only [numFac, denFac]
        rw [if_pos ⟨hne_iff.mp hc_ne, htr_cv, heq_par⟩, if_neg (by intro h; exact h.2.2 heq_par), hN, hD]
        exact ⟨by rw [one_mul, hw_c.1], hw_c.2.2⟩
    · have hnot : ¬ (finSumFinEquiv.symm c ≠ root ∧ bipTreeReach P root (finSumFinEquiv.symm c) (finSumFinEquiv.symm v) = true) := by
        rintro ⟨h1, h2⟩; apply hin
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hne_iff.mpr h1, h2⟩
      have hN : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 false v c) x b) =
          (fun b : Fin (finWEdge d B) => decide (b.1 = 0)) := funext fun b => by rw [hcell_bits false b, if_neg hin]
      have hD : (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 true v c) x b) =
          (fun b : Fin (finWEdge d B) => decide (b.1 = 0)) := funext fun b => by rw [hcell_bits true b, if_neg hin]
      dsimp only [numFac, denFac]
      rw [if_neg (fun h => hnot ⟨h.1, h.2.1⟩), if_neg (fun h => hnot ⟨h.1, h.2.1⟩), hN, hD,
        bitsToInt_one_const_fin _ hwE_ge2]
      exact ⟨by norm_num, by norm_num⟩
  -- Multiply across all c : Fin (m + m) via iterMulCircuit_correct_and_uniform.1
  have hmax_eq : max ((m + m) * finWEdge d B) 2 = finWScale d m B := by
    have hmul : (m + m) * finWEdge d B = finWScale d m B := by dsimp [finWScale]; ring
    rw [hmul]; exact max_eq_left (by dsimp [finWScale, finWEdge, finWT, finWInt]; nlinarith)
  have hside_ev : ∀ swapPar : Bool,
      bitsToInt (fun b : Fin (finWScale d m B) => scEval (finVertexScaleSideSC d m B hm0 swapPar v) x b) =
        ∏ c : Fin (m + m), bitsToInt (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 swapPar v c) x b) := by
    intro swapPar
    let facIn : Fin ((m + m) * finWEdge d B) → Bool := fun k => scEval (finFactorsSC d m B hm0 swapPar v) x k
    have him := iterMulCircuit_correct_and_uniform.1 (m + m) (finWEdge d B) facIn hwE_ge2
    have hcongr : bitsToInt (fun b : Fin (finWScale d m B) => scEval (finVertexScaleSideSC d m B hm0 swapPar v) x b) =
        bitsToInt ((iterMulCircuit (m + m) (finWEdge d B)).eval
          (fun i => facIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (iterMulCircuit_numInputs (m + m) (finWEdge d B))⟩)) := by
      refine bitsToInt_congr (by rw [iterMulCircuit_numOutputs, hmax_eq]) _ _ fun k hk1 hk2 => ?_
      dsimp only [finVertexScaleSideSC]
      rw [scEval_pipeDirect, scEval_wire, scEval_pipeDirect, scEval_of]
    rw [hcongr, him]
    refine Finset.prod_congr rfl fun c _ => ?_
    congr 1; funext b
    dsimp only [facIn, finFactorsSC]
    exact scEval_array_w hwE_pos (finFactorCellSC d m B hm0 swapPar v) x c b
  have hnum_slot : bitsToInt (fun b : Fin (finWScale d m B) =>
      scEval (finEdgeScalesSC d m B hm0) x ⟨v.1 * (2 * finWScale d m B) + b.1,
        mul_add_lt_mul_left v.2 (by dsimp [finWScale]; omega)⟩) =
      ∏ c : Fin (m + m), bitsToInt (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 false v c) x b) := by
    rw [← hside_ev false]; congr 1; funext b
    dsimp only [finEdgeScalesSC]
    have h1 := scEval_array_w (by dsimp [finWScale, finWEdge, finWT, finWInt]; nlinarith : 0 < 2 * finWScale d m B)
      (finVertexScaleSC d m B hm0) x v ⟨b.1, by omega⟩
    dsimp only [finVertexScaleSC] at h1
    rw [scEval_castOut, scEval_share_left _ _ _ _ b.2] at h1
    exact h1
  have hden_slot : bitsToInt (fun b : Fin (finWScale d m B) =>
      scEval (finEdgeScalesSC d m B hm0) x ⟨v.1 * (2 * finWScale d m B) + finWScale d m B + b.1,
        by have := mul_add_lt_mul_left v.2 (by omega : finWScale d m B + b.1 < 2 * finWScale d m B); omega⟩) =
      ∏ c : Fin (m + m), bitsToInt (fun b : Fin (finWEdge d B) => scEval (finFactorCellSC d m B hm0 true v c) x b) := by
    rw [← hside_ev true]; congr 1; funext b
    dsimp only [finEdgeScalesSC]
    have h1 := scEval_array_w (by dsimp [finWScale, finWEdge, finWT, finWInt]; nlinarith : 0 < 2 * finWScale d m B)
      (finVertexScaleSC d m B hm0) x v ⟨finWScale d m B + b.1, by omega⟩
    dsimp only [finVertexScaleSC] at h1
    rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega)] at h1
    simp only [Nat.add_sub_cancel_left] at h1
    convert h1 using 2; ext; dsimp only; omega
  have htreeNum_eq : treeScaleNum P root (finSumFinEquiv.symm v) = ∏ c : Fin (m + m), numFac c := by
    dsimp only [treeScaleNum, numFac]
    rw [finBipVerts_eq m, List.map_map, list_prod_finRange]; rfl
  have htreeDen_eq : treeScaleDen P root (finSumFinEquiv.symm v) = ∏ c : Fin (m + m), denFac c := by
    dsimp only [treeScaleDen, denFac]
    rw [finBipVerts_eq m, List.map_map, list_prod_finRange]; rfl
  rw [hnum_slot, hden_slot, htreeNum_eq, htreeDen_eq]
  push_cast
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun c _ => (hfac_rel c).2⟩
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => (hfac_rel c).1

private lemma finMainSC_eval
    (d m B : ℕ) (hd2 : 2 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) (hm0 : m ≠ 0)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (hirr : IsIrreducibleAct (ratGenSet P))
    (x : Fin (finNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B (by omega) hm hB P).1
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      have hk := k.2; dsimp only [finNi] at hk; omega)) :
    letI : NeZero d := ⟨by omega⟩
    scEval (finMainSC d m B hm0) x ⟨0, by decide⟩ = testFiniteIfIrreducible P := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨root, hroot, hQ_pos, hD_ne, hcol_gs, hrow_gs, hTnum_gs, hTden_gs, hArc_gs,
    hsparse_gs, hhasRoot_gs, _, hspt_gs⟩ :=
    finGraphAndSptSC_eval d m B hd2 hm hB hm0 P hvalid hbnd hirr x hx
  have hscales := finEdgeScalesSC_eval d m B hd2 hm hB hm0 P hvalid hbnd hirr x hx root hroot
  let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
  let Ddiag (i : Fin m) : ℤ :=
    if isIdMat (P i) then 1
    else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hwT_ge1 : 1 ≤ finWT d B := by dsimp [finWT, finWInt]; omega
  have hwS_ge : finWT d B + 1 ≤ finWScale d m B := by
    dsimp [finWScale, finWEdge, finWT, finWInt]; nlinarith
  have hwS_ge2 : 2 ≤ finWScale d m B := by dsimp [finWScale, finWEdge, finWT, finWInt]; nlinarith
  have hwS_pos : 0 < finWScale d m B := by omega
  have hD_rat : ∀ i : Fin m, (Ddiag i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.mpr (hD_ne i)
  have hQ_rat : ∀ j : Fin m, (Q j : ℚ) ≠ 0 := fun j =>
    Int.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (hQ_pos j)))
  have hcol_nonid : ∀ j : Fin m, isColRepAll P j = true → isIdMat (P j) = false := fun j hj => by
    simp only [isColRepAll, isColRep, Bool.and_eq_true, Bool.not_eq_true'] at hj; exact hj.1
  have hrow_nonid : ∀ i : Fin m, isRowRepAll P i = true → isIdMat (P i) = false := fun i hi => by
    simp only [isRowRepAll, isRowRep, Bool.and_eq_true, Bool.not_eq_true'] at hi; exact hi.1
  have habsScale_num : ∀ ji : Fin (m * m),
      let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
      let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
      (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 false ji) x b) : ℚ) =
        |(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j| := by
    intro ji
    let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
    let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
    have h1 : bitsToInt (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 false ji) x b) =
        ((bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩)).natAbs : ℤ) := by
      let vBits : Fin (finWT d B) → Bool := fun b =>
        scEval (finGraphAndSptSC d m B hm0) x
          ⟨m + m + finTNumOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGsOut, finGraphOut, clearDenomOut, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
      have hfn : (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 false ji) x b) =
          (fun b : Fin (finWScale d m B) =>
            if h : b.1 < finWT d B then
              (absTwosCircuit (finWT d B)).eval
                (fun k => vBits ⟨k.1, Nat.lt_of_lt_of_eq k.2 (absTwosCircuit_numInputs (finWT d B))⟩)
                ⟨b.1, Nat.lt_of_lt_of_eq h (absTwosCircuit_numOutputs (finWT d B)).symm⟩
            else false) := by
        funext b; dsimp only [finAbsEntryScaleSC]
        rw [scEval_pipeDirect, scEval_of, zeroExtendCircuit_eval]
        by_cases h : b.1 < finWT d B
        · rw [dif_pos h, dif_pos h, scEval_pipe, scEval_of]
          exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => by simp only [Bool.false_eq_true, ↓reduceIte]; rfl) _ _ rfl
        · rw [dif_neg h, dif_neg h]
      rw [hfn]; exact zeroExtend_absTwos_bitsToInt (finWT d B) (finWScale d m B) hwT_ge1 hwS_ge vBits
    dsimp only; rw [h1]
    have habs_q : ∀ z : ℤ, ((z.natAbs : ℤ) : ℚ) = |(z : ℚ)| := fun z => by rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [habs_q, hTnum_gs i j, abs_mul]
  have habsScale_den : ∀ ji : Fin (m * m),
      let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
      let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
      (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 true ji) x b) : ℚ) =
        |(Ddiag i : ℚ) * (Q j : ℚ)| := by
    intro ji
    let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
    let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
    have h1 : bitsToInt (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 true ji) x b) =
        ((bitsToInt (fun b : Fin (finWT d B) =>
          scEval (finGraphAndSptSC d m B hm0) x
            ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩)).natAbs : ℤ) := by
      let vBits : Fin (finWT d B) → Bool := fun b =>
        scEval (finGraphAndSptSC d m B hm0) x
          ⟨m + m + finTDenOff d m B + (i.1 * m + j.1) * finWT d B + b.1, by
            have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [finGsOut, finGraphOut, clearDenomOut, finTDenOff, finTNumOff, finWT, finWInt] at hProd ⊢; omega⟩
      have hfn : (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 true ji) x b) =
          (fun b : Fin (finWScale d m B) =>
            if h : b.1 < finWT d B then
              (absTwosCircuit (finWT d B)).eval
                (fun k => vBits ⟨k.1, Nat.lt_of_lt_of_eq k.2 (absTwosCircuit_numInputs (finWT d B))⟩)
                ⟨b.1, Nat.lt_of_lt_of_eq h (absTwosCircuit_numOutputs (finWT d B)).symm⟩
            else false) := by
        funext b; dsimp only [finAbsEntryScaleSC]
        rw [scEval_pipeDirect, scEval_of, zeroExtendCircuit_eval]
        by_cases h : b.1 < finWT d B
        · rw [dif_pos h, dif_pos h, scEval_pipe, scEval_of]
          exact boolCircuit_eval_congr rfl _ _ (fun _ _ _ => by simp only [↓reduceIte]; rfl) _ _ rfl
        · rw [dif_neg h, dif_neg h]
      rw [hfn]; exact zeroExtend_absTwos_bitsToInt (finWT d B) (finWScale d m B) hwT_ge1 hwS_ge vBits
    dsimp only; rw [h1]
    have habs_q : ∀ z : ℤ, ((z.natAbs : ℤ) : ℚ) = |(z : ℚ)| := fun z => by rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [habs_q, hTden_gs i j, Int.cast_mul]
  have hsideProd_ev : ∀ (useDen : Bool) (ji : Fin (m * m)),
      let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
      let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
      let sOff := if useDen then finWScale d m B else 0
      bitsToInt (fun b : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 useDen ji) x b) =
        bitsToInt (fun b : Fin (finWScale d m B) =>
          scEval (finEdgeScalesSC d m B hm0) x ⟨j.1 * (2 * finWScale d m B) + sOff + b.1, by
            have := mul_add_lt_mul_left (by omega : j.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * finWScale d m B)
            omega⟩) *
        bitsToInt (fun b : Fin (finWScale d m B) =>
          scEval (finEdgeScalesSC d m B hm0) x ⟨(m + i.1) * (2 * finWScale d m B) + sOff + b.1, by
            have := mul_add_lt_mul_left (by omega : m + i.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * finWScale d m B)
            omega⟩) *
        bitsToInt (fun b : Fin (finWScale d m B) => scEval (finAbsEntryScaleSC d m B hm0 useDen ji) x b) := by
    intro useDen ji
    let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
    let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
    let sOff := if useDen then finWScale d m B else 0
    let wS := finWScale d m B
    let scOut := (m + m) * (2 * wS)
    let mulIn : Fin (3 * wS) → Bool := fun b =>
      scEval (scShare (finEdgeScalesSC d m B hm0) (finAbsEntryScaleSC d m B hm0 useDen ji)) x
        (let idx := b.1 / wS; let bit := b.1 % wS; have hbit : bit < wS := Nat.mod_lt _ hwS_pos
         if idx = 0 then
           have := mul_add_lt_mul_left (by omega : j.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + bit < 2 * wS)
           ⟨j.1 * (2 * wS) + sOff + bit, by dsimp only [scOut, sOff, wS] at this ⊢; omega⟩
         else if idx = 1 then
           have := mul_add_lt_mul_left (by omega : m + i.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + bit < 2 * wS)
           ⟨(m + i.1) * (2 * wS) + sOff + bit, by dsimp only [scOut, sOff, wS] at this ⊢; omega⟩
         else ⟨scOut + bit, by dsimp only [scOut, wS] at hbit ⊢; omega⟩)
    have him := iterMulCircuit_correct_and_uniform.1 3 wS mulIn hwS_ge2
    have hcongr : bitsToInt (fun b : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 useDen ji) x b) =
        bitsToInt ((iterMulCircuit 3 wS).eval (fun k => mulIn ⟨k.1, Nat.lt_of_lt_of_eq k.2 (iterMulCircuit_numInputs 3 wS)⟩)) := by
      refine bitsToInt_congr (iterMulCircuit_numOutputs 3 wS).symm _ _ fun k hk1 hk2 => ?_
      dsimp only [finEdgeSideProdSC]; rw [scEval_pipe, scEval_of]
    dsimp only; rw [hcongr, him, Fin.prod_univ_three]
    have h0 : (fun b : Fin wS => mulIn ⟨0 * wS + b.1, mul_add_lt_mul_left (by decide : 0 < 3) b.2⟩) =
        (fun b : Fin wS => scEval (finEdgeScalesSC d m B hm0) x ⟨j.1 * (2 * wS) + sOff + b.1, by
          have := mul_add_lt_mul_left (by omega : j.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * wS)
          dsimp only [sOff, wS] at this ⊢; omega⟩) := by
      funext b; dsimp only [mulIn]
      have hd0 : (0 * wS + b.1) / wS = 0 := by simp [Nat.div_eq_of_lt b.2]
      have hm0' : (0 * wS + b.1) % wS = b.1 := by simp [Nat.mod_eq_of_lt b.2]
      simp only [hd0, hm0', ↓reduceIte]
      rw [scEval_share_left _ _ _ _ (by
        have := mul_add_lt_mul_left (by omega : j.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * wS)
        dsimp only [scOut, sOff, wS] at this ⊢; omega)]
    have h1 : (fun b : Fin wS => mulIn ⟨1 * wS + b.1, mul_add_lt_mul_left (by decide : 1 < 3) b.2⟩) =
        (fun b : Fin wS => scEval (finEdgeScalesSC d m B hm0) x ⟨(m + i.1) * (2 * wS) + sOff + b.1, by
          have := mul_add_lt_mul_left (by omega : m + i.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * wS)
          dsimp only [sOff, wS] at this ⊢; omega⟩) := by
      funext b; dsimp only [mulIn]
      have hd1 : (1 * wS + b.1) / wS = 1 := by
        rw [one_mul, Nat.add_comm, Nat.add_div_right _ hwS_pos, Nat.div_eq_of_lt b.2]
      have hm1 : (1 * wS + b.1) % wS = b.1 := by
        rw [one_mul, Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      simp only [hd1, hm1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [scEval_share_left _ _ _ _ (by
        have := mul_add_lt_mul_left (by omega : m + i.1 < m + m) (by dsimp [sOff]; split_ifs <;> omega : sOff + b.1 < 2 * wS)
        dsimp only [scOut, sOff, wS] at this ⊢; omega)]
    have h2 : (fun b : Fin wS => mulIn ⟨2 * wS + b.1, mul_add_lt_mul_left (by decide : 2 < 3) b.2⟩) =
        (fun b : Fin wS => scEval (finAbsEntryScaleSC d m B hm0 useDen ji) x b) := by
      funext b; dsimp only [mulIn]
      have hd2' : (2 * wS + b.1) / wS = 2 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hwS_pos, Nat.div_eq_of_lt b.2, zero_add]
      have hm2' : (2 * wS + b.1) % wS = b.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
      simp only [hd2', hm2', show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      rw [scEval_share_right _ _ _ _ (by dsimp only [scOut, wS]; omega)]
      congr 1; ext; dsimp only [scOut, wS]; omega
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]; rfl
  have hallEdges_ev : scEval (finAllEdgesOkSC d m B hm0) x ⟨0, by decide⟩ = allEdgesUnitScaled P := by
    apply Bool.eq_iff_iff.mpr
    dsimp only [finAllEdgesOkSC, allEdgesUnitScaled]
    rw [hroot, scEval_pipeDirect, scEval_treeAnd]
    simp only [decide_eq_true_eq]
    have hcell_iff : ∀ ji : Fin (m * m),
        let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
        let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
        scEval (finEdgeCheckCellSC d m B hm0 ji) x ⟨0, by decide⟩ = true ↔
          (isColRepAll P j = true → isRowRepAll P i = true → contactArray P i j ≠ 0 →
            treeScaleNum P root (Sum.inl j) * treeScaleNum P root (Sum.inr i) * |contactArray P i j| =
              treeScaleDen P root (Sum.inl j) * treeScaleDen P root (Sum.inr i)) := by
      intro ji
      let j : Fin m := ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩
      let i : Fin m := ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩
      dsimp only [finEdgeCheckCellSC]
      rw [scEval_pipeDirect, scEval_or1, Bool.or_eq_true, scEval_castOut, scEval_castOut]
      rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
      simp only [Nat.sub_self, scEval_pipeDirect, scEval_not1]
      have hisEdge_iff : ∀ (w : Fin 3 → Fin (finGsOut d m B)),
          (w ⟨0, by decide⟩).1 = j.1 →
          (w ⟨1, by decide⟩).1 = m + i.1 →
          (w ⟨2, by decide⟩).1 = m + m + finArcOff d m B + i.1 * m + j.1 →
          (scEval (scPipe (finGraphAndSptSC d m B hm0)
            (scOf (balancedBoolTreeCircuit 3 false) (balancedBoolTreeCircuit_numInputs 3 false)
              (balancedBoolTreeCircuit_numOutputs 3 false)) w)
            x ⟨0, by decide⟩ = true ↔
          (isColRepAll P j = true ∧ isRowRepAll P i = true ∧ contactArray P i j ≠ 0)) := by
        intro w hw0 hw1 hw2
        rw [scEval_pipe, scEval_treeAnd]
        have he0 : scEval (finGraphAndSptSC d m B hm0) x (w ⟨0, by decide⟩) = isColRepAll P j := by
          have h := hcol_gs j; convert h using 2; exact Fin.ext hw0
        have he1 : scEval (finGraphAndSptSC d m B hm0) x (w ⟨1, by decide⟩) = isRowRepAll P i := by
          have h := hrow_gs i; convert h using 2; exact Fin.ext hw1
        have he2 : scEval (finGraphAndSptSC d m B hm0) x (w ⟨2, by decide⟩) = contactArc P i j := by
          have h := hArc_gs i j; convert h using 2; exact Fin.ext hw2
        constructor
        · intro h
          have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩; have h2 := h ⟨2, by decide⟩
          rw [he0] at h0; rw [he1] at h1; rw [he2] at h2
          simp only [contactArc, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact ⟨h0, h1, h2.2⟩
        · rintro ⟨h0, h1, h2⟩ k
          have h0_nz := hcol_nonid j h0; have h1_nz := hrow_nonid i h1
          fin_cases k
          · rw [he0, h0]
          · rw [he1, h1]
          · rw [he2]; simp only [contactArc, h0_nz, h1_nz, Bool.not_false, Bool.true_and, decide_eq_true h2]
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hisEdge_iff]
      rotate_left 1
      · rfl
      · rfl
      · rfl
      rw [scEval_eqBits_int (finWProd3 d m B) (by dsimp [finWProd3]; omega)]
      have hL_eq : bitsToInt (fun k : Fin (finWProd3 d m B) =>
          scEval (scCastOut (two_mul (finWProd3 d m B)).symm
            (scShare (finEdgeSideProdSC d m B hm0 false ji) (finEdgeSideProdSC d m B hm0 true ji)))
            x ⟨k.1, by omega⟩) =
          bitsToInt (fun k : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 false ji) x k) := by
        congr 1; funext k; rw [scEval_castOut, scEval_share_left _ _ _ _ k.2]
      have hR_eq : bitsToInt (fun k : Fin (finWProd3 d m B) =>
          scEval (scCastOut (two_mul (finWProd3 d m B)).symm
            (scShare (finEdgeSideProdSC d m B hm0 false ji) (finEdgeSideProdSC d m B hm0 true ji)))
            x ⟨finWProd3 d m B + k.1, by omega⟩) =
          bitsToInt (fun k : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 true ji) x k) := by
        congr 1; funext k; rw [scEval_castOut, scEval_share_right _ _ _ _ (by dsimp only; omega)]
        simp only [Nat.add_sub_cancel_left]
      rw [hL_eq, hR_eq]
      by_cases hedge : isColRepAll P j = true ∧ isRowRepAll P i = true ∧ contactArray P i j ≠ 0
      · rcases hedge with ⟨hj_col, hi_row, hT_ne⟩
        have hL_false : ¬ (isColRepAll P j = true ∧ isRowRepAll P i = true ∧ contactArray P i j ≠ 0) ↔ False :=
          iff_false_intro (not_not.mpr ⟨hj_col, hi_row, hT_ne⟩)
        rw [hL_false, false_or]
        refine Iff.trans ?_ ⟨fun h _ _ _ => h, fun h => h hj_col hi_row hT_ne⟩
        let vj : Fin (m + m) := ⟨j.1, by omega⟩
        let vi : Fin (m + m) := ⟨m + i.1, by omega⟩
        have hvj_symm : finSumFinEquiv.symm vj = Sum.inl j := finSumFinEquiv_symm_of_lt vj j.2
        have hvi_symm : finSumFinEquiv.symm vi = Sum.inr i := by
          have := finSumFinEquiv_symm_of_ge vi (by dsimp [vi]; omega)
          simpa only [vi, Nat.add_sub_cancel_left] using this
        have hvj_val : (∃ j', finSumFinEquiv.symm vj = Sum.inl j' ∧ isColRepAll P j' = true) ∨
            (∃ i', finSumFinEquiv.symm vj = Sum.inr i' ∧ isRowRepAll P i' = true) := Or.inl ⟨j, hvj_symm, hj_col⟩
        have hvi_val : (∃ j', finSumFinEquiv.symm vi = Sum.inl j' ∧ isColRepAll P j' = true) ∨
            (∃ i', finSumFinEquiv.symm vi = Sum.inr i' ∧ isRowRepAll P i' = true) := Or.inr ⟨i, hvi_symm, hi_row⟩
        obtain ⟨hsj_rel, hsj_den_ne⟩ := hscales vj hvj_val
        obtain ⟨hsi_rel, hsi_den_ne⟩ := hscales vi hvi_val
        have htDenJ_ne : treeScaleDen P root (Sum.inl j) ≠ 0 := by rw [← hvj_symm]; exact (hspt_gs vj hvj_val).2.1
        have htDenI_ne : treeScaleDen P root (Sum.inr i) ≠ 0 := by rw [← hvi_symm]; exact (hspt_gs vi hvi_val).2.1
        rw [hvj_symm] at hsj_rel; rw [hvi_symm] at hsi_rel
        have hDQ_ne : |(Ddiag i : ℚ) * (Q j : ℚ)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero (hD_rat i) (hQ_rat j))
        have hLHS_rat : (bitsToInt (fun k : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 false ji) x k) : ℚ) =
            (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
              ⟨vj.1 * (2 * finWScale d m B) + b.1, mul_add_lt_mul_left vj.2 (by dsimp [finWScale]; omega)⟩) : ℚ) *
            (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
              ⟨vi.1 * (2 * finWScale d m B) + b.1, mul_add_lt_mul_left vi.2 (by dsimp [finWScale]; omega)⟩) : ℚ) *
            (|(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j|) := by
          rw [hsideProd_ev false ji]; push_cast; rw [habsScale_num ji]; simp only [add_zero]; rfl
        have hRHS_rat : (bitsToInt (fun k : Fin (finWProd3 d m B) => scEval (finEdgeSideProdSC d m B hm0 true ji) x k) : ℚ) =
            (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
              ⟨vj.1 * (2 * finWScale d m B) + finWScale d m B + b.1,
                by have := mul_add_lt_mul_left vj.2 (by omega : finWScale d m B + b.1 < 2 * finWScale d m B); omega⟩) : ℚ) *
            (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
              ⟨vi.1 * (2 * finWScale d m B) + finWScale d m B + b.1,
                by have := mul_add_lt_mul_left vi.2 (by omega : finWScale d m B + b.1 < 2 * finWScale d m B); omega⟩) : ℚ) *
            |(Ddiag i : ℚ) * (Q j : ℚ)| := by
          rw [hsideProd_ev true ji]; push_cast; rw [habsScale_den ji]; simp only [↓reduceIte]; rfl
        set sNj : ℚ := (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
          ⟨vj.1 * (2 * finWScale d m B) + b.1, mul_add_lt_mul_left vj.2 (by dsimp [finWScale]; omega)⟩) : ℚ)
        set sDj : ℚ := (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
          ⟨vj.1 * (2 * finWScale d m B) + finWScale d m B + b.1,
            by have := mul_add_lt_mul_left vj.2 (by omega : finWScale d m B + b.1 < 2 * finWScale d m B); omega⟩) : ℚ)
        set sNi : ℚ := (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
          ⟨vi.1 * (2 * finWScale d m B) + b.1, mul_add_lt_mul_left vi.2 (by dsimp [finWScale]; omega)⟩) : ℚ)
        set sDi : ℚ := (bitsToInt (fun b : Fin (finWScale d m B) => scEval (finEdgeScalesSC d m B hm0) x
          ⟨vi.1 * (2 * finWScale d m B) + finWScale d m B + b.1,
            by have := mul_add_lt_mul_left vi.2 (by omega : finWScale d m B + b.1 < 2 * finWScale d m B); omega⟩) : ℚ)
        rw [← Int.cast_inj (α := ℚ), hLHS_rat, hRHS_rat]
        have hmul_id : (sNj * sNi * (|(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j|)) *
            (treeScaleDen P root (Sum.inl j) * treeScaleDen P root (Sum.inr i)) =
            (sDj * sDi * |(Ddiag i : ℚ) * (Q j : ℚ)|) *
            (treeScaleNum P root (Sum.inl j) * treeScaleNum P root (Sum.inr i) * |contactArray P i j|) := by
          calc (sNj * sNi * (|(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j|)) *
              (treeScaleDen P root (Sum.inl j) * treeScaleDen P root (Sum.inr i))
              = (sNj * treeScaleDen P root (Sum.inl j)) * (sNi * treeScaleDen P root (Sum.inr i)) *
                (|(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j|) := by ring
            _ = (treeScaleNum P root (Sum.inl j) * sDj) * (treeScaleNum P root (Sum.inr i) * sDi) *
                (|(Ddiag i : ℚ) * (Q j : ℚ)| * |contactArray P i j|) := by rw [hsj_rel, hsi_rel]
            _ = (sDj * sDi * |(Ddiag i : ℚ) * (Q j : ℚ)|) *
                (treeScaleNum P root (Sum.inl j) * treeScaleNum P root (Sum.inr i) * |contactArray P i j|) := by ring
        have hnz1 : treeScaleDen P root (Sum.inl j) * treeScaleDen P root (Sum.inr i) ≠ 0 :=
          mul_ne_zero htDenJ_ne htDenI_ne
        have hnz2 : sDj * sDi * |(Ddiag i : ℚ) * (Q j : ℚ)| ≠ 0 :=
          mul_ne_zero (mul_ne_zero hsj_den_ne hsi_den_ne) hDQ_ne
        constructor
        · intro heq
          apply mul_left_cancel₀ hnz2
          rw [← hmul_id, heq]
        · intro heq
          apply mul_right_cancel₀ hnz1
          rw [hmul_id, heq]
      · simp only [hedge, not_false_eq_true, true_or, true_iff]
        intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hedge
    constructor
    · intro h j i hj hi hT
      let ji : Fin (m * m) := ⟨j.1 * m + i.1, mul_add_lt_mul_left j.2 i.2⟩
      have hdiv : ji.1 / m = j.1 := by
        dsimp only [ji]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.2, zero_add]
      have hmod : ji.1 % m = i.1 := by
        dsimp only [ji]; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      have hji := h ji
      rw [scEval_castOut, scEval_array_one] at hji
      have hres := (hcell_iff ji).mp hji
      have hj_eq : (⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩ : Fin m) = j := Fin.ext hdiv
      have hi_eq : (⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = i := Fin.ext hmod
      rw [hj_eq, hi_eq] at hres
      exact hres hj hi hT
    · intro h ji
      rw [scEval_castOut, scEval_array_one]
      exact (hcell_iff ji).mpr (h ⟨ji.1 / m, div_lt_of_lt_mul_left ji.2⟩ ⟨ji.1 % m, Nat.mod_lt _ hm_pos⟩)
  dsimp only [finMainSC, testFiniteIfIrreducible]
  have hd_ne1 : d ≠ 1 := by omega
  rw [if_neg hd_ne1, scEval_pipeDirect, scEval_or1, scEval_castOut, scEval_castOut]
  rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
  simp only [Nat.sub_self, scEval_pipeDirect, scEval_not1, scEval_and1, scEval_castOut]
  rw [scEval_share_left _ _ _ _ (by decide), scEval_share_right _ _ _ _ (by decide)]
  simp only [Nat.sub_self, scEval_pipeDirect, scEval_wire, hhasRoot_gs, hsparse_gs, hallEdges_ev]
  rfl

/-- Correctness, polynomial size, `O(log² N)` depth, and parameterized logspace uniformity for
`schemaTestFiniteIfIrreducibleCircuit` on irreducible inputs (without any finiteness promise).
*Proof hint*: Show the cleared-denominator integer tree scale `(clearedNum, clearedDen)` satisfies
`clearedNum / clearedDen = treeScaleNum / treeScaleDen`, combine
`clearDenomStageCircuit_correct_and_uniform`, `shortestPathTreeCircuit_correct_and_uniform`, and
`iterMulCircuit_correct_and_uniform`, and relate to `testFiniteIfIrreducible`. -/
lemma schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform :
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (hirr : IsIrreducibleAct (ratGenSet P))
      (x : Fin (m * d * d * (2 * B + 1)) → Bool),
      (∀ k, x k = (encodePayload d m B P)[k.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        simp only [encodeRatInput, encLen, List.length_append] at hlen
        omega)) →
      letI : NeZero d := ⟨by omega⟩
      let N := encLen d m B
      (schemaTestFiniteIfIrreducibleCircuit N d m B).eval
        (fun k => x ⟨k.1,
          Nat.lt_of_lt_of_eq k.2 (schemaTestFiniteIfIrreducibleCircuit_numInputs N d m B)⟩)
        ⟨0, by simp⟩ = testFiniteIfIrreducible P) ∧
    HasParamDirectCircuitGen 3
      (fun N p => schemaTestFiniteIfIrreducibleCircuit N (p 0) (p 1) (p 2)) ∧
    (∃ pS : Polynomial ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestFiniteIfIrreducibleCircuit N d m B).size ≤ pS.eval N) ∧
    (∃ dS : ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaTestFiniteIfIrreducibleCircuit N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) := by
  refine ⟨?_, schemaTestFiniteIfIrreducibleCircuit_gen_3,
    schemaTestFiniteIfIrreducibleCircuit_size, schemaTestFiniteIfIrreducibleCircuit_depth⟩
  intro d m B hd hm hB P hvalid hbnd hirr x hx
  let _ : NeZero d := ⟨by omega⟩
  have hsc : (schemaTestFiniteIfIrreducibleCircuit (encLen d m B) d m B).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaTestFiniteIfIrreducibleCircuit_numInputs (encLen d m B) d m B)⟩)
      ⟨0, by simp⟩ = scEval (schemaTestFiniteIfIrreducibleSC (encLen d m B) d m B) x ⟨0, by decide⟩ := rfl
  dsimp only
  rw [hsc]
  dsimp only [schemaTestFiniteIfIrreducibleSC]
  by_cases hd1 : d = 1
  · simp only [hd1, ↓reduceIte, scEval_const, testFiniteIfIrreducible]
  · have hm0 : m ≠ 0 := by omega
    have hb0 : B ≠ 0 := by omega
    simp only [hd1, hm0, hb0, ↓reduceIte, ↓reduceDIte]
    exact finMainSC_eval d m B (by omega) hm hB hm0 P hvalid hbnd hirr x hx


end RealCorankOneMonoids

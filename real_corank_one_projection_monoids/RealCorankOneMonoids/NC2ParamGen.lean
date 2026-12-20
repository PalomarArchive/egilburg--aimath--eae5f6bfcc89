module

public import RealCorankOneMonoids.NC2Gadgets

@[expose] public section


set_option autoImplicit false

namespace RealCorankOneMonoids

/-! ### Generic `HasParamDirectCircuitGen` Substitution & Parametric Generators

1. `hasParamDirectCircuitGen_substN_zero`: lifts any `HasParamDirectCircuitGen 0 C`
   (such as `boolMatPowBatchCircuit` or `shortestPathTreeCircuit`) to arbitrary
   logspace-computable size functions `f : ℕ → (Fin k → ℕ) → ℕ`.
2. `boolMatPowBatchCircuit_hasParamDirectGen_param`: 1-line specialization.
3. `iterMulCircuit_hasParamDirectGen_param`: generalizes `iterMulCircuit` uniformity to
   arbitrary `(m b : ℕ → (Fin k → ℕ) → ℕ)`.
-/

section SubstN

private def stepN (P : LogspaceProg) (cfg : ProgConfig P.numRegs P.numStates) :
    ℕ → ProgConfig P.numRegs P.numStates
  | 0 => cfg
  | t + 1 => P.stepConfig (stepN P cfg t)

private lemma runWithArgs_eq_stepN {arity : ℕ} (P : LogspaceProg) (n : ℕ) (args : Fin arity → ℕ)
    (t : ℕ) : P.runWithArgs n args t = stepN P (P.runWithArgs n args 0) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [LogspaceProg.runWithArgs, stepN, ih]

private lemma stepN_add (P : LogspaceProg) (cfg : ProgConfig P.numRegs P.numStates) (t1 t2 : ℕ) :
    stepN P cfg (t1 + t2) = stepN P (stepN P cfg t1) t2 := by
  induction t2 with
  | zero => rfl
  | succ t2 ih => rw [Nat.add_succ, stepN, stepN, ih]

private def shiftInstr {R S R' S' : ℕ} [NeZero R] (rOff : ℕ) (sOff : ℕ) (onHalt : Fin S')
    (hr : ∀ r : Fin R, rOff + r.1 < R') (hs : ∀ s : Fin S, sOff + s.1 < S') :
    RegInstr R S → RegInstr R' S'
  | .halt => .zeroBranch ⟨rOff, hr ⟨0, NeZero.pos R⟩⟩ onHalt onHalt
  | .loadConst r val next => .loadConst ⟨rOff + r.1, hr r⟩ val ⟨sOff + next.1, hs next⟩
  | .copy dst src next => .copy ⟨rOff + dst.1, hr dst⟩ ⟨rOff + src.1, hr src⟩ ⟨sOff + next.1, hs next⟩
  | .add dst src next => .add ⟨rOff + dst.1, hr dst⟩ ⟨rOff + src.1, hr src⟩ ⟨sOff + next.1, hs next⟩
  | .sub dst src next => .sub ⟨rOff + dst.1, hr dst⟩ ⟨rOff + src.1, hr src⟩ ⟨sOff + next.1, hs next⟩
  | .shl1 r next => .shl1 ⟨rOff + r.1, hr r⟩ ⟨sOff + next.1, hs next⟩
  | .shr1 r next => .shr1 ⟨rOff + r.1, hr r⟩ ⟨sOff + next.1, hs next⟩
  | .lsbBranch r io ie => .lsbBranch ⟨rOff + r.1, hr r⟩ ⟨sOff + io.1, hs io⟩ ⟨sOff + ie.1, hs ie⟩
  | .zeroBranch r iz ip => .zeroBranch ⟨rOff + r.1, hr r⟩ ⟨sOff + iz.1, hs iz⟩ ⟨sOff + ip.1, hs ip⟩
  | .emit b next => .emit b ⟨sOff + next.1, hs next⟩

private lemma stepN_sim_embed (P Q : LogspaceProg) (rOff sOff : ℕ) (onHalt : Fin Q.numStates)
    (hr : ∀ r : Fin P.numRegs, rOff + r.1 < Q.numRegs)
    (hs : ∀ s : Fin P.numStates, sOff + s.1 < Q.numStates)
    (hQ : ∀ s : Fin P.numStates,
      Q.instr ⟨sOff + s.1, hs s⟩ = shiftInstr rOff sOff onHalt hr hs (P.instr s))
    (cfgP : ProgConfig P.numRegs P.numStates) (cfgQ : ProgConfig Q.numRegs Q.numStates)
    (hpc : cfgQ.pc.1 = sOff + cfgP.pc.1)
    (hregs : ∀ r : Fin P.numRegs, cfgQ.regs ⟨rOff + r.1, hr r⟩ = cfgP.regs r)
    (t : ℕ)
    (hnoHalt : ∀ u < t, P.instr (stepN P cfgP u).pc ≠ .halt) :
    (stepN Q cfgQ t).pc.1 = sOff + (stepN P cfgP t).pc.1 ∧
    (∀ r : Fin P.numRegs, (stepN Q cfgQ t).regs ⟨rOff + r.1, hr r⟩ = (stepN P cfgP t).regs r) ∧
    (∀ r : Fin Q.numRegs, (r.1 < rOff ∨ rOff + P.numRegs ≤ r.1) →
      (stepN Q cfgQ t).regs r = cfgQ.regs r) := by
  induction t with
  | zero => exact ⟨hpc, hregs, fun _ _ => rfl⟩
  | succ t ih =>
    have hnoHalt_prev : ∀ u < t, P.instr (stepN P cfgP u).pc ≠ .halt :=
      fun u hu => hnoHalt u (Nat.lt_succ_of_lt hu)
    obtain ⟨ih_pc, ih_regs, ih_other⟩ := ih hnoHalt_prev
    have hne : P.instr (stepN P cfgP t).pc ≠ .halt := hnoHalt t (Nat.lt_succ_self t)
    have hpc_eq : (stepN Q cfgQ t).pc = ⟨sOff + (stepN P cfgP t).pc.1, hs (stepN P cfgP t).pc⟩ :=
      Fin.ext ih_pc
    have hinstr : Q.instr (stepN Q cfgQ t).pc =
        shiftInstr rOff sOff onHalt hr hs (P.instr (stepN P cfgP t).pc) := by
      rw [hpc_eq]; exact hQ (stepN P cfgP t).pc
    simp only [stepN, LogspaceProg.stepConfig, hinstr]
    cases hi : P.instr (stepN P cfgP t).pc with
    | halt => exact absurd hi hne
    | loadConst r val next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = r
        · subst heq; simp
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + r.1, hr r⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + r.1, hr r⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := r.2; omega
        simp [hne', ih_other r' hr']
    | copy dst src next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = dst
        · subst heq; simp [ih_regs src]
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + dst.1, hr dst⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + dst.1, hr dst⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := dst.2; omega
        simp [hne', ih_other r' hr']
    | add dst src next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = dst
        · subst heq; simp [ih_regs r', ih_regs src]
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + dst.1, hr dst⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + dst.1, hr dst⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := dst.2; omega
        simp [hne', ih_other r' hr']
    | sub dst src next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = dst
        · subst heq; simp [ih_regs r', ih_regs src]
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + dst.1, hr dst⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + dst.1, hr dst⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := dst.2; omega
        simp [hne', ih_other r' hr']
    | shl1 r next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = r
        · subst heq; simp [ih_regs r']
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + r.1, hr r⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + r.1, hr r⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := r.2; omega
        simp [hne', ih_other r' hr']
    | shr1 r next =>
      simp only [shiftInstr]
      refine ⟨trivial, fun r' => ?_, fun r' hr' => ?_⟩
      · by_cases heq : r' = r
        · subst heq; simp [ih_regs r']
        · have hne' : (⟨rOff + r'.1, hr r'⟩ : Fin Q.numRegs) ≠ ⟨rOff + r.1, hr r⟩ := by
            intro h; exact heq (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          simp [hne', heq, ih_regs r']
      · have hne' : r' ≠ ⟨rOff + r.1, hr r⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; have := r.2; omega
        simp [hne', ih_other r' hr']
    | lsbBranch r io ie =>
      simp only [shiftInstr, ih_regs r]
      split_ifs <;> exact ⟨rfl, ih_regs, ih_other⟩
    | zeroBranch r iz ip =>
      simp only [shiftInstr, ih_regs r]
      split_ifs <;> exact ⟨rfl, ih_regs, ih_other⟩
    | emit b next =>
      simp only [shiftInstr]
      exact ⟨trivial, ih_regs, ih_other⟩

private lemma exists_first_halt (P : LogspaceProg) (cfg : ProgConfig P.numRegs P.numStates)
    (T : ℕ) (hT : P.instr (stepN P cfg T).pc = .halt) :
    ∃ T0 ≤ T, P.instr (stepN P cfg T0).pc = .halt ∧
      (stepN P cfg T0).regs = (stepN P cfg T).regs ∧
      ∀ u < T0, P.instr (stepN P cfg u).pc ≠ .halt := by
  have hex : ∃ t, P.instr (stepN P cfg t).pc = .halt := ⟨T, hT⟩
  let T0 := Nat.find hex
  have hT0_le : T0 ≤ T := Nat.find_min' hex hT
  have hT0_halt : P.instr (stepN P cfg T0).pc = .halt := Nat.find_spec hex
  have hmin : ∀ u < T0, P.instr (stepN P cfg u).pc ≠ .halt := fun u hu => Nat.find_min hex hu
  have hstay : ∀ d, stepN P cfg (T0 + d) = stepN P cfg T0 := by
    intro d; induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ, stepN, ih, LogspaceProg.stepConfig, hT0_halt]
  have hreg_eq : (stepN P cfg T0).regs = (stepN P cfg T).regs := by
    have h := hstay (T - T0)
    rw [Nat.add_sub_of_le hT0_le] at h
    rw [h]
  exact ⟨T0, hT0_le, hT0_halt, hreg_eq, hmin⟩

private lemma pow_add_two_lt (n K1 K2 : ℕ) (m : ℕ) (hm : m < (n + 2) ^ K1) :
    (m + 2) ^ K2 < (n + 2) ^ ((K1 + 1) * K2 + 1) := by
  have hm2 : m + 2 ≤ (n + 2) ^ (K1 + 1) := by
    have hpow : (n + 2) ^ (K1 + 1) = (n + 2) ^ K1 * (n + 2) := pow_succ _ _
    have hge1 : 1 ≤ (n + 2) ^ K1 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc (m + 2) ^ K2 ≤ ((n + 2) ^ (K1 + 1)) ^ K2 := Nat.pow_le_pow_left hm2 K2
    _ = (n + 2) ^ ((K1 + 1) * K2) := (pow_mul _ _ _).symm
    _ < (n + 2) ^ ((K1 + 1) * K2 + 1) := by
      rw [pow_succ]; have : 1 ≤ (n + 2) ^ ((K1 + 1) * K2) := Nat.one_le_pow _ _ (by omega); nlinarith

/-- Substituting the primary parameter `n` of an arity-0 logspace function with any arity-`k`
logspace function preserves `IsLogspaceComputableFn`. -/
lemma isLogspaceComputableFn_substN_0 {k : ℕ}
    (g : ℕ → (Fin 0 → ℕ) → ℕ) (hg : IsLogspaceComputableFn 0 g)
    (f : ℕ → (Fin k → ℕ) → ℕ) (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun N args => g (f N args) Fin.elim0) := by
  intro K
  obtain ⟨Pf, hRf, Kf, hPf⟩ := hf K
  obtain ⟨Pg, hRg, Kg, hPg⟩ := hg 0
  let rOff := Pf.numRegs
  let R := Pf.numRegs + Pg.numRegs
  let sOff := Pf.numStates + 1
  let S := Pf.numStates + 1 + Pg.numStates + 2
  haveI : NeZero R := ⟨by have := NeZero.pos Pf.numRegs; omega⟩
  haveI : NeZero S := ⟨by omega⟩
  have hr1 : ∀ r : Fin Pf.numRegs, 0 + r.1 < R := fun r => by dsimp only [R]; omega
  have hr2 : ∀ r : Fin Pg.numRegs, rOff + r.1 < R := fun r => by dsimp only [R, rOff]; omega
  have hs1 : ∀ s : Fin Pf.numStates, 0 + s.1 < S := fun s => by dsimp only [S]; omega
  have hs2 : ∀ s : Fin Pg.numStates, sOff + s.1 < S := fun s => by dsimp only [S, sOff]; omega
  let sCopyIn : Fin S := ⟨Pf.numStates, by dsimp only [S]; omega⟩
  let sCopyOut : Fin S := ⟨sOff + Pg.numStates, by dsimp only [S, sOff]; omega⟩
  let sHalt : Fin S := ⟨sOff + Pg.numStates + 1, by dsimp only [S, sOff]; omega⟩
  let Q : LogspaceProg :=
    { numRegs := R
      numStates := S
      instr := fun s =>
        if h1 : s.1 < Pf.numStates then
          shiftInstr 0 0 sCopyIn hr1 hs1 (Pf.instr ⟨s.1, h1⟩)
        else if h2 : s.1 = Pf.numStates then
          .copy ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ ⟨k + 1, by dsimp only [R]; omega⟩
            ⟨sOff + 0, hs2 ⟨0, NeZero.pos Pg.numStates⟩⟩
        else if h3 : s.1 < sOff + Pg.numStates then
          shiftInstr rOff sOff sCopyOut hr2 hs2 (Pg.instr ⟨s.1 - sOff, by dsimp only [sOff] at h3 ⊢; omega⟩)
        else if s.1 = sOff + Pg.numStates then
          .copy ⟨k + 1, by dsimp only [R]; omega⟩ ⟨rOff + 1, hr2 ⟨1, hRg⟩⟩ sHalt
        else .halt }
  let Kout := max (max K Kf) ((Kf + 1) * Kg + 1)
  refine ⟨Q, by dsimp only [Q, R]; omega, Kout, fun N args hargs => ?_⟩
  obtain ⟨Tf, hTf_halt, hTf_res, hTf_bnd⟩ := hPf N args hargs
  rw [runWithArgs_eq_stepN] at hTf_halt hTf_res
  obtain ⟨T1, hT1_le, hT1_halt, hT1_regs, hT1_min⟩ := exists_first_halt Pf (Pf.runWithArgs N args 0) Tf hTf_halt
  have hm_eq : (stepN Pf (Pf.runWithArgs N args 0) T1).regs ⟨k + 1, hRf⟩ = f N args := by
    rw [hT1_regs]; exact hTf_res
  have hm_lt : f N args < (N + 2) ^ Kf := by
    have hb := hTf_bnd Tf le_rfl ⟨k + 1, hRf⟩
    rw [runWithArgs_eq_stepN, hTf_res] at hb; exact hb
  obtain ⟨Tg, hTg_halt, hTg_res, hTg_bnd⟩ := hPg (f N args) Fin.elim0 (fun i => Fin.elim0 i)
  rw [runWithArgs_eq_stepN] at hTg_halt hTg_res
  obtain ⟨T2, hT2_le, hT2_halt, hT2_regs, hT2_min⟩ := exists_first_halt Pg (Pg.runWithArgs (f N args) Fin.elim0 0) Tg hTg_halt
  have hg_eq : (stepN Pg (Pg.runWithArgs (f N args) Fin.elim0 0) T2).regs ⟨1, hRg⟩ = g (f N args) Fin.elim0 := by
    rw [hT2_regs]; exact hTg_res
  have hQ1 : ∀ s : Fin Pf.numStates, Q.instr ⟨0 + s.1, hs1 s⟩ = shiftInstr 0 0 sCopyIn hr1 hs1 (Pf.instr s) := by
    intro s; dsimp only [Q]; simp [s.2]
  have hQ2 : ∀ s : Fin Pg.numStates, Q.instr ⟨sOff + s.1, hs2 s⟩ = shiftInstr rOff sOff sCopyOut hr2 hs2 (Pg.instr s) := by
    intro s; dsimp only [Q]
    rw [dif_neg (by dsimp only [sOff]; omega), dif_neg (by dsimp only [sOff]; omega),
      dif_pos (by dsimp only [sOff]; omega)]
    congr 1; congr 1; ext; dsimp only; omega
  have hinit1_regs : ∀ r : Fin Pf.numRegs, (Q.runWithArgs N args 0).regs ⟨0 + r.1, hr1 r⟩ = (Pf.runWithArgs N args 0).regs r := by
    intro r; simp [LogspaceProg.runWithArgs]
  have hinit1_other : ∀ r : Fin Q.numRegs, rOff ≤ r.1 → (Q.runWithArgs N args 0).regs r = 0 := by
    intro r hr
    simp only [LogspaceProg.runWithArgs]
    have h1 : r.1 ≠ 0 := by have := NeZero.pos Pf.numRegs; omega
    have h2 : ¬ r.1 - 1 < k := by omega
    simp [h1, h2]
  have hsim1 : ∀ t ≤ T1,
      (stepN Q (Q.runWithArgs N args 0) t).pc.1 = 0 + (stepN Pf (Pf.runWithArgs N args 0) t).pc.1 ∧
      (∀ r : Fin Pf.numRegs, (stepN Q (Q.runWithArgs N args 0) t).regs ⟨0 + r.1, hr1 r⟩ = (stepN Pf (Pf.runWithArgs N args 0) t).regs r) ∧
      (∀ r : Fin Q.numRegs, (r.1 < 0 ∨ 0 + Pf.numRegs ≤ r.1) → (stepN Q (Q.runWithArgs N args 0) t).regs r = (Q.runWithArgs N args 0).regs r) :=
    fun t ht => stepN_sim_embed Pf Q 0 0 sCopyIn hr1 hs1 hQ1 _ _ rfl hinit1_regs t
      (fun u hu => hT1_min u (lt_of_lt_of_le hu ht))
  -- Step T1 -> T1 + 1 (Pf halt jumps to sCopyIn)
  have hst1 := hsim1 T1 le_rfl
  let cfg1 := stepN Q (Q.runWithArgs N args 0) T1
  have hcfg1_step : Q.stepConfig cfg1 = { cfg1 with pc := sCopyIn } := by
    have hpc1 : cfg1.pc = ⟨0 + (stepN Pf (Pf.runWithArgs N args 0) T1).pc.1, hs1 _⟩ := Fin.ext hst1.1
    dsimp only [LogspaceProg.stepConfig]
    rw [hpc1, hQ1, hT1_halt]; simp [shiftInstr]
  -- Step T1 + 1 -> T1 + 2 (sCopyIn copies m into rOff + 0 and jumps to sOff + 0)
  let cfg2 := stepN Q (Q.runWithArgs N args 0) (T1 + 2)
  have hcfg2_eq : cfg2 = { cfg1 with
      pc := ⟨sOff + 0, hs2 ⟨0, NeZero.pos Pg.numStates⟩⟩
      regs := fun r => if r = ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ then f N args else cfg1.regs r } := by
    have h1 : stepN Q (Q.runWithArgs N args 0) (T1 + 1) = { cfg1 with pc := sCopyIn } := by
      rw [stepN]; exact hcfg1_step
    have h2 : cfg2 = Q.stepConfig { cfg1 with pc := sCopyIn } := by
      show stepN Q (Q.runWithArgs N args 0) (T1 + 1 + 1) = _; rw [stepN, h1]
    rw [h2]; dsimp only [LogspaceProg.stepConfig]
    have hi : Q.instr sCopyIn = .copy ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ ⟨k + 1, by dsimp only [Q, R]; omega⟩
        ⟨sOff + 0, hs2 ⟨0, NeZero.pos Pg.numStates⟩⟩ := by
      dsimp only [Q, sCopyIn]; rw [dif_neg (by omega), dif_pos rfl]
    rw [hi]; dsimp only
    have hval : cfg1.regs ⟨k + 1, by dsimp only [Q, R]; omega⟩ = f N args := by
      have := hst1.2.1 ⟨k + 1, hRf⟩; simpa [hm_eq] using this
    rw [hval]
  have hinit2_regs : ∀ r : Fin Pg.numRegs, cfg2.regs ⟨rOff + r.1, hr2 r⟩ = (Pg.runWithArgs (f N args) Fin.elim0 0).regs r := by
    intro r; rw [hcfg2_eq]
    by_cases hr0 : r.1 = 0
    · have hr0' : r = ⟨0, NeZero.pos Pg.numRegs⟩ := Fin.ext hr0
      subst hr0'
      simp [LogspaceProg.runWithArgs]
    · have hne : (⟨rOff + r.1, hr2 r⟩ : Fin Q.numRegs) ≠ ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp only [hne, ↓reduceIte, LogspaceProg.runWithArgs, hr0]
      have hoth := hst1.2.2 ⟨rOff + r.1, hr2 r⟩ (Or.inr (by dsimp only [rOff]; omega))
      rw [hoth, hinit1_other ⟨rOff + r.1, hr2 r⟩ (by dsimp only; omega)]
      simp
  have hsim2 : ∀ t ≤ T2,
      (stepN Q cfg2 t).pc.1 = sOff + (stepN Pg (Pg.runWithArgs (f N args) Fin.elim0 0) t).pc.1 ∧
      (∀ r : Fin Pg.numRegs, (stepN Q cfg2 t).regs ⟨rOff + r.1, hr2 r⟩ = (stepN Pg (Pg.runWithArgs (f N args) Fin.elim0 0) t).regs r) ∧
      (∀ r : Fin Q.numRegs, (r.1 < rOff ∨ rOff + Pg.numRegs ≤ r.1) → (stepN Q cfg2 t).regs r = cfg2.regs r) :=
    fun t ht => stepN_sim_embed Pg Q rOff sOff sCopyOut hr2 hs2 hQ2 _ _ (by rw [hcfg2_eq]; rfl) hinit2_regs t
      (fun u hu => hT2_min u (lt_of_lt_of_le hu ht))
  -- Step T1 + 2 + T2 -> T1 + 2 + T2 + 1 -> T1 + 2 + T2 + 2
  have hst2 := hsim2 T2 le_rfl
  let cfg3 := stepN Q cfg2 T2
  have hcfg3_step : Q.stepConfig cfg3 = { cfg3 with pc := sCopyOut } := by
    have hpc3 : cfg3.pc = ⟨sOff + (stepN Pg (Pg.runWithArgs (f N args) Fin.elim0 0) T2).pc.1, hs2 _⟩ :=
      Fin.ext hst2.1
    dsimp only [LogspaceProg.stepConfig]
    rw [hpc3, hQ2, hT2_halt]; simp [shiftInstr]
  let cfg4 := Q.stepConfig { cfg3 with pc := sCopyOut }
  have hcfg4_eq : cfg4 = { cfg3 with
      pc := sHalt
      regs := fun r => if r = ⟨k + 1, by dsimp only [Q, R]; omega⟩ then g (f N args) Fin.elim0 else cfg3.regs r } := by
    dsimp only [cfg4, LogspaceProg.stepConfig]
    have hi : Q.instr sCopyOut = .copy ⟨k + 1, by dsimp only [Q, R]; omega⟩ ⟨rOff + 1, hr2 ⟨1, hRg⟩⟩ sHalt := by
      dsimp only [Q, sCopyOut]
      rw [dif_neg (by dsimp only [sOff]; omega), dif_neg (by dsimp only [sOff]; omega),
        dif_neg (by omega), if_pos rfl]
    rw [hi]; dsimp only
    have hval : cfg3.regs ⟨rOff + 1, hr2 ⟨1, hRg⟩⟩ = g (f N args) Fin.elim0 := by
      rw [hst2.2.1 ⟨1, hRg⟩, hg_eq]
    rw [hval]
  refine ⟨T1 + 2 + T2 + 2, ?_, ?_, ?_⟩
  · rw [runWithArgs_eq_stepN]
    have heq : stepN Q (Q.runWithArgs N args 0) (T1 + 2 + T2 + 2) = cfg4 := by
      show stepN Q (Q.runWithArgs N args 0) ((T1 + 2 + T2 + 1) + 1) = _
      rw [stepN, show T1 + 2 + T2 + 1 = (T1 + 2 + T2) + 1 from rfl, stepN, stepN_add]
      change Q.stepConfig (Q.stepConfig cfg3) = cfg4
      rw [hcfg3_step]
    rw [heq, hcfg4_eq]
    dsimp only [Q, sHalt]
    rw [dif_neg (by dsimp only [sOff]; omega), dif_neg (by dsimp only [sOff]; omega),
      dif_neg (by omega), if_neg (by omega)]
  · rw [runWithArgs_eq_stepN]
    have heq : stepN Q (Q.runWithArgs N args 0) (T1 + 2 + T2 + 2) = cfg4 := by
      show stepN Q (Q.runWithArgs N args 0) ((T1 + 2 + T2 + 1) + 1) = _
      rw [stepN, show T1 + 2 + T2 + 1 = (T1 + 2 + T2) + 1 from rfl, stepN, stepN_add]
      change Q.stepConfig (Q.stepConfig cfg3) = cfg4
      rw [hcfg3_step]
    rw [heq, hcfg4_eq]; simp
  · intro t ht r
    rw [runWithArgs_eq_stepN]
    have hKf_le : (N + 2) ^ Kf ≤ (N + 2) ^ Kout := Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hKg_lt : ∀ x < (f N args + 2) ^ Kg, x < (N + 2) ^ Kout := fun x hx =>
      lt_of_lt_of_le (lt_of_lt_of_le hx (le_of_lt (pow_add_two_lt N Kf Kg (f N args) hm_lt)))
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hcfg1_bnd : ∀ r' : Fin Q.numRegs, cfg1.regs r' < (N + 2) ^ Kout := by
      intro r'
      by_cases hr' : r'.1 < Pf.numRegs
      · have h := hst1.2.1 ⟨r'.1, hr'⟩
        have hb := hTf_bnd T1 hT1_le ⟨r'.1, hr'⟩
        rw [runWithArgs_eq_stepN] at hb
        have h' : cfg1.regs r' = (stepN Pf (Pf.runWithArgs N args 0) T1).regs ⟨r'.1, hr'⟩ := by
          simpa using h
        rw [h']; exact lt_of_lt_of_le hb hKf_le
      · rw [hst1.2.2 r' (Or.inr (by omega)), hinit1_other r' (by omega)]
        exact Nat.pos_of_ne_zero (by positivity)
    by_cases ht1 : t ≤ T1
    · have hs := hsim1 t ht1
      by_cases hr' : r.1 < Pf.numRegs
      · have h := hs.2.1 ⟨r.1, hr'⟩
        have hb := hTf_bnd t (le_trans ht1 hT1_le) ⟨r.1, hr'⟩
        rw [runWithArgs_eq_stepN] at hb
        have h' : (stepN Q (Q.runWithArgs N args 0) t).regs r = (stepN Pf (Pf.runWithArgs N args 0) t).regs ⟨r.1, hr'⟩ := by
          simpa using h
        rw [h']; exact lt_of_lt_of_le hb hKf_le
      · rw [hs.2.2 r (Or.inr (by omega)), hinit1_other r (by omega)]
        exact Nat.pos_of_ne_zero (by positivity)
    · by_cases ht2 : t = T1 + 1
      · subst ht2
        have h1 : stepN Q (Q.runWithArgs N args 0) (T1 + 1) = { cfg1 with pc := sCopyIn } := by
          rw [stepN]; exact hcfg1_step
        rw [h1]; exact hcfg1_bnd r
      · by_cases ht3 : t ≤ T1 + 2 + T2
        · let u := t - (T1 + 2)
          have hu_le : u ≤ T2 := by omega
          have ht_eq : t = (T1 + 2) + u := by omega
          rw [ht_eq, stepN_add]
          have hs := hsim2 u hu_le
          by_cases hr' : rOff ≤ r.1
          · have hlt2 : r.1 - rOff < Pg.numRegs := by have := r.2; dsimp only [Q, R, rOff] at this; omega
            have h := hs.2.1 ⟨r.1 - rOff, hlt2⟩
            have hb := hTg_bnd u (le_trans hu_le hT2_le) ⟨r.1 - rOff, hlt2⟩
            rw [runWithArgs_eq_stepN] at hb
            have h' : (stepN Q cfg2 u).regs r = (stepN Pg (Pg.runWithArgs (f N args) Fin.elim0 0) u).regs ⟨r.1 - rOff, hlt2⟩ := by
              have hfin : (⟨rOff + (r.1 - rOff), hr2 ⟨r.1 - rOff, hlt2⟩⟩ : Fin Q.numRegs) = r :=
                Fin.ext (by dsimp only; omega)
              rwa [hfin] at h
            rw [h']; exact hKg_lt _ hb
          · rw [hs.2.2 r (Or.inl (by omega)), hcfg2_eq]
            have hne : r ≠ ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp only [hne, ↓reduceIte]
            exact hcfg1_bnd r
        · by_cases ht4 : t = T1 + 2 + T2 + 1
          · subst ht4
            have h1 : stepN Q (Q.runWithArgs N args 0) (T1 + 2 + T2 + 1) = { cfg3 with pc := sCopyOut } := by
              rw [stepN, stepN_add]; exact hcfg3_step
            rw [h1]
            by_cases hr' : rOff ≤ r.1
            · have hlt2 : r.1 - rOff < Pg.numRegs := by have := r.2; dsimp only [Q, R, rOff] at this; omega
              have h := hst2.2.1 ⟨r.1 - rOff, hlt2⟩
              have hb := hTg_bnd T2 hT2_le ⟨r.1 - rOff, hlt2⟩
              rw [runWithArgs_eq_stepN] at hb
              have hfin : (⟨rOff + (r.1 - rOff), hr2 ⟨r.1 - rOff, hlt2⟩⟩ : Fin Q.numRegs) = r :=
                Fin.ext (by dsimp only; omega)
              rw [hfin] at h; rw [h]; exact hKg_lt _ hb
            · rw [hst2.2.2 r (Or.inl (by omega)), hcfg2_eq]
              have hne : r ≠ ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp only [hne, ↓reduceIte]; exact hcfg1_bnd r
          · have ht5 : t = T1 + 2 + T2 + 2 := by omega
            subst ht5
            have heq : stepN Q (Q.runWithArgs N args 0) (T1 + 2 + T2 + 2) = cfg4 := by
              show stepN Q (Q.runWithArgs N args 0) ((T1 + 2 + T2 + 1) + 1) = _
              rw [stepN, show T1 + 2 + T2 + 1 = (T1 + 2 + T2) + 1 from rfl, stepN, stepN_add]
              change Q.stepConfig (Q.stepConfig cfg3) = cfg4
              rw [hcfg3_step]
            rw [heq, hcfg4_eq]
            dsimp only
            by_cases hreq : r = ⟨k + 1, by dsimp only [Q, R]; omega⟩
            · rw [if_pos hreq]
              have hb := hTg_bnd Tg le_rfl ⟨1, hRg⟩
              rw [runWithArgs_eq_stepN, hTg_res] at hb
              exact hKg_lt _ hb
            · rw [if_neg hreq]
              by_cases hr' : rOff ≤ r.1
              · have hlt2 : r.1 - rOff < Pg.numRegs := by have := r.2; dsimp only [Q, R, rOff] at this; omega
                have h := hst2.2.1 ⟨r.1 - rOff, hlt2⟩
                have hb := hTg_bnd T2 hT2_le ⟨r.1 - rOff, hlt2⟩
                rw [runWithArgs_eq_stepN] at hb
                have hfin : (⟨rOff + (r.1 - rOff), hr2 ⟨r.1 - rOff, hlt2⟩⟩ : Fin Q.numRegs) = r :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin] at h; rw [h]; exact hKg_lt _ hb
              · rw [hst2.2.2 r (Or.inl (by omega)), hcfg2_eq]
                have hne : r ≠ ⟨rOff + 0, hr2 ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
                  intro h; have := congrArg Fin.val h; dsimp only at this; omega
                simp only [hne, ↓reduceIte]; exact hcfg1_bnd r

/-- Substituting `(n, a 0)` of an arity-1 logspace function with `(f N args, h N args)` preserves
`IsLogspaceComputableFn` whenever `h N args < (f N args + 2) ^ Kg` for a uniform `Kg`. -/
lemma isLogspaceComputableFn_substN_1_bounded {k : ℕ}
    (g : ℕ → (Fin 1 → ℕ) → ℕ) (hg : IsLogspaceComputableFn 1 g)
    (f h : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) (hh : IsLogspaceComputableFn k h)
    (Kg : ℕ) (hbound : ∀ N args, h N args < (f N args + 2) ^ Kg) :
    IsLogspaceComputableFn k (fun N args => g (f N args) (fun _ => h N args)) := by
  intro K
  obtain ⟨Pf, hRf, Kf, hPf⟩ := hf K
  obtain ⟨Ph, hRh, Kh, hPh⟩ := hh K
  obtain ⟨Pg, hRg, Kgg, hPg⟩ := hg Kg
  -- Layout of registers:
  --   [0 .. k]                      : initial inputs (N, args 0 .. args (k-1))
  --   [k + 1]                       : final output
  --   [rOffF .. rOffF + Pf.numRegs) : Pf workspace (copied from 0..k)
  --   [rOffH .. rOffH + Ph.numRegs) : Ph workspace (copied from 0..k)
  --   [rOffG .. rOffG + Pg.numRegs) : Pg workspace (m = f in +0, v = h in +1)
  let rOffF := k + 2
  let rOffH := rOffF + Pf.numRegs
  let rOffG := rOffH + Ph.numRegs
  let R := rOffG + Pg.numRegs
  -- Layout of states:
  --   [0 .. k]                             : copy 0..k into rOffF+0..rOffF+k
  --   [k+1 .. 2k+1]                        : copy 0..k into rOffH+0..rOffH+k
  --   [sOffF .. sOffF + Pf.numStates)      : run Pf -> on halt jump to sOffH
  --   [sOffH .. sOffH + Ph.numStates)      : run Ph -> on halt jump to sBridge0
  --   [sBridge0, sBridge1]                 : copy Pf.out -> rOffG+0, Ph.out -> rOffG+1 -> jump to sOffG
  --   [sOffG .. sOffG + Pg.numStates)      : run Pg -> on halt jump to sCopyOut
  --   [sCopyOut, sHalt]                    : copy Pg.out -> k+1, halt
  let sCopyH := k + 1
  let sOffF := 2 * (k + 1)
  let sOffH := sOffF + Pf.numStates
  let sBridge0 := sOffH + Ph.numStates
  let sBridge1 := sBridge0 + 1
  let sOffG := sBridge1 + 1
  let sCopyOut := sOffG + Pg.numStates
  let sHalt := sCopyOut + 1
  let S := sHalt + 1
  haveI : NeZero R := ⟨by dsimp only [R, rOffG, rOffH, rOffF]; omega⟩
  haveI : NeZero S := ⟨by dsimp only [S]; omega⟩
  have hrF : ∀ r : Fin Pf.numRegs, rOffF + r.1 < R := fun r => by dsimp only [R, rOffG, rOffH]; omega
  have hrH : ∀ r : Fin Ph.numRegs, rOffH + r.1 < R := fun r => by dsimp only [R, rOffG]; omega
  have hrG : ∀ r : Fin Pg.numRegs, rOffG + r.1 < R := fun r => by dsimp only [R]; omega
  have hsF : ∀ s : Fin Pf.numStates, sOffF + s.1 < S := fun s => by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH]; omega
  have hsH : ∀ s : Fin Ph.numStates, sOffH + s.1 < S := fun s => by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0]; omega
  have hsG : ∀ s : Fin Pg.numStates, sOffG + s.1 < S := fun s => by dsimp only [S, sHalt, sCopyOut]; omega
  let Q : LogspaceProg :=
    { numRegs := R
      numStates := S
      instr := fun s =>
        if h1 : s.1 < k + 1 then
          .copy ⟨rOffF + s.1, hrF ⟨s.1, by omega⟩⟩ ⟨s.1, by dsimp only [R, rOffG, rOffH, rOffF]; omega⟩
            ⟨s.1 + 1, by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega⟩
        else if h2 : s.1 < sOffF then
          .copy ⟨rOffH + (s.1 - sCopyH), hrH ⟨s.1 - sCopyH, by dsimp only [sOffF, sCopyH] at h1 h2 ⊢; omega⟩⟩
            ⟨s.1 - sCopyH, by dsimp only [R, rOffG, rOffH, rOffF, sOffF, sCopyH] at h1 h2 ⊢; omega⟩
            ⟨s.1 + 1, by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF] at h2 ⊢; omega⟩
        else if h3 : s.1 < sOffH then
          shiftInstr rOffF sOffF ⟨sOffH + 0, hsH ⟨0, NeZero.pos Ph.numStates⟩⟩ hrF hsF
            (Pf.instr ⟨s.1 - sOffF, by dsimp only [sOffH] at h3; omega⟩)
        else if h4 : s.1 < sBridge0 then
          shiftInstr rOffH sOffH ⟨sBridge0, by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ hrH hsH
            (Ph.instr ⟨s.1 - sOffH, by dsimp only [sBridge0] at h4; omega⟩)
        else if s.1 = sBridge0 then
          .copy ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ ⟨rOffF + (k + 1), hrF ⟨k + 1, hRf⟩⟩
            ⟨sBridge1, by dsimp only [S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩
        else if s.1 = sBridge1 then
          .copy ⟨rOffG + 1, hrG ⟨1, by omega⟩⟩ ⟨rOffH + (k + 1), hrH ⟨k + 1, hRh⟩⟩
            ⟨sOffG + 0, hsG ⟨0, NeZero.pos Pg.numStates⟩⟩
        else if h5 : s.1 < sCopyOut then
          shiftInstr rOffG sOffG ⟨sCopyOut, by dsimp only [S, sHalt]; omega⟩ hrG hsG
            (Pg.instr ⟨s.1 - sOffG, by have := NeZero.pos Pg.numStates; dsimp only [sCopyOut] at h5 ⊢; omega⟩)
        else if s.1 = sCopyOut then
          .copy ⟨k + 1, by dsimp only [R, rOffG, rOffH, rOffF]; omega⟩ ⟨rOffG + 2, hrG ⟨2, hRg⟩⟩
            ⟨sHalt, by dsimp only [S]; omega⟩
        else .halt }
  let Kout := max (max (max K Kf) Kh) ((Kf + 1) * Kgg + 1)
  refine ⟨Q, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega, Kout, fun N args hargs => ?_⟩
  obtain ⟨Tf, hTf_halt, hTf_res, hTf_bnd⟩ := hPf N args hargs
  rw [runWithArgs_eq_stepN] at hTf_halt hTf_res
  obtain ⟨T1, hT1_le, hT1_halt, hT1_regs, hT1_min⟩ := exists_first_halt Pf (Pf.runWithArgs N args 0) Tf hTf_halt
  have hm_eq : (stepN Pf (Pf.runWithArgs N args 0) T1).regs ⟨k + 1, hRf⟩ = f N args := by
    rw [hT1_regs]; exact hTf_res
  have hm_lt : f N args < (N + 2) ^ Kf := by
    have hb := hTf_bnd Tf le_rfl ⟨k + 1, hRf⟩; rw [runWithArgs_eq_stepN, hTf_res] at hb; exact hb
  obtain ⟨Th, hTh_halt, hTh_res, hTh_bnd⟩ := hPh N args hargs
  rw [runWithArgs_eq_stepN] at hTh_halt hTh_res
  obtain ⟨T2, hT2_le, hT2_halt, hT2_regs, hT2_min⟩ := exists_first_halt Ph (Ph.runWithArgs N args 0) Th hTh_halt
  have hv_eq : (stepN Ph (Ph.runWithArgs N args 0) T2).regs ⟨k + 1, hRh⟩ = h N args := by
    rw [hT2_regs]; exact hTh_res
  obtain ⟨Tg, hTg_halt, hTg_res, hTg_bnd⟩ := hPg (f N args) (fun _ => h N args) (fun _ => hbound N args)
  rw [runWithArgs_eq_stepN] at hTg_halt hTg_res
  obtain ⟨T3, hT3_le, hT3_halt, hT3_regs, hT3_min⟩ := exists_first_halt Pg (Pg.runWithArgs (f N args) (fun _ => h N args) 0) Tg hTg_halt
  have hg_eq : (stepN Pg (Pg.runWithArgs (f N args) (fun _ : Fin 1 => h N args) 0) T3).regs ⟨2, hRg⟩ = g (f N args) (fun _ => h N args) := by
    rw [hT3_regs]; exact hTg_res
  -- Helper: initial register values bounded by (N+2)^Kout
  have hK_le : (N + 2) ^ K ≤ (N + 2) ^ Kout :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hKf_le : (N + 2) ^ Kf ≤ (N + 2) ^ Kout :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hKh_le : (N + 2) ^ Kh ≤ (N + 2) ^ Kout :=
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hKg_lt : ∀ x < (f N args + 2) ^ Kgg, x < (N + 2) ^ Kout := fun x hx =>
    lt_of_lt_of_le (lt_of_lt_of_le hx (le_of_lt (pow_add_two_lt N Kf Kgg (f N args) hm_lt)))
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hinit0_bnd : ∀ r : Fin Q.numRegs, (Q.runWithArgs N args 0).regs r < (N + 2) ^ Kout := by
    intro r; simp only [LogspaceProg.runWithArgs]
    split_ifs with h0 h1
    · have hN : N < (N + 2) ^ 1 := by simp
      have h1le : 1 ≤ Kout := by dsimp only [Kout]; omega
      exact lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) h1le)
    · exact lt_of_lt_of_le (hargs ⟨r.1 - 1, h1⟩) hK_le
    · exact Nat.pos_of_ne_zero (by positivity)
  -- Phase 0a: 0..k+1 copies 0..k to rOffF+0..rOffF+k
  have hcopyF : ∀ t ≤ k + 1,
      (stepN Q (Q.runWithArgs N args 0) t).pc.1 = t ∧
      (∀ r : Fin Q.numRegs, (stepN Q (Q.runWithArgs N args 0) t).regs r =
        if h : rOffF ≤ r.1 ∧ r.1 < rOffF + t then
          (Q.runWithArgs N args 0).regs ⟨r.1 - rOffF, by dsimp only [Q, R, rOffG, rOffH, rOffF] at *; omega⟩
        else (Q.runWithArgs N args 0).regs r) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨rfl, fun r => ?_⟩
      rw [dif_neg (by omega)]
      rfl
    | succ t ih =>
      obtain ⟨ih_pc, ih_regs⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : t < k + 1 := by omega
      have hpc : (stepN Q (Q.runWithArgs N args 0) t).pc = ⟨t, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega⟩ :=
        Fin.ext ih_pc
      have hi : Q.instr (stepN Q (Q.runWithArgs N args 0) t).pc =
          .copy ⟨rOffF + t, hrF ⟨t, by omega⟩⟩ ⟨t, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩
            ⟨t + 1, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega⟩ := by
        rw [hpc]; dsimp only [Q]; rw [dif_pos hlt]
      rw [stepN]; dsimp only [LogspaceProg.stepConfig]; rw [hi]; dsimp only
      refine ⟨rfl, fun r => ?_⟩
      by_cases hreq : r = ⟨rOffF + t, hrF ⟨t, by omega⟩⟩
      · subst hreq
        rw [if_pos rfl, dif_pos (by dsimp only; omega), ih_regs ⟨t, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩,
          dif_neg (by dsimp only [rOffF]; omega)]
        congr 1; ext; dsimp only; omega
      · rw [if_neg hreq, ih_regs r]
        have hne : r.1 ≠ rOffF + t := fun heq => hreq (Fin.ext heq)
        by_cases h1 : rOffF ≤ r.1 ∧ r.1 < rOffF + t
        · rw [dif_pos h1, dif_pos (by omega)]
        · rw [dif_neg h1, dif_neg (by omega)]
  -- Phase 0b: k+1 .. 2*(k+1) copies 0..k to rOffH+0..rOffH+k
  have hcopyH : ∀ t ≤ k + 1,
      (stepN Q (Q.runWithArgs N args 0) (k + 1 + t)).pc.1 = k + 1 + t ∧
      (∀ r : Fin Q.numRegs, (stepN Q (Q.runWithArgs N args 0) (k + 1 + t)).regs r =
        if h : rOffH ≤ r.1 ∧ r.1 < rOffH + t then
          (Q.runWithArgs N args 0).regs ⟨r.1 - rOffH, by dsimp only [Q, R, rOffG, rOffH, rOffF] at *; omega⟩
        else (stepN Q (Q.runWithArgs N args 0) (k + 1)).regs r) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨(hcopyF (k + 1) le_rfl).1, fun r => ?_⟩
      rw [dif_neg (by omega)]
    | succ t ih =>
      obtain ⟨ih_pc, ih_regs⟩ := ih (Nat.le_of_succ_le ht)
      have hlt : k + 1 + t < sOffF := by dsimp only [sOffF]; omega
      have hge : ¬ k + 1 + t < k + 1 := by omega
      have hpc : (stepN Q (Q.runWithArgs N args 0) (k + 1 + t)).pc =
          ⟨k + 1 + t, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega⟩ :=
        Fin.ext ih_pc
      have hi : Q.instr (stepN Q (Q.runWithArgs N args 0) (k + 1 + t)).pc =
          .copy ⟨rOffH + t, hrH ⟨t, by omega⟩⟩ ⟨t, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩
            ⟨k + 1 + t + 1, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega⟩ := by
        rw [hpc]; dsimp only [Q]; rw [dif_neg hge, dif_pos hlt]
        have hsub : k + 1 + t - sCopyH = t := by dsimp only [sCopyH]; omega
        simp [hsub]
      rw [show k + 1 + (t + 1) = (k + 1 + t) + 1 by omega, stepN]
      dsimp only [LogspaceProg.stepConfig]; rw [hi]; dsimp only
      refine ⟨by omega, fun r => ?_⟩
      by_cases hreq : r = ⟨rOffH + t, hrH ⟨t, by omega⟩⟩
      · subst hreq
        rw [if_pos rfl, dif_pos (by dsimp only; omega), ih_regs ⟨t, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩,
          dif_neg (by dsimp only [rOffH, rOffF]; omega),
          (hcopyF (k + 1) le_rfl).2 ⟨t, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩,
          dif_neg (by dsimp only [rOffF]; omega)]
        congr 1; ext; dsimp only; omega
      · rw [if_neg hreq, ih_regs r]
        have hne : r.1 ≠ rOffH + t := fun heq => hreq (Fin.ext heq)
        by_cases h1 : rOffH ≤ r.1 ∧ r.1 < rOffH + t
        · rw [dif_pos h1, dif_pos (by omega)]
        · rw [dif_neg h1, dif_neg (by omega)]
  let cfgStartF := stepN Q (Q.runWithArgs N args 0) sOffF
  have hsOffF_eq : sOffF = k + 1 + (k + 1) := by dsimp only [sOffF]; omega
  have hcfgStartF_pc : cfgStartF.pc.1 = sOffF + 0 := by
    dsimp only [cfgStartF]; rw [hsOffF_eq, (hcopyH (k + 1) le_rfl).1]; omega
  have hcfgStartF_regs : ∀ r : Fin Q.numRegs, cfgStartF.regs r =
      if rOffH ≤ r.1 ∧ r.1 < rOffH + (k + 1) then
        (Q.runWithArgs N args 0).regs ⟨r.1 - rOffH, by dsimp only [Q, R, rOffG, rOffH, rOffF] at *; omega⟩
      else if rOffF ≤ r.1 ∧ r.1 < rOffF + (k + 1) then
        (Q.runWithArgs N args 0).regs ⟨r.1 - rOffF, by dsimp only [Q, R, rOffG, rOffH, rOffF] at *; omega⟩
      else (Q.runWithArgs N args 0).regs r := by
    intro r
    dsimp only [cfgStartF]; rw [hsOffF_eq, (hcopyH (k + 1) le_rfl).2 r]
    by_cases h1 : rOffH ≤ r.1 ∧ r.1 < rOffH + (k + 1)
    · rw [dif_pos h1, if_pos h1]
    · rw [dif_neg h1, if_neg h1, (hcopyF (k + 1) le_rfl).2 r]
      by_cases h2 : rOffF ≤ r.1 ∧ r.1 < rOffF + (k + 1)
      · rw [dif_pos h2, if_pos h2]
      · rw [dif_neg h2, if_neg h2]
  have hcfgStartF_bnd : ∀ r : Fin Q.numRegs, cfgStartF.regs r < (N + 2) ^ Kout := by
    intro r; rw [hcfgStartF_regs r]; split_ifs <;> exact hinit0_bnd _
  -- Check Pf initial regs in cfgStartF
  have hinitF : ∀ r : Fin Pf.numRegs, cfgStartF.regs ⟨rOffF + r.1, hrF r⟩ = (Pf.runWithArgs N args 0).regs r := by
    intro r; rw [hcfgStartF_regs]
    rw [if_neg (by dsimp only [rOffH]; have := r.2; omega)]
    by_cases hrk : r.1 < k + 1
    · rw [if_pos (by dsimp only; omega)]
      simp only [LogspaceProg.runWithArgs, show rOffF + r.1 - rOffF = r.1 by omega]
    · rw [if_neg (by dsimp only; omega)]
      simp only [LogspaceProg.runWithArgs]
      have h2 : ¬ (rOffF + r.1 - 1 < k) := by dsimp only [rOffF]; omega
      have h3 : r.1 ≠ 0 := by omega
      have h4 : ¬ (r.1 - 1 < k) := by omega
      simp [h2, h3, h4]
  have hQF : ∀ s : Fin Pf.numStates, Q.instr ⟨sOffF + s.1, hsF s⟩ =
      shiftInstr rOffF sOffF ⟨sOffH + 0, hsH ⟨0, NeZero.pos Ph.numStates⟩⟩ hrF hsF (Pf.instr s) := by
    intro s; dsimp only [Q]
    rw [dif_neg (by dsimp only [sOffF]; omega), dif_neg (by omega), dif_pos (by dsimp only [sOffH]; omega)]
    congr 1; congr 1; ext; dsimp only; omega
  have hsimF : ∀ t ≤ T1,
      (stepN Q cfgStartF t).pc.1 = sOffF + (stepN Pf (Pf.runWithArgs N args 0) t).pc.1 ∧
      (∀ r : Fin Pf.numRegs, (stepN Q cfgStartF t).regs ⟨rOffF + r.1, hrF r⟩ = (stepN Pf (Pf.runWithArgs N args 0) t).regs r) ∧
      (∀ r : Fin Q.numRegs, (r.1 < rOffF ∨ rOffF + Pf.numRegs ≤ r.1) → (stepN Q cfgStartF t).regs r = cfgStartF.regs r) :=
    fun t ht => stepN_sim_embed Pf Q rOffF sOffF ⟨sOffH + 0, hsH ⟨0, NeZero.pos Ph.numStates⟩⟩ hrF hsF hQF _ _ hcfgStartF_pc hinitF t
      (fun u hu => hT1_min u (lt_of_lt_of_le hu ht))
  let cfgEndF := stepN Q cfgStartF T1
  let cfgStartH := stepN Q cfgStartF (T1 + 1)
  have hcfgStartH_eq : cfgStartH = { cfgEndF with pc := ⟨sOffH + 0, hsH ⟨0, NeZero.pos Ph.numStates⟩⟩ } := by
    show Q.stepConfig cfgEndF = _
    have hpc : cfgEndF.pc = ⟨sOffF + (stepN Pf (Pf.runWithArgs N args 0) T1).pc.1, hsF _⟩ := Fin.ext (hsimF T1 le_rfl).1
    dsimp only [LogspaceProg.stepConfig]; rw [hpc, hQF, hT1_halt]; simp [shiftInstr]
  have hcfgEndF_bnd : ∀ r : Fin Q.numRegs, cfgEndF.regs r < (N + 2) ^ Kout := by
    intro r
    by_cases hr : rOffF ≤ r.1 ∧ r.1 < rOffF + Pf.numRegs
    · have h := (hsimF T1 le_rfl).2.1 ⟨r.1 - rOffF, by omega⟩
      have hfin : (⟨rOffF + (r.1 - rOffF), hrF ⟨r.1 - rOffF, by omega⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
      rw [hfin] at h; rw [h]
      have hb := hTf_bnd T1 hT1_le ⟨r.1 - rOffF, by omega⟩; rw [runWithArgs_eq_stepN] at hb
      exact lt_of_lt_of_le hb hKf_le
    · rw [(hsimF T1 le_rfl).2.2 r (by omega)]; exact hcfgStartF_bnd r
  -- Phase 2: run Ph
  have hinitH : ∀ r : Fin Ph.numRegs, cfgStartH.regs ⟨rOffH + r.1, hrH r⟩ = (Ph.runWithArgs N args 0).regs r := by
    intro r; rw [hcfgStartH_eq]; dsimp only
    rw [(hsimF T1 le_rfl).2.2 ⟨rOffH + r.1, hrH r⟩ (Or.inr (by dsimp only [rOffH]; omega)), hcfgStartF_regs]
    by_cases hrk : r.1 < k + 1
    · rw [if_pos (by dsimp only; omega)]
      simp only [LogspaceProg.runWithArgs, show rOffH + r.1 - rOffH = r.1 by omega]
    · rw [if_neg (by dsimp only; omega), if_neg (by dsimp only [rOffH]; omega)]
      simp only [LogspaceProg.runWithArgs]
      have h2 : ¬ (rOffH + r.1 - 1 < k) := by dsimp only [rOffH, rOffF]; omega
      have h3 : r.1 ≠ 0 := by omega
      have h4 : ¬ (r.1 - 1 < k) := by omega
      simp [h2, h3, h4]
  have hQH : ∀ s : Fin Ph.numStates, Q.instr ⟨sOffH + s.1, hsH s⟩ =
      shiftInstr rOffH sOffH ⟨sBridge0, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ hrH hsH (Ph.instr s) := by
    intro s; dsimp only [Q]
    rw [dif_neg (by dsimp only [sOffH, sOffF]; omega), dif_neg (by dsimp only [sOffH]; omega),
      dif_neg (by omega), dif_pos (by dsimp only [sBridge0]; omega)]
    congr 1; congr 1; ext; dsimp only; omega
  have hsimH : ∀ t ≤ T2,
      (stepN Q cfgStartH t).pc.1 = sOffH + (stepN Ph (Ph.runWithArgs N args 0) t).pc.1 ∧
      (∀ r : Fin Ph.numRegs, (stepN Q cfgStartH t).regs ⟨rOffH + r.1, hrH r⟩ = (stepN Ph (Ph.runWithArgs N args 0) t).regs r) ∧
      (∀ r : Fin Q.numRegs, (r.1 < rOffH ∨ rOffH + Ph.numRegs ≤ r.1) → (stepN Q cfgStartH t).regs r = cfgStartH.regs r) :=
    fun t ht => stepN_sim_embed Ph Q rOffH sOffH ⟨sBridge0, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ hrH hsH hQH _ _
      (by rw [hcfgStartH_eq]; rfl) hinitH t (fun u hu => hT2_min u (lt_of_lt_of_le hu ht))
  let cfgEndH := stepN Q cfgStartH T2
  have hcfgEndH_bnd : ∀ r : Fin Q.numRegs, cfgEndH.regs r < (N + 2) ^ Kout := by
    intro r
    by_cases hr : rOffH ≤ r.1 ∧ r.1 < rOffH + Ph.numRegs
    · have h := (hsimH T2 le_rfl).2.1 ⟨r.1 - rOffH, by omega⟩
      have hfin : (⟨rOffH + (r.1 - rOffH), hrH ⟨r.1 - rOffH, by omega⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
      rw [hfin] at h; rw [h]
      have hb := hTh_bnd T2 hT2_le ⟨r.1 - rOffH, by omega⟩; rw [runWithArgs_eq_stepN] at hb
      exact lt_of_lt_of_le hb hKh_le
    · rw [(hsimH T2 le_rfl).2.2 r (by omega), hcfgStartH_eq]; exact hcfgEndF_bnd r
  -- Bridge: T2 -> T2+1 (sBridge0) -> T2+2 (sBridge1) -> T2+3 (sOffG+0)
  have hcfgB0 : stepN Q cfgStartH (T2 + 1) = { cfgEndH with pc := ⟨sBridge0, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ } := by
    rw [stepN]; dsimp only [LogspaceProg.stepConfig]
    have hpc : cfgEndH.pc = ⟨sOffH + (stepN Ph (Ph.runWithArgs N args 0) T2).pc.1, hsH _⟩ := Fin.ext (hsimH T2 le_rfl).1
    rw [hpc, hQH, hT2_halt]; simp [shiftInstr]; exact ⟨rfl, rfl⟩
  have hcfgEndH_m : cfgEndH.regs ⟨rOffF + (k + 1), hrF ⟨k + 1, hRf⟩⟩ = f N args := by
    rw [(hsimH T2 le_rfl).2.2 _ (Or.inl (by dsimp only [rOffH]; omega)), hcfgStartH_eq]
    dsimp only; rw [(hsimF T1 le_rfl).2.1 ⟨k + 1, hRf⟩, hm_eq]
  have hcfgEndH_v : cfgEndH.regs ⟨rOffH + (k + 1), hrH ⟨k + 1, hRh⟩⟩ = h N args := by
    rw [(hsimH T2 le_rfl).2.1 ⟨k + 1, hRh⟩, hv_eq]
  have hcfgB1 : stepN Q cfgStartH (T2 + 2) = { cfgEndH with
      pc := ⟨sBridge1, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩
      regs := fun r => if r = ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ then f N args else cfgEndH.regs r } := by
    show Q.stepConfig (stepN Q cfgStartH (T2 + 1)) = _
    rw [hcfgB0]; dsimp only [LogspaceProg.stepConfig]
    have hi : Q.instr ⟨sBridge0, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ =
        .copy ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ ⟨rOffF + (k + 1), hrF ⟨k + 1, hRf⟩⟩
          ⟨sBridge1, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ := by
      dsimp only [Q]
      rw [dif_neg (by dsimp only [sBridge0, sOffH, sOffF]; omega),
        dif_neg (by dsimp only [sBridge0, sOffH]; omega),
        dif_neg (by dsimp only [sBridge0]; omega),
        dif_neg (by omega), if_pos rfl]
    rw [hi]; dsimp only; rw [hcfgEndH_m]
  let cfgStartG := stepN Q cfgStartH (T2 + 3)
  have hcfgStartG_eq : cfgStartG = { cfgEndH with
      pc := ⟨sOffG + 0, hsG ⟨0, NeZero.pos Pg.numStates⟩⟩
      regs := fun r =>
        if r = ⟨rOffG + 1, hrG ⟨1, by omega⟩⟩ then h N args
        else if r = ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ then f N args
        else cfgEndH.regs r } := by
    show Q.stepConfig (stepN Q cfgStartH (T2 + 2)) = _
    rw [hcfgB1]; dsimp only [LogspaceProg.stepConfig]
    have hi : Q.instr ⟨sBridge1, by dsimp only [Q, S, sHalt, sCopyOut, sOffG, sBridge1]; omega⟩ =
        .copy ⟨rOffG + 1, hrG ⟨1, by omega⟩⟩ ⟨rOffH + (k + 1), hrH ⟨k + 1, hRh⟩⟩
          ⟨sOffG + 0, hsG ⟨0, NeZero.pos Pg.numStates⟩⟩ := by
      dsimp only [Q]
      rw [dif_neg (by dsimp only [sBridge1, sBridge0, sOffH, sOffF]; omega),
        dif_neg (by dsimp only [sBridge1, sBridge0, sOffH]; omega),
        dif_neg (by dsimp only [sBridge1, sBridge0]; omega),
        dif_neg (by dsimp only [sBridge1]; omega),
        if_neg (by dsimp only [sBridge1]; omega), if_pos rfl]
    rw [hi]; dsimp only
    have hne : (⟨rOffH + (k + 1), hrH ⟨k + 1, hRh⟩⟩ : Fin Q.numRegs) ≠ ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
      intro he; have := congrArg Fin.val he; dsimp only [rOffG] at this; omega
    simp only [hne, ↓reduceIte, hcfgEndH_v]
  have hcfgStartG_bnd : ∀ r : Fin Q.numRegs, cfgStartG.regs r < (N + 2) ^ Kout := by
    intro r; rw [hcfgStartG_eq]; dsimp only
    split_ifs
    · have := hcfgEndH_bnd ⟨rOffH + (k + 1), hrH ⟨k + 1, hRh⟩⟩; rwa [hcfgEndH_v] at this
    · exact lt_of_lt_of_le hm_lt hKf_le
    · exact hcfgEndH_bnd r
  -- Phase 3: run Pg
  have hinitG : ∀ r : Fin Pg.numRegs, cfgStartG.regs ⟨rOffG + r.1, hrG r⟩ =
      (Pg.runWithArgs (f N args) (fun _ : Fin 1 => h N args) 0).regs r := by
    intro r; rw [hcfgStartG_eq]; dsimp only
    by_cases hr0 : r.1 = 0
    · have hr0' : r = ⟨0, NeZero.pos Pg.numRegs⟩ := Fin.ext hr0
      subst hr0'
      simp [LogspaceProg.runWithArgs]
    · by_cases hr1 : r.1 = 1
      · have hr1' : r = ⟨1, Nat.lt_of_succ_lt hRg⟩ := Fin.ext hr1
        subst hr1'
        simp [LogspaceProg.runWithArgs]
      · have hne1 : (⟨rOffG + r.1, hrG r⟩ : Fin Q.numRegs) ≠ ⟨rOffG + 1, hrG ⟨1, by omega⟩⟩ := by
          intro he; have := congrArg Fin.val he; dsimp only at this; omega
        have hne0 : (⟨rOffG + r.1, hrG r⟩ : Fin Q.numRegs) ≠ ⟨rOffG + 0, hrG ⟨0, NeZero.pos Pg.numRegs⟩⟩ := by
          intro he; have := congrArg Fin.val he; dsimp only at this; omega
        rw [if_neg hne1, if_neg hne0]
        rw [(hsimH T2 le_rfl).2.2 _ (Or.inr (by dsimp only [rOffG]; omega)), hcfgStartH_eq]
        dsimp only
        rw [(hsimF T1 le_rfl).2.2 _ (Or.inr (by dsimp only [rOffG, rOffH]; omega)), hcfgStartF_regs]
        rw [if_neg (by dsimp only [rOffG, rOffH]; omega), if_neg (by dsimp only [rOffG, rOffH, rOffF]; omega)]
        simp only [LogspaceProg.runWithArgs]
        have hb : ¬ (rOffG + r.1 - 1 < k) := by dsimp only [rOffG, rOffH, rOffF]; omega
        have hc : ¬ (r.1 - 1 < 1) := by omega
        simp [hb, hr0, hc]
  have hQG : ∀ s : Fin Pg.numStates, Q.instr ⟨sOffG + s.1, hsG s⟩ =
      shiftInstr rOffG sOffG ⟨sCopyOut, by dsimp only [Q, S, sHalt]; omega⟩ hrG hsG (Pg.instr s) := by
    intro s; dsimp only [Q]
    rw [dif_neg (by dsimp only [sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega),
      dif_neg (by dsimp only [sOffG, sBridge1, sBridge0, sOffH]; omega),
      dif_neg (by dsimp only [sOffG, sBridge1, sBridge0]; omega),
      dif_neg (by dsimp only [sOffG, sBridge1]; omega),
      if_neg (by dsimp only [sOffG, sBridge1]; omega),
      if_neg (by dsimp only [sOffG]; omega),
      dif_pos (by dsimp only [sCopyOut]; omega)]
    congr 1; congr 1; ext; dsimp only; omega
  have hsimG : ∀ t ≤ T3,
      (stepN Q cfgStartG t).pc.1 = sOffG + (stepN Pg (Pg.runWithArgs (f N args) (fun _ : Fin 1 => h N args) 0) t).pc.1 ∧
      (∀ r : Fin Pg.numRegs, (stepN Q cfgStartG t).regs ⟨rOffG + r.1, hrG r⟩ = (stepN Pg (Pg.runWithArgs (f N args) (fun _ : Fin 1 => h N args) 0) t).regs r) ∧
      (∀ r : Fin Q.numRegs, (r.1 < rOffG ∨ rOffG + Pg.numRegs ≤ r.1) → (stepN Q cfgStartG t).regs r = cfgStartG.regs r) :=
    fun t ht => stepN_sim_embed Pg Q rOffG sOffG ⟨sCopyOut, by dsimp only [Q, S, sHalt]; omega⟩ hrG hsG hQG _ _
      (by rw [hcfgStartG_eq]; rfl) hinitG t (fun u hu => hT3_min u (lt_of_lt_of_le hu ht))
  let cfgEndG := stepN Q cfgStartG T3
  have hcfgOut1 : stepN Q cfgStartG (T3 + 1) = { cfgEndG with pc := ⟨sCopyOut, by dsimp only [Q, S, sHalt]; omega⟩ } := by
    rw [stepN]; dsimp only [LogspaceProg.stepConfig]
    have hpc : cfgEndG.pc = ⟨sOffG + (stepN Pg (Pg.runWithArgs (f N args) (fun _ : Fin 1 => h N args) 0) T3).pc.1, hsG _⟩ :=
      Fin.ext (hsimG T3 le_rfl).1
    rw [hpc, hQG, hT3_halt]; simp [shiftInstr]; exact ⟨rfl, rfl⟩
  let cfgFinal := stepN Q cfgStartG (T3 + 2)
  have hcfgFinal_eq : cfgFinal = { cfgEndG with
      pc := ⟨sHalt, by dsimp only [Q, S]; omega⟩
      regs := fun r => if r = ⟨k + 1, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩ then g (f N args) (fun _ => h N args) else cfgEndG.regs r } := by
    show Q.stepConfig (stepN Q cfgStartG (T3 + 1)) = _
    rw [hcfgOut1]; dsimp only [LogspaceProg.stepConfig]
    have hi : Q.instr ⟨sCopyOut, by dsimp only [Q, S, sHalt]; omega⟩ =
        .copy ⟨k + 1, by dsimp only [Q, R, rOffG, rOffH, rOffF]; omega⟩ ⟨rOffG + 2, hrG ⟨2, hRg⟩⟩
          ⟨sHalt, by dsimp only [Q, S]; omega⟩ := by
      dsimp only [Q]
      rw [dif_neg (by dsimp only [sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega),
        dif_neg (by dsimp only [sCopyOut, sOffG, sBridge1, sBridge0, sOffH]; omega),
        dif_neg (by dsimp only [sCopyOut, sOffG, sBridge1, sBridge0]; omega),
        dif_neg (by dsimp only [sCopyOut, sOffG, sBridge1]; omega),
        if_neg (by dsimp only [sCopyOut, sOffG, sBridge1]; omega),
        if_neg (by dsimp only [sCopyOut, sOffG]; omega),
        dif_neg (by omega), if_pos rfl]
    rw [hi]; dsimp only; rw [(hsimG T3 le_rfl).2.1 ⟨2, hRg⟩, hg_eq]
  let Ttot := sOffF + (T1 + 1) + (T2 + 3) + (T3 + 2)
  have htotal : stepN Q (Q.runWithArgs N args 0) Ttot = cfgFinal := by
    dsimp only [Ttot, cfgFinal, cfgStartG, cfgStartH, cfgStartF]
    rw [stepN_add Q _ (sOffF + (T1 + 1) + (T2 + 3)) (T3 + 2),
      stepN_add Q _ (sOffF + (T1 + 1)) (T2 + 3),
      stepN_add Q _ sOffF (T1 + 1)]
  refine ⟨Ttot, ?_, ?_, ?_⟩
  · rw [runWithArgs_eq_stepN, htotal, hcfgFinal_eq]; dsimp only [Q]
    rw [dif_neg (by dsimp only [sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH, sOffF]; omega),
      dif_neg (by dsimp only [sHalt, sCopyOut, sOffG, sBridge1, sBridge0, sOffH]; omega),
      dif_neg (by dsimp only [sHalt, sCopyOut, sOffG, sBridge1, sBridge0]; omega),
      dif_neg (by dsimp only [sHalt, sCopyOut, sOffG, sBridge1]; omega),
      if_neg (by dsimp only [sHalt, sCopyOut, sOffG, sBridge1]; omega),
      if_neg (by dsimp only [sHalt, sCopyOut, sOffG]; omega),
      dif_neg (by dsimp only [sHalt]; omega),
      if_neg (by dsimp only [sHalt]; omega)]
  · rw [runWithArgs_eq_stepN, htotal, hcfgFinal_eq]; simp
  · intro t ht r
    rw [runWithArgs_eq_stepN]
    by_cases h1 : t ≤ k + 1
    · rw [(hcopyF t h1).2 r]; split_ifs <;> exact hinit0_bnd _
    · by_cases h2 : t ≤ sOffF
      · have heq : t = k + 1 + (t - (k + 1)) := by omega
        rw [heq, (hcopyH (t - (k + 1)) (by dsimp only [sOffF] at h2; omega)).2 r]
        split_ifs
        · exact hinit0_bnd _
        · rw [(hcopyF (k + 1) le_rfl).2 r]; split_ifs <;> exact hinit0_bnd _
      · by_cases h3 : t ≤ sOffF + T1
        · have heq : t = sOffF + (t - sOffF) := by omega
          rw [heq, stepN_add]
          have hs := hsimF (t - sOffF) (by omega)
          by_cases hr : rOffF ≤ r.1 ∧ r.1 < rOffF + Pf.numRegs
          · have h' := hs.2.1 ⟨r.1 - rOffF, by omega⟩
            have hfin : (⟨rOffF + (r.1 - rOffF), hrF ⟨r.1 - rOffF, by omega⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
            rw [hfin] at h'; rw [h']
            have hb := hTf_bnd (t - sOffF) (by omega) ⟨r.1 - rOffF, by omega⟩; rw [runWithArgs_eq_stepN] at hb
            exact lt_of_lt_of_le hb hKf_le
          · rw [hs.2.2 r (by omega)]; exact hcfgStartF_bnd r
        · by_cases h4 : t = sOffF + (T1 + 1)
          · rw [h4, stepN_add]; change cfgStartH.regs r < _; rw [hcfgStartH_eq]; exact hcfgEndF_bnd r
          · by_cases h5 : t ≤ sOffF + (T1 + 1) + T2
            · have heq : t = (sOffF + (T1 + 1)) + (t - (sOffF + (T1 + 1))) := by omega
              rw [heq, stepN_add Q _ (sOffF + (T1 + 1)), stepN_add Q _ sOffF (T1 + 1)]
              change (stepN Q cfgStartH (t - (sOffF + (T1 + 1)))).regs r < _
              have hs := hsimH (t - (sOffF + (T1 + 1))) (by omega)
              by_cases hr : rOffH ≤ r.1 ∧ r.1 < rOffH + Ph.numRegs
              · have h' := hs.2.1 ⟨r.1 - rOffH, by omega⟩
                have hfin : (⟨rOffH + (r.1 - rOffH), hrH ⟨r.1 - rOffH, by omega⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
                rw [hfin] at h'; rw [h']
                have hb := hTh_bnd (t - (sOffF + (T1 + 1))) (by omega) ⟨r.1 - rOffH, by omega⟩; rw [runWithArgs_eq_stepN] at hb
                exact lt_of_lt_of_le hb hKh_le
              · rw [hs.2.2 r (by omega), hcfgStartH_eq]; exact hcfgEndF_bnd r
            · by_cases h6 : t = sOffF + (T1 + 1) + (T2 + 1)
              · rw [h6, stepN_add Q _ (sOffF + (T1 + 1)) (T2 + 1), stepN_add Q _ sOffF (T1 + 1)]
                change (stepN Q cfgStartH (T2 + 1)).regs r < _
                rw [hcfgB0]; exact hcfgEndH_bnd r
              · by_cases h7 : t = sOffF + (T1 + 1) + (T2 + 2)
                · rw [h7, stepN_add Q _ (sOffF + (T1 + 1)) (T2 + 2), stepN_add Q _ sOffF (T1 + 1)]
                  change (stepN Q cfgStartH (T2 + 2)).regs r < _
                  rw [hcfgB1]; dsimp only; split_ifs
                  · exact lt_of_lt_of_le hm_lt hKf_le
                  · exact hcfgEndH_bnd r
                · by_cases h8 : t ≤ sOffF + (T1 + 1) + (T2 + 3) + T3
                  · have heq : t = (sOffF + (T1 + 1) + (T2 + 3)) + (t - (sOffF + (T1 + 1) + (T2 + 3))) := by omega
                    rw [heq, stepN_add Q _ (sOffF + (T1 + 1) + (T2 + 3)),
                      stepN_add Q _ (sOffF + (T1 + 1)) (T2 + 3),
                      stepN_add Q _ sOffF (T1 + 1)]
                    change (stepN Q cfgStartG (t - (sOffF + (T1 + 1) + (T2 + 3)))).regs r < _
                    have hs := hsimG (t - (sOffF + (T1 + 1) + (T2 + 3))) (by omega)
                    by_cases hr : rOffG ≤ r.1
                    · have hlt2 : r.1 - rOffG < Pg.numRegs := by have := r.2; dsimp only [Q, R] at this; omega
                      have h' := hs.2.1 ⟨r.1 - rOffG, hlt2⟩
                      have hfin : (⟨rOffG + (r.1 - rOffG), hrG ⟨r.1 - rOffG, hlt2⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
                      rw [hfin] at h'; rw [h']
                      have hb := hTg_bnd (t - (sOffF + (T1 + 1) + (T2 + 3))) (by omega) ⟨r.1 - rOffG, hlt2⟩
                      rw [runWithArgs_eq_stepN] at hb; exact hKg_lt _ hb
                    · rw [hs.2.2 r (Or.inl (by omega))]; exact hcfgStartG_bnd r
                  · by_cases h9 : t = sOffF + (T1 + 1) + (T2 + 3) + (T3 + 1)
                    · rw [h9, stepN_add Q _ (sOffF + (T1 + 1) + (T2 + 3)) (T3 + 1),
                        stepN_add Q _ (sOffF + (T1 + 1)) (T2 + 3),
                        stepN_add Q _ sOffF (T1 + 1)]
                      change (stepN Q cfgStartG (T3 + 1)).regs r < _
                      rw [hcfgOut1]
                      by_cases hr : rOffG ≤ r.1
                      · have hlt2 : r.1 - rOffG < Pg.numRegs := by have := r.2; dsimp only [Q, R] at this; omega
                        have h' := (hsimG T3 le_rfl).2.1 ⟨r.1 - rOffG, hlt2⟩
                        have hfin : (⟨rOffG + (r.1 - rOffG), hrG ⟨r.1 - rOffG, hlt2⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
                        rw [hfin] at h'; rw [h']
                        have hb := hTg_bnd T3 hT3_le ⟨r.1 - rOffG, hlt2⟩
                        rw [runWithArgs_eq_stepN] at hb; exact hKg_lt _ hb
                      · rw [(hsimG T3 le_rfl).2.2 r (Or.inl (by omega))]; exact hcfgStartG_bnd r
                    · have h10 : t = Ttot := by dsimp only [Ttot]; omega
                      rw [h10, htotal, hcfgFinal_eq]; dsimp only
                      split_ifs
                      · have hb := hTg_bnd Tg le_rfl ⟨2, hRg⟩
                        rw [runWithArgs_eq_stepN, hTg_res] at hb; exact hKg_lt _ hb
                      · by_cases hr : rOffG ≤ r.1
                        · have hlt2 : r.1 - rOffG < Pg.numRegs := by have := r.2; dsimp only [Q, R] at this; omega
                          have h' := (hsimG T3 le_rfl).2.1 ⟨r.1 - rOffG, hlt2⟩
                          have hfin : (⟨rOffG + (r.1 - rOffG), hrG ⟨r.1 - rOffG, hlt2⟩⟩ : Fin Q.numRegs) = r := Fin.ext (by dsimp only; omega)
                          rw [hfin] at h'; rw [h']
                          have hb := hTg_bnd T3 hT3_le ⟨r.1 - rOffG, hlt2⟩
                          rw [runWithArgs_eq_stepN] at hb; exact hKg_lt _ hb
                        · rw [(hsimG T3 le_rfl).2.2 r (Or.inl (by omega))]; exact hcfgStartG_bnd r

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

/-- Lift any `HasParamDirectCircuitGen 0 C` (indexed by a single size `n`) to an arbitrary
logspace-computable size function `f : ℕ → (Fin k → ℕ) → ℕ`. -/
lemma hasParamDirectCircuitGen_substN_zero {k : ℕ}
    (C : ℕ → (Fin 0 → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen 0 C)
    (f : ℕ → (Fin k → ℕ) → ℕ) (hf : IsLogspaceComputableFn k f) :
    HasParamDirectCircuitGen k (fun N p => C (f N p) Fin.elim0) := by
  have hni := isLogspaceComputableFn_substN_0 _ hC.numInputs_comp f hf
  have hng := isLogspaceComputableFn_substN_0 _ hC.numGates_comp f hf
  have hno := isLogspaceComputableFn_substN_0 _ hC.numOutputs_comp f hf
  obtain ⟨Kng, hKng⟩ := isLogspaceComputableFn_polyBound hC.numGates_comp 0
  obtain ⟨Kno, hKno⟩ := isLogspaceComputableFn_polyBound hC.numOutputs_comp 0
  let f_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N a => f N fun i => a i.castSucc
  have hf_w : IsLogspaceComputableFn (k + 1) f_w := isLogspaceComputableFn_weakenLast hf
  have hng_w := isLogspaceComputableFn_weakenLast hng
  have hno_w := isLogspaceComputableFn_weakenLast hno
  have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
  let gSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N a =>
    if a (Fin.last k) < (C (f_w N a) Fin.elim0).numGates then a (Fin.last k) else 0
  have hgSafe : IsLogspaceComputableFn (k + 1) gSafe :=
    ls_ifLt hi_w hng_w hi_w (ls_const 0)
  have hgSafe_bnd : ∀ N a, gSafe N a < (f_w N a + 2) ^ (Kng + 1) := by
    intro N a; dsimp only [gSafe]
    split_ifs with hlt
    · have hb := hKng (f_w N a) Fin.elim0 (fun i => Fin.elim0 i)
      exact lt_of_lt_of_le (lt_trans hlt hb) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    · exact Nat.pos_of_ne_zero (by positivity)
  let oSafe : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N a =>
    if a (Fin.last k) < (C (f_w N a) Fin.elim0).numOutputs then a (Fin.last k) else 0
  have hoSafe : IsLogspaceComputableFn (k + 1) oSafe :=
    ls_ifLt hi_w hno_w hi_w (ls_const 0)
  have hoSafe_bnd : ∀ N a, oSafe N a < (f_w N a + 2) ^ (Kno + 1) := by
    intro N a; dsimp only [oSafe]
    split_ifs with hlt
    · have hb := hKno (f_w N a) Fin.elim0 (fun i => Fin.elim0 i)
      exact lt_of_lt_of_le (lt_trans hlt hb) (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    · exact Nat.pos_of_ne_zero (by positivity)
  have liftG : ∀ (g : ℕ → (Fin 1 → ℕ) → ℕ) (hg : IsLogspaceComputableFn 1 g)
      (hzero : ∀ m x, ¬ x < (C m Fin.elim0).numGates → g m (fun _ => x) = 0),
      IsLogspaceComputableFn (k + 1) (fun N a => g (f_w N a) (fun _ => a (Fin.last k))) := by
    intro g hg hzero
    have hsub := isLogspaceComputableFn_substN_1_bounded g hg f_w gSafe hf_w hgSafe (Kng + 1) hgSafe_bnd
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hng_w hsub (ls_const 0))
    dsimp only [gSafe]
    by_cases hlt : a (Fin.last k) < (C (f_w N a) Fin.elim0).numGates
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, hzero _ _ hlt]
  have helim : ∀ p : Fin 0 → ℕ, p = Fin.elim0 := fun p => funext fun i => Fin.elim0 i
  refine ⟨hni, hng, hno, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun N a => ?_)
      (liftG _ hC.gateTag_comp (fun m x h => by dsimp only; rw [helim (fun _ => x), dif_neg h]))
    dsimp only [f_w]; rw [helim (fun _ => a (Fin.last k))]
  · refine isLogspaceComputableFn_congr (fun N a => ?_)
      (liftG _ hC.gateArg1_comp (fun m x h => by dsimp only; rw [helim (fun _ => x), dif_neg h]))
    dsimp only [f_w]; rw [helim (fun _ => a (Fin.last k))]
  · refine isLogspaceComputableFn_congr (fun N a => ?_)
      (liftG _ hC.gateArg2_comp (fun m x h => by dsimp only; rw [helim (fun _ => x), dif_neg h]))
    dsimp only [f_w]; rw [helim (fun _ => a (Fin.last k))]
  · refine isLogspaceComputableFn_congr (fun N a => ?_)
      (liftG _ hC.depth_comp (fun m x h => by dsimp only; rw [helim (fun _ => x), dif_neg h]))
    dsimp only [f_w]; rw [helim (fun _ => a (Fin.last k))]
  · have hsub := isLogspaceComputableFn_substN_1_bounded _ hC.outputGate_comp f_w oSafe hf_w hoSafe (Kno + 1) hoSafe_bnd
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hno_w hsub (ls_const 0))
    dsimp only [f_w, oSafe]
    by_cases h : a (Fin.last k) < (C (f N fun i => a i.castSucc) Fin.elim0).numOutputs
    · rw [dif_pos h, if_pos h, if_pos h, helim (fun _ => a (Fin.last k)), dif_pos h]
    · rw [dif_neg h, if_neg h]

lemma boolMatPowBatchCircuit_hasParamDirectGen_param {k : ℕ}
    (m : ℕ → (Fin k → ℕ) → ℕ) (hm : IsLogspaceComputableFn k m) :
    HasParamDirectCircuitGen k (fun N p => boolMatPowBatchCircuit (m N p)) :=
  hasParamDirectCircuitGen_substN_zero (fun n _ => boolMatPowBatchCircuit n)
    boolMatPowBatchCircuit_hasParamDirectGen m hm

end SubstN

/-! ### Fully Parameterized `iterMulCircuit` Uniformity -/

lemma iterMulCircuit_hasParamDirectGen_param {k : ℕ}
    (m b : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun N p => iterMulCircuit (m N p) (b N p)) := by
  let wFn : ℕ → (Fin k → ℕ) → ℕ := fun N p => max (m N p * b N p) 2
  have hwFn : IsLogspaceComputableFn k wFn := ls_max (ls_mul hm hb) (ls_const 2)
  let oneIdFn : ∀ N p, Fin (wFn N p) → Bool := fun _ _ i => decide (i.1 = 0)
  have hconst : HasParamDirectCircuitGen k (fun N p => constCircuit 0 (wFn N p) (oneIdFn N p)) := by
    refine constCircuit_hasParamDirectGen (fun _ _ => 0) wFn oneIdFn (ls_const 0) hwFn ?_
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w (isLogspaceComputableFn_weakenLast hwFn)
        (ls_ifEq hi_w (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
    dsimp only [oneIdFn]
    by_cases hlt : a (Fin.last k) < wFn N fun i => a i.castSucc
    · by_cases h0 : a (Fin.last k) = 0 <;> simp [hlt, h0]
    · simp [hlt]
  let mNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => if m N p = 0 then 1 else m N p
  let bNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => if b N p = 0 then 1 else b N p
  have hmNZ : IsLogspaceComputableFn k mNZ := ls_ite0 hm hm (ls_const 1)
  have hbNZ : IsLogspaceComputableFn k bNZ := ls_ite0 hb hb (ls_const 1)
  have hmNZ_ne : ∀ N p, mNZ N p ≠ 0 := fun N p => by dsimp only [mNZ]; split_ifs <;> omega
  have hbNZ_ne : ∀ N p, bNZ N p ≠ 0 := fun N p => by dsimp only [bNZ]; split_ifs <;> omega
  let wNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => max (mNZ N p * bNZ N p) 2
  have hwNZ : IsLogspaceComputableFn k wNZ := ls_max (ls_mul hmNZ hbNZ) (ls_const 2)
  have hmb : IsLogspaceComputableFn k (fun N p => mNZ N p * bNZ N p) := ls_mul hmNZ hbNZ
  have hmw : IsLogspaceComputableFn k (fun N p => mNZ N p * wNZ N p) := ls_mul hmNZ hwNZ
  have hsignExt : HasParamDirectCircuitGen k (fun N p =>
      wirePermCircuit (mNZ N p * bNZ N p) (mNZ N p * wNZ N p) fun i =>
        let q := i.1 / wNZ N p
        let loc := i.1 % wNZ N p
        have hq : q < mNZ N p := div_lt_of_lt_mul_left i.isLt
        if hloc : loc < bNZ N p then ⟨q * bNZ N p + loc, mul_add_lt_mul_left hq hloc⟩
        else ⟨q * bNZ N p + (bNZ N p - 1),
          mul_add_lt_mul_left hq (Nat.sub_lt (Nat.pos_of_ne_zero (hbNZ_ne N p)) Nat.zero_lt_one)⟩) := by
    refine wirePermCircuit_hasParamDirectGen _ _ _ hmb hmw ?_
    have hb_w := isLogspaceComputableFn_weakenLast hbNZ
    have hw_w := isLogspaceComputableFn_weakenLast hwNZ
    have hmw_w := isLogspaceComputableFn_weakenLast hmw
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    have hq := ls_div hi_w hw_w
    have hloc := ls_mod hi_w hw_w
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w hmw_w
        (ls_ifLt hloc hb_w (ls_add (ls_mul hq hb_w) hloc)
          (ls_add (ls_mul hq hb_w) (ls_sub hb_w (ls_const 1))))
        (ls_const 0))
    dsimp only; split_ifs <;> rfl
  have htree : HasParamDirectCircuitGen k (fun N p =>
      binaryTreeCombineCircuit (mNZ N p) (wNZ N p) (mulTruncCircuit (wNZ N p))
        (mulTruncCircuit_numInputs (wNZ N p)) (mulTruncCircuit_numOutputs (wNZ N p))
        (fun i => decide (i.1 = 0))) := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen k mNZ wNZ (fun N p => mulTruncCircuit (wNZ N p))
      (fun N p => mulTruncCircuit_numInputs (wNZ N p)) (fun N p => mulTruncCircuit_numOutputs (wNZ N p))
      (fun _ _ i => decide (i.1 = 0)) hmNZ hwNZ (mulTruncCircuit_hasParamDirectGen_param wNZ hwNZ) ?_
    have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := ls_proj (Fin.last k)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hi_w (isLogspaceComputableFn_weakenLast hwNZ)
        (ls_ifEq hi_w (ls_const 0) (ls_const 1) (ls_const 0)) (ls_const 0))
    dsimp only
    by_cases hlt : a (Fin.last k) < wNZ N fun i => a i.castSucc
    · by_cases h0 : a (Fin.last k) = 0 <;> simp [hlt, h0]
    · simp [hlt]
  have hnzCore : HasParamDirectCircuitGen k (fun N p => iterMulCircuitNZ (mNZ N p) (bNZ N p) (hmNZ_ne N p) (hbNZ_ne N p)) := by
    dsimp only [iterMulCircuitNZ]
    exact composeCircuit_inr_id_gen _ _ hsignExt htree (fun N p i => by
      have hi : i.1 < mNZ N p * wNZ N p := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      rw [wirePermCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr (fun N p => ?_)
    (hasParamDirectCircuitGen_ite m _ _ hm hconst (hasParamDirectCircuitGen_ite b _ _ hb hconst hnzCore))
  by_cases hm0 : m N p = 0
  · rw [if_pos hm0]; dsimp only [iterMulCircuit, wFn, oneIdFn]; rw [dif_pos hm0]
  · rw [if_neg hm0]
    by_cases hb0 : b N p = 0
    · rw [if_pos hb0]; dsimp only [iterMulCircuit, wFn, oneIdFn]; rw [dif_neg hm0, dif_pos hb0]
    · rw [if_neg hb0]
      exact iterMulCircuit_nz_congr (by dsimp only [mNZ]; rw [if_neg hm0])
        (by dsimp only [bNZ]; rw [if_neg hb0]) (hmNZ_ne N p) (hbNZ_ne N p)

end RealCorankOneMonoids

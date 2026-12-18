import Geppetto

open LeanSVM

private theorem close_rd (st : SvmState) (a b v : UInt64)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64)
    (hd : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) :
    (st.writeU64 a v).readU64 b = st.readU64 b := by
  have ha8 : (a + 8).toNat = a.toNat + 8 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
  have hb8 : (b + 8).toNat = b.toNat + 8 := by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
  have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
  apply SvmState.readU64_writeU64_disjoint
  · rcases hd with h | h
    · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by rw [ha8]; omega))
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by rw [hb8]; omega))
  · exact UInt64.le_iff_toNat_le.mpr (by omega)
  · exact UInt64.le_iff_toNat_le.mpr (by omega)

set_option maxHeartbeats 1600000 in
open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- Nat bounds for all addresses involved.
  have htgtNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    have h2 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hT : ∀ off : UInt64, off.toNat ≤ 96 →
      (target + off).toNat = target.toNat + off.toNat := by
    intro off hoff
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  have hT40 : (target + 40).toNat = target.toNat + 40 := hT 40 (by decide)
  have hT48 : (target + 40 + 8).toNat = target.toNat + 48 := by
    have := hT 48 (by decide)
    rwa [UInt64.add_assoc] 
  have hT56 : (target + 40 + 16).toNat = target.toNat + 56 := by
    have := hT 56 (by decide)
    rwa [UInt64.add_assoc]
  have hT64 : (target + 40 + 24).toNat = target.toNat + 64 := by
    have := hT 64 (by decide)
    rwa [UInt64.add_assoc]
  have hT72 : (target + 72).toNat = target.toNat + 72 := hT 72 (by decide)
  have hT80 : (target + 80).toNat = target.toNat + 80 := hT 80 (by decide)
  have hT88 : (target + 88).toNat = target.toNat + 88 := hT 88 (by decide)
  have hT96 : (target + 88 + 8).toNat = target.toNat + 96 := by
    have := hT 96 (by decide)
    rwa [UInt64.add_assoc]
  have hrNat : (recipient + 72).toNat ≤ 2 ^ 64 - 9 := by
    have hrec72 : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
    have h1 := UInt64.le_iff_toNat_le.mp hrec72
    have h2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have hdisjNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have hd' : recipient + 72 + 8 ≤ target + 40 := hd
      have h1 := UInt64.le_iff_toNat_le.mp hd'
      have e1 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (by have h8 : (8 : UInt64).toNat = 8 := rfl; omega)
      omega
    · right
      have hd' : target + 88 + 8 ≤ recipient + 72 := hd
      have h1 := UInt64.le_iff_toNat_le.mp hd'
      omega
  -- Unfold close, following the precondition proof's case split.
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp only [Bool.not_false, ↓reduceIte, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            obtain ⟨-, hnewRec, -, hsadd⟩ := hspec
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            split at h
            · cases h
              refine ⟨?_, ?_, ?_, ?_⟩
              · show ((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 88) 0).writeU64 (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (target + 72) = 0
                rw [close_rd, close_rd, close_rd, close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> omega
              · show ((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 88) 0).writeU64 (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (recipient + 72) =
                  s.readU64 (recipient + 72) + s.readU64 (target + 72)
                rw [close_rd, close_rd, close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> first | omega | exact hnewRec
              · show ((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 88) 0).writeU64 (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (target + 80) = 0
                rw [close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> omega
              · intro k hk
                show ((((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 88) 0).writeU64 (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).mem (target + 40 + k) = 0
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hkx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [UInt64.toNat_add, hT40]
                  exact Nat.mod_eq_of_lt (by omega)
                by_cases hk8 : k.toNat < 8
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                · by_cases hk16 : k.toNat < 16
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                      LeanSVM.CPI.mem_writeU64_outside_nat,
                      LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                  · by_cases hk24 : k.toNat < 24
                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                        LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                    · rw [LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
            · cases h
              refine ⟨?_, ?_, ?_, ?_⟩
              · show (((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (target + 72) = 0
                rw [close_rd, close_rd, close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> omega
              · show (((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (recipient + 72) =
                  s.readU64 (recipient + 72) + s.readU64 (target + 72)
                rw [close_rd, close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> first | omega | exact hnewRec
              · show (((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).readU64 (target + 80) = 0
                rw [close_rd, close_rd, close_rd, close_rd,
                  SvmState.readU64_writeU64_same] <;> omega
              · intro k hk
                show (((s.writeU64 (target + 72) 0).writeU64 (recipient + 72) newRec).writeU64
                    (target + 80) 0 |>.writeU64 (target + 40) 0
                    |>.writeU64 (target + 40 + 8) 0 |>.writeU64 (target + 40 + 16) 0
                    |>.writeU64 (target + 40 + 24) 0).mem (target + 40 + k) = 0
                have hkNat : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hkx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [UInt64.toNat_add, hT40]
                  exact Nat.mod_eq_of_lt (by omega)
                by_cases hk8 : k.toNat < 8
                · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_outside_nat,
                    LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                · by_cases hk16 : k.toNat < 16
                  · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                      LeanSVM.CPI.mem_writeU64_outside_nat,
                      LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                  · by_cases hk24 : k.toNat < 24
                    · rw [LeanSVM.CPI.mem_writeU64_outside_nat,
                        LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
                    · rw [LeanSVM.CPI.mem_writeU64_zero_inside] <;> omega
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h

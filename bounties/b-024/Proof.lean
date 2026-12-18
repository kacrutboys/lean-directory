import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, h⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  have hmem : readByWidth
        (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w)
        (effectiveAddr (s.regs.get dst) off) w =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
    cases w <;> simp only [readByWidth, writeByWidth, Width.bytes] <;>
      first
        | exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
        | (unfold readU16
           show (writeU16 s.mem _ _).read _ % 256 +
               (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
           rw [writeU16_read_at_0, writeU16_read_at_1]; omega)
        | exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
        | exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
  have hstx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    simp only [step, writable, if_true]
  rw [hstx]
  simp only [step, sameAddr, hrange, if_true]
  rw [RegFile.get_set_self _ _ _ notFp]
  exact hmem

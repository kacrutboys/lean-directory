import LeanBunker.Action

open LeanSVM LeanSVM.Verify

private theorem takeOpt_spec (p len off size : UInt64) (s s' : SvmState)
    (r : Bool × UInt64 × UInt64)
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s.readU8 (p + off) = (if r.1 then 1 else 0) ∧
      r.2.2 = off + 1 + (if r.1 then size else 0) ∧ s' = s := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, flag, s2, h2, h⟩ := h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp h1; have hs2 := hs.symm; subst hs2
  obtain ⟨rfl, hs⟩ := (loadU8_ok_iff _ _ _ _ _).mp h2; have hs2 := hs.symm; subst hs2
  by_cases hf : s.readU8 (p + off) = 0
  · simp only [hf, beq_self_eq_true, ↓reduceIte, pure_ok_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [hf], by simp, rfl⟩
  · have hne : (s.readU8 (p + off) == 0) = false := by
      simp [hf]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, bind_ok_iff] at h
    obtain ⟨_, s3, h3, h⟩ := h
    obtain ⟨hcond, hs⟩ := (require_ok_iff _ _ _ _ _).mp h3; have hs2 := hs.symm; subst hs2
    have hflag : s.readU8 (p + off) = 1 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact hcond.1
    simp only [pure_ok_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [hflag], by simp, rfl⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, tag, s2, h2, h⟩ := h
  obtain ⟨-, hs⟩ := (require_ok_iff _ _ _ _ _).mp h1; have hs2 := hs.symm; subst hs2
  obtain ⟨rfl, hs⟩ := (loadU8_ok_iff _ _ _ _ _).mp h2; have hs2 := hs.symm; subst hs2
  by_cases ht0 : s.readU8 (p + 0) = 0
  · simp only [ht0, beq_self_eq_true, ↓reduceIte, bind_ok_iff] at h
    obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
    obtain ⟨hlen, hs⟩ := (require_ok_iff _ _ _ _ _).mp h3; have hs2 := hs.symm; subst hs2
    obtain ⟨-, hs⟩ := (loadU64_ok_iff _ _ _ _ _).mp h4; have hs2 := hs.symm; subst hs2
    simp only [pure_ok_iff] at h
    obtain ⟨rfl, -⟩ := h
    left
    refine ⟨rfl, ?_⟩
    simp only [beq_iff_eq] at hlen
    exact hlen
  · have hne0 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_WITHDRAW) = false := by
      exact beq_false_of_ne ht0
    simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases ht1 : s.readU8 (p + 0) = 1
    · simp only [ht1, LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER, beq_self_eq_true,
        ↓reduceIte, bind_ok_iff] at h
      obtain ⟨_, s3, h3, h⟩ := h
      obtain ⟨hlen, hs⟩ := (require_ok_iff _ _ _ _ _).mp h3; have hs2 := hs.symm; subst hs2
      simp only [pure_ok_iff] at h
      obtain ⟨rfl, -⟩ := h
      right; left
      refine ⟨rfl, ?_⟩
      simp only [beq_iff_eq] at hlen
      exact hlen
    · have hne1 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER) = false := by
        exact beq_false_of_ne ht1
      simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases ht2 : s.readU8 (p + 0) = 2
      · simp only [ht2, LeanBunker.Action.TAG_SET_LOCKUP, beq_self_eq_true, ↓reduceIte,
          bind_ok_iff] at h
        obtain ⟨r1, s3, h3, r2, s4, h4, r3, s5, h5, _, s6, h6, h⟩ := h
        obtain ⟨hf1, ho1, hs⟩ := takeOpt_spec p len 33 8 s s3 r1 h3; have hs2 := hs.symm; subst hs2
        obtain ⟨hf2, ho2, hs⟩ := takeOpt_spec p len r1.2.2 8 s s4 r2 h4; have hs2 := hs.symm; subst hs2
        obtain ⟨hf3, ho3, hs⟩ := takeOpt_spec p len r2.2.2 32 s s5 r3 h5; have hs2 := hs.symm; subst hs2
        obtain ⟨hlen, hs⟩ := (require_ok_iff _ _ _ _ _).mp h6; have hs2 := hs.symm; subst hs2
        simp only [beq_iff_eq] at hlen
        -- Remaining: two conditional loads and the pure return.
        cases hb1 : r1.1 <;> cases hb2 : r2.1 <;>
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h <;>
          obtain ⟨-, -, -, -, -, -, rfl, -⟩ := h
        all_goals
          right; right; left
          rw [hb1] at hf1 ho1
          rw [hb2] at hf2 ho2
          cases hb3 : r3.1 <;> rw [hb3] at hf3 ho3 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hf1 hf2 hf3 ho1 ho2 ho3 ⊢ <;>
            rw [ho1] at hf2 ho2 <;> rw [ho2] at hf3 ho3 <;>
            refine ⟨trivial, hf1, ?_, ?_, ?_⟩ <;> first | ((try rw [UInt64.add_assoc]); simpa only [UInt64.reduceAdd] using hf2) | ((try rw [UInt64.add_assoc]); (try rw [UInt64.add_assoc]); simpa only [UInt64.reduceAdd] using hf3) | (have hlen2 := hlen.symm.trans ho3; simpa using hlen2)
      · have hne2 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_LOCKUP) = false := by
          exact beq_false_of_ne ht2
        simp only [hne2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases ht3 : s.readU8 (p + 0) = 3
        · simp only [ht3, LeanBunker.Action.TAG_REPLACE_KEY, beq_self_eq_true, ↓reduceIte,
            bind_ok_iff] at h
          obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
          obtain ⟨hlen, hs⟩ := (require_ok_iff _ _ _ _ _).mp h3; have hs2 := hs.symm; subst hs2
          obtain ⟨-, hs⟩ := (loadU8_ok_iff _ _ _ _ _).mp h4; have hs2 := hs.symm; subst hs2
          simp only [pure_ok_iff] at h
          obtain ⟨rfl, -⟩ := h
          right; right; right; left
          refine ⟨rfl, ?_⟩
          simp only [beq_iff_eq, LeanBunker.Action.REPLACE_KEY_LEN,
            LeanBunker.RAW_PUBKEY_LEN] at hlen
          exact hlen
        · have hne3 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_REPLACE_KEY) = false := by
            exact beq_false_of_ne ht3
          simp only [hne3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases ht4 : s.readU8 (p + 0) = 4
          · simp only [ht4, LeanBunker.Action.TAG_SET_THRESHOLD, beq_self_eq_true, ↓reduceIte,
              bind_ok_iff] at h
            obtain ⟨_, s3, h3, _, s4, h4, h⟩ := h
            obtain ⟨hlen, hs⟩ := (require_ok_iff _ _ _ _ _).mp h3; have hs2 := hs.symm; subst hs2
            obtain ⟨-, hs⟩ := (loadU8_ok_iff _ _ _ _ _).mp h4; have hs2 := hs.symm; subst hs2
            simp only [pure_ok_iff] at h
            obtain ⟨rfl, -⟩ := h
            right; right; right; right
            refine ⟨rfl, ?_⟩
            simp only [beq_iff_eq] at hlen
            exact hlen
          · have hne4 : (s.readU8 (p + 0) == LeanBunker.Action.TAG_SET_THRESHOLD) = false := by
              exact beq_false_of_ne ht4
            simp only [hne4, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

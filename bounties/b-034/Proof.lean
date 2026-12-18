import LeanGuard

open LeanGuard

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem option_bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    omega

private theorem encLE_decLE_of_length {w : Nat} {bs : Bytes} (h : bs.length = w) :
    encLE w (decLE bs) = bs := by
  induction w generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at h
  | succ w ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hlen : bs.length = w := by simpa using h
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      simp only [decLE, encLE]
      have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
      have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
      rw [hmod, hdiv, ih hlen]
      simp

private theorem takeN_spec {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · cases h
    exact ⟨List.length_take_of_le ‹_›, List.take_append_drop w bs⟩
  · cases h

private theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : encLE w n ++ r = bs := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hkapp⟩ := takeN_spec ht
    rw [encLE_decLE_of_length hklen]
    exact hkapp

private theorem decCompact_spec {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : encCompact n ++ r = bs := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 t =>
    have hb0 : b0.toNat < 256 := UInt8.toNat_lt b0
    by_cases h0 : b0 < 0x80
    · have h0' : b0.toNat < 128 := h0
      simp [decCompact, h0] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encCompact, h0']
    · have h0' : 128 ≤ b0.toNat := Nat.le_of_not_lt h0
      cases t with
      | nil => simp [decCompact, h0] at h
      | cons b1 t =>
        have hb1 : b1.toNat < 256 := UInt8.toNat_lt b1
        by_cases h1 : b1 < 0x80
        · have h1' : b1.toNat < 128 := h1
          by_cases hb1z : b1 = 0
          · simp [decCompact, h0, hb1z] at h
          · have hb1z' : b1.toNat ≠ 0 := by
              intro hz
              apply hb1z
              have : UInt8.ofNat b1.toNat = UInt8.ofNat 0 := by rw [hz]
              simpa using this
            simp [decCompact, h0, h1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have hn1 : 128 ≤ b0.toNat - 0x80 + 128 * b1.toNat := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have e2 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            unfold encCompact
            rw [ite_eq_right (by omega), ite_eq_left hn2]
            rw [e1, e2]
            simp only [UInt8.ofNat_toNat, List.cons_append, List.nil_append]
        · have h1' : 128 ≤ b1.toNat := Nat.le_of_not_lt h1
          cases t with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 t =>
            have hb2 : b2.toNat < 256 := UInt8.toNat_lt b2
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, h2] at h
            · have hb2z : b2 ≠ 0 := fun hz => h2 (Or.inl hz)
              have hb23 : ¬ b2 > 3 := fun hz => h2 (Or.inr hz)
              have hb2z' : b2.toNat ≠ 0 := by
                intro hz
                apply hb2z
                have : UInt8.ofNat b2.toNat = UInt8.ofNat 0 := by rw [hz]
                simpa using this
              have hb23' : b2.toNat ≤ 3 := Nat.le_of_not_lt hb23
              simp [decCompact, h0, h1, hb2z, hb23] at h
              obtain ⟨rfl, rfl⟩ := h
              have hn1 : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80 := by omega
              have hn2 : ¬ b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000 := by omega
              have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have e3 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              unfold encCompact
              rw [ite_eq_right hn1, ite_eq_right hn2]
              rw [e1, e2, e3]
              simp only [UInt8.ofNat_toNat, List.cons_append, List.nil_append]

private def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private theorem readKeys_spec {n : Nat} {bs r : Bytes} {ks : List Pubkey}
    (h : readKeys n bs = some (ks, r)) : ks.length = n ∧ ks.flatten ++ r = bs := by
  induction n generalizing bs ks r with
  | zero =>
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    unfold readKeys at h
    obtain ⟨⟨k, r1⟩, ht, h⟩ := option_bind_some h
    obtain ⟨⟨ks', r2⟩, hk, h⟩ := option_bind_some h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hkapp⟩ := takeN_spec ht
    obtain ⟨hlen, happ⟩ := ih hk
    constructor
    · simp [hlen]
    · simp only [List.flatten_cons, List.append_assoc]
      rw [happ, hkapp]

private theorem readIx_spec {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) : encIx ix ++ r = bs := by
  unfold readIx at h
  obtain ⟨⟨p, r1⟩, h1, h⟩ := option_bind_some h
  obtain ⟨⟨na, r2⟩, h2, h⟩ := option_bind_some h
  obtain ⟨⟨as, r3⟩, h3, h⟩ := option_bind_some h
  obtain ⟨⟨nd, r4⟩, h4, h⟩ := option_bind_some h
  obtain ⟨⟨d, r5⟩, h5, h⟩ := option_bind_some h
  simp at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨haslen, hasapp⟩ := takeN_spec h3
  obtain ⟨hdlen, hdapp⟩ := takeN_spec h5
  have hmap : (as.map UInt8.toNat).map UInt8.ofNat = as := by
    have hfun : UInt8.ofNat ∘ UInt8.toNat = id := funext fun x => UInt8.ofNat_toNat
    rw [List.map_map, hfun, List.map_id]
  have hlen : (as.map UInt8.toNat).length = na := by simp [haslen]
  unfold encIx
  simp only [hlen, hdlen, hmap, List.append_assoc]
  rw [hdapp, decCompact_spec h4, hasapp, decCompact_spec h2, readLE_spec h1]

private theorem readIxs_spec {n : Nat} {bs r : Bytes} {ixs : List CIx}
    (h : readIxs n bs = some (ixs, r)) :
    ixs.length = n ∧ (ixs.map encIx).flatten ++ r = bs := by
  induction n generalizing bs ixs r with
  | zero =>
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    unfold readIxs at h
    obtain ⟨⟨ix, r1⟩, h1, h⟩ := option_bind_some h
    obtain ⟨⟨ixs', r2⟩, h2, h⟩ := option_bind_some h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, happ⟩ := ih h2
    constructor
    · simp [hlen]
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [happ, readIx_spec h1]

private def encBody (hdr : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  encLE 1 hdr.numSig ++ encLE 1 hdr.numROSigned ++ encLE 1 hdr.numROUnsigned ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ (ixs.map encIx).flatten

private theorem decodeBody_spec {bs rest : Bytes} {hdr : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (hdr, keys, bh, ixs, rest)) :
    encBody hdr keys bh ixs ++ rest = bs := by
  unfold decodeBody at h
  obtain ⟨⟨s, r1⟩, h1, h⟩ := option_bind_some h
  obtain ⟨⟨ros, r2⟩, h2, h⟩ := option_bind_some h
  obtain ⟨⟨rou, r3⟩, h3, h⟩ := option_bind_some h
  obtain ⟨⟨nk, r4⟩, h4, h⟩ := option_bind_some h
  obtain ⟨⟨ks, r5⟩, h5, h⟩ := option_bind_some h
  obtain ⟨⟨bh', r6⟩, h6, h⟩ := option_bind_some h
  obtain ⟨⟨ni, r7⟩, h7, h⟩ := option_bind_some h
  obtain ⟨⟨ixs', r8⟩, h8, h⟩ := option_bind_some h
  simp at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hklen, hkapp⟩ := readKeys_spec h5
  obtain ⟨hilen, hiapp⟩ := readIxs_spec h8
  obtain ⟨-, hbapp⟩ := takeN_spec h6
  unfold encBody
  simp only [hklen, hilen, List.append_assoc]
  rw [hiapp, decCompact_spec h7, hbapp, hkapp, decCompact_spec h4,
    readLE_spec h3, readLE_spec h2, readLE_spec h1]

private theorem lookupsTail_spec {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hc : decCompact r with
  | none => rw [hc] at h; cases h
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [hc] at h
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have := decCompact_spec hc
        simpa [encCompact] using this.symm
      | cons x xs => cases h
    | succ n => cases h

private theorem need_some {α : Type} {o : Option α} {a : α} {r : Reason}
    (h : need o r = .ok a) : o = some a := by
  unfold need at h
  cases o with
  | none => cases h
  | some a' => cases h; rfl

private theorem decodeMessage_spec {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) :
    b = (if m.versioned then [0x80] else []) ++
      encBody m.header m.keys m.blockhash m.ixs ++ (if m.versioned then [0] else []) := by
  cases b with
  | nil => cases h
  | cons b0 t =>
    by_cases h0 : b0 < 0x80
    · unfold decodeMessage at h
      simp only [h0, ↓reduceIte] at h
      obtain ⟨⟨ver, r⟩, h1, h⟩ := except_bind_ok h
      cases h1
      dsimp only [] at h
      obtain ⟨⟨hdr, keys, bh, ixs, rest⟩, h2, h⟩ := except_bind_ok h
      dsimp only [] at h
      by_cases hr : rest = []
      · simp only [hr] at h
        have hm : m = { versioned := false, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
          injection h with h'
          exact h'.symm
        subst hm
        have hbody := decodeBody_spec (need_some h2)
        simpa only [hr, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte] using hbody.symm
      · simp [hr] at h
        cases h
    · by_cases h80 : b0 = 0x80
      · subst h80
        unfold decodeMessage at h
        simp only [show ¬ (0x80 : UInt8) < 0x80 by decide, ↓reduceIte] at h
        obtain ⟨⟨ver, r⟩, h1, h⟩ := except_bind_ok h
        cases h1
        dsimp only [] at h
        obtain ⟨⟨hdr, keys, bh, ixs, rest⟩, h2, h⟩ := except_bind_ok h
        dsimp only [] at h
        obtain ⟨u, h3, h⟩ := except_bind_ok h
        have hm : m = { versioned := true, header := hdr, keys := keys, blockhash := bh, ixs := ixs } := by
          injection h with h'
          exact h'.symm
        subst hm
        have hbody := decodeBody_spec (need_some h2)
        have htail := lookupsTail_spec h3
        simp [htail, ← hbody]
      · unfold decodeMessage at h
        simp only [h0, h80, ↓reduceIte] at h
        cases h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  have key : ∀ (x : Bytes), decodeTx x = .ok m →
      ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
        x = encCompact m.header.numSig ++ sigs ++
          ((if m.versioned then [0x80] else []) ++
            encBody m.header m.keys m.blockhash m.ixs ++ (if m.versioned then [0] else [])) := by
    intro x hx
    unfold decodeTx at hx
    obtain ⟨⟨ns, r⟩, h1, hx⟩ := except_bind_ok hx
    obtain ⟨⟨sigs, r2⟩, h2, hx⟩ := except_bind_ok hx
    obtain ⟨m2, h3, hx⟩ := except_bind_ok hx
    by_cases hns : ns = m2.header.numSig
    · simp [hns] at hx
      have hm : m2 = m := by cases hx; rfl
      subst hm
      refine ⟨sigs, ?_, ?_⟩
      · obtain ⟨hlen, -⟩ := takeN_spec (need_some h2)
        rw [hlen, hns]
      · obtain ⟨-, happ⟩ := takeN_spec (need_some h2)
        have hc := decCompact_spec (need_some h1)
        have hmsg := decodeMessage_spec h3
        rw [← hc, ← happ, hmsg, hns]
        simp [List.append_assoc]
    · simp [hns] at hx
      cases hx
  obtain ⟨sigs, hlen, hb⟩ := key b h
  obtain ⟨sigs', hlen', hb'⟩ := key b' h'
  exact ⟨sigs, sigs', _, hlen, hlen', hb, hb'⟩

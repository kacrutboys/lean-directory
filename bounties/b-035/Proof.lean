import LeanGuard

open LeanGuard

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
      have hlt : decLE bs < 256 ^ w := by
        have := decLE_lt bs
        rwa [hlen] at this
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
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hklen, hkapp⟩ := takeN_spec ht
    constructor
    · have := decLE_lt k
      rwa [hklen] at this
    · rw [encLE_decLE_of_length hklen]
      exact hkapp

private theorem done_spec {α : Type} {a b : α} {r : Bytes}
    (h : done a r = some b) : b = a ∧ r = [] := by
  unfold done at h
  split at h
  · cases h
    exact ⟨rfl, ‹_›⟩
  · cases h

private theorem bind_eq_some' {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b :=
  Option.bind_eq_some_iff.mp h

private theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (match k with | none => [0] | some key => 1 :: key) ++ r = bs ∧
      ∀ key, k = some key → key.length = 32 := by
  unfold decodeOptKey at h
  split at h
  · cases h
    exact ⟨rfl, fun key hk => by cases hk⟩
  · rename_i r'
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨key, r''⟩, ht, heq⟩ := h
    simp at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hklen, hkapp⟩ := takeN_spec ht
    constructor
    · simp [← hkapp]
    · intro key' hk
      cases hk
      exact hklen
  · simp at h


open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i r
      obtain ⟨⟨n, r'⟩, hr, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hn, henc⟩ := readLE_spec hr
      refine ⟨rfl, ?_, ?_⟩
      · show n < 2 ^ 64
        exact hn
      · simp only [encodeOp]
        simpa using henc
    · simp at h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · rename_i r
      obtain ⟨⟨a, r'⟩, ha, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · simp only [encodeOp, List.cons.injEq, true_and]; simpa using ha_enc
    · rename_i r
      obtain ⟨⟨a, r₁⟩, ha, h⟩ := bind_eq_some' h
      obtain ⟨⟨d', r'⟩, hd', hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      obtain ⟨hd_lt, hd_enc⟩ := readLE_spec hd'
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · show d' < 2 ^ 8; exact hd_lt
      · simp only [encodeOp, List.cons.injEq, true_and]
        rw [← ha_enc, ← hd_enc]; simp
    · rename_i r
      obtain ⟨⟨a, r'⟩, ha, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · simp only [encodeOp, List.cons.injEq, true_and]; simpa using ha_enc
    · rename_i r
      obtain ⟨⟨a, r₁⟩, ha, h⟩ := bind_eq_some' h
      obtain ⟨⟨d', r'⟩, hd', hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      obtain ⟨hd_lt, hd_enc⟩ := readLE_spec hd'
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · show d' < 2 ^ 8; exact hd_lt
      · simp only [encodeOp, List.cons.injEq, true_and]
        rw [← ha_enc, ← hd_enc]; simp
    · rename_i r
      obtain ⟨⟨t, r₁⟩, ht, h⟩ := bind_eq_some' h
      obtain ⟨⟨k', r'⟩, hk, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ht_lt, ht_enc⟩ := readLE_spec ht
      obtain ⟨hk_enc, hk_len⟩ := decodeOptKey_spec hk
      refine ⟨rfl, ⟨?_, hk_len⟩, ?_⟩
      · show t < 2 ^ 8; exact ht_lt
      · cases k' with
        | none =>
          simp only [encodeOp]
          rw [← ht_enc]
          simp at hk_enc ⊢
          rw [← hk_enc]
        | some key =>
          simp only [encodeOp]
          rw [← ht_enc]
          simp at hk_enc ⊢
          rw [← hk_enc]
    · rename_i r
      obtain ⟨rfl, rfl⟩ := done_spec h
      exact ⟨rfl, by simp [Op.WellFormed], rfl⟩
    · rename_i r
      obtain ⟨⟨a, r'⟩, ha, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      refine ⟨rfl, ?_, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · simp only [encodeOp, List.cons.injEq, true_and]; simpa using ha_enc
    · rename_i r
      obtain ⟨⟨a, r₁⟩, ha, h⟩ := bind_eq_some' h
      obtain ⟨⟨d', r'⟩, hd', hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_lt, ha_enc⟩ := readLE_spec ha
      obtain ⟨hd_lt, hd_enc⟩ := readLE_spec hd'
      refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
      · show a < 2 ^ 64; exact ha_lt
      · show d' < 2 ^ 8; exact hd_lt
      · simp only [encodeOp, List.cons.injEq, true_and]
        rw [← ha_enc, ← hd_enc]; simp
    · simp at h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      obtain ⟨⟨u, r'⟩, hu, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hu_lt, hu_enc⟩ := readLE_spec hu
      refine ⟨rfl, ?_, ?_⟩
      · show u < 2 ^ 32; exact hu_lt
      · simp only [encodeOp, List.cons.injEq, true_and]; simpa using hu_enc
    · rename_i r
      obtain ⟨⟨p', r'⟩, hp, hd⟩ := bind_eq_some' h
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hp_lt, hp_enc⟩ := readLE_spec hp
      refine ⟨rfl, ?_, ?_⟩
      · show p' < 2 ^ 64; exact hp_lt
      · simp only [encodeOp, List.cons.injEq, true_and]; simpa using hp_enc
    · simp at h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · rename_i r
      obtain ⟨⟨a, r'⟩, ha, hd⟩ := bind_eq_some' he
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨ha_len, ha_app⟩ := takeN_spec ha
      refine ⟨rfl, ha_len, ?_⟩
      simp only [encodeOp, List.cons.injEq, true_and]; simpa using ha_app
    · rename_i r
      obtain ⟨⟨h', r'⟩, hh, hd⟩ := bind_eq_some' he
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hh_len, hh_app⟩ := takeN_spec hh
      refine ⟨rfl, hh_len, ?_⟩
      simp only [encodeOp, List.cons.injEq, true_and]; simpa using hh_app
    · rename_i r
      obtain ⟨⟨ph, r₁⟩, hph, he⟩ := bind_eq_some' he
      obtain ⟨⟨pay, r₂⟩, hpay, he⟩ := bind_eq_some' he
      obtain ⟨⟨salt, r₃⟩, hsalt, he⟩ := bind_eq_some' he
      obtain ⟨⟨n, r₄⟩, hn, he⟩ := bind_eq_some' he
      obtain ⟨⟨pr, r₅⟩, hpr, he⟩ := bind_eq_some' he
      obtain ⟨⟨pv, r'⟩, hpv, hd⟩ := bind_eq_some' he
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hph_len, hph_app⟩ := takeN_spec hph
      obtain ⟨hpay_len, hpay_app⟩ := takeN_spec hpay
      obtain ⟨hsalt_len, hsalt_app⟩ := takeN_spec hsalt
      obtain ⟨hn_lt, hn_enc⟩ := readLE_spec hn
      obtain ⟨hpr_len, hpr_app⟩ := takeN_spec hpr
      obtain ⟨hpv_len, hpv_app⟩ := takeN_spec hpv
      refine ⟨rfl, ⟨hph_len, hpay_len, hsalt_len, ?_, hpv_len⟩, ?_⟩
      · show pr.length < 2 ^ 32
        rw [hpr_len]; exact hn_lt
      · simp only [encodeOp, List.cons.injEq, true_and]
        rw [← hph_app, ← hpay_app, ← hsalt_app, ← hn_enc, ← hpr_app]
        simp only [List.append_nil] at hpv_app
        rw [hpr_len, ← hpv_app]
    · simp at he
      obtain rfl : e = .withdraw := he.symm
      exact ⟨rfl, by simp [Op.WellFormed], rfl⟩
    · simp at he
      obtain rfl : e = .closeCommitment := he.symm
      exact ⟨rfl, by simp [Op.WellFormed], rfl⟩
    · rename_i r
      obtain ⟨⟨k', r'⟩, hk, hd⟩ := bind_eq_some' he
      obtain ⟨rfl, rfl⟩ := done_spec hd
      obtain ⟨hk_len, hk_app⟩ := takeN_spec hk
      refine ⟨rfl, hk_len, ?_⟩
      simp only [encodeOp, List.cons.injEq, true_and]; simpa using hk_app
    · simp at he
  | memo =>
    simp only [decodeOp] at h
    cases h
    exact ⟨rfl, by simp [Op.WellFormed], rfl⟩
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · simp at h
      obtain rfl : op = .ataCreateIdempotent := h.symm
      exact ⟨rfl, by simp [Op.WellFormed], rfl⟩
    · simp at h

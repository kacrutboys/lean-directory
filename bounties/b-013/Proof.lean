import FoundraSpendQuota


open LeanSVM LeanSVM.Verify in

theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)

    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)

    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))

    (addr : UInt64)

    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨

      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :

    result.readU8 addr = state.readU8 addr := by
  -- Error-code-nonzero closure lemmas
  have bind_ne : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β},
      (∀ s c s', m s = .err c s' → c ≠ 0) →
      (∀ a s c s', f a s = .err c s' → c ≠ 0) →
      ∀ s c s', (m >>= f) s = .err c s' → c ≠ 0 := by
    intro α β m f hm hf s c s' h
    change SolanaM.bind m f s = .err c s' at h
    unfold SolanaM.bind at h
    cases hm_eq : m s with
    | err c1 s1 => rw [hm_eq] at h; cases h; exact hm s c _ hm_eq
    | ok a s1 => rw [hm_eq] at h; exact hf a _ c s' h
  have pure_ne : ∀ {α : Type} (a : α), ∀ s c s', (Pure.pure a : SolanaM α) s = .err c s' → c ≠ 0 := by
    intro α a s c s' h; cases h
  have solanaPure_ne : ∀ {α : Type} (a : α), ∀ s c s', SolanaM.pure a s = .err c s' → c ≠ 0 := by
    intro α a s c s' h; cases h
  have fail_ne : ∀ {α : Type} {code : UInt64}, code ≠ 0 →
      ∀ s c s', (SolanaM.fail code : SolanaM α) s = .err c s' → c ≠ 0 := by
    intro α code hcode s c s' h; cases h; exact hcode
  have require_ne : ∀ (cond : Bool) {code : UInt64}, code ≠ 0 →
      ∀ s c s', SolanaM.require cond code s = .err c s' → c ≠ 0 := by
    intro cond code hcode s c s' h
    unfold SolanaM.require at h
    cases cond
    · exact fail_ne hcode s c s' h
    · cases h
  have ite_ne : ∀ {α : Type} {cond : Prop} [Decidable cond] {t e : SolanaM α},
      (∀ s c s', t s = .err c s' → c ≠ 0) →
      (∀ s c s', e s = .err c s' → c ≠ 0) →
      ∀ s c s', (if cond then t else e) s = .err c s' → c ≠ 0 := by
    intro α cond _ t e ht he s c s' h
    by_cases hc : cond
    · simp only [hc, ↓reduceIte] at h; exact ht s c s' h
    · simp only [hc, ↓reduceIte] at h; exact he s c s' h
  have loadU8_ne : ∀ ptr, ∀ s c s', rawLoadU8 ptr s = .err c s' → c ≠ 0 := by
    intro ptr s c s' h; cases h
  have loadU64_ne : ∀ ptr, ∀ s c s', rawLoadU64 ptr s = .err c s' → c ≠ 0 := by
    intro ptr s c s' h; cases h
  have storeU64_ne : ∀ ptr v, ∀ s c s', rawStoreU64 ptr v s = .err c s' → c ≠ 0 := by
    intro ptr v s c s' h; cases h
  have nextCursor_ne : ∀ acc, ∀ s c s', AccountView.nextCursor acc s = .err c s' → c ≠ 0 := by
    intro acc
    unfold AccountView.nextCursor
    exact bind_ne (loadU8_ne _) (fun dup => ite_ne
      (bind_ne (loadU64_ne _) (fun _ => pure_ne _)) (pure_ne _))
  have skip_ne : ∀ cursor rem, ∀ s c s', Input.skipAccounts cursor rem s = .err c s' → c ≠ 0 := by
    intro cursor rem
    suffices ∀ n : Nat, ∀ (r : UInt64) (cur : Ptr), r.toNat = n →
        ∀ s c s', Input.skipAccounts cur r s = .err c s' → c ≠ 0 from
      this rem.toNat rem cursor rfl
    intro n
    induction n with
    | zero =>
      intro r cur hr s c s' h
      have hr0 : r = 0 := UInt64.toNat_inj.mp hr
      rw [hr0] at h
      unfold Input.skipAccounts at h
      simp only [↓reduceDIte] at h
      cases h
    | succ k ih =>
      intro r cur hr s c s' h
      have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
      unfold Input.skipAccounts at h
      simp only [hne, ↓reduceDIte] at h
      exact bind_ne (nextCursor_ne cur) (fun nxt => ih (r - 1) nxt (by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega)) s c s' h
  have parse2_ne : ∀ inp, ∀ s c s', Input.parse2 inp s = .err c s' → c ≠ 0 := by
    intro inp
    unfold Input.parse2 Input.numAccounts
    exact bind_ne (loadU64_ne _) (fun n => bind_ne (require_ne _ (by decide)) (fun _ =>
      bind_ne (nextCursor_ne _) (fun acc1 => bind_ne (nextCursor_ne acc1) (fun after1 =>
        bind_ne (skip_ne after1 (n - 2)) (fun after => bind_ne (loadU64_ne after) (fun _ =>
          pure_ne _))))))
  have requireNonDup_ne : ∀ acc, ∀ s c s',
      AccountView.requireNonDup acc Err.invalidAccountData s = .err c s' → c ≠ 0 := by
    intro acc
    unfold AccountView.requireNonDup
    exact bind_ne (loadU8_ne _) (fun _ => require_ne _ (by decide))
  have requireWritable_ne : ∀ acc, ∀ s c s',
      AccountView.requireWritable acc Err.invalidAccountData s = .err c s' → c ≠ 0 := by
    intro acc
    unfold AccountView.requireWritable AccountView.isWritable
    exact bind_ne (bind_ne (loadU8_ne _) (fun _ => pure_ne _)) (fun _ => require_ne _ (by decide))
  have requireSigner_ne : ∀ acc err, err ≠ 0 → ∀ s c s',
      AccountView.requireSigner acc err s = .err c s' → c ≠ 0 := by
    intro acc err herr
    unfold AccountView.requireSigner AccountView.isSigner
    exact bind_ne (bind_ne (loadU8_ne _) (fun _ => pure_ne _)) (fun _ => require_ne _ herr)
  have pubkeyEq_ne : ∀ p1 p2, ∀ s c s', pubkeyEq p1 p2 s = .err c s' → c ≠ 0 := by
    intro p1 p2
    unfold pubkeyEq
    refine bind_ne (loadU64_ne _) (fun _ => bind_ne (loadU64_ne _) (fun _ => ite_ne (pure_ne _) ?_))
    refine bind_ne (loadU64_ne _) (fun _ => bind_ne (loadU64_ne _) (fun _ => ite_ne (pure_ne _) ?_))
    refine bind_ne (loadU64_ne _) (fun _ => bind_ne (loadU64_ne _) (fun _ => ite_ne (pure_ne _) ?_))
    exact bind_ne (loadU64_ne _) (fun _ => bind_ne (loadU64_ne _) (fun _ => pure_ne _))
  have requireKeyEq_ne : ∀ p1 p2 err, err ≠ 0 → ∀ s c s',
      requireKeyEq p1 p2 err s = .err c s' → c ≠ 0 := by
    intro p1 p2 err herr
    unfold requireKeyEq
    exact bind_ne (pubkeyEq_ne p1 p2) (fun _ => require_ne _ herr)
  have pubkeyCopy_ne : ∀ dst src, ∀ s c s', pubkeyCopy dst src s = .err c s' → c ≠ 0 := by
    intro dst src
    unfold pubkeyCopy
    exact bind_ne (loadU64_ne _) (fun _ => bind_ne (storeU64_ne _ _) (fun _ =>
      bind_ne (loadU64_ne _) (fun _ => bind_ne (storeU64_ne _ _) (fun _ =>
        bind_ne (loadU64_ne _) (fun _ => bind_ne (storeU64_ne _ _) (fun _ =>
          bind_ne (loadU64_ne _) (fun _ => storeU64_ne _ _)))))))
  have initialize_ne : ∀ quota auth budget perRequest, ∀ s c s',
      initializeQuota quota auth budget perRequest s = .err c s' → c ≠ 0 := by
    intro quota auth budget perRequest
    unfold initializeQuota AccountView.readDataU64 AccountView.writeDataU64
    exact bind_ne (requireSigner_ne quota _ (by decide)) (fun _ =>
      bind_ne (loadU64_ne _) (fun _ => bind_ne (require_ne _ (by decide)) (fun _ =>
        bind_ne (require_ne _ (by decide)) (fun _ =>
          bind_ne (pubkeyCopy_ne _ _) (fun _ =>
            bind_ne (storeU64_ne _ _) (fun _ => bind_ne (storeU64_ne _ _) (fun _ =>
              bind_ne (storeU64_ne _ _) (fun _ => bind_ne (storeU64_ne _ _) (fun _ =>
                storeU64_ne _ _)))))))))
  have reserve_ne : ∀ budget perRequest reserved expected sequence amount, ∀ s c s',
      reserve budget perRequest reserved expected sequence amount s = .err c s' → c ≠ 0 := by
    intro budget perRequest reserved expected sequence amount s c s' h
    unfold reserve at h
    split at h
    · exact fail_ne (by decide) s c s' h
    · split at h
      · exact fail_ne (by decide) s c s' h
      · split at h
        · exact fail_ne (by decide) s c s' h
        · split at h
          · exact fail_ne (by decide) s c s' h
          · cases h
  have reserveQuota_ne : ∀ quota auth sequence amount, ∀ s c s',
      reserveQuota quota auth sequence amount s = .err c s' → c ≠ 0 := by
    intro quota auth sequence amount
    unfold reserveQuota AccountView.readDataU64 AccountView.writeDataU64
    exact bind_ne (loadU64_ne _) (fun _ => bind_ne (require_ne _ (by decide)) (fun _ =>
      bind_ne (requireKeyEq_ne _ _ _ (by decide)) (fun _ =>
        bind_ne (loadU64_ne _) (fun budget => bind_ne (loadU64_ne _) (fun perRequest =>
          bind_ne (loadU64_ne _) (fun reserved => bind_ne (loadU64_ne _) (fun expected =>
            bind_ne (reserve_ne budget perRequest reserved expected sequence amount) (fun _ =>
              bind_ne (storeU64_ne _ _) (fun _ => storeU64_ne _ _)))))))))
  have entrypoint_ne : ∀ s c s', entrypoint input s = .err c s' → c ≠ 0 := by
    unfold entrypoint Input.numAccounts AccountView.dataLen loadU64
    exact bind_ne (loadU64_ne _) (fun count => bind_ne (require_ne _ (by decide)) (fun _ =>
      bind_ne (parse2_ne input) (fun parsed => bind_ne (require_ne _ (by decide)) (fun _ =>
        bind_ne (requireNonDup_ne _) (fun _ => bind_ne (requireNonDup_ne _) (fun _ =>
          bind_ne (requireWritable_ne _) (fun _ =>
            bind_ne (requireSigner_ne _ _ (by decide)) (fun _ =>
              bind_ne (requireKeyEq_ne _ _ _ (by decide)) (fun _ =>
                bind_ne (loadU64_ne _) (fun size => bind_ne (require_ne _ (by decide)) (fun _ =>
                  bind_ne (loadU64_ne _) (fun operation => bind_ne (loadU64_ne _) (fun first =>
                    bind_ne (loadU64_ne _) (fun secondArg => ite_ne
                      (initialize_ne _ _ first secondArg)
                      (ite_ne (reserveQuota_ne _ _ first secondArg)
                        (fail_ne (by decide)))))))))))))))))
  have hok : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : entrypoint input state with
    | err code s' =>
      rw [h] at accepted
      cases accepted
      exact absurd rfl (entrypoint_ne state 0 result h)
    | ok u s' => rw [h] at accepted; cases accepted; rfl
  unfold entrypoint at hok
  simp only [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, _, s2, hreq2, ⟨quota, auth, ix, pid⟩, s3, hparse,
    _, s4, hixlen, _, s5, hnd1, _, s6, hnd2, _, s7, hwrit, _, s8, hsign,
    _, s9, howner, size, s10, hsize, _, s11, hsizeReq, operation, s12, hop,
    first, s13, hfirst, secondArg, s14, hsecond, hdispatch⟩ := hok
  dsimp only at hixlen hnd1 hnd2 hwrit hsign howner hsize hop hfirst hsecond hdispatch
  -- All pre-dispatch steps are reads/checks: state is preserved.
  unfold Input.numAccounts at hcount
  rw [rawLoadU64_ok_iff] at hcount
  obtain ⟨rfl, hs1⟩ := hcount; have hs1r := hs1.symm; subst hs1r
  rw [require_ok_iff] at hreq2
  obtain ⟨hcount2, hs2⟩ := hreq2; have hs2r := hs2.symm; subst hs2r
  have hs3 : s3 = state := PureM.parse2 input state _ s3 hparse
  have hs3r := hs3.symm; subst hs3r
  rw [require_ok_iff] at hixlen
  obtain ⟨_, hs4⟩ := hixlen; have hs4r := hs4.symm; subst hs4r
  rw [AccountView.requireNonDup_ok_iff] at hnd1
  obtain ⟨_, hs5⟩ := hnd1; have hs5r := hs5.symm; subst hs5r
  rw [AccountView.requireNonDup_ok_iff] at hnd2
  obtain ⟨_, hs6⟩ := hnd2; have hs6r := hs6.symm; subst hs6r
  simp only [AccountView.requireWritable, AccountView.isWritable, bind_ok_iff,
    rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff] at hwrit
  obtain ⟨_, _, ⟨_, _, ⟨rfl, hs7a⟩, rfl, hs7b⟩, _, hs7⟩ := hwrit; have hs7ar := hs7a.symm; subst hs7ar; have hs7br := hs7b.symm; subst hs7br; have hs7r := hs7.symm; subst hs7r
  simp only [AccountView.requireSigner, AccountView.isSigner, bind_ok_iff,
    rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff] at hsign
  obtain ⟨_, _, ⟨_, _, ⟨rfl, hs8a⟩, rfl, hs8b⟩, hsigner, hs8⟩ := hsign; have hs8ar := hs8a.symm; subst hs8ar; have hs8br := hs8b.symm; subst hs8br; have hs8r := hs8.symm; subst hs8r
  rw [requireKeyEq_ok_iff] at howner
  obtain ⟨_, hs9⟩ := howner; have hs9r := hs9.symm; subst hs9r
  unfold AccountView.dataLen at hsize
  rw [rawLoadU64_ok_iff] at hsize
  obtain ⟨rfl, hs10⟩ := hsize; have hs10r := hs10.symm; subst hs10r
  rw [require_ok_iff] at hsizeReq
  obtain ⟨_, hs11⟩ := hsizeReq; have hs11r := hs11.symm; subst hs11r
  rw [loadU64_ok_iff] at hop
  obtain ⟨rfl, hs12⟩ := hop; have hs12r := hs12.symm; subst hs12r
  rw [loadU64_ok_iff] at hfirst
  obtain ⟨rfl, hs13⟩ := hfirst; have hs13r := hs13.symm; subst hs13r
  rw [loadU64_ok_iff] at hsecond
  obtain ⟨rfl, hs14⟩ := hsecond; have hs14r := hs14.symm; subst hs14r
  -- Identify quota/auth from parse2.
  unfold Input.parse2 at hparse
  simp only [bind_ok_iff] at hparse
  obtain ⟨n, t1, hn, _, t2, hreqn, acc1, t3, hacc1, after1, t4, hafter1,
    after, t5, hskip, ixLen, t6, hixLen, hpure⟩ := hparse
  unfold Input.numAccounts at hn
  rw [rawLoadU64_ok_iff] at hn
  obtain ⟨rfl, ht1⟩ := hn; have ht1r := ht1.symm; subst ht1r
  rw [require_ok_iff] at hreqn
  obtain ⟨_, ht2⟩ := hreqn; have ht2r := ht2.symm; subst ht2r
  have ht3 : t3 = state := PureM.nextCursor (Input.firstAccount input) state acc1 t3 hacc1
  have ht3r := ht3.symm; subst ht3r
  have ht4 : t4 = state := PureM.nextCursor acc1 state after1 t4 hafter1
  have ht4r := ht4.symm; subst ht4r
  have ht5 : t5 = state := PureM.skipAccounts after1 _ state after t5 hskip
  have ht5r := ht5.symm; subst ht5r
  rw [rawLoadU64_ok_iff] at hixLen
  obtain ⟨rfl, ht6⟩ := hixLen; have ht6r := ht6.symm; subst ht6r
  cases hpure
  -- Frame: both instructions write only inside the quota's 72 data bytes.
  have hnotspan : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72]
    omega
  have hoff : ∀ off : UInt64, off.toNat ≤ 64 →
      ((Input.firstAccount input) + (ABI.accDataOffset + off)).toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + off.toNat ∧
      ((Input.firstAccount input) + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64 := by
    intro off hoff
    have heq : (Input.firstAccount input) + (ABI.accDataOffset + off) = (AccountView.dataPtr (Input.firstAccount input)) + off := by
      show (Input.firstAccount input) + (ABI.accDataOffset + off) =
        ((Input.firstAccount input) + ABI.accDataOffset) + off
      rw [UInt64.add_assoc]
    rw [heq]
    constructor
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have pure_frame : ∀ {α : Type} {m : SolanaM α}, PureM m →
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) m :=
    fun hp => WritesWithin.of_pureM_any _ hp
  have write_frame : ∀ (off v : UInt64), off.toNat ≤ 64 →
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
        (AccountView.writeDataU64 (Input.firstAccount input) off v) := by
    intro off v hoff'
    obtain ⟨h1, h2⟩ := hoff off hoff'
    refine WritesWithin.weaken (fun x hx => ?_) (WritesWithin.writeDataU64 _ off v h2)
    unfold inSpan at hx ⊢
    rw [h1] at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h8] at hx
    rw [h72]
    omega
  have copy_frame : ∀ auth,
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
        (pubkeyCopy (AccountView.dataPtr (Input.firstAccount input) + authorityOffset)
          (AccountView.keyPtr auth)) := by
    intro auth
    have hdst : ((AccountView.dataPtr (Input.firstAccount input)) + authorityOffset).toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + 8 := by
      show ((AccountView.dataPtr (Input.firstAccount input)) + 8).toNat = (AccountView.dataPtr (Input.firstAccount input)).toNat + 8
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [UInt64.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
    refine WritesWithin.weaken (fun x hx => ?_)
      (WritesWithin.pubkeyCopy _ _ (by rw [hdst]; omega))
    unfold inSpan at hx ⊢
    rw [hdst] at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h32] at hx
    rw [h72]
    omega
  have init_frame : ∀ auth a b,
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (initializeQuota (Input.firstAccount input) auth a b) := by
    intro auth a b
    unfold initializeQuota
    refine WritesWithin.bind (pure_frame (PureM.requireSigner _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.require _ _)) fun _ =>
      WritesWithin.bind (copy_frame auth) fun _ =>
      WritesWithin.bind (write_frame 40 a (by decide)) fun _ =>
      WritesWithin.bind (write_frame 48 b (by decide)) fun _ =>
      WritesWithin.bind (write_frame 56 0 (by decide)) fun _ =>
      WritesWithin.bind (write_frame 64 1 (by decide)) fun _ =>
      write_frame 0 1 (by decide)
  have reserve_pure : ∀ budget perRequest reserved expected sequence amount,
      PureM (reserve budget perRequest reserved expected sequence amount) := by
    intro budget perRequest reserved expected sequence amount s x s' h
    unfold reserve at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h; rfl
  have reserve_frame : ∀ auth a b,
      WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) (reserveQuota (Input.firstAccount input) auth a b) := by
    intro auth a b
    unfold reserveQuota
    refine WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.require _ _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.requireKeyEq _ _ _)) fun _ =>
      WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun budget =>
      WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun perRequest =>
      WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun reserved =>
      WritesWithin.bind (pure_frame (PureM.readDataU64 _ _)) fun expected =>
      WritesWithin.bind (pure_frame (reserve_pure budget perRequest reserved expected a b)) fun _ =>
      WritesWithin.bind (write_frame 56 _ (by decide)) fun _ =>
      write_frame 64 _ (by decide)
  by_cases h1 : (state.readU64 (after + 8 + 0) == 1) = true
  · simp only [h1, ↓reduceIte] at hdispatch
    exact init_frame _ _ _ state () result hdispatch addr hnotspan
  · by_cases h2 : (state.readU64 (after + 8 + 0) == 2) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hdispatch
      exact reserve_frame _ _ _ state () result hdispatch addr hnotspan
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hdispatch
      cases hdispatch

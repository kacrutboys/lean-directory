import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem approve_approved_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalApprove ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact (LeanMultisig.Model.Proofs.mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_approved_mem {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int}
    (h : proposalReject ms q member now = .ok q') :
    ∀ ts, q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts' happ
      dsimp only at happ
      split at happ
      · cases happ
      · cases happ
  | _ => rw [hst] at h; cases h

private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem inv_approve {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} (hq : VoteInv ms q)
    (h : proposalApprove ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    cases approve_approved_mem h k hk with
    | inl hkm =>
        subst hkm
        exact (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' k now h).2
    | inr hkq => exact hvote k hkq
  · intro ts happ
    exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem inv_reject {ms : Multisig} {q q' : Proposal}
    {member : Pubkey} {now : Int} (hq : VoteInv ms q)
    (h : proposalReject ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvote, _⟩ := hq
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    exact hvote k (reject_approved_mem h k hk)
  · intro ts happ
    exact absurd happ (reject_not_approved h ts)

private theorem inv_create {ms : Multisig} {multisigKey creator : Pubkey}
    {txIndex : Nat} {created : Int} {p0 : Proposal}
    (h : proposalCreate ms multisigKey creator txIndex false created = .ok p0) :
    VoteInv ms p0 := by
  unfold proposalCreate at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro ts happ
  simp at happ

private theorem inv_run (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      VoteInv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p →
      VoteInv ms p := by
  intro votes
  induction votes with
  | nil =>
      intro q p hq hrun
      simp only [List.foldlM_nil] at hrun
      cases hrun
      exact hq
  | cons v vs ih =>
      intro q p hq hrun
      rw [List.foldlM_cons] at hrun
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) with
      | error e =>
          rw [hstep] at hrun
          cases hrun
      | ok q' =>
          rw [hstep] at hrun
          dsimp only [bind, Except.bind] at hrun
          apply ih q' p _ hrun
          by_cases hv : v.1 = true
          · rw [ite_eq_left hv] at hstep
            exact inv_approve hq hstep
          · have hv' : v.1 = false := by
              cases hvv : v.1 with
              | true => exact absurd hvv hv
              | false => rfl
            rw [ite_eq_right (by simp [hv'])] at hstep
            exact inv_reject hq hstep

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv := inv_run ms votes p0 p (inv_create hcreate) hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩

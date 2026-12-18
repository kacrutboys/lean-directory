import AmmMath.TickMath

open AmmMath.TickMath

/-- Factors for bits 0..18, in order. -/
private def factorList : List Nat := BIT0_FACTOR :: FACTORS.map Prod.snd

/-- Product of the chosen factor (or `Q64` for an unset bit), recursing on
successive halves of `a` so bit 0 of the current value is the next tick bit. -/
private def chosenProd : List Nat → Nat → Nat
  | [], _ => 1
  | c :: rest, a => (if a.testBit 0 then c else Q64) * chosenProd rest (a / 2)

/-- Apply chosen factors with the same recursion as `chosenProd`. -/
private def applyFactors : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: rest, a, r =>
      applyFactors rest (a / 2) (if a.testBit 0 then mulShift r c else r)

/-- Apply every factor, regardless of bits. -/
private def applyAllFactors : List Nat → Nat → Nat
  | [], r => r
  | c :: rest, r => applyAllFactors rest (mulShift r c)

private theorem chosenProd_le_pow (cs : List Nat) (a : Nat)
    (hcs : ∀ c ∈ cs, c ≤ Q64) : chosenProd cs a ≤ Q64 ^ cs.length := by
  induction cs generalizing a with
  | nil => simp [chosenProd]
  | cons c rest ih =>
    have hc : c ≤ Q64 := hcs c (List.mem_cons_self ..)
    have hrest := ih (a / 2) (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    simp only [chosenProd, List.length_cons, Nat.pow_succ]
    split
    · calc c * chosenProd rest (a / 2) ≤ Q64 * Q64 ^ rest.length :=
            Nat.mul_le_mul hc hrest
        _ = Q64 ^ rest.length * Q64 := by ac_rfl
    · calc Q64 * chosenProd rest (a / 2) ≤ Q64 * Q64 ^ rest.length :=
            Nat.mul_le_mul (Nat.le_refl Q64) hrest
        _ = Q64 ^ rest.length * Q64 := by ac_rfl

private theorem mulShift_mul_le (r c : Nat) : mulShift r c * Q64 ≤ r * c := by
  unfold mulShift
  exact Nat.div_mul_le_self _ _

private theorem lt_mulShift_add_one_mul (r c : Nat) :
    r * c < (mulShift r c + 1) * Q64 := by
  have hQ : 0 < Q64 := by unfold Q64; omega
  have h : r * c / Q64 < mulShift r c + 1 := Nat.lt_succ_self _
  exact (Nat.div_lt_iff_lt_mul hQ).mp h

private theorem chosenProd_pos (cs : List Nat) (a : Nat)
    (hcs : ∀ c ∈ cs, 0 < c) : 0 < chosenProd cs a := by
  induction cs generalizing a with
  | nil => simp [chosenProd]
  | cons c rest ih =>
    have hc : 0 < c := hcs c (List.mem_cons_self ..)
    have hrest := ih (a / 2) (fun d hd => hcs d (List.mem_cons_of_mem _ hd))
    simp only [chosenProd]
    split
    · exact Nat.mul_pos hc hrest
    · exact Nat.mul_pos (by unfold Q64; omega) hrest

/-- Truncation only lowers the exact product: `applyFactors * Q64^n ≤ r * P`. -/
private theorem applyFactors_le (cs : List Nat) (a r : Nat)
    (hcs : ∀ c ∈ cs, c ≤ Q64) :
    applyFactors cs a r * Q64 ^ cs.length ≤ r * chosenProd cs a := by
  induction cs generalizing a r with
  | nil => simp [applyFactors, chosenProd]
  | cons c rest ih =>
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    by_cases hb : a.testBit 0 = true
    · have h := ih (a / 2) (mulShift r c) hrest
      simp only [applyFactors, chosenProd, hb, ite_true, List.length_cons, Nat.pow_succ]
      have h1 : applyFactors rest (a / 2) (mulShift r c) * (Q64 ^ rest.length * Q64)
          ≤ (mulShift r c * chosenProd rest (a / 2)) * Q64 := by
        have := Nat.mul_le_mul_right Q64 h
        calc applyFactors rest (a / 2) (mulShift r c) * (Q64 ^ rest.length * Q64)
            = (applyFactors rest (a / 2) (mulShift r c) * Q64 ^ rest.length) * Q64 := by
              ac_rfl
          _ ≤ (mulShift r c * chosenProd rest (a / 2)) * Q64 := this
      refine Nat.le_trans h1 ?_
      have h2 : (mulShift r c * Q64) * chosenProd rest (a / 2)
          ≤ (r * c) * chosenProd rest (a / 2) :=
        Nat.mul_le_mul_right _ (mulShift_mul_le r c)
      calc (mulShift r c * chosenProd rest (a / 2)) * Q64
          = (mulShift r c * Q64) * chosenProd rest (a / 2) := by ac_rfl
        _ ≤ (r * c) * chosenProd rest (a / 2) := h2
        _ = r * (c * chosenProd rest (a / 2)) := by ac_rfl
    · have h := ih (a / 2) r hrest
      simp only [applyFactors, chosenProd, hb, List.length_cons, Nat.pow_succ]
      calc applyFactors rest (a / 2) r * (Q64 ^ rest.length * Q64)
          = (applyFactors rest (a / 2) r * Q64 ^ rest.length) * Q64 := by ac_rfl
        _ ≤ (r * chosenProd rest (a / 2)) * Q64 := Nat.mul_le_mul_right Q64 h
        _ = r * (Q64 * chosenProd rest (a / 2)) := by ac_rfl

/-- Each truncation loses less than 1 and later steps shrink the loss, so the
exact product exceeds the computed value by at most the number of steps:
`r * P ≤ (applyFactors + n) * Q64^n`. -/
private theorem applyFactors_ge (cs : List Nat) (a r : Nat)
    (hcs : ∀ c ∈ cs, c ≤ Q64) (hpos : ∀ c ∈ cs, 0 < c) :
    r * chosenProd cs a ≤ (applyFactors cs a r + cs.length) * Q64 ^ cs.length := by
  induction cs generalizing a r with
  | nil => simp [applyFactors, chosenProd]
  | cons c rest ih =>
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    have hP : chosenProd rest (a / 2) ≤ Q64 ^ rest.length :=
      chosenProd_le_pow rest (a / 2) hrest
    by_cases hb : a.testBit 0 = true
    · have h := ih (a / 2) (mulShift r c) hrest (fun d hd => hpos d (List.mem_cons_of_mem _ hd))
      simp only [applyFactors, chosenProd, hb, ite_true, List.length_cons, Nat.pow_succ]
      have hPpos : 0 < chosenProd rest (a / 2) :=
        chosenProd_pos rest (a / 2) (fun d hd => hpos d (List.mem_cons_of_mem _ hd))
      have hlt : r * c * chosenProd rest (a / 2)
          < (mulShift r c + 1) * Q64 * chosenProd rest (a / 2) :=
        (Nat.mul_lt_mul_right hPpos).mpr (lt_mulShift_add_one_mul r c)
      calc r * (c * chosenProd rest (a / 2))
          = r * c * chosenProd rest (a / 2) := by ac_rfl
        _ ≤ (mulShift r c + 1) * Q64 * chosenProd rest (a / 2) := Nat.le_of_lt hlt
        _ = Q64 * (mulShift r c * chosenProd rest (a / 2) + chosenProd rest (a / 2)) := by
            simp [Nat.add_mul, Nat.mul_add]; ac_rfl
        _ ≤ Q64 * ((applyFactors rest (a / 2) (mulShift r c) + rest.length)
              * Q64 ^ rest.length + Q64 ^ rest.length) :=
            Nat.mul_le_mul_left Q64 (Nat.add_le_add h hP)
        _ = (applyFactors rest (a / 2) (mulShift r c) + (rest.length + 1))
              * (Q64 ^ rest.length * Q64) := by
            have e : (applyFactors rest (a / 2) (mulShift r c) + rest.length)
                  * Q64 ^ rest.length + Q64 ^ rest.length
                = (applyFactors rest (a / 2) (mulShift r c) + (rest.length + 1))
                  * Q64 ^ rest.length := by
              simp [Nat.add_mul]; omega
            rw [e]; ac_rfl
    · have h := ih (a / 2) r hrest (fun d hd => hpos d (List.mem_cons_of_mem _ hd))
      simp only [applyFactors, chosenProd, hb, List.length_cons, Nat.pow_succ]
      calc r * (Q64 * chosenProd rest (a / 2))
          = (r * chosenProd rest (a / 2)) * Q64 := by ac_rfl
        _ ≤ ((applyFactors rest (a / 2) r + rest.length) * Q64 ^ rest.length) * Q64 :=
            Nat.mul_le_mul_right Q64 h
        _ ≤ (applyFactors rest (a / 2) r + (rest.length + 1)) * (Q64 ^ rest.length * Q64) := by
            have hQ : 0 < Q64 := by unfold Q64; omega
            have e1 : ((applyFactors rest (a / 2) r + rest.length) * Q64 ^ rest.length) * Q64
                = (applyFactors rest (a / 2) r + rest.length) * (Q64 ^ rest.length * Q64) := by
              ac_rfl
            rw [e1]
            apply Nat.mul_le_mul_right
            omega

/-- A factor list is `Good` for a ratio bound `u / v` when the head factor
already respects the bound (the even case, where only bit 0 flips) and the
tail respects some bound `u' / v'` strong enough to absorb the head factor
being dropped (the odd case, where the carry propagates). -/
private inductive Good : List Nat → Nat → Nat → Prop
  | nil (u v : Nat) : Good [] u v
  | cons {c : Nat} {rest : List Nat} {u v u' v' : Nat}
      (hc : c * v ≤ Q64 * u) (hv' : 0 < v') (h : Good rest u' v')
      (hcond : Q64 * u' * v ≤ c * v' * u) : Good (c :: rest) u v

/-- The exact chosen product strictly drops by the `Good` ratio at each
increment, as long as the carry stops inside the factor list. -/
private theorem chosenProd_succ_le (cs : List Nat) (u v a : Nat)
    (hgood : Good cs u v) (ha : a + 1 < 2 ^ cs.length) :
    chosenProd cs (a + 1) * v ≤ chosenProd cs a * u := by
  induction cs generalizing u v a with
  | nil =>
    simp at ha
  | cons c rest ih =>
    cases hgood with
    | @cons c rest u v u' v' hc hv' hgood' hcond =>
    obtain ⟨m, rfl | rfl⟩ : ∃ m, a = 2 * m ∨ a = 2 * m + 1 := ⟨a / 2, by omega⟩
    · -- even: only bit 0 flips, higher bits unchanged
      have h0 : (2 * m).testBit 0 = false := by simp [Nat.testBit]
      have h1 : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit]
      have hd : (2 * m) / 2 = m ∧ (2 * m + 1) / 2 = m := by omega
      simp only [chosenProd, h0, h1, hd.1, hd.2]
      -- goal: (c * P) * v ≤ (Q64 * P) * u, from hc : c * v ≤ Q64 * u
      have h := Nat.mul_le_mul_right (chosenProd rest m) hc
      calc (c * chosenProd rest m) * v = (c * v) * chosenProd rest m := by ac_rfl
        _ ≤ (Q64 * u) * chosenProd rest m := h
        _ = (Q64 * chosenProd rest m) * u := by ac_rfl
    · -- odd: bit 0 flips off and the carry propagates into the tail
      have h0 : (2 * m + 1).testBit 0 = true := by simp [Nat.testBit]
      have h1 : (2 * m + 1 + 1).testBit 0 = false := by
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this]; simp [Nat.testBit]
      have hd1 : (2 * m + 1) / 2 = m := by omega
      have hd2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have hm : m + 1 < 2 ^ rest.length := by
        simp only [List.length_cons, Nat.pow_succ] at ha
        omega
      have hih := ih u' v' m hgood' hm
      simp only [chosenProd, h0, h1, hd1, hd2]
      -- goal: (Q64 * P (m+1)) * v ≤ (c * P m) * u
      -- multiply through by v' and cancel
      apply Nat.le_of_mul_le_mul_right (c := v') _ hv'
      calc (Q64 * chosenProd rest (m + 1)) * v * v'
          = (chosenProd rest (m + 1) * v') * (Q64 * v) := by ac_rfl
        _ ≤ (chosenProd rest m * u') * (Q64 * v) :=
            Nat.mul_le_mul_right _ hih
        _ = (Q64 * u' * v) * chosenProd rest m := by ac_rfl
        _ ≤ (c * v' * u) * chosenProd rest m :=
            Nat.mul_le_mul_right _ hcond
        _ = (c * chosenProd rest m) * u * v' := by ac_rfl

/-- The explicit factor list respects the ratio bound
`999950031945 / 10^12 ≈ 0.99995003` at every level. -/
private theorem good_factorList :
    Good factorList 999950031945 1000000000000 := by
  show Good [0xfffcb933bd6fb800, 0xfff97272373d4000, 0xfff2e50f5f657000, 0xffe5caca7e10f000, 0xffcb9843d60f7000, 0xff973b41fa98e800, 0xff2ea16466c9b000, 0xfe5dee046a9a3800, 0xfcbe86c7900bb000, 0xf987a7253ac65800, 0xf3392b0822bb6000, 0xe7159475a2caf000, 0xd097f3bdfd2f2000, 0xa9f746462d9f8000, 0x70d869a156f31c00, 0x31be135f97ed3200, 0x9aa508b5b85a500, 0x5d6af8dedc582c, 0x2216e584f5fa] 999950031945 1000000000000
  refine @Good.cons _ _ _ _ 999900038192 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 999800058186 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 999600128164 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 999200388052 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 998401387333 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 996805302124 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 993620782329 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 987282231242 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 974726176646 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 950091092654 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 902673058893 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 814818628281 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 663929378278 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 440802206915 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 194306580144 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 37755046023 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 1425443460 1000000000000 (by decide) (by omega) ?_ (by decide)
  refine @Good.cons _ _ _ _ 2031889 1000000000000 (by decide) (by omega) ?_ (by decide)
  exact @Good.cons _ _ _ _ 0 1 (by decide) (by omega) (Good.nil 0 1) (by decide)

/-- Pair factors with consecutive bit indices starting at `s`. -/
private def pairsFrom : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | s, c :: rest => (s, c) :: pairsFrom (s + 1) rest

private theorem applyBits_pairsFrom (cs : List Nat) (s a r : Nat) :
    applyBits a (pairsFrom s cs) r = applyFactors cs (a / 2 ^ s) r := by
  induction cs generalizing s a r with
  | nil => simp [pairsFrom, applyBits, applyFactors]
  | cons c rest ih =>
    have htb : a.testBit s = (a / 2 ^ s).testBit 0 := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hdiv : a / 2 ^ (s + 1) = (a / 2 ^ s) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    simp only [pairsFrom, applyBits, applyFactors]
    rw [ih, htb, hdiv]

private theorem ratio_eq_applyFactors_tail (a : Nat) :
    ratioAtAbsTick a = applyFactors (FACTORS.map Prod.snd) (a / 2)
      (if a.testBit 0 then BIT0_FACTOR else Q64) := by
  have hF : FACTORS = pairsFrom 1 (FACTORS.map Prod.snd) := by decide
  unfold ratioAtAbsTick
  conv => lhs; rw [hF]
  rw [applyBits_pairsFrom]

private theorem ratio_eq_applyFactors (a : Nat) :
    ratioAtAbsTick a = applyFactors factorList a Q64 := by
  rw [ratio_eq_applyFactors_tail]
  have hmul : mulShift Q64 BIT0_FACTOR = BIT0_FACTOR := by
    unfold mulShift Q64 BIT0_FACTOR
    decide
  simp only [factorList, applyFactors, hmul]

private theorem factorList_length : factorList.length = 19 := by decide

private theorem factorList_bounds : ∀ c ∈ factorList, c ≤ Q64 ∧ 0 < c := by
  intro c hc
  simp only [factorList, FACTORS, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyAllFactors_le_applyFactors (cs : List Nat) (a r r' : Nat)
    (h : r' ≤ r) (hcs : ∀ c ∈ cs, c ≤ Q64) :
    applyAllFactors cs r' ≤ applyFactors cs a r := by
  induction cs generalizing a r r' with
  | nil => simpa [applyAllFactors, applyFactors] using h
  | cons c rest ih =>
    have hc : c ≤ Q64 := hcs c (List.mem_cons_self ..)
    have hrest : ∀ d ∈ rest, d ≤ Q64 := fun d hd => hcs d (List.mem_cons_of_mem _ hd)
    simp only [applyAllFactors, applyFactors]
    apply ih _ _ _ _ hrest
    split
    · exact mulShift_mono' _ _ _ h
    · exact Nat.le_trans (mulShift_le_self' _ _ hc) h

/-- The ratio is never tiny: applying every factor from the bit-0 seed still
leaves `76162531`, and skipping factors only raises the result. -/
private theorem ratio_lower (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  rw [ratio_eq_applyFactors_tail]
  have hseed : BIT0_FACTOR ≤ (if a.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hcs : ∀ c ∈ FACTORS.map Prod.snd, c ≤ Q64 := by
    intro c hc
    exact (factorList_bounds c (by simp [factorList, hc])).1
  have h := applyAllFactors_le_applyFactors (FACTORS.map Prod.snd) (a / 2) _ _ hseed hcs
  have hall : applyAllFactors (FACTORS.map Prod.snd) BIT0_FACTOR = 76162531 := by
    decide
  omega

private theorem mul_swap_mid (x y z : Nat) : x * y * z = x * z * y := by
  rw [Nat.mul_assoc, Nat.mul_comm y z, ← Nat.mul_assoc]

/-- Consecutive ratios drop by a factor of about `0.99995003`, up to the
at-most-19 truncation loss. -/
private theorem ratio_succ_bound (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) * 1000000000000
      ≤ (ratioAtAbsTick a + 19) * 999950031945 := by
  have hle : ∀ c ∈ factorList, c ≤ Q64 := fun c hc => (factorList_bounds c hc).1
  have hpos : ∀ c ∈ factorList, 0 < c := fun c hc => (factorList_bounds c hc).2
  have hP := chosenProd_succ_le factorList 999950031945 1000000000000 a
    good_factorList (by rw [factorList_length]; omega)
  have hA := applyFactors_le factorList (a + 1) Q64 hle
  have hB := applyFactors_ge factorList a Q64 hle hpos
  rw [factorList_length] at hA hB
  rw [ratio_eq_applyFactors, ratio_eq_applyFactors]
  obtain ⟨w, hw⟩ : ∃ w, w = Q64 ^ 19 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = applyFactors factorList a Q64 := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = applyFactors factorList (a + 1) Q64 := ⟨_, rfl⟩
  obtain ⟨P, hP'⟩ : ∃ P, P = chosenProd factorList a := ⟨_, rfl⟩
  obtain ⟨P', hP''⟩ : ∃ P', P' = chosenProd factorList (a + 1) := ⟨_, rfl⟩
  rw [← hw, ← hR'] at hA
  rw [← hP''] at hA
  rw [← hw, ← hR] at hB
  rw [← hP'] at hB
  rw [← hP', ← hP''] at hP
  rw [← hR, ← hR']
  have hwpos : 0 < w := by rw [hw]; exact Nat.pow_pos (by unfold Q64; omega)
  apply Nat.le_of_mul_le_mul_right (c := w) _ hwpos
  calc R' * 1000000000000 * w
      = 1000000000000 * (R' * w) := by ac_rfl
    _ ≤ 1000000000000 * (Q64 * P') :=
        Nat.mul_le_mul_left _ hA
    _ = Q64 * (P' * 1000000000000) := by ac_rfl
    _ ≤ Q64 * (P * 999950031945) :=
        Nat.mul_le_mul_left _ hP
    _ = 999950031945 * (Q64 * P) := by ac_rfl
    _ ≤ 999950031945 * ((R + 19) * w) :=
        Nat.mul_le_mul_left _ hB
    _ = (R + 19) * 999950031945 * w := by ac_rfl

private theorem ratio_succ_lt (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hS := ratio_succ_bound a ha
  have hR := ratio_lower a
  omega

/-- On the positive side the inverted price strictly increases. -/
private theorem price_succ_lt (a : Nat) (ha : a < 443636) :
    U128_MAX / ratioAtAbsTick a < U128_MAX / ratioAtAbsTick (a + 1) := by
  have hS := ratio_succ_bound a ha
  have hR := ratio_lower a
  have hR' := ratio_lower (a + 1)
  have hRle : ratioAtAbsTick a ≤ Q64 := by
    have h := (sqrt_price_at_tick_well_defined (a : Int)).2.1
    simpa using h
  obtain ⟨q, hq⟩ : ∃ q, q = U128_MAX / ratioAtAbsTick a := ⟨_, rfl⟩
  rw [← hq]
  have hqR : q * ratioAtAbsTick a ≤ U128_MAX := by rw [hq]; exact Nat.div_mul_le_self _ _
  have hqbound : q * 76162531 ≤ U128_MAX :=
    Nat.le_trans (Nat.mul_le_mul_left q hR) hqR
  clear hq
  obtain ⟨R, hRe⟩ : ∃ R, R = ratioAtAbsTick a := ⟨_, rfl⟩
  obtain ⟨R', hR'e⟩ : ∃ R', R' = ratioAtAbsTick (a + 1) := ⟨_, rfl⟩
  obtain ⟨U, hUe⟩ : ∃ U, U = U128_MAX := ⟨_, rfl⟩
  rw [← hRe, ← hR'e] at hS
  rw [← hRe] at hR hRle
  rw [← hR'e] at hR'
  rw [← hRe, ← hUe] at hqR
  rw [← hUe] at hqbound
  rw [← hR'e, ← hUe]
  clear hRe hR'e
  have hS100k : R' * 100000 ≤ (R + 19) * 99996 := by
    apply Nat.le_of_mul_le_mul_right (c := 10000000) _ (Nat.succ_pos 9999999)
    calc R' * 100000 * 10000000 = R' * 1000000000000 := by rw [Nat.mul_assoc]
      _ ≤ (R + 19) * 999950031945 := hS
      _ ≤ (R + 19) * 999960000000 :=
          Nat.mul_le_mul_left _ (by decide)
      _ = (R + 19) * 99996 * 10000000 := by rw [Nat.mul_assoc]
  clear hS
  have h1 : (q + 1) * R' * 100000
      ≤ 99996 * (q * R) + 99996 * (19 * q) + 99996 * (R + 19) := by
    calc (q + 1) * R' * 100000
        = (q + 1) * (R' * 100000) := by ac_rfl
      _ ≤ (q + 1) * ((R + 19) * 99996) :=
          Nat.mul_le_mul_left _ hS100k
      _ = 99996 * (q * R) + 99996 * (19 * q) + 99996 * (R + 19) := by
          have hexp : (q + 1) * (R + 19) = q * R + 19 * q + (R + 19) := by
            simp [Nat.add_mul, Nat.mul_add]; omega
          calc (q + 1) * ((R + 19) * 99996)
              = 99996 * ((q + 1) * (R + 19)) := by ac_rfl
            _ = 99996 * (q * R + 19 * q + (R + 19)) := by rw [hexp]
            _ = 99996 * (q * R) + 99996 * (19 * q) + 99996 * (R + 19) := by
                simp [Nat.mul_add]
  have hRle2 : R ≤ 18446744073709551616 := by
    have hQ : Q64 = 18446744073709551616 := rfl
    rw [← hQ]; exact hRle
  have hconst : 99996 * (R + 19) ≤ U := by
    calc 99996 * (R + 19)
        ≤ 99996 * (18446744073709551616 + 19) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 170141183460469231731687303715884105728 := by decide
      _ ≤ U := by rw [hUe]; unfold U128_MAX; omega
  clear hUe
  have hq19 : 99996 * (19 * q) ≤ U := by
    calc 99996 * (19 * q) = (99996 * 19) * q := by ac_rfl
      _ ≤ 76162531 * q := Nat.mul_le_mul_right q (by decide)
      _ = q * 76162531 := by ac_rfl
      _ ≤ U := hqbound
  have h2 : (q + 1) * R' * 100000 ≤ 99998 * U := by
    calc (q + 1) * R' * 100000
        ≤ 99996 * (q * R) + 99996 * (19 * q) + 99996 * (R + 19) := h1
      _ ≤ 99996 * U + U + U :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99996 hqR) hq19) hconst
      _ = 99998 * U := by omega
  clear hS100k hRle h1 hqR hqbound hq19 hRle2 hR hconst
  have hle : q + 1 ≤ U / R' := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < R')]
    apply Nat.le_of_mul_le_mul_right (c := 100000) _ (Nat.succ_pos 99999)
    calc (q + 1) * R' * 100000 ≤ 99998 * U := h2
      _ ≤ 100000 * U := Nat.mul_le_mul_right U (Nat.le_add_left 99998 2)
      _ = U * 100000 := Nat.mul_comm _ _
  exact Nat.lt_of_succ_le hle

/-- One tick step strictly increases the sqrt price. -/
private theorem sqrtPrice_succ_lt (t : Int)
    (hlo : MIN_TICK ≤ t) (hhi : t < MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  unfold MIN_TICK at hlo
  unfold MAX_TICK at hhi
  by_cases ht : t ≤ -1
  · have h1 : ¬ 0 < t := by omega
    have h2 : ¬ 0 < t + 1 := by omega
    have hnat : t.natAbs = (t + 1).natAbs + 1 := by omega
    have ha : (t + 1).natAbs < 443636 := by omega
    unfold sqrtPriceAtTick
    rw [ite_eq_right h1, ite_eq_right h2, hnat]
    exact ratio_succ_lt _ ha
  · by_cases ht0 : t = 0
    · subst ht0
      decide
    · have ht1 : 1 ≤ t := by omega
      have h1 : 0 < t := by omega
      have h2 : 0 < t + 1 := by omega
      have hnat : t.natAbs + 1 = (t + 1).natAbs := by omega
      have ha : t.natAbs < 443636 := by omega
      unfold sqrtPriceAtTick
      rw [ite_eq_left h1, ite_eq_left h2, ← hnat]
      exact price_succ_lt _ ha

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  obtain ⟨d, hd, hdpos⟩ : ∃ d : Nat, t' = t + d ∧ 0 < d :=
    ⟨(t' - t).natAbs, by omega, by omega⟩
  subst hd
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have h := sqrtPrice_succ_lt t hlo (by
        unfold MIN_TICK MAX_TICK at *
        omega)
      simpa using h
    · have hdpos' : 0 < d := by omega
      have h1 : sqrtPriceAtTick t < sqrtPriceAtTick (t + d) :=
        ih t hlo (by omega) (by omega) (by omega)
      have h2 : sqrtPriceAtTick (t + d) < sqrtPriceAtTick (t + d + 1) :=
        sqrtPrice_succ_lt (t + d) (by
          unfold MIN_TICK MAX_TICK at *
          omega) (by
          unfold MIN_TICK MAX_TICK at *
          omega)
      have heq : t + ((d + 1 : Nat) : Int) = t + d + 1 := by
        simp
        omega
      rw [heq]
      omega

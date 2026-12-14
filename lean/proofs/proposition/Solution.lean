import Target

def l4hCbits : ℕ := 0x40000000000000000000000000000000000000000000000000001000000000000000000000040000000200000000000000000000000080000000000001000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000001000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000001000000000040000000000000000040000000000000000000000000000004000000000000000000000400000000000000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000200008100000000000000080000000000000000080000000000000000080000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000200000000010000000000000000000200000000000000000000020000000000000001000000000000000000000000000000004000000000400080000000000000000000000000000000000000001000000000000000000000000000008000000000000000000000000000000000008000080001000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000001000000000000000000200000000000080000000000000000000000000000000000000000000000000040000000000000000000000000000200000000000000000000020000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000001000000000000000000000000001000000000000000000000008000000000000000000000000000000200000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000080000000000001000000000000000000000000000000000000040000000000044000000200000000000000000100000000000000000000000000000000000000000000040000004000000000000000000080000040000008000000400000000000000000000000000000000800000000000000000000010000000000000000000000010040000000000000000000000000000000000000000000200000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000200000000000000000241100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000800000080000000000000000000000000000000000000000000000400000000000000400000000000000000000000000800000810000000000028000000000000000040000000000000000000000000000040000000000000001000000800000000000000000000000000200000008080000000000000000000000000000000000000000000400000000008000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200000000040000000000000000000000000000000000000000040000000000000000000000000000000001008000000000000001200000000000000000000000000000000000800000000000200000000000000040000000000000000000000000000000000000000000000000000000008000000000080000000040000000000000001000000000000000000000000000008000000000000000000000000000800000000000000000001000000000000000000010000000000000000000000000000000200000000000000000000000000000000000000000000004000000080000000000000000000040000000800000800000000000000000000000000001000000000000000000000000000200000000040000000000000000000000000080008000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000040000000000001000000000000000000000000200000000000000800000000000000080000000000000000000000100000000000000000000040000000000000000200000000000000000000400000000000000000000080000000000000000000000000000000000000000000000000004000000000004000000000000000000800000000000000000000100000000000080000000000000000020000000001400000000000000000000000000000000000000000000000000000000000001000000000008200000000000000000080000000000000000000000000000008000000000000100000000000000000000000000000000000001000000000200000000000200000000000000000000000000000000000000008000000000000000000000000000000000080000000000000000000000000000000000000000001000000001000000000000000000000000000000200000000000000000000000000000000000000000000000040000008000000000000000000000000000000040200000004000000000000000000000000000800000000000000000000000000000000000000008000009000000000000000000000000000000000000000001000000000000000000000000000000080000000000000000000000200000000000000040000000000000800000000000000000000000210000000000000000000000000000000000000000000000000000000000000000808000000000000000000000000010000000000000200000040000000000000000000000000000001000000000000000008000000000000000000010000000000000000001000000000000000000000000000000000000000000000000000000000000000000200040001000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000001000200000000000000000000000000000000000008000000000000100000000000000000000000000000000000000000008004000000000000000000000000048000000000000800004000000201000000000000000000000000000000008000040000000000008000000000000000000000200000000000008040800000001000000000000000000080000000400000000000008000000000000080000000000000000000001000000008000000000000000000000080000000200000000040000000000000000000200000200000008000240000000000000080200000000000000200000000008000000000008000000000000008000000200000008003

def l4hCubeB (s : ℕ) : Bool := (List.range 28).any (fun r => r ^ 3 == s)

def l4hRowOK (n : ℕ) : Bool :=
  (l4hCbits.testBit n == l4hCubeB (greedyDistinctPrimeSum n)) &&
    decide (greedyDistinctPrimeSum n < 21952)

theorem l4h_rows_0 : (List.range' (1000 * 0) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_1 : (List.range' (1000 * 1) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_2 : (List.range' (1000 * 2) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_3 : (List.range' (1000 * 3) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_4 : (List.range' (1000 * 4) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_5 : (List.range' (1000 * 5) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_6 : (List.range' (1000 * 6) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_7 : (List.range' (1000 * 7) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_8 : (List.range' (1000 * 8) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_9 : (List.range' (1000 * 9) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_10 : (List.range' (1000 * 10) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_11 : (List.range' (1000 * 11) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_12 : (List.range' (1000 * 12) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_13 : (List.range' (1000 * 13) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_14 : (List.range' (1000 * 14) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_15 : (List.range' (1000 * 15) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_16 : (List.range' (1000 * 16) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_17 : (List.range' (1000 * 17) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_18 : (List.range' (1000 * 18) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_19 : (List.range' (1000 * 19) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rows_20 : (List.range' (1000 * 20) 1000).all l4hRowOK = true := by
  decide +kernel

theorem l4h_rowOK (n : ℕ) (hn : n < 21000) : l4hRowOK n = true := by
  have key : ∀ k < 21, (List.range' (1000 * k) 1000).all l4hRowOK = true := by
    intro k hk
    interval_cases k
    exacts [l4h_rows_0, l4h_rows_1, l4h_rows_2, l4h_rows_3, l4h_rows_4, l4h_rows_5, l4h_rows_6, l4h_rows_7, l4h_rows_8, l4h_rows_9, l4h_rows_10, l4h_rows_11, l4h_rows_12, l4h_rows_13, l4h_rows_14, l4h_rows_15, l4h_rows_16, l4h_rows_17, l4h_rows_18, l4h_rows_19, l4h_rows_20]
  have h := key (n / 1000) (by omega)
  rw [List.all_eq_true] at h
  apply h
  rw [List.mem_range'_1]
  omega

theorem l4h_cubeB (s : ℕ) (hs : s < 21952) : l4hCubeB s = true ↔ greedyCubeProperty s := by
  unfold l4hCubeB greedyCubeProperty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r, -, hr⟩
    exact ⟨r, (beq_iff_eq.mp hr).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨r, List.mem_range.mpr ?_, beq_self_eq_true _⟩
    by_contra h
    have h : 28 ≤ r := by omega
    have h3 : 28 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left h 3
    omega

theorem l4h_Cspec (n : ℕ) (hn : n < 21000) :
    l4hCbits.testBit n = true ↔ greedyCubeProperty (greedyDistinctPrimeSum n) := by
  have h := l4h_rowOK n hn
  unfold l4hRowOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [h.1]
  exact l4h_cubeB _ h.2

def l4hStep (U p x : ℕ) : Bool :=
  decide (0 < x) && decide (p + x < 21000) && (l4hCbits >>> p).testBit x && !U.testBit x &&
    decide ((((l4hCbits >>> p) &&& (2 ^ x - 1)) ^^^ (((l4hCbits >>> p) &&& (2 ^ x - 1)) &&& U)) ≤ 1)

def l4hWalk (U p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => l4hStep U p x && l4hWalk (U ||| 2 ^ x) x xs

theorem l4h_data : greedyCubeArchivedRows.length = 10000 ∧
    (greedyCubeArchivedRows[0]?).getD 0 = 1 ∧ l4hWalk 0 0 greedyCubeArchivedRows = true := by
  decide +kernel

theorem l4h_step_sound (U p x : ℕ) (h : l4hStep U p x = true) :
    IsLeast {v | 0 < v ∧ U.testBit v = false ∧
      greedyCubeProperty (greedyDistinctPrimeSum (p + v))} x := by
  unfold l4hStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hx0, hpx⟩, hc⟩, hu⟩, hy⟩ := h
  rw [Nat.testBit_shiftRight] at hc
  refine ⟨⟨hx0, hu, (l4h_Cspec _ hpx).mp hc⟩, ?_⟩
  rintro v ⟨hv0, hvu, hvc⟩
  by_contra hlt
  have hlt : v < x := by omega
  have hcv : l4hCbits.testBit (p + v) = true := (l4h_Cspec _ (by omega)).mpr hvc
  have h1 : ((((l4hCbits >>> p) &&& (2 ^ x - 1)) ^^^
      (((l4hCbits >>> p) &&& (2 ^ x - 1)) &&& U))).testBit v = true := by
    simp [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hcv, hvu, hlt]
  have h2 : 1 < 2 ^ v := Nat.one_lt_two_pow (by omega)
  rw [Nat.testBit_lt_two_pow (by omega)] at h1
  exact absurd h1 (by simp)

theorem l4h_walk_sound (L : List ℕ) : ∀ (U p : ℕ), l4hWalk U p L = true →
    ∀ i < L.length, l4hStep ((L.take i).foldl (fun A y => A ||| 2 ^ y) U)
      (((p :: L)[i]?).getD 0) ((L[i]?).getD 0) = true := by
  induction L with
  | nil =>
    intro U p _ i hi
    simp at hi
  | cons x xs ih =>
    intro U p h i hi
    simp only [l4hWalk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ k =>
      have hk := ih (U ||| 2 ^ x) x h.2 k (by simpa using hi)
      simpa using hk

theorem l4h_fold_bits (l : List ℕ) (U v : ℕ) :
    (l.foldl (fun A y => A ||| 2 ^ y) U).testBit v = true ↔ U.testBit v = true ∨ v ∈ l := by
  induction l generalizing U with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.mem_cons]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

theorem l4h_main (L : List ℕ) (hlen : L.length = 10000) (h0 : (L[0]?).getD 0 = 1)
    (hw : l4hWalk 0 0 L = true) (a : ℕ → ℕ) (ha : greedyCubeRule a) :
    ∀ n, n < 10000 → ∀ j ≤ n, a j = (L[j]?).getD 0 := by
  intro n
  induction n with
  | zero =>
    intro _ j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [ha.1, h0]
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    by_cases hjn : j ≤ n
    · exact ih' j hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      have hs := l4h_step_sound _ _ _ (l4h_walk_sound L 0 0 hw (n + 1) (by omega))
      apply (ha.2 n).unique
      have hset : {value | 0 < value ∧ (∀ j ≤ n, a j ≠ value) ∧
          greedyCubeProperty (greedyDistinctPrimeSum (a n + value))} =
          {v | 0 < v ∧ ((L.take (n + 1)).foldl (fun A y => A ||| 2 ^ y) 0).testBit v = false ∧
            greedyCubeProperty (greedyDistinctPrimeSum ((((0 :: L)[n + 1]?).getD 0) + v))} := by
        ext v
        simp only [Set.mem_ofPred_eq, List.getElem?_cons_succ]
        rw [ih' n le_rfl]
        have e1 : (∀ j ≤ n, a j ≠ v) ↔
            ((L.take (n + 1)).foldl (fun A y => A ||| 2 ^ y) 0).testBit v = false := by
          rw [← Bool.not_eq_true, l4h_fold_bits, Nat.zero_testBit, List.mem_take_iff_getElem]
          constructor
          · intro h hb
            rcases hb with hb | ⟨i, hm, hi⟩
            · exact Bool.false_ne_true hb
            · have hi' : i < L.length := by omega
              apply h i (by omega)
              rw [ih' i (by omega), List.getElem?_eq_getElem hi']
              exact hi
          · intro h j hj hav
            apply h
            right
            have hjl : j < L.length := by omega
            refine ⟨j, by omega, ?_⟩
            rw [ih' j hj, List.getElem?_eq_getElem hjl] at hav
            exact hav
        rw [e1]
      rw [hset]
      exact hs

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨hlen, h0, hw⟩ := l4h_data
  refine ⟨hlen, ?_⟩
  intro a ha i
  exact l4h_main _ hlen h0 hw a ha i.val i.isLt i.val le_rfl


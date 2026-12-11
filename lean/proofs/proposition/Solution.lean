import Target

/-- The hexagon as a finite set: a filter of the square box. -/
def wp_hexF (p q : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(q : ℤ)) p ×ˢ Finset.Icc (-(q : ℤ)) p).filter
    (fun z => -(q : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p)

lemma wp_mem_hexF (p q : ℕ) (z : ℤ × ℤ) :
    z ∈ wp_hexF p q ↔ (-(q : ℤ) ≤ z.1 ∧ z.1 ≤ p ∧ -(q : ℤ) ≤ z.2 ∧ z.2 ≤ p ∧
       -(q : ℤ) ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p) := by
  simp only [wp_hexF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

lemma wp_hexagon_eq (p q : ℕ) : hexagon p q = ↑(wp_hexF p q) := by
  ext z
  rw [Finset.mem_coe, wp_mem_hexF]
  rfl

/-- Row count: for a fixed first coordinate `i`, the admissible second coordinates. -/
lemma wp_row (p q : ℕ) (i : ℤ) (h1 : -(q : ℤ) ≤ i) (h2 : i ≤ p) :
    (((Finset.Icc (-(q : ℤ)) p).filter (fun j => -(q : ℤ) ≤ i + j ∧ i + j ≤ p)).card : ℤ)
      = p + q + 1 - |i| := by
  rcases le_or_gt 0 i with hi | hi
  · have hset : (Finset.Icc (-(q : ℤ)) p).filter (fun j => -(q : ℤ) ≤ i + j ∧ i + j ≤ p)
        = Finset.Icc (-(q : ℤ)) (p - i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Int.card_Icc_of_le, abs_of_nonneg hi]
    · ring
    · omega
  · have hset : (Finset.Icc (-(q : ℤ)) p).filter (fun j => -(q : ℤ) ≤ i + j ∧ i + j ≤ p)
        = Finset.Icc (-(q : ℤ) - i) p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hset, Int.card_Icc_of_le, abs_of_neg hi]
    · ring
    · omega

/-- Sum of absolute values over an integer interval around the origin. -/
lemma wp_sum_abs_left (a : ℕ) :
    2 * ∑ i ∈ Finset.Icc (-(a : ℤ)) 0, |i| = (a : ℤ) * (a + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hset : Finset.Icc (-((a + 1 : ℕ) : ℤ)) 0
        = insert (-((a + 1 : ℕ) : ℤ)) (Finset.Icc (-(a : ℤ)) 0) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : -((a + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(a : ℤ)) 0 := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnot, abs_of_nonpos (by omega)]
    push_cast
    linarith

lemma wp_sum_abs (a b : ℕ) :
    2 * ∑ i ∈ Finset.Icc (-(a : ℤ)) b, |i| = (a : ℤ) * (a + 1) + (b : ℤ) * (b + 1) := by
  induction b with
  | zero => simpa using wp_sum_abs_left a
  | succ b ih =>
    have hset : Finset.Icc (-(a : ℤ)) ((b + 1 : ℕ) : ℤ)
        = insert ((b + 1 : ℕ) : ℤ) (Finset.Icc (-(a : ℤ)) b) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : ((b + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(a : ℤ)) b := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnot, abs_of_nonneg (by omega)]
    push_cast
    linarith

lemma wp_card_hexF (p q : ℕ) :
    2 * ((wp_hexF p q).card : ℤ) = (p : ℤ) ^ 2 + 4 * p * q + (q : ℤ) ^ 2 + 3 * p + 3 * q + 2 := by
  have hsum : ((wp_hexF p q).card : ℤ)
      = ∑ i ∈ Finset.Icc (-(q : ℤ)) p, ((p : ℤ) + q + 1 - |i|) := by
    rw [wp_hexF, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [← wp_row p q i hi.1 hi.2, Finset.card_filter]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Int.card_Icc_of_le]
  · have h := wp_sum_abs q p
    push_cast
    linear_combination (-1 : ℤ) * h
  · omega

lemma wp_resid_nonneg (p q i j : ℤ) : 0 ≤ resid p q i j := le_max_left _ _

lemma wp_resid_le (p q s : ℕ) (z : ℤ × ℤ) :
    resid p q z.1 z.2 ≤ s ↔ z ∈ wp_hexF (p + s) (q + s) := by
  rw [wp_mem_hexF]
  unfold resid
  push_cast
  omega

lemma wp_resid_zero_set (p q : ℕ) :
    {z : ℤ × ℤ | resid p q z.1 z.2 = 0} = ↑(wp_hexF p q) := by
  ext z
  rw [Set.mem_ofPred_eq, Finset.mem_coe]
  have h1 := wp_resid_le p q 0 z
  have h2 := wp_resid_nonneg p q z.1 z.2
  simp only [Nat.cast_zero, add_zero] at h1
  constructor
  · intro h
    exact h1.1 (le_of_eq h)
  · intro h
    exact le_antisymm (h1.2 h) h2

lemma wp_resid_shell_set (p q s : ℕ) :
    {z : ℤ × ℤ | resid p q z.1 z.2 = ((s + 1 : ℕ) : ℤ)}
      = ↑(wp_hexF (p + (s + 1)) (q + (s + 1)) \ wp_hexF (p + s) (q + s)) := by
  ext z
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff]
  have h1 := wp_resid_le p q (s + 1) z
  have h2 := wp_resid_le p q s z
  constructor
  · intro h
    refine ⟨h1.1 (le_of_eq h), ?_⟩
    intro hm
    have := h2.2 hm
    push_cast at h
    omega
  · rintro ⟨ha, hb⟩
    have hx := h1.2 ha
    have hy : ¬ resid p q z.1 z.2 ≤ s := fun hh => hb (h2.1 hh)
    push_cast at hx ⊢
    omega

lemma wp_hexF_mono (p q s : ℕ) : wp_hexF (p + s) (q + s) ⊆ wp_hexF (p + (s + 1)) (q + (s + 1)) := by
  intro z hz
  rw [wp_mem_hexF] at hz ⊢
  push_cast at hz ⊢
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro p q
  have hC : ((wp_hexF p q).card : ℚ) = hexC p q := by
    have h := wp_card_hexF p q
    have hQ : 2 * ((wp_hexF p q).card : ℚ)
        = (p : ℚ) ^ 2 + 4 * p * q + (q : ℚ) ^ 2 + 3 * p + 3 * q + 2 := by
      exact_mod_cast h
    unfold hexC
    linear_combination (1 / 2 : ℚ) * hQ
  refine ⟨?_, ?_, ?_⟩
  · rw [wp_hexagon_eq, Set.ncard_coe_finset]
    exact hC
  · rw [wp_resid_zero_set, Set.ncard_coe_finset]
    exact hC
  · intro r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [wp_resid_shell_set, Set.ncard_coe_finset]
    have hD := Finset.card_sdiff_add_card_eq_card (wp_hexF_mono p q s)
    have hA := wp_card_hexF (p + (s + 1)) (q + (s + 1))
    have hB := wp_card_hexF (p + s) (q + s)
    have hDQ : ((wp_hexF (p + (s + 1)) (q + (s + 1)) \ wp_hexF (p + s) (q + s)).card : ℚ)
        + ((wp_hexF (p + s) (q + s)).card : ℚ) = ((wp_hexF (p + (s + 1)) (q + (s + 1))).card : ℚ) := by
      exact_mod_cast hD
    have hAQ : 2 * ((wp_hexF (p + (s + 1)) (q + (s + 1))).card : ℚ)
        = ((p + (s + 1) : ℕ) : ℚ) ^ 2 + 4 * ((p + (s + 1) : ℕ) : ℚ) * ((q + (s + 1) : ℕ) : ℚ)
          + ((q + (s + 1) : ℕ) : ℚ) ^ 2 + 3 * ((p + (s + 1) : ℕ) : ℚ)
          + 3 * ((q + (s + 1) : ℕ) : ℚ) + 2 := by
      exact_mod_cast hA
    have hBQ : 2 * ((wp_hexF (p + s) (q + s)).card : ℚ)
        = ((p + s : ℕ) : ℚ) ^ 2 + 4 * ((p + s : ℕ) : ℚ) * ((q + s : ℕ) : ℚ)
          + ((q + s : ℕ) : ℚ) ^ 2 + 3 * ((p + s : ℕ) : ℚ) + 3 * ((q + s : ℕ) : ℚ) + 2 := by
      exact_mod_cast hB
    push_cast at hAQ hBQ ⊢
    linear_combination hDQ + (1 / 2 : ℚ) * hAQ - (1 / 2 : ℚ) * hBQ

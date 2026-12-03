import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    norm_num
    positivity
  · simp
  · intro n
    have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * (-3 : ℝ) ^ n) ((-3 : ℝ) ^ n) := by
      have h1 := (hasDerivAt_pow 2 ((-3 : ℝ) ^ n)).const_mul (2 : ℝ)
      have h2 : (2 : ℝ) * ((2 : ℕ) * ((-3 : ℝ) ^ n) ^ (2 - 1)) = 4 * (-3 : ℝ) ^ n := by
        norm_num
        ring
      rwa [h2] at h1
    rw [hd.deriv, pow_succ]
    ring
  · intro C hC
    have hpow : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast
        rw [pow_succ]
        linarith
    have hbernoulli : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ k ih =>
        push_cast
        rw [pow_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨n, hn'⟩ := exists_nat_gt (2 * C)
    have hn : C < (3 / 2 : ℝ) ^ n := by
      linarith [hbernoulli n]
    refine ⟨n, ?_⟩
    have hsqrt : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.sqrt ((n : ℝ) + 1)
          ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by linarith)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have habs : |(-3 : ℝ) ^ n| = (3 : ℝ) ^ n := by
      rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [habs]
    calc C * Real.sqrt ((n : ℝ) + 1)
        ≤ C * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left hsqrt hC.le
      _ ≤ C * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (hpow n) hC.le
      _ < (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_lt_mul_of_pos_right hn h2pos
      _ = (3 : ℝ) ^ n := by rw [← mul_pow]; norm_num

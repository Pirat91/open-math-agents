import OMAStatements.S_oeis_a262375

-- Problem: A262375: Smallest prime factor of 4*n! - 1.
-- Upstream: formal-conjectures statements/oeis-a262375.lean:0 (declaration OMA.S_oeis_a262375.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a262375

private def powMod4 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod4 a m fuel (e / 4)
      let h2 := (h * h) % m
      let h4 := (h2 * h2) % m
      if e % 4 = 0 then h4
      else if e % 4 = 1 then (h4 * a) % m
      else if e % 4 = 2 then (h4 * a * a) % m
      else (h4 * a * a * a) % m

private lemma powMod4_cast (a m fuel : ℕ) :
    ∀ e < 4 ^ fuel, ((powMod4 a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powMod4, ZMod.natCast_mod]
  | succ fuel ih =>
    intro e he
    unfold powMod4
    split_ifs with h0 hr0 hr1 hr2
    · subst h0; simp [ZMod.natCast_mod]
    · have hq : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 4) hq, ← pow_add]
      congr 1; omega
    · have hq : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 4) hq, ← pow_add, ← pow_succ]
      congr 1; omega
    · have hq : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 4) hq, ← pow_add, ← pow_succ]
      congr 1; omega
    · have hq : e / 4 < 4 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 4) hq, ← pow_add, ← pow_succ]
      congr 1; omega

private lemma powMod4_lt (a m fuel e : ℕ) (hm : 0 < m) : powMod4 a m fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt 1 hm
  | succ fuel =>
    unfold powMod4
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma prime_of_lucas_list (p a : ℕ) (fs : List ℕ)
    (hp : 2 ≤ p)
    (hbound : p - 1 < 4 ^ 26)
    (ha : powMod4 a p 26 (p - 1) = 1)
    (hfs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ fs)
    (hd : ∀ q ∈ fs, powMod4 a p 26 ((p - 1) / q) ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powMod4_cast a p 26 (p - 1) hbound, ha, Nat.cast_one]
  · intro q hq hq' h1
    have hne := hd q (hfs q hq hq')
    have hqbound : (p - 1) / q < 4 ^ 26 := lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    rw [← powMod4_cast a p 26 ((p - 1) / q) hqbound] at h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt (powMod4_lt a p 26 ((p - 1) / q) (by omega)),
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
    exact hne hval

private lemma dvd_prime_pow_eq {q p k : ℕ} (hq : q.Prime) (hp : p.Prime) (h : q ∣ p ^ k) :
    q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)

private lemma prime_223837 : Nat.Prime 223837 := by
  apply prime_of_lucas_list 223837 5 [2, 3, 23, 811] (by norm_num) (by norm_num) (by decide)
  · intro q hq hdiv
    have hfac : 223837 - 1 = 2 ^ 2 * 3 * 23 * 811 := by norm_num
    rw [hfac] at hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · simp [dvd_prime_pow_eq hq (by norm_num) h3]
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1]
  · intro q hq
    fin_cases hq <;> decide

private lemma prime_61651424911 : Nat.Prime 61651424911 := by
  apply prime_of_lucas_list 61651424911 3 [2, 3, 5, 9181, 223837]
    (by norm_num) (by norm_num) (by decide)
  · intro q hq hdiv
    have hfac : 61651424911 - 1 = 2 * 3 * 5 * 9181 * 223837 := by norm_num
    rw [hfac] at hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
          · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
    · simp [(Nat.prime_dvd_prime_iff_eq hq prime_223837).mp h1]
  · intro q hq
    fin_cases hq <;> decide

private lemma prime_13469 : Nat.Prime 13469 := by
  apply prime_of_lucas_list 13469 2 [2, 7, 13, 37] (by norm_num) (by norm_num) (by decide)
  · intro q hq hdiv
    have hfac : 13469 - 1 = 2 ^ 2 * 7 * 13 * 37 := by norm_num
    rw [hfac] at hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · simp [dvd_prime_pow_eq hq (by norm_num) h3]
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1]
  · intro q hq
    fin_cases hq <;> decide

private lemma prime_1006381284177809 : Nat.Prime 1006381284177809 := by
  apply prime_of_lucas_list 1006381284177809 3 [2, 7, 11, 47, 157, 8219, 13469]
    (by norm_num) (by norm_num) (by decide +kernel)
  · intro q hq hdiv
    have hfac : 1006381284177809 - 1 = 2 ^ 4 * 7 * 11 * 47 * 157 * 8219 * 13469 := by norm_num
    rw [hfac] at hdiv
    rcases hq.dvd_mul.mp hdiv with h1 | h1
    · rcases hq.dvd_mul.mp h1 with h2 | h2
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · rcases hq.dvd_mul.mp h3 with h4 | h4
          · rcases hq.dvd_mul.mp h4 with h5 | h5
            · rcases hq.dvd_mul.mp h5 with h6 | h6
              · simp [dvd_prime_pow_eq hq (by norm_num) h6]
              · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h6]
            · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5]
          · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h4]
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3]
      · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2]
    · simp [(Nat.prime_dvd_prime_iff_eq hq prime_13469).mp h1]
  · intro q hq
    fin_cases hq <;> decide +kernel

private lemma value_25_eq : value 25 = 61651424911 * 1006381284177809 := by
  norm_num [value, Nat.factorial]

private lemma term_25_ge : 61651424911 ≤ term 25 := by
  unfold term
  have hv : value 25 ≠ 1 := by rw [value_25_eq]; norm_num
  have hprime : (value 25).minFac.Prime := Nat.minFac_prime hv
  have hdvd : (value 25).minFac ∣ 61651424911 * 1006381284177809 := by
    rw [← value_25_eq]
    exact Nat.minFac_dvd (value 25)
  rcases hprime.dvd_mul.mp hdvd with h1 | h2
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime prime_61651424911).mp h1
    omega
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime prime_1006381284177809).mp h2
    omega

private lemma term_le_of_dvd {k d : ℕ} (hd : 2 ≤ d) (hdiv : d ∣ value k) (hle : d ≤ 61651424911) :
    term k ≤ 61651424911 :=
  le_trans (Nat.minFac_le_of_dvd hd hdiv) hle

private lemma term_le_of_value {k : ℕ} (hpos : 0 < value k) (hle : value k ≤ 61651424911) :
    term k ≤ 61651424911 :=
  le_trans (Nat.minFac_le hpos) hle

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro hmain
  have h25 := (hmain 25).mp ?_
  · rw [value_25_eq] at h25
    exact Nat.not_prime_mul (by norm_num) (by norm_num) h25
  · intro k hk
    have hle : term k ≤ 61651424911 := by
      interval_cases k
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_value (by norm_num [value, Nat.factorial]) (by norm_num [value, Nat.factorial])
      · exact term_le_of_dvd (d := 73) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 47) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 61) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 4993) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 43) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 455999) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 409) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 1562713) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 1249) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 59) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 50207) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 29) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
      · exact term_le_of_dvd (d := 71) (by norm_num) (by norm_num [value, Nat.factorial]) (by norm_num)
    exact le_trans hle term_25_ge

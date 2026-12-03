import OMAReductions.R_oeis_a211165_R1

open OMA.S_oeis_a211165

namespace OMA.Proof_oeis_a211165_R1_H1


private def checkPracAux (acc : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (d ≤ acc + 1) && checkPracAux (acc + d) rest

private lemma exists_subset_sum_of_checkPracAux :
    ∀ (ds : List ℕ) (s₀ : Finset ℕ),
      ds.Nodup →
      (∀ d ∈ ds, d ∉ s₀) →
      (∀ k ≤ ∑ x ∈ s₀, x, ∃ t ⊆ s₀, ∑ x ∈ t, x = k) →
      checkPracAux (∑ x ∈ s₀, x) ds = true →
      ∀ k ≤ (∑ x ∈ s₀, x) + ds.sum,
        ∃ t ⊆ s₀ ∪ ds.toFinset, ∑ x ∈ t, x = k
  | [], s₀, _, _, hbase, _, k, hk => by
    simp only [List.sum_nil, add_zero] at hk
    obtain ⟨t, ht, hsum⟩ := hbase k hk
    exact ⟨t, Finset.Subset.trans ht Finset.subset_union_left, hsum⟩
  | d :: rest, s₀, hnodup, hdisj, hbase, hcheck, k, hk => by
    simp only [checkPracAux, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨hd_le, hrest⟩ := hcheck
    rw [List.nodup_cons] at hnodup
    have hd_not_mem : d ∉ s₀ := hdisj d (List.mem_cons_self ..)
    have hsum_ins : ∑ x ∈ insert d s₀, x = (∑ x ∈ s₀, x) + d := by
      rw [Finset.sum_insert hd_not_mem, add_comm]
    have hbase' : ∀ k' ≤ ∑ x ∈ insert d s₀, x, ∃ t ⊆ insert d s₀, ∑ x ∈ t, x = k' := by
      intro k' hk'
      rw [hsum_ins] at hk'
      by_cases hle : k' ≤ ∑ x ∈ s₀, x
      · obtain ⟨t, ht, hsum⟩ := hbase k' hle
        exact ⟨t, Finset.Subset.trans ht (Finset.subset_insert d s₀), hsum⟩
      · have hdk : d ≤ k' := by omega
        obtain ⟨t, ht, hsum⟩ := hbase (k' - d) (by omega)
        have hd_not_t : d ∉ t := fun h => hd_not_mem (ht h)
        refine ⟨insert d t, Finset.insert_subset_insert d ht, ?_⟩
        rw [Finset.sum_insert hd_not_t, hsum]
        omega
    have hdisj' : ∀ x ∈ rest, x ∉ insert d s₀ := by
      intro x hx hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hnodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hmem
    have hrest' : checkPracAux (∑ x ∈ insert d s₀, x) rest = true := by
      rw [hsum_ins]; exact hrest
    have hk' : k ≤ (∑ x ∈ insert d s₀, x) + rest.sum := by
      rw [hsum_ins]
      simp only [List.sum_cons] at hk
      omega
    obtain ⟨t, ht, hsum⟩ :=
      exists_subset_sum_of_checkPracAux rest (insert d s₀) hnodup.2 hdisj' hbase' hrest' k hk'
    refine ⟨t, Finset.Subset.trans ht ?_, hsum⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
    tauto

private def divisorsList (m : ℕ) : List ℕ :=
  (List.range (m + 1)).filter (fun d => decide (0 < d ∧ d ∣ m))

private lemma divisorsList_nodup (m : ℕ) : (divisorsList m).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma divisorsList_toFinset (m : ℕ) (hm : 0 < m) :
    (divisorsList m).toFinset = m.divisors := by
  ext d
  simp only [divisorsList, List.mem_toFinset, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Nat.mem_divisors]
  constructor
  · rintro ⟨_, ⟨_, hd⟩⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hd), Nat.pos_of_dvd_of_pos hd hm, hd⟩

private lemma practical_of_checkPracAux (m : ℕ) (hm : 0 < m)
    (hcheck : checkPracAux 0 (divisorsList m) = true) : Practical m := by
  refine ⟨hm, fun k hk => ?_⟩
  have hsum_eq : (divisorsList m).sum = ∑ d ∈ m.divisors, d := by
    rw [← divisorsList_toFinset m hm, List.sum_toFinset _ (divisorsList_nodup m)]; simp
  have h0 : ∑ x ∈ (∅ : Finset ℕ), x = 0 := by simp
  have hcheck' : checkPracAux (∑ x ∈ (∅ : Finset ℕ), x) (divisorsList m) = true := by
    rw [h0]; exact hcheck
  have hk' : k ≤ (∑ x ∈ (∅ : Finset ℕ), x) + (divisorsList m).sum := by
    rw [h0, zero_add, hsum_eq]; exact hk
  have hbase : ∀ k' ≤ ∑ x ∈ (∅ : Finset ℕ), x, ∃ t ⊆ (∅ : Finset ℕ), ∑ x ∈ t, x = k' := by
    intro k' hk'
    rw [h0] at hk'
    exact ⟨∅, Finset.Subset.refl _, by simp; omega⟩
  obtain ⟨t, ht, hsum⟩ :=
    exists_subset_sum_of_checkPracAux (divisorsList m) ∅ (divisorsList_nodup m)
      (by simp) hbase hcheck' k hk'
  rw [Finset.empty_union, divisorsList_toFinset m hm] at ht
  exact ⟨t, ht, hsum⟩

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma mem_smallPrimes_of_prime_le (p : ℕ) (hp : p.Prime) (hle : p ≤ 54) :
    p ∈ smallPrimes := by
  have hall : ∀ q < 55, q.Prime → q ∈ smallPrimes := by decide
  exact hall p (by omega) hp

private def isSmallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 3002) &&
    smallPrimes.all (fun p => decide (n = p ∨ n % p ≠ 0))

private lemma isSmallPrime_sound (n : ℕ) (h : isSmallPrime n = true) : n.Prime := by
  unfold isSmallPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hge2, hle⟩, hall⟩ := h
  by_contra hnotp
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  have hmin_le : n.minFac ≤ 54 := by nlinarith
  have hmin_mem : n.minFac ∈ smallPrimes := mem_smallPrimes_of_prime_le n.minFac hmin_p hmin_le
  have hcond := hall n.minFac hmin_mem
  rcases hcond with heq | hmod
  · rw [← heq] at hmin_p
    exact hnotp hmin_p
  · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private def goodP : List ℕ :=
  [3, 5, 7, 17, 19, 29, 31, 41, 79, 89, 127, 197, 199, 271, 307, 379, 449, 463, 701, 811]

private def fibs : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (3, 2), (4, 3), (5, 5), (6, 8), (7, 13), (8, 21), (9, 34),
   (10, 55), (11, 89), (12, 144), (13, 233), (14, 377), (15, 610), (16, 987),
   (17, 1597), (18, 2584)]

set_option maxRecDepth 10000 in
private lemma goodP_valid :
    goodP.all (fun p =>
      isSmallPrime p &&
      decide (0 < p - 1) && checkPracAux 0 (divisorsList (p - 1)) &&
      decide (0 < p + 1) && checkPracAux 0 (divisorsList (p + 1))) = true := by
  decide

private lemma fibs_valid :
    fibs.all (fun jf => decide (Nat.fib jf.1 = jf.2)) = true := by
  decide

private def checkOne (n c : ℕ) : Bool :=
  let pi := c / 32
  let fi := c % 32
  let p := goodP.getD pi 0
  let f := (fibs.getD fi (0, 0)).2
  decide (pi < goodP.length ∧ fi < fibs.length ∧ p + f ≤ n) &&
    isSmallPrime (n - p - f) && isSmallPrime (n - p - f + 2)

private def checkCodes (n : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest => if checkOne n c then checkCodes (n + 1) rest else false

private lemma checkOne_sound (n c : ℕ) (hcheck : checkOne n c = true) :
    ∃ p q f : ℕ, P n p q f := by
  unfold checkOne at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hpi, hfi, hle⟩, hq1⟩, hq2⟩ := hcheck
  let p := goodP.getD (c / 32) 0
  let jf := fibs.getD (c % 32) (0, 0)
  have hp_mem : p ∈ goodP := by
    simpa [p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi] using List.getElem_mem hpi
  have hjf_mem : jf ∈ fibs := by
    simpa [jf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfi] using List.getElem_mem hfi
  have hp_val := List.all_eq_true.mp goodP_valid p hp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_val
  obtain ⟨⟨⟨⟨hp_prime, hp1_pos⟩, hp1_prac⟩, hp2_pos⟩, hp2_prac⟩ := hp_val
  have hjf_val := List.all_eq_true.mp fibs_valid jf hjf_mem
  simp only [decide_eq_true_eq] at hjf_val
  have hle' : p + jf.2 ≤ n := hle
  refine ⟨p, n - p - jf.2, jf.2, ?_⟩
  exact ⟨by omega,
    isSmallPrime_sound p hp_prime,
    practical_of_checkPracAux (p - 1) hp1_pos hp1_prac,
    practical_of_checkPracAux (p + 1) hp2_pos hp2_prac,
    isSmallPrime_sound (n - p - jf.2) hq1,
    isSmallPrime_sound (n - p - jf.2 + 2) hq2,
    ⟨jf.1, hjf_val⟩⟩

private lemma checkCodes_sound :
    ∀ (L : List ℕ) (start k : ℕ),
      checkCodes start L = true →
      k < L.length →
      ∃ p q f : ℕ, P (start + k) p q f
  | [], _, k, _, hk => by simp at hk
  | c :: rest, start, 0, hcheck, _ => by
    unfold checkCodes at hcheck
    split_ifs at hcheck with h1
    simpa using checkOne_sound start c h1
  | _ :: rest, start, k + 1, hcheck, hk => by
    unfold checkCodes at hcheck
    split_ifs at hcheck with h1
    have hrec := checkCodes_sound rest (start + 1) k hcheck (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private def codes0 : List ℕ := [
  0, 1, 0, 1, 2, 3, 34, 4, 0, 1, 2, 3, 34, 4, 0, 1, 2, 3, 34, 4, 66, 6, 5, 7, 37,
  39, 0, 1, 2, 3, 34, 4, 66, 36, 5, 7, 8, 39, 0, 1, 2, 3, 8, 4, 40, 36, 5, 7, 8, 39,
  40, 6, 72, 38, 98, 9, 0, 1, 2, 3, 8, 4, 40, 9, 5, 41, 37, 73, 0, 1, 2, 3, 8, 4, 40,
  36, 5, 7, 37, 39, 69, 6, 96, 38, 98, 70, 104, 100, 136, 7, 8, 10, 40, 9, 72, 41, 162, 10, 0, 1,
  2, 3, 8, 4, 0, 1, 2, 3, 34, 4, 66, 6, 5, 38, 37, 10, 69, 6, 96, 7, 98, 39, 130, 9, 160,
  7, 101, 10, 133, 42, 160, 74, 8, 103, 0, 1, 2, 3, 8, 4, 40, 36, 5, 68, 11, 10, 0, 1, 2, 3,
  34, 4, 11, 9, 5, 7, 37, 10, 11, 6, 43, 38, 75, 70, 130, 100, 107, 7, 8, 39, 11, 71, 43, 102, 75,
  134, 0, 1, 2, 3, 8, 4, 11, 36, 5, 68, 37, 10, 0, 1, 2, 3, 34, 4, 0, 1, 2, 3, 34, 4
]
private def codes1 : List ℕ := [
  11, 6, 5, 38, 37, 70, 69, 6, 96, 7, 8, 39, 11, 71, 43, 7, 75, 39, 133, 71, 160, 102, 8, 10, 0,
  1, 2, 3, 8, 4, 40, 9, 5, 12, 37, 10, 0, 1, 2, 3, 34, 4, 11, 9, 5, 7, 37, 12, 11, 6,
  43, 38, 75, 70, 130, 100, 107, 7, 8, 12, 40, 44, 72, 76, 139, 10, 0, 1, 2, 3, 8, 4, 40, 36, 5,
  68, 37, 10, 0, 1, 2, 3, 34, 4, 66, 36, 5, 7, 37, 12, 11, 6, 43, 38, 75, 70, 130, 100, 200, 7,
  8, 12, 40, 44, 72, 76, 139, 134, 0, 1, 2, 3, 8, 4, 40, 36, 5, 68, 37, 198, 11, 6, 43, 38, 75,
  10, 104, 42, 136, 7, 101, 12, 11, 9, 43, 41, 75, 12, 11, 44, 43, 76, 8, 103, 0, 1, 2, 3, 34, 4,
  66, 36, 5, 68, 37, 10, 69, 6, 96, 38, 98, 70, 130, 9, 171, 7, 101, 10, 11, 42, 43, 74, 75, 134, 194,
  164, 235, 13, 8, 12, 11, 44, 43, 76, 75, 13, 258, 45, 264, 77, 229, 13, 104, 45, 107, 77, 139, 10, 296, 9
]
private def codes2 : List ℕ := [
  424, 41, 293, 13, 168, 45, 171, 77, 203, 12, 11, 44, 43, 76, 75, 13, 0, 1, 2, 3, 34, 4, 11, 36, 5,
  68, 37, 12, 0, 1, 2, 3, 34, 4, 66, 36, 5, 7, 37, 39, 69, 6, 96, 38, 98, 13, 130, 45, 171, 7,
  8, 39, 11, 71, 43, 102, 75, 12, 0, 1, 2, 3, 8, 4, 40, 36, 5, 68, 37, 12, 69, 6, 96, 38, 98,
  13, 104, 45, 136, 7, 101, 13, 133, 9, 160, 41, 162, 73, 11, 109, 43, 141, 8, 103, 40, 109, 72, 105, 226, 12,
  232, 44, 107, 76, 139, 10, 104, 42, 136, 74, 293, 12, 261, 9, 171, 41, 203, 10, 0, 1, 2, 3, 34, 4, 66,
  36, 5, 68, 37, 137, 69, 6, 96, 38, 98, 70, 130, 100, 264, 7, 101, 12, 133, 44, 160, 76, 162, 10, 194, 42,
  512, 74, 8, 13, 40, 45, 72, 77, 226, 198, 11, 106, 43, 138, 75, 13, 0, 1, 2, 3, 34, 4, 11, 9, 5,
  41, 37, 12, 69, 6, 96, 38, 98, 70, 130, 100, 107, 7, 101, 39, 133, 71, 160, 102, 162, 134, 0, 1, 2, 3
]
private def codes3 : List ℕ := [
  8, 4, 11, 36, 5, 68, 37, 10, 69, 6, 14, 38, 14, 13, 0, 1, 2, 3, 14, 4, 46, 9, 5, 41, 14,
  73, 46, 6, 78, 38, 8, 70, 40, 100, 72, 7, 14, 39, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 8, 12,
  40, 6, 72, 38, 98, 10, 0, 1, 2, 3, 34, 4, 11, 36, 5, 68, 14, 134, 46, 6, 78, 38, 8, 70, 40,
  100, 72, 7, 14, 39, 46, 71, 78, 102, 162, 10, 104, 42, 136, 74, 8, 12, 40, 9, 72, 41, 226, 73, 168, 106,
  200, 138, 229, 10, 104, 42, 136, 74, 14, 137, 11, 9, 43, 41, 14, 73, 46, 106, 78, 138, 320, 13, 110, 45, 107,
  77, 139, 10, 110, 42, 142, 74, 256, 257, 174, 109, 171, 141, 203, 201, 11, 106, 43, 138, 14, 10, 46, 42, 78, 74,
  293, 12, 238, 44, 107, 76, 14, 515, 11, 106, 43, 138, 75, 295, 302, 108, 171, 140, 203, 265, 110, 170, 107, 202, 139,
  326, 296, 172, 235, 204, 320, 321, 11, 234, 43, 324, 14, 265, 46, 236, 78, 353, 354, 13, 238, 45, 107, 77, 14, 12
]
private def codes4 : List ℕ := [
  11, 44, 43, 76, 14, 13, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 329, 0, 1, 2, 3, 34, 4, 0,
  1, 2, 3, 34, 4, 66, 6, 5, 38, 14, 13, 46, 6, 78, 7, 8, 39, 40, 71, 72, 7, 14, 12, 46, 44,
  78, 76, 8, 103, 0, 1, 2, 3, 8, 4, 40, 9, 5, 41, 37, 73, 69, 6, 96, 38, 98, 12, 104, 9, 136,
  7, 14, 39, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 8, 12, 40, 6, 72, 38, 98, 10, 130, 42, 424, 7,
  101, 39, 104, 71, 136, 102, 162, 10, 194, 9, 270, 41, 8, 10, 40, 42, 72, 74, 14, 198, 46, 106, 78, 105, 229,
  137, 104, 106, 136, 138, 256, 257, 110, 9, 142, 41, 395, 73, 168, 170, 200, 202, 290, 10, 174, 42, 206, 74, 293, 137,
  11, 234, 43, 294, 14, 257, 46, 106, 78, 138, 448, 201, 11, 327, 43, 268, 75, 10, 11, 42, 43, 74, 75, 13, 296,
  45, 107, 77, 139, 321, 174, 106, 107, 138, 139, 265, 325, 15, 171, 15, 203, 13, 238, 45, 171, 15, 203, 47, 11, 79
]
private def codes5 : List ℕ := [
  43, 15, 75, 47, 302, 79, 235, 141, 357, 111, 325, 143, 107, 15, 139, 13, 0, 1, 2, 3, 34, 4, 11, 36, 5,
  15, 14, 47, 0, 1, 2, 3, 34, 4, 66, 36, 5, 7, 14, 12, 46, 6, 78, 15, 98, 47, 0, 1, 2, 3,
  8, 4, 40, 36, 5, 15, 37, 12, 0, 1, 2, 3, 8, 4, 40, 36, 5, 7, 14, 39, 46, 6, 78, 38, 98,
  70, 104, 100, 136, 7, 8, 39, 40, 9, 72, 15, 162, 12, 0, 1, 2, 3, 8, 4, 40, 36, 5, 68, 37, 111,
  69, 6, 96, 38, 98, 10, 104, 42, 136, 7, 101, 12, 133, 9, 160, 41, 162, 10, 168, 42, 200, 15, 8, 47, 40,
  79, 72, 105, 14, 137, 46, 106, 78, 15, 229, 10, 104, 42, 136, 74, 293, 201, 110, 9, 142, 41, 290, 10, 0, 1,
  2, 3, 34, 4, 66, 36, 5, 68, 37, 137, 11, 6, 43, 15, 75, 47, 130, 79, 264, 7, 101, 39, 11, 71, 43,
  15, 14, 10, 46, 42, 78, 15, 8, 13, 40, 45, 72, 77, 139, 111, 11, 106, 43, 138, 75, 13, 104, 45, 136, 77
]
private def codes6 : List ℕ := [
  203, 13, 11, 9, 43, 41, 14, 73, 46, 109, 78, 15, 320, 47, 238, 79, 107, 105, 139, 137, 110, 173, 142, 15, 14,
  47, 0, 1, 2, 3, 34, 4, 11, 36, 5, 68, 37, 10, 69, 6, 96, 38, 98, 70, 130, 100, 107, 7, 14, 12,
  46, 44, 78, 15, 162, 13, 194, 45, 171, 77, 8, 12, 40, 44, 72, 15, 14, 47, 46, 79, 78, 141, 229, 167, 0,
  1, 2, 3, 34, 4, 66, 9, 5, 41, 37, 73, 0, 1, 2, 3, 34, 4, 11, 36, 5, 7, 37, 39, 0, 1,
  2, 3, 34, 4, 66, 36, 5, 7, 8, 39, 40, 6, 72, 38, 98, 10, 0, 1, 2, 3, 8, 4, 40, 36, 5,
  68, 37, 134, 69, 6, 96, 15, 8, 47, 40, 79, 72, 7, 101, 39, 133, 9, 160, 41, 162, 73, 104, 143, 136, 196,
  8, 103, 40, 9, 72, 41, 226, 73, 168, 207, 200, 289, 229, 10, 104, 42, 136, 74, 267, 137, 11, 9, 43, 41, 75,
  10, 168, 42, 200, 74, 293, 12, 261, 44, 107, 76, 139, 10, 232, 42, 334, 74, 256, 13, 258, 45, 171, 77, 203, 201
]
private def codes7 : List ℕ := [
  261, 106, 288, 15, 290, 10, 296, 42, 235, 74, 293, 321, 322, 170, 494, 15, 14, 47, 11, 79, 43, 138, 75, 13, 0,
  1, 2, 3, 14, 4, 11, 36, 5, 68, 14, 13, 46, 6, 78, 38, 98, 70, 11, 100, 43, 7, 75, 39, 0, 1,
  2, 3, 34, 4, 66, 36, 5, 68, 8, 12, 11, 6, 43, 38, 14, 13, 46, 45, 78, 7, 101, 39, 104, 71, 107,
  102, 139, 134, 0, 1, 2, 3, 8, 4, 0, 1, 2, 3, 14, 4, 46, 6, 5, 38, 37, 70, 69, 6, 96, 7,
  98, 39, 110, 9, 142, 7, 101, 12, 133, 44, 160, 76, 8, 10, 40, 42, 72, 74, 8, 12, 40, 44, 72, 76, 226,
  13, 104, 45, 136, 77, 229, 12, 104, 9, 136, 41, 267, 10, 168, 9, 200, 41, 293, 73, 168, 108, 200, 105, 320, 12,
  232, 44, 334, 15, 256, 47, 232, 79, 264, 169, 256, 201, 258, 108, 270, 140, 290, 10, 11, 42, 43, 74, 75, 10, 302,
  42, 424, 74, 293, 175, 325, 106, 107, 15, 139, 47, 418, 79, 264, 138, 448, 239, 11, 170, 43, 202, 75, 16, 296, 16
]
private def codes8 : List ℕ := [
  424, 15, 320, 13, 0, 1, 2, 3, 34, 4, 66, 16, 5, 48, 37, 80, 0, 1, 2, 3, 34, 4, 11, 16, 5,
  7, 14, 39, 11, 6, 43, 38, 75, 70, 130, 16, 107, 7, 8, 39, 40, 71, 72, 15, 139, 47, 194, 79, 171, 112,
  8, 13, 40, 16, 72, 48, 14, 12, 46, 9, 78, 41, 229, 13, 0, 1, 2, 3, 14, 4, 46, 9, 5, 41, 37,
  13, 69, 6, 96, 38, 98, 12, 110, 44, 142, 7, 101, 39, 133, 71, 160, 102, 162, 10, 0, 1, 2, 3, 8, 4,
  40, 16, 5, 48, 37, 10, 69, 6, 96, 38, 98, 12, 104, 44, 136, 7, 101, 12, 0, 1, 2, 3, 34, 4, 66,
  36, 5, 68, 8, 103, 40, 6, 72, 38, 98, 70, 130, 100, 462, 7, 101, 39, 104, 16, 136, 48, 162, 80, 11, 9,
  43, 41, 8, 10, 40, 42, 72, 74, 14, 144, 11, 228, 43, 105, 75, 137, 104, 106, 136, 138, 256, 208, 110, 9, 107,
  41, 139, 73, 168, 170, 200, 202, 290, 10, 0, 1, 2, 3, 34, 4, 66, 16, 5, 15, 37, 47, 69, 6, 96, 38
]
private def codes9 : List ℕ := [
  98, 13, 130, 45, 264, 7, 101, 10, 11, 42, 43, 15, 75, 47, 194, 79, 363, 141, 8, 103, 40, 16, 72, 48, 139,
  13, 325, 45, 264, 77, 229, 167, 104, 16, 136, 48, 14, 12, 11, 9, 43, 15, 75, 47, 168, 79, 200, 112, 578, 12,
  110, 44, 107, 76, 139, 13, 232, 45, 352, 77, 256, 13, 11, 16, 43, 15, 75, 47, 0, 1, 2, 3, 34, 4, 0,
  1, 2, 3, 34, 4, 66, 6, 5, 38, 14, 70, 46, 6, 78, 7, 98, 39, 130, 71, 160, 7, 14, 12, 46, 44,
  78, 76, 8, 103, 40, 16, 72, 48, 8, 80, 40, 108, 72, 140, 226, 167, 104, 199, 136, 112, 229, 144, 104, 9, 136,
  41, 14, 12, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 137, 69, 6, 96, 38, 98, 70, 0, 1, 2, 3,
  34, 4, 66, 36, 5, 68, 37, 10, 69, 6, 96, 38, 8, 10, 40, 42, 72, 7, 101, 39, 133, 71, 160, 102, 162,
  134, 104, 106, 136, 138, 8, 13, 40, 9, 72, 41, 226, 73, 168, 170, 200, 202, 229, 13, 0, 1, 2, 3, 34, 4
]
private def codes10 : List ℕ := [
  66, 9, 5, 15, 37, 47, 69, 6, 96, 38, 98, 70, 11, 16, 43, 7, 75, 10, 11, 42, 43, 74, 75, 134, 0,
  1, 2, 3, 8, 4, 40, 36, 5, 15, 14, 10, 46, 6, 78, 38, 98, 13, 104, 45, 136, 7, 101, 39, 110, 9,
  142, 41, 162, 73, 168, 16, 200, 48, 8, 80, 40, 135, 72, 105, 226, 137, 232, 173, 352, 112, 229, 13, 11, 45, 43,
  15, 75, 47, 0, 1, 2, 3, 34, 4, 0, 1, 2, 3, 14, 4, 11, 6, 5, 38, 14, 13, 46, 6, 78, 7,
  98, 12, 110, 44, 107, 7, 101, 12, 0, 1, 2, 3, 8, 4, 40, 16, 5, 48, 8, 80, 40, 6, 72, 38, 98,
  70, 0, 1, 2, 3, 34, 4, 66, 9, 5, 15, 37, 47, 0, 1, 2, 3, 8, 4, 40, 36, 5, 7, 37, 39,
  69, 6, 96, 38, 98, 70, 104, 100, 136, 7, 8, 12, 40, 9, 72, 41, 162, 10, 11, 42, 43, 74, 8, 10, 40,
  42, 72, 74, 226, 12, 232, 9, 107, 41, 139, 73, 104, 106, 136, 138, 354, 201, 261, 9, 171, 41, 203, 10, 168, 42
]
private def codes11 : List ℕ := [
  200, 74, 256, 257, 258, 172, 235, 105, 320, 137, 232, 16, 288, 15, 14, 10, 46, 42, 78, 74, 293, 201, 11, 170, 43,
  112, 14, 10, 11, 42, 43, 74, 75, 295, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 13, 69, 6, 96, 38,
  98, 13, 11, 16, 43, 7, 75, 12, 133, 44, 160, 15, 162, 47, 0, 1, 2, 3, 8, 4, 11, 36, 5, 15, 14,
  47, 46, 6, 78, 38, 98, 70, 11, 100, 43, 7, 75, 39, 110, 9, 142, 41, 162, 73, 168, 164, 107, 196, 8, 103,
  40, 135, 72, 15, 14, 13, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 12, 69, 6, 96, 38, 98, 10, 130,
  42, 200, 7, 14, 39, 46, 71, 78, 102, 162, 134, 0, 1, 2, 3, 8, 4, 40, 36, 5, 68, 37, 198, 69, 6,
  96, 38, 98, 10, 104, 42, 136, 7, 101, 12, 133, 9, 160, 41, 162, 73, 168, 106, 200, 138, 8, 12, 40, 44, 72,
  76, 226, 137, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 201, 69, 6, 96, 38, 14, 10, 46, 42, 78, 7
]
private def codes12 : List ℕ := [
  101, 13, 133, 16, 160, 48, 162, 80, 11, 106, 43, 15, 8, 47, 40, 16, 72, 48, 226, 80, 174, 16, 107, 48, 139,
  10, 104, 42, 136, 74, 293, 144, 238, 9, 171, 15, 203, 47, 168, 79, 200, 138, 448, 208, 450, 300, 235, 105, 395, 111,
  11, 16, 43, 48, 75, 13, 258, 45, 352, 77, 320, 13, 261, 45, 107, 15, 139, 10, 325, 42, 270, 15, 293, 47, 520,
  16, 171, 48, 14, 80, 11, 106, 43, 138, 14, 13, 46, 45, 78, 77, 427, 144, 110, 170, 107, 202, 139, 12, 110, 44,
  142, 76, 320, 13, 174, 45, 171, 77, 203, 239, 174, 108, 206, 140, 480, 13, 238, 45, 235, 77, 427, 303, 11, 172, 43,
  204, 75, 272, 610, 109, 352, 141, 331, 355, 360, 236, 107, 269, 14, 12, 46, 44, 78, 76, 491, 336, 0, 1, 2, 3,
  34, 4, 66, 36, 5, 68, 14, 303, 46, 6, 78, 38, 98, 70, 130, 100, 206, 7, 101, 12, 110, 44, 142, 76, 162,
  134, 194, 164, 462, 196, 8, 103, 40, 108, 17, 140, 17, 198, 0, 1, 2, 3, 17, 4, 49, 36, 5, 68, 17, 336
]
private def codes13 : List ℕ := [
  49, 6, 81, 15, 14, 47, 46, 79, 78, 7, 17, 12, 49, 16, 81, 48, 162, 80, 110, 143, 142, 196, 8, 103, 40,
  16, 72, 48, 226, 80, 174, 207, 206, 289, 14, 10, 46, 42, 78, 74, 17, 13, 49, 9, 81, 41, 331, 73, 110, 106,
  142, 15, 17, 47, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 111, 69, 6, 96, 38, 98, 70, 130, 100, 273,
  7, 101, 10, 133, 42, 160, 15, 17, 13, 0, 1, 2, 3, 8, 4, 11, 36, 5, 68, 14, 111, 46, 6, 78, 38,
  98, 70, 104, 100, 107, 7, 101, 39, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 8, 103, 40, 6, 72, 38, 98,
  70, 0, 1, 2, 3, 17, 4, 11, 36, 5, 68, 14, 134, 46, 6, 78, 38, 8, 10, 40, 16, 72, 7, 14, 39,
  46, 71, 78, 102, 162, 13, 104, 45, 136, 77, 8, 103, 40, 9, 72, 41, 226, 73, 168, 109, 200, 15, 17, 10, 49,
  42, 81, 74, 17, 12, 49, 9, 81, 41, 256, 73, 0, 1, 2, 3, 34, 4, 66, 36, 5, 68, 37, 10, 0, 1
]
private def codes14 : List ℕ := [
  2, 3, 34, 4, 66, 36, 5, 7, 17, 39, 49, 6, 81, 38, 98, 10, 130, 42, 264, 7, 8, 12, 40, 16, 72,
  48, 162, 80, 11, 106, 43, 138, 8, 103, 40, 108, 72, 112, 226, 144, 325, 9, 107, 41, 14, 73, 46, 172, 78, 176,
  17, 208, 11, 9, 43, 15, 75, 47, 110, 79, 142, 15, 17, 47, 49, 79, 81, 105, 139, 111, 11, 16, 43, 48, 14,
  10, 46, 42, 78, 74, 203, 175, 238, 16, 107, 48, 139, 10, 110, 42, 142, 74, 17, 239, 49, 16, 81, 48, 203, 80,
  174, 106, 206, 138, 267, 295, 113, 300, 145, 112, 320, 144, 238, 16, 299, 15, 14, 12, 46, 44, 78, 76, 320, 13, 322,
  45, 273, 77, 17, 111, 11, 108, 43, 15, 75, 47, 305, 79, 273, 141, 555, 12, 11, 44, 43, 76, 14, 111, 46, 143,
  78, 205, 331, 239, 177, 108, 107, 140, 139, 12, 110, 44, 142, 76, 480, 13, 0, 1, 2, 3, 34, 4, 66, 36, 5,
  68, 37, 329, 69, 6, 96, 15, 98, 47, 130, 79, 337, 7, 14, 39, 46, 71, 78, 102, 162
]

set_option maxRecDepth 10000 in
private lemma codes0_ok : codes0.length = 200 ∧ checkCodes 6 codes0 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes1_ok : codes1.length = 200 ∧ checkCodes 206 codes1 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes2_ok : codes2.length = 200 ∧ checkCodes 406 codes2 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes3_ok : codes3.length = 200 ∧ checkCodes 606 codes3 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes4_ok : codes4.length = 200 ∧ checkCodes 806 codes4 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes5_ok : codes5.length = 200 ∧ checkCodes 1006 codes5 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes6_ok : codes6.length = 200 ∧ checkCodes 1206 codes6 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes7_ok : codes7.length = 200 ∧ checkCodes 1406 codes7 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes8_ok : codes8.length = 200 ∧ checkCodes 1606 codes8 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes9_ok : codes9.length = 200 ∧ checkCodes 1806 codes9 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes10_ok : codes10.length = 200 ∧ checkCodes 2006 codes10 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes11_ok : codes11.length = 200 ∧ checkCodes 2206 codes11 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes12_ok : codes12.length = 200 ∧ checkCodes 2406 codes12 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes13_ok : codes13.length = 200 ∧ checkCodes 2606 codes13 = true := by decide
set_option maxRecDepth 10000 in
private lemma codes14_ok : codes14.length = 195 ∧ checkCodes 2806 codes14 = true := by decide

private lemma exists_witness (n : ℕ) (hn1 : 5 < n) (hn2 : n ≤ 3000) :
    ∃ p q f : ℕ, P n p q f :=
  if h0 : n < 206 then
    have hk : n - 6 < codes0.length := by rw [codes0_ok.1]; omega
    have hres := checkCodes_sound codes0 6 (n - 6) codes0_ok.2 hk
    by
      have heq : 6 + (n - 6) = n := by omega
      rwa [heq] at hres
  else if h1 : n < 406 then
    have hk : n - 206 < codes1.length := by rw [codes1_ok.1]; omega
    have hres := checkCodes_sound codes1 206 (n - 206) codes1_ok.2 hk
    by
      have heq : 206 + (n - 206) = n := by omega
      rwa [heq] at hres
  else if h2 : n < 606 then
    have hk : n - 406 < codes2.length := by rw [codes2_ok.1]; omega
    have hres := checkCodes_sound codes2 406 (n - 406) codes2_ok.2 hk
    by
      have heq : 406 + (n - 406) = n := by omega
      rwa [heq] at hres
  else if h3 : n < 806 then
    have hk : n - 606 < codes3.length := by rw [codes3_ok.1]; omega
    have hres := checkCodes_sound codes3 606 (n - 606) codes3_ok.2 hk
    by
      have heq : 606 + (n - 606) = n := by omega
      rwa [heq] at hres
  else if h4 : n < 1006 then
    have hk : n - 806 < codes4.length := by rw [codes4_ok.1]; omega
    have hres := checkCodes_sound codes4 806 (n - 806) codes4_ok.2 hk
    by
      have heq : 806 + (n - 806) = n := by omega
      rwa [heq] at hres
  else if h5 : n < 1206 then
    have hk : n - 1006 < codes5.length := by rw [codes5_ok.1]; omega
    have hres := checkCodes_sound codes5 1006 (n - 1006) codes5_ok.2 hk
    by
      have heq : 1006 + (n - 1006) = n := by omega
      rwa [heq] at hres
  else if h6 : n < 1406 then
    have hk : n - 1206 < codes6.length := by rw [codes6_ok.1]; omega
    have hres := checkCodes_sound codes6 1206 (n - 1206) codes6_ok.2 hk
    by
      have heq : 1206 + (n - 1206) = n := by omega
      rwa [heq] at hres
  else if h7 : n < 1606 then
    have hk : n - 1406 < codes7.length := by rw [codes7_ok.1]; omega
    have hres := checkCodes_sound codes7 1406 (n - 1406) codes7_ok.2 hk
    by
      have heq : 1406 + (n - 1406) = n := by omega
      rwa [heq] at hres
  else if h8 : n < 1806 then
    have hk : n - 1606 < codes8.length := by rw [codes8_ok.1]; omega
    have hres := checkCodes_sound codes8 1606 (n - 1606) codes8_ok.2 hk
    by
      have heq : 1606 + (n - 1606) = n := by omega
      rwa [heq] at hres
  else if h9 : n < 2006 then
    have hk : n - 1806 < codes9.length := by rw [codes9_ok.1]; omega
    have hres := checkCodes_sound codes9 1806 (n - 1806) codes9_ok.2 hk
    by
      have heq : 1806 + (n - 1806) = n := by omega
      rwa [heq] at hres
  else if h10 : n < 2206 then
    have hk : n - 2006 < codes10.length := by rw [codes10_ok.1]; omega
    have hres := checkCodes_sound codes10 2006 (n - 2006) codes10_ok.2 hk
    by
      have heq : 2006 + (n - 2006) = n := by omega
      rwa [heq] at hres
  else if h11 : n < 2406 then
    have hk : n - 2206 < codes11.length := by rw [codes11_ok.1]; omega
    have hres := checkCodes_sound codes11 2206 (n - 2206) codes11_ok.2 hk
    by
      have heq : 2206 + (n - 2206) = n := by omega
      rwa [heq] at hres
  else if h12 : n < 2606 then
    have hk : n - 2406 < codes12.length := by rw [codes12_ok.1]; omega
    have hres := checkCodes_sound codes12 2406 (n - 2406) codes12_ok.2 hk
    by
      have heq : 2406 + (n - 2406) = n := by omega
      rwa [heq] at hres
  else if h13 : n < 2806 then
    have hk : n - 2606 < codes13.length := by rw [codes13_ok.1]; omega
    have hres := checkCodes_sound codes13 2606 (n - 2606) codes13_ok.2 hk
    by
      have heq : 2606 + (n - 2606) = n := by omega
      rwa [heq] at hres
  else if h14 : n < 3001 then
    have hk : n - 2806 < codes14.length := by rw [codes14_ok.1]; omega
    have hres := checkCodes_sound codes14 2806 (n - 2806) codes14_ok.2 hk
    by
      have heq : 2806 + (n - 2806) = n := by omega
      rwa [heq] at hres
  else by omega

private lemma set_P_finite (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
  intro t ht
  have hsum : t.1 + t.2.1 + t.2.2 = n := ht.1
  exact ⟨by simp only [Set.mem_Iic]; omega, by simp only [Set.mem_Iic]; omega, by simp only [Set.mem_Iic]; omega⟩

end OMA.Proof_oeis_a211165_R1_H1

theorem OMA.solution : OMA.R_oeis_a211165_R1.H1 := by
  intro n hn1 hn2
  obtain ⟨p, q, f, hP⟩ := OMA.Proof_oeis_a211165_R1_H1.exists_witness n hn1 hn2
  exact (Set.ncard_pos (OMA.Proof_oeis_a211165_R1_H1.set_P_finite n)).mpr ⟨(p, q, f), hP⟩

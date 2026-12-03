import OMAReductions.R_oeis_a218867_R1

-- Step oeis-a218867.R1.H1: hypothesis H1 of reduction oeis-a218867.R1
-- Credit: @Pirat91

private lemma mk_case {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hp4 : (p - 4).Prime) (hq4 : (q + 4).Prime)
    (heq : if n % 6 = 4 then p - q = n ∧ 2 * q < n else p + (1 + n % 6) * q = n) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q :=
  ⟨p, q, hp, hq, hqp, hp4, hq4, heq⟩

private lemma chunk_0 (n : ℕ) (h1 : 50001 ≤ n) (h2 : n ≤ 50030) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q := by
  interval_cases n
  · exact mk_case (p := 48413) (q := 397) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50231) (q := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48341) (q := 277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 46727) (q := 1093) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48491) (q := 379) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49037) (q := 487) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49121) (q := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 47297) (q := 907) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48677) (q := 673) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48197) (q := 457) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 43973) (q := 1009) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49121) (q := 907) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 46751) (q := 1093) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma chunk_1 (n : ℕ) (h1 : 50031 ≤ n) (h2 : n ≤ 50060) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q := by
  interval_cases n
  · exact mk_case (p := 44843) (q := 1297) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49367) (q := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49121) (q := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48197) (q := 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 127) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49463) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48527) (q := 379) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48821) (q := 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50363) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49667) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma chunk_2 (n : ℕ) (h1 : 50061 ≤ n) (h2 : n ≤ 50090) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q := by
  interval_cases n
  · exact mk_case (p := 44273) (q := 1447) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50291) (q := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48677) (q := 463) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 37991) (q := 3019) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50231) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48593) (q := 739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48821) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50387) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48413) (q := 277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49463) (q := 613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49463) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48593) (q := 1489) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 47657) (q := 1213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49037) (q := 349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma chunk_3 (n : ℕ) (h1 : 50091 ≤ n) (h2 : n ≤ 50120) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q := by
  interval_cases n
  · exact mk_case (p := 49943) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50591) (q := 499) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48341) (q := 439) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50291) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 79) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 44987) (q := 853) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48593) (q := 379) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 45677) (q := 739) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48623) (q := 1489) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49787) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49943) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49463) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49121) (q := 499) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma chunk_4 (n : ℕ) (h1 : 50121 ≤ n) (h2 : n ≤ 50150) :
    ∃ p q : ℕ, OMA.S_oeis_a218867.Counted n p q := by
  interval_cases n
  · exact mk_case (p := 22133) (q := 6997) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50231) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 47741) (q := 397) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 48197) (q := 643) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50231) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49433) (q := 349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 163) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50231) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49811) (q := 109) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49367) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50333) (q := 193) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 47717) (q := 1213) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49037) (q := 277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50543) (q := 397) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 40853) (q := 1549) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50051) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 50123) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mk_case (p := 49481) (q := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n hle hgt _
  by_cases h0 : n ≤ 50030
  · exact chunk_0 n (by omega) h0
  by_cases h1 : n ≤ 50060
  · exact chunk_1 n (by omega) h1
  by_cases h2 : n ≤ 50090
  · exact chunk_2 n (by omega) h2
  by_cases h3 : n ≤ 50120
  · exact chunk_3 n (by omega) h3
  exact chunk_4 n (by omega) hle

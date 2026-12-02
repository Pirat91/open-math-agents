import OMAStatements.S_mo_275274

-- Problem: Sums of quadratic forms over finite abelian groups
-- Upstream: formal-conjectures statements/mo-275274.lean:0 (declaration OMA.S_mo_275274.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Matrix AddChar

namespace OMA.P_mo_275274

private lemma sum_addChar_eq {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (χ : AddChar A ℂ) :
    ∑ b : A, χ b = if χ = 0 then (Fintype.card A : ℂ) else 0 := by
  by_cases h : χ = 0
  · subst h
    simp
  · rw [if_neg h]
    have hex : ∃ x : A, χ x ≠ 1 := by
      by_contra hall
      push_neg at hall
      apply h
      ext x
      exact hall x
    rcases hex with ⟨x, hx⟩
    have hmul : χ x * ∑ b : A, χ b = ∑ b : A, χ b := by
      rw [Finset.mul_sum]
      calc ∑ b : A, χ x * χ b
          = ∑ b : A, χ (x + b) := by
            congr 1; ext b; exact (map_add_eq_mul χ x b).symm
        _ = ∑ b : A, χ b := by
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
    have hsub : (χ x - 1) * ∑ b : A, χ b = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hx)

private lemma star_addChar_eq_neg {A : Type*} [AddCommGroup A] [Fintype A]
    (χ : AddChar A ℂ) (b : A) :
    star (χ b) = χ (-b) := by
  have hpow : (χ b) ^ Fintype.card A = 1 := by
    rw [← map_nsmul_eq_pow, card_nsmul_eq_zero, map_zero_eq_one]
  have hnorm : ‖χ b‖ = 1 := by
    have h1 : ‖χ b‖ ^ Fintype.card A = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card A := Fintype.card_pos
    rcases lt_trichotomy ‖χ b‖ 1 with hlt | heq | hgt
    · exfalso
      have : ‖χ b‖ ^ Fintype.card A < 1 ^ Fintype.card A :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) hpos.ne'
      rw [one_pow, h1] at this
      exact lt_irrefl 1 this
    · exact heq
    · exfalso
      have : 1 ^ Fintype.card A < ‖χ b‖ ^ Fintype.card A :=
        pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
      rw [one_pow, h1] at this
      exact lt_irrefl 1 this
  have hstar : star (χ b) * χ b = 1 := by
    rw [Complex.star_def, Complex.conj_mul']
    simp [hnorm]
  have hneg : χ (-b) * χ b = 1 := by
    rw [← map_add_eq_mul, neg_add_cancel, map_zero_eq_one]
  have hne : χ b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hneg
    exact zero_ne_one hneg
  exact mul_right_cancel₀ hne (hstar.trans hneg.symm)

private lemma fourier_mul_conjTranspose {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) :
    OMA.S_mo_275274.fourier q * (OMA.S_mo_275274.fourier q)ᴴ = 1 := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsqrt : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ) =
      (Fintype.card A : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  ext a c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, OMA.S_mo_275274.fourier,
    Matrix.one_apply]
  have hstar_sqrt : star (Real.sqrt (Fintype.card A) : ℂ) = (Real.sqrt (Fintype.card A) : ℂ) := by
    simp
  have hterm : ∀ b : A,
      (q a b / (Real.sqrt (Fintype.card A) : ℂ)) *
        star (q c b / (Real.sqrt (Fintype.card A) : ℂ)) =
      q (a - c) b / (Fintype.card A : ℂ) := by
    intro b
    rw [star_div₀, hstar_sqrt, star_addChar_eq_neg]
    rw [div_mul_div_comm, hsqrt]
    congr 1
    have : q (a - c) = q a + (- q c) := by
      rw [sub_eq_add_neg, map_add, map_neg]
    rw [this]
    simp [AddChar.add_apply, AddChar.neg_apply]
  simp_rw [hterm, ← Finset.sum_div, sum_addChar_eq]
  by_cases hac : a = c
  · subst hac
    simp [hcard]
  · have hne : q (a - c) ≠ 0 := by
      intro h0
      apply hac
      have : a - c = 0 := q.injective (h0.trans (map_zero q).symm)
      exact sub_eq_zero.mp this
    rw [if_neg hne, if_neg hac, zero_div]

private def flipChar {A : Type*} [AddCommGroup A] [Fintype A]
    (q : A ≃+ AddChar A ℂ) (c : A) : AddChar A ℂ where
  toFun b := q b c
  map_zero_eq_one' := by simp
  map_add_eq_mul' b1 b2 := by
    rw [map_add]
    rfl

private lemma fourier_sq_perm {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) :
    ∃ π : Equiv.Perm A,
      (OMA.S_mo_275274.fourier q) ^ 2 = Matrix.of (fun a c => if a = π c then (1 : ℂ) else 0) := by
  let σ : A → A := fun c => q.symm (- flipChar q c)
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsqrt : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ) =
      (Fintype.card A : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hsq : (OMA.S_mo_275274.fourier q) ^ 2 =
      Matrix.of (fun a c => if a = σ c then (1 : ℂ) else 0) := by
    ext a c
    rw [sq, Matrix.mul_apply, Matrix.of_apply]
    simp only [OMA.S_mo_275274.fourier]
    have hterm : ∀ b : A,
        (q a b / (Real.sqrt (Fintype.card A) : ℂ)) *
          (q b c / (Real.sqrt (Fintype.card A) : ℂ)) =
        (q a + flipChar q c) b / (Fintype.card A : ℂ) := by
      intro b
      rw [div_mul_div_comm, hsqrt]
      rfl
    simp_rw [hterm, ← Finset.sum_div, sum_addChar_eq]
    have hiff : q a + flipChar q c = 0 ↔ a = σ c := by
      constructor
      · intro h
        have h1 : q a = - flipChar q c := eq_neg_of_add_eq_zero_left h
        exact ((q.symm_apply_eq).mpr h1.symm).symm
      · intro h
        subst h
        simp [σ]
    by_cases hac : a = σ c
    · rw [if_pos (hiff.mpr hac), if_pos hac, div_self hcard]
    · rw [if_neg (mt hiff.mp hac), if_neg hac, zero_div]
  have hσ_inj : Function.Injective σ := by
    intro c1 c2 heq
    have hleft : (OMA.S_mo_275274.fourier q)ᴴ * OMA.S_mo_275274.fourier q = 1 :=
      mul_eq_one_comm.mp (fourier_mul_conjTranspose q)
    have hinv : ((OMA.S_mo_275274.fourier q)ᴴ ^ 2) * (OMA.S_mo_275274.fourier q) ^ 2 = 1 := by
      calc ((OMA.S_mo_275274.fourier q)ᴴ ^ 2) * (OMA.S_mo_275274.fourier q) ^ 2
          = (OMA.S_mo_275274.fourier q)ᴴ *
              (((OMA.S_mo_275274.fourier q)ᴴ * OMA.S_mo_275274.fourier q) *
                OMA.S_mo_275274.fourier q) := by
            simp [sq, Matrix.mul_assoc]
        _ = 1 := by rw [hleft, Matrix.one_mul, hleft]
    let v : A → ℂ := Pi.single c1 1 - Pi.single c2 1
    have hv0 : (OMA.S_mo_275274.fourier q) ^ 2 *ᵥ v = 0 := by
      ext a
      rw [hsq]
      simp [v, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, heq]
    have hv : v = 0 := by
      calc v = (1 : Matrix A A ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (((OMA.S_mo_275274.fourier q)ᴴ ^ 2) * (OMA.S_mo_275274.fourier q) ^ 2) *ᵥ v := by
            rw [hinv]
        _ = ((OMA.S_mo_275274.fourier q)ᴴ ^ 2) *ᵥ ((OMA.S_mo_275274.fourier q) ^ 2 *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    have h1 := congr_fun hv c1
    simp only [v, Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, sub_eq_zero] at h1
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), ?_⟩
  exact hsq

private lemma permMatrix_pow {A : Type*} [Fintype A] [DecidableEq A]
    (π : Equiv.Perm A) (k : ℕ) :
    (Matrix.of (fun a c => if a = π c then (1 : ℂ) else 0)) ^ k =
      Matrix.of (fun a c => if a = (π ^ k) c then (1 : ℂ) else 0) := by
  induction k with
  | zero =>
    ext a c
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih]
    ext a c
    rw [Matrix.mul_apply, Matrix.of_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (π c)]
    · simp [pow_succ]
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma fourier_pow_eq_one {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) :
    (OMA.S_mo_275274.fourier q) ^ (2 * (Fintype.card A).factorial) = 1 := by
  rcases fourier_sq_perm q with ⟨π, hπ⟩
  rw [pow_mul, hπ, permMatrix_pow]
  have hord : π ^ (Fintype.card A).factorial = 1 := by
    rw [← Fintype.card_perm]
    exact pow_card_eq_one
  rw [hord]
  ext a c
  simp only [Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  rfl

private lemma charpoly_root_pow_eq_one {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (q : A ≃+ AddChar A ℂ) {z : ℂ} (hz : z ∈ (OMA.S_mo_275274.fourier q).charpoly.roots) :
    z ^ (2 * (Fintype.card A).factorial) = 1 := by
  set M := OMA.S_mo_275274.fourier q
  have hroot : M.charpoly.IsRoot z := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hz
  have hdet : (Matrix.scalar A z - M).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : M *ᵥ v = z • v := by
    have h1 : (Matrix.scalar A z) *ᵥ v - M *ᵥ v = 0 := by
      rw [← Matrix.sub_mulVec]
      exact hv
    have h2 : M *ᵥ v = (Matrix.scalar A z) *ᵥ v := (sub_eq_zero.mp h1).symm
    rw [h2]
    ext a
    simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ v = (z ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hN := hpow (2 * (Fintype.card A).factorial)
  rw [fourier_pow_eq_one q, Matrix.one_mulVec] at hN
  have hsub : (z ^ (2 * (Fintype.card A).factorial) - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hN, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

end OMA.P_mo_275274

theorem OMA.solution : type_of% @OMA.S_mo_275274.main := by
  intro A _ _ _ q
  set M := OMA.S_mo_275274.fourier q
  set N := 2 * (Fintype.card A).factorial
  have hNpos : 0 < N := by positivity
  have hsqrt_ne : (Real.sqrt (Fintype.card A) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have htrace : ∑ a : A, q a a = (Real.sqrt (Fintype.card A) : ℂ) * M.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    congr 1
    ext a
    simp only [M, OMA.S_mo_275274.fourier]
    exact (mul_div_cancel₀ _ hsqrt_ne).symm
  rw [htrace]
  congr 1
  have hne : M.charpoly ≠ 0 := M.charpoly_monic.ne_zero
  rw [Matrix.trace_eq_sum_roots_charpoly]
  have hsub : M.charpoly.roots.toFinset ⊆ nthRootsFinset N (1 : ℂ) := by
    intro z hz
    rw [Multiset.mem_toFinset] at hz
    rw [mem_nthRootsFinset hNpos]
    exact OMA.P_mo_275274.charpoly_root_pow_eq_one q hz
  calc M.charpoly.roots.sum
      = ∑ z ∈ M.charpoly.roots.toFinset, (Multiset.count z M.charpoly.roots : ℂ) * z := by
        rw [Finset.sum_multiset_count]
        simp [nsmul_eq_mul]
    _ = ∑ z ∈ M.charpoly.roots.toFinset, (rootMultiplicity z M.charpoly : ℂ) * z := by
        congr 1
        ext z
        rw [Polynomial.count_roots]
    _ = ∑ z ∈ nthRootsFinset N (1 : ℂ), (rootMultiplicity z M.charpoly : ℂ) * z := by
        apply Finset.sum_subset hsub
        intro z _ hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne] at hz
        have h0 : rootMultiplicity z M.charpoly = 0 :=
          Polynomial.rootMultiplicity_eq_zero hz
        simp [h0]

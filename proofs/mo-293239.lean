import OMAStatements.S_mo_293239

open MeasureTheory Filter Topology FourierTransform Real Set

namespace OMA.S_mo_293239

theorem im_eq (f : ℝ → ℝ) (hf : Integrable f) (t ξ : ℝ) :
    (𝓕 (fun x => (f x : ℂ)) ξ * Complex.exp (2 * π * ξ * t * Complex.I)).im
      = ∫ u, f (t - u) * sin (2 * π * ξ * u) := by
  rw [fourier_real_eq_integral_exp_smul, ← integral_mul_const]
  have hpt (v : ℝ) : Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • (f v : ℂ)
      * Complex.exp (2 * π * ξ * t * Complex.I)
        = (f v : ℂ) * Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I) := by
    rw [smul_eq_mul, mul_comm _ (f v : ℂ), mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hpt]
  have hint : Integrable (fun v : ℝ => (f v : ℂ) * Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I)) :=
    hf.abs.mono' (hf.ofReal.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(2 * π * ξ * (t - v)) * Complex.I)).aestronglyMeasurable)
      (Eventually.of_forall fun v => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one, norm_eq_abs])
  have h1 := integral_im hint
  simp only [RCLike.im_to_complex] at h1
  rw [← h1]
  simp_rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [← integral_sub_left_eq_self _ (μ := volume) t]
  simp only [sub_sub_cancel]

theorem inner_sin (R u : ℝ) :
    ∫ ξ in (0 : ℝ)..R, sin (2 * π * ξ * u) = (1 - cos (2 * π * R * u)) / (2 * π * u) := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R) sin (by positivity : 2 * π * u ≠ 0)
  simp_rw [show ∀ ξ, 2 * π * ξ * u = 2 * π * u * ξ by intro; ring, h, integral_sin, mul_zero, cos_zero, smul_eq_mul]
  rw [show 2 * π * u * R = 2 * π * R * u by ring]; field_simp

theorem fubini (f : ℝ → ℝ) (hf : Integrable f) (t R : ℝ) (hR : 0 ≤ R) :
    ∫ ξ in (0 : ℝ)..R, ∫ u, f (t - u) * sin (2 * π * ξ * u)
      = ∫ u, f (t - u) * ((1 - cos (2 * π * R * u)) / (2 * π * u)) := by
  have hft : Integrable (fun u => f (t - u)) := hf.comp_sub_left t
  rw [intervalIntegral.integral_of_le hR]
  have hint : Integrable (Function.uncurry fun ξ u => f (t - u) * sin (2 * π * ξ * u))
      ((volume.restrict (Ioc 0 R)).prod volume) :=
    ((integrable_const (1 : ℝ)).mul_prod hft.abs).mono'
      (hft.aestronglyMeasurable.comp_snd.mul
        (by fun_prop : Continuous fun z : ℝ × ℝ => sin (2 * π * z.1 * z.2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        simpa [Function.uncurry] using mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  rw [integral_integral_swap hint]; congr 1; ext u
  rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, inner_sin]

theorem odd_zero (c R : ℝ) :
    ∫ u in (-1 : ℝ)..1, c * ((1 - cos (2 * π * R * u)) / (2 * π * u)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun u => c * ((1 - cos (2 * π * R * u)) / (2 * π * u)))
  simp only [neg_neg, mul_neg, cos_neg, div_neg, intervalIntegral.integral_neg] at h
  linarith

theorem kernel_bound (R u : ℝ) (hu : |u| ≤ 1) :
    |(1 - cos (2 * π * R * u)) / (2 * π * u)| ≤ π * R ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp; positivity
  have h1 := one_sub_sq_div_two_le_cos (x := 2 * π * R * u)
  have h2 := cos_le_one (2 * π * R * u)
  rw [abs_div, div_le_iff₀ (by positivity), abs_of_nonneg (by linarith), abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos pi_pos]
  have : (2 * π * R * u) ^ 2 / 2 = 2 * π ^ 2 * R ^ 2 * |u| ^ 2 := by rw [sq_abs]; ring
  nlinarith [pi_pos, sq_nonneg R, abs_nonneg u,
    mul_le_mul_of_nonneg_left (show |u| ^ 2 ≤ |u| by nlinarith [abs_nonneg u])
      (by positivity : 0 ≤ 2 * π ^ 2 * R ^ 2)]

theorem key (f : ℝ → ℝ) (M : ℝ) (hM : ∀ x, |f x| ≤ M) (hf : Integrable f) (t : ℝ)
    (hd : DifferentiableAt ℝ f t) : ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ ξ in (0 : ℝ)..R,
      (𝓕 (fun x => (f x : ℂ)) ξ * Complex.exp (2 * π * ξ * t * Complex.I)).im)
      atTop (𝓝 L) := by
  have hft : Integrable (fun u => f (t - u)) := hf.comp_sub_left t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨K, hK⟩ := hd.isBigO_sub.bound
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.mp hK
  set I : Set ℝ := Ioc (-1) 1
  let φ : ℝ → ℝ := fun u => (f (t - u) - I.indicator (fun _ => f t) u) / u
  have hφb (u : ℝ) : |φ u| ≤ |f (t - u)| + I.indicator (fun _ => |K| + 2 * M / δ) u := by
    by_cases huI : u ∈ I
    · simp only [φ, indicator_of_mem huI]
      rcases eq_or_ne u 0 with rfl | hu0; · simp; positivity
      have hpu : 0 < |u| := abs_pos.mpr hu0
      rw [abs_div, div_le_iff₀ hpu]
      have hMd : 0 ≤ 2 * M / δ := by positivity
      by_cases hsmall : |u| < δ
      · have := hδK (y := t - u) (by simpa [dist_eq, abs_sub_comm] using hsmall)
        simp only [norm_eq_abs, sub_sub_cancel_left, abs_neg] at this
        nlinarith [abs_nonneg K, le_abs_self K, abs_nonneg (f (t - u))]
      · push Not at hsmall
        have h1 : |f (t - u) - f t| ≤ 2 * M := by have := abs_sub (f (t - u)) (f t); linarith [hM (t - u), hM t]
        have h2 : 2 * M ≤ (2 * M / δ) * |u| := by rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
        nlinarith [abs_nonneg K, abs_nonneg (f (t - u))]
    · simp only [φ, indicator_of_notMem huI, add_zero, sub_zero, abs_div]
      refine div_le_self (abs_nonneg _) ?_
      simp only [I, mem_Ioc, not_and_or, not_lt, not_le] at huI
      rcases huI with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  have hφm : AEStronglyMeasurable φ :=
    ((hft.aemeasurable.sub (measurable_const.indicator measurableSet_Ioc).aemeasurable).div
      aemeasurable_id).aestronglyMeasurable
  have hφ : Integrable φ :=
    (hft.abs.add (((continuous_const.integrableOn_Icc (a := -1) (b := 1)).mono_set
      Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc)).mono' hφm
      (Eventually.of_forall fun u => by simpa [norm_eq_abs] using hφb u)
  have hRL : Tendsto (fun R : ℝ => ∫ u, φ u * cos (2 * π * R * u)) atTop (𝓝 0) := by
    have h2 := (Complex.continuous_re.tendsto 0).comp
      ((Real.tendsto_integral_exp_smul_cocompact (fun v => (φ v : ℂ))).mono_left atTop_le_cocompact)
    simp only [Complex.zero_re] at h2
    refine h2.congr fun w => ?_
    have hint : Integrable (fun v : ℝ => 𝐞 (-(v * w)) • (φ v : ℂ)) :=
      hφ.abs.mono' (by
        simp_rw [Circle.smul_def, fourierChar_apply, smul_eq_mul]
        exact (by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (↑(2 * π * -(v * w)) * Complex.I)).aestronglyMeasurable.mul
          hφ.ofReal.aestronglyMeasurable)
        (Eventually.of_forall fun v => by simp)
    have h3 := integral_re hint
    simp only [RCLike.re_to_complex] at h3
    simp only [Function.comp_apply, ← h3]
    congr 1; ext v
    rw [Circle.smul_def, fourierChar_apply, smul_eq_mul, Complex.re_mul_ofReal,
      Complex.exp_ofReal_mul_I_re, mul_comm, show 2 * π * -(v * w) = -(2 * π * w * v) by ring, cos_neg]
  refine ⟨(1 / (2 * π)) * ∫ u, φ u, ?_⟩
  have hlim := (tendsto_const_nhds (x := (1 / (2 * π)) * ∫ u, φ u)).sub (hRL.const_mul (1 / (2 * π)))
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  symm; simp_rw [im_eq f hf t]; rw [fubini f hf t R hR]
  have hpt (u : ℝ) : f (t - u) * ((1 - cos (2 * π * R * u)) / (2 * π * u))
      = (1 / (2 * π)) * φ u - (1 / (2 * π)) * (φ u * cos (2 * π * R * u))
        + I.indicator (fun u => f t * ((1 - cos (2 * π * R * u)) / (2 * π * u))) u := by
    rcases eq_or_ne u 0 with rfl | hu0; · simp [φ, indicator_apply]
    by_cases huI : u ∈ I <;> simp only [φ, huI, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;>
      (field_simp; ring)
  simp_rw [hpt]
  have hcos : Integrable (fun u => φ u * cos (2 * π * R * u)) :=
    hφ.abs.mono' (hφm.mul (by fun_prop : Continuous fun u : ℝ => cos (2 * π * R * u)).aestronglyMeasurable)
      (Eventually.of_forall fun u => by simpa using mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  have hker : IntegrableOn (fun u => f t * ((1 - cos (2 * π * R * u)) / (2 * π * u))) I :=
    Measure.integrableOn_of_bounded (M := |f t| * (π * R ^ 2)) (by simp [I])
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun u ⟨h1, h2⟩ => by
        rw [norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (kernel_bound R u (abs_le.2 ⟨by linarith, by linarith⟩)) (abs_nonneg _)))
  rw [integral_add (f := fun u => 1 / (2 * π) * φ u - 1 / (2 * π) * (φ u * cos (2 * π * R * u)))
      ((hφ.const_mul _).sub (hcos.const_mul _)) (hker.integrable_indicator measurableSet_Ioc),
    integral_sub (hφ.const_mul _) (hcos.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    odd_zero, add_zero]

end OMA.S_mo_293239

theorem OMA.solution : type_of% @OMA.S_mo_293239.main := by
  intro f ⟨M, hM⟩ hf ⟨S, hS, hsm⟩
  have hc : S.Countable := (countable_iUnion fun n : ℕ => (hS (-(n : ℝ)) n).countable).mono fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨n, hx, by rw [mem_Icc, ← abs_le]; exact hn⟩
  filter_upwards [hc.ae_notMem volume] with t ht
  have hnhds : Sᶜ ∈ 𝓝 t := by
    filter_upwards [(hS (t - 1) (t + 1)).isClosed.isOpen_compl.mem_nhds (fun h => ht h.1),
      Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)] with y hy1 hy2 hyS
    exact hy1 ⟨hyS, Ioo_subset_Icc_self hy2⟩
  exact OMA.S_mo_293239.key f M hM hf t ((hsm.contDiffAt hnhds).differentiableAt (by simp))

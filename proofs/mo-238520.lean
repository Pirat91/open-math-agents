import OMAStatements.S_mo_238520

-- Problem: The Yamabe problem and $\phi^4$ scalar field theory?
-- Upstream: formal-conjectures statements/mo-238520.lean:0 (declaration OMA.S_mo_238520.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hφ
  have hv : ∀ u v : ℝ, deriv (fun v' => OMA.S_mo_238520.L R k u v') v = 6 * v := by
    intro u v
    have h : HasDerivAt (fun v' => OMA.S_mo_238520.L R k u v') (3 * (2 * v ^ (2 - 1)) + 0 - 0) v := by
      unfold OMA.S_mo_238520.L
      exact (((hasDerivAt_pow 2 v).const_mul 3).add (hasDerivAt_const v _)).sub (hasDerivAt_const v _)
    rw [h.deriv]
    ring
  have hu : ∀ u v : ℝ, deriv (fun u' => OMA.S_mo_238520.L R k u' v) u = R * u - k * u ^ 3 := by
    intro u v
    have h : HasDerivAt (fun u' => OMA.S_mo_238520.L R k u' v)
        (0 + (R / 2) * (2 * u ^ (2 - 1)) - (k / 4) * (4 * u ^ (4 - 1))) u := by
      unfold OMA.S_mo_238520.L
      exact ((hasDerivAt_const u _).add ((hasDerivAt_pow 2 u).const_mul (R / 2))).sub
        ((hasDerivAt_pow 4 u).const_mul (k / 4))
    rw [h.deriv]
    ring
  simp_rw [hv, hu]
  rw [deriv_const_mul 6 hφ]
  ring


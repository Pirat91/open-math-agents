import OMAStatements.S_mo_401288

-- Problem: Lie algebra action from the action of $\mathfrak{sl}_2$-triple operators
-- Upstream: formal-conjectures statements/mo-401288.lean:0 (declaration OMA.S_mo_401288.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  · intro A hA
    have htr : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hA
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H]
    exact eq_neg_of_add_eq_zero_right htr


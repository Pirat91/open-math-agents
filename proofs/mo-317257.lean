import OMAStatements.S_mo_317257

-- Problem: The $\frak{sl}_2$-representation on a symplectic manifold
-- Upstream: formal-conjectures statements/mo-317257.lean:0 (declaration OMA.S_mo_317257.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply,
      Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_317257.L, OMA.S_mo_317257.Λ, OMA.S_mo_317257.H] <;> norm_num


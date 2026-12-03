import OMAStatements.S_mo_259119

open OMA.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; ext n; congr 1; ext m; congr 1
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · congr 1; ext n; congr 1; ext m; congr 1
    rw [mul_neg, Real.cos_neg]
  · congr 1; ext n; congr 1; ext m; congr 2
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  · congr 1; ext n; congr 1; ext m; congr 2
    rw [mul_neg, Real.cos_neg]

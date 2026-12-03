import OMAStatements.S_mo_235975

open OMA.S_mo_235975

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  constructor
  · constructor
    · rintro ⟨ha, hb, hab⟩
      refine ⟨ha, div_ne_zero hb ha, ?_⟩
      intro h
      exact hab (by rw [div_eq_one_iff_eq ha] at h; exact h.symm)
    · rintro ⟨ha, hba, hba1⟩
      refine ⟨ha, ?_, ?_⟩
      · intro hb
        exact hba (by simp [hb])
      · intro hab
        exact hba1 (by rw [← hab, div_self ha])
  · intro ha
    exact mul_div_cancel₀ b ha

import OMAStatements.S_mo_335201

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h₀ h₁ hs hid a b
  have h := hid (d₀ a) b
  rw [h₀ a, hs, hs, h₀ a, h₀ b, h₁ b] at h
  have h2 : ba a b + ba a b = 0 + ba a b := by
    rw [zero_add]
    exact h.symm
  exact add_right_cancel h2

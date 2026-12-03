import OMAStatements.S_mo_184898

-- Problem: Monte Carlo variant of Hilbert's Tenth Problem
-- Upstream: formal-conjectures statements/mo-184898.lean:0 (declaration OMA.S_mo_184898.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by ring⟩


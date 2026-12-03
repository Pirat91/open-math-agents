import OMAStatements.S_mo_194567

-- Problem: Induced subgraphs of small strongly regular graphs
-- Upstream: formal-conjectures statements/mo-194567.lean:0 (declaration OMA.S_mo_194567.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ hG v
  refine ⟨?_, ?_⟩
  · rw [G.card_neighborSet_eq_degree, hG.regular v]
  · intro w
    have hdeg := hG.of_adj v w.val w.prop
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    have hbij : Fintype.card ((G.induce (G.neighborSet v)).neighborSet w) =
        Fintype.card (G.commonNeighbors v w.val) := by
      refine Fintype.card_congr ?_
      refine
        { toFun := fun u => ⟨u.val.val, u.val.prop, u.prop⟩
          invFun := fun u => ⟨⟨u.val, u.prop.1⟩, u.prop.2⟩
          left_inv := fun u => rfl
          right_inv := fun u => rfl }
    rw [hbij, hdeg]


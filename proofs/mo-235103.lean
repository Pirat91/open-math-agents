import OMAStatements.S_mo_235103
import Mathlib

open OMA.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hcont hfa
  constructor
  · intro hne t ht
    by_contra hle
    push_neg at hle
    have hcont' : ContinuousOn f (Set.Icc a t) :=
      hcont.mono (Set.Icc_subset_Icc_right ht.2)
    have h0 : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hle, hfa.le⟩
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 hcont' h0
    exact hne c ⟨hc.1, hc.2.trans ht.2⟩ hfc
  · intro hpos t ht
    exact ne_of_gt (hpos t ht)

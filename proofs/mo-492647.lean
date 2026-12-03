import OMAStatements.S_mo_492647

namespace OMA.P_mo_492647

open OMA.S_mo_492647 Finset

variable {m : ℕ}

def O (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := univ.filter (fun u => u < σ u)

lemma card_O_two {σ : Equiv.Perm (Fin m)} (h : IsPerfectMatching σ) : 2 * (O σ).card = m := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun u => u < σ u)
  have h2 : (univ.filter (fun u => ¬ u < σ u)).card = (O σ).card :=
    card_nbij' σ σ
      (fun a ha => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, O] at ha ⊢
        rw [(h a).1]; exact lt_of_le_of_ne (not_lt.mp ha) (h a).2)
      (fun a ha => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, O] at ha ⊢
        rw [(h a).1]; exact not_lt.mpr ha.le)
      (fun a _ => (h a).1) (fun a _ => (h a).1)
  simp only [card_univ, Fintype.card_fin] at h1
  change (O σ).card + _ = _ at h1; omega

def c (σ : Equiv.Perm (Fin m)) (k : ℕ) : ℕ := ((O σ).filter (·.val < k)).card

lemma prefix_le (τ : Equiv.Perm (Fin m)) (hτ : IsPerfectMatching τ) (S : Finset (Fin m))
    (hS : ∀ u, ¬ (u ∈ S ∧ τ u ∈ S)) (k : ℕ) :
    (S.filter (·.val < k)).card ≤ c τ k := by
  classical
  refine card_le_card_of_injOn (fun u => if u < τ u then u else τ u) ?_ ?_
  · intro u hu
    simp only [coe_filter, Set.mem_ofPred_eq, O, mem_filter, mem_univ, true_and] at hu ⊢
    split_ifs with h1
    · exact ⟨h1, hu.2⟩
    · have hlt : τ u < u := lt_of_le_of_ne (not_lt.mp h1) (hτ u).2
      exact ⟨by rwa [(hτ u).1], lt_trans hlt hu.2⟩
  · intro u hu v hv huv
    simp only [coe_filter, Set.mem_ofPred_eq] at hu hv; dsimp at huv
    split_ifs at huv with h1 h2 h2
    · exact huv
    · exact absurd ⟨hu.1, by rw [huv, (hτ v).1]; exact hv.1⟩ (hS u)
    · exact absurd ⟨hv.1, by rw [← huv, (hτ u).1]; exact hu.1⟩ (hS v)
    · exact τ.injective huv

lemma filter_succ (A : Finset (Fin m)) (u : Fin m) :
    (A.filter (·.val < u.val + 1)).card = (A.filter (·.val < u.val)).card + if u ∈ A then 1 else 0 := by
  classical
  have h : A.filter (·.val < u.val + 1) = A.filter (·.val < u.val) ∪ (if u ∈ A then {u} else ∅) := by
    ext x; by_cases hxu : x = u
    · subst hxu; split_ifs <;> simp_all
    · have : x.val ≠ u.val := Fin.val_ne_of_ne hxu
      split_ifs <;> simp [hxu] <;> omega
  rw [h, card_union_of_disjoint (by split_ifs <;> simp)]
  split_ifs <;> simp

def Φ (σ : Equiv.Perm (Fin m)) : ℕ := ∑ k ∈ range (m + 1), c σ k

lemma O_eq_of_c_eq {σ τ : Equiv.Perm (Fin m)} (h : ∀ k ∈ range (m + 1), c σ k = c τ k) :
    O σ = O τ := by
  ext u
  have h1 := h u.val (mem_range.mpr (by omega))
  have h2 := h (u.val + 1) (mem_range.mpr (by omega))
  unfold c at h1 h2
  rw [filter_succ, filter_succ, h1] at h2
  by_contra hne; split_ifs at h2 <;> simp_all

lemma key (σ τ : Equiv.Perm (Fin m)) (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hσn : IsNoncrossing σ) (hτn : IsNoncrossing τ) (hO : ∀ x, x < σ x ↔ x < τ x)
    (a : Fin m) (ha : a < σ a) (hlt : σ a < τ a)
    (hmin : ∀ x, a < x → x < σ a → x < σ x → σ x < σ a → σ x = τ x) : False := by
  have s1 : ∀ x, a < x → x < σ a → a < σ x ∧ σ x < σ a := fun x hax hxb => by
    have h1 : a < σ x := by
      rcases lt_trichotomy (σ x) a with h | h | h
      · exact (hσn (σ x) a h (by rwa [(hσ x).1]) (by rwa [(hσ x).1])).elim
      · exact absurd (by rw [← h, (hσ x).1]) (ne_of_lt hxb)
      · exact h
    refine ⟨h1, ?_⟩
    rcases lt_trichotomy (σ x) (σ a) with h | h | h
    · exact h
    · exact absurd (by rw [← (hσ x).1, h, (hσ a).1]) (ne_of_gt hax)
    · exact (hσn a x hax hxb h).elim
  have s2 : ∀ x, a < x → x < σ a → τ x = σ x := fun x hax hxb => by
    have ⟨h1, h2⟩ := s1 x hax hxb
    rcases lt_or_gt_of_ne (hσ x).2 with h | h
    · have e := hmin (σ x) h1 h2 (by rwa [(hσ x).1]) (by rwa [(hσ x).1])
      rw [(hσ x).1] at e; exact (congrArg τ e).trans (hτ (σ x)).1
    · exact (hmin x hax hxb h h2).symm
  have hτb : τ (σ a) < σ a :=
    lt_of_le_of_ne (not_lt.mp (by rw [← hO, (hσ a).1]; exact not_lt.mpr ha.le)) (hτ _).2
  have hne : τ (σ a) ≠ a := fun h => absurd ((congrArg τ h.symm).trans (hτ _).1) (ne_of_gt hlt)
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact hτn _ a h1 (by rwa [(hτ _).1]) (by rwa [(hτ _).1])
  · have e := s2 _ h1 hτb; rw [(hτ _).1] at e
    have := (s1 _ h1 hτb).2; rw [← e] at this; exact lt_irrefl _ this

lemma eq_of_O_eq {σ τ : Equiv.Perm (Fin m)} (hσ : IsPerfectMatching σ) (hτ : IsPerfectMatching τ)
    (hσn : IsNoncrossing σ) (hτn : IsNoncrossing τ) (hO : O σ = O τ) : σ = τ := by
  classical
  have hO' : ∀ x, x < σ x ↔ x < τ x := fun x => by simpa [O] using congrArg (x ∈ ·) hO
  by_contra hne
  have hD : (univ.filter (fun a => a < σ a ∧ σ a ≠ τ a)).Nonempty := by
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ τ x := by by_contra h; push Not at h; exact hne (Equiv.ext h)
    rcases lt_or_gt_of_ne (hσ x).2 with h1 | h1
    · refine ⟨σ x, ?_⟩
      simp only [mem_filter, mem_univ, true_and, (hσ x).1]
      exact ⟨h1, fun h => hx ((congrArg τ h).trans (hτ (σ x)).1).symm⟩
    · exact ⟨x, by simp [h1, hx]⟩
  obtain ⟨a, haD, hamin⟩ := exists_min_image _ (fun a => min (σ a).val (τ a).val - a.val) hD
  simp only [mem_filter, mem_univ, true_and] at haD hamin
  rcases lt_or_gt_of_ne haD.2 with hlt | hlt
  · exact key σ τ hσ hτ hσn hτn hO' a haD.1 hlt fun x hax _ hxo hσx => by
      by_contra hx; have := hamin x ⟨hxo, hx⟩; have : (σ x).val < (σ a).val := hσx
      have : (σ a).val < (τ a).val := hlt; have : a.val < x.val := hax; omega
  · exact key τ σ hτ hσ hτn hσn (fun x => (hO' x).symm) a ((hO' a).mp haD.1) hlt fun x hax _ hxo hσx => by
      by_contra hx; have := hamin x ⟨(hO' x).mpr hxo, Ne.symm hx⟩; have : (τ x).val < (τ a).val := hσx
      have : (τ a).val < (σ a).val := hlt; have : a.val < x.val := hax; omega

lemma build (T : Finset (Equiv.Perm (Fin m))) :
    ∃ L : List (Equiv.Perm (Fin m) × Finset (Fin m)),
      (∀ σ, σ ∈ L.map Prod.fst ↔ σ ∈ T) ∧ (∀ p ∈ L, p.2 = O p.1) ∧
      L.Pairwise (fun p q => Φ q.1 ≤ Φ p.1 ∧ p.1 ≠ q.1) := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨[], by simp⟩
    · obtain ⟨σ, hσT, hσmax⟩ := exists_max_image T Φ hT
      obtain ⟨L, hL1, hL2, hL3⟩ := ih (T.erase σ) (erase_ssubset hσT)
      refine ⟨(σ, O σ) :: L, fun τ => by simp [hL1]; grind,
        fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exacts [rfl, hL2 p hp],
        List.Pairwise.cons (fun q hq => ?_) hL3⟩
      have hq' := (hL1 q.1).mp (List.mem_map_of_mem hq)
      rw [mem_erase] at hq'
      exact ⟨hσmax q.1 hq'.2, Ne.symm hq'.1⟩

theorem solution_main : ∀ n : ℕ, ∃ L : List (Equiv.Perm (Fin (2 * n)) × Finset (Fin (2 * n))),
    (L.map Prod.fst).Nodup ∧
    (∀ σ : Equiv.Perm (Fin (2 * n)),
      σ ∈ L.map Prod.fst ↔ IsPerfectMatching σ ∧ IsNoncrossing σ) ∧
    (∀ p ∈ L, p.2.card = n ∧ ∀ u, ¬ (u ∈ p.2 ∧ p.1 u ∈ p.2)) ∧
    L.Pairwise (fun p q => ∃ u ∈ p.2, q.1 u ∈ p.2) := by
  classical
  intro n
  obtain ⟨L, hL1, hL2, hL3⟩ := build (m := 2 * n)
    (univ.filter (fun σ => IsPerfectMatching σ ∧ IsNoncrossing σ))
  have hmem : ∀ p ∈ L, IsPerfectMatching p.1 ∧ IsNoncrossing p.1 := fun p hp => by
    simpa using (hL1 p.1).mp (List.mem_map_of_mem hp)
  refine ⟨L, by rw [List.Nodup, List.pairwise_map]; exact hL3.imp (·.2),
    fun σ => by simp [hL1], fun p hp => ?_, hL3.imp_of_mem fun {p q} hp hq hpq => ?_⟩
  · rw [hL2 p hp]
    have h := (hmem p hp).1
    exact ⟨by have := card_O_two h; omega, fun u ⟨h1, h2⟩ => by
      simp [O, (h u).1] at h1 h2; exact lt_asymm h1 h2⟩
  · rw [hL2 p hp]
    by_contra hcon; push Not at hcon
    have hle : ∀ k ∈ range (2 * n + 1), c p.1 k ≤ c q.1 k := fun k _ =>
      prefix_le q.1 (hmem q hq).1 (O p.1) (fun u ⟨h1, h2⟩ => hcon u h1 h2) k
    have hall := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) hpq.1)
    exact hpq.2 (eq_of_O_eq (hmem p hp).1 (hmem q hq).1 (hmem p hp).2 (hmem q hq).2 (O_eq_of_c_eq hall))

end OMA.P_mo_492647

theorem OMA.solution : type_of% @OMA.S_mo_492647.main := OMA.P_mo_492647.solution_main

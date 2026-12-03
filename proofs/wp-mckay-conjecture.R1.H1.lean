import OMAReductions.R_wp_mckay_conjecture_R1

-- Step wp-mckay-conjecture.R1.H1: hypothesis H1 of reduction wp-mckay-conjecture.R1
-- Credit: @Pirat91

open CategoryTheory OMA.S_wp_mckay_conjecture

private lemma simple_of_equiv {C D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D]
    (E : C ≌ D) (X : C) [Simple X] : Simple (E.functor.obj X) := by
  constructor
  intro Y f hf
  have : Mono (E.inverse.map f) := inferInstance
  have : Simple (E.inverse.obj (E.functor.obj X)) :=
    Simple.of_iso (show E.inverse.obj (E.functor.obj X) ≅ X from (E.unitIso.app X).symm)
  constructor
  · intro hf_iso hf_zero
    have h0 : E.inverse.map f = 0 := by rw [hf_zero, Functor.map_zero]
    have : IsIso (E.inverse.map f) := inferInstance
    exact ((Simple.mono_isIso_iff_nonzero (E.inverse.map f)).mp this) h0
  · intro hf_ne
    have hne : E.inverse.map f ≠ 0 := by
      intro hzero
      have h2 : E.functor.map (E.inverse.map f) = 0 := by rw [hzero, Functor.map_zero]
      have h3 := E.counitIso.hom.naturality f
      dsimp at h3
      rw [h2, Limits.zero_comp] at h3
      exact hf_ne ((cancel_epi (E.counitIso.hom.app Y)).mp (by simpa using h3.symm))
    have : IsIso (E.inverse.map f) := (Simple.mono_isIso_iff_nonzero (E.inverse.map f)).mpr hne
    exact isIso_of_reflects_iso f E.inverse

private lemma p'Count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  apply Set.ncard_congr (fun χ _ => χ ∘ e.symm)
  · rintro χ ⟨V, hV, rfl, hdeg⟩
    let E : FDRep ℂ G ≌ FDRep ℂ H :=
      Action.resEquiv (FGModuleCat ℂ) e.symm
    refine ⟨E.functor.obj V, simple_of_equiv E V, ?_, ?_⟩
    · funext h
      rfl
    · exact hdeg
  · intro χ₁ χ₂ _ _ h
    funext g
    have hg := congr_fun h (e g)
    simpa using hg
  · rintro χ ⟨W, hW, rfl, hdeg⟩
    let E : FDRep ℂ H ≌ FDRep ℂ G :=
      Action.resEquiv (FGModuleCat ℂ) e
    refine ⟨(E.functor.obj W).character, ⟨E.functor.obj W, simple_of_equiv E W, rfl, hdeg⟩, ?_⟩
    funext h
    change W.character (e (e.symm h)) = W.character h
    simp

private def normalizerEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≃* Subgroup.normalizer ((S.map e.toMonoidHom) : Set H) where
  toFun x := ⟨e x.1, by
    intro h
    have hx := x.2 (e.symm h)
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : e.symm (e s) ∈ (S : Set G) := by simpa using hs
      have h' := hx.mp this
      exact ⟨x.1 * s * x.1⁻¹, by simpa using h', by simp [map_mul, map_inv]⟩
    · rintro ⟨s, hs, hEq⟩
      have h1 : x.1 * e.symm h * x.1⁻¹ = s := by
        apply e.injective
        simpa [map_mul, map_inv] using hEq.symm
      have : x.1 * e.symm h * x.1⁻¹ ∈ (S : Set G) := by rw [h1]; exact hs
      have h' := hx.mpr this
      exact ⟨e.symm h, h', by simp⟩⟩
  invFun y := ⟨e.symm y.1, by
    intro g
    have hy := y.2 (e g)
    constructor
    · intro hg
      have h1 : e g ∈ (S.map e.toMonoidHom : Set H) := ⟨g, hg, rfl⟩
      rcases hy.mp h1 with ⟨s, hs, hEq⟩
      have h2 : e.symm y.1 * g * (e.symm y.1)⁻¹ = s := by
        apply e.injective
        simpa [map_mul, map_inv] using hEq.symm
      rw [h2]
      exact hs
    · intro hg
      have h1 : y.1 * e g * y.1⁻¹ ∈ (S.map e.toMonoidHom : Set H) :=
        ⟨e.symm y.1 * g * (e.symm y.1)⁻¹, hg, by simp [map_mul, map_inv]⟩
      rcases hy.mpr h1 with ⟨s, hs, hEq⟩
      have : s = g := e.injective hEq
      rwa [← this]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  intro hH G _ _ p _ P
  by_cases hnorm : (P : Subgroup G).Normal
  · have htop : Subgroup.normalizer (P : Set G) = ⊤ :=
      Subgroup.normalizer_eq_top_iff.mpr hnorm
    rw [htop]
    exact p'Count_congr Subgroup.topEquiv.symm p
  · have : Fintype G := Fintype.ofFinite G
    have hp : p ∣ Nat.card G := by
      by_contra hndiv
      have hcardP : Nat.card P = 1 := by
        obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using hk
        · exfalso
          have hdiv : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (P : Subgroup G)
          rw [hk] at hdiv
          exact hndiv ((dvd_pow_self p hk0).trans hdiv)
      have hbot : (P : Subgroup G) = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcardP).1
        exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1)
      apply hnorm
      rw [hbot]
      infer_instance
    have hcard3 : 3 ≤ Fintype.card G := by
      by_contra hlt
      have hle : Nat.card G ≤ 2 := by
        rw [Nat.card_eq_fintype_card]
        omega
      have hdiv : Nat.card P ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (P : Subgroup G)
      have hpos : 0 < Nat.card P := Nat.card_pos
      have hcases : Nat.card P = 1 ∨ Nat.card P = Nat.card G := by
        have hleP : Nat.card P ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdiv
        omega
      rcases hcases with h1 | htop
      · have hbot : (P : Subgroup G) = ⊥ := by
          rw [Subgroup.eq_bot_iff_forall]
          intro x hx
          have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp h1).1
          exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1)
        apply hnorm
        rw [hbot]
        infer_instance
      · have htop' : (P : Subgroup G) = ⊤ := Subgroup.eq_top_of_card_eq (P : Subgroup G) htop
        apply hnorm
        rw [htop']
        infer_instance
    let n : ℕ := Fintype.card G
    let efin : G ≃ Fin n := Fintype.equivFin G
    let φ : G →* Equiv.Perm (Fin n) :=
      { toFun := fun g => efin.permCongr (MulAction.toPermHom G G g)
        map_one' := by ext x; simp
        map_mul' := fun a b => by
          ext x
          simp [Equiv.permCongr_apply, mul_assoc] }
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have h1 : MulAction.toPermHom G G a = MulAction.toPermHom G G b :=
        efin.permCongr.injective hab
      have h2 := Equiv.congr_fun h1 1
      simpa using h2
    let H : Subgroup (Equiv.Perm (Fin n)) := φ.range
    let e : G ≃* H := MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφ_inj (congr_arg Subtype.val h), φ.rangeRestrict_surjective⟩
    let P' : Sylow p H :=
      { toSubgroup := (P : Subgroup G).map e.toMonoidHom
        isPGroup' := P.isPGroup'.map e.toMonoidHom
        is_maximal' := by
          intro Q hQ hle
          refine le_antisymm ?_ hle
          intro h hmem
          have hle' : (P : Subgroup G) ≤ Q.map e.symm.toMonoidHom := by
            intro g hg
            exact ⟨e g, hle ⟨g, hg, rfl⟩, e.symm_apply_apply g⟩
          have hmax := P.is_maximal' (hQ.map e.symm.toMonoidHom) hle'
          have hmem' : e.symm h ∈ (P : Subgroup G) := hmax ▸ ⟨h, hmem, rfl⟩
          exact ⟨e.symm h, hmem', e.apply_symm_apply h⟩ }
    have hcardH : Nat.card H = Nat.card G := Nat.card_congr e.toEquiv.symm
    have hpH : p ∣ Nat.card H := by rwa [hcardH]
    have hnormH : ¬ (P' : Subgroup H).Normal := by
      intro hN
      apply hnorm
      constructor
      intro x hx g
      have h1 : e g * e x * (e g)⁻¹ ∈ (P' : Subgroup H) := hN.conj_mem (e x) ⟨x, hx, rfl⟩ (e g)
      rcases h1 with ⟨y, hy, hyEq⟩
      have : y = g * x * g⁻¹ := by
        apply e.injective
        simpa [map_mul, map_inv] using hyEq
      rwa [← this]
    have hstep := hH n H p P' hcard3 hpH hnormH
    rw [p'Count_congr e p, hstep]
    exact p'Count_congr (normalizerEquiv e (P : Subgroup G)).symm p

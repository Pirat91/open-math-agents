import OMAStatements.S_mo_419983
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

-- Problem: Does stable embeddedness improve two-cardinal behavior?
-- Upstream: formal-conjectures statements/mo-419983.lean:0 (declaration OMA.S_mo_419983.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)
-- Refutation: The Fraisse limit theory T of triangle-free Q-edge-colored complete graphs on P
-- satisfies BoundedOver T P Q (with bound 2^(κ * κ)), Infinite Q and StablyEmbedded Q in every
-- model (via finite atomic diagram invariance / quantifier elimination), yet admits a model
-- with |Q| = ℵ₀ < ℵ₁ ≤ |P|.

namespace OMA.Disproof_mo_419983

open FirstOrder
open scoped FirstOrder
open OMA.S_mo_419983

universe u

/-! ### 1. Language and Theory -/

def L : Language.{u, u} where
  Functions
    | 2 => PUnit.{u + 1}
    | _ => PEmpty.{u + 1}
  Relations
    | 1 => ULift.{u} Bool
    | _ => PEmpty.{u + 1}

def P_rel : L.{u}.Relations 1 := ULift.up true
def Q_rel : L.{u}.Relations 1 := ULift.up false
def c_fun : L.{u}.Functions 2 := PUnit.unit

section StructureHelpers

variable {M : Type u} [L.{u}.Structure M]

def isP (x : M) : Prop := Language.Structure.RelMap P_rel.{u} (fun _ => x)
def isQ (x : M) : Prop := Language.Structure.RelMap Q_rel.{u} (fun _ => x)
def col (x y : M) : M := Language.Structure.funMap c_fun.{u} ![x, y]

lemma mem_extension_P (x : M) : x ∈ extension (L := L.{u}) (M := M) P_rel.{u} ↔ isP x := Iff.rfl
lemma mem_extension_Q (x : M) : x ∈ extension (L := L.{u}) (M := M) Q_rel.{u} ↔ isQ x := Iff.rfl

end StructureHelpers

def fP {α : Type*} {l : ℕ} (t : L.Term (α ⊕ Fin l)) : L.BoundedFormula α l :=
  P_rel.boundedFormula ![t]

def fQ {α : Type*} {l : ℕ} (t : L.Term (α ⊕ Fin l)) : L.BoundedFormula α l :=
  Q_rel.boundedFormula ![t]

def tC {α : Type*} (t₁ t₂ : L.Term α) : L.Term α :=
  Language.Term.func c_fun ![t₁, t₂]

def bvar {α : Type*} {l : ℕ} (i : Fin l) : L.Term (α ⊕ Fin l) :=
  Language.Term.var (Sum.inr i)

def forAlls : ∀ {n : ℕ}, L.BoundedFormula Empty n → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => forAlls φ.all

def bigAnd {α : Type*} {l : ℕ} : ∀ {k : ℕ}, (Fin k → L.BoundedFormula α l) → L.BoundedFormula α l
  | 0, _ => ⊤
  | _ + 1, fs => fs 0 ⊓ bigAnd (fun i => fs i.succ)

def bigAndFinProd {α : Type*} {l k : ℕ}
    (fs : Fin k → Fin k → L.BoundedFormula α l) : L.BoundedFormula α l :=
  bigAnd (fun i : Fin k => bigAnd (fun j : Fin k => fs i j))

section FormulaHelpers

variable {M : Type u} [L.Structure M]

private lemma fun_fin1_eq {α : Type*} (f g : Fin 1 → α) (h : f 0 = g 0) : f = g := by
  funext ⟨i, hi⟩
  have : i = 0 := by omega
  subst this
  exact h

private lemma fun_fin2_eq {α : Type*} (f g : Fin 2 → α) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1

@[simp] lemma realize_fP {α : Type*} {l : ℕ} (t : L.Term (α ⊕ Fin l)) (v : α → M) (xs : Fin l → M) :
    (fP t).Realize v xs ↔ isP (t.realize (Sum.elim v xs)) := by
  simp only [fP, isP, Language.BoundedFormula.realize_rel]
  have h : (fun i : Fin 1 => (![t] i).realize (Sum.elim v xs)) = (fun _ => t.realize (Sum.elim v xs)) :=
    fun_fin1_eq _ _ rfl
  rw [h]

@[simp] lemma realize_fQ {α : Type*} {l : ℕ} (t : L.Term (α ⊕ Fin l)) (v : α → M) (xs : Fin l → M) :
    (fQ t).Realize v xs ↔ isQ (t.realize (Sum.elim v xs)) := by
  simp only [fQ, isQ, Language.BoundedFormula.realize_rel]
  have h : (fun i : Fin 1 => (![t] i).realize (Sum.elim v xs)) = (fun _ => t.realize (Sum.elim v xs)) :=
    fun_fin1_eq _ _ rfl
  rw [h]

@[simp] lemma realize_tC {α : Type*} (t₁ t₂ : L.Term α) (v : α → M) :
    (tC t₁ t₂).realize v = col (t₁.realize v) (t₂.realize v) := by
  simp only [tC, col, Language.Term.realize_func]
  congr 1
  exact fun_fin2_eq _ _ rfl rfl

@[simp] lemma realize_bvar {α : Type*} {l : ℕ} (i : Fin l) (v : α → M) (xs : Fin l → M) :
    (bvar i).realize (Sum.elim v xs) = xs i := rfl

end FormulaHelpers

lemma realize_forAlls (M : Type u) [L.Structure M] : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
    (M ⊨ forAlls φ) ↔ ∀ xs : Fin n → M, φ.Realize Empty.elim xs
  | 0, φ => by
    change φ.Realize (M := M) default default ↔ _
    have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
    have hfin : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
    rw [hdef, hfin]
    constructor
    · intro h xs
      have hxs : xs = Fin.elim0 := Subsingleton.elim _ _
      rwa [hxs]
    · intro h
      exact h Fin.elim0
  | n + 1, φ => by
    rw [forAlls, realize_forAlls M (n := n) φ.all]
    constructor
    · intro h xs
      have h' := h (Fin.init xs)
      rw [Language.BoundedFormula.realize_all] at h'
      simpa [Fin.snoc_init_self] using h' (xs (Fin.last n))
    · intro h xs
      rw [Language.BoundedFormula.realize_all]
      intro a
      exact h (Fin.snoc xs a)

section FormulaHelpers2

variable {M : Type u} [L.Structure M]

lemma realize_bigAnd {α : Type*} {l : ℕ} :
    ∀ {k : ℕ} (fs : Fin k → L.BoundedFormula α l) (v : α → M) (xs : Fin l → M),
      (bigAnd fs).Realize v xs ↔ ∀ i, (fs i).Realize v xs
  | 0, _, _, _ => by simp [bigAnd]
  | k + 1, fs, v, xs => by
    simp only [bigAnd, Language.BoundedFormula.realize_inf, realize_bigAnd]
    constructor
    · rintro ⟨h0, hsucc⟩ i
      exact Fin.cases h0 hsucc i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

lemma realize_bigAndFinProd {α : Type*} {l k : ℕ}
    (fs : Fin k → Fin k → L.BoundedFormula α l) (v : α → M) (xs : Fin l → M) :
    (bigAndFinProd fs).Realize v xs ↔ ∀ i j, (fs i j).Realize v xs := by
  simp [bigAndFinProd, realize_bigAnd]

end FormulaHelpers2

def axPartition : L.Sentence :=
  forAlls (n := 1)
    ((fP (bvar 0) ⊔ fQ (bvar 0)) ⊓ ∼(fP (bvar 0) ⊓ fQ (bvar 0)))

def axColor : L.Sentence :=
  forAlls (n := 2)
    ((fP (bvar 0) ⊓ fP (bvar 1) ⊓ ∼(bvar 0 =' bvar 1)) ⟹
      (fQ (tC (bvar 0) (bvar 1)) ⊓ (tC (bvar 0) (bvar 1) =' tC (bvar 1) (bvar 0))))

def axDefault : L.Sentence :=
  forAlls (n := 2)
    ((∼(fP (bvar 0) ⊓ fP (bvar 1) ⊓ ∼(bvar 0 =' bvar 1))) ⟹
      (tC (bvar 0) (bvar 1) =' bvar 0))

def axTriFree : L.Sentence :=
  forAlls (n := 3)
    ((fP (bvar 0) ⊓ fP (bvar 1) ⊓ fP (bvar 2) ⊓
      ∼(bvar 0 =' bvar 1) ⊓ ∼(bvar 1 =' bvar 2) ⊓ ∼(bvar 0 =' bvar 2)) ⟹
      ∼((tC (bvar 0) (bvar 1) =' tC (bvar 1) (bvar 2)) ⊓
        (tC (bvar 1) (bvar 2) =' tC (bvar 0) (bvar 2))))

def axQInf (n : ℕ) : L.Sentence :=
  forAlls (n := n)
    (∃' (fQ (bvar (Fin.last n)) ⊓
      bigAnd (fun i : Fin n => ∼(bvar (Fin.last n) =' bvar (Fin.castSucc i)))))

def axExt (k : ℕ) : L.Sentence :=
  forAlls (n := k + k)
    ((bigAnd (fun i : Fin k => fP (bvar (Fin.castAdd k i))) ⊓
      bigAndFinProd (fun i j : Fin k =>
        if i = j then ⊤ else ∼(bvar (Fin.castAdd k i) =' bvar (Fin.castAdd k j))) ⊓
      bigAnd (fun i : Fin k => fQ (bvar (Fin.natAdd k i))) ⊓
      bigAndFinProd (fun i j : Fin k =>
        if i = j then ⊤
        else ∼((bvar (Fin.natAdd k i) =' bvar (Fin.natAdd k j)) ⊓
          (tC (bvar (Fin.castAdd k i)) (bvar (Fin.castAdd k j)) =' bvar (Fin.natAdd k i))))) ⟹
      ∃' (fP (bvar (Fin.last (k + k))) ⊓
        bigAnd (fun i : Fin k => ∼(bvar (Fin.last (k + k)) =' bvar (Fin.castSucc (Fin.castAdd k i)))) ⊓
        bigAnd (fun i : Fin k =>
          tC (bvar (Fin.last (k + k))) (bvar (Fin.castSucc (Fin.castAdd k i))) ='
            bvar (Fin.castSucc (Fin.natAdd k i)))))

def T : L.Theory :=
  {axPartition, axColor, axDefault, axTriFree} ∪ Set.range axQInf ∪ Set.range axExt

structure IsGoodModel (M : Type u) [L.Structure M] : Prop where
  partition : ∀ x : M, (isP x ∨ isQ x) ∧ ¬(isP x ∧ isQ x)
  color : ∀ x y : M, isP x → isP y → x ≠ y → isQ (col x y) ∧ col x y = col y x
  default : ∀ x y : M, ¬(isP x ∧ isP y ∧ x ≠ y) → col x y = x
  triFree : ∀ x y z : M, isP x → isP y → isP z → x ≠ y → y ≠ z → x ≠ z →
    ¬(col x y = col y z ∧ col y z = col x z)
  qInf : ∀ (n : ℕ) (qs : Fin n → M), ∃ x : M, isQ x ∧ ∀ i, x ≠ qs i
  ext : ∀ (k : ℕ) (a q : Fin k → M),
    (∀ i, isP (a i)) → (∀ i j, i ≠ j → a i ≠ a j) → (∀ i, isQ (q i)) →
    (∀ i j, i ≠ j → ¬(q i = q j ∧ col (a i) (a j) = q i)) →
    ∃ b : M, isP b ∧ (∀ i, b ≠ a i) ∧ (∀ i, col b (a i) = q i)

lemma model_T_iff (M : Type u) [L.Structure M] : M ⊨ T ↔ IsGoodModel M := by
  rw [Language.Theory.model_iff]
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have h := hM axPartition (by simp [T])
      rw [axPartition, realize_forAlls] at h
      simpa using h (fun _ => x)
    · intro x y hx hy hne
      have h := hM axColor (by simp [T])
      rw [axColor, realize_forAlls] at h
      have h' := h ![x, y]
      simpa [hx, hy, hne] using h'
    · intro x y hnot
      have h := hM axDefault (by simp [T])
      rw [axDefault, realize_forAlls] at h
      have h' := h ![x, y]
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_fP, Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_bdEqual,
        realize_tC, realize_bvar, Matrix.cons_val_zero, Matrix.cons_val_one] at h'
      exact h' (by tauto)
    · intro x y z hx hy hz hxy hyz hxz
      have h := hM axTriFree (by simp [T])
      rw [axTriFree, realize_forAlls] at h
      have h' := h ![x, y, z]
      simpa [hx, hy, hz, hxy, hyz, hxz] using h'
    · intro n qs
      have h := hM (axQInf n) (by simp [T])
      rw [axQInf, realize_forAlls] at h
      have h' := h qs
      simp only [Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
        realize_fQ, realize_bigAnd, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_bvar, Fin.snoc_last,
        Fin.snoc_castSucc] at h'
      exact h'
    · intro k a q ha hinj hq htri
      have h := hM (axExt k) (by simp [T])
      rw [axExt, realize_forAlls] at h
      let v : Fin (k + k) → M := Fin.append a q
      have hv_left : ∀ i : Fin k, v (Fin.castAdd k i) = a i := fun i => Fin.append_left a q i
      have hv_right : ∀ i : Fin k, v (Fin.natAdd k i) = q i := fun i => Fin.append_right a q i
      have h' := h v
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_bigAnd, realize_bigAndFinProd, realize_fP, realize_fQ,
        Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar,
        Fin.snoc_last, Fin.snoc_castSucc, hv_left, hv_right] at h'
      have hpre :
          (((∀ i : Fin k, isP (a i)) ∧
            ∀ i j : Fin k, (if i = j then ⊤ else ∼(bvar (Fin.castAdd k i) =' bvar (Fin.castAdd k j))).Realize Empty.elim v) ∧
            (∀ i : Fin k, isQ (q i))) ∧
          ∀ i j : Fin k, (if i = j then ⊤ else ∼((bvar (Fin.natAdd k i) =' bvar (Fin.natAdd k j)) ⊓
            (tC (bvar (Fin.castAdd k i)) (bvar (Fin.castAdd k j)) =' bvar (Fin.natAdd k i)))).Realize Empty.elim v := by
        refine ⟨⟨⟨ha, ?_⟩, hq⟩, ?_⟩
        · intro i j
          by_cases hij : i = j
          · simp [hij]
          · simp [hij, hv_left, hinj i j hij]
        · intro i j
          by_cases hij : i = j
          · simp [hij]
          · rw [if_neg hij]
            simp only [Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_inf,
              Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar, hv_left, hv_right]
            exact htri i j hij
      obtain ⟨b, ⟨hbP, hbne⟩, hbcol⟩ := h' hpre
      exact ⟨b, hbP, hbne, hbcol⟩
  · intro hG φ hφ
    simp only [T, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hφ
    rcases hφ with ((rfl | rfl | rfl | rfl) | ⟨n, rfl⟩) | ⟨k, rfl⟩
    · rw [axPartition, realize_forAlls]
      intro xs
      simpa using hG.partition (xs 0)
    · rw [axColor, realize_forAlls]
      intro xs
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_fP, realize_fQ, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar]
      rintro ⟨⟨h0, h1⟩, hne⟩
      exact hG.color (xs 0) (xs 1) h0 h1 hne
    · rw [axDefault, realize_forAlls]
      intro xs
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_fP, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar]
      intro hnot
      exact hG.default (xs 0) (xs 1) (by tauto)
    · rw [axTriFree, realize_forAlls]
      intro xs
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_fP, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar]
      rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h01⟩, h12⟩, h02⟩
      exact hG.triFree (xs 0) (xs 1) (xs 2) h0 h1 h2 h01 h12 h02
    · rw [axQInf, realize_forAlls]
      intro xs
      simp only [Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_inf,
        realize_fQ, realize_bigAnd, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_bvar, Fin.snoc_last,
        Fin.snoc_castSucc]
      exact hG.qInf n xs
    · rw [axExt, realize_forAlls]
      intro xs
      simp only [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_inf,
        realize_bigAnd, realize_bigAndFinProd, realize_fP, realize_fQ,
        Language.BoundedFormula.realize_ex, Language.BoundedFormula.realize_not,
        Language.BoundedFormula.realize_bdEqual, realize_tC, realize_bvar,
        Fin.snoc_last, Fin.snoc_castSucc]
      rintro ⟨⟨⟨ha, hinj⟩, hq⟩, htri⟩
      obtain ⟨b, hbP, hbne, hbcol⟩ :=
        hG.ext k (fun i => xs (Fin.castAdd k i)) (fun i => xs (Fin.natAdd k i)) ha
          (fun i j hij => by have := hinj i j; simpa [hij] using this)
          hq
          (fun i j hij => by have := htri i j; simpa [hij] using this)
      exact ⟨b, ⟨hbP, hbne⟩, hbcol⟩

/-! ### 2. BoundedOver T P_rel Q_rel -/

section BoundedProof

variable {M : Type u} [L.Structure M]

abbrev PM (M : Type u) [L.Structure M] := extension (L := L) (M := M) P_rel
abbrev QM (M : Type u) [L.Structure M] := extension (L := L) (M := M) Q_rel

noncomputable def inChain (x : PM M) : PM M → Prop :=
  (IsWellFounded.wf (r := WellOrderingRel (α := PM M))).fix fun z ih =>
    WellOrderingRel z x ∧ ∀ u, (h : WellOrderingRel u z) → ih u h → col u.1 z.1 = col u.1 x.1

lemma inChain_iff (x z : PM M) :
    inChain x z ↔ WellOrderingRel z x ∧ ∀ u, WellOrderingRel u z → inChain x u → col u.1 z.1 = col u.1 x.1 := by
  conv_lhs => rw [inChain, WellFounded.fix_eq]
  rfl

lemma ne_val_of_wo {a b : PM M} (h : WellOrderingRel a b) : a.1 ≠ b.1 :=
  fun heq => irrefl_of WellOrderingRel b (by rwa [Subtype.ext heq] at h)

lemma inChain_col_inj (hG : IsGoodModel M) (x : PM M) {u v : PM M}
    (hu : inChain x u) (hv : inChain x v) (heq : col u.1 x.1 = col v.1 x.1) : u = v := by
  rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
  · have hux : WellOrderingRel u x := ((inChain_iff x u).mp hu).1
    have hvx : WellOrderingRel v x := ((inChain_iff x v).mp hv).1
    have huv_col : col u.1 v.1 = col u.1 x.1 := ((inChain_iff x v).mp hv).2 u huv hu
    exfalso
    exact hG.triFree u.1 v.1 x.1 u.2 v.2 x.2
      (ne_val_of_wo huv) (ne_val_of_wo hvx) (ne_val_of_wo hux)
      ⟨by rw [huv_col, heq], by rw [heq]⟩
  · rfl
  · have hux : WellOrderingRel u x := ((inChain_iff x u).mp hu).1
    have hvx : WellOrderingRel v x := ((inChain_iff x v).mp hv).1
    have hvu_col : col v.1 u.1 = col v.1 x.1 := ((inChain_iff x u).mp hu).2 v hvu hv
    exfalso
    exact hG.triFree v.1 u.1 x.1 v.2 u.2 x.2
      (ne_val_of_wo hvu) (ne_val_of_wo hux) (ne_val_of_wo hvx)
      ⟨by rw [hvu_col, heq], by rw [heq]⟩

def chainRel (x : PM M) : Set (QM M × QM M) :=
  { p | ∃ u v : PM M, inChain x u ∧ inChain x v ∧
    (u = v ∨ WellOrderingRel u v) ∧ col u.1 x.1 = p.1.1 ∧ col v.1 x.1 = p.2.1 }

lemma chainRel_antisymm (hG : IsGoodModel M) (x : PM M) {q₁ q₂ : QM M}
    (h12 : (q₁, q₂) ∈ chainRel x) (h21 : (q₂, q₁) ∈ chainRel x) : q₁ = q₂ := by
  rcases h12 with ⟨u₁, v₁, hu₁, hv₁, huv₁, hq₁, hq₂⟩
  rcases h21 with ⟨u₂, v₂, hu₂, hv₂, huv₂, hq₂', hq₁'⟩
  have heq1 : u₁ = v₂ := inChain_col_inj hG x hu₁ hv₂ (hq₁.trans hq₁'.symm)
  have heq2 : v₁ = u₂ := inChain_col_inj hG x hv₁ hu₂ (hq₂.trans hq₂'.symm)
  subst heq1; subst heq2
  rcases huv₁ with rfl | hlt1
  · exact Subtype.ext (hq₁.symm.trans hq₂)
  · rcases huv₂ with h | hlt2
    · subst h; exact Subtype.ext (hq₁.symm.trans hq₂)
    · exact absurd (trans_of WellOrderingRel hlt1 hlt2) (irrefl_of WellOrderingRel u₁)

lemma chainRel_injective (hG : IsGoodModel M) : Function.Injective (chainRel (M := M)) := by
  intro x y hxy
  have hprefix : ∀ z : PM M, WellOrderingRel z x → WellOrderingRel z y →
      (inChain x z ↔ inChain y z) ∧ (inChain x z → col z.1 x.1 = col z.1 y.1) := by
    intro z
    induction z using (IsWellFounded.wf (r := WellOrderingRel (α := PM M))).induction with
    | h z ih =>
      intro hzx hzy
      have hiff : inChain x z ↔ inChain y z := by
        rw [inChain_iff, inChain_iff]
        refine ⟨fun ⟨_, hx⟩ => ⟨hzy, fun u huz huy => ?_⟩,
                fun ⟨_, hy⟩ => ⟨hzx, fun u huz hux => ?_⟩⟩
        · have hux : WellOrderingRel u x := trans_of WellOrderingRel huz hzx
          have huy_lt : WellOrderingRel u y := trans_of WellOrderingRel huz hzy
          have ⟨hiffu, hequ⟩ := ih u huz hux huy_lt
          have hux' := hiffu.mpr huy
          rw [hx u huz hux', hequ hux']
        · have hux_lt : WellOrderingRel u x := trans_of WellOrderingRel huz hzx
          have huy : WellOrderingRel u y := trans_of WellOrderingRel huz hzy
          have ⟨hiffu, hequ⟩ := ih u huz hux_lt huy
          have huy' := hiffu.mp hux
          rw [hy u huz huy', ← hequ hux]
      refine ⟨hiff, fun hxz => ?_⟩
      have hyz : inChain y z := hiff.mp hxz
      let q₁ : QM M := ⟨col z.1 x.1, (hG.color z.1 x.1 z.2 x.2 (ne_val_of_wo hzx)).1⟩
      let q₂ : QM M := ⟨col z.1 y.1, (hG.color z.1 y.1 z.2 y.2 (ne_val_of_wo hzy)).1⟩
      have hq₁_mem : (q₁, q₁) ∈ chainRel y := by
        rw [← hxy]
        exact ⟨z, z, hxz, hxz, Or.inl rfl, rfl, rfl⟩
      rcases hq₁_mem with ⟨w, _, hwy, _, _, hwq, _⟩
      have hzw : z = w ∨ WellOrderingRel z w := by
        rcases trichotomous_of WellOrderingRel z w with hlt | rfl | hgt
        · exact Or.inr hlt
        · exact Or.inl rfl
        · exfalso
          have hwx : WellOrderingRel w x := trans_of WellOrderingRel hgt hzx
          have hwy_lt : WellOrderingRel w y := trans_of WellOrderingRel hgt hzy
          have ⟨hiffw, heqw⟩ := ih w hgt hwx hwy_lt
          have hwx' : inChain x w := hiffw.mpr hwy
          have heq_col : col w.1 x.1 = col z.1 x.1 := (heqw hwx').trans hwq
          have : w = z := inChain_col_inj hG x hwx' hxz heq_col
          exact irrefl_of WellOrderingRel z (by rwa [this] at hgt)
      have h21 : (q₂, q₁) ∈ chainRel y := ⟨z, w, hyz, hwy, hzw, rfl, hwq⟩
      have hq₂_mem : (q₂, q₂) ∈ chainRel x := by
        rw [hxy]
        exact ⟨z, z, hyz, hyz, Or.inl rfl, rfl, rfl⟩
      rcases hq₂_mem with ⟨w', _, hwx', _, _, hw'q, _⟩
      have hzw' : z = w' ∨ WellOrderingRel z w' := by
        rcases trichotomous_of WellOrderingRel z w' with hlt | rfl | hgt
        · exact Or.inr hlt
        · exact Or.inl rfl
        · exfalso
          have hw'x : WellOrderingRel w' x := trans_of WellOrderingRel hgt hzx
          have hw'y : WellOrderingRel w' y := trans_of WellOrderingRel hgt hzy
          have ⟨hiffw', heqw'⟩ := ih w' hgt hw'x hw'y
          have hw'y' : inChain y w' := hiffw'.mp hwx'
          have heq_col : col w'.1 y.1 = col z.1 y.1 := (heqw' hwx').symm.trans hw'q
          have : w' = z := inChain_col_inj hG y hw'y' hyz heq_col
          exact irrefl_of WellOrderingRel z (by rwa [this] at hgt)
      have h12 : (q₁, q₂) ∈ chainRel y := by
        rw [← hxy]
        exact ⟨z, w', hxz, hwx', hzw', rfl, hw'q⟩
      have hqeq : q₁ = q₂ := chainRel_antisymm hG y h12 h21
      exact congrArg Subtype.val hqeq
  rcases trichotomous_of WellOrderingRel x y with hlt | rfl | hgt
  · exfalso
    have hyx : inChain y x := by
      rw [inChain_iff]
      refine ⟨hlt, fun u hux huy => ?_⟩
      have huy_lt : WellOrderingRel u y := trans_of WellOrderingRel hux hlt
      have ⟨hiffu, hequ⟩ := hprefix u hux huy_lt
      exact hequ (hiffu.mpr huy)
    let q : QM M := ⟨col x.1 y.1, (hG.color x.1 y.1 x.2 y.2 (ne_val_of_wo hlt)).1⟩
    have hq_mem : (q, q) ∈ chainRel x := by
      rw [hxy]
      exact ⟨x, x, hyx, hyx, Or.inl rfl, rfl, rfl⟩
    rcases hq_mem with ⟨u, _, hux, _, _, huq, _⟩
    have hux_lt : WellOrderingRel u x := ((inChain_iff x u).mp hux).1
    have huy_lt : WellOrderingRel u y := trans_of WellOrderingRel hux_lt hlt
    have ⟨hiffu, hequ⟩ := hprefix u hux_lt huy_lt
    have huy : inChain y u := hiffu.mp hux
    have heq_col : col u.1 y.1 = col x.1 y.1 := (hequ hux).symm.trans huq
    have : u = x := inChain_col_inj hG y huy hyx heq_col
    exact irrefl_of WellOrderingRel x (by rwa [this] at hux_lt)
  · rfl
  · exfalso
    have hxy_ch : inChain x y := by
      rw [inChain_iff]
      refine ⟨hgt, fun u huy hux => ?_⟩
      have hux_lt : WellOrderingRel u x := trans_of WellOrderingRel huy hgt
      have ⟨hiffu, hequ⟩ := hprefix u hux_lt huy
      exact (hequ hux).symm
    let q : QM M := ⟨col y.1 x.1, (hG.color y.1 x.1 y.2 x.2 (ne_val_of_wo hgt)).1⟩
    have hq_mem : (q, q) ∈ chainRel y := by
      rw [← hxy]
      exact ⟨y, y, hxy_ch, hxy_ch, Or.inl rfl, rfl, rfl⟩
    rcases hq_mem with ⟨u, _, huy, _, _, huq, _⟩
    have huy_lt : WellOrderingRel u y := ((inChain_iff y u).mp huy).1
    have hux_lt : WellOrderingRel u x := trans_of WellOrderingRel huy_lt hgt
    have ⟨hiffu, hequ⟩ := hprefix u hux_lt huy_lt
    have hux : inChain x u := hiffu.mpr huy
    have heq_col : col u.1 x.1 = col y.1 x.1 := (hequ hux).trans huq
    have : u = y := inChain_col_inj hG x hux hxy_ch heq_col
    exact irrefl_of WellOrderingRel y (by rwa [this] at huy_lt)

lemma boundedOver_T : BoundedOver T P_rel Q_rel := by
  intro κ
  refine ⟨2 ^ (κ * κ), ?_⟩
  intro M _ hM hQ
  have hG : IsGoodModel M := (model_T_iff M).mp hM
  have hle1 : Cardinal.mk (PM M) ≤ Cardinal.mk (Set (QM M × QM M)) :=
    Cardinal.mk_le_of_injective (chainRel_injective hG)
  have hset : Cardinal.mk (Set (QM M × QM M)) = 2 ^ (Cardinal.mk (QM M) * Cardinal.mk (QM M)) := by
    rw [Cardinal.mk_set, Cardinal.mk_prod]
    simp
  rw [hset] at hle1
  have hmul : Cardinal.mk (QM M) * Cardinal.mk (QM M) ≤ κ * κ :=
    mul_le_mul' hQ hQ
  exact hle1.trans (Cardinal.power_le_power_left (by simp) hmul)

end BoundedProof

/-! ### 3. Infinite Q and StablyEmbedded Q via Finite Atomic Diagram Invariance -/

section StablyEmbeddedProof

variable {M : Type u} [L.Structure M]

lemma isQ_iff_not_isP (hG : IsGoodModel M) (x : M) : isQ x ↔ ¬isP x := by
  have ⟨h1, h2⟩ := hG.partition x
  tauto

lemma isP_iff_not_isQ (hG : IsGoodModel M) (x : M) : isP x ↔ ¬isQ x := by
  have ⟨h1, h2⟩ := hG.partition x
  tauto

lemma infinite_Q (hG : IsGoodModel M) : Infinite (QM M) := by
  by_contra hfin
  have : Finite (QM M) := not_infinite_iff_finite.mp hfin
  let _ : Fintype (QM M) := Fintype.ofFinite (QM M)
  let e := Fintype.equivFin (QM M)
  obtain ⟨x, hxQ, hne⟩ := hG.qInf (Fintype.card (QM M)) (fun i => (e.symm i).1)
  exact hne (e ⟨x, hxQ⟩) (by simp)

def SameDiagram {ι : Type*} (v w : ι → M) : Prop :=
  (∀ i, isP (v i) ↔ isP (w i)) ∧
  (∀ i j, v i = v j ↔ w i = w j) ∧
  (∀ i j k, col (v i) (v j) = v k ↔ col (w i) (w j) = w k) ∧
  (∀ i j k l, col (v i) (v j) = col (v k) (v l) ↔ col (w i) (w j) = col (w k) (w l))

lemma SameDiagram.symm {ι : Type*} {v w : ι → M} (h : SameDiagram v w) : SameDiagram w v :=
  ⟨fun i => (h.1 i).symm,
   fun i j => (h.2.1 i j).symm,
   fun i j k => (h.2.2.1 i j k).symm,
   fun i j k l => (h.2.2.2 i j k l).symm⟩

lemma SameDiagram.comp {ι ι' : Type*} {v w : ι → M} (h : SameDiagram v w) (f : ι' → ι) :
    SameDiagram (v ∘ f) (w ∘ f) :=
  ⟨fun i => h.1 (f i),
   fun i j => h.2.1 (f i) (f j),
   fun i j k => h.2.2.1 (f i) (f j) (f k),
   fun i j k l => h.2.2.2 (f i) (f j) (f k) (f l)⟩

lemma col_isP_iff (hG : IsGoodModel M) (x y : M) :
    isP (col x y) ↔ isP x ∧ ¬(isP y ∧ x ≠ y) := by
  by_cases h : isP x ∧ isP y ∧ x ≠ y
  · have hQ : isQ (col x y) := (hG.color x y h.1 h.2.1 h.2.2).1
    have hnotP : ¬isP (col x y) := (isQ_iff_not_isP hG _).mp hQ
    tauto
  · rw [hG.default x y h]
    tauto

lemma SameDiagram.term_rep (hG : IsGoodModel M) {ι : Type*} {v w : ι → M}
    (h : SameDiagram v w) (t : L.Term ι) :
    (∃ i, t.realize v = v i ∧ t.realize w = w i) ∨
    (∃ i j, t.realize v = col (v i) (v j) ∧ t.realize w = col (w i) (w j)) := by
  induction t with
  | var i => exact Or.inl ⟨i, rfl, rfl⟩
  | @func n f ts ih =>
    match n, f with
    | 2, PUnit.unit =>
      have ht1 := ih 0
      have ht2 := ih 1
      have hreal_v : (Language.Term.func (PUnit.unit : L.Functions 2) ts).realize v =
          col ((ts 0).realize v) ((ts 1).realize v) := by
        change Language.Structure.funMap (L := L) c_fun _ =
          Language.Structure.funMap (L := L) c_fun _
        congr 1
        exact fun_fin2_eq _ _ rfl rfl
      have hreal_w : (Language.Term.func (PUnit.unit : L.Functions 2) ts).realize w =
          col ((ts 0).realize w) ((ts 1).realize w) := by
        change Language.Structure.funMap (L := L) c_fun _ =
          Language.Structure.funMap (L := L) c_fun _
        congr 1
        exact fun_fin2_eq _ _ rfl rfl
      rw [hreal_v, hreal_w]
      have hsimp : ∀ {x y : M},
          ((∃ i, x = v i ∧ y = w i) ∨ (∃ i j, x = col (v i) (v j) ∧ y = col (w i) (w j))) →
          (isP x ↔ isP y) ∧ (isP x → ∃ i, x = v i ∧ y = w i) := by
        rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩)
        · exact ⟨h.1 i, fun _ => ⟨i, rfl, rfl⟩⟩
        · have hcond : (isP (v i) ∧ isP (v j) ∧ v i ≠ v j) ↔ (isP (w i) ∧ isP (w j) ∧ w i ≠ w j) := by
            simp [h.1, h.2.1]
          refine ⟨?_, ?_⟩
          · rw [col_isP_iff hG, col_isP_iff hG]
            simp [h.1, h.2.1]
          · intro hPx
            have hnotv : ¬(isP (v i) ∧ isP (v j) ∧ v i ≠ v j) := by
              intro htri
              exact ((isQ_iff_not_isP hG _).mp (hG.color _ _ htri.1 htri.2.1 htri.2.2).1) hPx
            have hnotw : ¬(isP (w i) ∧ isP (w j) ∧ w i ≠ w j) := by rwa [← hcond]
            exact ⟨i, hG.default _ _ hnotv, hG.default _ _ hnotw⟩
      have ⟨hP1, hvar1⟩ := hsimp ht1
      have ⟨hP2, hvar2⟩ := hsimp ht2
      by_cases hcond : isP ((ts 0).realize v) ∧ isP ((ts 1).realize v) ∧ (ts 0).realize v ≠ (ts 1).realize v
      · obtain ⟨i₁, hv₁, hw₁⟩ := hvar1 hcond.1
        obtain ⟨i₂, hv₂, hw₂⟩ := hvar2 hcond.2.1
        exact Or.inr ⟨i₁, i₂, by rw [hv₁, hv₂], by rw [hw₁, hw₂]⟩
      · have hcondw : ¬(isP ((ts 0).realize w) ∧ isP ((ts 1).realize w) ∧ (ts 0).realize w ≠ (ts 1).realize w) := by
          intro hcw
          have hP1v : isP ((ts 0).realize v) := hP1.mpr hcw.1
          have hP2v : isP ((ts 1).realize v) := hP2.mpr hcw.2.1
          obtain ⟨i₁, hv₁, hw₁⟩ := hvar1 hP1v
          obtain ⟨i₂, hv₂, hw₂⟩ := hvar2 hP2v
          apply hcond
          refine ⟨hP1v, hP2v, ?_⟩
          rw [hv₁, hv₂]
          intro heq
          apply hcw.2.2
          rw [hw₁, hw₂]
          exact (h.2.1 i₁ i₂).mp heq
        rw [hG.default _ _ hcond, hG.default _ _ hcondw]
        exact ht1

lemma SameDiagram.term_eq_iff (hG : IsGoodModel M) {ι : Type*} {v w : ι → M}
    (h : SameDiagram v w) (t₁ t₂ : L.Term ι) :
    t₁.realize v = t₂.realize v ↔ t₁.realize w = t₂.realize w := by
  rcases h.term_rep hG t₁ with ⟨i, hv1, hw1⟩ | ⟨i, j, hv1, hw1⟩ <;>
  rcases h.term_rep hG t₂ with ⟨k, hv2, hw2⟩ | ⟨k, l, hv2, hw2⟩ <;>
  rw [hv1, hw1, hv2, hw2]
  · exact h.2.1 i k
  · constructor <;> intro heq
    · exact ((h.2.2.1 k l i).mp heq.symm).symm
    · exact ((h.2.2.1 k l i).mpr heq.symm).symm
  · exact h.2.2.1 i j k
  · exact h.2.2.2 i j k l

lemma SameDiagram.term_isP_iff (hG : IsGoodModel M) {ι : Type*} {v w : ι → M}
    (h : SameDiagram v w) (t : L.Term ι) :
    isP (t.realize v) ↔ isP (t.realize w) := by
  rcases h.term_rep hG t with ⟨i, hv, hw⟩ | ⟨i, j, hv, hw⟩
  · rw [hv, hw]; exact h.1 i
  · rw [hv, hw, col_isP_iff hG, col_isP_iff hG]; simp [h.1, h.2.1]

/-- Given a finite family of elements in M, we can pick k distinct fresh elements in Q. -/
lemma exists_fresh_Q (hG : IsGoodModel M) {α : Type*} [Fintype α] (avoid : α → M) :
    ∀ k : ℕ, ∃ f : Fin k → M,
      (∀ i, isQ (f i)) ∧ (∀ i j, i ≠ j → f i ≠ f j) ∧ (∀ i a, f i ≠ avoid a)
  | 0 => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1 => by
    obtain ⟨f, hfQ, hfinj, hfav⟩ := exists_fresh_Q hG avoid k
    let e := Fintype.equivFin (α ⊕ Fin k)
    let qs : Fin (Fintype.card (α ⊕ Fin k)) → M := fun m =>
      Sum.elim avoid f (e.symm m)
    obtain ⟨x, hxQ, hxne⟩ := hG.qInf _ qs
    refine ⟨Fin.snoc f x, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxQ
      · simpa using hfQ j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have := hxne (e (Sum.inr j'))
        simpa [qs] using this
      · intro _
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        have := hxne (e (Sum.inr i'))
        exact Ne.symm (by simpa [qs] using this)
      · intro hij
        simp only [Fin.snoc_castSucc]
        exact hfinj i' j' (fun h => hij (congrArg Fin.castSucc h))
    · intro i a
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]
        have := hxne (e (Sum.inl a))
        simpa [qs] using this
      · simp only [Fin.snoc_castSucc]
        exact hfav i' a

/-- One-step back-and-forth extension for `SameDiagram` on `Option ι`. -/
lemma SameDiagram.extend_option (hG : IsGoodModel M) {ι : Type*} [Fintype ι]
    {v w : ι → M} (h : SameDiagram v w) (x : M) :
    ∃ y : M, SameDiagram (Option.elim' x v) (Option.elim' y w) := by
  classical
  let genV : ι ⊕ (ι × ι) → M := Sum.elim v (fun p => col (v p.1) (v p.2))
  let genW : ι ⊕ (ι × ι) → M := Sum.elim w (fun p => col (w p.1) (w p.2))
  have hgen_eq : ∀ a b : ι ⊕ (ι × ι), genV a = genV b ↔ genW a = genW b := by
    rintro (i | ⟨i, j⟩) (k | ⟨k, l⟩)
    · exact h.2.1 i k
    · constructor <;> intro heq
      · exact ((h.2.2.1 k l i).mp heq.symm).symm
      · exact ((h.2.2.1 k l i).mpr heq.symm).symm
    · exact h.2.2.1 i j k
    · exact h.2.2.2 i j k l
  have hgen_isP : ∀ a : ι ⊕ (ι × ι), isP (genV a) ↔ isP (genW a) := by
    rintro (i | ⟨i, j⟩)
    · exact h.1 i
    · simp only [genV, genW, Sum.elim_inr, col_isP_iff hG, h.1, ne_eq, h.2.1]
  -- Case 1: x is already in the image of genV
  by_cases hmem : ∃ a : ι ⊕ (ι × ι), x = genV a
  · obtain ⟨a, rfl⟩ := hmem
    refine ⟨genW a, ?_⟩
    let tOf : Option ι → L.Term ι
      | none => match a with
        | Sum.inl i => Language.Term.var i
        | Sum.inr (i, j) => tC (Language.Term.var i) (Language.Term.var j)
      | some i => Language.Term.var i
    have htV : ∀ o : Option ι, (tOf o).realize v = Option.elim' (genV a) v o := by
      rintro (_ | i)
      · cases a with
        | inl i => rfl
        | inr p => simp [tOf, genV]
      · rfl
    have htW : ∀ o : Option ι, (tOf o).realize w = Option.elim' (genW a) w o := by
      rintro (_ | i)
      · cases a with
        | inl i => rfl
        | inr p => simp [tOf, genW]
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o; rw [← htV, ← htW]; exact h.term_isP_iff hG (tOf o)
    · intro o₁ o₂; rw [← htV, ← htV, ← htW, ← htW]; exact h.term_eq_iff hG (tOf o₁) (tOf o₂)
    · intro o₁ o₂ o₃
      have := h.term_eq_iff hG (tC (tOf o₁) (tOf o₂)) (tOf o₃)
      simpa [htV, htW] using this
    · intro o₁ o₂ o₃ o₄
      have := h.term_eq_iff hG (tC (tOf o₁) (tOf o₂)) (tC (tOf o₃) (tOf o₄))
      simpa [htV, htW] using this
  -- Case 2: x is NOT in genV, and isQ x
  have hmem' : ∀ a : ι ⊕ (ι × ι), x ≠ genV a := fun a ha => hmem ⟨a, ha⟩
  by_cases hxQ : isQ x
  · obtain ⟨f, hfQ, _, hfav⟩ := exists_fresh_Q hG genW 1
    let y : M := f 0
    have hyQ : isQ y := hfQ 0
    have hyfresh : ∀ a : ι ⊕ (ι × ι), y ≠ genW a := fun a => hfav 0 a
    have hxnotP : ¬isP x := (isQ_iff_not_isP hG x).mp hxQ
    have hynotP : ¬isP y := (isQ_iff_not_isP hG y).mp hyQ
    have hcol_x : ∀ z : M, col x z = x := fun z => hG.default x z (by tauto)
    have hcol_zx : ∀ z : M, col z x = z := fun z => hG.default z x (by tauto)
    have hcol_y : ∀ z : M, col y z = y := fun z => hG.default y z (by tauto)
    have hcol_zy : ∀ z : M, col z y = z := fun z => hG.default z y (by tauto)
    have hcol_opt : ∀ o₁ o₂ : Option ι,
        (col (Option.elim' x v o₁) (Option.elim' x v o₂) = x ∧
         col (Option.elim' y w o₁) (Option.elim' y w o₂) = y) ∨
        (∃ a : ι ⊕ (ι × ι), col (Option.elim' x v o₁) (Option.elim' x v o₂) = genV a ∧
          col (Option.elim' y w o₁) (Option.elim' y w o₂) = genW a) := by
      rintro (_ | i) (_ | j)
      · exact Or.inl ⟨hcol_x x, hcol_y y⟩
      · exact Or.inl ⟨hcol_x (v j), hcol_y (w j)⟩
      · exact Or.inr ⟨Sum.inl i, hcol_zx (v i), hcol_zy (w i)⟩
      · exact Or.inr ⟨Sum.inr (i, j), rfl, rfl⟩
    have hopt_val : ∀ o : Option ι,
        (Option.elim' x v o = x ∧ Option.elim' y w o = y) ∨
        (∃ a : ι ⊕ (ι × ι), Option.elim' x v o = genV a ∧ Option.elim' y w o = genW a) := by
      rintro (_ | i)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨Sum.inl i, rfl, rfl⟩
    have hpair_eqQ : ∀ {x₁ y₁ x₂ y₂ : M},
        ((x₁ = x ∧ y₁ = y) ∨ (∃ a, x₁ = genV a ∧ y₁ = genW a)) →
        ((x₂ = x ∧ y₂ = y) ∨ (∃ a, x₂ = genV a ∧ y₂ = genW a)) →
        (x₁ = x₂ ↔ y₁ = y₂) := by
      rintro x₁ y₁ x₂ y₂ (⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩)
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · simp [hmem' b, hyfresh b]
      · simp [(hmem' a).symm, (hyfresh a).symm]
      · exact hgen_eq a b
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · simp [hxnotP, hynotP]
      · exact h.1 i
    · intro o₁ o₂; exact hpair_eqQ (hopt_val o₁) (hopt_val o₂)
    · intro o₁ o₂ o₃; exact hpair_eqQ (hcol_opt o₁ o₂) (hopt_val o₃)
    · intro o₁ o₂ o₃ o₄; exact hpair_eqQ (hcol_opt o₁ o₂) (hcol_opt o₃ o₄)
  -- Case 3: x is NOT in genV, and isP x
  · have hxP : isP x := (isP_iff_not_isQ hG x).mpr hxQ
    let Pidx : Finset ι := Finset.univ.filter (fun i => isP (v i))
    let Pvals : Finset M := Pidx.image v
    let k := Fintype.card Pvals
    let eP : Fin k ≃ Pvals := (Fintype.equivFin Pvals).symm
    have hidx_ex : ∀ r : Fin k, ∃ i : ι, isP (v i) ∧ v i = (eP r).1 := by
      intro r
      have hr : (eP r).1 ∈ Pvals := (eP r).2
      rcases Finset.mem_image.mp hr with ⟨i, hi, hiv⟩
      exact ⟨i, (Finset.mem_filter.mp hi).2, hiv⟩
    let idx : Fin k → ι := fun r => Classical.choose (hidx_ex r)
    have hidx_P : ∀ r : Fin k, isP (v (idx r)) := fun r => (Classical.choose_spec (hidx_ex r)).1
    have hidx_val : ∀ r : Fin k, v (idx r) = (eP r).1 := fun r => (Classical.choose_spec (hidx_ex r)).2
    have hidx_inj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → v (idx r₁) ≠ v (idx r₂) := by
      intro r₁ r₂ hne heq
      apply hne
      apply eP.injective
      exact Subtype.ext (by rw [← hidx_val r₁, ← hidx_val r₂, heq])
    have hidx_surj : ∀ i : ι, isP (v i) → ∃ r : Fin k, v i = v (idx r) := by
      intro i hiP
      have hmemP : v i ∈ Pvals := Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiP⟩, rfl⟩
      refine ⟨eP.symm ⟨v i, hmemP⟩, ?_⟩
      rw [hidx_val]
      simp
    have hw_P : ∀ r : Fin k, isP (w (idx r)) := fun r => (h.1 (idx r)).mp (hidx_P r)
    have hw_inj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → w (idx r₁) ≠ w (idx r₂) := by
      intro r₁ r₂ hne heq
      exact hidx_inj r₁ r₂ hne ((h.2.1 (idx r₁) (idx r₂)).mpr heq)
    obtain ⟨fresh, hfreshQ, hfreshInj, hfreshAv⟩ := exists_fresh_Q hG genW k
    have hcolx_Q : ∀ r : Fin k, isQ (col x (v (idx r))) := by
      intro r
      have hne : x ≠ v (idx r) := hmem' (Sum.inl (idx r))
      exact (hG.color x (v (idx r)) hxP (hidx_P r) hne).1
    -- Canonical class representative using Nat.find
    have hcls_ex : ∀ r : Fin k, ∃ m : ℕ, ∃ hm : m < k, col x (v (idx ⟨m, hm⟩)) = col x (v (idx r)) :=
      fun r => ⟨r.1, r.2, rfl⟩
    let clsRep (r : Fin k) : Fin k :=
      ⟨Nat.find (hcls_ex r), (Nat.find_spec (hcls_ex r)).1⟩
    have hclsRep_spec : ∀ r : Fin k, col x (v (idx (clsRep r))) = col x (v (idx r)) :=
      fun r => (Nat.find_spec (hcls_ex r)).2
    have hclsRep_eq : ∀ r₁ r₂ : Fin k,
        clsRep r₁ = clsRep r₂ ↔ col x (v (idx r₁)) = col x (v (idx r₂)) := by
      intro r₁ r₂
      constructor
      · intro hcr
        rw [← hclsRep_spec r₁, hcr, hclsRep_spec r₂]
      · intro hceq
        apply Fin.ext
        change Nat.find (hcls_ex r₁) = Nat.find (hcls_ex r₂)
        exact Nat.find_congr' (by intro m; simp [hceq])
    let q : Fin k → M := fun r =>
      if hm : ∃ a : ι ⊕ (ι × ι), col x (v (idx r)) = genV a then
        genW (Classical.choose hm)
      else
        fresh (clsRep r)
    have hq_gen : ∀ (r : Fin k) (a : ι ⊕ (ι × ι)),
        col x (v (idx r)) = genV a ↔ q r = genW a := by
      intro r a
      by_cases hm : ∃ b : ι ⊕ (ι × ι), col x (v (idx r)) = genV b
      · simp only [q, dif_pos hm]
        have hb : col x (v (idx r)) = genV (Classical.choose hm) := Classical.choose_spec hm
        constructor
        · intro h1; exact (hgen_eq (Classical.choose hm) a).mp (hb.symm.trans h1)
        · intro h2; exact hb.trans ((hgen_eq (Classical.choose hm) a).mpr h2)
      · simp only [q, dif_neg hm]
        constructor
        · intro heq; exact absurd ⟨a, heq⟩ hm
        · intro heq; exact absurd heq (hfreshAv (clsRep r) a)
    have hq_eq : ∀ r₁ r₂ : Fin k,
        col x (v (idx r₁)) = col x (v (idx r₂)) ↔ q r₁ = q r₂ := by
      intro r₁ r₂
      by_cases hm1 : ∃ a : ι ⊕ (ι × ι), col x (v (idx r₁)) = genV a
      · obtain ⟨a, ha⟩ := hm1
        have hq1 : q r₁ = genW a := (hq_gen r₁ a).mp ha
        rw [ha, hq1]
        constructor
        · intro h2; exact ((hq_gen r₂ a).mp h2.symm).symm
        · intro h2; exact ((hq_gen r₂ a).mpr h2.symm).symm
      · by_cases hm2 : ∃ a : ι ⊕ (ι × ι), col x (v (idx r₂)) = genV a
        · obtain ⟨a, ha⟩ := hm2
          have hq2 : q r₂ = genW a := (hq_gen r₂ a).mp ha
          constructor
          · intro h12; exact absurd ⟨a, h12.trans ha⟩ hm1
          · intro hq12
            exact absurd ((hq_gen r₁ a).mpr (hq12.trans hq2)) (fun h1 => hm1 ⟨a, h1⟩)
        · simp only [q, dif_neg hm1, dif_neg hm2]
          constructor
          · intro h12; rw [(hclsRep_eq r₁ r₂).mpr h12]
          · intro hf
            have hcr : clsRep r₁ = clsRep r₂ := by
              by_contra hne
              exact hfreshInj _ _ hne hf
            exact (hclsRep_eq r₁ r₂).mp hcr
    have hq_Q : ∀ r : Fin k, isQ (q r) := by
      intro r
      by_cases hm : ∃ a : ι ⊕ (ι × ι), col x (v (idx r)) = genV a
      · obtain ⟨a, ha⟩ := hm
        have hq1 : q r = genW a := (hq_gen r a).mp ha
        rw [hq1, isQ_iff_not_isP hG, ← hgen_isP a, ← ha, ← isQ_iff_not_isP hG]
        exact hcolx_Q r
      · simp only [q, dif_neg hm]
        exact hfreshQ (clsRep r)
    have hq_tri : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
        ¬(q r₁ = q r₂ ∧ col (w (idx r₁)) (w (idx r₂)) = q r₁) := by
      intro r₁ r₂ hne ⟨h12, hc⟩
      have hc' : q r₁ = genW (Sum.inr (idx r₁, idx r₂)) := hc.symm
      have hv1 : col x (v (idx r₁)) = col (v (idx r₁)) (v (idx r₂)) :=
        (hq_gen r₁ (Sum.inr (idx r₁, idx r₂))).mpr hc'
      have hv12 : col x (v (idx r₁)) = col x (v (idx r₂)) := (hq_eq r₁ r₂).mpr h12
      have hne_x1 : x ≠ v (idx r₁) := hmem' (Sum.inl (idx r₁))
      have hne_x2 : x ≠ v (idx r₂) := hmem' (Sum.inl (idx r₂))
      have hne_12 : v (idx r₁) ≠ v (idx r₂) := hidx_inj r₁ r₂ hne
      exact hG.triFree x (v (idx r₁)) (v (idx r₂)) hxP (hidx_P r₁) (hidx_P r₂)
        hne_x1 hne_12 hne_x2 ⟨hv1, by rw [← hv1, hv12]⟩
    obtain ⟨y, hyP, hyne, hycol⟩ := hG.ext k (fun r => w (idx r)) q hw_P hw_inj hq_Q hq_tri
    have hyfresh : ∀ a : ι ⊕ (ι × ι), y ≠ genW a := by
      rintro (i | ⟨i, j⟩) heq
      · have heq' : y = w i := heq
        have hiP : isP (w i) := heq' ▸ hyP
        have hviP : isP (v i) := (h.1 i).mpr hiP
        obtain ⟨r, hr⟩ := hidx_surj i hviP
        have hwi : w i = w (idx r) := (h.2.1 i (idx r)).mp hr
        exact hyne r (heq'.trans hwi)
      · have heq' : y = col (w i) (w j) := heq
        have hijP : isP (col (w i) (w j)) := heq' ▸ hyP
        have hnot : ¬(isP (w i) ∧ isP (w j) ∧ w i ≠ w j) := by
          intro hc
          exact ((isQ_iff_not_isP hG _).mp (hG.color _ _ hc.1 hc.2.1 hc.2.2).1) hijP
        have hdef : col (w i) (w j) = w i := hG.default _ _ hnot
        have heq'' : y = w i := heq'.trans hdef
        have hiP : isP (w i) := heq'' ▸ hyP
        have hviP : isP (v i) := (h.1 i).mpr hiP
        obtain ⟨r, hr⟩ := hidx_surj i hviP
        have hwi : w i = w (idx r) := (h.2.1 i (idx r)).mp hr
        exact hyne r (heq''.trans hwi)
    have hkind_val : ∀ o : Option ι,
        (Option.elim' x v o = x ∧ Option.elim' y w o = y) ∨
        (∃ a : ι ⊕ (ι × ι), Option.elim' x v o = genV a ∧ Option.elim' y w o = genW a) := by
      rintro (_ | i)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨Sum.inl i, rfl, rfl⟩
    have hkind_col : ∀ o₁ o₂ : Option ι,
        (col (Option.elim' x v o₁) (Option.elim' x v o₂) = x ∧
         col (Option.elim' y w o₁) (Option.elim' y w o₂) = y) ∨
        (∃ a : ι ⊕ (ι × ι),
         col (Option.elim' x v o₁) (Option.elim' x v o₂) = genV a ∧
         col (Option.elim' y w o₁) (Option.elim' y w o₂) = genW a) ∨
        (∃ r : Fin k,
         col (Option.elim' x v o₁) (Option.elim' x v o₂) = col x (v (idx r)) ∧
         col (Option.elim' y w o₁) (Option.elim' y w o₂) = q r) := by
      rintro (_ | i) (_ | j)
      · exact Or.inl ⟨hG.default x x (by tauto), hG.default y y (by tauto)⟩
      · by_cases hjP : isP (v j)
        · obtain ⟨r, hr⟩ := hidx_surj j hjP
          have hwj : w j = w (idx r) := (h.2.1 j (idx r)).mp hr
          exact Or.inr (Or.inr ⟨r, by simp [hr], by simp [hwj, hycol r]⟩)
        · have hwjP : ¬isP (w j) := by rwa [← h.1 j]
          exact Or.inl ⟨hG.default x (v j) (by tauto), hG.default y (w j) (by tauto)⟩
      · by_cases hiP : isP (v i)
        · obtain ⟨r, hr⟩ := hidx_surj i hiP
          have hwi : w i = w (idx r) := (h.2.1 i (idx r)).mp hr
          have hwiP : isP (w i) := (h.1 i).mp hiP
          have hne_vx : v i ≠ x := (hmem' (Sum.inl i)).symm
          have hne_wy : w i ≠ y := (hyfresh (Sum.inl i)).symm
          have hsymV : col (v i) x = col x (v i) := (hG.color _ _ hiP hxP hne_vx).2
          have hsymW : col (w i) y = col y (w i) := (hG.color _ _ hwiP hyP hne_wy).2
          refine Or.inr (Or.inr ⟨r, ?_, ?_⟩)
          · change col (v i) x = col x (v (idx r))
            rw [hsymV, hr]
          · change col (w i) y = q r
            rw [hsymW, hwi, hycol r]
        · have hwiP : ¬isP (w i) := by rwa [← h.1 i]
          exact Or.inr (Or.inl ⟨Sum.inl i, hG.default (v i) x (by tauto), hG.default (w i) y (by tauto)⟩)
      · exact Or.inr (Or.inl ⟨Sum.inr (i, j), rfl, rfl⟩)
    have hpair_eq : ∀ {x₁ y₁ x₂ y₂ : M},
        ((x₁ = x ∧ y₁ = y) ∨ (∃ a, x₁ = genV a ∧ y₁ = genW a) ∨ (∃ r, x₁ = col x (v (idx r)) ∧ y₁ = q r)) →
        ((x₂ = x ∧ y₂ = y) ∨ (∃ a, x₂ = genV a ∧ y₂ = genW a) ∨ (∃ r, x₂ = col x (v (idx r)) ∧ y₂ = q r)) →
        (x₁ = x₂ ↔ y₁ = y₂) := by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      have hx_ne_col : ∀ r, x ≠ col x (v (idx r)) := fun r heq =>
        ((isQ_iff_not_isP hG _).mp (hcolx_Q r)) (heq ▸ hxP)
      have hy_ne_q : ∀ r, y ≠ q r := fun r heq =>
        ((isQ_iff_not_isP hG _).mp (hq_Q r)) (heq ▸ hyP)
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨r₁, rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl⟩ | ⟨r₂, rfl, rfl⟩
      · exact ⟨fun _ => rfl, fun _ => rfl⟩
      · simp [hmem' b, hyfresh b]
      · simp [hx_ne_col r₂, hy_ne_q r₂]
      · simp [(hmem' a).symm, (hyfresh a).symm]
      · exact hgen_eq a b
      · constructor <;> intro heq
        · exact ((hq_gen r₂ a).mp heq.symm).symm
        · exact ((hq_gen r₂ a).mpr heq.symm).symm
      · simp [(hx_ne_col r₁).symm, (hy_ne_q r₁).symm]
      · exact hq_gen r₁ b
      · exact hq_eq r₁ r₂
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · simp [hxP, hyP]
      · exact h.1 i
    · intro o₁ o₂
      refine hpair_eq ?_ ?_
      · rcases hkind_val o₁ with h1 | h1; exact Or.inl h1; exact Or.inr (Or.inl h1)
      · rcases hkind_val o₂ with h2 | h2; exact Or.inl h2; exact Or.inr (Or.inl h2)
    · intro o₁ o₂ o₃
      refine hpair_eq (hkind_col o₁ o₂) ?_
      rcases hkind_val o₃ with h3 | h3; exact Or.inl h3; exact Or.inr (Or.inl h3)
    · intro o₁ o₂ o₃ o₄
      exact hpair_eq (hkind_col o₁ o₂) (hkind_col o₃ o₄)

lemma SameDiagram.extend_snoc (hG : IsGoodModel M) {α : Type*} [Fintype α] {l : ℕ}
    {v w : α → M} {xs ys : Fin l → M}
    (h : SameDiagram (Sum.elim v xs) (Sum.elim w ys)) (x : M) :
    ∃ y : M, SameDiagram (Sum.elim v (Fin.snoc xs x)) (Sum.elim w (Fin.snoc ys y)) := by
  obtain ⟨y, hy⟩ := h.extend_option hG x
  refine ⟨y, ?_⟩
  let e : α ⊕ Fin (l + 1) → Option (α ⊕ Fin l) := fun s =>
    match s with
    | Sum.inl a => some (Sum.inl a)
    | Sum.inr i => Fin.lastCases none (fun j => some (Sum.inr j)) i
  have hcomp := hy.comp e
  have hV : Option.elim' x (Sum.elim v xs) ∘ e = Sum.elim v (Fin.snoc xs x) := by
    ext s
    cases s with
    | inl a => rfl
    | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e]
  have hW : Option.elim' y (Sum.elim w ys) ∘ e = Sum.elim w (Fin.snoc ys y) := by
    ext s
    cases s with
    | inl a => rfl
    | inr i =>
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e]
  rwa [hV, hW] at hcomp

lemma SameDiagram.realize_boundedFormula (hG : IsGoodModel M) {α : Type*} [Fintype α] :
    ∀ {l : ℕ} (φ : L.BoundedFormula α l) {v w : α → M} {xs ys : Fin l → M},
      SameDiagram (Sum.elim v xs) (Sum.elim w ys) → (φ.Realize v xs ↔ φ.Realize w ys)
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, _, _, _, h => h.term_eq_iff hG t₁ t₂
  | _, @Language.BoundedFormula.rel _ _ _ k R ts, _, _, _, _, h => by
    match k with
    | 0 => exact R.elim
    | 1 =>
      change Language.Structure.RelMap R _ ↔ Language.Structure.RelMap R _
      have hfn : ∀ (u : α ⊕ Fin _ → M),
          (fun i : Fin 1 => (ts i).realize u) = (fun _ => (ts 0).realize u) :=
        fun u => fun_fin1_eq _ _ rfl
      rw [hfn, hfn]
      rcases R with ⟨b⟩
      cases b
      · change isQ _ ↔ isQ _
        rw [isQ_iff_not_isP hG, isQ_iff_not_isP hG]
        exact not_congr (h.term_isP_iff hG (ts 0))
      · exact h.term_isP_iff hG (ts 0)
    | _ + 2 => exact R.elim
  | _, .imp φ₁ φ₂, _, _, _, _, h => by
    simp only [Language.BoundedFormula.realize_imp]
    rw [SameDiagram.realize_boundedFormula hG φ₁ h, SameDiagram.realize_boundedFormula hG φ₂ h]
  | _, .all φ, _, _, _, _, h => by
    simp only [Language.BoundedFormula.realize_all]
    constructor
    · intro hV y
      obtain ⟨x, hxy⟩ := h.symm.extend_snoc hG y
      exact (SameDiagram.realize_boundedFormula hG φ hxy.symm).mp (hV x)
    · intro hW x
      obtain ⟨y, hxy⟩ := h.extend_snoc hG x
      exact (SameDiagram.realize_boundedFormula hG φ hxy).mpr (hW y)

lemma definable_finset_biUnion {M : Type u} [L.Structure M] {A : Set M} {α β : Type*}
    (s : Finset β) (F : β → Set (α → M)) (hF : ∀ b ∈ s, A.Definable L (F b)) :
    A.Definable L (⋃ b ∈ s, F b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Set.definable_empty]
  | @insert a s _ ih =>
    have heq : (⋃ b ∈ insert a s, F b) = F a ∪ ⋃ b ∈ s, F b := by
      ext x; simp
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

lemma definable_finset_biInter {M : Type u} [L.Structure M] {A : Set M} {α β : Type*}
    (s : Finset β) (F : β → Set (α → M)) (hF : ∀ b ∈ s, A.Definable L (F b)) :
    A.Definable L (⋂ b ∈ s, F b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Set.definable_univ]
  | @insert a s _ ih =>
    have heq : (⋂ b ∈ insert a s, F b) = F a ∩ ⋂ b ∈ s, F b := by
      ext x; simp
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).inter
      (ih (fun b hb => hF b (Finset.mem_insert_of_mem hb)))

lemma definable_Q_coord {n : ℕ} (i : Fin n) :
    (extension (L := L) (M := M) Q_rel).Definable L { xs : Fin n → M | isQ (xs i) } := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨fQ (Language.Term.var (Sum.inl (Sum.inr i))), ?_⟩
  ext xs
  simp only [Set.mem_ofPred_eq, Language.Formula.Realize, realize_fQ,
    Language.Term.realize_var, Sum.elim_inl, Sum.elim_inr]

lemma definable_eq_coords {n : ℕ} (i j : Fin n) :
    (extension (L := L) (M := M) Q_rel).Definable L { xs : Fin n → M | xs i = xs j } := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨Language.Term.var (Sum.inl (Sum.inr i)) =' Language.Term.var (Sum.inl (Sum.inr j)), ?_⟩
  ext xs
  simp [Language.Formula.Realize]

lemma definable_eq_param {n : ℕ} (i : Fin n) (q : QM M) :
    (extension (L := L) (M := M) Q_rel).Definable L { xs : Fin n → M | xs i = q.1 } := by
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨Language.Term.var (Sum.inl (Sum.inr i)) =' Language.Term.var (Sum.inl (Sum.inl q)), ?_⟩
  ext xs
  simp [Language.Formula.Realize]

lemma stablyEmbedded_Q (hG : IsGoodModel M) :
    StablyEmbedded (L := L) (extension (L := L) (M := M) Q_rel) := by
  classical
  intro n S hS
  obtain ⟨A0, -, hA0⟩ := Set.definable_iff_finitely_definable.mp hS
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA0
  let Aset : Set M := (A0 : Set M)
  let genA : Finset M := A0 ∪ (A0 ×ˢ A0).image (fun p => col p.1 p.2)
  let genAQ : Finset M := genA.filter isQ
  let toQ : { m // m ∈ genAQ } ↪ QM M :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
     fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext (Subtype.mk.inj h)⟩
  let QA : Finset (QM M) := genAQ.attach.map toQ
  have hQA_mem : ∀ m ∈ genA, isQ m → ∃ q ∈ QA, q.1 = m := by
    intro m hm hmQ
    have hmf : m ∈ genAQ := Finset.mem_filter.mpr ⟨hm, hmQ⟩
    exact ⟨⟨m, hmQ⟩, Finset.mem_map.mpr ⟨⟨m, hmf⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  let Pat := (Fin n → Fin n → Bool) × (Fin n → QA → Bool)
  let patOf (xs : Fin n → M) : Pat :=
    (fun i j => decide (xs i = xs j), fun i q => decide (xs i = q.1.1))
  have hpat_inv : ∀ xs ys : Fin n → M,
      (∀ i, isQ (xs i)) → (∀ i, isQ (ys i)) → patOf xs = patOf ys →
      SameDiagram (Sum.elim (Subtype.val : Aset → M) xs) (Sum.elim (Subtype.val : Aset → M) ys) := by
    intro xs ys hxs hys hpat
    have hpat1 : ∀ i j, xs i = xs j ↔ ys i = ys j := by
      intro i j
      have := congrFun (congrFun (congrArg Prod.fst hpat) i) j
      simpa [patOf] using this
    have hpat2 : ∀ (i : Fin n) (m : M), m ∈ genA → (xs i = m ↔ ys i = m) := by
      intro i m hm
      by_cases hmQ : isQ m
      · obtain ⟨q, hqQA, rfl⟩ := hQA_mem m hm hmQ
        have := congrFun (congrFun (congrArg Prod.snd hpat) i) ⟨q, hqQA⟩
        simpa [patOf] using this
      · constructor <;> intro heq
        · exact absurd (heq ▸ hxs i) hmQ
        · exact absurd (heq ▸ hys i) hmQ
    have hcol_q_l : ∀ (q z : M), isQ q → col q z = q := fun q z hq =>
      hG.default q z (fun ⟨hP, _⟩ => ((isQ_iff_not_isP hG q).mp hq) hP)
    have hcol_q_r : ∀ (z q : M), isQ q → col z q = z := fun z q hq =>
      hG.default z q (fun ⟨_, hP, _⟩ => ((isQ_iff_not_isP hG q).mp hq) hP)
    have hcol_sum : ∀ (u : Fin n → M), (∀ i, isQ (u i)) →
        ∀ s₁ s₂ : Aset ⊕ Fin n,
          col (Sum.elim Subtype.val u s₁) (Sum.elim Subtype.val u s₂) =
            match s₁, s₂ with
            | Sum.inl a, Sum.inl b => col a.1 b.1
            | Sum.inl a, Sum.inr _ => a.1
            | Sum.inr i, _ => u i := by
      intro u hu s₁ s₂
      cases s₁ with
      | inl a =>
        cases s₂ with
        | inl b => rfl
        | inr j => exact hcol_q_r a.1 (u j) (hu j)
      | inr i => exact hcol_q_l (u i) _ (hu i)
    have ha_mem : ∀ a : Aset, a.1 ∈ genA := fun a => Finset.mem_union_left _ a.2
    have hab_mem : ∀ a b : Aset, col a.1 b.1 ∈ genA := fun a b =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a.1, b.1), Finset.mem_product.mpr ⟨a.2, b.2⟩, rfl⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (a | i)
      · exact Iff.rfl
      · simp [(isQ_iff_not_isP hG _).mp (hxs i), (isQ_iff_not_isP hG _).mp (hys i)]
    · rintro (a | i) (b | j)
      · exact Iff.rfl
      · simp only [Sum.elim_inl, Sum.elim_inr]
        constructor <;> intro heq
        · exact ((hpat2 j a.1 (ha_mem a)).mp heq.symm).symm
        · exact ((hpat2 j a.1 (ha_mem a)).mpr heq.symm).symm
      · exact hpat2 i b.1 (ha_mem b)
      · exact hpat1 i j
    · intro s₁ s₂ s₃
      rw [hcol_sum xs hxs, hcol_sum ys hys]
      cases s₁ with
      | inl a =>
        cases s₂ with
        | inl b =>
          cases s₃ with
          | inl c => exact Iff.rfl
          | inr k =>
            constructor <;> intro heq
            · exact ((hpat2 k _ (hab_mem a b)).mp heq.symm).symm
            · exact ((hpat2 k _ (hab_mem a b)).mpr heq.symm).symm
        | inr j =>
          cases s₃ with
          | inl c => exact Iff.rfl
          | inr k =>
            constructor <;> intro heq
            · exact ((hpat2 k _ (ha_mem a)).mp heq.symm).symm
            · exact ((hpat2 k _ (ha_mem a)).mpr heq.symm).symm
      | inr i =>
        cases s₃ with
        | inl c => exact hpat2 i c.1 (ha_mem c)
        | inr k => exact hpat1 i k
    · intro s₁ s₂ s₃ s₄
      rw [hcol_sum xs hxs, hcol_sum ys hys, hcol_sum xs hxs, hcol_sum ys hys]
      cases s₁ with
      | inl a =>
        cases s₂ with
        | inl b =>
          cases s₃ with
          | inl c =>
            cases s₄ with
            | inl d => exact Iff.rfl
            | inr _ => exact Iff.rfl
          | inr k =>
            constructor <;> intro heq
            · exact ((hpat2 k _ (hab_mem a b)).mp heq.symm).symm
            · exact ((hpat2 k _ (hab_mem a b)).mpr heq.symm).symm
        | inr _ =>
          cases s₃ with
          | inl c =>
            cases s₄ with
            | inl d => exact Iff.rfl
            | inr _ => exact Iff.rfl
          | inr k =>
            constructor <;> intro heq
            · exact ((hpat2 k _ (ha_mem a)).mp heq.symm).symm
            · exact ((hpat2 k _ (ha_mem a)).mpr heq.symm).symm
      | inr i =>
        cases s₃ with
        | inl c =>
          cases s₄ with
          | inl d => exact hpat2 i _ (hab_mem c d)
          | inr _ => exact hpat2 i _ (ha_mem c)
        | inr k => exact hpat1 i k
  let goodPats : Finset Pat :=
    Finset.univ.filter (fun p : Pat => ∃ xs : Fin n → M, xs ∈ S ∧ (∀ i, isQ (xs i)) ∧ patOf xs = p)
  have htarget_eq :
      { xs : Fin n → M | xs ∈ S ∧ ∀ i, xs i ∈ extension (L := L) (M := M) Q_rel } =
      ⋃ p ∈ goodPats, { xs : Fin n → M | (∀ i, isQ (xs i)) ∧ patOf xs = p } := by
    ext xs
    simp only [Set.mem_ofPred_eq, mem_extension_Q, Set.mem_iUnion, exists_prop, goodPats,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxsS, hxsQ⟩
      exact ⟨patOf xs, ⟨xs, hxsS, hxsQ, rfl⟩, hxsQ, rfl⟩
    · rintro ⟨p, ⟨ys, hysS, hysQ, hysp⟩, hxsQ, hxsp⟩
      refine ⟨?_, hxsQ⟩
      have hsd := hpat_inv xs ys hxsQ hysQ (hxsp.trans hysp.symm)
      rw [hφ] at hysS ⊢
      have hreal := SameDiagram.realize_boundedFormula (l := 0) hG φ
        (v := Sum.elim (Subtype.val : Aset → M) xs) (w := Sum.elim (Subtype.val : Aset → M) ys)
        (xs := Fin.elim0) (ys := Fin.elim0)
      refine (hreal ?_).mpr hysS
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (s | i); exact hsd.1 s; exact i.elim0
      · rintro (s | i) (t | j); exact hsd.2.1 s t; exact j.elim0; exact i.elim0; exact i.elim0
      · rintro (s | i) (t | j) (r | k)
        · exact hsd.2.2.1 s t r
        all_goals first | exact i.elim0 | exact j.elim0 | exact k.elim0
      · rintro (s | i) (t | j) (r | k) (u | m)
        · exact hsd.2.2.2 s t r u
        all_goals first | exact i.elim0 | exact j.elim0 | exact k.elim0 | exact m.elim0
  rw [htarget_eq]
  refine definable_finset_biUnion goodPats _ (fun p _ => ?_)
  have hpat_set :
      { xs : Fin n → M | (∀ i, isQ (xs i)) ∧ patOf xs = p } =
      (⋂ i ∈ (Finset.univ : Finset (Fin n)), { xs | isQ (xs i) }) ∩
      (⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)),
        if p.1 ij.1 ij.2 then { xs | xs ij.1 = xs ij.2 } else { xs | xs ij.1 = xs ij.2 }ᶜ) ∩
      (⋂ iq ∈ (Finset.univ : Finset (Fin n × QA)),
        if p.2 iq.1 iq.2 then { xs | xs iq.1 = iq.2.1.1 } else { xs | xs iq.1 = iq.2.1.1 }ᶜ) := by
    ext xs
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      Prod.forall]
    constructor
    · rintro ⟨hQ, hpeq⟩
      refine ⟨⟨hQ, fun i j => ?_⟩, fun i q => ?_⟩
      · have hij : decide (xs i = xs j) = p.1 i j := congrFun (congrFun (congrArg Prod.fst hpeq) i) j
        cases hp : p.1 i j <;> simp [hp] at hij ⊢ <;> exact hij
      · have hiq : decide (xs i = q.1.1) = p.2 i q := congrFun (congrFun (congrArg Prod.snd hpeq) i) q
        cases hp : p.2 i q <;> simp [hp] at hiq ⊢ <;> exact hiq
    · rintro ⟨⟨hQ, h1⟩, h2⟩
      refine ⟨hQ, Prod.ext ?_ ?_⟩
      · ext i j
        have hij := h1 i j
        cases hp : p.1 i j <;> simp [hp, patOf] at hij ⊢ <;> exact hij
      · ext i q
        have hiq := h2 i q
        cases hp : p.2 i q <;> simp [hp, patOf] at hiq ⊢ <;> exact hiq
  rw [hpat_set]
  refine ((definable_finset_biInter _ _ (fun i _ => definable_Q_coord i)).inter
    (definable_finset_biInter _ _ (fun ij _ => ?_))).inter
    (definable_finset_biInter _ _ (fun iq _ => ?_))
  · cases p.1 ij.1 ij.2
    · exact (definable_eq_coords ij.1 ij.2).compl
    · exact definable_eq_coords ij.1 ij.2
  · cases p.2 iq.1 iq.2
    · exact (definable_eq_param iq.1 iq.2.1).compl
    · exact definable_eq_param iq.1 iq.2.1

end StablyEmbeddedProof

/-! ### 4. Model Construction with |Q| = ℵ₀ < ℵ₁ ≤ |P| -/

section ModelConstruction

open scoped Classical

abbrev I : Type u := (Cardinal.aleph.{u} 1).ord.ToType

lemma card_I : Cardinal.mk (I.{u}) = Cardinal.aleph.{u} 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

lemma countable_Iio_I (γ : I.{u}) : Countable { β : I.{u} // β < γ } := by
  let o : Ordinal.{u} := (Ordinal.ToType.mk.symm γ).1
  have ho : o < (Cardinal.aleph.{u} 1).ord := (Ordinal.ToType.mk.symm γ).2
  have hcard_lt : o.card < Cardinal.aleph.{u} 1 := Cardinal.lt_ord.mp ho
  have hcard_le : o.card ≤ Cardinal.aleph0 := by
    rw [← Cardinal.succ_aleph0] at hcard_lt
    exact Order.lt_succ_iff.mp hcard_lt
  have heq : { β : I.{u} // β < γ } ≃ o.ToType :=
    { toFun := fun ⟨β, hβ⟩ => Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm β).1,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr hβ⟩
      invFun := fun x =>
        let hx : (Ordinal.ToType.mk.symm x).1 < o := (Ordinal.ToType.mk.symm x).2
        ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x).1, lt_trans hx ho⟩, by
          have hlt : (⟨(Ordinal.ToType.mk.symm x).1, lt_trans hx ho⟩ :
              Set.Iio (Cardinal.aleph.{u} 1).ord) < Ordinal.ToType.mk.symm γ := hx
          simpa using Ordinal.ToType.mk.lt_iff_lt.mpr hlt⟩
      left_inv := fun ⟨β, _⟩ => by ext; simp
      right_inv := fun x => by simp }
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_congr heq, Cardinal.mk_toType]
  exact hcard_le

lemma exists_gt_I (γ : I.{u}) : ∃ δ : I.{u}, γ < δ := by
  by_contra h
  have hle : ∀ δ : I.{u}, δ ≤ γ := fun δ => le_of_not_gt (fun hlt => h ⟨δ, hlt⟩)
  have : Countable { β : I.{u} // β < γ } := countable_Iio_I γ
  let f : I.{u} → Option { β : I.{u} // β < γ } := fun β =>
    if hlt : β < γ then some ⟨β, hlt⟩ else none
  have hinj : Function.Injective f := by
    intro β₁ β₂ heq
    by_cases h1 : β₁ < γ <;> by_cases h2 : β₂ < γ
    · simp only [f, dif_pos h1, dif_pos h2, Option.some.injEq, Subtype.mk.injEq] at heq
      exact heq
    · simp [f, dif_pos h1, dif_neg h2] at heq
    · simp [f, dif_neg h1, dif_pos h2] at heq
    · have he1 : β₁ = γ := le_antisymm (hle β₁) (not_lt.mp h1)
      have he2 : β₂ = γ := le_antisymm (hle β₂) (not_lt.mp h2)
      exact he1.trans he2.symm
  have hcnt : Countable (I.{u}) := hinj.countable
  have hcard : Cardinal.mk (I.{u}) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
  rw [card_I] at hcard
  exact not_lt_of_ge hcard Cardinal.aleph0_lt_aleph_one

lemma exists_strict_upper_I {k : ℕ} (f : Fin k → I.{u}) : ∃ γ : I.{u}, ∀ i, f i < γ := by
  induction k with
  | zero =>
    have hne : Nonempty (I.{u}) := by
      by_contra h
      have : IsEmpty (I.{u}) := not_nonempty_iff.mp h
      have h0 : Cardinal.mk (I.{u}) = 0 := Cardinal.mk_eq_zero _
      rw [card_I] at h0
      exact absurd h0 (ne_of_gt (lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_aleph_one))
    exact ⟨Classical.arbitrary (I.{u}), fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨γ₁, hγ₁⟩ := ih (fun i => f i.castSucc)
    obtain ⟨γ₂, hγ₂⟩ := exists_gt_I (max γ₁ (f (Fin.last k)))
    refine ⟨γ₂, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact lt_of_le_of_lt (le_max_right _ _) hγ₂
    · exact lt_trans (hγ₁ j) (lt_of_le_of_lt (le_max_left _ _) hγ₂)

abbrev PNode : Type u := I.{u} × ℕ

def lexLt (u v : PNode.{u}) : Prop := Prod.Lex (· < ·) (· < ·) u v

lemma wf_lexLt : WellFounded (lexLt.{u}) :=
  WellFounded.prod_lex wellFounded_lt wellFounded_lt

lemma lexLt_irrefl (u : PNode.{u}) : ¬lexLt u u := by
  rcases u with ⟨a, n⟩
  rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma lexLt_asymm {u v : PNode.{u}} (h : lexLt u v) : ¬lexLt v u := by
  rcases u with ⟨a₁, n₁⟩
  rcases v with ⟨a₂, n₂⟩
  rintro (⟨_, _, h2⟩ | ⟨_, h2⟩)
  · rcases h with ⟨_, _, h1⟩ | ⟨_, _⟩
    · exact lt_asymm h1 h2
    · exact lt_irrefl _ h2
  · rcases h with ⟨_, _, h1⟩ | ⟨_, h1⟩
    · exact lt_irrefl _ h1
    · exact lt_asymm h1 h2

lemma lexLt_trans {u v w : PNode.{u}} (h1 : lexLt u v) (h2 : lexLt v w) : lexLt u w := by
  rcases u with ⟨a₁, n₁⟩
  rcases v with ⟨a₂, n₂⟩
  rcases w with ⟨a₃, n₃⟩
  rcases h1 with ⟨_, _, ha1⟩ | ⟨_, hn1⟩ <;> rcases h2 with ⟨_, _, ha2⟩ | ⟨_, hn2⟩
  · exact Prod.Lex.left _ _ (lt_trans ha1 ha2)
  · exact Prod.Lex.left _ _ ha1
  · exact Prod.Lex.left _ _ ha2
  · exact Prod.Lex.right _ (lt_trans hn1 hn2)

lemma lexLt_trichotomous (u v : PNode.{u}) : lexLt u v ∨ u = v ∨ lexLt v u := by
  rcases u with ⟨a₁, n₁⟩
  rcases v with ⟨a₂, n₂⟩
  rcases lt_trichotomy a₁ a₂ with h1 | rfl | h1
  · exact Or.inl (Prod.Lex.left _ _ h1)
  · rcases lt_trichotomy n₁ n₂ with h2 | rfl | h2
    · exact Or.inl (Prod.Lex.right _ h2)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Prod.Lex.right _ h2))
  · exact Or.inr (Or.inr (Prod.Lex.left _ _ h1))

lemma fst_le_of_lexLt {u v : PNode.{u}} (h : lexLt u v) : u.1 ≤ v.1 := by
  rcases u with ⟨a₁, n₁⟩
  rcases v with ⟨a₂, n₂⟩
  rcases h with ⟨_, _, ha⟩ | ⟨_, _⟩
  · exact le_of_lt ha
  · exact le_rfl

lemma countable_below_lex (v : PNode.{u}) : Countable { w : PNode.{u} // lexLt w v } := by
  have : Countable { β : I.{u} // β < v.1 } := countable_Iio_I v.1
  let f : { w : PNode.{u} // lexLt w v } → Option { β : I.{u} // β < v.1 } × ℕ := fun w =>
    if hlt : w.1.1 < v.1 then (some ⟨w.1.1, hlt⟩, w.1.2) else (none, w.1.2)
  have hinj : Function.Injective f := by
    intro w₁ w₂ heq
    have hle1 : w₁.1.1 ≤ v.1 := fst_le_of_lexLt w₁.2
    have hle2 : w₂.1.1 ≤ v.1 := fst_le_of_lexLt w₂.2
    by_cases h1 : w₁.1.1 < v.1 <;> by_cases h2 : w₂.1.1 < v.1
    · simp only [f, dif_pos h1, dif_pos h2, Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq] at heq
      exact Subtype.ext (Prod.ext heq.1 heq.2)
    · simp [f, dif_pos h1, dif_neg h2] at heq
    · simp [f, dif_neg h1, dif_pos h2] at heq
    · simp only [f, dif_neg h1, dif_neg h2, Prod.mk.injEq, true_and] at heq
      have he1 : w₁.1.1 = v.1 := le_antisymm hle1 (not_lt.mp h1)
      have he2 : w₂.1.1 = v.1 := le_antisymm hle2 (not_lt.mp h2)
      exact Subtype.ext (Prod.ext (he1.trans he2.symm) heq)
  exact hinj.countable

abbrev Below (γ : I.{u}) : Type u := { w : PNode.{u} // w.1 < γ }

lemma countable_Below (γ : I.{u}) : Countable (Below.{u} γ) := by
  have : Countable { β : I.{u} // β < γ } := countable_Iio_I γ
  let e : Below.{u} γ ≃ { β : I.{u} // β < γ } × ℕ :=
    { toFun := fun w => (⟨w.1.1, w.2⟩, w.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact e.injective.countable

abbrev Req (γ : I.{u}) : Type u := List (Below.{u} γ × ℕ)

noncomputable def enumReq (γ : I.{u}) : ℕ → Req.{u} γ :=
  haveI : Countable (Below.{u} γ) := countable_Below γ
  haveI : Nonempty (Req.{u} γ) := ⟨[]⟩
  Classical.choose (exists_surjective_nat (Req.{u} γ))

lemma enumReq_surjective (γ : I.{u}) : Function.Surjective (enumReq γ) := by
  have : Countable (Below.{u} γ) := countable_Below γ
  have : Nonempty (Req.{u} γ) := ⟨[]⟩
  exact Classical.choose_spec (exists_surjective_nat (Req.{u} γ))

noncomputable def rankBelow (v : PNode.{u}) : { w : PNode.{u} // lexLt w v } → ℕ :=
  haveI : Countable { w : PNode.{u} // lexLt w v } := countable_below_lex v
  Classical.choose (Countable.exists_injective_nat { w : PNode.{u} // lexLt w v })

lemma rankBelow_injective (v : PNode.{u}) : Function.Injective (rankBelow v) := by
  have : Countable { w : PNode.{u} // lexLt w v } := countable_below_lex v
  exact Classical.choose_spec (Countable.exists_injective_nat { w : PNode.{u} // lexLt w v })

def reqMax {γ : I.{u}} (req : List (Below.{u} γ × ℕ)) : ℕ :=
  (req.map Prod.snd).foldr max 0 + 1

lemma lt_reqMax {γ : I.{u}} {req : List (Below.{u} γ × ℕ)} {p : Below.{u} γ × ℕ} (hp : p ∈ req) :
    p.2 < reqMax req := by
  have hle : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih ht) (le_max_right _ _)
  exact Nat.lt_succ_of_le (hle (req.map Prod.snd) p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩))

noncomputable def colHalf : ∀ v : PNode.{u}, { w : PNode.{u} // lexLt w v } → ℕ :=
  wf_lexLt.fix fun v ih =>
    let req := enumReq v.1 v.2
    let alreadyCol (u₁ u₂ : PNode.{u}) (h₁ : lexLt u₁ v) (h₂ : lexLt u₂ v) : ℕ :=
      if h : lexLt u₁ u₂ then ih u₂ h₂ ⟨u₁, h⟩
      else if h : lexLt u₂ u₁ then ih u₁ h₁ ⟨u₂, h⟩
      else 0
    let isGood : Prop :=
      (req.map Prod.fst).Nodup ∧
      ∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 ≠ p₂.1 →
        ¬(p₁.2 = p₂.2 ∧
          alreadyCol p₁.1.1 p₂.1.1 (Prod.Lex.left _ _ p₁.1.2) (Prod.Lex.left _ _ p₂.1.2) = p₁.2)
    fun w =>
      if _ : isGood then
        match req.find? (fun p => decide (p.1.1 = w.1)) with
        | some p => p.2
        | none => reqMax req + rankBelow v w
      else
        rankBelow v w

noncomputable def colSym (u v : PNode.{u}) : ℕ :=
  if h : lexLt u v then colHalf v ⟨u, h⟩
  else if h : lexLt v u then colHalf u ⟨v, h⟩
  else 0

lemma colSym_symm (u v : PNode.{u}) : colSym u v = colSym v u := by
  by_cases h1 : lexLt u v
  · have h2 : ¬lexLt v u := lexLt_asymm h1
    simp [colSym, h1, h2]
  · by_cases h2 : lexLt v u
    · simp [colSym, h1, h2]
    · simp [colSym, h1, h2]

lemma colSym_eq_of_lexLt {u v : PNode.{u}} (h : lexLt u v) : colSym u v = colHalf v ⟨u, h⟩ := by
  simp [colSym, h]

lemma colHalf_unfold (v : PNode.{u}) (w : { w : PNode.{u} // lexLt w v }) :
    colHalf v w =
      let req := enumReq v.1 v.2
      let isGood : Prop :=
        (req.map Prod.fst).Nodup ∧
        ∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 ≠ p₂.1 →
          ¬(p₁.2 = p₂.2 ∧ colSym p₁.1.1 p₂.1.1 = p₁.2)
      if _ : isGood then
        match req.find? (fun p => decide (p.1.1 = w.1)) with
        | some p => p.2
        | none => reqMax req + rankBelow v w
      else
        rankBelow v w := by
  conv_lhs => rw [colHalf, WellFounded.fix_eq]
  rfl

lemma colSym_triFree_ordered {u₁ u₂ v : PNode.{u}} (h₁ : lexLt u₁ v) (h₂ : lexLt u₂ v)
    (hne : u₁ ≠ u₂) : ¬(colSym v u₁ = colSym v u₂ ∧ colSym v u₂ = colSym u₁ u₂) := by
  rw [colSym_symm v u₁, colSym_symm v u₂, colSym_eq_of_lexLt h₁, colSym_eq_of_lexLt h₂]
  rw [colHalf_unfold v ⟨u₁, h₁⟩, colHalf_unfold v ⟨u₂, h₂⟩]
  dsimp only
  set req := enumReq v.1 v.2
  set isGood : Prop :=
    (req.map Prod.fst).Nodup ∧
    ∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 ≠ p₂.1 → ¬(p₁.2 = p₂.2 ∧ colSym p₁.1.1 p₂.1.1 = p₁.2)
  by_cases hg : isGood
  · rw [dif_pos hg, dif_pos hg]
    cases hf1 : req.find? (fun p => decide (p.1.1 = u₁)) with
    | none =>
      cases hf2 : req.find? (fun p => decide (p.1.1 = u₂)) with
      | none =>
        rintro ⟨heq, _⟩
        have hr : rankBelow v ⟨u₁, h₁⟩ = rankBelow v ⟨u₂, h₂⟩ := Nat.add_left_cancel heq
        have hsub := rankBelow_injective v hr
        exact hne (congrArg Subtype.val hsub)
      | some p₂ =>
        rintro ⟨heq, _⟩
        change reqMax req + rankBelow v ⟨u₁, h₁⟩ = p₂.2 at heq
        have hp₂_mem : p₂ ∈ req := List.mem_of_find?_eq_some hf2
        have hlt : p₂.2 < reqMax req := lt_reqMax hp₂_mem
        omega
    | some p₁ =>
      cases hf2 : req.find? (fun p => decide (p.1.1 = u₂)) with
      | none =>
        rintro ⟨heq, _⟩
        change p₁.2 = reqMax req + rankBelow v ⟨u₂, h₂⟩ at heq
        have hp₁_mem : p₁ ∈ req := List.mem_of_find?_eq_some hf1
        have hlt : p₁.2 < reqMax req := lt_reqMax hp₁_mem
        omega
      | some p₂ =>
        rintro ⟨heq, htri⟩
        change p₁.2 = p₂.2 at heq
        change p₂.2 = colSym u₁ u₂ at htri
        have hp₁_mem : p₁ ∈ req := List.mem_of_find?_eq_some hf1
        have hp₂_mem : p₂ ∈ req := List.mem_of_find?_eq_some hf2
        have hdec1 : decide (p₁.1.1 = u₁) = true :=
          List.find?_some (p := fun (p : Below.{u} v.1 × ℕ) => decide (p.1.1 = u₁)) hf1
        have hdec2 : decide (p₂.1.1 = u₂) = true :=
          List.find?_some (p := fun (p : Below.{u} v.1 × ℕ) => decide (p.1.1 = u₂)) hf2
        have hp₁_val : p₁.1.1 = u₁ := of_decide_eq_true hdec1
        have hp₂_val : p₂.1.1 = u₂ := of_decide_eq_true hdec2
        have hp_ne : p₁.1 ≠ p₂.1 := fun h => hne (by rw [← hp₁_val, ← hp₂_val, h])
        exact hg.2 p₁ hp₁_mem p₂ hp₂_mem hp_ne ⟨heq, by rw [hp₁_val, hp₂_val, ← htri, heq]⟩
  · rw [dif_neg hg, dif_neg hg]
    rintro ⟨heq, _⟩
    exact hne (congrArg Subtype.val (rankBelow_injective v heq))

lemma colSym_triFree {u₁ u₂ u₃ : PNode.{u}} (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h13 : u₁ ≠ u₃) :
    ¬(colSym u₁ u₂ = colSym u₂ u₃ ∧ colSym u₂ u₃ = colSym u₁ u₃) := by
  rintro ⟨hA, hB⟩
  rcases lexLt_trichotomous u₁ u₂ with h12lt | rfl | h21lt
  · rcases lexLt_trichotomous u₂ u₃ with h23lt | rfl | h32lt
    · have h13lt : lexLt u₁ u₃ := lexLt_trans h12lt h23lt
      exact colSym_triFree_ordered h13lt h23lt h12
        ⟨by rw [colSym_symm u₃ u₁, colSym_symm u₃ u₂, hB],
         by rw [colSym_symm u₃ u₂, hA]⟩
    · exact h23 rfl
    · exact colSym_triFree_ordered h12lt h32lt h13
        ⟨by rw [colSym_symm u₂ u₁, hA], by rw [hB]⟩
  · exact h12 rfl
  · rcases lexLt_trichotomous u₁ u₃ with h13lt | rfl | h31lt
    · have h23lt : lexLt u₂ u₃ := lexLt_trans h21lt h13lt
      exact colSym_triFree_ordered h23lt h13lt h12.symm
        ⟨by rw [colSym_symm u₃ u₂, colSym_symm u₃ u₁, hB],
         by rw [colSym_symm u₃ u₁, ← hB, ← hA, colSym_symm u₁ u₂]⟩
    · exact h13 rfl
    · exact colSym_triFree_ordered h21lt h31lt h23
        ⟨by rw [hA, hB], by rw [← hB, colSym_symm u₂ u₃]⟩

lemma colSym_ext {k : ℕ} (a : Fin k → PNode.{u}) (q : Fin k → ℕ)
    (hinj : ∀ i j, i ≠ j → a i ≠ a j)
    (htri : ∀ i j, i ≠ j → ¬(q i = q j ∧ colSym (a i) (a j) = q i)) :
    ∃ b : PNode.{u}, (∀ i, b ≠ a i) ∧ (∀ i, colSym b (a i) = q i) := by
  obtain ⟨γ, hγ⟩ := exists_strict_upper_I (fun i => (a i).1)
  let req : Req.{u} γ := List.ofFn (fun i : Fin k => (⟨a i, hγ i⟩, q i))
  obtain ⟨n, hn⟩ := enumReq_surjective γ req
  let b : PNode.{u} := (γ, n)
  have hlt : ∀ i : Fin k, lexLt (a i) b := fun i => Prod.Lex.left _ _ (hγ i)
  have hgood : (req.map Prod.fst).Nodup ∧
      ∀ p₁ ∈ req, ∀ p₂ ∈ req, p₁.1 ≠ p₂.1 → ¬(p₁.2 = p₂.2 ∧ colSym p₁.1.1 p₂.1.1 = p₁.2) := by
    refine ⟨?_, ?_⟩
    · rw [List.map_ofFn, List.nodup_ofFn]
      intro i j heq
      by_contra hne
      exact hinj i j hne (congrArg Subtype.val heq)
    · intro p₁ hp₁ p₂ hp₂ hne
      rw [List.mem_ofFn] at hp₁ hp₂
      rcases hp₁ with ⟨i, rfl⟩
      rcases hp₂ with ⟨j, rfl⟩
      have hij : i ≠ j := fun h => hne (by rw [h])
      exact htri i j hij
  refine ⟨b, ?_, ?_⟩
  · intro i heq
    exact lexLt_irrefl (a i) (heq ▸ hlt i)
  · intro i
    rw [colSym_symm b (a i), colSym_eq_of_lexLt (hlt i), colHalf_unfold b ⟨a i, hlt i⟩]
    dsimp only [b]
    rw [hn, dif_pos hgood]
    have hmem : (⟨a i, hγ i⟩, q i) ∈ req := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hne_none : req.find? (fun p => decide (p.1.1 = a i)) ≠ none := by
      intro hnone
      have hff := List.find?_eq_none.mp hnone (⟨a i, hγ i⟩, q i) hmem
      simp at hff
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne_none
    rw [hp]
    have hp_mem : p ∈ req := List.mem_of_find?_eq_some hp
    have hdec : decide (p.1.1 = a i) = true :=
      List.find?_some (p := fun (p : Below.{u} γ × ℕ) => decide (p.1.1 = a i)) hp
    have hp_val : p.1.1 = a i := of_decide_eq_true hdec
    rw [List.mem_ofFn] at hp_mem
    rcases hp_mem with ⟨j, rfl⟩
    have hij : j = i := by
      by_contra hne
      exact hinj j i hne hp_val
    simp [hij]

abbrev BigM : Type u := PNode.{u} ⊕ ULift.{u} ℕ

noncomputable instance instStructureBigM : L.Structure (BigM.{u}) where
  funMap {n} f v :=
    match n, f with
    | 2, PUnit.unit =>
      match v 0, v 1 with
      | Sum.inl x, Sum.inl y =>
        if x ≠ y then Sum.inr (ULift.up (colSym x y)) else Sum.inl x
      | a, _ => a
    | 0, f => f.elim
    | 1, f => f.elim
    | _ + 3, f => f.elim
  RelMap {n} r v :=
    match n, r with
    | 1, ULift.up true => (v 0).isLeft
    | 1, ULift.up false => (v 0).isRight
    | 0, r => r.elim
    | _ + 2, r => r.elim

@[simp] lemma BigM_isP_inl (x : PNode.{u}) : isP (M := BigM.{u}) (Sum.inl x) := rfl
@[simp] lemma BigM_isP_inr (q : ULift.{u} ℕ) : ¬isP (M := BigM.{u}) (Sum.inr q) := Bool.noConfusion
@[simp] lemma BigM_isQ_inl (x : PNode.{u}) : ¬isQ (M := BigM.{u}) (Sum.inl x) := Bool.noConfusion
@[simp] lemma BigM_isQ_inr (q : ULift.{u} ℕ) : isQ (M := BigM.{u}) (Sum.inr q) := rfl

lemma BigM_col_inl_inl (x y : PNode.{u}) :
    col (M := BigM.{u}) (Sum.inl x) (Sum.inl y) =
      if x ≠ y then Sum.inr (ULift.up (colSym x y)) else Sum.inl x := rfl

lemma BigM_col_inl_inr (x : PNode.{u}) (q : ULift.{u} ℕ) :
    col (M := BigM.{u}) (Sum.inl x) (Sum.inr q) = Sum.inl x := rfl

lemma BigM_col_inr (q : ULift.{u} ℕ) (z : BigM.{u}) :
    col (M := BigM.{u}) (Sum.inr q) z = Sum.inr q := rfl

lemma isGoodModel_BigM : IsGoodModel (BigM.{u}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x | q)
    · exact ⟨Or.inl (BigM_isP_inl x), fun ⟨_, hQ⟩ => BigM_isQ_inl x hQ⟩
    · exact ⟨Or.inr (BigM_isQ_inr q), fun ⟨hP, _⟩ => BigM_isP_inr q hP⟩
  · rintro (x | q₁) (y | q₂) hx hy hne
    · have hne' : x ≠ y := fun h => hne (congrArg Sum.inl h)
      have hne'' : y ≠ x := hne'.symm
      rw [BigM_col_inl_inl, BigM_col_inl_inl, if_pos hne', if_pos hne'', colSym_symm]
      exact ⟨BigM_isQ_inr _, rfl⟩
    · exact absurd hy (BigM_isP_inr q₂)
    · exact absurd hx (BigM_isP_inr q₁)
    · exact absurd hx (BigM_isP_inr q₁)
  · rintro (x | q₁) (y | q₂) hnot
    · have heq : x = y := by
        by_contra hne
        exact hnot ⟨BigM_isP_inl x, BigM_isP_inl y, fun h => hne (Sum.inl.inj h)⟩
      rw [BigM_col_inl_inl, if_neg (not_not.mpr heq)]
    · exact BigM_col_inl_inr x q₂
    · exact BigM_col_inr q₁ (Sum.inl y)
    · exact BigM_col_inr q₁ (Sum.inr q₂)
  · rintro (x | q₁) (y | q₂) (z | q₃) hx hy hz hxy hyz hxz
    · have hxy' : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      have hyz' : y ≠ z := fun h => hyz (congrArg Sum.inl h)
      have hxz' : x ≠ z := fun h => hxz (congrArg Sum.inl h)
      rw [BigM_col_inl_inl, BigM_col_inl_inl, BigM_col_inl_inl,
        if_pos hxy', if_pos hyz', if_pos hxz']
      rintro ⟨h1, h2⟩
      exact colSym_triFree hxy' hyz' hxz'
        ⟨ULift.up.inj (Sum.inr.inj h1), ULift.up.inj (Sum.inr.inj h2)⟩
    all_goals first | exact absurd hx (BigM_isP_inr _) | exact absurd hy (BigM_isP_inr _) | exact absurd hz (BigM_isP_inr _)
  · intro n qs
    let s : Finset ℕ := Finset.univ.image (fun i : Fin n =>
      match qs i with
      | Sum.inr m => m.down
      | Sum.inl _ => 0)
    let m : ℕ := s.sup id + 1
    refine ⟨Sum.inr (ULift.up m), BigM_isQ_inr _, fun i heq => ?_⟩
    cases hq : qs i with
    | inl _ => simp [hq] at heq
    | inr r =>
      have hm : m = r.down := congrArg ULift.down (by simpa [hq] using heq)
      have hle : r.down ≤ s.sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hq]⟩)
      omega
  · intro k a q ha hinj hq htri
    have ha' : ∀ i, ∃ x : PNode.{u}, a i = Sum.inl x := by
      intro i
      cases hi : a i with
      | inl x => exact ⟨x, rfl⟩
      | inr r => exact absurd (hi ▸ ha i) (BigM_isP_inr r)
    have hq' : ∀ i, ∃ m : ℕ, q i = Sum.inr (ULift.up m) := by
      intro i
      cases hi : q i with
      | inl x => exact absurd (hi ▸ hq i) (BigM_isQ_inl x)
      | inr m => exact ⟨m.down, by cases m; rfl⟩
    let aP : Fin k → PNode.{u} := fun i => Classical.choose (ha' i)
    let qN : Fin k → ℕ := fun i => Classical.choose (hq' i)
    have haP : ∀ i, a i = Sum.inl (aP i) := fun i => Classical.choose_spec (ha' i)
    have hqN : ∀ i, q i = Sum.inr (ULift.up (qN i)) := fun i => Classical.choose_spec (hq' i)
    have hinjP : ∀ i j, i ≠ j → aP i ≠ aP j := fun i j hij heq =>
      hinj i j hij (by rw [haP i, haP j, heq])
    have htriP : ∀ i j, i ≠ j → ¬(qN i = qN j ∧ colSym (aP i) (aP j) = qN i) := by
      intro i j hij ⟨hqij, hcolij⟩
      apply htri i j hij
      rw [haP i, haP j, hqN i, hqN j, BigM_col_inl_inl, if_pos (hinjP i j hij), hcolij, hqij]
      exact ⟨rfl, rfl⟩
    obtain ⟨b, hbne, hbcol⟩ := colSym_ext aP qN hinjP htriP
    refine ⟨Sum.inl b, BigM_isP_inl b, fun i => ?_, fun i => ?_⟩
    · rw [haP i]; exact fun h => hbne i (Sum.inl.inj h)
    · rw [haP i, hqN i, BigM_col_inl_inl, if_pos (hbne i), hbcol i]

lemma not_card_P_le_Q_BigM :
    ¬ (Cardinal.mk (extension (L := L) (M := BigM.{u}) P_rel) ≤
       Cardinal.mk (extension (L := L) (M := BigM.{u}) Q_rel)) := by
  have hQ_eq : Cardinal.mk (extension (L := L) (M := BigM.{u}) Q_rel) = Cardinal.aleph0 := by
    let e : extension (L := L) (M := BigM.{u}) Q_rel ≃ ULift.{u} ℕ :=
      { toFun := fun x =>
          match h : x.1 with
          | Sum.inr m => m
          | Sum.inl y => False.elim (BigM_isQ_inl y (h ▸ x.2))
        invFun := fun m => ⟨Sum.inr m, BigM_isQ_inr m⟩
        left_inv := fun ⟨x, hx⟩ => by
          cases x with
          | inl y => exact False.elim (BigM_isQ_inl y hx)
          | inr m => rfl
        right_inv := fun m => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  have hP_ge : Cardinal.aleph.{u} 1 ≤ Cardinal.mk (extension (L := L) (M := BigM.{u}) P_rel) := by
    rw [← card_I]
    refine Cardinal.mk_le_of_injective (f := fun γ : I.{u} =>
      (⟨Sum.inl (γ, 0), BigM_isP_inl (γ, 0)⟩ : extension (L := L) (M := BigM.{u}) P_rel)) ?_
    intro γ₁ γ₂ h
    have hval : (Sum.inl (γ₁, 0) : BigM.{u}) = Sum.inl (γ₂, 0) := congrArg Subtype.val h
    exact (Prod.mk.inj (Sum.inl.inj hval)).1
  intro hle
  rw [hQ_eq] at hle
  exact not_lt_of_ge (hP_ge.trans hle) Cardinal.aleph0_lt_aleph_one

end ModelConstruction

end OMA.Disproof_mo_419983

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419983.main) := by
  intro hmain
  have hM : OMA.Disproof_mo_419983.BigM ⊨ OMA.Disproof_mo_419983.T :=
    (OMA.Disproof_mo_419983.model_T_iff _).mpr OMA.Disproof_mo_419983.isGoodModel_BigM
  have hle := hmain
    OMA.Disproof_mo_419983.L
    OMA.Disproof_mo_419983.T
    OMA.Disproof_mo_419983.P_rel
    OMA.Disproof_mo_419983.Q_rel
    OMA.Disproof_mo_419983.boundedOver_T
    (fun M _ hmod =>
      have hG := (OMA.Disproof_mo_419983.model_T_iff M).mp hmod
      ⟨OMA.Disproof_mo_419983.infinite_Q hG, OMA.Disproof_mo_419983.stablyEmbedded_Q hG⟩)
    OMA.Disproof_mo_419983.BigM
  exact OMA.Disproof_mo_419983.not_card_P_le_Q_BigM hle

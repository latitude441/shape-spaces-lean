/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Facet3.Main
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.PerClass.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A WEAKER CORE, FOR CAPS THAT LIE IN ONE ROW BAND. `WCore` is the structure `PT4.Per.Core` with a weaker condition `sep`: two different caps have no holes at one column in rows with distance at most 1, and no holes in one row at neighbouring columns. So two caps may have holes in the same rows if there is a column between them. `wcore_facet`: the classes of a weak core with one list of vertices that is a cell with a prescribed shape.
The condition of the engine (`Grid.nb`) asks that two caps have no holes at neighbouring cells; neighbouring cells have the same column or the same row. The same column: the first part of `sep`. The same row: the two columns are neighbours as names, because each name is a column.

Notes on the statements. For all weak cores.

=== STATEMENTS
* WCore, input : A weak core (`WCore`) is a core in which two different caps may have holes in the same rows if there is a column between them. Each weak core is an input of the general engine (`WCore.input`), and the theorem on a marked facet holds for weak cores.
-/

/-! # Facet lists: weak

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Per

namespace PT4.Fp

/-- the weak core -/
structure WCore {Λ Y ι : Type} [Fintype Λ] (N1 M1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) : Prop where
  nm : Names N1 pl ξ
  sys : ∀ y, Sys0 N1 M1 (XF (ξ y)) (C y)
  same : ∀ y y' i τ, ∀ z : ℕ, ((C y i).F (cv (ξ y) τ) z < 0 ↔ (C y' i).F (cv (ξ y') τ) z < 0) ∧ ((C y i).F (cv (ξ y) τ) z = 0 ↔ (C y' i).F (cv (ξ y') τ) z = 0)
  box : ∀ y i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z < 0 → 0 < cv (ξ y) τ ∧ cv (ξ y) τ ≤ N1 - 1 ∧ 1 ≤ z ∧ z + 1 ≤ M1
  sep : ∀ y i j τ τ', ∀ z z' : ℕ, (C y i).F (cv (ξ y) τ) z < 0 → (C y j).F (cv (ξ y) τ') z' < 0 → ((τ = τ' ∧ z ≤ z' + 1 ∧ z' ≤ z + 1) ∨ (z = z' ∧ (Nxt N1 (ξ y) τ τ' ∨ Nxt N1 (ξ y) τ' τ))) → i = j
  inj : ∀ y y', (∀ a, ξ y a = ξ y' a) → y = y'
  rigid : ∀ (y : Y) (B : ℕ ⊕ Λ → ℝ × ℝ), (∀ m : ℕ, m ≤ N1 + 100 → B (.inl m) = pt (m : ℝ)) → Cvx N1 (ξ y) B → (∀ i, CapOK M1 (C y i) (ξ y) B) → ∃ y', ∀ a, B (.inr a) = pt (ξ y' a)

variable {Λ Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

theorem WCore.grid (h : WCore N1 M1 pl ξ C) (y : Y) : Grid (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) := by
  have hc := h.nm.card y
  have hg := h.nm.good y
  have n := h.nm.nn_eq y
  have hA := h.sys y
  have name := fun {t : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) => h.nm.col_name y ht
  have nex := fun {t : ℕ} (ht : t + 1 < N1 + Fintype.card Λ + 100 + 1) => h.nm.next y ht
  have f0 := h.nm.first y
  have nx : ∀ {t : ℕ}, t + 1 < N1 + Fintype.card Λ + 100 + 1 → ∀ {τ τ'}, In N1 τ → In N1 τ' → col N1 (XF (ξ y)) t = cv (ξ y) τ → col N1 (XF (ξ y)) (t + 1) = cv (ξ y) τ' → Nxt N1 (ξ y) τ τ' := by
    intro t ht τ τ' i1 i2 e1 e2
    refine ⟨i1, i2, by rw [← e1, ← e2]; exact col_mono hg (by omega) (by rw [n]; exact ht), fun q hq ⟨q1, q2⟩ => ?_⟩
    obtain ⟨s, s1, s2⟩ := h.nm.col_of y hq
    rw [← e1, ← s2] at q1
    rw [← e2, ← s2] at q2
    have c1 := (col_lt_iff hg (by rw [n]; omega) (by rw [n]; exact s1)).1 q1
    have c2 := (col_lt_iff hg (by rw [n]; exact s1) (by rw [n]; exact ht)).1 q2
    omega
  have odx : ∀ {t : ℕ}, t < N1 + Fintype.card Λ + 100 + 1 → Od (xi (col N1 (XF (ξ y)) t)) := by
    intro t ht; obtain ⟨τ, -, e⟩ := name ht; rw [e]; exact h.nm.od_xi y τ
  -- holes of the system
  have bx : ∀ i {t r : ℕ}, t < N1 + Fintype.card Λ + 100 + 1 → (C y i).F (col N1 (XF (ξ y)) t) r < 0 → 1 ≤ xi (col N1 (XF (ξ y)) t) ∧ xi (col N1 (XF (ξ y)) t) + 2 ≤ 2 * N1 ∧ 1 ≤ r ∧ r + 1 ≤ M1 := by
    intro i t r ht hh
    obtain ⟨τ, -, e⟩ := name ht
    rw [e] at hh ⊢
    obtain ⟨b1, b2, b3, b4⟩ := h.box y i τ r hh
    have c1 := (gt_iff_xi (cv (ξ y) τ) 0).1 (by push_cast; exact b1)
    have c2 := (le_iff_xi (cv (ξ y) τ) (N1 - 1)).1 (by push_cast; exact b2)
    omega
  have inn : ∀ (κ : Kap ι N1 M1 (XF (ξ y))) {t r : ℕ}, t < nn N1 (XF (ξ y)) → (EE N1 M1 (XF (ξ y)).card (XF (ξ y)) (C y) κ).F (col N1 (XF (ξ y)) t) r < 0 → 1 ≤ t ∧ t + 1 < nn N1 (XF (ξ y)) ∧ 1 ≤ r ∧ r + 1 < mm M1 := by
    intro κ t r ht hh
    have ce := cell hg ht
    have f1 : t = 0 → xi (col N1 (XF (ξ y)) t) = 0 := fun e => by rw [e, f0]; have := xi_int 0; push_cast at this; exact this
    have ht' := ht
    rw [n] at ht'
    simp only [nn, mm] at ht ⊢
    rcases κ with i | d
    · have b := bx i ht' hh
      unfold Cl at ce
      have : t ≠ 0 := fun e => by have := f1 e; omega
      omega
    · have b := bord ce (fun e => by rw [f1 (by omega)]) ((c0_signs hg d.2 (by simpa only [nn] using ht) r).1 hh) d.2
      omega
  revert hc n name nex odx bx nx
  generalize Fintype.card Λ = c
  intro hc n name nex nx odx bx
  subst hc
  refine { hn := by omega, hm := by simp only [mm]; omega, hf := fun a b k k' => col_mono hg k k', hg := fun a b k _ => Nat.cast_lt.2 k, pos := fun κ => by rw [EE_cap]; exact cap_pos hA κ, nb0 := ?_, nb := ?_, bdA := ?_, bdB := ?_ }
  · intro κ κ' ne t r ht hr hh
    by_contra k
    rw [EE_cap] at hh k
    exact ne (disj hA κ κ' ht r hh (not_lt.1 k))
  · intro κ κ' ne t t' r r' ht ht' hr hr' a1 a2 b1 b2 e hh
    by_contra k
    rw [not_le] at k
    apply ne
    have nbr : Nb t (xi (col N1 (XF (ξ y)) t)) r t' (xi (col N1 (XF (ξ y)) t')) r' := by
      unfold Nb
      by_cases tt : t = t'
      · left; rw [tt]; omega
      · have e' : r = r' := e.resolve_left tt
        rcases Nat.lt_or_ge t t' with q | q
        · right; left
          have s : t' = t + 1 := by omega
          subst s
          have := nex ht'
          omega
        · right; right
          have s : t = t' + 1 := by omega
          subst s
          have := nex ht
          omega
    have ce := cell hg ht
    have ce' := cell hg ht'
    have od := odx ht
    have od' := odx ht'
    rcases κ with i | d <;> rcases κ' with j | d'
    · obtain ⟨τ, i1, e1⟩ := name ht
      obtain ⟨τ', i2, e2⟩ := name ht'
      have hh1 : (C y i).F (col N1 (XF (ξ y)) t) r < 0 := hh
      have k1 : (C y j).F (col N1 (XF (ξ y)) t') r' < 0 := k
      rw [e1] at hh1; rw [e2] at k1
      refine congrArg Sum.inl (h.sep y i j τ τ' r r' hh1 k1 ?_)
      rcases Nat.lt_trichotomy t t' with q | q | q
      · right
        have s : t' = t + 1 := by omega
        subst s
        exact ⟨e.resolve_left (by omega), Or.inl (nx ht' i1 i2 e1 e2)⟩
      · left; subst q
        exact ⟨h.nm.cv_inj y (e1.symm.trans e2), b1, b2⟩
      · right
        have s : t = t' + 1 := by omega
        subst s
        exact ⟨e.resolve_left (by omega), Or.inr (nx ht i2 i1 e2 e1)⟩
    · exfalso
      have b := bx i ht hh
      have o := hol_out ce' ((c0_signs hg d'.2 ht' r').1 k)
      unfold Nb at nbr; omega
    · exfalso
      have b := bx j ht' k
      have o := hol_out ce ((c0_signs hg d.2 ht r).1 hh)
      unfold Nb at nbr; omega
    · exact congrArg Sum.inr (Subtype.ext (sep1 ce ce' od od' nbr ((c0_signs hg d.2 ht r).1 hh) (rf_of hh) ((c0_signs hg d'.2 ht' r').1 k) (rf_of k)))
  · intro κ r hr
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (t := 0) (by simp only [nn]; omega) k; omega
    · have := inn κ (t := N1 + (XF (ξ y)).card + 100 + 1 - 1) (by simp only [nn]; omega) k; simp only [nn] at this; omega
  · intro κ t ht
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (r := 0) ht k; omega
    · have := inn κ (r := mm M1 - 1) ht k; omega

theorem WCore.same' (h : WCore N1 M1 pl ξ C) (y y' : Y) : Same (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (col N1 (XF (ξ y'))) (fun k => (k : ℝ))
    (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (C y')) := by
  intro κ t r ht hr
  obtain ⟨τ, -, e, e'⟩ := h.nm.col_tau y y' ht
  rcases κ with i | d
  · show ((C y i).F (col N1 (XF (ξ y)) t) r < 0 ↔ (C y' i).F (col N1 (XF (ξ y')) t) r < 0) ∧ ((C y i).F (col N1 (XF (ξ y)) t) r = 0 ↔ (C y' i).F (col N1 (XF (ξ y')) t) r = 0)
    rw [e, e']; exact h.same y y' i τ r
  · exact c0_same (h.nm.good y) (h.nm.good y') (by rw [h.nm.card, h.nm.card]) (by rw [h.nm.nn_eq]; exact ht) (by rw [e, e']; exact h.nm.xi_same y y' τ) (by rw [h.nm.card]; exact d.2) r

theorem WCore.input (h : WCore N1 M1 pl ξ C) : PT4.Eng.Input N1 M1 (Fintype.card Λ) (fun y => XF (ξ y)) C where
  sys := h.sys
  card := h.nm.card
  grid := h.grid
  same := h.same'
  big := by
    intro y x hx
    obtain ⟨a, rfl⟩ := mem_XF.1 hx
    have h3 : (4 : ℝ) ≤ pl a := by exact_mod_cast (h.nm.pl4 a).1
    linarith [(h.nm.bd y a).1]
  inj := by
    intro y y' e
    refine h.inj y y' fun a => ?_
    obtain ⟨t, h1, h2⟩ := h.nm.col_of y (τ := .inr a) trivial
    obtain ⟨τ, -, e1, e2⟩ := h.nm.col_tau y y' h1
    have : τ = .inr a := h.nm.cv_inj y (by rw [← e1, h2])
    have e' : XF (ξ y) = XF (ξ y') := e
    rw [this, ← e'] at e2
    exact h2.symm.trans e2
  rigid := by
    intro y a pa ha hc
    have hX := h.nm.card y
    have S0 := h.sys y
    have hg := h.nm.good y
    have n := h.nm.nn_eq y
    have val : ∀ t : ℕ, t < N1 + Fintype.card Λ + 100 + 1 → ((t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
    have rval : ∀ z : ℕ, z < mm M1 → ((z : ℕ) : ZMod (mm M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
    have idx : ∀ τ : ℕ ⊕ Λ, ∃ t : ZMod (N1 + Fintype.card Λ + 100 + 1), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ := by
      intro τ
      by_cases q : In N1 τ
      · obtain ⟨t, h1, h2⟩ := h.nm.col_of y q
        exact ⟨(t : ZMod _), fun _ => by rw [val t h1]; exact h2⟩
      · exact ⟨0, fun k => absurd k q⟩
    choose J hJ using idx
    have Ju : ∀ (t : ZMod (N1 + Fintype.card Λ + 100 + 1)) (τ : ℕ ⊕ Λ), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ → t = J τ := by
      intro t τ h1 h2
      apply ZMod.val_injective
      exact col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt _) (by rw [h2, hJ τ h1])
    have Jl : ∀ s t, In N1 s → In N1 t → (cv (ξ y) s < cv (ξ y) t ↔ (J s).val < (J t).val) := by
      intro s t h1 h2
      rw [← hJ s h1, ← hJ t h2]
      exact col_lt_iff hg (by rw [n]; exact ZMod.val_lt _) (by rw [n]; exact ZMod.val_lt _)
    have rimc : ∀ i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z = 0 → In N1 τ ∧ z < M1 := by
      intro i τ z e
      constructor
      · rcases τ with m | b
        · show m ≤ N1 + 100
          by_contra k
          have := S0.I1 i (m : ℝ) z (Or.inl (by exact_mod_cast (by omega : N1 ≤ m)))
          rw [show cv (ξ y) (.inl m) = (m : ℝ) from rfl] at e
          rw [e] at this; exact lt_irrefl _ this
        · trivial
      · by_contra k
        have := S0.I1 i (cv (ξ y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))
        rw [e] at this; exact lt_irrefl _ this
    suffices Q : ∃ y', ∀ b, (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) : ℕ ⊕ Λ → ℝ × ℝ) (.inr b) = pt (ξ y' b) by
      obtain ⟨y', hy'⟩ := Q
      refine ⟨y', fun t => ?_⟩
      obtain ⟨τ, i, e1, e2⟩ := h.nm.col_tau y y' (ZMod.val_lt t)
      rw [e2, Ju t τ i e1]
      rcases τ with m | b
      · exact ha _ m (hJ _ i)
      · exact hy' b
    refine h.rigid y _ ?_ ?_ ?_
    · intro m hm
      show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
      rw [if_pos hm]
      exact ha _ m (hJ _ hm)
    · -- the order
      have eB : ∀ τ, In N1 τ → (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) τ) = a (J τ) := by
        intro τ i
        rcases τ with m | b
        · show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
          exact if_pos i
        · rfl
      rintro s t ⟨h1, h2, h3, h4⟩
      have q := (Jl s t h1 h2).1 h3
      have b3 := ZMod.val_lt (J t)
      have vs : (J s + 1).val = (J s).val + 1 := by rw [puValSucc (by omega), ite_eq_left (by omega)]
      have succ : J t = J s + 1 := by
        apply ZMod.val_injective
        rw [vs]
        by_contra k
        obtain ⟨σ, i, e⟩ := h.nm.col_name y (ZMod.val_lt (J s + 1))
        have e3 := Ju _ σ i e
        refine h4 σ i ⟨(Jl s σ h1 i).2 ?_, (Jl σ t i h2).2 ?_⟩
        · rw [← e3, vs]; omega
        · rw [← e3, vs]; omega
      obtain ⟨u, v, w, hh⟩ := pa (J s)
      refine ⟨u, v, w, ?_, ?_, ?_⟩
      · simp only [eB s h1]; exact (hh _).2.2 (Or.inl rfl)
      · simp only [eB t h2]; exact (hh _).2.2 (Or.inr succ)
      · intro r i n1 n2
        simp only [eB r i]
        refine lt_of_le_of_ne (hh _).1 (fun q => ?_)
        have Jinj : ∀ s', In N1 s' → J r = J s' → r = s' := fun s' h1 e => h.nm.cv_inj y (by rw [← hJ r i, ← hJ s' h1, e])
        rcases (hh _).2.1 q.symm with q | q
        · exact n1 (Jinj s h1 q)
        · exact n2 (Jinj t h2 (q.trans succ.symm))
    · -- the caps
      intro i
      obtain ⟨f, g, hfg⟩ := hc i
      refine ⟨f, g, ?_, ?_⟩
      · intro τ z e
        obtain ⟨i1, i2⟩ := rimc i τ z e
        have zz : z < mm M1 := by simp only [mm]; omega
        have F0 : (C y i).F (col N1 (XF (ξ y)) (J τ).val) (((z : ℕ) : ZMod (mm M1)).val : ℝ) = 0 := by rw [rval z zz, hJ τ i1]; exact e
        have q := (hfg (J τ) (z : ZMod (mm M1)) (rim_okc S0 hX i _ _ F0)).2.2 F0
        rw [rval z zz] at q
        rcases τ with m | b
        · show PT4.Arith.aff f (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) + _ = 0
          rw [if_pos (show m ≤ N1 + 100 from i1)]; exact q
        · exact q
      · intro z hz
        have zz : z < mm M1 := by simp only [mm]; omega
        by_cases k : ∃ t, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) t (z : ZMod (mm M1)) ∧ (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) ≠ 0
        · obtain ⟨t, o, ne⟩ := k
          refine ⟨a t, fun e => ne ?_⟩
          have := (hfg t _ o).2.1 (by rw [rval z zz]; exact e)
          rwa [rval z zz] at this
        · exfalso
          -- the last column N1 + 100 is not on the rim, and a valid cell of the row off two columns exists
          have key : ∀ t : ZMod (N1 + Fintype.card Λ + 100 + 1), okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) t (z : ZMod (mm M1)) → (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) = 0 := fun t o => by_contra fun q => k ⟨t, o, q⟩
          obtain ⟨t1, o1, -, -⟩ := row_c S0 hX (z : ZMod (mm M1)) 0 0
          obtain ⟨t2, o2, n2, -⟩ := row_c S0 hX (z : ZMod (mm M1)) t1 t1
          obtain ⟨t3, o3, n3, n4⟩ := row_c S0 hX (z : ZMod (mm M1)) t1 t2
          have e1 := key t1 o1; have e2 := key t2 o2; have e3 := key t3 o3
          have cne : ∀ t t' : ZMod (N1 + Fintype.card Λ + 100 + 1), t ≠ t' → col N1 (XF (ξ y)) t.val - col N1 (XF (ξ y)) t'.val ≠ 0 := by
            intro t t' q e
            exact q (ZMod.val_injective _ (col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt t') (sub_eq_zero.1 e)))
          have la := (S0.ell i).1
          simp only [Ell.F] at e1 e2 e3
          have a12 := cne _ _ n2; have a13 := cne _ _ n3; have a23 := cne _ _ n4
          have s1 : (col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
            have : (C y i).la * ((col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e2 - e1
            exact (mul_eq_zero.1 this).resolve_left la.ne'
          have s2 : (col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
            have : (C y i).la * ((col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e3 - e1
            exact (mul_eq_zero.1 this).resolve_left la.ne'
          have s1' := (mul_eq_zero.1 s1).resolve_left a12
          have s2' := (mul_eq_zero.1 s2).resolve_left a13
          exact a23 (by linarith)

end PT4.Fp

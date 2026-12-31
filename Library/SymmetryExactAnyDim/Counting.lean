/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.HostRigid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Most columns of one host cannot go to names that are not columns.
Let P be the pair of the row coordinates (3 and 4) of the image of a vector of the column plane. If P = 0, then each image of a column has no row coordinates, so it is a column, a vector (0, e_j) or a vector (1, -e_j); the last two are at most 2 r, and n - L - 2 r >= 3. If P is not 0, then P is 0 at most at two columns. Each other column goes to a name that is not a column, or it is one of the at most L columns that are not known; take these images as further names. Then `colsB` says that each column goes to a column, so P is 0 at each column, a contradiction.

Notes on the statements. No cited theorem.

=== STATEMENTS
* h2 : Most columns of one host cannot go to names that are not columns.
-/

/-! # Symmetry exact any dim: counting

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fdm.W.Sy

open PT4.Syd PT4.Syd.Wd PT4.Syd.Rw PT4.Dm PT4.Dm.W PT4.Fdm PT4.Fdm.W

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.Lay (lnk)

open PT4.Arith (pt Ell side)

open PT4.Cls (VV gvec gv)

open PT4.Fw (gw)

open PT4.Fb (th)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C} {Sg α κ : Type} {n m a0 c0 : ℕ} {fc : Sg → ℕ → ℝ} {gg : ℕ → ℝ} {E : Sg → κ → Ell}
  {ok : ZMod n → ZMod m → Prop} {xm : Sg → α → ℝ} {Q : ℕ} {g : Sg → C → FF r} {Bw N1 M1 c : ℕ} {ι0 : Type} {X : Sg → Finset ℝ} {C' : Sg → ι0 → Ell} {β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ} {a δ1 δ2 : ℝ} {ha : 0 < a}

theorem h2 [Finite J] [Finite C] [Finite κ] [Finite ι0] (w : Wide Bw n m fc gg E ok N1 M1 c ι0 X C' β a δ1 δ2 ha) (L : ℕ) (hB : Nat.card (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)) + L ≤ Bw) (M : MovFam n m fc gg E ok xm Q) (H : ∀ s, PT4.Fdm.W.Mb d A W Δ B q (g s) n m a0 c0 (fc s) gg (E s) ok)
    (θ : FF r ≃ₗ[ℝ] EV (r + 5)) {x : Sg → Ix n m κ r (Kp r J ⊕ C) → EV (r + 5)} (hx : ∀ s u, x s u = θ (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u))
    (s s' : Sg) (Ψ : EV (r + 5) ≃ₗ[ℝ] EV (r + 5)) (T : Finset (Fin n)) (τ : Fin n → Ix n m κ r (Kp r J ⊕ C)) (l : Fin n → ℝ) (hT : n ≤ T.card + L) (inj : Set.InjOn τ T)
    (hΨ : ∀ t ∈ T, 0 < l t ∧ Ψ (x s (.v (t.val : ZMod n))) = l t • x s' (τ t)) :
    ∃ t1 ∈ T, ∃ t2 ∈ T, ∃ t3 ∈ T, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ τ t1 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) ∧ τ t2 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) ∧ τ t3 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) := by
  classical
  let _ := Fintype.ofFinite ι0
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite C
  have hn : NeZero n := ⟨by have := w.neq; omega⟩
  have neq := w.neq
  have big := w.big
  rw [Nat.card_eq_fintype_card] at big hB
  have c2r : 2 * r ≤ Fintype.card (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)) := by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨k, hk⟩ := (lst w M H s).base
  obtain ⟨k', hk'⟩ := (lst w M H s').base
  let F := Fh r ha δ1 δ2
  let Φ : F5 →ₗ[ℝ] F5 := (LinearMap.fst ℝ F5 (Fin r → ℝ)).comp ((F.trans ((θ.trans (Ψ.trans θ.symm)).trans F.symm)).toLinearMap.comp (LinearMap.inl ℝ F5 (Fin r → ℝ)))
  let z' : Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C) → Fin 5 → ℝ := fun u => (yl d A q g fc gg E ok β ha δ1 δ2 s' (.inr u)).1
  let nm : ZMod (N1 + c + 100 + 1) → Fin n → Prop := fun t t0 => β (.inl t) = .inl (t0.val : ZMod n)
  have nmx : ∀ t, ∃ t0, nm t t0 := fun t => by
    obtain ⟨t0, h0⟩ := w.col t
    exact ⟨⟨t0.val, ZMod.val_lt t0⟩, by show β _ = .inl ((t0.val : ℕ) : ZMod n); rw [ZMod.natCast_zmod_val]; exact h0⟩
  choose ft hft using nmx
  have fti : Function.Injective ft := fun t t' h => Sum.inl_injective (β.injective ((hft t).trans ((by rw [h] : (Sum.inl ((ft t).val : ZMod n) : ZMod n ⊕ ZMod m ⊕ κ) = _).trans (hft t').symm)))
  have fts : ∀ t0 : Fin n, ∃ t, ft t = t0 := fun t0 => by
    obtain ⟨t, h⟩ := col_sur β w.neq w.col (t0.val : ZMod n)
    refine ⟨t, Fin.ext ?_⟩
    have := Sum.inl_injective ((hft t).symm.trans h)
    have := congrArg ZMod.val this
    rwa [ZMod.val_cast_of_lt (ft t).2, ZMod.val_cast_of_lt t0.2] at this
  let S : ZMod (N1 + c + 100 + 1) → F5 := fun t => PT4.Nls.em (side (N1 + c + 100 + 1) (PT4.Arith.col N1 (X s)) t.val)
  -- the images of the known columns
  have im : ∀ t, ft t ∈ T → ∃ l0 : ℝ, 0 < l0 ∧ Φ (S t) = l0 • gw N1 M1 c (X s') (C' s') z' ((gm β).symm (τ (ft t))) := fun t ht => by
    obtain ⟨l1, e⟩ := hΨ _ ht
    have a1 : yl d A q g fc gg E ok β ha δ1 δ2 s (.inl (.inl t)) = F.symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (.v ((ft t).val : ZMod n))) := by
      show F.symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (ixe (.inl (β (.inl t))))) = _
      rw [hft t]; rfl
    have a2 : F.symm (θ.symm (Ψ (θ (F (yl d A q g fc gg E ok β ha δ1 δ2 s (.inl (.inl t))))))) = l (ft t) • yl d A q g fc gg E ok β ha δ1 δ2 s' ((gm β).symm (τ (ft t))) := by
      rw [a1, LinearEquiv.apply_symm_apply, ← hx, e, hx, map_smul, map_smul, LinearEquiv.symm_apply_apply]
      show _ = _ • F.symm (PT4.Fdm.W.XX _ _ _ _ _ _ _ _ _ _ (gm β ((gm β).symm _)))
      rw [Equiv.apply_symm_apply]
    have a3 : k (.inl t) • Φ (S t) = l (ft t) • (yl d A q g fc gg E ok β ha δ1 δ2 s' ((gm β).symm (τ (ft t)))).1 := by
      rw [← Prod.smul_fst, ← a2, (hk _).2, ← map_smul]; rfl
    have a4 : ∃ l2 : ℝ, 0 < l2 ∧ (yl d A q g fc gg E ok β ha δ1 δ2 s' ((gm β).symm (τ (ft t)))).1 = l2 • gw N1 M1 c (X s') (C' s') z' ((gm β).symm (τ (ft t))) := by
      rcases (gm β).symm (τ (ft t)) with v | u
      · exact ⟨k' v, (hk' v).1, by rw [(hk' v).2]; rfl⟩
      · exact ⟨1, _root_.one_pos, by rw [one_smul]; rfl⟩
    obtain ⟨l2, l20, e2⟩ := a4
    refine ⟨(k (.inl t))⁻¹ * (l (ft t) * l2), mul_pos (inv_pos.2 (hk _).1) (mul_pos l1 l20), ?_⟩
    rw [mul_smul, mul_smul, ← e2, ← a3, smul_smul, inv_mul_cancel₀ (hk _).1.ne', one_smul]
  -- the names with no row coordinates
  have z34 : ∀ u : VV ι0 N1 M1 c ⊕ (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)), gw N1 M1 c (X s') (C' s') z' u 3 = 0 ∧ gw N1 M1 c (X s') (C' s') z' u 4 = 0 → (∃ t, u = .inl (.inl t)) ∨ ∃ j : Fin r ⊕ Fin r, u = .inr (j.elim (fun j => .inl j) fun j => .inr (.inl j)) := by
    rintro ((t | y) | j | j | i) ⟨-, h4⟩
    · exact .inl ⟨t, rfl⟩
    · exact absurd h4 (PT4.Ng.gv4_ne (w.wk s') y)
    · exact .inr ⟨.inl j, rfl⟩
    · exact .inr ⟨.inr j, rfl⟩
    · exfalso
      have e : gw N1 M1 c (X s') (C' s') z' (.inr (.inr (.inr i))) 4 = (PT4.Fdm.W.wL d A (PT4.Dm.W.dg d q (g s')) (g s') i).1 4 := by
        have := th4 ha δ1 δ2 ((th δ1 δ2 ha).symm (PT4.Fdm.W.wL d A (PT4.Dm.W.dg d q (g s')) (g s') i).1)
        rw [LinearEquiv.apply_symm_apply] at this
        exact this.symm
      rw [e] at h4
      rcases i with (i | i) | c1
      · exact one_ne_zero h4
      · exact one_ne_zero h4
      · exact ((H s').bd c1).2.1.ne' h4
  have cz : ∀ t, gw N1 M1 c (X s') (C' s') z' (.inl (.inl t)) 3 = 0 ∧ gw N1 M1 c (X s') (C' s') z' (.inl (.inl t)) 4 = 0 := fun t => ⟨rfl, rfl⟩
  have cu := PT4.Ng.colu_c (w.wk s) (w.card s)
  let ψ : Fin 5 → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun i => (LinearMap.proj i).comp (Φ.comp PT4.Nls.em)
  by_cases both : ψ 3 = 0 ∧ ψ 4 = 0
  · -- no row coordinates at all
    have z : ∀ t0 ∈ T, (τ t0 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C)))) ∨ ∃ j : Fin r ⊕ Fin r, τ t0 = gm β (.inr (j.elim (fun j => .inl j) fun j => .inr (.inl j))) := fun t0 ht0 => by
      obtain ⟨t, rfl⟩ := fts t0
      obtain ⟨l0, l00, e⟩ := im t ht0
      have e3 : Φ (S t) 3 = 0 := LinearMap.congr_fun both.1 _
      have e4 : Φ (S t) 4 = 0 := LinearMap.congr_fun both.2 _
      rw [e] at e3 e4
      rcases z34 _ ⟨(mul_eq_zero.1 e3).resolve_left l00.ne', (mul_eq_zero.1 e4).resolve_left l00.ne'⟩ with ⟨t', h⟩ | ⟨j, h⟩
      · left
        rw [Equiv.symm_apply_eq] at h
        refine ⟨ft t', ?_⟩
        rw [h]
        show _ = ixe (.inl (β (.inl t')))
        rw [hft t']; rfl
      · right; exact ⟨j, (Equiv.symm_apply_eq _).1 h⟩
    let P : Fin n → Prop := fun t0 => τ t0 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C)))
    have b : (T.filter fun t0 => ¬ P t0).card ≤ 2 * r := by
      refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin r ⊕ Fin r)).image fun j => gm β (.inr (j.elim (fun j => .inl j) fun j => .inr (.inl j)))) τ (fun t0 h => ?_) fun t0 h t1 h1 e => ?_).trans (Finset.card_image_le.trans ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        obtain ⟨j, hj⟩ := (z t0 h1).resolve_left h2
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj.symm⟩)
      · exact inj (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h1).1 e
      · rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]; omega
    have c := Finset.card_filter_add_card_filter_not (s := T) P
    have three : 2 < (T.filter P).card := by omega
    obtain ⟨t1, h1, t2, h2, t3, h3, e1, e2, e3⟩ := Finset.two_lt_card.1 three
    exact ⟨t1, (Finset.mem_filter.1 h1).1, t2, (Finset.mem_filter.1 h2).1, t3, (Finset.mem_filter.1 h3).1, e1, e2, e3, (Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2, (Finset.mem_filter.1 h3).2⟩
  · exfalso
    let Z : ZMod (N1 + c + 100 + 1) → Prop := fun t => Φ (S t) 3 = 0 ∧ Φ (S t) 4 = 0
    have Zc : (Finset.univ.filter Z).card ≤ 2 := by
      by_cases h : ψ 3 = 0
      · exact PT4.Nls.two cu (ψ 4) (fun h' => both ⟨h, h'⟩) _ fun t ht => (Finset.mem_filter.1 ht).2.2
      · exact PT4.Nls.two cu (ψ 3) h _ fun t ht => (Finset.mem_filter.1 ht).2.1
    let W1 : Type := {u : Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C) // ¬ (z' u 3 = 0 ∧ z' u 4 = 0)} ⊕ {t : ZMod (N1 + c + 100 + 1) // ¬ Z t ∧ ft t ∉ T}
    let z1 : W1 → Fin 5 → ℝ := Sum.elim (fun u => z' u.1) fun t => Φ (S t.1)
    let pr : VV ι0 N1 M1 c ⊕ W1 → (VV ι0 N1 M1 c ⊕ (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C))) ⊕ ZMod (N1 + c + 100 + 1) := Sum.elim (fun v => .inl (.inl v)) (Sum.elim (fun u => .inl (.inr u.1)) fun t => .inr t.1)
    have ex : ∀ t, ∃ (o : VV ι0 N1 M1 c ⊕ W1) (l0 : ℝ), 0 < l0 ∧ Φ (S t) 3 = l0 * gw N1 M1 c (X s') (C' s') z1 o 3 ∧ Φ (S t) 4 = l0 * gw N1 M1 c (X s') (C' s') z1 o 4 ∧
        ((Z t ∧ pr o = .inl (.inl (.inl t))) ∨ (¬ Z t ∧ ft t ∈ T ∧ pr o = .inl ((gm β).symm (τ (ft t))) ∧ ∀ t', o ≠ .inl (.inl t')) ∨ (¬ Z t ∧ pr o = .inr t)) := fun t => by
      by_cases hZ : Z t
      · exact ⟨.inl (.inl t), 1, _root_.one_pos, hZ.1.trans (by show (0 : ℝ) = 1 * 0; ring), hZ.2.trans (by show (0 : ℝ) = 1 * 0; ring), .inl ⟨hZ, rfl⟩⟩
      · by_cases ht : ft t ∈ T
        · obtain ⟨l0, l00, e⟩ := im t ht
          have nz : ¬ (gw N1 M1 c (X s') (C' s') z' ((gm β).symm (τ (ft t))) 3 = 0 ∧ gw N1 M1 c (X s') (C' s') z' ((gm β).symm (τ (ft t))) 4 = 0) := fun ⟨h3, h4⟩ => hZ ⟨by rw [e, Pi.smul_apply, h3, smul_zero], by rw [e, Pi.smul_apply, h4, smul_zero]⟩
          generalize hu : (gm β).symm (τ (ft t)) = u at e nz
          rcases u with v | u
          · refine ⟨.inl v, l0, l00, by rw [e]; rfl, by rw [e]; rfl, .inr (.inl ⟨hZ, ht, rfl, fun t' h => ?_⟩)⟩
            rw [Sum.inl_injective h] at nz; exact nz (cz t')
          · exact ⟨.inr (.inl ⟨u, nz⟩), l0, l00, by rw [e]; rfl, by rw [e]; rfl, .inr (.inl ⟨hZ, ht, rfl, fun t' h => by cases h⟩)⟩
        · exact ⟨.inr (.inr ⟨t, hZ, ht⟩), 1, _root_.one_pos, (one_mul _).symm, (one_mul _).symm, .inr (.inr ⟨hZ, rfl⟩)⟩
    choose F0 l0 l00 e3 e4 hF using ex
    have Fi : Function.Injective F0 := fun t t' h => by
      have a := hF t; have b := hF t'
      rw [← h] at b
      rcases a with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2⟩
      · exact Sum.inl_injective (Sum.inl_injective (Sum.inl_injective (a2.symm.trans b2)))
      · exfalso
        rcases hh : F0 t with v | u | u
        · rw [hh] at a2; exact b4 t (by rw [hh]; exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective a2)))
        · rw [hh] at a2; cases Sum.inl_injective a2
        · rw [hh] at a2; cases a2
      · cases a2.symm.trans b2
      · exfalso
        rcases hh : F0 t with v | u | u
        · rw [hh] at b2; exact a4 t' (by rw [hh]; exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective b2)))
        · rw [hh] at b2; cases Sum.inl_injective b2
        · rw [hh] at b2; cases b2
      · exact fti (inj a2 b2 ((gm β).symm.injective (Sum.inl_injective (a3.symm.trans b3))))
      · cases a3.symm.trans b2
      · cases a2.symm.trans b2
      · cases a2.symm.trans b3
      · exact Sum.inr_injective (a2.symm.trans b2)
    have cW : Fintype.card W1 ≤ Fintype.card (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)) + L := by
      show Fintype.card (_ ⊕ _) ≤ _
      rw [Fintype.card_sum]
      refine Nat.add_le_add (Fintype.card_subtype_le _) ?_
      have a : Fintype.card {t : ZMod (N1 + c + 100 + 1) // ¬ Z t ∧ ft t ∉ T} ≤ (Tᶜ : Finset (Fin n)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_le_of_injective (fun t => ⟨ft t.1, Finset.mem_compl.2 t.2.2⟩) fun t t' h => Subtype.ext (fti (congrArg Subtype.val h))
      rw [Finset.card_compl, Fintype.card_fin] at a
      omega
    have col := Ln.colsB (C := C' s) (C' := C' s') (z' := z1) (Φ := Φ) (w.wk s) (w.wk s') (w.card s) (w.card s') (by
      rintro (u | t)
      · exact u.2
      · exact t.2.1) F0 Fi l00 e3 e4 (by omega)
    have all : Finset.univ.filter Z = Finset.univ := Finset.filter_true_of_mem fun t _ => by
      obtain ⟨t', ht'⟩ := col t
      rcases hF t with h | ⟨-, -, -, h⟩ | ⟨-, h⟩
      · exact h.1
      · exact absurd ht' (h t')
      · rw [ht'] at h; cases h
    rw [all, Finset.card_univ, ZMod.card] at Zc
    omega

end

end PT4.Fdm.W.Sy

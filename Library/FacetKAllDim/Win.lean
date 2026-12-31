/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetKAllDim.Fam
public import Library.FacetK.Red
public import Library.FacetAllDim.Win
public import Library.Joint.Exist

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The base of a weak system `SysJ` with ghost caps, on the common names of a family: the facts `GoodK`, and the planar solutions for the vectors without the ghost caps.

The caps of the system C (names i') that are not of the form g i are GHOST caps: a cell is in OK if it is valid for all caps, ghost caps too, but a ghost cap is no vector. The layout theorem holds for the full system (`PT4.Face.J.layout`), and the domino caps in it are integer caps, which are no ghosts. `firstE`: the reduction step uses the signs and zeros of the sides, of the integer caps, and of the caps that are asked for only; the property Q of the planar solutions a is any property that follows from: a is a polygon, a t = (k,k^2) at the integer columns k, and each cap g i has the right signs and zeros at the cells of OK. `cbase`: the same base with the names of the family; for the number c of columns of X the two bases are equal.

Put d = r + 4. Let FF be the space of the functions a0 + a1 x + a2 X + a3 z + a4 Z, and FF_r = FF + R s_1 + .. + R s_r. A cell (t,c) of a base gives the form A(t,c): the value at (x_t, x_t^2, z_c, z_c^2). Step 1, the bases. Each planar solution of the table is one of them. Let B be a system with a window: a square with the centre (b,k0) and the size q, and a ghost cap D that is negative on the square. Let C_s be the join of A_s and B, with B moved far away. The base B_s has as vectors the sides of the two polygons and all caps without D. The cells OK are the cells that are valid for all caps, D included. Then:
(a) the facts of the Host Lemma other than rigidity hold for each B_s (`cgood`);
(b) OK and the zeros of the vectors at all cells are the same for all s;
(c) a system for B_s in a space of dimension 5 has the forms of B_s' for one s' (`rig`): the reduction theorem gives planar columns a_t. On the columns of A_s they are the columns of a member s'. On the columns of B they are the old ones, because the rigidity of B uses only the caps without D;
(d) two different B_s are not linear images of each other (`ne`);
(e) all columns with the numbers >= n0 - 2 are common, and each cap is common or positive there.

Notes on the statements. `cbase N M c X C g`: sides `gv`, caps `EE` of C o g, forms at the cells (col t, r), OK = `okc` of the FULL system C. No cited theorem.

=== STATEMENTS
* em, rimE, firstE, wbase, wgood, cbase, cbase_eq, cgood, crig : Words (the polar side). d = r + 4. F5 = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = F5 x R^r, the last r numbers are the coefficients of s_1, .., s_r. A base (`Base`) is a system of two polygons (side functions v_i, i in Z/n, and u_i, i in Z/m), finitely many caps in F5, and a form B.A t c on F5 for each cell (t,c); some cells are in OK. L is a finite list of further elements of FF r. The list LL of B and L: the sides, the caps, s_j, 1 - s_j, and L. Words (systems of caps). An ellipse cap is a function a x^2 + b z^2 - .. of the type `Ell`. A system has finitely many algebraic columns X between the integer columns, a list C of caps, and integer caps that are the same for all systems. A GHOST CAP is a cap that decides which cells are in OK but is no vector of the base; the other caps are named by a map g into the names of C. `SysJ` is the weak system: it does not say that the caps fix the columns. `wbase N1 M1 X C g`: the base of the system C with the caps that g names; the cells of OK are the cells that are valid for ALL caps of C, ghost caps too.
-/

/-! # Facet k all dim: win

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim.K

export PT4.Red (T)

end PT4.Dim.K

open Module

namespace PT4.Dim.K

open PT4.Dim

open PT4.Red hiding val aff

open PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle

open PT4.Cls (VV EE gv okc EE_cap gv_vec)

section

variable {ι ι' : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι' → Ell} {g : ι → ι'}

/-- a cap as a cap of the full system -/
def em (g : ι → ι') : KapE ι N1 M1 X → Kap ι' N1 M1 X
  | .inl i => .inl (g i)
  | .inr d => .inr d

/-- the rims of the caps without the ghost caps; the cells are valid for the full system -/
def rimE (N1 M1 : ℕ) (X : Finset ℝ) (C : ι' → Ell) (g : ι → ι') (c : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Prop := rim N1 M1 X C (em g c) t r

theorem domE (hA : PT4.Face.J.SysJ N1 M1 X C) : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three (ok N1 M1 X C) (rimE N1 M1 X C g) j := by
  refine ⟨((mm M1 - 1 : ℕ) : ZMod (mm M1)), fun r h0 h1 _ => ?_⟩
  have hh := PT4.Arith.middle (n := mm M1) (by simp only [mm]; omega) r h0 h1
  have h1 : 1 ≤ r.val := hh.1
  have h2 : r.val ≤ M1 + 99 := by simp only [mm] at hh ⊢; omega
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have hP := PR_spec N1 M1 r.val
  rw [← e]
  refine ⟨.inr ⟨.rdom r.val 0, ⟨h1, h2⟩⟩, .inr ⟨.rdom r.val 1, ⟨h1, h2⟩⟩, .inr ⟨.rdom r.val 2, ⟨h1, h2⟩⟩, _, _, _, PT4.Face.J.dom_row hA 0 ⟨h1, h2⟩, PT4.Face.J.dom_row hA 1 ⟨h1, h2⟩,
    PT4.Face.J.dom_row hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [nn, Fin.val_zero, Fin.val_one]; omega) (by simp only [nn, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem domE' (hA : PT4.Face.J.SysJ N1 M1 X C) :
    ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => ok N1 M1 X C t r) (fun c r t => rimE N1 M1 X C g c t r) i := by
  refine ⟨((nn N1 X - 1 : ℕ) : ZMod (nn N1 X)), fun t h0 h1 _ => ?_⟩
  have hh := PT4.Arith.middle (n := nn N1 X) (by simp only [nn]; omega) t h0 h1
  have h1 : 1 ≤ t.val := hh.1
  have h2 : t.val ≤ N1 + X.card + 99 := by simp only [nn] at hh ⊢; omega
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have hP := PC_spec (N1 + X.card) M1 t.val
  rw [← e]
  refine ⟨.inr ⟨.cdom t.val 0, ⟨h1, h2⟩⟩, .inr ⟨.cdom t.val 1, ⟨h1, h2⟩⟩, .inr ⟨.cdom t.val 2, ⟨h1, h2⟩⟩, _, _, _, PT4.Face.J.dom_col hA 0 ⟨h1, h2⟩, PT4.Face.J.dom_col hA 1 ⟨h1, h2⟩,
    PT4.Face.J.dom_col hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [mm, Fin.val_zero, Fin.val_one]; omega) (by simp only [mm, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem layE (L : Layout N1 M1 X C) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X R) :
    ∃ c, Lay (ok N1 M1 X C) (rimE N1 M1 X C g) (puIota N1 X) (puIota' M1) c R := by
  obtain ⟨d, hc⟩ := h
  refine ⟨.inr d, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := hR p.1 p.2 hp
  have hr : PT4.Arith.val N1 M1 X C (.inr d) (puIota N1 X p.1) (puIota' M1 p.2) = 0 := by
    show (cap0 N1 M1 X d.1).F (col N1 X (puIota N1 X p.1).val) ((puIota' M1 p.2).val : ℝ) = 0
    rw [puIotaCol L a0 a1, puIota'Val b0 b1]
    exact hc p hp
  exact ⟨L.rim0 d _ _ hr, hr, L.rim0 d _ _ hr⟩

/-- (B3), the text of `first0` (PT4FkRed) and of `middleE` (PT4DimWin): the vectors without the ghost caps, any set Q of planar solutions -/
theorem firstE (hA : PT4.Face.J.SysJ N1 M1 X C) (Q : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g0 : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) = 0 ↔ (C (g i)).F (col N1 X t.val) (r.val : ℝ) = 0)) → Q a) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (v : ZMod (nn N1 X) → E) (u : ZMod (mm M1) → E) (w : KapE ι N1 M1 X → E) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E)
    (hF' : ∀ t r, ok N1 M1 X C t r → (∀ i, 0 ≤ F t r (v i) ∧ (F t r (v i) = 0 ↔ t = i ∨ t = i + 1)) ∧ (∀ i, 0 ≤ F t r (u i) ∧ (F t r (u i) = 0 ↔ r = i ∨ r = i + 1)) ∧
      ∀ c, 0 ≤ F t r (w c) ∧ (F t r (w c) = 0 ↔ rimE N1 M1 X C g c t r)) :
    ∃ (a₀ : ZMod (nn N1 X) → ℝ × ℝ) (Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ)), Q a₀ ∧ ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  have hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k := fun k x hx e => (hA.hX x hx).2.2 k (by exact_mod_cast e)
  have L := PT4.Face.J.layout hA
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side v u w F (ok N1 M1 X C) (rimE N1 M1 X C g) :=
    { fv := fun t r o i => (hF' t r o).1 i
      fu := fun t r o j => (hF' t r o).2.1 j
      fw := fun t r o c => (hF' t r o).2.2 c
      off := fun c => L.off (em g c)
      row := L.row
      dom := domE hA }
  have hS' : Side u v w (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rimE N1 M1 X C g c t r) :=
    { fv := fun r t o j => (hF' t r o).2.1 j
      fu := fun r t o i => (hF' t r o).1 i
      fw := fun r t o c => (hF' t r o).2.2 c
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off (em g c); exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := domE' hA }
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := PT4.Cls.completion_set (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, layE L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, layE L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, layE L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, layE L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (layE L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (layE L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (layE L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    Q (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      refine ⟨rg a pa (fun t k e => ?_) (fun i => ?_), bE⟩
      · have hk : k ≤ N1 + 100 := by
          rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
          · exact absurd e (hC k _ hX)
          · rw [e] at e'; have : k = k' := by exact_mod_cast e'
            omega
        have e1 := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e1
        rw [← tI t k e (Or.inr ⟨k, hk, rfl⟩), e1]; simp [pt]
      · refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], fun t r o => ?_⟩
        have T0 := cc (Sum.inl i) t r o
        rw [bE] at T0
        have e2 : PT4.Arith.aff ![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2] (a t) + PT4.Arith.aff ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (wv (Sum.inl i)) := by
          simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [e2]; exact ⟨T0.1, T0.2.trans ⟨fun q => q.1, fun q => ⟨q, o⟩⟩⟩)
  exact ⟨a₀, Ψ, hR, hΨ⟩

/-! ## The base -/
/-- the base: sides and caps of the system without the ghost caps; OK = valid for the full system -/
noncomputable def wbase (N1 M1 : ℕ) (X : Finset ℝ) (C : ι' → Ell) (g : ι → ι') : Base (nn N1 X) (mm M1) (KapE ι N1 M1 X) where
  v i := vec N1 M1 X C (.inl i)
  u i := vec N1 M1 X C (.inr (.inl i))
  cap k := (cap N1 M1 X C (em g k)).vec
  A t c := PT4.Arith.TL (pt (col N1 X t.val)) (pt (c.val : ℝ))
  ok := ok N1 M1 X C

theorem wA (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (e : F5) : (wbase N1 M1 X C g).A t c e = TT N1 M1 X t c e := rfl

theorem wA_eq (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (e : F5) :
    (wbase N1 M1 X C g).A t c e = e 0 + e 1 * col N1 X t.val + e 2 * col N1 X t.val ^ 2 + e 3 * (c.val : ℝ) + e 4 * (c.val : ℝ) ^ 2 := by
  rw [wA]; simp only [TT, Red.T, pt]; ring

theorem wcap (k : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) : (wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).cap k) = PT4.Arith.val N1 M1 X C (em g k) t c :=
  T_vec _ _ _

theorem wrim (k : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) : (wbase N1 M1 X C g).rim k t c ↔ rimE N1 M1 X C g k t c := by
  unfold Base.rim; rw [wcap]; rfl

theorem wrim' : (wbase N1 M1 X C g).rim = rimE N1 M1 X C g := funext fun k => funext fun t => funext fun c => propext (wrim k t c)

theorem wv (hA : PT4.Face.J.SysJ N1 M1 X C) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (i : ZMod (nn N1 X)) :
    0 ≤ (wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).v i) ∧ ((wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).v i) = 0 ↔ t = i ∨ t = i + 1) := by
  have := side_val (n := nn N1 X) (by simp only [nn]; omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i t
  have e : (wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).v i) = side (nn N1 X) (col N1 X) i.val 0 + col N1 X t.val * side (nn N1 X) (col N1 X) i.val 1 +
      col N1 X t.val ^ 2 * side (nn N1 X) (col N1 X) i.val 2 := by
    rw [wA]; simp [TT, Red.T, wbase, vec, pt]
  rw [e]; exact this

theorem wu (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (i : ZMod (mm M1)) :
    0 ≤ (wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).u i) ∧ ((wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).u i) = 0 ↔ c = i ∨ c = i + 1) := by
  have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) i c
  have e : (wbase N1 M1 X C g).A t c ((wbase N1 M1 X C g).u i) = side (mm M1) (fun k => (k : ℝ)) i.val 0 + (c.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) i.val 1 +
      (c.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) i.val 2 := by
    rw [wA]; simp [TT, Red.T, wbase, vec, pt]
  rw [e]; exact this

theorem wfour (hA : PT4.Face.J.SysJ N1 M1 X C) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (H : Dual ℝ F5) (h1 : H ((wbase N1 M1 X C g).v (t - 1)) = 0) (h2 : H ((wbase N1 M1 X C g).v t) = 0)
    (h3 : H ((wbase N1 M1 X C g).u (c - 1)) = 0) (h4 : H ((wbase N1 M1 X C g).u c) = 0) : ∃ l : ℝ, H = l • (wbase N1 M1 X C g).A t c := by
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have Hc : ∀ e : F5, H e = e 0 * H (Pi.single 0 1) + e 1 * H (Pi.single 1 1) + e 2 * H (Pi.single 2 1) + e 3 * H (Pi.single 3 1) + e 4 * H (Pi.single 4 1) := by
    intro e
    have : e = e 0 • Pi.single 0 1 + e 1 • Pi.single 1 1 + e 2 • Pi.single 2 1 + e 3 • Pi.single 3 1 + e 4 • Pi.single 4 1 := by
      funext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
  have V := fun (s i : ZMod (nn N1 X)) => (side_val (n := nn N1 X) (by omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i s).2
  have U := fun (s i : ZMod (mm M1)) => (side_val (n := mm M1) (by omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) i s).2
  have p1 := two_sides (y := col N1 X (t - 1).val) ((V t (t - 1)).2 (.inr (by ring))) ((V t t).2 (.inl rfl)) ((V (t - 1) (t - 1)).2 (.inl rfl))
    (fun q => by
      rcases (V (t - 1) t).1 q with h | h
      · exact nz1 hn (by linear_combination -h)
      · exact nz2 hn (by linear_combination -h))
    (side_two _) (fun q => by
      have := ZMod.val_injective _ (puColInj (PT4.Face.J.layout hA) (ZMod.val_lt _) (ZMod.val_lt _) q)
      exact nz1 hn (by linear_combination -this))
    (h0 := H (Pi.single 0 1)) (h1 := H (Pi.single 1 1)) (h2 := H (Pi.single 2 1)) (by rw [Hc] at h1; simpa [wbase, vec] using h1) (by rw [Hc] at h2; simpa [wbase, vec] using h2)
  have p2 := two_sides (y := ((c - 1).val : ℝ)) ((U c (c - 1)).2 (.inr (by ring))) ((U c c).2 (.inl rfl)) ((U (c - 1) (c - 1)).2 (.inl rfl))
    (fun q => by
      rcases (U (c - 1) c).1 q with h | h
      · exact nz1 hm (by linear_combination -h)
      · exact nz2 hm (by linear_combination -h))
    (side_two _) (fun q => by
      have := ZMod.val_injective _ (Nat.cast_injective q)
      exact nz1 hm (by linear_combination -this))
    (h0 := H (Pi.single 0 1)) (h1 := H (Pi.single 3 1)) (h2 := H (Pi.single 4 1)) (by rw [Hc] at h3; simpa [wbase, vec] using h3) (by rw [Hc] at h4; simpa [wbase, vec] using h4)
  refine ⟨H (Pi.single 0 1), LinearMap.ext fun e => ?_⟩
  rw [Hc, LinearMap.smul_apply, wA_eq, smul_eq_mul, p1.1, p1.2, p2.1, p2.2]
  ring

/-- (1.2), (B2), (B3) for the base without the ghost caps -/
theorem wgood (hA : PT4.Face.J.SysJ N1 M1 X C) : GoodK (wbase N1 M1 X C g) := by
  have L := PT4.Face.J.layout hA
  exact
  { hn := by simp only [nn]; omega
    hm := by simp only [mm]; omega
    one := fun t c => by rw [wA_eq]; simp [one]
    av := wv hA
    au := wu
    four := wfour hA
    nonneg := fun t c o k => by rw [wcap]; exact o (em g k)
    off := fun k => by
      obtain ⟨t, c, o, nr⟩ := L.off (em g k)
      exact ⟨t, c, o, fun q => nr ((wrim k t c).1 q)⟩
    row := L.row
    col := L.colu
    dom := by rw [wrim']; exact domE hA
    dom' := by rw [wrim']; exact domE' hA
    conn := L.conn
    kv := fun i e he => puKerV L i e fun t c o hi => he t c o ((wv hA t c i).2.2 hi)
    ku := fun i e he => puKerU L i e fun t c o hi => he t c o ((wu t c i).2.2 hi)
    kc := fun k e he => L.ker (em g k) e fun t c hr => he t c ((wrim k t c).2 hr) }

end

section

variable {ι ι' : Type} {N M c : ℕ} {X : Finset ℝ} {C : ι' → Ell} {g : ι → ι'}

/-- the base with the names of a family -/
noncomputable def cbase (N M c : ℕ) (X : Finset ℝ) (C : ι' → Ell) (g : ι → ι') : Base (N + c + 100 + 1) (mm M) (ι ⊕ {d : Ix0 // d.Ok N M c}) where
  v i := gv N M c X (C ∘ g) (.inl i)
  u i := gv N M c X (C ∘ g) (.inr (.inl i))
  cap k := (EE N M c X (C ∘ g) k).vec
  A t r := PT4.Arith.TL (pt (col N X t.val)) (pt (r.val : ℝ))
  ok := okc N M c X C

theorem cbase_eq : cbase N M X.card X C g = wbase N M X C g := by
  have e1 : (cbase N M X.card X C g).ok = (wbase N M X C g).ok := funext fun t => funext fun r => propext (PT4.Cls.okc_iff t r)
  have e2 : (cbase N M X.card X C g).cap = (wbase N M X C g).cap := funext fun k => by rcases k with i | d <;> rfl
  have e : ∀ B B' : Base (nn N X) (mm M) (KapE ι N M X), B.v = B'.v → B.u = B'.u → B.cap = B'.cap → B.A = B'.A → B.ok = B'.ok → B = B' := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl rfl rfl rfl rfl; rfl
  exact e _ _ rfl rfl e2 rfl e1

theorem cgood (hA : PT4.Face.J.SysJ N M X C) (h : X.card = c) : GoodK (cbase N M c X C g) := by
  subst h; rw [cbase_eq]; exact wgood hA

theorem cA_eq (t : ZMod (N + c + 100 + 1)) (r : ZMod (mm M)) (e : F5) :
    (cbase N M c X C g).A t r e = e 0 + e 1 * col N X t.val + e 2 * col N X t.val ^ 2 + e 3 * (r.val : ℝ) + e 4 * (r.val : ℝ) ^ 2 := by
  show PT4.Red.T _ _ e = _
  simp only [Red.T, pt]; ring

/-- the planar solutions for the vectors without the ghost caps -/
theorem crig (hA : PT4.Face.J.SysJ N M X C) (h : X.card = c) (Q : (ZMod (N + c + 100 + 1) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (N + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g0 : Fin 3 → ℝ, ∀ t r, okc N M c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) = 0 ↔ (C (g i)).F (col N X t.val) (r.val : ℝ) = 0)) → Q a)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (hd : finrank ℝ V = 5) (x : ZMod (N + c + 100 + 1) ⊕ ZMod (mm M) ⊕ (ι ⊕ {d : Ix0 // d.Ok N M c}) → V)
    (F : ZMod (N + c + 100 + 1) → ZMod (mm M) → Dual ℝ V)
    (hF : ∀ t r, (cbase N M c X C g).ok t r → ∀ i, 0 ≤ F t r (x i) ∧ (F t r (x i) = 0 ↔ (cbase N M c X C g).A t r (bv (cbase N M c X C g) i) = 0)) :
    ∃ (a₀ : ZMod (N + c + 100 + 1) → ℝ × ℝ) (Ψ : V ≃ₗ[ℝ] F5), Q a₀ ∧ ∀ t r, okc N M c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  subst h
  have oo : ∀ t r, okc N M X.card X C t r ↔ ok N M X C t r := PT4.Cls.okc_iff
  rw [cbase_eq] at hF
  obtain ⟨a₀, Ψ, h1, h2⟩ := firstE (g := g) hA Q (fun a pa ha hc => rg a pa ha fun i => by obtain ⟨f, g0, k⟩ := hc i; exact ⟨f, g0, fun t r o => k t r ((oo t r).1 o)⟩) hd
    (fun i => x (.inl i)) (fun i => x (.inr (.inl i))) (fun i => x (.inr (.inr i))) F fun t r o => by
      have q := hF t r o
      refine ⟨fun i => ⟨(q (.inl i)).1, (q (.inl i)).2.trans (wv hA t r i).2⟩, fun i => ⟨(q (.inr (.inl i))).1, (q (.inr (.inl i))).2.trans (wu t r i).2⟩, fun k => ⟨(q (.inr (.inr k))).1, (q (.inr (.inr k))).2.trans ?_⟩⟩
      rw [← wrim]
      exact ⟨fun z => ⟨z, o⟩, fun z => z.1⟩
  exact ⟨a₀, Ψ, h1, fun t r o => h2 t r ((oo t r).1 o)⟩

end

end PT4.Dim.K

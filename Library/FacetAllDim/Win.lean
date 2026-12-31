/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Winx
public import Library.NumberFields.Unique
public import Library.NumberFields.ProjectiveUniqueness
public import Library.Face.Pu
public import Library.Facet3.Engine

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
a base host with a window satisfies `Base.Good`: (1.2), (B2), (B3) of Section 2, for every size of the window and every finite list of algebraic columns in it.

Let q be the size of the window, R = 2q + 2. The ghost cap is x^2 + z^2 - R^2, moved to (b,k). It is negative on the square |x-b| <= q, |z-k| <= q, and it is known from the four integer cells (+-R,0), (0,+-R). By `windowX` there is a rigid system whose caps are the caps C for the columns and the ghost cap. OK := the cells that are valid for this system; they avoid the square. C_T := the caps of the system WITHOUT the ghost cap; the ghost cap is no vertex, and no vector of a system belongs to it.
(B1) At a cell of the square the caps C are > 0, because z >= k - (q+1), and the integer caps `cap0` are > 0 at all columns < N1 and rows < M1.
(B2) For the system with the ghost cap all facts are the theorem `layout`; the domino caps in it are integer caps, so they are in C_T (`domE`).
(B3) The proof of `middle` uses the table of signs, the rims of the integer caps, and (I4). (I4) holds for the caps C alone by the last clause of `windowX`. So the proof holds for the vectors of the sides and of C_T only.
The four sides at a cell (`wfour`): let x0 be the column of the cell. The two sides at x0 are 0 at x0; the first one is 0 also at the column before, the second one is not. So a form that kills both takes the values h0 x0, h0 x0^2 at x, X, where h0 is its value at 1. The same for z.

2. BASE WITH A WINDOW. The window theorem is used with a GHOST CAP x^2 + z^2 - (2q+2)^2, moved to the centre of the window. OK = the cells valid for the system with the ghost cap; so OK avoids the window. The ghost cap is not a vector of the base. (B3) holds without it, because condition (I4) holds from the other caps alone.

2. The base host (cited).

Let Xi, Ze be finite subsets of AA in (-H,H). [LIM, (5.2)] gives integers k, b, N, M, with k, b, N-k, M-b as large as one likes, polygons A, B as in (1.2) whose columns contain 0, .., N and k + Xi and whose rows contain 0, .., M and b + Ze, over AA, and a finite set C_T in FF of caps. WINDOW = {(x,z) : |x-k| < H, |z-b| < H}. OK = the set of the cells of A x B that are outside the window and in no hole of a cap of C_T. Then:
(B1) each cap of C_T is positive at each cell of the window;
(B2) each row and each column has at least three cells in OK; OK is connected by steps in rows and columns; each row, with at most three consecutive exceptions, has three domino caps of C_T at three different columns i, no two of which differ by 0 or +-1, with the four corners and one more rim cell in OK; the same for columns; the cells of OK in the rim of c in C_T have forms with the common kernel R c in FF; [DOMINO in the row j at the column i: a cap that is 0 at (i,j+-1), (i+1,j+-1) and at one more cell (t*,j), t* not i or i+1.]
(B3) Let V be a 5-dimensional space with vectors v_t*, u_c*, c* (c in C_T), and for each sg in OK let F(sg) be a form on V that is >= 0 at all these vectors, and 0 exactly at the partners of the vectors that T(sg) kills. Then there is a linear isomorphism Psi : FF -> V that maps each v_t, u_c, c in C_T to a positive multiple of its partner, and F(sg) o Psi is a positive multiple of T(sg). Take ok = the valid cells outside the window and the family C_T."

Notes on the statements. `win_base`: the cells, sides and caps are the ones (`TT`, `vec`, `cap`); co t, ro c are the coordinates of the cell (t,c), and B.A t c e = e0 + e1 x + e2 x^2 + e3 z + e4 z^2 at (x,z) = (co t, ro c).

=== STATEMENTS
* win_base : For each finite set Xi of real algebraic numbers and each natural number q there are a base B that is good, with finitely many caps, and natural numbers b, k such that: the cell (t,c) of B is a point (co t, ro c) and its form is the value of e0 + e1 x + e2 x^2 + e3 z + e4 z^2 there; no cell of OK lies in the square |x-b| <= q, |z-k| <= q; each cap is > 0 at each cell in this square; b + x is a column for each x in Xi with |x| <= q, and b + j, k + j are a column and a row for all integers |j| <= q; the caps have positive coefficients at x^2 and z^2; no two caps are proportional; the sides are functions of x only or of z only.
* middleE : The uniqueness part of the theorem `PT4.Lock.middle` for the vectors of the sides and of the caps WITHOUT the last family of caps.
* two_sides : Two sides at x0 that are not proportional: a form that kills both is a multiple of the point (1, x0, x0^2)
* wgood : (1.2), (B2), (B3) for the base without the ghost caps
* c0_pos' : (B1): the integer caps are positive at the cells of the box
-/

/-! # Facet all dim: win

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim

open PT4.Red hiding val aff

open PT4.Face

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle

open PT4.Lock (shift shift_F ell_bound)

section

variable {ι I : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι ⊕ I → Ell}

/-- the caps without the ghost caps -/
abbrev KapE (ι : Type) (N1 M1 : ℕ) (X : Finset ℝ) : Type := ι ⊕ {c : Ix0 // c.Ok N1 M1 X.card}

/-- a cap as a cap of the full system -/
def em : KapE ι N1 M1 X → Kap (ι ⊕ I) N1 M1 X
  | .inl i => .inl (.inl i)
  | .inr d => .inr d

/-- the rims of the caps without the ghost caps; the cells are valid for the full system -/
def rimE (N1 M1 : ℕ) (X : Finset ℝ) (C : ι ⊕ I → Ell) (c : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : Prop := rim N1 M1 X C (em c) t r

theorem domE (hA : SysW N1 M1 X C) : ∃ j₀ : ZMod (mm M1), ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → j ≠ j₀ + 2 → Three (ok N1 M1 X C) (rimE N1 M1 X C) j := by
  refine ⟨((mm M1 - 1 : ℕ) : ZMod (mm M1)), fun r h0 h1 _ => ?_⟩
  have hh := PT4.Arith.middle (n := mm M1) (by simp only [mm]; omega) r h0 h1
  have h1 : 1 ≤ r.val := hh.1
  have h2 : r.val ≤ M1 + 99 := by simp only [mm] at hh ⊢; omega
  have e : ((r.val : ℕ) : ZMod (mm M1)) = r := ZMod.natCast_zmod_val r
  have hP := PR_spec N1 M1 r.val
  rw [← e]
  refine ⟨.inr ⟨.rdom r.val 0, ⟨h1, h2⟩⟩, .inr ⟨.rdom r.val 1, ⟨h1, h2⟩⟩, .inr ⟨.rdom r.val 2, ⟨h1, h2⟩⟩, _, _, _, dom_row hA 0 ⟨h1, h2⟩, dom_row hA 1 ⟨h1, h2⟩,
    dom_row hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [nn, Fin.val_zero, Fin.val_one]; omega) (by simp only [nn, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem domE' (hA : SysW N1 M1 X C) :
    ∃ i₀ : ZMod (nn N1 X), ∀ i, i ≠ i₀ → i ≠ i₀ + 1 → i ≠ i₀ + 2 → Three (fun r t => ok N1 M1 X C t r) (fun c r t => rimE N1 M1 X C c t r) i := by
  refine ⟨((nn N1 X - 1 : ℕ) : ZMod (nn N1 X)), fun t h0 h1 _ => ?_⟩
  have hh := PT4.Arith.middle (n := nn N1 X) (by simp only [nn]; omega) t h0 h1
  have h1 : 1 ≤ t.val := hh.1
  have h2 : t.val ≤ N1 + X.card + 99 := by simp only [nn] at hh ⊢; omega
  have e : ((t.val : ℕ) : ZMod (nn N1 X)) = t := ZMod.natCast_zmod_val t
  have hP := PC_spec (N1 + X.card) M1 t.val
  rw [← e]
  refine ⟨.inr ⟨.cdom t.val 0, ⟨h1, h2⟩⟩, .inr ⟨.cdom t.val 1, ⟨h1, h2⟩⟩, .inr ⟨.cdom t.val 2, ⟨h1, h2⟩⟩, _, _, _, dom_col hA 0 ⟨h1, h2⟩, dom_col hA 1 ⟨h1, h2⟩,
    dom_col hA 2 ⟨h1, h2⟩, ?_, ?_, ?_⟩ <;>
    exact apart (by simp only [mm, Fin.val_zero, Fin.val_one]; omega) (by simp only [mm, Fin.val_one, Fin.val_two]; omega)
      (by simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; omega)

theorem layE (L : Layout N1 M1 X C) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X R) :
    ∃ c, Lay (ok N1 M1 X C) (rimE N1 M1 X C) (puIota N1 X) (puIota' M1) c R := by
  obtain ⟨d, hc⟩ := h
  refine ⟨.inr d, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := hR p.1 p.2 hp
  have hr : PT4.Arith.val N1 M1 X C (.inr d) (puIota N1 X p.1) (puIota' M1 p.2) = 0 := by
    show (cap0 N1 M1 X d.1).F (col N1 X (puIota N1 X p.1).val) ((puIota' M1 p.2).val : ℝ) = 0
    rw [puIotaCol L a0 a1, puIota'Val b0 b1]
    exact hc p hp
  exact ⟨L.rim0 d _ _ hr, hr, L.rim0 d _ _ hr⟩

/-- (I4) for the caps without the ghost caps -/
def I4E (N1 M1 : ℕ) (X : Finset ℝ) (C : ι ⊕ I → Ell) : Prop :=
  ∀ a : ℝ → ℝ × ℝ, (∀ k : ℕ, k ≤ N1 → a k = pt k) → Set.InjOn a (Cols N1 X) →
    (∀ i : ι, ∃ f g : Fin 3 → ℝ, (∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (C (.inl i)).F x z = 0 → (∀ j, 0 ≤ (C j).F x z) → aff f (a x) + aff g (pt z) = 0) ∧
      ∀ x ∈ Cols N1 X, ∀ z : ℕ, z ≤ M1 → (∀ j, 0 ≤ (C j).F x z) → 0 < (C (.inl i)).F x z → 0 < aff f (a x) + aff g (pt z)) →
    ∀ x ∈ X, a x = pt x

/-- (B3), the text of the theorem `middle`, for the vectors without the ghost caps -/
theorem middleE (hA : SysW N1 M1 X C) (h4 : I4E N1 M1 X C) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (v : ZMod (nn N1 X) → E) (u : ZMod (mm M1) → E) (w : KapE ι N1 M1 X → E) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ E)
    (hF' : ∀ t r, ok N1 M1 X C t r → (∀ i, 0 ≤ F t r (v i) ∧ (F t r (v i) = 0 ↔ t = i ∨ t = i + 1)) ∧ (∀ i, 0 ≤ F t r (u i) ∧ (F t r (u i) = 0 ↔ r = i ∨ r = i + 1)) ∧
      ∀ c, 0 ≤ F t r (w c) ∧ (F t r (w c) = 0 ↔ rimE N1 M1 X C c t r)) :
    ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * TT N1 M1 X t r (Ψ x) := by
  have L := layout hA
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side v u w F (ok N1 M1 X C) (rimE N1 M1 X C) :=
    { fv := fun t r o i => (hF' t r o).1 i
      fu := fun t r o j => (hF' t r o).2.1 j
      fw := fun t r o c => (hF' t r o).2.2 c
      off := fun c => L.off (em c)
      row := L.row
      dom := domE hA }
  have hS' : Side u v w (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rimE N1 M1 X C c t r) :=
    { fv := fun r t o j => (hF' t r o).2.1 j
      fu := fun r t o i => (hF' t r o).1 i
      fw := fun r t o c => (hF' t r o).2.2 c
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off (em c); exact ⟨r, t, o, nr⟩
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
  exact completion (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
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
    (fun t => pt (col N1 X t.val)) (fun r => pt (r.val : ℝ))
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
      have aI : ∀ k : ℕ, k ≤ N1 + 100 → a ((puCidx N1 X (k : ℝ) : ℕ) : ZMod (nn N1 X)) = pt (k : ℝ) := by
        intro k hk
        have e := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e
        rw [e]; simp [pt]
      have aE : ∀ t : ZMod (nn N1 X), a t = pt (col N1 X t.val) := by
        intro t
        rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k, hk, e⟩
        · -- a column of X: condition (I4)
          have okc : ∀ (x : ℝ) (z : ℕ), x ∈ Cols N1 X → z ≤ M1 → puCidx N1 X x < nn N1 X → z < mm M1 → col N1 X (puCidx N1 X x) = x →
              (∀ j, 0 ≤ (C j).F x z) → ok N1 M1 X C ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
            intro x z hx hz lx zl ex hall
            apply L.ok1
            · rw [ZMod.val_natCast_of_lt lx, ex]; exact hx
            · rw [ZMod.val_natCast_of_lt zl]; exact hz
            · intro i'; rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex]; exact hall i'
          have I4 := h4 (fun x => a ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)))
            (fun k hk => aI k (by omega))
            (by
              intro x hx y hy e
              obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
              obtain ⟨ly, ey⟩ := puCidxSpec L (sub y hy)
              have e1 : ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = ((puCidx N1 X y : ℕ) : ZMod (nn N1 X)) := by
                by_contra hne
                exact poly_ne hn3 pa hne e
              have e2 : puCidx N1 X x = puCidx N1 X y := by
                have := congrArg ZMod.val e1
                rwa [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt ly] at this
              rw [← ex, ← ey, e2])
            (by
              intro i
              refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], ?_, ?_⟩
              · intro x hx z hz hF0 hv
                obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
                have zl : z < mm M1 := by simp only [mm]; omega
                have hr : rimE N1 M1 X C (Sum.inl i) ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
                  show (C (.inl i)).F (col N1 X ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)).val) ((((z : ℕ) : ZMod (mm M1))).val : ℝ) = 0 ∧
                    ok N1 M1 X C ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1))
                  rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex]
                  exact ⟨hF0, okc x z hx hz lx zl ex hv⟩
                have T0 := ((cc (Sum.inl i) _ _ hr.2).2).2 hr
                rw [bE, ZMod.val_natCast_of_lt zl] at T0
                simp only [Red.T, pt, aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons] at T0 ⊢
                linear_combination T0
              · intro x hx z hz hall hpos
                obtain ⟨lx, ex⟩ := puCidxSpec L (sub x hx)
                have zl : z < mm M1 := by simp only [mm]; omega
                have o := okc x z hx hz lx zl ex hall
                have nr : ¬ rimE N1 M1 X C (Sum.inl i) ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) ((z : ℕ) : ZMod (mm M1)) := by
                  intro hr
                  have : (C (.inl i)).F (col N1 X ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)).val) ((((z : ℕ) : ZMod (mm M1))).val : ℝ) = 0 := hr.1
                  rw [ZMod.val_natCast_of_lt lx, ZMod.val_natCast_of_lt zl, ex] at this
                  linarith
                have T1 := cc (Sum.inl i) _ _ o
                have Tpos : 0 < Red.T (a ((puCidx N1 X x : ℕ) : ZMod (nn N1 X))) (b ((z : ℕ) : ZMod (mm M1))) (wv (Sum.inl i)) :=
                  lt_of_le_of_ne T1.1 (fun e => nr (T1.2.1 e.symm))
                rw [bE, ZMod.val_natCast_of_lt zl] at Tpos
                simp only [Red.T, pt, aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                  Matrix.tail_cons] at Tpos ⊢
                linarith)
          have := I4 (col N1 X t.val) hX
          rw [tI t _ rfl (L.mem t.val (ZMod.val_lt t))] at this
          exact this
        · -- an integer column
          have it : ((puCidx N1 X (k : ℝ) : ℕ) : ZMod (nn N1 X)) = t := tI t k e (Or.inr ⟨k, hk, rfl⟩)
          rw [e, ← it, aI k hk]
      exact ⟨aE, bE⟩)

/-! ## The base -/
/-- the base: sides and caps of the system without the ghost caps; OK = valid for the full system -/
noncomputable def wbase (N1 M1 : ℕ) (X : Finset ℝ) (C : ι ⊕ I → Ell) : Base (nn N1 X) (mm M1) (KapE ι N1 M1 X) where
  v i := vec N1 M1 X C (.inl i)
  u i := vec N1 M1 X C (.inr (.inl i))
  cap k := (cap N1 M1 X C (em k)).vec
  A t c := PT4.Arith.TL (pt (col N1 X t.val)) (pt (c.val : ℝ))
  ok := ok N1 M1 X C

theorem wA (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (e : F5) : (wbase N1 M1 X C).A t c e = TT N1 M1 X t c e := rfl

theorem wA_eq (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (e : F5) :
    (wbase N1 M1 X C).A t c e = e 0 + e 1 * col N1 X t.val + e 2 * col N1 X t.val ^ 2 + e 3 * (c.val : ℝ) + e 4 * (c.val : ℝ) ^ 2 := by
  rw [wA]; simp only [TT, Red.T, pt]; ring

theorem wcap (k : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) : (wbase N1 M1 X C).A t c ((wbase N1 M1 X C).cap k) = PT4.Arith.val N1 M1 X C (em k) t c :=
  T_vec _ _ _

theorem wrim (k : KapE ι N1 M1 X) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) : (wbase N1 M1 X C).rim k t c ↔ rimE N1 M1 X C k t c := by
  unfold Base.rim; rw [wcap]; rfl

theorem wrim' : (wbase N1 M1 X C).rim = rimE N1 M1 X C := funext fun k => funext fun t => funext fun c => propext (wrim k t c)

theorem wv (hA : SysW N1 M1 X C) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (i : ZMod (nn N1 X)) :
    0 ≤ (wbase N1 M1 X C).A t c ((wbase N1 M1 X C).v i) ∧ ((wbase N1 M1 X C).A t c ((wbase N1 M1 X C).v i) = 0 ↔ t = i ∨ t = i + 1) := by
  have := side_val (n := nn N1 X) (by simp only [nn]; omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i t
  have e : (wbase N1 M1 X C).A t c ((wbase N1 M1 X C).v i) = side (nn N1 X) (col N1 X) i.val 0 + col N1 X t.val * side (nn N1 X) (col N1 X) i.val 1 +
      col N1 X t.val ^ 2 * side (nn N1 X) (col N1 X) i.val 2 := by
    rw [wA]; simp [TT, Red.T, wbase, vec, pt]
  rw [e]; exact this

theorem wu (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (i : ZMod (mm M1)) :
    0 ≤ (wbase N1 M1 X C).A t c ((wbase N1 M1 X C).u i) ∧ ((wbase N1 M1 X C).A t c ((wbase N1 M1 X C).u i) = 0 ↔ c = i ∨ c = i + 1) := by
  have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) i c
  have e : (wbase N1 M1 X C).A t c ((wbase N1 M1 X C).u i) = side (mm M1) (fun k => (k : ℝ)) i.val 0 + (c.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) i.val 1 +
      (c.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) i.val 2 := by
    rw [wA]; simp [TT, Red.T, wbase, vec, pt]
  rw [e]; exact this

/-- two sides at x0 that are not proportional: a form that kills both is a multiple of the point (1, x0, x0^2) -/
theorem two_sides {a0 a1 a2 b0 b1 b2 x0 h0 h1 h2 y : ℝ} (ea : a0 + x0 * a1 + x0 ^ 2 * a2 = 0) (eb : b0 + x0 * b1 + x0 ^ 2 * b2 = 0)
    (na : a0 + y * a1 + y ^ 2 * a2 = 0) (nb : b0 + y * b1 + y ^ 2 * b2 ≠ 0) (a2n : a2 ≠ 0) (hy : y ≠ x0)
    (ha : a0 * h0 + a1 * h1 + a2 * h2 = 0) (hb : b0 * h0 + b1 * h1 + b2 * h2 = 0) : h1 = h0 * x0 ∧ h2 = h0 * x0 ^ 2 := by
  have hyx : y - x0 ≠ 0 := sub_ne_zero.2 hy
  have a1e : a1 = -(a2 * (x0 + y)) := by
    have : (y - x0) * (a1 + a2 * (x0 + y)) = 0 := by linear_combination na - ea
    have := (mul_eq_zero.1 this).resolve_left hyx
    linarith
  have b1n : b1 + b2 * (x0 + y) ≠ 0 := by
    intro q
    exact nb (by linear_combination eb + (y - x0) * q)
  have ha' : a1 * (h1 - h0 * x0) + a2 * (h2 - h0 * x0 ^ 2) = 0 := by linear_combination ha - h0 * ea
  have hb' : b1 * (h1 - h0 * x0) + b2 * (h2 - h0 * x0 ^ 2) = 0 := by linear_combination hb - h0 * eb
  have e1 : h2 - h0 * x0 ^ 2 = (x0 + y) * (h1 - h0 * x0) := by
    have : a2 * ((h2 - h0 * x0 ^ 2) - (x0 + y) * (h1 - h0 * x0)) = 0 := by rw [a1e] at ha'; linear_combination ha'
    have := (mul_eq_zero.1 this).resolve_left a2n
    linarith
  have e2 : (b1 + b2 * (x0 + y)) * (h1 - h0 * x0) = 0 := by rw [e1] at hb'; linear_combination hb'
  have e3 := (mul_eq_zero.1 e2).resolve_left b1n
  exact ⟨by linarith, by rw [e3, mul_zero] at e1; linarith⟩

theorem side_two {n : ℕ} {f : ℕ → ℝ} (t : ℕ) : side n f t 2 ≠ 0 := by
  unfold side; split_ifs <;> simp

theorem wfour (hA : SysW N1 M1 X C) (t : ZMod (nn N1 X)) (c : ZMod (mm M1)) (H : Dual ℝ F5) (h1 : H ((wbase N1 M1 X C).v (t - 1)) = 0) (h2 : H ((wbase N1 M1 X C).v t) = 0)
    (h3 : H ((wbase N1 M1 X C).u (c - 1)) = 0) (h4 : H ((wbase N1 M1 X C).u c) = 0) : ∃ l : ℝ, H = l • (wbase N1 M1 X C).A t c := by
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
      have := ZMod.val_injective _ (puColInj (layout hA) (ZMod.val_lt _) (ZMod.val_lt _) q)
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
theorem wgood (hA : SysW N1 M1 X C) (h4 : I4E N1 M1 X C) : (wbase N1 M1 X C).Good := by
  have L := layout hA
  refine
  { hn := by simp only [nn]; omega
    hm := by simp only [mm]; omega
    one := fun t c => by rw [wA_eq]; simp [one]
    av := wv hA
    au := wu
    four := wfour hA
    nonneg := fun t c o k => by rw [wcap]; exact o (em k)
    off := fun k => by
      obtain ⟨t, c, o, nr⟩ := L.off (em k)
      exact ⟨t, c, o, fun q => nr ((wrim k t c).1 q)⟩
    row := L.row
    col := L.colu
    dom := by rw [wrim']; exact domE hA
    dom' := by rw [wrim']; exact domE' hA
    conn := L.conn
    kv := fun i e he => puKerV L i e fun t c o hi => he t c o ((wv hA t c i).2.2 hi)
    ku := fun i e he => puKerU L i e fun t c o hi => he t c o ((wu t c i).2.2 hi)
    kc := fun k e he => L.ker (em k) e fun t c hr => he t c ((wrim k t c).2 hr)
    rigid := ?_ }
  intro V _ _ _ hV v u w F hF
  obtain ⟨Ψ, hΨ⟩ := middleE hA h4 hV v u w F fun t c o => by
    obtain ⟨a1, a2, a3⟩ := hF t c o
    refine ⟨fun i => ⟨(a1 i).1, (a1 i).2.trans (wv hA t c i).2⟩, fun i => ⟨(a2 i).1, (a2 i).2.trans (wu t c i).2⟩, fun k => ⟨(a3 k).1, (a3 k).2.trans ?_⟩⟩
    rw [← wrim]
    exact ⟨fun q => ⟨q, o⟩, fun q => q.1⟩
  refine ⟨Ψ.symm, fun t c o => ?_⟩
  obtain ⟨k, kp, hk⟩ := hΨ t c o
  exact ⟨k, kp, fun e => by rw [hk, LinearEquiv.apply_symm_apply]; rfl⟩

theorem em_inj {a a' : KapE ι N1 M1 X} (h : em (I := I) a = em a') : a = a' := by
  rcases a with a | a <;> rcases a' with a' | a' <;> simp only [em, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [h]

theorem cap_pos' (hA : SysW N1 M1 X C) (c : Kap (ι ⊕ I) N1 M1 X) : 0 < (cap N1 M1 X C c).vec 2 ∧ 0 < (cap N1 M1 X C c).vec 4 := PT4.Face.cap_pos hA c

theorem vec_ne' (hA : SysW N1 M1 X C) {c c' : Kap (ι ⊕ I) N1 M1 X} {k : ℝ} (h : (cap N1 M1 X C c').vec = k • (cap N1 M1 X C c).vec) : c = c' := PT4.Face.vec_ne hA h

/-- (B1): the integer caps are positive at the cells of the box -/
theorem c0_pos' (hg : PT4.Arith.Good N1 X) {c : Ix0} (hc : c.Ok N1 M1 X.card) {t r : ℕ} (ht : t < nn N1 X) (h1 : col N1 X t < N1) (hr : r < M1) :
    0 < (cap0 N1 M1 X c).F (col N1 X t) r := by
  by_contra hn
  have k1 := (c0_signs (M1 := M1) hg hc ht r).2 (not_lt.1 hn)
  have k2 := non_out (cell hg ht) k1
  have k3 : ¬ (2 * (N1 : ℤ) ≤ xi (col N1 X t)) := by
    intro h
    rcases cell hg ht with ⟨_, q⟩ | ⟨q1, _⟩
    · omega
    · have e1 : N1 + X.card ≤ t := by exact_mod_cast q1
      have e2 := col_int hg (a := t - X.card) (by omega) (by simp only [nn] at ht; omega)
      rw [Nat.sub_add_cancel (by omega)] at e2
      rw [e2] at h1
      have : t - X.card < N1 := by exact_mod_cast h1
      omega
  rcases k2 with k2 | k2 <;> omega

end

/-- for each finite set Xi of algebraic numbers and each q there is a base with (1.2), (B2), (B3), whose cells of OK avoid the square with the centre
(b,k) and the size q, whose caps are positive at the cells of the square (B1), and that has the columns b + x (x in Xi) and all integer columns and rows of the square -/
theorem win_base (Xi : Finset ℝ) (hXi : ∀ x ∈ Xi, IsAlgebraic ℚ x) (q : ℕ) :
    ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (B : Base n m κ) (co : ZMod n → ℝ) (ro : ZMod m → ℝ) (b k : ℕ), B.Good ∧
      (∀ t c e, B.A t c e = e 0 + e 1 * co t + e 2 * co t ^ 2 + e 3 * ro c + e 4 * ro c ^ 2) ∧
      (∀ t c, B.ok t c → (q : ℝ) < |co t - b| ∨ (q : ℝ) < |ro c - k|) ∧
      (∀ t c, |co t - b| ≤ q → |ro c - k| ≤ q → ∀ a, 0 < B.A t c (B.cap a)) ∧
      (∀ x ∈ Xi, |x| ≤ q → ∃ t, co t = b + x) ∧ (∀ j : ℤ, |j| ≤ (q : ℤ) → ∃ t, co t = b + j) ∧ (∀ j : ℤ, |j| ≤ (q : ℤ) → ∃ c, ro c = k + j) ∧
      (∀ a, 0 < B.cap a 2 ∧ 0 < B.cap a 4) ∧ (∀ a a' (l : ℝ), B.cap a' = l • B.cap a → a = a') ∧ (∀ i, B.v i 3 = 0 ∧ B.v i 4 = 0) ∧ ∀ i, B.u i 1 = 0 ∧ B.u i 2 = 0 := by
  classical
  let R : ℝ := 2 * q + 2
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  let D : Unit → Ell := fun _ => ⟨1, 1, R ^ 2, 0, 0⟩
  let S : Unit → Finset (ℝ × ℤ) := fun _ => {(R, 0), (-R, 0), (0, 2 * (q : ℤ) + 2), (0, -(2 * (q : ℤ) + 2))}
  have DF : ∀ i x z, (D i).F x z = x ^ 2 + z ^ 2 - R ^ 2 := fun i x z => by simp only [D, Ell.F]; ring
  have RA : IsAlgebraic ℚ R := by
    have : R = ((2 * q + 2 : ℕ) : ℝ) := by simp only [R]; push_cast; ring
    rw [this]; exact isAlgebraic_natCast _
  have mS : ∀ (i : Unit) (p : ℝ × ℤ), p ∈ S i ↔ p = (R, 0) ∨ p = (-R, 0) ∨ p = (0, 2 * (q : ℤ) + 2) ∨ p = (0, -(2 * (q : ℤ) + 2)) := fun i p => by simp only [S, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨b, k, N1, M1, n, X, C, hA, hb, hk, hN, hM, hC, hpos, hcol, h4⟩ := windowX (I := Unit) D (fun _ => ⟨one_pos, one_pos⟩) S
    (fun i => ⟨(R, 0), (mS i _).2 (.inl rfl)⟩)
    (fun i p hp => by
      rcases (mS i p).1 hp with rfl | rfl | rfl | rfl
      · exact RA
      · exact RA.neg
      · exact isAlgebraic_zero
      · exact isAlgebraic_zero)
    (fun i p hp => by
      have : (D i).F p.1 p.2 = 0 := by
        rw [DF i]
        rcases (mS i p).1 hp with rfl | rfl | rfl | rfl <;> simp only [R] <;> push_cast <;> ring
      exact ⟨this, fun j => this.ge⟩)
    (fun i e he => by
      have e1 := he _ ((mS i _).2 (.inl rfl))
      have e2 := he _ ((mS i _).2 (.inr (.inl rfl)))
      have e3 := he _ ((mS i _).2 (.inr (.inr (.inl rfl))))
      have e4 := he _ ((mS i _).2 (.inr (.inr (.inr rfl))))
      push_cast at e1 e2 e3 e4
      have Rp : (0 : ℝ) < R := by simp only [R]; positivity
      have hRR : (2 * (q : ℝ) + 2) = R := rfl
      rw [hRR] at e3 e4
      have a1 : e 1 = 0 := by
        have : e 1 * R = 0 := by linear_combination (e1 - e2) / 2
        exact (mul_eq_zero.1 this).resolve_right Rp.ne'
      have a3 : e 3 = 0 := by
        have : e 3 * R = 0 := by linear_combination (e3 - e4) / 2
        exact (mul_eq_zero.1 this).resolve_right Rp.ne'
      have a4 : e 4 = e 2 := by
        have : (e 4 - e 2) * R ^ 2 = 0 := by rw [a1] at e1; rw [a3] at e3; linear_combination e3 - e1
        have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 Rp.ne')
        linarith
      have a0 : e 0 = -(e 2 * R ^ 2) := by rw [a1] at e1; linear_combination e1
      exact ⟨e 2, fun x z => by rw [DF i, a1, a3, a4, a0]; ring⟩)
    (fun i j _ _ => Subsingleton.elim _ _) Xi hXi (q + 1)
  have L := layout hA
  have gg : PT4.Arith.Good N1 X := hA.hX
  have rv : ∀ j : ℤ, |j| ≤ (q : ℤ) → ∃ z : ℕ, z < M1 ∧ (z : ℝ) = k + j := fun j hj => by
    have := abs_le.1 hj
    refine ⟨((k : ℤ) + j).toNat, by omega, ?_⟩
    have e : ((((k : ℤ) + j).toNat : ℤ) : ℝ) = (((k : ℤ) + j : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at e; exact e
  have inj : ∀ x : ℝ, x ∈ Cols N1 X → ∃ t : ZMod (nn N1 X), col N1 X t.val = x := fun x hx => by
    obtain ⟨t, ht, e⟩ := col_surj gg (x := x) (by
      rcases hx with a | ⟨a, a1, a2⟩
      · exact Or.inl a
      · exact Or.inr ⟨a, by omega, a2⟩)
    exact ⟨(t : ZMod (nn N1 X)), by rw [vt ht, e]⟩
  refine ⟨nn N1 X, mm M1, KapE (Fin n) N1 M1 X, inferInstance, wbase N1 M1 X C, fun t => col N1 X t.val, fun c => (c.val : ℝ), b, k, wgood hA h4, wA_eq, ?_, ?_, ?_, ?_, ?_,
    fun a => cap_pos' hA (em a), fun a a' l h => em_inj (vec_ne' hA h), fun i => by simp [wbase, vec], fun i => by simp [wbase, vec]⟩
  · -- OK avoids the square
    intro t c o
    by_contra hn
    push Not at hn
    have := o (.inl (.inr ()))
    have e : PT4.Arith.val N1 M1 X C (.inl (.inr ())) t c = (col N1 X t.val - b) ^ 2 + ((c.val : ℝ) - k) ^ 2 - R ^ 2 := by
      show (C (.inr ())).F _ _ = _
      rw [hC (), shift_F, DF ()]
    rw [e] at this
    have s1 : (col N1 X t.val - b) ^ 2 ≤ (q : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn.1 2
    have s2 : ((c.val : ℝ) - k) ^ 2 ≤ (q : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn.2 2
    simp only [R] at this
    nlinarith
  · intro t c h1 h2 a
    rw [wcap]
    have r1 := (abs_le.1 h1).2
    have r2 := abs_le.1 h2
    have hN' : (2 * b + (q + 1 : ℕ) : ℝ) ≤ N1 := by exact_mod_cast hN
    have hM' : (2 * k + (q + 1 : ℕ) : ℝ) ≤ M1 := by exact_mod_cast hM
    push_cast at hN' hM'
    have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rcases a with i | d
    · refine hpos i _ _ ?_
      push_cast; linarith
    · refine c0_pos' gg d.2 (ZMod.val_lt t) (by linarith) ?_
      have : (c.val : ℝ) < M1 := by linarith
      exact_mod_cast this
  · intro x hx _
    obtain ⟨t, e⟩ := inj _ (hcol x hx)
    exact ⟨t, by show col N1 X t.val = _; rw [e]; ring⟩
  · intro j hj
    have := abs_le.1 hj
    obtain ⟨t, e⟩ := inj ((b : ℝ) + j) (Or.inr ⟨((b : ℤ) + j).toNat, by omega, by
      have e : ((((b : ℤ) + j).toNat : ℤ) : ℝ) = (((b : ℤ) + j : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e; exact e.symm⟩)
    exact ⟨t, e⟩
  · intro j hj
    obtain ⟨z, h1, h2⟩ := rv j hj
    exact ⟨(z : ZMod (mm M1)), by show (((z : ZMod (mm M1)).val : ℕ) : ℝ) = _; rw [vr (by simp only [mm]; omega), h2]⟩

end PT4.Dim

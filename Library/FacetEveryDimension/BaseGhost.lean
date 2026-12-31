/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetKAllDim.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A WINDOW WITH MOVING COLUMNS AND ONE GHOST CAP, and the SORTED COLUMNS. `ghost_win`: the columns -(R+1), X y 0, .., X y (n-1), R+1 and the rows -(R+1), .., R+1 with the one cap x^2 + z^2 = R^2 are a window (`PT4.Fb.Win`), if the columns contain -R, 0, R and the sign of (X y j)^2 + r^2 - R^2 does not depend on y. `sortc`: finitely many real functions of y with an order that does not depend on y are sorted into strictly increasing columns, and equal ones become one column.
(1) The cap is > 0 at the border: (R+1)^2 > R^2. It is < 0 at (0,0). It is fixed by its four zero cells (R,0), (-R,0), (0,R), (0,-R). All other fields speak of a second cap or of pins; there are none. The windows have the same faces by the lattice lemma for the grid with this one cap. (2) Take the values at one y0, sort them, choose one name for each value. The order is the same for each y.

Notes on the statements. No cited theorem.

=== STATEMENTS
* ghost_win, sortc : A window with moving columns and one further cap x^2 + z^2 = R^2 is a window in the sense (`ghost_win`). Finitely many real functions whose order does not depend on the class can be sorted into strictly increasing columns (`sortc`).
-/

/-! # Facet every dimension: base ghost

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

open PT4.Cls (gvec Inc1 PG sv Grid Same)

open PT4.Fb (Win bx)

open PT4.Fv (E5)

namespace PT4.Dm

theorem bx_mid (a b : ℝ) {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : bx a b v (j.val + 1) = v j := by
  unfold PT4.Fb.bx
  rw [ite_eq_right (by omega), dite_eq_left (by omega : j.val + 1 - 1 < n)]; rfl

theorem bx_last (a b : ℝ) {n : ℕ} (v : Fin n → ℝ) : bx a b v (n + 1) = b := by
  unfold PT4.Fb.bx
  rw [ite_eq_right (by omega), dite_eq_right (by omega : ¬ n + 1 - 1 < n)]

theorem bx_cases {n : ℕ} {t : ℕ} (ht : t < n + 2) : t = 0 ∨ (∃ j : Fin n, t = j.val + 1) ∨ t = n + 1 := by
  by_cases a : t = 0
  · exact .inl a
  by_cases b : t = n + 1
  · exact .inr (.inr b)
  exact .inr (.inl ⟨⟨t - 1, by omega⟩, by show t = t - 1 + 1; omega⟩)

theorem bx_inc {a b : ℝ} (ab : a < b) {n : ℕ} {v : Fin n → ℝ} (hv : StrictMono v) (h : ∀ j, a < v j ∧ v j < b) : Inc1 (n + 2) (bx a b v) := by
  intro i j ij hj
  rcases bx_cases (n := n) (show i < n + 2 by omega) with rfl | ⟨i, rfl⟩ | rfl
  · rcases bx_cases hj with rfl | ⟨j, rfl⟩ | rfl
    · omega
    · rw [bx_mid]; exact (h j).1
    · rw [bx_last]; exact ab
  · rcases bx_cases hj with rfl | ⟨j, rfl⟩ | rfl
    · omega
    · rw [bx_mid, bx_mid]; exact hv (show i.val < j.val by omega)
    · rw [bx_mid, bx_last]; exact (h i).2
  · omega

/-- the ghost cap -/
def ghost (R : ℕ) : Ell := ⟨1, 1, (R : ℝ) ^ 2, 0, 0⟩

theorem ghost_F (R : ℕ) (x z : ℝ) : (ghost R).F x z = x ^ 2 + z ^ 2 - (R : ℝ) ^ 2 := by simp only [ghost, Ell.F]; ring

theorem ghost_win {S : Type} {n : ℕ} (R : ℕ) (hR : 1 ≤ R) {a b : ℝ} (ha : a = -((R : ℝ) + 1)) (hb : b = (R : ℝ) + 1) (X : S → Fin n → ℝ) (hm : ∀ y, StrictMono (X y)) (hX : ∀ y j, a < X y j ∧ X y j < b)
    (h1 : ∃ j, ∀ y, X y j = R) (h2 : ∃ j, ∀ y, X y j = -R) (h3 : ∃ j, ∀ y, X y j = 0)
    (sg : ∀ y y' j (r : ℤ), (X y j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 < (R : ℝ) ^ 2) ∧ (X y j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2 ↔ X y' j ^ 2 + (r : ℝ) ^ 2 = (R : ℝ) ^ 2)) :
    Win (n + 2) (2 * R + 3) (fun y => bx a b (X y)) (fun r => a + (r : ℝ)) (fun _ (_ : Unit) => ghost R) (fun _ (o : Empty) => (o.elim : Ell)) (fun _ (j : Empty) => (j.elim : ℝ × ℝ)) (fun _ (j : Empty) => (j.elim : ℝ × ℝ))
      (fun j _ => j.elim) (fun j _ => j.elim) (fun j _ => j.elim) := by
  have R1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have ab : a < b := by rw [ha, hb]; linarith
  have a2 : a ^ 2 = ((R : ℝ) + 1) ^ 2 := by rw [ha]; ring
  have b2 : b ^ 2 = ((R : ℝ) + 1) ^ 2 := by rw [hb]
  have n0 : 0 < n := by obtain ⟨j, -⟩ := h1; exact j.pos
  have inc : ∀ y, Inc1 (n + 2) (bx a b (X y)) := fun y => bx_inc ab (hm y) (hX y)
  have incg : Inc1 (2 * R + 3) (fun r => a + (r : ℝ)) := fun i j ij _ => by
    have : (i : ℝ) < j := by exact_mod_cast ij
    show a + (i : ℝ) < a + (j : ℝ); linarith
  have gl : a + ((2 * R + 3 - 1 : ℕ) : ℝ) = b := by rw [show 2 * R + 3 - 1 = 2 * R + 2 by omega, ha, hb]; push_cast; ring
  have g0 : a + ((0 : ℕ) : ℝ) = a := by push_cast; ring
  have gz : ∀ r : ℕ, a + (r : ℝ) = (((r : ℤ) - (R + 1) : ℤ) : ℝ) := fun r => by rw [ha]; push_cast; ring
  have bl : ∀ y, bx a b (X y) (n + 2 - 1) = b := fun y => bx_last a b (X y)
  have b0 : ∀ y, bx a b (X y) 0 = a := fun y => rfl
  -- the signs at the cells
  have big : ∀ {x : ℝ}, (x = a ∨ x = b) → ∀ z : ℝ, 0 < (ghost R).F x z ∧ 0 < (ghost R).F z x := by
    intro x hx z
    have : x ^ 2 = ((R : ℝ) + 1) ^ 2 := by rcases hx with rfl | rfl <;> assumption
    rw [ghost_F, ghost_F, this]
    constructor <;> nlinarith [sq_nonneg z]
  have sgn : ∀ y y' t r, t < n + 2 → ((ghost R).F (bx a b (X y) t) (a + ((r : ℕ) : ℝ)) < 0 ↔ (ghost R).F (bx a b (X y') t) (a + ((r : ℕ) : ℝ)) < 0) ∧
      ((ghost R).F (bx a b (X y) t) (a + ((r : ℕ) : ℝ)) = 0 ↔ (ghost R).F (bx a b (X y') t) (a + ((r : ℕ) : ℝ)) = 0) := by
    intro y y' t r ht
    rcases bx_cases ht with rfl | ⟨j, rfl⟩ | rfl
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [bx_mid, bx_mid, ghost_F, ghost_F, gz]
      obtain ⟨u, v⟩ := sg y y' j ((r : ℤ) - (R + 1))
      exact ⟨by rw [sub_neg, sub_neg]; exact u, by rw [sub_eq_zero, sub_eq_zero]; exact v⟩
    · rw [bx_last, bx_last]; exact ⟨Iff.rfl, Iff.rfl⟩
  have sub : ∀ k k' : Unit ⊕ Empty, k = k' := by rintro (⟨⟩ | e) (⟨⟩ | e') <;> first | rfl | exact e.elim | exact e'.elim
  have sel : ∀ k : Unit ⊕ Empty, (Sum.elim (fun _ : Unit => ghost R) (fun o : Empty => (o.elim : Ell)) k) = ghost R := by rintro (⟨⟩ | e); exacts [rfl, e.elim]
  have G : ∀ y, Grid (n + 2) (2 * R + 3) (bx a b (X y)) (fun r => a + (r : ℝ)) (Sum.elim (fun _ : Unit => ghost R) (fun o : Empty => (o.elim : Ell))) := fun y =>
    { hn := by omega, hm := by omega, hf := inc y, hg := incg
      pos := fun k => by rw [sel]; exact ⟨one_pos, one_pos⟩
      nb0 := fun c c' ne => absurd (sub c c') ne
      nb := fun c c' ne => absurd (sub c c') ne
      bdA := fun k r _ => by rw [sel, bl]; exact ⟨(big (.inl rfl) _).1.le, (big (.inr rfl) _).1.le⟩
      bdB := fun k t _ => by rw [sel]; exact ⟨(big (.inl g0) _).2.le, (big (.inr gl) _).2.le⟩ }
  -- the row of an integer
  have rowz : ∀ z : ℤ, |z| ≤ R → ∃ r : ℕ, r < 2 * R + 3 ∧ a + (r : ℝ) = z := by
    intro z hz
    rw [abs_le] at hz
    refine ⟨(z + (R + 1)).toNat, by omega, ?_⟩
    have : (((z + (R + 1)).toNat : ℤ) : ℝ) = ((z + (R + 1) : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    push_cast at this
    rw [this, ha]; ring
  refine
    { hn := by omega, hm := by omega, hf := inc, hg := incg
      posD := fun _ _ => ⟨one_pos, one_pos⟩
      posW := fun _ o => o.elim
      bA := fun y k r _ => by rw [sel, bl]; exact ⟨(big (.inl rfl) _).1, (big (.inr rfl) _).1⟩
      bB := fun y k t _ => by rw [sel]; exact ⟨(big (.inl g0) _).2, (big (.inr gl) _).2⟩
      hole := fun y k => ?_
      far := fun y _ x z h => ?_
      same := fun y y' _ t r ht _ => sgn y y' t r ht
      wnn := fun _ o => o.elim
      wz := fun _ _ o => o.elim
      prop := fun _ _ _ _ _ => rfl
      lockD := fun y _ e he => ?_
      pA := fun _ j => j.elim
      pB := fun _ j => j.elim
      pz := fun _ j => j.elim
      dj := fun _ j => j.elim
      wj := fun _ j => j.elim
      ky := fun _ j => j.elim
      kw := fun _ o => o.elim
      inj := fun _ o => o.elim
      new := fun _ o => o.elim
      lat := fun y y' φ h => ?_ }
  · obtain ⟨j, hj⟩ := h3
    obtain ⟨r, hr, er⟩ := rowz 0 (by simp)
    refine ⟨j.val + 1, r, by omega, hr, ?_⟩
    rw [sel, bx_mid, hj, er, ghost_F]; push_cast; nlinarith
  · rw [bl, gl] at h
    rw [ghost_F]
    rcases h with h | h
    · nlinarith [sq_nonneg z]
    · nlinarith [sq_nonneg x]
  · -- the four cells
    have cell : ∀ (j : Fin n) (x : ℝ) (z : ℤ), X y j = x → |z| ≤ R → x ^ 2 + (z : ℝ) ^ 2 = (R : ℝ) ^ 2 → T (pt x) (pt (z : ℝ)) e = 0 := by
      intro j x z hx hz e0
      obtain ⟨r, hr, er⟩ := rowz z hz
      have v0 : (ghost R).F (bx a b (X y) (j.val + 1)) (a + (r : ℝ)) = 0 := by rw [bx_mid, hx, er, ghost_F, e0, sub_self]
      have := he (j.val + 1) r (by omega) hr v0 fun _ => v0.ge
      rwa [bx_mid, hx, er] at this
    obtain ⟨j1, h1⟩ := h1; obtain ⟨j2, h2⟩ := h2; obtain ⟨j3, h3⟩ := h3
    have e1 := cell j1 R 0 (h1 y) (by simp) (by push_cast; ring)
    have e2 := cell j2 (-R) 0 (h2 y) (by simp) (by push_cast; ring)
    have e3 := cell j3 0 R (h3 y) (by simp) (by push_cast; ring)
    have e4 := cell j3 0 (-R) (h3 y) (by simp) (by push_cast; ring)
    simp only [T, pt] at e1 e2 e3 e4
    push_cast at e1 e2 e3 e4
    have Rp : (R : ℝ) ≠ 0 := by positivity
    have a1 : e 1 = 0 := by
      have : e 1 * R = 0 := by linear_combination (e1 - e2) / 2
      exact (mul_eq_zero.1 this).resolve_right Rp
    have a3 : e 3 = 0 := by
      have : e 3 * R = 0 := by linear_combination (e3 - e4) / 2
      exact (mul_eq_zero.1 this).resolve_right Rp
    have a4 : e 4 = e 2 := by
      have : (e 4 - e 2) * (R : ℝ) ^ 2 = 0 := by rw [a1] at e1; rw [a3] at e3; linear_combination e3 - e1
      have := (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 Rp)
      linarith
    have a0 : e 0 = -(e 2 * (R : ℝ) ^ 2) := by rw [a1] at e1; linear_combination e1
    refine ⟨e 2, ?_⟩
    ext i; fin_cases i <;> simp [ghost, Ell.vec, a0, a1, a3, a4]
  · exact PT4.Cls.lattice (G y) (G y') (fun k t r ht _ => by rw [sel]; exact sgn y y' t r ht) φ h

/-- SORTED COLUMNS -/
theorem sortc {S ι : Type} [Finite ι] (y0 : S) (w : S → ι → ℝ) (hw : ∀ y y' i i', w y i ≤ w y i' → w y' i ≤ w y' i') :
    ∃ (n : ℕ) (c : Fin n → ι), (∀ y, StrictMono fun j => w y (c j)) ∧ ∀ i, ∃ j, ∀ y, w y i = w y (c j) := by
  classical
  have := Fintype.ofFinite ι
  let Z : Finset ℝ := Finset.univ.image (w y0)
  let e := Z.orderIsoOfFin rfl
  have ex : ∀ j : Fin Z.card, ∃ i, w y0 i = (e j).1 := fun j => by
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 (e j).2
    exact ⟨i, h⟩
  choose c hc using ex
  refine ⟨Z.card, c, fun y j j' h => ?_, fun i => ?_⟩
  · by_contra k
    have := hw y y0 _ _ (not_lt.1 k)
    rw [hc, hc] at this
    exact absurd ((e.strictMono h : (e j).1 < (e j').1)) (not_lt.2 this)
  · have hj := hc (e.symm ⟨w y0 i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    rw [e.apply_symm_apply] at hj
    exact ⟨_, fun y => le_antisymm (hw y0 y _ _ hj.ge) (hw y0 y _ _ hj.le)⟩

end PT4.Dm

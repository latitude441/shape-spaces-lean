/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.RestrictNoNames.Same

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

A LINEAR MAP THAT PERMUTES THE VERTEX RAYS OF TWO LARGER POLYTOPES THAT CONTAIN ONE WIDE HOST. The vertex vectors are those of a system on the host (columns, rows, caps) and finitely many FURTHER vectors z w (w in W), about which only one thing is asked: they are not in the plane of the column sides. If the number N1 of columns is large against the rows, the caps, the further columns and W, then on the column sides the map is a factor times the identity and X = X', or X' contains L - x for each x in X.
(A) `cols`: let (u, v) be the last two coordinates of a vector that is no column side; (u, v) is not (0, 0). For all but finitely many e the numbers v + e u are not 0 for all these vectors. `toCols` needs only the directions u : v, and v + e u in the place of v does not change which directions are equal. A further vector has its own code. So columns go to columns. (B) `third`: among the caps cD(3j), 1 <= j <= J, at most |W| go to further vectors.

Notes on the statements. No polytope is needed for this statement. The further vectors can have the last coordinate 0 or negative. No cited theorem.

=== STATEMENTS
* shear : One shear makes the second coordinate of finitely many vectors not 0
* rest : All other names go to other names
* bad2 : Few codes belong to names that are not standard column caps
-/

/-! # Facet family nameless: same

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls PT4.Ng

open PT4.Cls (VV Qc gv)

namespace PT4.Fw

/-- one shear makes the second coordinate of finitely many vectors not 0 -/
theorem shear {Y : Type} [Finite Y] (u v : Y → ℝ) (h : ∀ y, ¬ (u y = 0 ∧ v y = 0)) : ∃ e : ℝ, ∀ y, v y + e * u y ≠ 0 := by
  obtain ⟨e, he⟩ := (Set.finite_range fun y => -v y / u y).infinite_compl.nonempty
  refine ⟨e, fun y q => he ⟨y, ?_⟩⟩
  have u0 : u y ≠ 0 := fun k => h y ⟨k, by rw [k] at q; linarith⟩
  show -v y / u y = e
  rw [div_eq_iff u0]; linarith

section

variable {ι W : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell} {z z' : W → Fin 5 → ℝ}

/-- the vectors of the host and the further vectors -/
noncomputable abbrev gw (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (z : W → Fin 5 → ℝ) : VV ι N1 M1 c ⊕ W → Fin 5 → ℝ := Sum.elim (gv N1 M1 c X C) z

/-- all names that are not columns -/
abbrev YW (ι W : Type) (N1 M1 c : ℕ) : Type := YY ι N1 M1 c ⊕ W

/-- a name that is not a column, among all names -/
def nc : YW ι W N1 M1 c → VV ι N1 M1 c ⊕ W := Sum.map Sum.inr id

variable {σ : VV ι N1 M1 c ⊕ W ≃ VV ι N1 M1 c ⊕ W} {Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {l : VV ι N1 M1 c ⊕ W → ℝ}

theorem spl (v : VV ι N1 M1 c ⊕ W) : (∃ t, v = .inl (.inl t)) ∨ ∃ y, v = nc y := by
  rcases v with (t | y) | w
  exacts [Or.inl ⟨t, rfl⟩, Or.inr ⟨.inl y, rfl⟩, Or.inr ⟨.inr w, rfl⟩]

theorem nc_inj : Function.Injective (nc : YW ι W N1 M1 c → _) := Sum.map_injective.2 ⟨Sum.inr_injective, Function.injective_id⟩

/-- all other names go to other names -/
theorem rest [Finite ι] (hc : ∀ t, ∃ t', σ (.inl (.inl t)) = .inl (.inl t')) (y : YW ι W N1 M1 c) : ∃ y', σ (nc y) = nc y' := by
  choose τ hτ using hc
  have i : Function.Injective τ := fun a b e => Sum.inl_injective (Sum.inl_injective (σ.injective (by rw [hτ, hτ, e])))
  have s := Finite.surjective_of_injective i
  rcases spl (σ (nc y)) with ⟨t', e⟩ | q
  · obtain ⟨t, rfl⟩ := s t'
    rw [← hτ] at e
    have := σ.injective e
    rcases y with y | w <;> simp [nc] at this
  · exact q

/-- a standard column cap among all names that are not columns -/
def Gw (N1 M1 c : ℕ) (X : Finset ℝ) (y : YW ι W N1 M1 c) : Prop := ∃ y0, y = .inl y0 ∧ Gd N1 M1 c X y0

open Classical in
/-- few codes belong to names that are not standard column caps -/
theorem bad2 [Fintype ι] [Fintype W] (hA : Wk N1 X C) (h : X.card = c) (S : Finset ℕ) (y : ℕ → YW ι W N1 M1 c) (hy : Set.InjOn y S) (hb : ∀ j ∈ S, ¬ Gw N1 M1 c X (y j)) :
    S.card ≤ 9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) := by
  let y0 : ℕ → YY ι N1 M1 c := fun j => (y j).elim id fun _ => .inl 0
  have p := Finset.card_filter_add_card_filter_not (s := S) (fun j => (y j).isLeft = true)
  have l1 : ∀ j ∈ S.filter (fun j => (y j).isLeft = true), y j = .inl (y0 j) := fun j hj => by
    have := (Finset.mem_filter.1 hj).2
    rcases e : y j with a | a
    · simp [y0, e]
    · rw [e] at this; simp at this
  have a := bad hA h (S.filter fun j => (y j).isLeft = true) y0 (fun i hi j hj q => hy (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 (by rw [l1 i hi, l1 j hj, q]))
    fun j hj q => hb j (Finset.mem_filter.1 hj).1 ⟨_, l1 j hj, q⟩
  have b : (S.filter fun j => ¬ (y j).isLeft = true).card ≤ Fintype.card W := by
    have l2 : ∀ j ∈ S.filter (fun j => ¬ (y j).isLeft = true), ∃ w, y j = .inr w := fun j hj => by
      have := (Finset.mem_filter.1 hj).2
      rcases e : y j with a | a
      · rw [e] at this; simp at this
      · exact ⟨a, rfl⟩
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset W).image Sum.inr) y (fun j hj => ?_) fun i hi j hj q => hy (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hj).1 q).trans Finset.card_image_le
    obtain ⟨w, hw⟩ := l2 j hj
    rw [hw]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  omega

end

end PT4.Fw

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Cut
public import Library.FacetEveryDimension.CutDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

PART 4, THE CUTS ALONG THE EDGES OF THE TOP IN EVERY DIMENSION (Lemma 3), part 2: the extreme rays of the capped cones.
SETTING. Cuts: E^r_l = sum_i a^r_i H_(tri l i) - e (s + k_r t_l) (`Ecut`), t_l = 0, 1 at the two ends of l, k = c (0, 1, 2, q); h_v = sum_m H_(Hv v m) - 40 e s; X+ = { H_n >= 0, ph >= 0, E^r_l >= 0 }. `Par η c`: k_r t_l <= η s on X.
`Sm` = "e is small": at a point y /= 0 of X with h_v <= 0 all forms H_n off v and ph are >= 50 e s; on X all H_n + L off an edge and ph + L are >= 60 e s, L = sum_i H_(tri l i). (extreme rays) Let y be an extreme ray of X+ with all h_v(y) > 0. If no cut is 0 at y, the zeros of y are zeros of a generator, so y is a u_v (then h_v(y) < 0) or an f_b. If E^r_l(y) = 0, then sum_i H_(tri l i)(y) <= 1.3 e s, because a^r_i >= 4/5; so by h_v(y) > 0 at the two ends the last forms there are > 38 e s, all forms off l are > 38 e s and so all cuts of other edges are > 0. So only the D + 4 forms of l can be 0, and by the table at most D are (`Tab.four`). D equations in R^(D+2) have a solution that is no multiple of y: no.

Notes on the statements. Uniform in the type and in D; the tables a are free numbers (`Tab`), one table for each edge. No cited theorem.

=== STATEMENTS
* other : An edge is fixed by its three forms
-/

/-! # Facet every dimension: cutcone

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Ct

open PT4.Dm.Prm (moreB)

theorem opt_bij {D : ℕ} (f : Fin D → Fin (D + 1)) (hf : Function.Injective f) (a : Fin (D + 1)) (h : ∀ i, f i ≠ a) : Function.Bijective (fun o : Option (Fin D) => o.elim a f) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  rintro (_ | i) (_ | j) e
  · rfl
  · exact absurd e.symm (h j)
  · exact absurd e (h i)
  · exact congrArg some (hf e)

section

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
theorem _root_.PT4.Dm.Comb.split (C : Comb D G N L B) (v : G) (a : Fin D) (g : N → ℝ) : ∑ m, g (C.Hv v m) = g (C.Hv v a.castSucc) + ∑ i, g (C.tri (C.ed v a) i) := by
  have := (Equiv.ofBijective _ (opt_bij (C.q v a) (C.qi v a) a.castSucc (C.qa v a))).sum_comp fun m => g (C.Hv v m)
  rw [← this, Fintype.sum_option]
  simp only [Equiv.ofBijective_apply, Option.elim]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [C.qt])

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
theorem _root_.PT4.Dm.Comb.cases (C : Comb D G N L B) (v : G) (a : Fin D) (m : Fin (D + 1)) : m = a.castSucc ∨ ∃ i, C.q v a i = m := by
  obtain ⟨(_ | i), h⟩ := (opt_bij (C.q v a) (C.qi v a) a.castSucc (C.qa v a)).2 m
  exacts [.inl h.symm, .inr ⟨i, h⟩]

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
theorem _root_.PT4.Dm.Comb.tri_inj (C : Comb D G N L B) (l : L) : Function.Injective (C.tri l) := by
  obtain ⟨a, ha⟩ := C.at0 l
  intro i i' e
  exact C.qi (C.e0 l) a (C.hv (C.e0 l) (by rw [C.qt, C.qt, ha, e]))

omit [Fintype G] [Fintype N] [Fintype L] [Fintype B] in
/-- an edge is fixed by its three forms -/
theorem _root_.PT4.Dm.Comb.other (C : Comb D G N L B) {l l' : L} (h : ∀ i, ∃ i', C.tri l i' = C.tri l' i) : l' = l := by
  choose g hg using h
  have gi : Function.Injective g := fun i i' e => C.tri_inj l' (by rw [← hg, ← hg, e])
  have gs := Finite.injective_iff_surjective.1 gi
  obtain ⟨a', ha'⟩ := C.at0 l'
  have q1 : ∀ i, ∃ m, C.Hv (C.e0 l') m = C.tri l i := fun i => by
    obtain ⟨i', rfl⟩ := gs i
    exact ⟨C.q (C.e0 l') a' i', by rw [C.qt, ha', hg]⟩
  obtain ⟨a, ha⟩ : ∃ a, C.ed (C.e0 l') a = l := by
    rcases C.only l _ q1 with e | e <;> rw [e]
    exacts [C.at0 l, C.at1 l]
  by_cases e : a = a'
  · rw [← ha', ← ha, e]
  · exfalso
    rcases C.cases (C.e0 l') a a'.castSucc with k | ⟨i, hi⟩
    · exact e (Fin.castSucc_injective _ k).symm
    · obtain ⟨i', rfl⟩ := gs i
      refine C.qa (C.e0 l') a' i' (C.hv (C.e0 l') ?_)
      rw [C.qt, ha', ← hg, ← hi, C.qt, ha]

variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

/-- e is small -/
structure Sm (C : Comb D G N L B) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (e : ℝ) : Prop where
  e0 : 0 < e
  nc : ∀ v y, y ≠ 0 → (∀ m, 0 ≤ H (C.Hv v m) ⬝ᵥ y) → hcap C H s e v ⬝ᵥ y ≤ 0 →
    0 < s ⬝ᵥ y ∧ (∀ n, 0 ≤ H n ⬝ᵥ y) ∧ 50 * e * (s ⬝ᵥ y) ≤ ph ⬝ᵥ y ∧ ∀ n, (∀ m, C.Hv v m ≠ n) → 50 * e * (s ⬝ᵥ y) ≤ H n ⬝ᵥ y
  ne : ∀ l y, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → 60 * e * (s ⬝ᵥ y) ≤ ph ⬝ᵥ y + ∑ i, H (C.tri l i) ⬝ᵥ y ∧
    ∀ n, (∀ m, C.Hv (C.e0 l) m ≠ n) → (∀ m, C.Hv (C.e1 l) m ≠ n) → 60 * e * (s ⬝ᵥ y) ≤ H n ⬝ᵥ y + ∑ i, H (C.tri l i) ⬝ᵥ y

variable {T : L → Fin 4 → Fin D → ℝ} {η : ℝ} (hη : η ≤ 1 / 1000) (hT : ∀ l, Tab η (T l)) {th : L → EV (D + 2)} {e c q : ℝ} (hq : 0 ≤ q ∧ q ≤ 4)

end

end PT4.Dm.Ct

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Cutcone
public import Library.FacetEveryDimension.Tables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

PART 4, THE CUTS ALONG THE EDGES OF THE TOP IN EVERY DIMENSION (Lemma 3), part 3: the capped cones of all states satisfy `Geo`.
(far) At h_v(y) <= 0 each form off v is >= 50 e s, so each cut of an edge off v is >= 40 e s - 1.001 e s > 0, and h_w(y) >= 50 e s - 40 e s > 0 for w /= v. (bottom vertices) There ph = 0, so sum_i H_(tri l i) >= 60 e s and each cut is >= 48 e s - 1.001 e s > 0.
(k1) By `raysB` for the cone X+ with all h_v >= 0: each extreme ray has some h_v = 0, or is an f_b (`Rlz.extr`). (frame) `frame1`, then the H_(tri l i), s, t_l have only 0 as common zero. The D forms of an edge are independent, because without one of them the other D forms of the corner leave more than one ray (`moreB`).

Notes on the statements. The states form any type K; the state enters only by the number q j in the fourth cut, and q must be injective. Uniform in D >= 1. No cited theorem.

=== STATEMENTS
* ind : The three forms of an edge are independent
-/

/-! # Facet every dimension: cut geo

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.Ct

open PT4.Dm.Prm (raysB moreB)

variable {D : ℕ} {G N L B : Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] {C : Comb D G N L B}

variable {H : N → EV (D + 2)} {ph s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)} {T : L → Fin 4 → Fin D → ℝ} {η : ℝ} (hη : η ≤ 1 / 1000) (hT : ∀ l, Tab η (T l)) {th : L → EV (D + 2)} {e c q : ℝ} (hq : 0 ≤ q ∧ q ≤ 4)

/-- the three forms of an edge are independent -/
theorem _root_.PT4.Dm.Rlz.ind (R : Rlz C H ph s u f) (l : L) (d : Fin D → ℝ) (hd : ∀ y, ∑ i, d i * (H (C.tri l i) ⬝ᵥ y) = 0) : d = 0 := by
  classical
  by_contra hc
  obtain ⟨i0, hi⟩ : ∃ i, d i ≠ 0 := by by_contra k; push Not at k; exact hc (funext k)
  obtain ⟨a, ha⟩ := C.at0 l
  have u0 : u (C.e0 l) ≠ 0 := fun k => by have := R.us (C.e0 l); rw [k, dotProduct_zero] at this; exact zero_ne_one this
  obtain ⟨z, z1, z2⟩ := moreB (fun m => H (C.Hv (C.e0 l) m)) (Finset.univ.erase (C.q (C.e0 l) a i0)) (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega) u0
  have h3 : ∀ i, i ≠ i0 → H (C.tri l i) ⬝ᵥ z = 0 := fun i hne => by
    have := z1 (C.q (C.e0 l) a i) (by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact fun k => hne (C.qi _ _ k))
    rwa [C.qt, ha] at this
  have h4 : H (C.tri l i0) ⬝ᵥ z = 0 := by
    have := hd z
    rw [Finset.sum_eq_single i0 (fun i _ hne => by rw [h3 i hne, mul_zero]) (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_left hi
  obtain ⟨b, hb⟩ := R.uk (C.e0 l) z fun m => by
    by_cases k : m = C.q (C.e0 l) a i0
    · rw [k, C.qt, ha]; exact h4
    · exact z1 m (by simp [k])
  exact z2 b hb

theorem _root_.PT4.Dm.Rlz.f_ne (R : Rlz C H ph s u f) (b : B) : f b ≠ 0 := fun k => by have := R.fs b; rw [k, dotProduct_zero] at this; exact zero_ne_one this

end PT4.Dm.Ct

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE NUMBERS. For each 3-polytope with the vertices v_j there are rational numbers (s,g,d) for four caps at each vertex and for five further caps, and scales rho, B, N, with all the inequalities that the lock needs.
Let n(s,d) = (-2 s, (s^2-1)/2 + 3 d, d) and `nd s d u` = n(s,d).u.
(1) `dir_open`. The vertex v_j has a supporting form: there is w with w.(v_k - v_j) > 0 for all k /= j. A small change of w makes w0 /= 0. Put q = w1 - 3 w2, r = sqrt(q^2 + w0^2/4) - q > 0, s = -w0/(2r), d = w2/r. Then r^2 + 2 q r = w0^2/4, so r (s^2 - 1) = 2 q and r n(s,d) = w. So n(s,d).(v_k - v_j) > 0 for all k /= j, and by continuity this is true for all (s,d) in a small square.
(2) `inj_choice`. Finitely many infinite sets have different representatives (theorem of Hall). So all numbers s can be taken different, rational, and different from 0, 3, -3, 2, -2; and two different rational numbers d can be taken in each square.
(3) `exists_data`. Q >= 1 is a bound for all numbers, 0 < c <= 1 a bound from below for all (s_i - s_k)^2, i /= k. Take rho < c/(100 Q), B >= 32 Q/c, N >= 64 Q/c, and N a multiple of all denominators of the s_i.

Notes on the statements. `PU6.IsPolytope` is the definition; only the convex position of the v_j is used. No algebraic numbers in this file. The only finite data are the five triples `sepS`, `sepG`, `sepD`, the same for every polytope. No cited theorem beyond Mathlib.

=== STATEMENTS
* inj_choice : (2): finitely many infinite sets have different representatives
-/

/-! # Facet 3: data

An extract: this file holds only a part of the declarations of a larger file. -/

open Filter Topology

namespace PT4.Lock

/-- (2): finitely many infinite sets have different representatives -/
theorem inj_choice {I : Type} [Finite I] (T : I → Set ℚ) (hT : ∀ i, (T i).Infinite) : ∃ f : I → ℚ, Function.Injective f ∧ ∀ i, f i ∈ T i := by
  classical
  have := Fintype.ofFinite I
  choose t ht1 ht2 using fun i => (hT i).exists_subset_card_eq (Fintype.card I)
  obtain ⟨f, h1, h2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · calc s.card ≤ Fintype.card I := Finset.card_le_univ s
        _ = (t i).card := (ht2 i).symm
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem t hi))
  exact ⟨f, h1, fun i => ht1 i (h2 i)⟩

theorem rat_infinite {x η : ℝ} (hη : 0 < η) (bad : Finset ℚ) : ({q : ℚ | |(q : ℝ) - x| < η} \ (bad : Set ℚ)).Infinite := by
  obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show x < x + η by linarith)
  obtain ⟨b, b1, b2⟩ := exists_rat_btwn a2
  have ab : a < b := by exact_mod_cast b1
  refine Set.Infinite.sdiff ((Set.Ioo_infinite ab).mono fun q hq => ?_) bad.finite_toSet
  have q1 : (a : ℝ) < q := by exact_mod_cast hq.1
  have q2 : (q : ℝ) < b := by exact_mod_cast hq.2
  show |(q : ℝ) - x| < η
  rw [abs_lt]; constructor <;> linarith

end PT4.Lock

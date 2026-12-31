/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Fix i. The change of the sign of x_i is a reflection that permutes the vertices of W, and the shape space with names is compact. By the proof of Theorem E there is exactly one vertex with x_i > 0, or the vertices with x_i >= 0 are the vertices of a facet.
In the first case the changes of the other signs fix this vertex, so its other coordinates are 0. In the second case these changes keep the facet, so its hyperplane is x_i = c, and all vertices have x_i = c or x_i = -c with c not 0.
If the first case holds for one i, then a vertex has the coordinate 0 at each j other than i, so the first case holds for all j. Let a_i be the vertex with x_i > 0. The exchange of the coordinates i and j takes a_i to a_j, so the positive coordinate of a_i is a number c that does not depend on i.
A vertex with all coordinates 0 would be the midpoint of two points of W. So each vertex has a coordinate that is not 0, and it is a_i or -a_i. These are the 2d points of a cross-polytope.
If the second case holds for all i, then the exchange of the coordinates shows that |x_i| = c for all vertices and all i. By the changes of signs all 2^d points with these coordinates occur, and W is a cube.

`point_bound` (library, `Library/NamelessSpaces/NeedNoref.lean`): at most 2^d vertices. Here the group contains the d changes of one sign, and S is a point. Let W be the realization over this point; the changes of signs permute its vertices. In the first case for some i the vertex a_i has the coordinate 0 at each j other than i, so the first case holds for all j, and the vertices are the 2d points a_i and -a_i; 2d <= 2^d. In the second case for all i, a vertex is determined by the signs of its coordinates, so there are at most 2^d vertices.

=== FIDELITY
Printed (Section 8, last part): "Let G in O(d) be the group of all signed permutations of the coordinates, and let S be a point. We show that a polytope P with the properties in Theorem D for these data has at most 2^d vertices." and "W has the 2d vertices of a cross-polytope." and
"By symmetry W is a cube with the vertices (+-c,...,+-c)."
Lean: `cross_polytope_or_cube` for each d >= 1. The hypotheses are what the printed proof uses: the shape space with names is compact (it is a point in the print), and all signed permutations of the coordinates take the set of the vertices of W to itself. The conclusion gives the set of the vertices and their number, 2d or 2^d.
The bound 2^d itself is `point_bound` in the library: G is any group that contains the changes of one sign, S is any space with one point, and d >= 1. It is for each polytope with the properties (i) and (ii) of Theorem D. The exchanges of coordinates are not used.
The paper has the two shapes in the proof of Corollary 8.4 and does not print the bound 2^d.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `cross_polytope_or_cube` STRONGER: it holds for each compact shape space with names and each d >= 1; the printed place is the proof of Corollary 8.4, where d >= 3.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge PL.N2 PL.N2.NoRef
open PT4.MirC (compact_mirror)
open PT4Fin (Eh hom face_vertex)

/-- The set of the vertices of `w` is kept by all signed permutations of the coordinates. -/
def SignedPermutationsKeep {V : Type} {d : ℕ} (w : V → Fin d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (a : V), ∃ b, w b = fun i => ((ε i : ℤ) : ℝ) * w a (σ i)

/-- **Section 8, last part.** Let `W` be a realization of a `d`-polytope `P` whose shape space with names is compact, for example a point, and let all signed permutations of the coordinates permute the vertices of `W`.
Then the vertices of `W` are the `2d` points `± c e_i` of a cross-polytope, or the `2^d` points `(± c, …, ± c)` of a cube, for a number `c > 0`. -/
theorem cross_polytope_or_cube {V : Type} [Finite V] {d : ℕ} (hd : 1 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (hK : CompactSpace (ShapeSpace v)) (w : Realization v) (hG : SignedPermutationsKeep w.1) :
    (Nat.card V = 2 * d ∧ ∃ c : ℝ, 0 < c ∧ Set.range w.1 = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)}) ∨
      (Nat.card V = 2 ^ d ∧ ∃ c : ℝ, 0 < c ∧ Set.range w.1 = {x | ∀ i, x i = c ∨ x i = -c}) := by
  classical
  have := Fintype.ofFinite V
  have hw := w.2.1
  have winj : Function.Injective w.1 := hw.2.injective
  have hK : CompactSpace (PT4.G.Cls v) := hK
  have cardV : ∀ {ι : Type} (ψ : ι → Fin d → ℝ), Function.Injective ψ → Set.range w.1 = Set.range ψ → Nat.card V = Nat.card ι := fun ψ hψ e => by
    rw [← Nat.card_range_of_injective winj, e, Nat.card_range_of_injective hψ]
  have hs : ∀ i k, ∃ j, w.1 j = NoRef.flip i (w.1 k) := fun i k => by
    obtain ⟨b, hb⟩ := hG 1 (fun j => if j = i then -1 else 1) k
    refine ⟨b, hb.trans (funext fun j => ?_)⟩
    rcases eq_or_ne j i with rfl | h
    · simp [flip_self]
    · simp [h, flip_ne h]
  have hp : ∀ i j k, ∃ b, w.1 b j = w.1 k i := fun i j k => by
    obtain ⟨b, hb⟩ := hG (Equiv.swap i j) (fun _ => 1) k
    exact ⟨b, by rw [hb]; simp⟩
  choose σ hσ using hs
  -- one coordinate
  have one : ∀ i, (∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a) ∨ ∃ c, c ≠ 0 ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := fun i => by
    rcases compact_mirror hv hK (v := v) w (TT_refl i) (fun k => ⟨σ i k, by rw [TT_flip, hσ]⟩) with ⟨a, ha, ua⟩ | hA
    · left
      have ha : 0 < w.1 a i := ha
      have ua : ∀ k, 0 < w.1 k i → k = a := ua
      refine ⟨a, ha, fun j hj => ?_, ua⟩
      have e := ua (σ j a) (by rw [hσ, flip_ne hj.symm]; exact ha)
      have := congrFun (hσ j a) j
      rw [e, flip_self] at this; linarith
    · right
      have hA : PT4Fin.IsFacet w.1 {k | 0 ≤ w.1 k i} := hA
      obtain ⟨g, g0, gA⟩ := (PT4.G.face_iff _ _).1 hA.1
      have gA : ∀ k, 0 ≤ w.1 k i ↔ g (1, w.1 k) = 0 := fun k => by
        have := congrArg (fun Z => k ∈ Z) gA; simpa using this
      have other : ∀ k, ¬ 0 ≤ w.1 k i → 0 ≤ w.1 (σ i k) i := fun k hk => by rw [hσ, flip_self]; linarith [not_le.1 hk]
      have u0 : ∀ j, j ≠ i → g (0, Pi.single j 1) = 0 := fun j hj => by
        by_contra q
        have z : ∀ k, 0 ≤ w.1 k i → w.1 k j = 0 := fun k hk => by
          have h1 := (gA k).1 hk
          have h2 := (gA (σ j k)).1 (by rw [hσ, flip_ne hj.symm]; exact hk)
          rw [hσ, form_flip, h1] at h2
          exact (mul_eq_zero.1 (by linarith : w.1 k j * g (0, Pi.single j 1) = 0)).resolve_right q
        obtain ⟨k, hk⟩ := not_flat hw j
        apply hk
        by_cases c : 0 ≤ w.1 k i
        · exact z k c
        · have := z _ (other k c); rwa [hσ, flip_ne hj] at this
      have val : ∀ k, g (1, w.1 k) = g (1, 0) + w.1 k i * g (0, Pi.single i 1) := fun k => by
        rw [form_split, Finset.sum_eq_single i (fun j _ hj => by rw [u0 j hj, mul_zero]) (fun q => absurd (Finset.mem_univ i) q)]
      obtain ⟨k0, hk0⟩ := not_flat hw i
      obtain ⟨k1, hk1⟩ : ∃ k, 0 ≤ w.1 k i := by
        by_cases c : 0 ≤ w.1 k0 i
        exacts [⟨k0, c⟩, ⟨_, other k0 c⟩]
      have ui : g (0, Pi.single i 1) ≠ 0 := fun q => hA.2.1 (Set.eq_univ_of_forall fun k => by
        have h1 := (gA k1).1 hk1
        rw [val, q, mul_zero] at h1
        exact (gA k).2 (by rw [val, q, mul_zero]; exact h1))
      have on : ∀ k, 0 ≤ w.1 k i → w.1 k i = -g (1, 0) / g (0, Pi.single i 1) := fun k hk => by
        have := (gA k).1 hk
        rw [val] at this
        rw [eq_div_iff ui]; linarith
      have all : ∀ k, w.1 k i = -g (1, 0) / g (0, Pi.single i 1) ∨ w.1 k i = -(-g (1, 0) / g (0, Pi.single i 1)) := fun k => by
        by_cases c : 0 ≤ w.1 k i
        · exact Or.inl (on k c)
        · right
          have := on _ (other k c)
          rw [hσ, flip_self] at this; linarith
      refine ⟨_, fun q => hk0 ?_, all⟩
      rcases all k0 with h | h
      · rw [h, q]
      · rw [h, q, neg_zero]
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases P : ∃ i, ∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a
  · -- a cross-polytope
    left
    obtain ⟨i0, a0, h1, h2, h3⟩ := P
    have allP : ∀ i, ∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a := fun i => by
      rcases eq_or_ne i i0 with rfl | ne
      · exact ⟨a0, h1, h2, h3⟩
      rcases one i with h | ⟨c, c0, hc⟩
      · exact h
      · exfalso
        rcases hc a0 with q | q <;> rw [h2 i ne] at q
        · exact c0 q.symm
        · exact c0 (by linarith)
    choose a a1 a2 a3 using allP
    have nz : ∀ k, ∃ i, w.1 k i ≠ 0 := fun k => by
      by_contra q
      push Not at q
      have k0 : w.1 k = 0 := funext q
      obtain ⟨g, g0, gz⟩ := (PT4.G.face_iff _ _).1 (face_vertex w.1 hw.2 k)
      have gk : g (1, 0) = 0 := by
        have : k ∈ ({k} : Set V) := rfl
        rw [gz] at this; have this : g (1, w.1 k) = 0 := this; rwa [k0] at this
      let i : Fin d := ⟨0, hd⟩
      have e1 : ∀ x : V, (∀ j, j ≠ i → w.1 x j = 0) → g (1, w.1 x) = w.1 x i * g (0, Pi.single i 1) := fun x hx => by
        rw [form_split, gk, zero_add, Finset.sum_eq_single i (fun j _ hj => by rw [hx j hj, zero_mul]) (fun q => absurd (Finset.mem_univ i) q)]
      have p1 := g0 (a i)
      have p2 := g0 (σ i (a i))
      have p1 : 0 ≤ g (1, w.1 (a i)) := p1
      have p2 : 0 ≤ g (1, w.1 (σ i (a i))) := p2
      rw [e1 _ fun j hj => by rw [hσ, flip_ne hj]; exact a2 i j hj, hσ, flip_self] at p2
      have p3 := e1 _ (a2 i)
      have : g (1, w.1 (a i)) = 0 := le_antisymm (by linarith) p1
      have m : a i ∈ ({k} : Set V) := by rw [gz]; exact this
      have := a1 i
      rw [Set.mem_singleton_iff.1 m, q i] at this
      exact lt_irrefl _ this
    have eqc : ∀ i j, w.1 (a i) i = w.1 (a j) j := fun i j => by
      obtain ⟨b, hb⟩ := hp i j (a i)
      have h := a3 j b (by rw [hb]; exact a1 i)
      rw [← h, hb]
    let c := w.1 (a i₀) i₀
    have sg : ∀ i, w.1 (a i) = Pi.single i c := fun i => funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]; exact eqc _ _
      · rw [Pi.single_eq_of_ne h]; exact a2 i j h
    have fs : ∀ (i : Fin d) (t : ℝ), NoRef.flip i (Pi.single i t) = Pi.single i (-t) := fun i t => funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [flip_self, Pi.single_eq_same, Pi.single_eq_same]
      · rw [flip_ne h, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    have ff' : ∀ (i : Fin d) (x : Fin d → ℝ), NoRef.flip i (NoRef.flip i x) = x := fun i x => by rw [← TT_flip, ← TT_flip, (TT_refl i).invol]
    have c0 : 0 < c := a1 i₀
    have R : Set.range w.1 = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨i, hi⟩ := nz k
        rcases lt_or_gt_of_ne hi with q | q
        · have h := a3 i (σ i k) (by rw [hσ, flip_self]; linarith)
          refine ⟨i, Or.inr ?_⟩
          rw [← ff' i (w.1 k), ← hσ, h, sg, fs]
        · exact ⟨i, Or.inl (by rw [a3 i k q, sg])⟩
      · rintro ⟨i, rfl | rfl⟩
        · exact ⟨a i, sg i⟩
        · exact ⟨σ i (a i), by rw [hσ, sg, fs]⟩
    refine ⟨?_, c, c0, R⟩
    let ψ : Fin d × Bool → Fin d → ℝ := fun p => Pi.single p.1 (if p.2 then c else -c)
    have ψ0 : ∀ t : Bool, (if t then c else -c) ≠ 0 := fun t => by cases t <;> simp [c0.ne']
    have ψi : Function.Injective ψ := by
      rintro ⟨i, s⟩ ⟨j, t⟩ h
      have hij : i = j := by
        by_contra q
        have := congrFun h i
        simp only [ψ, Pi.single_eq_same, Pi.single_eq_of_ne q] at this
        exact ψ0 s this
      subst hij
      have h := congrFun h i
      simp only [ψ, Pi.single_eq_same] at h
      cases s <;> cases t <;> simp at h ⊢ <;> linarith
    rw [cardV ψ ψi (R.trans (Set.ext fun x => ⟨?_, ?_⟩)), Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
    · rintro ⟨i, h | h⟩
      · exact ⟨(i, true), by rw [h]; rfl⟩
      · exact ⟨(i, false), by rw [h]; rfl⟩
    · rintro ⟨⟨i, t⟩, rfl⟩
      cases t
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨i, Or.inl rfl⟩
  · -- a cube
    right
    have allF : ∀ i, ∃ c, c ≠ 0 ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := fun i => (one i).resolve_left fun h => P ⟨i, h⟩
    choose c c0 hc using allF
    obtain ⟨k0, -⟩ := not_flat hw i₀
    have eqc : ∀ i j, |c i| = |c j| := fun i j => by
      obtain ⟨b, hb⟩ := hp i j k0
      have e1 : |w.1 k0 i| = |c i| := by rcases hc i k0 with q | q <;> rw [q]; exact abs_neg _
      have e2 : |w.1 b j| = |c j| := by rcases hc j b with q | q <;> rw [q]; exact abs_neg _
      rw [← e1, ← e2, hb]
    let C := |c i₀|
    have C0 : 0 < C := abs_pos.2 (c0 i₀)
    have val : ∀ k i, w.1 k i = C ∨ w.1 k i = -C := fun k i => by
      have e : |w.1 k i| = C := (by rcases hc i k with q | q <;> rw [q]; exact abs_neg _ : |w.1 k i| = |c i|).trans (eqc i i₀)
      exact eq_or_eq_neg_of_abs_eq e
    have R : Set.range w.1 = {x | ∀ i, x i = C ∨ x i = -C} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩; exact val k
      · intro hx
        obtain ⟨b, hb⟩ := hG 1 (fun i => if x i = w.1 k0 i then 1 else -1) k0
        refine ⟨b, hb.trans (funext fun i => ?_)⟩
        by_cases q : x i = w.1 k0 i
        · simp [q]
        · simp only [q, ite_false, Equiv.Perm.one_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
          rcases hx i with h | h <;> rcases val k0 i with h' | h'
          · exact absurd (h.trans h'.symm) q
          · rw [h, h', neg_neg]
          · rw [h, h']
          · exact absurd (h.trans h'.symm) q
    refine ⟨?_, C, C0, R⟩
    let ψ : (Fin d → Bool) → Fin d → ℝ := fun p i => if p i then C else -C
    have ψi : Function.Injective ψ := fun p q h => funext fun i => by
      have h := congrFun h i
      show p i = q i
      simp only [ψ] at h
      cases hp' : p i <;> cases hq : q i <;> simp [hp', hq] at h ⊢ <;> linarith
    rw [cardV ψ ψi (R.trans (Set.ext fun x => ⟨fun hx => ⟨fun i => decide (x i = C), funext fun i => ?_⟩, ?_⟩)), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    · show (if decide (x i = C) then C else -C) = x i
      by_cases q : x i = C
      · simp [q]
      · simp only [q, decide_false, Bool.false_eq_true, ite_false]; exact ((hx i).resolve_left q).symm
    · rintro ⟨p, rfl⟩ i
      show (if p i then C else -C) = C ∨ (if p i then C else -C) = -C
      cases p i
      · right; rfl
      · left; rfl

end NamelessShapes.Remarks

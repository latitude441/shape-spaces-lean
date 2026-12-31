/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionsCompact
public import NamelessShapes.CrossPolytopeOrCube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

No polytope with a compact shape space has the symmetries of the cube

=== HAND PROOF
Let the vertices of `w` be the points `± c e_i`, or all points `(± c, …, ± c)`, let `d ≥ 3`, and let the component of the class of `w` be compact. The exchange of two coordinates `i`, `j` is an affine reflection that permutes the vertices, by a permutation `s`; `s` moves the vertices with different coordinates `i`, `j`. Use the alternatives of `theorem_E_sharp`.
At least three vertices move (`c e_i`, `- c e_i`, `c e_j`; or three sign vectors, since there is a third coordinate). So `s` is not an exchange of two vertices.
Each vertex `x` that moves is a corner of a parallelogram `x + x' = z + z'` with vertices `x'`, `z`, `z'`, where `z` and `z'` are fixed: for the cross-polytope take `x' = - x` and `z, z' = ± c e_k` with a third coordinate `k`; for the cube take `x' = s x`, and give both coordinates `i`, `j` one of the two values. Let `A ∪ s A` contain all vertices for a facet `A`. Then `A` contains all fixed vertices. The form of `A` is `≥ 0` at `x`, `x'` and `0` at `z`, `z'`;
so it is `0` at `x`. So `A` contains all vertices, a contradiction.
`no_signed_permutations`: by the library theorem `cross_polytope_or_cube` a realization with all signed permutations as symmetries has one of these two vertex sets if the shape space is compact.

=== FIDELITY
`cube_not_compact`: `d ≥ 3`, the vertex set of the realization `w` is the vertex set of the cross-polytope or of the cube of size `c > 0`; then the component of its class is not compact. `no_signed_permutations`: `d ≥ 3` and the whole shape space with names is compact; then no realization `w` has each signed permutation of the
coordinates as a symmetry (`SignedPermutationsKeep`). No bound on the number of vertices is used. The dimension 2 is not covered (the square has one class).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `no_signed_permutations` SAME. `cube_not_compact` SAME as the step of its proof.
-/


open Module Set

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Remarks

/-- the exchange of two coordinates -/
def swapMap {d : ℕ} (i j : Fin d) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := (LinearMap.funLeft ℝ ℝ (Equiv.swap i j)).toAffineMap

theorem swapMap_apply {d : ℕ} (i j : Fin d) (x : Fin d → ℝ) : swapMap i j x = fun k => x (Equiv.swap i j k) := rfl

theorem swapMap_single {d : ℕ} (i j l : Fin d) (c : ℝ) : swapMap i j (Pi.single l c) = Pi.single (Equiv.swap i j l) c := funext fun t => by
  show (Pi.single l c : Fin d → ℝ) (Equiv.swap i j t) = _
  by_cases h : t = Equiv.swap i j l
  · rw [h, Equiv.swap_apply_self, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun e => h (by rw [← e, Equiv.swap_apply_self])]

theorem swapMap_reflection {d : ℕ} {i j : Fin d} (h : i ≠ j) : NamelessShapes.Challenge.IsAffineReflection (swapMap i j) := by
  refine ⟨fun e => ?_, fun x => ?_, 0, Pi.single i 1 - Pi.single j 1, fun e => ?_, fun x hx => ?_⟩
  · have := congrFun (congrArg (fun T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) => T (Pi.single i 1)) e) i
    simp [swapMap_apply, h.symm] at this
  · funext k; simp [swapMap_apply]
  · have := congrFun e i
    simp [h] at this
  · simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply] at hx
    have hx : x i = x j := by linarith
    funext k
    rw [swapMap_apply]
    rcases eq_or_ne k i with rfl | h1
    · simp [hx]
    rcases eq_or_ne k j with rfl | h2
    · simp [hx]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **The cross-polytope and the cube.** For `d ≥ 3` the class of a cross-polytope or of a cube lies in no compact component. -/
theorem cube_not_compact {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Realization v) (hK : IsCompact (connectedComponent (cls w))) {c : ℝ} (c0 : 0 < c)
    (hR : Set.range w.1 = {x | ∃ i, x = Pi.single i c ∨ x = Pi.single i (-c)} ∨ Set.range w.1 = {x | ∀ i, x i = c ∨ x i = -c}) : False := by
  classical
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let k : Fin d := ⟨2, by omega⟩
  have ij : i ≠ j := by simp [i, j]
  have ik : i ≠ k := by simp [i, k]
  have jk : j ≠ k := by simp [j, k]
  have inj : Function.Injective w.1 := w.2.1.2.injective
  have ex : ∀ a, ∃ b, w.1 b = swapMap i j (w.1 a) := fun a => by
    have h1 : w.1 a ∈ Set.range w.1 := ⟨a, rfl⟩
    have h2 : swapMap i j (w.1 a) ∈ Set.range w.1 := by
      rcases hR with hR | hR <;> rw [hR] at h1 ⊢
      · obtain ⟨l, hl⟩ := h1
        exact ⟨Equiv.swap i j l, hl.imp (fun q => by rw [q, swapMap_single]) fun q => by rw [q, swapMap_single]⟩
      · exact fun l => h1 _
    exact h2
  obtain ⟨s, ⟨h1, -, h3⟩, -⟩ := theorem_E_sharp d V v hv w (swapMap i j) (swapMap_reflection ij) (by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; obtain ⟨b, hb⟩ := ex a; exact ⟨b, hb⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := ex a
      exact ⟨_, ⟨b, rfl⟩, by rw [hb]; exact (swapMap_reflection ij).2.1 _⟩)
  have E := (h3 hK).1
  have val : ∀ a l, w.1 (s a) l = w.1 a (Equiv.swap i j l) := fun a l => by rw [← h1]; rfl
  have vi : ∀ a, w.1 (s a) i = w.1 a j := fun a => by rw [val, Equiv.swap_apply_left]
  have fixed : ∀ a, w.1 a i = w.1 a j → s a = a := fun a h => inj (funext fun l => by
    rw [val]
    rcases eq_or_ne l i with rfl | q1
    · rw [Equiv.swap_apply_left, h]
    rcases eq_or_ne l j with rfl | q2
    · rw [Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne q1 q2])
  have moved : ∀ a, w.1 a i ≠ w.1 a j → s a ≠ a := fun a h e => h (by rw [← vi a, e])
  -- each vertex is a corner of a parallelogram: `x + x' = z + z'` with `z`, `z'` fixed; and there are three vertices that are not fixed
  have key : (∀ a, s a ≠ a → ∃ a' z z', w.1 a + w.1 a' = w.1 z + w.1 z' ∧ s z = z ∧ s z' = z') ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s a ≠ a ∧ s b ≠ b ∧ s c ≠ c := by
    rcases hR with hR | hR
    · have mk : ∀ l : Fin d, (∃ a, w.1 a = Pi.single l c) ∧ ∃ a, w.1 a = Pi.single l (-c) := fun l => by
        constructor
        · have : Pi.single l c ∈ Set.range w.1 := by rw [hR]; exact ⟨l, .inl rfl⟩
          exact this
        · have : Pi.single l (-c) ∈ Set.range w.1 := by rw [hR]; exact ⟨l, .inr rfl⟩
          exact this
      obtain ⟨⟨z, hz⟩, z', hz'⟩ := mk k
      constructor
      · intro a ha
        have : w.1 a ∈ Set.range w.1 := ⟨a, rfl⟩
        rw [hR] at this
        obtain ⟨l, hl⟩ := this
        obtain ⟨⟨p, hp⟩, m, hm⟩ := mk l
        have fz : s z = z := fixed z (by rw [hz]; simp [ik, jk])
        have fz' : s z' = z' := fixed z' (by rw [hz']; simp [ik, jk])
        have e : ∀ (l : Fin d), (Pi.single l c : Fin d → ℝ) + Pi.single l (-c) = 0 := fun l => by rw [← Pi.single_add]; simp
        rcases hl with hl | hl
        · exact ⟨m, z, z', by rw [hl, hm, hz, hz', e, e], fz, fz'⟩
        · exact ⟨p, z, z', by rw [hl, hp, hz, hz', add_comm, e, e], fz, fz'⟩
      · obtain ⟨⟨p, hp⟩, m, hm⟩ := mk i
        obtain ⟨⟨p', hp'⟩, -⟩ := mk j
        refine ⟨p, m, p', fun e => ?_, fun e => ?_, fun e => ?_, moved _ ?_, moved _ ?_, moved _ ?_⟩
        · have := congrFun ((hp.symm.trans (congrArg w.1 e)).trans hm) i; simp at this; linarith
        · have := congrFun ((hp.symm.trans (congrArg w.1 e)).trans hp') i; simp [ij] at this; linarith
        · have := congrFun ((hm.symm.trans (congrArg w.1 e)).trans hp') i; simp [ij] at this; linarith
        · rw [hp]; simp [ij.symm, c0.ne']
        · rw [hm]; simp [ij.symm, c0.ne']
        · rw [hp']; simp [ij, c0.ne]
    · have mk : ∀ x : Fin d → ℝ, (∀ l, x l = c ∨ x l = -c) → ∃ a, w.1 a = x := fun x hx => by
        have : x ∈ Set.range w.1 := by rw [hR]; exact hx
        exact this
      have cc : ∀ a l, w.1 a l = c ∨ w.1 a l = -c := fun a => by
        have : w.1 a ∈ Set.range w.1 := ⟨a, rfl⟩
        rw [hR] at this; exact this
      constructor
      · intro a ha
        have ne : w.1 a i ≠ w.1 a j := fun e => ha (fixed a e)
        have opp : w.1 a i + w.1 a j = 0 := by
          rcases cc a i with e1 | e1 <;> rcases cc a j with e2 | e2 <;> rw [e1, e2] at ne ⊢ <;> first | exact absurd rfl ne | ring
        obtain ⟨z, hz⟩ := mk (Function.update (w.1 a) j (w.1 a i)) fun l => by
          rcases eq_or_ne l j with rfl | q
          · rw [Function.update_self]; exact cc a i
          · rw [Function.update_of_ne q]; exact cc a l
        obtain ⟨z', hz'⟩ := mk (Function.update (w.1 a) i (w.1 a j)) fun l => by
          rcases eq_or_ne l i with rfl | q
          · rw [Function.update_self]; exact cc a j
          · rw [Function.update_of_ne q]; exact cc a l
        refine ⟨s a, z, z', funext fun l => ?_, fixed z ?_, fixed z' ?_⟩
        · show w.1 a l + w.1 (s a) l = w.1 z l + w.1 z' l
          rw [val, hz, hz']
          rcases eq_or_ne l i with rfl | q1
          · rw [Equiv.swap_apply_left, Function.update_of_ne ij, Function.update_self]
          rcases eq_or_ne l j with rfl | q2
          · rw [Equiv.swap_apply_right, Function.update_self, Function.update_of_ne q1]; ring
          rw [Equiv.swap_apply_of_ne_of_ne q1 q2, Function.update_of_ne q2, Function.update_of_ne q1]
        · rw [hz, Function.update_self, Function.update_of_ne ij]
        · rw [hz', Function.update_self, Function.update_of_ne ij.symm]
      · obtain ⟨a, ha⟩ := mk (fun l => if l = i then c else -c) fun l => by by_cases q : l = i <;> simp [q]
        obtain ⟨b, hb⟩ := mk (fun l => if l = j then c else -c) fun l => by by_cases q : l = j <;> simp [q]
        obtain ⟨e, he⟩ := mk (fun l => if l = j then -c else c) fun l => by by_cases q : l = j <;> simp [q]
        have cn : c ≠ -c := by linarith
        refine ⟨a, b, e, fun q => ?_, fun q => ?_, fun q => ?_, moved _ ?_, moved _ ?_, moved _ ?_⟩
        · have := congrFun ((ha.symm.trans (congrArg w.1 q)).trans hb) i; simp [ij] at this; exact cn this
        · have := congrFun ((ha.symm.trans (congrArg w.1 q)).trans he) k; simp [ik.symm, jk.symm] at this; exact cn this.symm
        · have := congrFun ((hb.symm.trans (congrArg w.1 q)).trans he) i; simp [ij] at this; exact cn this.symm
        · rw [ha]; simp [ij.symm]; exact cn
        · rw [hb]; simp [ij]; exact cn.symm
        · rw [he]; simp [ij]; exact cn
  obtain ⟨K1, a1, a2, a3, n12, n13, n23, m1, m2, m3⟩ := key
  rcases E with ⟨A, hA, -, -, hU, -⟩ | ⟨a, -, -, hf⟩
  · -- two facets
    have hA' : IsFacet w.1 A := (PT4.Syd.comb_facet (v := v) (w := w.1) (fun Z => by have h := w.2.2 Z; rw [Equiv.coe_refl, Set.image_id] at h; exact h) A).1 hA
    obtain ⟨b, u, f0, rfl⟩ := hA'.1
    set A := {i | b + ∑ k, u k * w.1 i k = 0}
    have fz : ∀ z, s z = z → b + ∑ k, u k * w.1 z k = 0 := fun z hz => by
      have : z ∈ A ∪ s '' A := by rw [hU]; trivial
      rcases this with q | ⟨z₁, q, e⟩
      · exact q
      · have : z₁ = z := s.injective (e.trans hz.symm)
        rw [← this]; exact q
    refine hA.2.1 (Set.eq_univ_of_forall fun x => ?_)
    show b + ∑ k, u k * w.1 x k = 0
    by_cases q : s x = x
    · exact fz x q
    obtain ⟨x', z, z', e, e1, e2⟩ := K1 x q
    have sum : (b + ∑ k, u k * w.1 x k) + (b + ∑ k, u k * w.1 x' k) = (b + ∑ k, u k * w.1 z k) + (b + ∑ k, u k * w.1 z' k) := by
      have h : ∀ p q : V, (b + ∑ k, u k * w.1 p k) + (b + ∑ k, u k * w.1 q k) = 2 * b + ∑ k, u k * (w.1 p + w.1 q) k := fun p q => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      rw [h, h, e]
    rw [fz z e1, fz z' e2] at sum
    have := f0 x; have := f0 x'; linarith
  · -- two vertices
    have two : ∀ b, s b ≠ b → b = a ∨ b = s a := fun b hb => by
      by_contra q; push Not at q; exact hb (hf b q.1 q.2)
    rcases two a1 m1 with e1 | e1 <;> rcases two a2 m2 with e2 | e2 <;> rcases two a3 m3 with e3 | e3 <;>
      first | exact n12 (e1.trans e2.symm) | exact n13 (e1.trans e3.symm) | exact n23 (e2.trans e3.symm)

/-- **No polytope with a compact shape space has the symmetries of the cube, if `d ≥ 3`.** -/
theorem no_signed_permutations {V : Type} [Finite V] {d : ℕ} (hd : 3 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (hK : CompactSpace (ShapeSpace v)) (w : Realization v) : ¬ SignedPermutationsKeep w.1 := by
  intro hG
  have h := isClosed_connectedComponent (x := cls w) |>.isCompact
  rcases cross_polytope_or_cube (by omega) hv hK w hG with ⟨-, c, c0, hR⟩ | ⟨-, c, c0, hR⟩
  · exact cube_not_compact hd hv w h c0 (.inl hR)
  · exact cube_not_compact hd hv w h c0 (.inr hR)

end NamelessShapes.Reflections

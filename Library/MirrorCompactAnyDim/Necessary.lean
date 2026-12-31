/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorNoncompact.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the last part of Theorem E.

Let h be the height over the mirror; then h(s(i)) = -h(i). As the component is compact, there are two cases. (1) The vertices with h >= 0 are the vertices of a facet A. Then s(A) is the set of the vertices with h <= 0, and it is a facet. Both together contain all vertices. They are different, because all heights would be 0 if A = s(A). (2) There is exactly one vertex a with h > 0. Suppose that a facet Z contains neither a nor s(a), and let g >= 0 be its affine function. For t = g(a)/h(a) the function g - t h is >= 0 at all vertices: it is g at the vertices on the mirror, 0 at a, and positive at s(a). It is 0 on Z and at a. As Z is a maximal proper face, it is 0 at all vertices, but it is positive at s(a). This is a contradiction.

=== STATEMENTS
* theorem_C : Let v be a d-polytope, d any number, w a realization of v, T an affine reflection that takes each vertex of w to a vertex of w, and let the connected component of the class of w be compact. Then there is an automorphism s of v with T(w_i) = w_(s(i)) for all i, such that v has a facet A for which s(A) is another facet and A and s(A) contain all vertices, or v has a vertex a with s(a) not a such that each facet contains a or s(a).
* aut_facet : An automorphism of the face lattice takes facets to facets.
-/

/-! # Mirror compact any dim: necessary

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Syd

export PT4.G (Real)

end PT4.Syd

open Module

namespace PT4.Syd

open PT4.G PT4.MirC

open PU6 (IsPolytope IsFace IsCombIso)

theorem comb_facet {V : Type} {d : ℕ} {v w : V → Fin d → ℝ} (h : ∀ Z, IsFace v Z ↔ IsFace w Z) (Z : Set V) : PT4Fin.IsFacet v Z ↔ PT4Fin.IsFacet w Z :=
  and_congr (h Z) (and_congr Iff.rfl (forall_congr' fun Z' => imp_congr (h Z') Iff.rfl))

theorem aut_facet {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : Equiv.Perm V} (h : IsCombIso v v s) {Z : Set V} (hZ : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet v (s '' Z) := by
  refine ⟨(h Z).1 hZ.1, fun e => hZ.2.1 ?_, fun Z' f sub => ?_⟩
  · have := congrArg (fun T => s ⁻¹' T) e
    simpa [Set.preimage_image_eq _ s.injective] using this
  · have e : s '' (s ⁻¹' Z') = Z' := Set.image_preimage_eq _ s.surjective
    have f' : IsFace v (s ⁻¹' Z') := (h _).2 (by rw [e]; exact f)
    rcases hZ.2.2 _ f' (Set.image_subset_iff.1 sub) with q | q
    · left; rw [← q, e]
    · right; rw [← e, q, Set.image_univ, s.surjective.range_eq]

/-- THEOREM C -/
theorem theorem_C {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real v) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {f : Dual ℝ (PT4Fin.Eh d)} (hT : IsRefl T f) (hs : ∀ i, ∃ j, T (w.1 i) = w.1 j)
    (hK : IsCompact (connectedComponent (cl w))) : ∃ s : Equiv.Perm V, IsCombIso v v s ∧ (∀ i, w.1 (s i) = T (w.1 i)) ∧
      ((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) := by
  classical
  obtain ⟨s, n, M, hsT⟩ := mirror_of_map w.2.1 hT hs
  have hh : ∀ i, f (1, w.1 (s i)) = - f (1, w.1 i) := fun i => by
    rw [M.map, sub_eq_add_neg, ← neg_smul, split_form, M.unit]; ring
  have ss : ∀ i, s (s i) = i := fun i => w.2.1.2.injective (by
    rw [M.map (s i), hh, M.map i]; module)
  have fw : ∀ Z, IsFace v Z ↔ IsFace w.1 Z := fun Z => by have := w.2.2 Z; simpa using this
  have im : ∀ (Z : Set V) i, i ∈ s '' Z ↔ s i ∈ Z := fun Z i => ⟨by rintro ⟨j, hj, rfl⟩; rwa [ss], fun h => ⟨_, h, ss i⟩⟩
  -- s is an automorphism
  have one : ∀ Z, IsFace w.1 Z → IsFace w.1 (s '' Z) := fun Z hZ => by
    obtain ⟨g, g1, rfl⟩ := (PT4.G.face_iff _ _).1 hZ
    let r : (PT4Fin.Eh d) →ₗ[ℝ] (PT4Fin.Eh d) := LinearMap.id - (2 : ℝ) • f.smulRight ((0, n) : PT4Fin.Eh d)
    have hr : ∀ i, r (1, w.1 i) = (1, w.1 (s i)) := fun i => by
      rw [M.map]
      refine Prod.ext ?_ ?_
      · show (1 : ℝ) - 2 * (f (1, w.1 i) * 0) = 1; ring
      · show w.1 i - (2 : ℝ) • f (1, w.1 i) • n = _; rw [smul_smul]
    refine (PT4.G.face_iff _ _).2 ⟨g ∘ₗ r, fun i => ?_, ?_⟩
    · show 0 ≤ g (r _); rw [hr]; exact g1 _
    · ext i; rw [im]; show _ ↔ g (r _) = 0; rw [hr]; rfl
  have aw : IsCombIso w.1 w.1 s := fun Z => ⟨one Z, fun h => by
    have := one _ h
    rwa [show s '' (s '' Z) = Z by ext i; rw [im, im, ss]] at this⟩
  have av : IsCombIso v v s := fun Z => by rw [fw, fw]; exact aw Z
  refine ⟨s, av, hsT, ?_⟩
  rcases compact_component hv w M hK with ⟨a, ha, ua⟩ | H
  · right
    have ha : 0 < f (1, w.1 a) := ha
    have hb : f (1, w.1 (s a)) < 0 := by rw [hh]; linarith
    refine ⟨a, fun e => by rw [e] at hb; linarith, fun Z hZ => ?_⟩
    by_contra q
    push Not at q
    have hZ' := (comb_facet fw Z).1 hZ
    obtain ⟨g, g1, g2⟩ := (PT4.G.face_iff _ _).1 hZ'.1
    have gz : ∀ i, g (1, w.1 i) = 0 ↔ i ∈ Z := fun i => by rw [g2]; rfl
    have ga : 0 < g (1, w.1 a) := lt_of_le_of_ne (g1 a) fun e => q.1 ((gz a).1 e.symm)
    have gb : 0 < g (1, w.1 (s a)) := lt_of_le_of_ne (g1 _) fun e => q.2 ((gz _).1 e.symm)
    obtain ⟨t, ht⟩ : ∃ t, t = g (1, w.1 a) / f (1, w.1 a) := ⟨_, rfl⟩
    have t0 : 0 < t := ht ▸ div_pos ga ha
    have ta : t * f (1, w.1 a) = g (1, w.1 a) := by rw [ht, div_mul_cancel₀ _ ha.ne']
    have val : ∀ i, (g - t • f) (1, w.1 i) = g (1, w.1 i) - t * f (1, w.1 i) := fun i => rfl
    have np : ∀ i, i ≠ a → f (1, w.1 i) ≤ 0 := fun i hi => by by_contra c; push Not at c; exact hi (ua i c)
    have nn : ∀ i, 0 ≤ (g - t • f) (1, w.1 i) := fun i => by
      rw [val]
      by_cases e : i = a
      · rw [e, ta, sub_self]
      · nlinarith [g1 i, np i e, mul_nonneg t0.le (neg_nonneg.2 (np i e))]
    have zZ : ∀ i ∈ Z, (g - t • f) (1, w.1 i) = 0 := fun i hi => by
      have h0 := (gz i).2 hi
      have h1 : i ≠ a := fun e => q.1 (e ▸ hi)
      have h2 : s i ≠ a := fun e => q.2 (by rw [← e, ss]; exact hi)
      have h3 := np i h1; have h4 := np _ h2
      rw [hh] at h4
      rw [val, h0, le_antisymm h3 (by linarith)]; ring
    rcases hZ'.2.2 _ ((PT4.G.face_iff _ _).2 ⟨g - t • f, nn, rfl⟩) (fun i hi => zZ i hi) with e | e
    · refine q.1 (e ▸ ?_)
      show (g - t • f) (1, w.1 a) = 0
      rw [val, ta, sub_self]
    · have h1 : (g - t • f) (1, w.1 (s a)) = 0 := by
        have : s a ∈ ({i | (g - t • f) (1, w.1 i) = 0} : Set V) := by rw [e]; trivial
        exact this
      rw [val] at h1
      nlinarith [mul_pos t0 (neg_pos.2 hb)]
  · left
    have H' := (comb_facet fw _).2 H
    refine ⟨_, H', aut_facet av H', fun e => ?_, ?_⟩
    · -- all heights are 0, so f = 0
      have z : ∀ i, f (1, w.1 i) = 0 := fun i => by
        have up : ∀ j, 0 ≤ f (1, w.1 j) := by
          intro j
          rcases le_total 0 (f (1, w.1 j)) with c | c
          · exact c
          · have m : j ∈ s '' {i | 0 ≤ f (1, w.1 i)} := (im _ _).2 (by show 0 ≤ f (1, w.1 (s j)); rw [hh]; linarith)
            rw [e] at m; exact m
        have := up (s i); rw [hh] at this
        exact le_antisymm (by linarith) (up i)
      exact H'.2.1 (Set.eq_univ_of_forall fun i => (z i).ge)
    · refine Set.eq_univ_of_forall fun i => ?_
      rcases le_total 0 (f (1, w.1 i)) with c | c
      · exact Or.inl c
      · exact Or.inr ((im _ _).2 (by show 0 ≤ f (1, w.1 (s i)); rw [hh]; linarith))

end PT4.Syd

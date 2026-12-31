/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Solution
public import NamelessShapes.ShortProofs.TheoremE
public import NamelessShapes.SlackSlide
public import Library.MirrorCompact.Case

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Theorem E with exact alternatives, and reflections of compact spaces

=== HAND PROOF
Let `T` be an affine reflection that permutes the vertices of the realization `w`, with `T w_i = w_(s i)`, and let the component of the class of `w` be compact. Let `h` be an affine form that is zero on the mirror and changes its sign under `T`.
(1) `ends_sharp`. By Theorem E one vertex `a` is the only vertex with `h > 0`, or the vertices with `h ≥ 0` form a facet `A`. In the first case all vertices but `a` and `s a` are on the mirror, so `s` fixes them; and no facet lies in the mirror, so each facet contains `a` or `s a`.
In the second case the vertices with `h ≤ 0` form the facet `s A`, and `A ∪ s A` is the set of all vertices. Let `Z` be a facet and `f ≥ 0` a form of `Z`. If `f` is not invariant under `T`, then `f(T x) - f(x)` is a multiple of `h` with one sign, so all vertices of `Z` are on one side: `Z ⊂ A` or `Z ⊂ s A`, and `Z = A` or `Z = s A`. If `f` is invariant, `s Z = Z`.
(2) `vertex_exchange`. Let `s` be an automorphism that exchanges two vertices `a`, `s a` and fixes all other vertices, let each facet contain `a` or `s a`, and let `w` be any realization with a compact component. The slack matrix of `w`, with the rows `a`, `s a` and the action of `s` on the facets, satisfies `Swap`. By `SlackSlide` there is an escaping family, against compactness, or there is a linear map that fixes the
vectors of the other vertices and exchanges the rays of the two. This map is a projective map from `w` to itself that acts on the names by `s`. `facet_exchange` is the same argument for the transposed matrix, in the dual space.
(3) `theorem_E_sharp` puts (1) and (2) together: for each class in a compact component, `s` fixes this class.
(4) `reflection_acts_trivially`. In Theorem D let `S` be compact and let `ρ(g)` be a reflection with `g y = y`. Then `ρ(g)` permutes the vertices of `W(y)` by `s(g)`. All components of `S` are closed, so they are compact. By (3) `s(g)` fixes each class with names, so `g` fixes each point of `S`.

=== FIDELITY
`theorem_E_sharp`: `v` is a `d`-polytope with vertex names `V`, `w` a realization (a polytope with the same faces), `T` an affine reflection (an affine map of order two that is not the identity and fixes a hyperplane) that maps the set of the vertices of `w` onto itself. There is exactly one permutation `s` with `T (w a) = w (s a)`; it is an automorphism. If the component of the class of `w` in the shape space with names is compact, then
either a facet `A` and `s A ≠ A` are facets that together contain all vertices and `s` keeps each other facet, or `s` exchanges two vertices, each facet contains one of them, and `s` fixes all other vertices; and in both cases, for each class `w'` in any compact component, the renamed realization has the same class. The words compact, component and class have their meaning in the topology of the paper (quotient of the subspace topology).
`reflection_acts_trivially`: `IsEquivariant ρ v s Θ W` is the conclusion of Theorem D (continuity of `W`, `W(y)` in the class of `y`, clauses (i) and (ii)); `S` is a compact space; `ρ g` is a reflection and `g y = y` for one `y`. Conclusion: `g z = z` for all `z`. No faithful action is assumed. `S` need not be connected.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `theorem_E_sharp` SAME. `reflection_acts_trivially` STRONGER: `S` is any compact space, and `G` need not be finite.
-/


open Module Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.GConv (Fac)
open PT4.MirC
open PT4.M4
open PT4.Grp (combAut)
open PL.N1 hiding IsAffineReflection

namespace NamelessShapes.Reflections

section mirror

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n)
include M

omit [Finite V] in
/-- a vertex of height zero is fixed -/
theorem fix_zero {i : V} (hi : h (1, w.1 i) = 0) : s i = i :=
  w.2.1.2.injective (by rw [M.map, hi, mul_zero, zero_smul, sub_zero])

/-- **The two ends, sharp form.** The automorphism exchanges two facets and fixes all others, or it exchanges two vertices and fixes all others. -/
theorem ends_sharp (hv : IsPolytope v) (hK : IsCompact (connectedComponent (cl w))) :
    (∃ A, PT4Fin.IsFacet w.1 A ∧ PT4Fin.IsFacet w.1 (s ⁻¹' A) ∧ s ⁻¹' A ≠ A ∧ A ∪ s ⁻¹' A = Set.univ ∧ ∀ Z, PT4Fin.IsFacet w.1 Z → Z ≠ A → Z ≠ s ⁻¹' A → s ⁻¹' Z = Z) ∨
      ∃ a, s a ≠ a ∧ (∀ Z, PT4Fin.IsFacet w.1 Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b := by
  rcases compact_component hv w M hK with ⟨a, ha, ua⟩ | hA
  · right
    have ha : 0 < h (1, w.1 a) := ha
    have off : ∀ b, h (1, w.1 b) ≠ 0 → b = a ∨ b = s a := fun b hb => by
      rcases lt_or_gt_of_ne hb with k | k
      · right
        have : s b = a := ua _ (by show 0 < h (1, w.1 (s b)); rw [M.ht]; linarith)
        rw [← this, M.invol w.2.1]
      · exact .inl (ua b k)
    refine ⟨a, fun q => by have := M.ht a; rw [q] at this; linarith, fun Z hZ => ?_, fun b h1 h2 => fix_zero w M ?_⟩
    · obtain ⟨i, hi, h0⟩ := Short4.E.no_flat w M hZ
      rcases off i h0 with rfl | rfl
      exacts [.inl hi, .inr hi]
    · by_contra q; rcases off b q with e | e
      exacts [h1 e, h2 e]
  · left
    have hB := M.facet w.2.1 hA
    obtain ⟨u, hu⟩ := exists_pos w M
    refine ⟨_, hA, hB, fun e => ?_, Set.eq_univ_of_forall fun i => ?_, fun Z hZ h1 h2 => ?_⟩
    · have : u ∈ s ⁻¹' {i | 0 ≤ h (1, w.1 i)} := by rw [e]; exact hu.le
      have : 0 ≤ h (1, w.1 (s u)) := this
      rw [M.ht] at this; linarith
    · rcases le_total 0 (h (1, w.1 i)) with k | k
      · exact .inl k
      · exact .inr (by show 0 ≤ h (1, w.1 (s i)); rw [M.ht]; linarith)
    · obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ Z).1 hZ.1
      have mem : ∀ i, i ∈ Z ↔ f (1, w.1 i) = 0 := fun i => by rw [f2]; rfl
      rcases lt_trichotomy (f (0, n)) 0 with c | c | c
      · refine absurd ((hZ.2.2 _ hA.1 fun i hi => ?_).resolve_right hA.2.1).symm h1
        show 0 ≤ h (1, w.1 i)
        have := f1 (s i); rw [M.val, (mem i).1 hi] at this; nlinarith
      · ext i
        show s i ∈ Z ↔ i ∈ Z
        rw [mem, mem, M.val, c]; simp
      · refine absurd ((hZ.2.2 _ hB.1 fun i hi => ?_).resolve_right hB.2.1).symm h2
        show 0 ≤ h (1, w.1 (s i))
        have := f1 (s i); rw [M.val, (mem i).1 hi] at this
        rw [M.ht]; nlinarith

end mirror

section exchange

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

omit [Finite V] in
/-- the image of a facet under an automorphism -/
theorem fac_im {s : V ≃ V} (hs : s ∈ combAut v) {Z : Set V} (hZ : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet v (s '' Z) :=
  ⟨(hs Z).1 hZ.1, fun e => hZ.2.1 (by rw [← s.injective.preimage_image Z, e, Set.preimage_univ]), fun Z' h1 h2 => by
    obtain ⟨Y, rfl⟩ : ∃ Y, Z' = s '' Y := ⟨s ⁻¹' Z', (s.surjective.image_preimage Z').symm⟩
    rcases hZ.2.2 Y ((hs Y).2 h1) ((Set.image_subset_image_iff s.injective).1 h2) with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e]; rw [Set.image_univ, s.surjective.range_eq])⟩

/-- **An exchange of two vertices fixes the compact components.** -/
theorem vertex_exchange (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) {s : V ≃ V} (hs : s ∈ combAut v) {a : V} (ha : s a ≠ a)
    (hc : ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) (hf : ∀ b, b ≠ a → b ≠ s a → s b = b) : IsProjIso w.1 w.1 s := by
  classical
  cases nonempty_fintype V
  obtain ⟨y, C, hy⟩ := cfg_of hv w
  have ssa : s (s a) = a := by
    by_contra q
    have h1 : s (s (s a)) = s (s a) := hf _ q fun e => ha (s.injective e)
    exact ha (s.injective (s.injective h1) )
  have inv : ∀ i, s (s i) = i := fun i => by
    by_cases h1 : i = a
    · rw [h1, ssa]
    by_cases h2 : i = s a
    · rw [h2, ssa]
    rw [hf i h1 h2, hf i h1 h2]
  have im : ∀ Z : Set V, s '' Z = s ⁻¹' Z := fun Z => Set.ext fun i => ⟨by rintro ⟨j, hj, rfl⟩; show s (s j) ∈ Z; rwa [inv], fun h => ⟨_, h, inv i⟩⟩
  let σ : Fac v → Fac v := fun Z => ⟨s ⁻¹' Z.1, by rw [← im]; exact fac_im hs Z.2⟩
  have H : Swap (sl (hom w.1) y) a (s a) σ :=
    { ne := ha.symm
      inv := fun Z => Subtype.ext (Set.ext fun i => by show s (s i) ∈ Z.1 ↔ _; rw [inv])
      fix := fun Z h1 h2 => Subtype.ext (Set.ext fun i => by
        have h1 := (hy a Z).1 h1; have h2 := (hy (s a) Z).1 h2
        show s i ∈ Z.1 ↔ i ∈ Z.1
        by_cases q1 : i = a
        · rw [q1]; exact iff_of_true h2 h1
        by_cases q2 : i = s a
        · rw [q2, ssa]; exact iff_of_true h1 h2
        rw [hf i q1 q2])
      other := fun Z i h1 h2 => by
        show y (σ Z) (hom w.1 i) = 0 ↔ y Z (hom w.1 i) = 0
        rw [hy, hy]; show s i ∈ Z.1 ↔ _; rw [hf i h1 h2]
      swap := fun Z => by
        show y (σ Z) (hom w.1 a) = 0 ↔ y Z (hom w.1 (s a)) = 0
        rw [hy, hy]; rfl
      cov := fun Z => (hc Z.1 Z.2).imp (hy a Z).2 (hy (s a) Z).2 }
  obtain ⟨P, Q⟩ := slack_cfg w C hy
  rcases H.slide C (n := d + 1) (by simp [add_comm]) with E | E
  · exact absurd hK (not_compact hv w P Q E)
  · obtain ⟨R, p, q, p0, q0, h1, h2, h3⟩ := E.map
    refine ⟨R, fun i => if i = a then p else if i = s a then q else 1, fun i => ?_⟩
    show 0 < (if i = a then p else if i = s a then q else 1) ∧ R (hom w.1 i) = (if i = a then p else if i = s a then q else 1) • hom w.1 (s i)
    split_ifs with q1 q2
    · rw [q1]; exact ⟨p0, h2⟩
    · rw [q2, ssa]; exact ⟨q0, h3⟩
    · rw [hf i q1 q2, one_smul]; exact ⟨one_pos, h1 i q1 q2⟩

/-- **An exchange of two facets fixes the compact components.** -/
theorem facet_exchange (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) {s : V ≃ V} (hs : s ∈ combAut v) {A : Set V} (hA : PT4Fin.IsFacet v A)
    (ha : s '' A ≠ A) (hc : A ∪ s '' A = Set.univ) (hf : ∀ Z, PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) : IsProjIso w.1 w.1 s := by
  classical
  cases nonempty_fintype V
  obtain ⟨y, C, hy⟩ := cfg_of hv w
  have inj := s.injective.image_injective
  have hB := fac_im hs hA
  have ssA : s '' (s '' A) = A := by
    by_contra q
    have h1 := hf _ (fac_im hs hB) q fun e => ha (inj e)
    exact ha (inj (inj h1))
  have invS : ∀ Z : Fac v, s '' (s '' Z.1) = Z.1 := fun Z => by
    by_cases h1 : Z.1 = A
    · rw [h1, ssA]
    by_cases h2 : Z.1 = s '' A
    · rw [h2, ssA]
    rw [hf _ Z.2 h1 h2, hf _ Z.2 h1 h2]
  have mi : ∀ i (Z : Set V), s i ∈ s '' Z ↔ i ∈ Z := fun i Z => s.injective.mem_set_image
  have inv : ∀ i, s (s i) = i := fun i => (C.irrd i (s (s i)) fun Z hZ => by
    rw [hy] at hZ ⊢; rw [← invS Z, mi, mi]; exact hZ).symm
  have ms : ∀ i (Z : Fac v), s i ∈ Z.1 ↔ i ∈ s '' Z.1 := fun i Z => by rw [← mi i, invS]
  let a : Fac v := ⟨A, hA⟩
  let b : Fac v := ⟨s '' A, hB⟩
  let x' : V → Dual ℝ (Dual ℝ (Eh d)) := fun i => Dual.eval ℝ (Eh d) (hom w.1 i)
  have H : Swap (sl y x') a b s :=
    { ne := fun e => ha (congrArg Subtype.val e).symm
      inv := inv
      fix := fun i h1 h2 => by
        have h1 := (hy i a).1 h1; have h2 := (hy i b).1 h2
        refine (C.irrd i (s i) fun Z hZ => ?_).symm
        rw [hy] at hZ ⊢
        rw [ms]
        by_cases q1 : Z.1 = A
        · rw [q1]; exact h2
        by_cases q2 : Z.1 = s '' A
        · rw [q2, ssA]; exact h1
        rw [hf _ Z.2 q1 q2]; exact hZ
      other := fun i Z h1 h2 => by
        show y Z (hom w.1 (s i)) = 0 ↔ y Z (hom w.1 i) = 0
        rw [hy, hy, ms, hf _ Z.2 (fun e => h1 (Subtype.ext e)) fun e => h2 (Subtype.ext e)]
      swap := fun i => by
        show y a (hom w.1 (s i)) = 0 ↔ y b (hom w.1 i) = 0
        rw [hy, hy, ms]
      cov := fun i => by
        have : i ∈ A ∪ s '' A := by rw [hc]; trivial
        exact this.imp (hy i a).2 (hy i b).2 }
  obtain ⟨P, Q⟩ := slack_cfg w C hy
  rcases H.slide C.swap (n := d + 1) (by rw [Subspace.dual_finrank_eq]; simp [add_comm]) with E | E
  · exact absurd hK (not_compact hv w P Q E.swap)
  · obtain ⟨R, p, q, p0, q0, h1, h2, h3⟩ := E.map
    -- the factors of the facets
    have key : ∀ Z : Fac v, ∃ t : ℝ, 0 < t ∧ ∃ Z' : Fac v, Z'.1 = s '' Z.1 ∧ R (y Z) = t • y Z' := fun Z => by
      by_cases q1 : Z = a
      · exact ⟨p, p0, b, by rw [q1], by rw [q1, h2]⟩
      by_cases q2 : Z = b
      · exact ⟨q, q0, a, by rw [q2]; exact ssA.symm, by rw [q2, h3]⟩
      exact ⟨1, one_pos, Z, (hf _ Z.2 (fun e => q1 (Subtype.ext e)) fun e => q2 (Subtype.ext e)).symm, by rw [h1 Z q1 q2, one_smul]⟩
    -- the linear map of the vertices
    let g : Eh d ≃ₗ[ℝ] Eh d := (evalEquiv ℝ (Eh d)).trans (R.dualMap.trans (evalEquiv ℝ (Eh d)).symm)
    have gv : ∀ z (f : Dual ℝ (Eh d)), f (g z) = R f z := fun z f => by
      exact LinearMap.congr_fun ((evalEquiv ℝ (Eh d)).apply_symm_apply (R.dualMap (evalEquiv ℝ (Eh d) z))) f
    have z0 : ∀ i (Z : Fac v), y Z (hom w.1 (s i)) = 0 ↔ y Z (g (hom w.1 i)) = 0 := fun i Z => by
      obtain ⟨t, t0, Z', e1, e2⟩ := key Z
      rw [gv, e2, hy, ms, ← e1, ← hy]
      show _ ↔ t * _ = 0
      exact ⟨fun e => by rw [e, mul_zero], fun e => (mul_eq_zero.1 e).resolve_left t0.ne'⟩
    have ex : ∀ i, ∃ c : ℝ, 0 < c ∧ g (hom w.1 i) = c • hom w.1 (s i) := fun i => by
      obtain ⟨c, hc⟩ := C.rkd (s i) (g (hom w.1 i)) fun Z hZ => (z0 i Z).1 hZ
      refine ⟨c, ?_, hc⟩
      have gn : g (hom w.1 i) ≠ 0 := fun e => C.ned i (g.map_eq_zero_iff.1 e)
      obtain ⟨Z, hZ⟩ : ∃ Z, y Z (hom w.1 (s i)) ≠ 0 := by
        by_contra q; push Not at q
        exact gn (C.kill _ fun Z => (z0 i Z).1 (q Z))
      have pos : 0 < y Z (hom w.1 (s i)) := lt_of_le_of_ne (C.nn _ _) hZ.symm
      have : 0 ≤ y Z (g (hom w.1 i)) := by
        obtain ⟨t, t0, Z', -, e2⟩ := key Z
        rw [gv, e2]; exact mul_nonneg t0.le (C.nn _ _)
      have c0 : c ≠ 0 := fun e => gn (by rw [hc, e, zero_smul])
      rw [hc, map_smul, smul_eq_mul] at this
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left this pos) c0.symm
    choose k k0 hk using ex
    exact ⟨g, k, fun i => ⟨k0 i, hk i⟩⟩

end exchange

section main

open NamelessShapes.Challenge (IsAffineReflection IsReflection IsRenamed IsEquivariant O point)

/-- **Theorem E, sharp form.** -/
theorem theorem_E_sharp (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      ((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ ∧ ∀ Z, PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) ∨
        ∃ a, s a ≠ a ∧ (∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b) ∧
      ∀ w' w'' : Real v, IsCompact (connectedComponent (cl w')) → IsRenamed s w' w'' → cl w'' = cl w') := by
  have inj : Function.Injective w.1 := w.2.1.2.injective
  have ex : ∀ i, ∃ j, T (w.1 i) = w.1 j := fun a => by
    have : T (w.1 a) ∈ Set.range w.1 := by rw [← hs]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := this; exact ⟨b, hb.symm⟩
  obtain ⟨b, a, n, h1, h2⟩ := affRefl_of hT
  let f : Dual ℝ (Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by
    show b * c + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  have hR : IsRefl T f := (reflection_iff _ _).2 ⟨n, by rw [fv, h1]; ring, fun x => by rw [h2, fv, mul_one]⟩
  obtain ⟨s, m, M, sT⟩ := mirror_of_map w.2.1 hR ex
  have fw : ∀ Z, IsFace v Z ↔ IsFace w.1 Z := fun Z => by have := w.2.2 Z; simpa using this
  have ff := PT4.Syd.comb_facet fw
  have im : ∀ Z : Set V, s '' Z = s ⁻¹' Z := fun Z => Set.ext fun i => ⟨by rintro ⟨j, hj, rfl⟩; show s (s j) ∈ Z; rwa [M.invol w.2.1], fun h => ⟨_, h, M.invol w.2.1 i⟩⟩
  have sA : s ∈ combAut v := PT4.Cor.aut_of_proj (PT4.Syd.proj_aff w.2.1 T s fun a => (sT a).symm)
  refine ⟨s, ⟨fun a => (sT a).symm, sA, fun hK => ?_⟩, fun τ hτ => Equiv.ext fun a => inj ((hτ.1 a).symm.trans (sT a).symm)⟩
  have E := ends_sharp w M hv hK
  simp only [← ff, ← im] at E
  refine ⟨E, fun w' w'' hK' hr => ?_⟩
  have P : IsProjIso w'.1 w'.1 s := by
    rcases E with ⟨A, e1, -, e3, e4, e5⟩ | ⟨a, e1, e2, e3⟩
    · exact facet_exchange hv w' hK' sA e1 e3 e4 e5
    · exact vertex_exchange hv w' hK' sA e1 e2 e3
  obtain ⟨g, k, hg⟩ := P
  refine (Quotient.sound ⟨g, k, fun i => ⟨(hg i).1, ?_⟩⟩ : cl w' = cl w'').symm
  have e : w''.1 i = w'.1 (s i) := by
    have := hr (s i); rw [M.invol w.2.1] at this; exact this
  show g (1, w'.1 i) = k i • ((1, w''.1 i) : ℝ × (Fin d → ℝ))
  rw [e]; exact (hg i).2

/-- the isometry as an affine map of the coordinates -/
noncomputable def coordMap {d : ℕ} (r : O d) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ r.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap).toAffineMap

theorem coordMap_point {d : ℕ} (r : O d) (x : Fin d → ℝ) : point (coordMap r x) = r (point x) := rfl

theorem coordMap_reflection {d : ℕ} {r : O d} (hr : IsReflection r) : IsAffineReflection (coordMap r) := by
  obtain ⟨a, a0, rfl⟩ := hr
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  have inv : ∀ x, coordMap (Submodule.span ℝ {a})ᗮ.reflection (coordMap (Submodule.span ℝ {a})ᗮ.reflection x) = x := fun x => pi (by
    rw [coordMap_point, coordMap_point]; exact Submodule.reflection_reflection _ _)
  refine ⟨fun e => a0 ?_, inv, 0, a.ofLp, fun e => a0 ?_, fun x hx => pi ?_⟩
  · have h1 : point (coordMap (Submodule.span ℝ {a})ᗮ.reflection a.ofLp) = a := by rw [e]; rfl
    rw [coordMap_point] at h1
    have h2 : (Submodule.span ℝ {a})ᗮ.reflection a = -a := Submodule.reflection_orthogonalComplement_singleton_eq_neg a
    have h1 : (Submodule.span ℝ {a})ᗮ.reflection a = a := h1
    rw [h2] at h1
    ext k
    have h3 : -(a k) = a k := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k) h1
    show a k = 0
    linarith
  · ext k; exact congrFun e k
  · rw [coordMap_point]
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    rw [zero_add] at hx
    rw [← hx]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

/-- **On a compact space a reflection with a fixed point acts trivially.** -/
theorem reflection_acts_trivially {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [CompactSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (hv : IsPolytope v) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (W : S → Real v) (H : IsEquivariant ρ v s Θ W) (g : G) (hg : IsReflection (ρ g)) (y₀ : S) (h₀ : g • y₀ = y₀) (y : S) : g • y = y := by
  have : CompactSpace (Cls v) := Θ.symm.compactSpace
  have cpt : ∀ c : Cls v, IsCompact (connectedComponent c) := fun c => isClosed_connectedComponent.isCompact
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  have mv : ∀ a, coordMap (ρ g) ((W y₀).1 a) = (W y₀).1 ((s g : Equiv.Perm V) a) := fun a => pi (by
    rw [coordMap_point, H.isometry g y₀ a, h₀]; rfl)
  obtain ⟨σ, ⟨h1, h2, h3⟩, -⟩ := theorem_E_sharp d V v hv (W y₀) (coordMap (ρ g)) (coordMap_reflection hg) (by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (mv a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨(s g : Equiv.Perm V).symm a, rfl⟩, by rw [mv, Equiv.apply_symm_apply]⟩)
  have e : σ = (s g : Equiv.Perm V) := Equiv.ext fun a => (W y₀).2.1.2.injective ((h1 a).symm.trans (mv a))
  obtain ⟨w', hw', -⟩ := NamelessShapes.Solution.exists_renamed (s g) (W y)
  have := (h3 (cpt _)).2 (W y) w' (cpt _) (by rw [e]; exact hw')
  have e2 := H.equivariant g (W y) w' hw'
  have e3 : Θ (cl (W y)) = y := (congrArg Θ (H.inClass y)).trans (Θ.apply_symm_apply y)
  have e2 : Θ (cl w') = g • Θ (cl (W y)) := e2
  rw [this, e3] at e2
  exact e2.symm

end main

end NamelessShapes.Reflections

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SignedPermutations
public import NamelessShapes.DiagonalModel
public import NamelessShapes.BasicMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The rank of a group of signs that fixes a class in a compact component

=== HAND PROOF
`one_coordinate`. Let all changes of one sign permute the vertices of `w`, and let the component of the class of `w` be compact. The change of the sign of `x_i` is an affine reflection, so Theorem E applies. If one vertex `a` has `x_i > 0`, then all other changes of signs fix it, so it is on the axis `i`. If the vertices with `x_i ≥ 0` form a facet, then the form of this facet is invariant under the other
changes of signs, so it depends on `x_i` only, and all vertices with `x_i ≥ 0` have one height `c`.
`cross_or_box`. If one coordinate has the second type, then no coordinate `i` has the first type, since its vertex on the axis `i` would have the height `0` in the other coordinate. So all vertices have the coordinates `± c_i`, and all signs occur: a box. If all coordinates have the first type, then the vertices are `± c_i e_i`; the origin is no vertex, since it is the mean of the vertices `± c_1 e_1`.
`rank_bound`. Let `(C_2)^d` fix a class in a compact component, `d ≥ 3`. By `diagonal_model` the group acts by signs on some `w'` in the class. The homomorphism to `{1,-1}^d` is injective, so it is onto. By `cross_or_box` `w'` is a cross-polytope or a box, and after a change of the scales the class contains the regular cross-polytope or the cube. This contradicts `cube_not_compact`.
`odd_classes`. A group of order `2^d` that acts on a finite set with an odd number of elements has a fixed point; the components of a finite Hausdorff space are points.
`rank_le`. The homomorphism to `{1,-1}^d` is injective, so `2^m ≤ 2^d`.
`least_dimension`. If there is one class with names, `(C_2)^r` fixes it; so `r ≤ d`, and `r = d ≥ 3` is excluded. Conversely Corollary 1.3 with one class gives an `(r+1)`-polytope with `Aut(P) = (C_2)^r ⊂ O(r)`.

=== FIDELITY
`rank_bound`: `d ≥ 3`, `v` a `d`-polytope, the component of the class of `w` in the shape space with names is compact, `φ` an injective homomorphism of `{1,-1}^d` to the permutations of the vertices such that each `φ(u)` is a projective map of `w` to itself: impossible. `odd_classes`: `d ≥ 3`, the shape space with names is finite with an odd number of points; then no homomorphism of `{1,-1}^d` to `Aut(P)` is injective.
`least_dimension`: `r ≥ 3`; (i) if the shape space with names of a `d`-polytope is one point and `Aut(P)` contains `(C_2)^r`, then `d ≥ r + 1`; (ii) for each `N` there is an `(r+1)`-polytope with more than `N` vertices, one class with names and `Aut(P) ≅ (C_2)^r`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `rank_bound`, `odd_classes`, `least_dimension` SAME. `rank_le` SAME as the last sentence of the lemma on elementary abelian groups. `cross_or_box` is a step of a proof by contradiction: for `d ≥ 3` no realization meets its hypotheses, so it is no classification.
-/


open Module Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.Grp (combAut)
open PT4.MirC
open PL.N2 (NoRef.flip NoRef.flip_self NoRef.flip_ne NoRef.TT_flip NoRef.TT_refl NoRef.form_split NoRef.not_flat)

namespace NamelessShapes.Reflections

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

/-- one coordinate: one vertex on the positive side, on the axis; or all vertices at the heights `±c` -/
theorem one_coordinate (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) (hs : ∀ i a, ∃ b, w.1 b = NoRef.flip i (w.1 a)) (i : Fin d) :
    (∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a) ∨ ∃ c, 0 < c ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := by
  have hw := w.2.1
  have inj : Function.Injective w.1 := hw.2.injective
  obtain ⟨s, n, M, sT⟩ := mirror_of_map hw (NoRef.TT_refl i) fun a => by
    obtain ⟨b, hb⟩ := hs i a; exact ⟨b, by rw [NoRef.TT_flip, hb]⟩
  have sv : ∀ a, w.1 (s a) = NoRef.flip i (w.1 a) := fun a => by rw [sT, NoRef.TT_flip]
  rcases compact_component hv w M hK with ⟨a, ha, ua⟩ | hF
  · left
    have ha : 0 < w.1 a i := ha
    refine ⟨a, ha, fun j hj => ?_, fun k hk => ua k hk⟩
    obtain ⟨b, hb⟩ := hs j a
    have e : b = a := ua b (by show 0 < w.1 b i; rw [hb, NoRef.flip_ne hj.symm]; exact ha)
    have := congrFun hb j
    rw [e, NoRef.flip_self] at this; linarith
  · right
    have hF : PT4Fin.IsFacet w.1 {k | 0 ≤ w.1 k i} := hF
    obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ _).1 hF.1
    have mem : ∀ k, 0 ≤ w.1 k i ↔ g (1, w.1 k) = 0 := fun k => by
      have : k ∈ {k | 0 ≤ w.1 k i} ↔ k ∈ {k | g (1, w.1 k) = 0} := by rw [g2]
      exact this
    have dif : ∀ j x, g (1, NoRef.flip j x) = g (1, x) - 2 * (x j * g (0, Pi.single j 1)) := fun j x => PL.N2.NoRef.form_flip g j x
    have u0 : ∀ j, j ≠ i → g (0, Pi.single j 1) = 0 := fun j hj => by
      have z : ∀ k, 0 ≤ w.1 k i → w.1 k j * g (0, Pi.single j 1) = 0 := fun k hk => by
        obtain ⟨b, hb⟩ := hs j k
        have h1 := (mem b).1 (by rw [hb, NoRef.flip_ne hj.symm]; exact hk)
        rw [hb, dif, (mem k).1 hk] at h1; linarith
      by_contra q
      obtain ⟨k, hk⟩ := NoRef.not_flat hw j
      apply hk
      by_cases c : 0 ≤ w.1 k i
      · exact (mul_eq_zero.1 (z k c)).resolve_right q
      · obtain ⟨b, hb⟩ := hs i k
        have := (mul_eq_zero.1 (z b (by rw [hb, NoRef.flip_self]; linarith))).resolve_right q
        rwa [hb, NoRef.flip_ne hj] at this
    have val : ∀ k, g (1, w.1 k) = g (1, 0) + w.1 k i * g (0, Pi.single i 1) := fun k => by
      rw [NoRef.form_split, Finset.sum_eq_single i (fun j _ hj => by rw [u0 j hj, mul_zero]) (fun q => absurd (Finset.mem_univ i) q)]
    obtain ⟨u, hu⟩ := exists_pos w M
    have hu : 0 < w.1 u i := hu
    have ui : g (0, Pi.single i 1) ≠ 0 := fun q => hF.2.1 (Set.eq_univ_of_forall fun k => by
      have h1 := (mem u).1 hu.le
      rw [val, q, mul_zero] at h1
      exact (mem k).2 (by rw [val, q, mul_zero]; exact h1))
    have on : ∀ k, 0 ≤ w.1 k i → w.1 k i = w.1 u i := fun k hk => by
      have h1 := (mem k).1 hk; have h2 := (mem u).1 hu.le
      rw [val] at h1 h2
      exact mul_right_cancel₀ ui (by linarith)
    refine ⟨w.1 u i, hu, fun k => ?_⟩
    by_cases c : 0 ≤ w.1 k i
    · exact .inl (on k c)
    · right
      have := on (s k) (by rw [sv, NoRef.flip_self]; linarith)
      rw [sv, NoRef.flip_self] at this; linarith

/-- **Changes of signs.** If all changes of signs of the coordinates permute the vertices of `w` and the component of `w` is compact, then `w` is a cross-polytope with axes along the coordinates, or a box. -/
theorem cross_or_box (hd : 1 ≤ d) (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) (hs : ∀ i a, ∃ b, w.1 b = NoRef.flip i (w.1 a)) :
    ∃ c : Fin d → ℝ, (∀ i, 0 < c i) ∧ (Set.range w.1 = {x | ∃ i, x = Pi.single i (c i) ∨ x = Pi.single i (-c i)} ∨ Set.range w.1 = {x | ∀ i, x i = c i ∨ x i = -c i}) := by
  classical
  have one := one_coordinate hv w hK hs
  have hw := w.2.1
  have fs : ∀ (i : Fin d) (t : ℝ), NoRef.flip i (Pi.single i t) = Pi.single i (-t) := fun i t => funext fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [NoRef.flip_self, Pi.single_eq_same, Pi.single_eq_same]
    · rw [NoRef.flip_ne h, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
  by_cases P : ∃ j c, 0 < c ∧ ∀ k, w.1 k j = c ∨ w.1 k j = -c
  · -- a box
    obtain ⟨j, cj, cj0, hj⟩ := P
    have all : ∀ i, ∃ c, 0 < c ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := fun i => by
      rcases eq_or_ne j i with rfl | e
      · exact ⟨cj, cj0, hj⟩
      refine (one i).resolve_left fun ⟨a, _, a2, _⟩ => ?_
      rcases hj a with q | q <;> rw [a2 j e] at q <;> linarith
    choose c c0 hc using all
    refine ⟨c, c0, .inr (Set.ext fun x => ⟨?_, fun hx => ?_⟩)⟩
    · rintro ⟨k, rfl⟩ i; exact hc i k
    · obtain ⟨u, -⟩ := NoRef.not_flat hw ⟨0, hd⟩
      have ind : ∀ s : Finset (Fin d), ∃ k, ∀ i ∈ s, w.1 k i = x i := fun s => by
        induction s using Finset.induction_on with
        | empty => exact ⟨u, by simp⟩
        | insert i s his ih =>
          obtain ⟨k, hk⟩ := ih
          by_cases q : w.1 k i = x i
          · exact ⟨k, fun l hl => by
              rcases Finset.mem_insert.1 hl with rfl | hl
              exacts [q, hk l hl]⟩
          · obtain ⟨b, hb⟩ := hs i k
            refine ⟨b, fun l hl => ?_⟩
            rcases Finset.mem_insert.1 hl with rfl | hl
            · rw [hb, NoRef.flip_self]
              rcases hx l with h | h <;> rcases hc l k with h' | h' <;> rw [h, h'] at q ⊢ <;> first | exact absurd rfl q | ring
            · rw [hb, NoRef.flip_ne fun e => his (by rw [← e]; exact hl)]; exact hk l hl
      obtain ⟨k, hk⟩ := ind Finset.univ
      exact ⟨k, funext fun i => hk i (Finset.mem_univ i)⟩
  · -- a cross-polytope
    push Not at P
    have all : ∀ i, ∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a := fun i => (one i).resolve_right fun ⟨c, c0, hc⟩ => by
      obtain ⟨k, h1, h2⟩ := P i c c0
      exact (hc k).elim h1 h2
    choose a a1 a2 a3 using all
    have sg : ∀ i, w.1 (a i) = Pi.single i (w.1 (a i) i) := fun i => funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]; exact a2 i j h
    have nz : ∀ k, ∃ i, w.1 k i ≠ 0 := fun k => by
      by_contra q
      push Not at q
      have k0 : w.1 k = 0 := funext q
      obtain ⟨g, g0, gz⟩ := (PT4Fin.face_iff _ _).1 (PT4Fin.face_vertex w.1 hw.2 k)
      have memk : ∀ j, j = k ↔ g (1, w.1 j) = 0 := fun j => by
        have : j ∈ ({k} : Set V) ↔ j ∈ {i | g (1, w.1 i) = 0} := by rw [gz]
        exact this
      have gk : g (1, 0) = 0 := by have := (memk k).1 rfl; rwa [k0] at this
      let i : Fin d := ⟨0, hd⟩
      obtain ⟨b, hb⟩ := hs i (a i)
      have h1 := g0 (a i)
      have h2 := g0 b
      rw [hb, PL.N2.NoRef.form_flip] at h2
      have h3 : g (1, w.1 (a i)) = w.1 (a i) i * g (0, Pi.single i 1) := by
        rw [NoRef.form_split, gk, zero_add, Finset.sum_eq_single i (fun j _ hj => by rw [a2 i j hj, zero_mul]) (fun q => absurd (Finset.mem_univ i) q)]
      have h4 : a i = k := (memk _).2 (by linarith)
      have := a1 i
      rw [h4, q i] at this
      exact lt_irrefl _ this
    refine ⟨fun i => w.1 (a i) i, a1, .inl (Set.ext fun x => ⟨?_, ?_⟩)⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := nz k
      rcases lt_or_gt_of_ne hi with q | q
      · obtain ⟨b, hb⟩ := hs i k
        have h := a3 i b (by rw [hb, NoRef.flip_self]; linarith)
        refine ⟨i, .inr ?_⟩
        have e : w.1 k = NoRef.flip i (w.1 b) := by
          rw [hb]; funext j
          rcases eq_or_ne j i with rfl | h
          · rw [NoRef.flip_self, NoRef.flip_self, neg_neg]
          · rw [NoRef.flip_ne h, NoRef.flip_ne h]
        rw [e, h, sg, fs]
      · exact ⟨i, .inl (by rw [a3 i k q]; exact sg i)⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨a i, sg i⟩
      · obtain ⟨b, hb⟩ := hs i (a i)
        exact ⟨b, by rw [hb, sg, fs]⟩

/-- **The rank bound.** Let `d ≥ 3`. No class in a compact component of the shape space of a `d`-polytope is fixed by a subgroup of `Aut(P)` that is isomorphic to `(C_2)^d`. -/
theorem rank_bound (hd : 3 ≤ d) (hv : IsPolytope v) (w : Real v) (hK : IsCompact (connectedComponent (cl w))) (φ : (Fin d → ℤˣ) →* Equiv.Perm V) (hφ : Function.Injective φ)
    (h : ∀ u, IsProjIso w.1 w.1 (φ u)) : False := by
  classical
  cases nonempty_fintype V
  obtain ⟨w', χ, hc, hχ⟩ := diagonal_model hv w φ h
  have inj : Function.Injective χ := fun u u' e => hφ (Equiv.ext fun a => w'.2.1.2.injective (by rw [hχ, hχ, e]))
  have sur : Function.Surjective χ := Finite.injective_iff_surjective.1 inj
  rw [← hc] at hK
  have hs : ∀ i a, ∃ b, w'.1 b = NoRef.flip i (w'.1 a) := fun i a => by
    obtain ⟨u, hu⟩ := sur (Function.update 1 i (-1))
    refine ⟨φ u a, (hχ u a).trans (funext fun j => ?_)⟩
    rw [hu]
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, NoRef.flip_self]; simp
    · rw [Function.update_of_ne hj, NoRef.flip_ne hj]; simp
  obtain ⟨c, c0, hR⟩ := cross_or_box (by omega) hv w' hK hs
  -- the scaled realization
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (c i)⁻¹ (inv_ne_zero (c0 i).ne')
  have ev : ∀ x i, e x i = (c i)⁻¹ * x i := fun x i => rfl
  let w₂ : V → Fin d → ℝ := fun a => e (w'.1 a)
  have pr : IsProjIso w'.1 w₂ (Equiv.refl V) := ⟨LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) e, fun _ => 1, fun a => ⟨one_pos, by rw [one_smul]; rfl⟩⟩
  have hw₂ : IsPolytope w₂ ∧ IsCombIso v w₂ (Equiv.refl V) := ⟨PT4.Face.proj_polytope w'.2.1 pr, by
    have h5 := w'.2.2; have h6 : IsCombIso w'.1 w₂ (Equiv.refl V) := PT4.G.proj_comb' pr
    intro Z; rw [h5 Z, h6]; simp⟩
  have hc2 : cl w' = cl ⟨w₂, hw₂⟩ := Quotient.sound pr
  rw [hc2] at hK
  have rg : Set.range w₂ = e '' Set.range w'.1 := by rw [← Set.range_comp]; rfl
  have es : ∀ i t, e (Pi.single i t) = Pi.single i ((c i)⁻¹ * t) := fun i t => funext fun j => by
    rw [ev]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero]
  refine cube_not_compact hd hv ⟨w₂, hw₂⟩ hK one_pos (hR.imp (fun hR => ?_) fun hR => ?_)
  · show Set.range w₂ = _
    rw [rg, hR]
    ext x; constructor
    · rintro ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨i, .inl (by rw [es, inv_mul_cancel₀ (c0 i).ne'])⟩
      · exact ⟨i, .inr (by rw [es, mul_neg, inv_mul_cancel₀ (c0 i).ne'])⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨_, ⟨i, .inl rfl⟩, by rw [es, inv_mul_cancel₀ (c0 i).ne']⟩
      · exact ⟨_, ⟨i, .inr rfl⟩, by rw [es, mul_neg, inv_mul_cancel₀ (c0 i).ne']⟩
  · show Set.range w₂ = _
    rw [rg, hR]
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩ i
      refine (hy i).imp (fun q => ?_) fun q => ?_ <;> rw [ev, q]
      · exact inv_mul_cancel₀ (c0 i).ne'
      · rw [mul_neg, inv_mul_cancel₀ (c0 i).ne']
    · intro hx
      refine ⟨fun i => c i * x i, fun i => (hx i).imp (fun q => ?_) fun q => ?_, funext fun i => ?_⟩
      · show c i * x i = c i; rw [q, mul_one]
      · show c i * x i = -c i; rw [q, mul_neg, mul_one]
      · rw [ev, ← mul_assoc, inv_mul_cancel₀ (c0 i).ne', one_mul]

omit [Finite V] in
/-- a class that is fixed by the action of `Aut(P)`, as a projective map -/
theorem fixed_iso (w : Real v) (σ : combAut v) (h : σ • cl w = cl w) : IsProjIso w.1 w.1 σ.1 := by
  have e : cl (PT4.Cor.rn σ w) = cl w := h
  obtain ⟨g, k, hk⟩ : IsProjIso (PT4.Cor.rn σ w).1 w.1 (Equiv.refl V) := Quotient.exact e
  refine ⟨g, fun a => k (σ.1 a), fun a => ⟨(hk _).1, ?_⟩⟩
  have h1 := (hk (σ.1 a)).2
  have h2 : (PT4.Cor.rn σ w).1 (σ.1 a) = w.1 a := PT4.Cor.rn_apply σ w a
  rw [h2] at h1; exact h1

/-- **Parity.** Let `d ≥ 3`. If a `d`-polytope has a finite odd number of classes with names, then its group of automorphisms contains no subgroup isomorphic to `(C_2)^d`. -/
theorem odd_classes (hd : 3 ≤ d) (hv : IsPolytope v) [Finite (Cls v)] (ho : Odd (Nat.card (Cls v))) (φ : (Fin d → ℤˣ) →* combAut v) : ¬ Function.Injective φ := fun hφ => by
  classical
  have := Fintype.ofFinite (Cls v)
  let _ : MulAction (Fin d → ℤˣ) (Cls v) := MulAction.compHom _ φ
  have hp : IsPGroup 2 (Fin d → ℤˣ) := IsPGroup.of_card (n := d) (by simp [Nat.card_eq_fintype_card])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ : (MulAction.fixedPoints (Fin d → ℤˣ) (Cls v)).Nonempty :=
    hp.nonempty_fixed_point_of_prime_not_dvd_card _ (fun q => (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 q))
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
  exact rank_bound hd hv w isClosed_connectedComponent.isCompact ((combAut v).subtype.comp φ) (Subtype.val_injective.comp hφ) fun u => fixed_iso w (φ u) (hc u)

/-- the rank of a group of signs that fixes one class is at most `d` -/
theorem rank_le (hv : IsPolytope v) (w : Real v) {m : ℕ} (φ : (Fin m → ℤˣ) →* Equiv.Perm V) (hφ : Function.Injective φ) (h : ∀ u, IsProjIso w.1 w.1 (φ u)) : m ≤ d := by
  obtain ⟨w', χ, hc, hχ⟩ := diagonal_model hv w φ h
  have inj : Function.Injective χ := fun u u' e => hφ (Equiv.ext fun a => w'.2.1.2.injective (by rw [hχ, hχ, e]))
  have := Nat.card_le_card_of_injective χ inj
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

end NamelessShapes.Reflections

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge

/-- **The least dimension.** Let `r ≥ 3`. (i) If all realizations of a `d`-polytope are projectively equivalent with their names, and its group of automorphisms contains `(C_2)^r`, then `d ≥ r + 1`.
(ii) For each `N` there is an `(r+1)`-polytope with more than `N` vertices whose realizations are all projectively equivalent with their names and whose group of automorphisms is `(C_2)^r`. -/
theorem least_dimension (r : ℕ) (hr : 3 ≤ r) :
    (∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), Challenge.IsPolytope v → Subsingleton (ShapeSpace v) → ∀ φ : (Fin r → ℤˣ) →* Aut v, Function.Injective φ → r + 1 ≤ d) ∧
      ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin (r + 1) → ℝ), N < Fintype.card V ∧ Challenge.IsPolytope v ∧ Subsingleton (ShapeSpace v) ∧ Nonempty ((Fin r → ℤˣ) ≃* Aut v) := by
  constructor
  · intro d V _ v hv hs φ hφ
    let w : PT4.G.Real v := ⟨v, hv, fun Z => by simp⟩
    have hs : Subsingleton (PT4.G.Cls v) := hs
    have fx : ∀ u, PU6.IsProjIso w.1 w.1 (φ u).1 := fun u => fixed_iso w (φ u) (Subsingleton.elim _ _)
    have h1 : r ≤ d := rank_le hv w ((Aut v).subtype.comp φ) (Subtype.val_injective.comp hφ) fx
    rcases h1.eq_or_lt with rfl | h
    · have : Finite (PT4.G.Cls v) := inferInstance
      exact (rank_bound hr hv w isClosed_connectedComponent.isCompact ((Aut v).subtype.comp φ) (Subtype.val_injective.comp hφ) fx).elim
    · exact h
  · intro N
    obtain ⟨V, fV, v, h1, h2, ⟨s⟩, h3, -⟩ := Remarks.trivial_action_on_a_point (r + 1) (by omega) (Fin r → ℤˣ) ⟨PT4.Cor.sg r, PT4.Cor.sg_inj r⟩ N
    exact ⟨V, fV, v, h1, h2, ⟨fun a b => by
      obtain ⟨w, rfl⟩ := Quot.exists_rep a
      obtain ⟨w', rfl⟩ := Quot.exists_rep b
      exact Quot.sound (h3 w w')⟩, ⟨s⟩⟩

end NamelessShapes.Reflections

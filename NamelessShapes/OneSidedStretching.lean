/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SmallClaims

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. Let f = b + sum a_k x_k be 0 on the mirror of T, and let n be the vector with T(x) = x - 2 f(x) n. For l > 0 let w^l be w with the negative heights f multiplied by l. This is a realization of P.
2. If neither (i) nor (ii) of Theorem E holds, then there are two vertices with f > 0, and some facet that meets the side f > 0 and misses the side f < 0 misses a vertex with f >= 0. Then a cycle ratio, which is a continuous function on M(P), is unbounded on the classes of the w^l, l > 0 (the four-cycle and the six-cycle of the printed proof).
   So no compact set contains the classes of all w^l, l > 0.
3. The half l >= 1. The linear map (t, x) -> (t, x - (1 + l) f(t, x) n) multiplies the heights by -l. It takes the vertex a of the polytope for 1/l to the vertex s(a) of the polytope for l (`stretch_inverse`). So the class for 1/l is the image under s of the class for l. The action of s on M(P) is continuous.
   If a compact set K contained the classes for l >= 1, then the union of K and s(K) would be compact and would contain the classes for all l > 0, against 2.

=== FIDELITY
Printed (Section 1.4): "The conclusion of Theorem D can fail if a reflection in G fixes a point y of S. By part (ii) of that theorem the realization W(y) would be symmetric with respect to a hyperplane. Such a polytope can be stretched on one side of the hyperplane. The resulting path in M(P) leaves every compact set, unless the face lattice satisfies one of the two conditions below."
Printed (proof of Theorem E): "For lambda>0 multiply negative heights by lambda to obtain w^lambda. [...] Hence w^lambda is a path in Real(P) from w."
Lean: `one_sided_stretching`. "Very special" is: (i) or (ii) of Theorem E holds. "Leaves every compact set" is: no compact set contains the path. Lean does not say that the path is outside a given compact set for all large lambda.
The path is W, with W(1) = w; the side is f < 0 for one of the two choices of the sign of f.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `one_sided_stretching` WEAKER. Missing: the path when (i) or (ii) of Theorem E holds. `stretching_path` in StretchingPath.lean has this part. `stretching` WEAKER: its path runs over all factors l > 0, as in the proof of Theorem E, and it gives no path in the cases (i) and (ii).
`stretch_inverse` DIFFERENT: a step of the proof with no printed counterpart.
-/

namespace NamelessShapes.Remarks

open Set Topology Module

section
open PT4.G PT4.MirC PT4.Syd
open PU6 (IsPolytope IsFace IsCombIso)

/-- Stretching by `l⁻¹` on the negative side is, up to a projective map that keeps the names, stretching by `l` with the names changed by the reflection. -/
theorem stretch_inverse {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {f : Dual ℝ (PT4Fin.Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s f n)
    (l l' : Set.Ioi (0 : ℝ)) (hl : (l : ℝ) * l' = 1) : ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))), ∀ i, g (1, (moved w M l').1 i) = (1, (moved w M l).1 (s i)) := by
  let g : ℝ → (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := fun l => LinearMap.id - (1 + l) • f.smulRight ((0, n) : ℝ × (Fin d → ℝ))
  have ga : ∀ l z, g l z = z - ((1 + l) * f z) • ((0, n) : ℝ × (Fin d → ℝ)) := fun l z => by show z - (1 + l) • (f z • _) = _; rw [smul_smul]
  have fg : ∀ l z, f (g l z) = -l * f z := fun l z => by rw [ga, map_sub, map_smul, M.unit]; simp; ring
  have comp : ∀ a b : ℝ, a * b = 1 → ∀ z, g a (g b z) = z := fun a b h z => by
    rw [ga, fg, ga, sub_sub, ← add_smul]
    have : (1 + b) * f z + (1 + a) * (-b * f z) = 0 := by linear_combination (-f z) * h
    rw [this, zero_smul, sub_zero]
  let e : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearEquiv.ofLinearMap (g l) (g l') (LinearMap.ext (comp _ _ hl)) (LinearMap.ext (comp _ _ (by rw [mul_comm]; exact hl)))
  refine ⟨e, fun i => ?_⟩
  show g l (1, w.1 i + (ht l' (f (1, w.1 i)) - f (1, w.1 i)) • n) = (1, w.1 (s i) + (ht l (f (1, w.1 (s i))) - f (1, w.1 (s i))) • n)
  rw [ga, M.ht, split_form, M.unit, M.map]
  have key : ht l (-f (1, w.1 i)) = -(l : ℝ) * ht l' (f (1, w.1 i)) := by
    have l0 : (0 : ℝ) < l := l.2
    unfold ht
    split_ifs with h1 h2 h2
    · have : f (1, w.1 i) = 0 := le_antisymm (by linarith) h2
      rw [this]; ring
    · linear_combination (f (1, w.1 i)) * hl
    · ring
    · exact absurd (by linarith) h1
  rw [key]
  refine Prod.ext ?_ ?_
  · simp
  · show w.1 i + (ht l' (f (1, w.1 i)) - f (1, w.1 i)) • n - ((1 + (l : ℝ)) * (f (1, w.1 i) + (ht l' (f (1, w.1 i)) - f (1, w.1 i)) * 1)) • n = _
    module

/-- The two cases of Theorem E, or the stretched polytopes leave every compact set. -/
theorem stretching {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real v) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {f : Dual ℝ (PT4Fin.Eh d)} (hT : IsRefl T f) (hs : ∀ i, ∃ j, T (w.1 i) = w.1 j) :
    ∃ s : Equiv.Perm V, IsCombIso v v s ∧ (∀ i, w.1 (s i) = T (w.1 i)) ∧
      (((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨
        ∃ n, ∃ M : Mirror w.1 s f n, Escapes w M) := by
  classical
  have := Fintype.ofFinite V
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
  by_cases D : (∃! x, 0 < f (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ f (1, w.1 i)}
  swap
  · right
    refine ⟨n, M, ?_⟩
    obtain ⟨x, hx⟩ := exists_pos w M
    obtain ⟨A, hA, -⟩ := exists_plus w M hx
    by_cases q : ∃ y, 0 < f (1, w.1 y) ∧ y ≠ x
    · obtain ⟨y, hy, hyx⟩ := q
      have ne : ¬ ∀ t, 0 ≤ f (1, w.1 t) → t ∈ A := fun q => D (Or.inr (by
        have : A = {i | 0 ≤ f (1, w.1 i)} := Set.Subset.antisymm hA.nonneg q
        rw [← this]; exact hA.facet))
      push Not at ne
      obtain ⟨t, ht, htA⟩ := ne
      exact mirror_main hv w M hA hyx hy hx ht htA
    · push Not at q
      exact absurd (Or.inl ⟨x, hx, fun y hy => q y hy⟩) D
  left
  rcases D with ⟨a, ha, ua⟩ | H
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

end

open NamelessShapes.Challenge NamelessShapes.Solution

/-- **Section 1.4 and the proof of Theorem E.** Let `w` be a realization of `P` and `T` an affine reflection that takes the set of the vertices of `w` onto itself, and let `s` be the automorphism with `T(w_a) = w_{s(a)}`.
Then (i) or (ii) of Theorem E holds, or stretching on one side of the mirror gives a path in `𝓜(P)` that starts at the class of `w` and is contained in no compact set. The side is `b + ∑ a_k x_k < 0`, and `W λ` is `w` with the
heights over the mirror multiplied by `λ ≥ 1` on this side: `(x - T x)/2` is the height vector of `x`. -/
theorem one_sided_stretching {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T) (hs : T '' range w.1 = range w.1) :
    ∃ s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧
      ((∃ A, Challenge.IsFacet v A ∧ Challenge.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = univ) ∨ (∃ a, s a ≠ a ∧ ∀ Z, Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨
        ∃ (b : ℝ) (a : Fin d → ℝ) (W : Ici (1 : ℝ) → Realization v), a ≠ 0 ∧ (∀ x, b + ∑ k, a k * x k = 0 → T x = x) ∧
          (∀ l i, (W l).1 i = if 0 ≤ b + ∑ k, a k * w.1 i k then w.1 i else w.1 i + (((l : ℝ) - 1) / 2) • (w.1 i - T (w.1 i))) ∧
          W ⟨1, le_refl (1 : ℝ)⟩ = w ∧ Continuous W ∧ ∀ K : Set (ShapeSpace v), IsCompact K → ¬ range (fun l => cls (W l)) ⊆ K) := by
  classical
  obtain ⟨T1, T2, b, a, a0, T3⟩ := hT
  let f : Dual ℝ (PT4Fin.Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by simp [f]
  have f1 : ∀ x, f (1, x) = b + ∑ k, a k * x k := fun x => by rw [fv, mul_one]
  have hR : PT4.MirC.IsRefl T f := by
    refine ⟨⟨a, ?_⟩, fun x hx => T3 x (by rw [← f1]; exact hx), T2, ?_⟩
    · rw [fv, mul_zero, zero_add]
      intro h
      refine a0 (funext fun k => ?_)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (a k)).1 h k (Finset.mem_univ k))
    · by_contra q; push Not at q; exact T1 (AffineMap.ext q)
  obtain ⟨s, s1, s2, s3⟩ := stretching (v := v) hv w hR fun i => by
    have : T (w.1 i) ∈ range w.1 := by rw [← hs]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  refine ⟨s, fun i => (s2 i).symm, s1, ?_⟩
  rcases s3 with (h | h) | ⟨n, M, E1, E2, E3, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr ?_)
  let up : Ici (1 : ℝ) → Ioi (0 : ℝ) := fun l => ⟨l, lt_of_lt_of_le one_pos (mem_Ici.1 l.2)⟩
  have cup : Continuous up := Continuous.subtype_mk continuous_subtype_val _
  let W : Ici (1 : ℝ) → Realization v := fun l => PT4.MirC.moved w M (up l)
  have cW : Continuous W := (PT4.MirC.moved_cont w M).comp cup
  refine ⟨b, a, W, a0, T3, fun l i => ?_, PT4.MirC.moved_one w M, cW, fun K hK sub => ?_⟩
  · show w.1 i + (PT4.MirC.ht l (f (1, w.1 i)) - f (1, w.1 i)) • n = _
    rw [← s2 i, M.map i, ← f1]
    unfold PT4.MirC.ht
    split_ifs with h
    · rw [sub_self, zero_smul, add_zero]
    · module
  · -- the other half of the path is the image of this half under `s`
    let σ : Aut v := ⟨s, s1⟩
    let ren : ShapeSpace v → ShapeSpace v := Quot.map (rename σ) fun _ _ h => rename_cls σ h
    have cren : Continuous ren := continuous_quot_lift _ (continuous_quot_mk.comp (rename_continuous σ))
    refine E3 (K ∪ ren '' K) (hK.union (hK.image cren)) ?_
    rintro _ ⟨l, rfl⟩
    rcases le_total 1 (l : ℝ) with h | h
    · exact Or.inl (sub ⟨⟨l, h⟩, rfl⟩)
    · right
      have l0 : (0 : ℝ) < l := l.2
      have hl : 1 ≤ (l : ℝ)⁻¹ := (one_le_inv₀ l0).2 h
      refine ⟨_, sub ⟨⟨(l : ℝ)⁻¹, hl⟩, rfl⟩, ?_⟩
      obtain ⟨g, hg⟩ := stretch_inverse w M (up ⟨(l : ℝ)⁻¹, hl⟩) l (inv_mul_cancel₀ l0.ne')
      have ss : ∀ i, s (s i) = i := fun i => M.invol w.2.1 i
      refine (Quot.sound (r := fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)) ⟨g, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩).symm
      rw [one_smul]
      refine (hg i).trans (Prod.ext rfl ?_)
      show (PT4.MirC.moved w M _).1 (s i) = (rename σ _).1 i
      rw [rename_apply]
      exact congrArg _ ((Equiv.eq_symm_apply s).2 (ss i))

end NamelessShapes.Remarks

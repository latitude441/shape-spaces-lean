/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.OneSidedStretching

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. The path. Let f = b + sum a_k x_k be 0 on the mirror of T. For l >= 1 let w^l be w with the vertices on the side f < 0 moved to l times their height. The realization w^l has the faces of w, so it is a realization of P, and it depends continuously on l, with w^1 = w. This needs no condition on P.
2. Let neither (i) nor (ii) of Theorem E hold. Then two vertices have f > 0, and a facet A with all vertices in f >= 0 and one in f > 0 misses a vertex with f >= 0. The two cases of the printed proof give a continuous function R on M(P), a cycle ratio, with one of these values at the class of w^l, for all l > 0:
   R = (a^2 + b^2 + ab(l + 1/l))/(a - b)^2 with 0 < b < a, or R = 1/l.
3. Let K be a compact set of M(P). In the first case R is bounded on K, and R tends to infinity with l. So the class of w^l is not in K for all large l.
   In the second case let s act on M(P) by the change of the names. The class of w^(1/l) is the image under s of the class of w^l (`stretch_inverse`). If the class of w^l is in K, then the class of w^(1/l) is in the compact set s(K), and R has the value l there. R is bounded on s(K). So the class of w^l is not in K for all large l.

=== FIDELITY
Printed (Section 1.4): "The conclusion of Theorem D can fail if a reflection in G fixes a point y of S. By part (ii) of that theorem the realization W(y) would be symmetric with respect to a hyperplane. Such a polytope can be stretched on one side of the hyperplane. The resulting path in M(P) leaves every compact set, unless the face lattice satisfies one of the two conditions below."
Reading: the exception "unless the face lattice satisfies one of the two conditions" belongs to "leaves every compact set" only. The path itself exists for each P.
Lean: `stretching_path`. For each polytope P, each realization w and each affine reflection T that takes the set of the vertices of w onto itself there is the path W, for l >= 1, with W(1) = w, continuous in Real(P) and in M(P). Then: (i) or (ii) of Theorem E holds (the two conditions), or for each compact set K of M(P) the class of W(l) is outside K for all large l ("leaves every compact set", in the strongest sense).
The side is f < 0, for one of the two choices of the sign of f. (x - T x)/2 is the height vector of x.
`stretching_path` contains `one_sided_stretching`: there the path is stated only as the third alternative, and only "no compact set contains the path".
Printed (proof of Theorem E): "For lambda>0 multiply negative heights by lambda to obtain w^lambda. [...] Hence w^lambda is a path in Real(P) from w." The part lambda >= 1 of this path is the first part of `stretching_path`.
The first sentence of the quotation (W(y) is symmetric) is (ii) of the theorem with (1.1) and is not repeated here.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `stretching_path` STRONGER: the path exists for each P, and unless (i) or (ii) of Theorem E holds it is outside each compact set from some factor on; affine reflections that are not orthogonal are allowed too. The two conditions of the printed sentence are (i) and (ii).
-/

namespace NamelessShapes.Remarks

open Set Topology Module

section
open PT4.G PT4.MirC PT4.Syd
open PU6 (IsPolytope IsFace IsCombIso)

/-- A continuous function on the shape space with one of the two printed values: it tends to infinity along the path for `l → ∞`, or it is `1/l`. -/
def Unbounded {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (PT4Fin.Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) : Prop :=
  ∃ R : Cls v → ℝ, Continuous R ∧ ((∀ C : ℝ, ∃ L : ℝ, ∀ l : Set.Ioi (0 : ℝ), L ≤ l → C < R (cl (moved w M l))) ∨ ∀ l : Set.Ioi (0 : ℝ), R (cl (moved w M l)) = 1 / l)

/-- the first case of the proof of Theorem E -/
theorem unbounded_first {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (PT4Fin.Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V}
    (hA : Plus w.1 h A) {x : V} (hx : 0 < h (1, w.1 x)) (hxA : x ∉ A) : Unbounded w M := by
  obtain ⟨R, a, b, hR, hb, hab, val⟩ := first_value hv w M hA hx hxA
  refine ⟨R, hR, Or.inl fun C => ⟨(|C| + 1) * (a - b) ^ 2 / (a * b), fun l hl => ?_⟩⟩
  have d0 : 0 < a - b := by linarith
  have h2 : 0 < (a - b) ^ 2 := by positivity
  have ha : 0 < a := by linarith
  have l0 : (0 : ℝ) < l := l.2
  have h3 := (div_le_iff₀ (mul_pos ha hb)).1 hl
  have h4 : 0 < a * b * (1 / (l : ℝ)) := by positivity
  have h5 : C * (a - b) ^ 2 ≤ |C| * (a - b) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
  have h6 : a * b * ((l : ℝ) + 1 / l) = l * (a * b) + a * b * (1 / (l : ℝ)) := by ring
  rw [val, lt_div_iff₀ h2, h6]
  linarith [sq_nonneg a, sq_nonneg b, add_mul |C| 1 ((a - b) ^ 2)]

/-- both cases (as `PT4.MirC.mirror_main`, with the values) -/
theorem unbounded {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (PT4Fin.Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V}
    (hA : Plus w.1 h A) {x y : V} (hxy : x ≠ y) (hx : 0 < h (1, w.1 x)) (hy : 0 < h (1, w.1 y)) {t : V} (ht : 0 ≤ h (1, w.1 t)) (htA : t ∉ A) : Unbounded w M := by
  rcases ht.eq_or_lt with h0 | h0
  · by_cases hxA : x ∈ A
    · obtain ⟨I, hI, hyI, hxI⟩ := facet_sep w hxy
      by_cases q : ∀ i ∈ I, 0 ≤ h (1, w.1 i)
      · exact unbounded_first hv w M ⟨hI, q, y, hyI, hy⟩ hx hxI
      · push Not at q
        obtain ⟨z, hz, hz0⟩ := q
        obtain ⟨R, hR, val⟩ := second_value hv w M hA hx hxA h0.symm htA hI hxI hyI hy hz hz0
        exact ⟨R, hR, Or.inr val⟩
    · exact unbounded_first hv w M hA hx hxA
  · exact unbounded_first hv w M hA h0 htA

/-- The mirror of `T`, and: one of the two cases of Theorem E holds, or a cycle ratio of the stretched polytopes is unbounded. -/
theorem stretching_mirror {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (w : Real v) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {f : Dual ℝ (PT4Fin.Eh d)} (hT : IsRefl T f) (hs : ∀ i, ∃ j, T (w.1 i) = w.1 j) :
    ∃ (s : Equiv.Perm V) (n : Fin d → ℝ) (M : Mirror w.1 s f n), IsCombIso v v s ∧ (∀ i, w.1 (s i) = T (w.1 i)) ∧
      (((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨ Unbounded w M) := by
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
  refine ⟨s, n, M, av, hsT, ?_⟩
  by_cases D : (∃! x, 0 < f (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ f (1, w.1 i)}
  swap
  · right
    obtain ⟨x, hx⟩ := exists_pos w M
    obtain ⟨A, hA, -⟩ := exists_plus w M hx
    by_cases q : ∃ y, 0 < f (1, w.1 y) ∧ y ≠ x
    · obtain ⟨y, hy, hyx⟩ := q
      have ne : ¬ ∀ t, 0 ≤ f (1, w.1 t) → t ∈ A := fun q => D (Or.inr (by
        have : A = {i | 0 ≤ f (1, w.1 i)} := Set.Subset.antisymm hA.nonneg q
        rw [← this]; exact hA.facet))
      push Not at ne
      obtain ⟨t, ht, htA⟩ := ne
      exact unbounded hv w M hA hyx hy hx ht htA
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

/-- **Section 1.4.** Let `w` be a realization of `P` and `T` an affine reflection that takes the set of the vertices of `w` onto itself, and let `s` be the automorphism with `T(w_a) = w_{s(a)}`.
Stretching on one side of the mirror gives a path in `𝓜(P)` that starts at the class of `w`: the side is `b + ∑ a_k x_k < 0`, and `W l`, `l ≥ 1`, is `w` with the heights over the mirror multiplied by `l` on this side
(`(x - T x)/2` is the height vector of `x`). This holds for every `P`. If neither (i) nor (ii) of Theorem E holds, then the path leaves every compact set `K`: the class of `W l` is not in `K` for all large `l`. -/
theorem stretching_path {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T) (hs : T '' range w.1 = range w.1) :
    ∃ s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧
      ∃ (b : ℝ) (a : Fin d → ℝ) (W : Ici (1 : ℝ) → Realization v), a ≠ 0 ∧ (∀ x, b + ∑ k, a k * x k = 0 → T x = x) ∧
        (∀ l i, (W l).1 i = if 0 ≤ b + ∑ k, a k * w.1 i k then w.1 i else w.1 i + (((l : ℝ) - 1) / 2) • (w.1 i - T (w.1 i))) ∧
        W ⟨1, le_refl (1 : ℝ)⟩ = w ∧ Continuous W ∧ Continuous (fun l => cls (W l)) ∧
        ((∃ A, Challenge.IsFacet v A ∧ Challenge.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = univ) ∨ (∃ a, s a ≠ a ∧ ∀ Z, Challenge.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∨
          ∀ K : Set (ShapeSpace v), IsCompact K → ∃ L : ℝ, ∀ l : Ici (1 : ℝ), L ≤ l → cls (W l) ∉ K) := by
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
  obtain ⟨s, n, M, s1, s2, s3⟩ := stretching_mirror (v := v) hv w hR fun i => by
    have : T (w.1 i) ∈ range w.1 := by rw [← hs]; exact ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := this; exact ⟨j, hj.symm⟩
  let up : Ici (1 : ℝ) → Ioi (0 : ℝ) := fun l => ⟨l, lt_of_lt_of_le one_pos (mem_Ici.1 l.2)⟩
  have cup : Continuous up := Continuous.subtype_mk continuous_subtype_val _
  let W : Ici (1 : ℝ) → Realization v := fun l => PT4.MirC.moved w M (up l)
  have cW : Continuous W := (PT4.MirC.moved_cont w M).comp cup
  refine ⟨s, fun i => (s2 i).symm, s1, b, a, W, a0, T3, fun l i => ?_, PT4.MirC.moved_one w M, cW, continuous_quot_mk.comp cW, ?_⟩
  · show w.1 i + (PT4.MirC.ht l (f (1, w.1 i)) - f (1, w.1 i)) • n = _
    rw [← s2 i, M.map i, ← f1]
    unfold PT4.MirC.ht
    split_ifs with h
    · rw [sub_self, zero_smul, add_zero]
    · module
  rcases s3 with (h | h) | ⟨R, R0, R1⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  refine Or.inr (Or.inr fun K hK => ?_)
  rcases R1 with R1 | R1
  · obtain ⟨C, hC⟩ := hK.bddAbove_image R0.continuousOn
    obtain ⟨L, hL⟩ := R1 C
    exact ⟨L, fun l hl k => absurd (hC ⟨_, k, rfl⟩) (not_le.2 (hL (up l) hl))⟩
  · -- the class for `1/l` is the image under `s` of the class for `l`
    let σ : Aut v := ⟨s, s1⟩
    let ren : ShapeSpace v → ShapeSpace v := Quot.map (rename σ) fun _ _ h => rename_cls σ h
    have cren : Continuous ren := continuous_quot_lift _ (continuous_quot_mk.comp (rename_continuous σ))
    obtain ⟨C, hC⟩ := (hK.image cren).bddAbove_image R0.continuousOn
    refine ⟨C + 1, fun l hl k => ?_⟩
    have l0 : (0 : ℝ) < l := (up l).2
    let l' : Ioi (0 : ℝ) := ⟨(l : ℝ)⁻¹, inv_pos.2 l0⟩
    have e : cls (PT4.MirC.moved w M l') = ren (cls (W l)) := by
      obtain ⟨g, hg⟩ := stretch_inverse w M (up l) l' (mul_inv_cancel₀ l0.ne')
      have ss : ∀ i, s (s i) = i := fun i => M.invol w.2.1 i
      refine Quot.sound (r := fun w w' : Realization v => IsProjIso w.1 w'.1 (Equiv.refl V)) ⟨g, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
      rw [one_smul]
      refine (hg i).trans (Prod.ext rfl ?_)
      show (PT4.MirC.moved w M _).1 (s i) = (rename σ _).1 i
      rw [rename_apply]
      exact congrArg _ ((Equiv.eq_symm_apply s).2 (ss i))
    have v1 : R (cls (PT4.MirC.moved w M l')) = 1 / (l : ℝ)⁻¹ := R1 l'
    have v2 : R (cls (PT4.MirC.moved w M l')) ≤ C := by rw [e]; exact hC ⟨_, ⟨_, k, rfl⟩, rfl⟩
    rw [v1, one_div, inv_inv] at v2
    linarith

end NamelessShapes.Remarks

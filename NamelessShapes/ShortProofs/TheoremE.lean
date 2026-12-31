/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.NamelessIntro

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Theorem E of "Projective realization spaces of unlabeled polytopes and equivariant universality": reflections of a polytope with a compact component

=== HAND PROOF
Printed: Theorem E. Let T be an affine reflection that takes the set of the vertices of a realization w of the d-polytope P onto itself, and let s in Aut(P) be the automorphism with T(w_a) = w_(s(a)). If the connected component of [w] in the shape space is compact, then (i) P has a facet A with s(A) ≠ A such that each vertex is in A or in s(A), or (ii) P has a vertex a with s(a) ≠ a such that each facet contains a or s(a).

1. Setup. Choose affine coordinates with T(x, t) = (x, -t). Let V⁺, V⁻ and V⁰ be the sets of the vertices with positive, negative and zero height t. By the symmetry and the dimension V⁺ and V⁻ are not empty. So no facet has all its vertices at height zero.

2. The facets. If the form of a facet does not depend on t, the facet is called crossing. The other facets come in pairs A, s(A) with the forms α(x) - β t and α(x) + β t, where β > 0. They are called plus and minus facets. A plus facet has no vertex in V⁻, and a minus facet has no vertex in V⁺, because α(x) ≥ β|t| on the polytope and α(x) = β t on A. There is such a pair: a facet that contains a vertex a of V⁺ and not s(a) is a plus facet.

3. Stretching on one side. For λ > 0 multiply the negative heights by λ. Call the new points w^λ. The form of a crossing facet or a plus facet is kept, and the form α + β t of a minus facet becomes α + β t / λ. These forms are not negative at the new points, and they have the same zeros as before. So w^λ is a realization of P with the same names, and w^λ is a path that starts in w for λ = 1.

4. Cycle ratios. Take a closed walk between vertices and facets in which each vertex is not on its two neighbours. For a realization take the values of the facet forms at the vertices of the steps, and divide the product of the odd values by the product of the even values. The factors of the forms and of the vertices cancel. So this ratio is a positive function on the shape space. It is continuous: near a realization the form of a facet is given by a determinant, namely it is zero at d affinely independent vertices of the facet and is not zero at a vertex outside. On the compact component of [w] the ratio has a positive lower bound and a finite upper bound. So it is bounded along the path w^λ, for all λ.

5. V⁺ is on each plus facet. Let A be a plus facet and suppose that u in V⁺ is not on A. Take the walk u, A, s(u), s(A). Its ratio at w^λ is (α(u) - β t_u)² / ((α(u) + λ β t_u)(α(u) + β t_u / λ)). It tends to 0 for λ → ∞. This contradicts part 4.

6. Two vertices in V⁺. Let a and b be two vertices in V⁺. Some facet C contains b and not a. By part 5 it is not a plus facet, and it is not a minus facet, because b is in V⁺. So it is crossing, and it does not contain s(a). Let A be a plus facet and suppose that c in V⁰ is not on A. Then c is not on s(A). Take the walk c, s(A), a, C, s(a), A. Since α(a) = β t_a, its ratio at w^λ is λ. This is not bounded, which contradicts part 4. So A contains V⁺ and V⁰, and s(A) contains V⁻ and V⁰. This is (i).

7. One vertex in V⁺. Then only a and s(a) are not at height zero. By part 1 each facet contains a or s(a). This is (ii).

=== STATEMENTS
* thm_E_short : the printed Theorem E. It says also that s exists, that it is unique, and that it is an automorphism. `connectedComponent (cl w)` is the component of [w] in the shape space with names. The `example` compares the statement with that of the library theorem `PL.N1.thm_E`: they are the same.
* local_form : the determinant in part 4. ratio_pos : the ratio is a positive continuous function on the shape space, with the value in part 4. bounds : the bounds along the path.
* plus_contains : part 5. plus_mirror : part 6. no_flat, ends : parts 1 and 7 and the two cases.
Differences between the proof above and the printed text: (1) the printed text gets a pair of plus and minus facets from "the polytope is bounded"; Lean and the proof above separate a vertex a from s(a) by a facet. (2) The paper stretches by each λ > 0, and so does Lean.
The library supplies the coordinates of an affine reflection and the realizations w^λ.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): `thm_E_short` SAME.
-/

open Module Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.GConv (Fac)
open PT4.MirC
open PT4.Grp (combAut)
open PL.N1

namespace Short4.E

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

/-- Near a realization `w₀` the form of a facet is given by a determinant: it is zero at `d` independent vertices of the facet, and not zero at a vertex `o` outside. -/
theorem local_form (w₀ : Real v) (Z : Fac v) {o : V} (ho : o ∉ Z.1) :
    ∃ G : Real v → Dual ℝ (Eh d), (∀ u, Continuous fun w : Real v => G w (1, w.1 u)) ∧ G w₀ (1, w₀.1 o) ≠ 0 ∧ ∀ w : Real v, G w (1, w.1 o) ≠ 0 → ∀ u, G w (1, w.1 u) = 0 ↔ u ∈ Z.1 := by
  have fc : ∀ w : Real v, ∃ g : Dual ℝ (Eh d), ∀ i, i ∈ Z.1 ↔ g (1, w.1 i) = 0 := fun w => by
    obtain ⟨g, -, g2⟩ := (PT4Fin.face_iff _ _).1 ((PT4.GConv.fac_real w _).2 Z.2).1
    exact ⟨g, fun i => by rw [g2]; rfl⟩
  have r0 : finrank ℝ (Submodule.span ℝ (hom w₀.1 '' Z.1)) = d := PT4.GConv.rk_fac w₀.2.1 ⟨Z.1, (PT4.GConv.fac_real w₀ Z.1).2 Z.2⟩
  obtain ⟨f, f1, -, f3⟩ : ∃ f : Fin d → Eh d, (∀ i, f i ∈ hom w₀.1 '' Z.1) ∧ Submodule.span ℝ (Set.range f) = Submodule.span ℝ (hom w₀.1 '' Z.1) ∧ LinearIndependent ℝ f := by
    have := Submodule.exists_fun_fin_finrank_span_eq ℝ (hom w₀.1 '' Z.1)
    rwa [r0] at this
  choose j j1 j2 using f1
  have fr : finrank ℝ (Eh d) = d + 1 := by simp [add_comm]
  let b : Basis (Fin (d + 1)) ℝ (Eh d) := finBasisOfFinrankEq ℝ _ fr
  let m : Real v → Eh d → Fin (d + 1) → Eh d := fun w y => Fin.snoc (α := fun _ => Eh d) (fun k => hom w.1 (j k)) y
  let G : Real v → Dual ℝ (Eh d) := fun w => b.det.toMultilinearMap.toLinearMap (m w 0) (Fin.last d)
  have Gv : ∀ w y, G w y = b.det (m w y) := fun w y => by
    show b.det (Function.update (m w 0) (Fin.last d) y) = _
    simp only [m, Fin.update_snoc_last]
  have G0 : ∀ w k, G w (1, w.1 (j k)) = 0 := fun w k => by
    rw [Gv]
    exact b.det.map_eq_zero_of_eq _ (i := k.castSucc) (j := Fin.last d) (by simp [m]) (Fin.castSucc_lt_last k).ne
  refine ⟨G, fun u => ?_, ?_, fun w hw u => ?_⟩
  · simp only [Gv, Basis.det_apply]
    refine Continuous.matrix_det (continuous_pi fun a => continuous_pi fun c => ?_)
    show Continuous fun w : Real v => b.coord a (m w (1, w.1 u) c)
    refine (LinearMap.continuous_of_finiteDimensional (b.coord a)).comp ?_
    have hc : ∀ i : V, Continuous fun w : Real v => ((1, w.1 i) : Eh d) := fun i => continuous_const.prodMk ((continuous_apply i).comp continuous_subtype_val)
    refine Fin.lastCases ?_ (fun k => ?_) c
    · simpa [m] using hc u
    · simpa [m] using hc (j k)
  · obtain ⟨g, hg⟩ := fc w₀
    rw [Gv]
    have li : LinearIndependent ℝ (m w₀ (1, w₀.1 o)) := by
      refine linearIndependent_finSnoc.2 ⟨by rwa [show (fun k => hom w₀.1 (j k)) = f from funext j2], fun q => ho ((hg o).2 ?_)⟩
      have : Submodule.span ℝ (Set.range fun k => hom w₀.1 (j k)) ≤ LinearMap.ker g := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (hg _).1 (j1 k)
      exact this q
    exact ((Basis.is_basis_iff_det b).1 ⟨li, li.span_eq_top_of_card_eq_finrank' (by rw [fr, Fintype.card_fin])⟩).ne_zero
  · obtain ⟨g, hg⟩ := fc w
    have hw' := hw
    rw [Gv] at hw'
    have li : LinearIndependent ℝ fun k => hom w.1 (j k) := (linearIndependent_finSnoc.1 ((Basis.is_basis_iff_det b).2 (IsUnit.mk0 _ hw')).1).1
    have van : ∀ q : Dual ℝ (Eh d), (∀ k, q (1, w.1 (j k)) = 0) → ∀ y ∈ Submodule.span ℝ (Set.range fun k => hom w.1 (j k)), q y = 0 := fun q hq y hy => by
      have : Submodule.span ℝ (Set.range fun k => hom w.1 (j k)) ≤ LinearMap.ker q := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hq k
      exact this hy
    obtain ⟨c, hc⟩ := PT4Fin.form_unique _ (by rw [finrank_span_eq_card li, Fintype.card_fin]) g (G w) (ne_zero_of fun q => ho ((hg o).2 q)) (van g fun k => (hg _).1 (j1 k)) (van _ (G0 w))
    have c0 : c ≠ 0 := fun q => hw (by rw [hc, q, zero_smul]; rfl)
    rw [hg, hc]
    show c * g _ = 0 ↔ _
    exact ⟨fun q => (mul_eq_zero.1 q).resolve_left c0, fun q => by rw [q, mul_zero]⟩

/-- A cycle ratio is a continuous positive function on `M(P)`: the forms are determined up to positive factors, the factors of the vertices and of the facets cancel, and near each realization the forms are determinants. -/
theorem ratio_pos (_ : IsPolytope v) {ι : Type} [Fintype ι] (x : ι → V) (A : ι → Fac v) (p : ι ≃ ι) (h1 : ∀ i, x i ∉ (A i).1) (h2 : ∀ i, x i ∉ (A (p i)).1) :
    ∃ R : Cls v → ℝ, Continuous R ∧ (∀ c, 0 < R c) ∧ ∀ (w : Real v) (a : ι → Dual ℝ (Eh d)), (∀ i, a i ≠ 0) → (∀ i, ∀ j ∈ (A i).1, a i (1, w.1 j) = 0) →
      R (cl w) = ∏ i, a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i)) := by
  have fc : ∀ (w : Real v) i, ∃ g : Dual ℝ (Eh d), (∀ j, 0 ≤ g (1, w.1 j)) ∧ ∀ j, j ∈ (A i).1 ↔ g (1, w.1 j) = 0 := fun w i => by
    obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ _).1 ((PT4.GConv.fac_real w _).2 (A i).2).1
    exact ⟨g, g1, fun i => by rw [g2]; rfl⟩
  choose F F1 F2 using fc
  have pos : ∀ w i j, j ∉ (A i).1 → 0 < F w i (1, w.1 j) := fun w i j hj => lt_of_le_of_ne (F1 w i j) fun q => hj ((F2 w i j).2 q.symm)
  let r : Real v → ℝ := fun w => ∏ i, F w i (1, w.1 (x i)) / F w (p i) (1, w.1 (x i))
  -- the factors of the facets cancel
  have key : ∀ (w : Real v) (a : ι → Dual ℝ (Eh d)), (∀ i, a i ≠ 0) → (∀ i, ∀ j ∈ (A i).1, a i (1, w.1 j) = 0) →
      r w = ∏ i, a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i)) := fun w a a1 a0 => by
    choose c hc using fun i => form_prop w (A i) (a1 i) (a0 i) (fun j hj => (F2 w i j).1 hj)
    have c0 : ∀ i, c i ≠ 0 := fun i q => by
      have := pos w i _ (h1 i)
      rw [hc, q, zero_smul] at this
      exact lt_irrefl _ this
    have e : ∀ i, F w i (1, w.1 (x i)) / F w (p i) (1, w.1 (x i)) = c i / c (p i) * (a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i))) := fun i => by
      rw [hc i, hc (p i), div_mul_div_comm]; rfl
    show ∏ i, _ / _ = _
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp p c,
      div_self (Finset.prod_ne_zero_iff.2 fun i _ => c0 i), one_mul]
  -- the factors of the vertices cancel
  have inv : ∀ w w' : Real v, IsProjIso w.1 w'.1 (Equiv.refl V) → r w = r w' := fun w w' ⟨g, k, hg⟩ => by
    have val : ∀ i j, (F w' i).comp g.toLinearMap (1, w.1 j) = k j * F w' i (1, w'.1 j) := fun i j => by
      show F w' i (g (1, w.1 j)) = _
      rw [(hg j).2, map_smul]; rfl
    rw [key w (fun i => (F w' i).comp g.toLinearMap) (fun i q => ?_) (fun i j hj => by rw [val, (F2 w' i j).1 hj, mul_zero])]
    · exact Finset.prod_congr rfl fun i _ => by rw [val, val, mul_div_mul_left _ _ (hg _).1.ne']
    · have := val i (x i)
      rw [q] at this
      exact mul_ne_zero (hg _).1.ne' (pos w' i _ (h1 i)).ne' this.symm
  -- continuity at each realization
  have rc : Continuous r := continuous_iff_continuousAt.2 fun w₀ => by
    choose G G1 G2 G3 using fun i => local_form w₀ (A i) (h1 i)
    have ev : ∀ᶠ w in nhds w₀, ∀ i, G i w (1, w.1 (x i)) ≠ 0 :=
      Filter.eventually_all.2 fun i => (G1 i (x i)).continuousAt.eventually_ne (G2 i)
    have q : ContinuousAt (fun w : Real v => ∏ i, G i w (1, w.1 (x i)) / G (p i) w (1, w.1 (x i))) w₀ :=
      tendsto_finsetProd _ fun i _ => (G1 i (x i)).continuousAt.div (G1 (p i) (x i)).continuousAt fun e => h2 i ((G3 (p i) w₀ (G2 _) _).1 e)
    refine q.congr (ev.mono fun w hw => ?_)
    exact (key w (fun i => G i w) (fun i => ne_zero_of (hw i)) fun i j hj => (G3 i w (hw i) j).2 hj).symm
  refine ⟨Quotient.lift r inv, rc.quotient_lift inv, fun c => ?_, fun w a a1 a0 => key w a a1 a0⟩
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
  exact Finset.prod_pos fun i _ => div_pos (pos _ _ _ (h1 i)) (pos _ _ _ (h2 i))

section
variable (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n)
include M

/-- the class of w^l, for l ≥ 1, is in the component of [w] -/
theorem path_mem (l : Set.Ioi (0:ℝ)) : cl (moved w M l) ∈ connectedComponent (cl w) := by
  have hc : Continuous fun l => cl (moved w M l) := continuous_quot_mk.comp (moved_cont w M)
  have : PreconnectedSpace (Set.Ioi (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  refine (isPreconnected_range hc).subset_connectedComponent ⟨⟨1, Set.mem_Ioi.2 one_pos⟩, ?_⟩ ⟨l, rfl⟩
  show cl (moved w M _) = _; rw [moved_one]

/-- on a compact component a cycle ratio stays bounded and away from 0 along the path -/
theorem bounds (hK : IsCompact (connectedComponent (cl w))) {R : Cls v → ℝ} (hR : Continuous R) (h0 : ∀ c, 0 < R c) :
    ∃ m B : ℝ, 0 < m ∧ ∀ l : Set.Ioi (0:ℝ), m ≤ R (cl (moved w M l)) ∧ R (cl (moved w M l)) ≤ B := by
  obtain ⟨c, -, hc⟩ := hK.exists_isMinOn ⟨_, mem_connectedComponent⟩ hR.continuousOn
  obtain ⟨c', -, hc'⟩ := hK.exists_isMaxOn ⟨_, mem_connectedComponent⟩ hR.continuousOn
  exact ⟨R c, R c', h0 c, fun l => ⟨hc (path_mem w M l), hc' (path_mem w M l)⟩⟩

/-- the values at the moved vertices of the form g (slope -β < 0) of a plus facet and of the form of its mirror image; α = g + β t -/
theorem plus_vals {g : Dual ℝ (Eh d)} (g1 : ∀ i, 0 ≤ g (1, w.1 i)) (c0 : g (0, n) < 0) (l : Set.Ioi (0:ℝ)) :
    (∀ i, 0 ≤ h (1, w.1 i) → tr h n 1 l g (1, (moved w M l).1 i) = g (1, w.1 i)) ∧
    (∀ i, 0 < h (1, w.1 i) → tr h n 1 l g (1, (moved w M l).1 (s i)) = (g (1, w.1 i) - g (0, n) * h (1, w.1 i)) + l * (-g (0, n) * h (1, w.1 i))) ∧
    (∀ i, 0 ≤ h (1, w.1 i) → tr h n 1 l (mir h n g) (1, (moved w M l).1 i) = (g (1, w.1 i) - g (0, n) * h (1, w.1 i)) + (-g (0, n) * h (1, w.1 i)) / l) ∧
    (∀ i, 0 < h (1, w.1 i) → tr h n 1 l (mir h n g) (1, (moved w M l).1 (s i)) = g (1, w.1 i)) := by
  have l0 : (0:ℝ) < l := l.2
  have m1 : ∀ i, 0 ≤ mir h n g (1, w.1 i) := fun i => by rw [mir_val M]; exact g1 _
  have fg := fun i => (moved_form w M l g1 i).2
  have fm := fun i => (moved_form w M l m1 i).2
  have cg : cf 1 l (g (0, n)) = g (0, n) := ite_eq_right (not_le.2 c0)
  have cm : cf 1 l (mir h n g (0, n)) = -g (0, n) / l := by rw [mir_slope M]; unfold cf; rw [ite_eq_left (by linarith), mul_one]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [fg, cg, ht_pos hi]; ring
  · rw [fg, cg, M.ht, M.val, ht_neg hi]; ring
  · rw [fm, cm, mir_val M, mir_slope M, ht_pos hi, M.val]; field_simp; ring
  · rw [fm, cm, M.ht, mir_val M, mir_slope M, M.invol w.2.1, ht_neg hi]; field_simp; ring

/-- the facet and its mirror image as names -/
theorem facs {A : Set V} (hA : PT4Fin.IsFacet w.1 A) : PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s ⁻¹' A) :=
  ⟨(PT4.GConv.fac_real w A).1 hA, (PT4.GConv.fac_real w _).1 (M.facet w.2.1 hA)⟩

/-- THE FOUR-CYCLE: every plus facet contains V⁺ -/
theorem plus_contains (hv : IsPolytope v) (hK : IsCompact (connectedComponent (cl w))) {A : Set V} (hA : PT4Fin.IsFacet w.1 A) {g : Dual ℝ (Eh d)} (g1 : ∀ i, 0 ≤ g (1, w.1 i))
    (g2 : A = {i | g (1, w.1 i) = 0}) (c0 : g (0, n) < 0) {u : V} (hu : 0 < h (1, w.1 u)) : u ∈ A := by
  by_contra huA
  have mem : ∀ i, i ∈ A ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
  have gu : 0 < g (1, w.1 u) := lt_of_le_of_ne (g1 u) fun q => huA ((mem u).2 q.symm)
  have hb : 0 < -g (0, n) * h (1, w.1 u) := mul_pos (by linarith) hu
  have hs : s u ∉ A := fun q => by have := (mem _).1 q; rw [M.val] at this; nlinarith
  obtain ⟨a1, a2⟩ := facs w M hA
  obtain ⟨R, hR, h0, val⟩ := ratio_pos hv ![u, s u] ![(⟨A, a1⟩ : Fac v), ⟨s ⁻¹' A, a2⟩] (Equiv.swap 0 1)
    (by intro i; fin_cases i; exacts [huA, (by show s (s u) ∉ A; rwa [M.invol w.2.1])]) (by intro i; fin_cases i; exacts [hs, hs])
  obtain ⟨m, B, m0, hm⟩ := bounds w M hK hR h0
  have m1 : ∀ i, 0 ≤ mir h n g (1, w.1 i) := fun i => by rw [mir_val M]; exact g1 _
  -- α(u) and β t_u
  obtain ⟨a, ha⟩ : ∃ a, a = g (1, w.1 u) - g (0, n) * h (1, w.1 u) := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = -g (0, n) * h (1, w.1 u) := ⟨_, rfl⟩
  have b0 : 0 < b := hb' ▸ hb
  have ab : g (1, w.1 u) = a - b := by rw [ha, hb']; ring
  have a0 : 0 < a := by linarith
  have key : ∀ l : Set.Ioi (0:ℝ), R (cl (moved w M l)) = (a - b) ^ 2 / ((a + l * b) * (a + b / l)) := fun l => by
    have l0 : (0:ℝ) < l := l.2
    obtain ⟨p1, p2, p3, p4⟩ := plus_vals w M g1 c0 l
    have e1 := p1 u hu.le; have e2 := p2 u hu; have e3 := p3 u hu.le; have e4 := p4 u hu
    rw [ab] at e1 e4; rw [← ha, ← hb'] at e2 e3
    rw [val (moved w M l) ![tr h n 1 l g, tr h n 1 l (mir h n g)] ?_ ?_]
    · simp only [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2, e3, e4, div_mul_div_comm, ← sq, mul_comm (a + b / l)]
    · intro i; fin_cases i
      · exact ne_zero_of (x := (1, (moved w M l).1 u)) (by show tr h n 1 l g _ ≠ 0; rw [e1]; linarith)
      · exact ne_zero_of (x := (1, (moved w M l).1 (s u))) (by show tr h n 1 l (mir h n g) _ ≠ 0; rw [e4]; linarith)
    · intro i; fin_cases i
      · intro j hj; exact (moved_form w M l g1 j).1.1 ((mem j).1 hj)
      · intro j hj; exact (moved_form w M l m1 j).1.1 (by rw [mir_val M]; exact (mem _).1 hj)
  -- the ratio tends to 0
  have hl : (0:ℝ) < ((a - b) ^ 2 + 1) / (m * a * b) := by positivity
  have h3 := (hm ⟨_, hl⟩).1
  rw [key] at h3
  set l := ((a - b) ^ 2 + 1) / (m * a * b)
  have h4 : 0 < (a + l * b) * (a + b / l) := by positivity
  rw [le_div_iff₀ h4] at h3
  have h5 : l * (m * a * b) = (a - b) ^ 2 + 1 := div_mul_cancel₀ _ (by positivity)
  have h6 : l * a * b ≤ (a + l * b) * (a + b / l) := by
    have : (a + l * b) * (a + b / l) = l * a * b + (a * a + a * (b / l) + l * b * (b / l)) := by ring
    rw [this]; have : 0 ≤ a * a + a * (b / l) + l * b * (b / l) := by positivity
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h6 m0.le]

/-- THE SIX-CYCLE: if V⁺ has two vertices, every plus facet contains V⁰ -/
theorem plus_mirror (hv : IsPolytope v) (hK : IsCompact (connectedComponent (cl w))) {A : Set V} (hA : PT4Fin.IsFacet w.1 A) {g : Dual ℝ (Eh d)} (g1 : ∀ i, 0 ≤ g (1, w.1 i))
    (g2 : A = {i | g (1, w.1 i) = 0}) (c0 : g (0, n) < 0) {a b : V} (hab : a ≠ b) (ha : 0 < h (1, w.1 a)) (hb : 0 < h (1, w.1 b)) {c : V} (hc : h (1, w.1 c) = 0) : c ∈ A := by
  by_contra hcA
  have mem : ∀ i, i ∈ A ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
  have aA := plus_contains w M hv hK hA g1 g2 c0 ha
  have ga := (mem a).1 aA
  have gc : 0 < g (1, w.1 c) := lt_of_le_of_ne (g1 c) fun q => hcA ((mem c).2 q.symm)
  -- a facet C through b that misses a; it is crossing
  obtain ⟨C, hC, bC, aC⟩ := facet_sep w hab
  obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ C).1 hC.1
  have memC : ∀ i, i ∈ C ↔ f (1, w.1 i) = 0 := fun i => by rw [f2]; rfl
  have s0 : f (0, n) = 0 := by
    by_contra q
    exact aC (plus_contains w M hv hK hC f1 f2 (lt_of_le_of_ne (slope_le M f1 hb ((memC b).1 bC)) q) ha)
  have fa : 0 < f (1, w.1 a) := lt_of_le_of_ne (f1 a) fun q => aC ((memC a).2 q.symm)
  have fsa : f (1, w.1 (s a)) = f (1, w.1 a) := by rw [M.val, s0]; ring
  have hsC : s a ∉ C := fun q => by have := (memC _).1 q; rw [fsa] at this; exact fa.ne' this
  have hbt : 0 < -g (0, n) * h (1, w.1 a) := mul_pos (by linarith) ha
  have hsA : s a ∉ A := fun q => by have := (mem _).1 q; rw [M.val, ga] at this; nlinarith
  have hcs : s c ∉ A := fun q => hcA ((mem c).2 (by have := (mem _).1 q; rw [M.val, hc] at this; linarith))
  obtain ⟨a1, a2⟩ := facs w M hA
  obtain ⟨R, hR, h0, val⟩ := ratio_pos hv ![c, a, s a] ![(⟨s ⁻¹' A, a2⟩ : Fac v), ⟨C, (PT4.GConv.fac_real w C).1 hC⟩, ⟨A, a1⟩] (finRotate 3).symm
    (by intro i; fin_cases i; exacts [hcs, aC, hsA]) (by intro i; fin_cases i; exacts [hcA, hsA, hsC])
  obtain ⟨m, B, m0, hm⟩ := bounds w M hK hR h0
  have m1 : ∀ i, 0 ≤ mir h n g (1, w.1 i) := fun i => by rw [mir_val M]; exact g1 _
  have key : ∀ l : Set.Ioi (0:ℝ), R (cl (moved w M l)) = l := fun l => by
    have l0 : (0:ℝ) < l := l.2
    obtain ⟨p1, p2, p3, p4⟩ := plus_vals w M g1 c0 l
    have e1 := p1 c hc.ge; have e2 := p2 a ha; have e3 := p3 a ha.le; have e4 := p3 c hc.ge
    have ff := fun i => (moved_form w M l f1 i).2
    have c1 : cf 1 l (f (0, n)) = 0 := by rw [s0]; simp [cf]
    have e5 : tr h n 1 l f (1, (moved w M l).1 a) = f (1, w.1 a) := by rw [ff, c1, s0]; ring
    have e6 : tr h n 1 l f (1, (moved w M l).1 (s a)) = f (1, w.1 a) := by rw [ff, c1, s0, fsa]; ring
    rw [ga] at e2 e3; rw [hc] at e4
    obtain ⟨t, ht⟩ : ∃ t, t = -g (0, n) * h (1, w.1 a) := ⟨_, rfl⟩
    have t0 : 0 < t := ht ▸ hbt
    have e2' : tr h n 1 l g (1, (moved w M l).1 (s a)) = t * (1 + l) := by rw [e2, ht]; ring
    have e3' : tr h n 1 l (mir h n g) (1, (moved w M l).1 a) = t * (1 + 1 / l) := by rw [e3, ht]; ring
    have e4' : tr h n 1 l (mir h n g) (1, (moved w M l).1 c) = g (1, w.1 c) := by rw [e4]; ring
    have r0 : (finRotate 3).symm 0 = 2 := by decide
    have r1 : (finRotate 3).symm 1 = 0 := by decide
    have r2 : (finRotate 3).symm 2 = 1 := by decide
    rw [val (moved w M l) ![tr h n 1 l (mir h n g), tr h n 1 l f, tr h n 1 l g] ?_ ?_]
    · rw [Fin.prod_univ_three, r0, r1, r2]
      show tr h n 1 l (mir h n g) (1, (moved w M l).1 c) / tr h n 1 l g (1, (moved w M l).1 c) * (tr h n 1 l f (1, (moved w M l).1 a) / tr h n 1 l (mir h n g) (1, (moved w M l).1 a)) *
        (tr h n 1 l g (1, (moved w M l).1 (s a)) / tr h n 1 l f (1, (moved w M l).1 (s a))) = _
      rw [e4', e1 , e5, e6, e2', e3']
      have : (1 + (l:ℝ)) ≠ 0 := by positivity
      have := gc.ne'; have := fa.ne'; have := t0.ne'
      field_simp
      ring
    · intro i; fin_cases i
      · exact ne_zero_of (x := (1, (moved w M l).1 c)) (by show tr h n 1 l (mir h n g) _ ≠ 0; rw [e4']; exact gc.ne')
      · exact ne_zero_of (x := (1, (moved w M l).1 a)) (by show tr h n 1 l f _ ≠ 0; rw [e5]; exact fa.ne')
      · exact ne_zero_of (x := (1, (moved w M l).1 c)) (by show tr h n 1 l g _ ≠ 0; rw [e1]; exact gc.ne')
    · intro i; fin_cases i
      · intro j hj; exact (moved_form w M l m1 j).1.1 (by rw [mir_val M]; exact (mem _).1 hj)
      · intro j hj; exact (moved_form w M l f1 j).1.1 ((memC j).1 hj)
      · intro j hj; exact (moved_form w M l g1 j).1.1 ((mem j).1 hj)
  have := (hm ⟨|B| + 1, Set.mem_Ioi.2 (by positivity)⟩).2
  rw [key] at this
  have := le_abs_self B
  linarith

/-- no facet lies in t = 0 -/
theorem no_flat {Z : Set V} (hZ : PT4Fin.IsFacet w.1 Z) : ∃ i ∈ Z, h (1, w.1 i) ≠ 0 := by
  by_contra q
  push Not at q
  obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ Z).1 hZ.1
  have mem : ∀ i, i ∈ Z ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
  obtain ⟨u, hu⟩ := exists_pos w M
  have gu : 0 < g (1, w.1 u) := lt_of_le_of_ne (g1 u) fun e => hu.ne' (q u ((mem u).2 e.symm))
  obtain ⟨c, hc⟩ := form_prop w (⟨Z, (PT4.GConv.fac_real w Z).1 hZ⟩ : Fac v) (f := g) (g := h) (ne_zero_of gu.ne') (fun i hi => (mem i).1 hi) q
  have e : ∀ i, h (1, w.1 i) = c * g (1, w.1 i) := fun i => (congrArg (fun k : Dual ℝ (Eh d) => k (1, w.1 i)) hc)
  have h1 := e u; have h2 := e (s u)
  rw [M.ht] at h2
  have c0 : 0 < c := by by_contra k; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 k)) gu.le]
  nlinarith [mul_nonneg c0.le (g1 (s u))]

/-- the two ends -/
theorem ends (hv : IsPolytope v) (hK : IsCompact (connectedComponent (cl w))) :
    (∃ A, PT4Fin.IsFacet w.1 A ∧ PT4Fin.IsFacet w.1 (s ⁻¹' A) ∧ s ⁻¹' A ≠ A ∧ A ∪ s ⁻¹' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet w.1 Z → a ∈ Z ∨ s a ∈ Z := by
  obtain ⟨a, ha⟩ := exists_pos w M
  have ne : s a ≠ a := fun q => by have := M.ht a; rw [q] at this; linarith
  by_cases q : ∃ b, a ≠ b ∧ 0 < h (1, w.1 b)
  · -- two vertices in V⁺
    left
    obtain ⟨b, hab, hb⟩ := q
    -- a plus facet
    obtain ⟨A, hA, aA, sA⟩ := facet_sep w ne
    obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ A).1 hA.1
    have mem : ∀ i, i ∈ A ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
    have ga := (mem a).1 aA
    have c0 : g (0, n) < 0 := lt_of_le_of_ne (slope_le M g1 ha ga) fun q => sA ((mem _).2 (by rw [M.val, ga, q]; ring))
    have up : ∀ i, 0 ≤ h (1, w.1 i) → i ∈ A := fun i hi => by
      rcases hi.eq_or_lt with e | e
      · exact plus_mirror w M hv hK hA g1 g2 c0 hab ha hb e.symm
      · exact plus_contains w M hv hK hA g1 g2 c0 e
    refine ⟨A, hA, M.facet w.2.1 hA, fun e => sA ?_, Set.eq_univ_of_forall fun i => ?_⟩
    · have : a ∈ s ⁻¹' A := by rw [e]; exact aA
      exact this
    · rcases le_total 0 (h (1, w.1 i)) with k | k
      · exact .inl (up i k)
      · exact .inr (up _ (by rw [M.ht]; linarith))
  · -- one vertex in V⁺
    right
    push Not at q
    refine ⟨a, ne, fun Z hZ => ?_⟩
    obtain ⟨i, hi, h0⟩ := no_flat w M hZ
    have off : ∀ j, 0 < h (1, w.1 j) → j = a := fun j hj => by by_contra k; exact absurd hj (not_lt.2 (q j (Ne.symm k)))
    rcases lt_or_gt_of_ne h0 with k | k
    · right
      have := off (s i) (by rw [M.ht]; linarith)
      rw [← this, M.invol w.2.1]; exact hi
    · left; rw [← off i k]; exact hi

end

/-- **Theorem E.** -/
theorem thm_E_short (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : PT4.G.Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (IsCompact (connectedComponent (cl w)) →
      (∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ) ∨ ∃ a, s a ≠ a ∧ ∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) := by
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
  refine ⟨s, ⟨fun a => (sT a).symm, PT4.Cor.aut_of_proj (PT4.Syd.proj_aff w.2.1 T s fun a => (sT a).symm), fun hK => ?_⟩, fun τ hτ => Equiv.ext fun a => inj ((hτ.1 a).symm.trans (sT a).symm)⟩
  simp only [ff, im]
  exact ends w M hv hK

example : type_of% @PL.N1.thm_E := @thm_E_short

end Short4.E

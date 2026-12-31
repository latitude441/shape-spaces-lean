/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorNoncompact.Main
public import Library.Restrict.Main
public import Library.DimThree.Few
public import Library.DimThree.Count
public import Library.Mirror.FinFold

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

An escaping path for a matrix S and a rank n is a continuous family M_t, 0 <= t <= T, with M_0 = S. For t < T the rank of M_t is at most n and M_t has the zeros and signs of S. At t = T one product of entries along a cycle is 0, and the product of the entries at the shifted places is not 0.
not_compact. Let S be the matrix of the values of the facet forms of a realization w at its vertices, and n = d + 1. By the theorem on slack matrices each M_t, t < T, is the matrix of a realization p(t), which is continuous in t. The quotient of the two cycle products is a continuous function on the space of the classes. It is not bounded for t -> T. So the component of the class of w is not compact.
has_slide. Let the cone have dimension 4, with at least 6 vertices, at least 6 facets and at most 2(f0 + f2) - 4 incidences. A linear motion of the vertices and of the forms that keeps all incidences is a solution of linear equations, one for each incidence. The count of the unknowns gives a solution that is not trivial, and one follows it to the first new incidence.
incs_le. For a 3-polytope each incidence of a vertex and a facet is counted twice by the edges, and Euler's formula bounds the number of the edges by f0 + f2 - 2.

=== STATEMENTS
* not_compact : If the matrix of the values of the facet forms of a realization w of a d-polytope at its vertices has an escaping path of rank d + 1, then the connected component of the class of w is not compact.
* Cfg.has_slide : The cone of a 3-polytope with at least 6 vertices, at least 6 facets and at most 2(f0 + f2) - 4 incidences has a linear motion of vertices and facet forms that keeps the incidences and ends at a new incidence.
* incs_le : A 3-polytope with f0 vertices and f2 facets has at most 2(f0 + f2) - 4 incidences of a vertex and a facet.
-/

/-! # Mirror compact: three

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.M4

export PT4.G (Real)

end PT4.M4

open Module Filter Topology

namespace PT4.M4

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G (Real Cls cl)

open PT4.GConv (Fac Pos IsSlack)

open PT4Fin (Eh hom)

/-- the matrix has a factorization through ℝ^n -/
def Rk {ι κ : Type} (n : ℕ) (M : ι → κ → ℝ) : Prop := ∃ (X : ι → Fin n → ℝ) (Y : κ → Fin n → ℝ), ∀ i k, M i k = X i ⬝ᵥ Y k

theorem Rk.swap {ι κ : Type} {n : ℕ} {M : ι → κ → ℝ} (h : Rk n M) : Rk n fun k i => M i k := by
  obtain ⟨X, Y, h⟩ := h
  exact ⟨Y, X, fun k i => (h i k).trans (dotProduct_comm _ _)⟩

theorem Rk.of_dual {ι κ E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n) (x : ι → E) (y : κ → Dual ℝ E) :
    Rk n fun i k => y k (x i) := by
  subst hn
  let b := finBasis ℝ E
  refine ⟨fun i => b.repr (x i), fun k c => y k (b c), fun i k => ?_⟩
  show y k (x i) = ∑ c, b.repr (x i) c * y k (b c)
  calc y k (x i) = y k (∑ c, b.repr (x i) c • b c) := by rw [b.sum_repr]
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]

/-- the matrix M has the zeros and the signs of S -/
def Same {ι κ : Type} (S M : ι → κ → ℝ) : Prop := ∀ i k, (S i k = 0 → M i k = 0) ∧ (S i k ≠ 0 → 0 < M i k)

/-- an escaping family that begins at S -/
def Esc {ι κ : Type} (n : ℕ) (S : ι → κ → ℝ) : Prop :=
  ∃ (T : ℝ) (M : ℝ → ι → κ → ℝ), 0 < T ∧ (∀ i k, Continuous fun t => M t i k) ∧ (∀ i k, M 0 i k = S i k) ∧ (∀ t, 0 ≤ t → t < T → Rk n (M t) ∧ Same S (M t)) ∧
    ∃ (p : ℕ) (x : Fin p → ι) (A : Fin p → κ) (s : Equiv.Perm (Fin p)), (∀ j, S (x j) (A j) ≠ 0) ∧ (∀ j, S (x j) (A (s j)) ≠ 0) ∧
      ∏ j, M T (x j) (A j) = 0 ∧ ∏ j, M T (x j) (A (s j)) ≠ 0

theorem Esc.swap {ι κ : Type} {n : ℕ} {S : ι → κ → ℝ} (h : Esc n S) : Esc n fun k i => S i k := by
  obtain ⟨T, M, h0, h1, h2, h3, p, x, A, s, h4, h5, h6, h7⟩ := h
  refine ⟨T, fun t k i => M t i k, h0, fun k i => h1 i k, fun k i => h2 i k, fun t a b => ⟨(h3 t a b).1.swap, fun k i => (h3 t a b).2 i k⟩, p, A, x, s.symm, h4, fun j => ?_, h6, ?_⟩
  · have := h5 (s.symm j); rwa [s.apply_symm_apply] at this
  · have e : ∏ j, M T (x j) (A (s j)) = ∏ j, M T (x (s.symm j)) (A j) :=
      Fintype.prod_equiv s _ _ fun j => by rw [s.symm_apply_apply]
    rwa [← e]

section

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

theorem finrank_of_rk {M : V × Fac v → ℝ} {n : ℕ} (h : Rk n fun i Z => M (i, Z)) : finrank ℝ (PT4.GConv.R M) ≤ n := by
  obtain ⟨X, Y, h⟩ := h
  have := Fintype.ofFinite V
  rw [← PT4.GConv.rank_R]
  have e : (Matrix.of fun i Z => M (i, Z)) = (Matrix.of X) * (Matrix.of Y).transpose := by
    ext i Z; exact h i Z
  rw [e]
  exact ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp)))

/-- **An escaping family that begins at a slack matrix of w: the component of the class of w is not compact.** -/
theorem not_compact (hv : IsPolytope v) (w : Real v) {S : V × Fac v → ℝ} (hS : Pos v S) (hw : IsSlack w.1 S) (h : Esc (d + 1) fun i Z => S (i, Z)) :
    ¬ IsCompact (connectedComponent (cl w)) := by
  obtain ⟨T, M, h0, h1, h2, h3, p, x, A, s, h4, h5, h6, h7⟩ := h
  obtain ⟨z, hz⟩ := PT4.GConv.whole hv
  have hnot : ∀ i (Z : Fac v), S (i, Z) ≠ 0 ↔ i ∉ Z.1 := fun i Z => ⟨fun h hi => h (hS.zero i Z hi), fun h => (hS.pos i Z h).ne'⟩
  let N : ℝ → V × Fac v → ℝ := fun t q => M t q.1 q.2
  have hP : ∀ t, 0 ≤ t → t < T → Pos v (N t) := fun t a b =>
    ⟨fun i Z hi => ((h3 t a b).2 i Z).1 (hS.zero i Z hi), fun i Z hi => ((h3 t a b).2 i Z).2 ((hnot i Z).2 hi)⟩
  have hR : ∀ t, 0 ≤ t → t < T → finrank ℝ (PT4.GConv.R (N t)) ≤ d + 1 := fun t a b => finrank_of_rk (h3 t a b).1
  have hq := fun t a b => PT4.GConv.real_of hv hz (hP t a b) (hR t a b)
  let P : Set.Ico 0 T → Real v := fun t => ⟨PT4.GConv.ch z (N t), (hq t t.2.1 t.2.2).1, (hq t t.2.1 t.2.2).2.1⟩
  have hPc : Continuous P := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun k => ?_) _
    have a1 : ∀ Z : Fac v, Continuous fun t : Set.Ico 0 T => N t (i, Z) := fun Z => (h1 i Z).comp continuous_subtype_val
    exact (a1 _).div (by fun_prop) fun t => (PT4.GConv.row_pos (hP t t.2.1 t.2.2) i).ne'
  let o : Set.Ico 0 T := ⟨0, le_rfl, h0⟩
  have hN0 : N 0 = S := funext fun q => h2 q.1 q.2
  have ho : cl (P o) = cl w := by
    refine (PT4.G.cl_eq.2 ?_).symm
    show IsProjIso w.1 (PT4.GConv.ch z (N 0)) (Equiv.refl V)
    exact PT4.GConv.proj_of_slack hv hz (hP 0 le_rfl h0) (hR 0 le_rfl h0) (by rw [hN0]; exact hw)
  obtain ⟨Q, hQ, val⟩ := PT4.MirC.ratio hv x (A ∘ s) s.symm (fun j => (hnot _ _).1 (h5 j)) (fun j => by
    show x j ∉ (A (s (s.symm j))).1; rw [s.apply_symm_apply]; exact (hnot _ _).1 (h4 j))
  have hval : ∀ t : Set.Ico 0 T, Q (cl (P t)) = (∏ j, M t (x j) (A (s j))) / ∏ j, M t (x j) (A j) := fun t => by
    obtain ⟨k, a, hk, ha⟩ := (hq t t.2.1 t.2.2).2.2
    have hP' := hP t t.2.1 t.2.2
    have ha' : ∀ i Z, M t i Z = k i * a Z (1, (P t).1 i) := ha
    have e1 : ∀ (Z : Fac v), (∃ i, i ∉ Z.1) → a Z ≠ 0 := by
      rintro Z ⟨i, hi⟩ h
      have := hP'.pos i Z hi
      have e : N t (i, Z) = 0 := by rw [ha, h]; simp
      rw [e] at this; exact lt_irrefl _ this
    rw [val (P t) (fun j => a (A (s j))) (fun j => e1 _ ⟨x j, (hnot _ _).1 (h5 j)⟩) fun j i hi => ?_]
    · rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [s.apply_symm_apply, ha', ha', mul_div_mul_left _ _ (hk _).ne']
    · have := hP'.zero i _ hi
      exact (mul_eq_zero.1 ((ha' i (A (s j))).symm.trans this)).resolve_left (hk i).ne'
  intro hK
  have : PreconnectedSpace (Set.Ico 0 T) := Subtype.preconnectedSpace isPreconnected_Ico
  have hc : Continuous fun t => cl (P t) := continuous_quot_mk.comp hPc
  have hsub : Set.range (fun t => cl (P t)) ⊆ connectedComponent (cl w) := by
    rw [← ho]; exact (isPreconnected_range hc).subset_connectedComponent ⟨o, rfl⟩
  obtain ⟨C, hC⟩ := (hK.image hQ).bddAbove
  have hC' : ∀ t : Set.Ico 0 T, ∏ j, M t (x j) (A (s j)) ≤ C * ∏ j, M t (x j) (A j) := fun t => by
    have a1 : Q (cl (P t)) ≤ C := hC ⟨_, hsub ⟨t, rfl⟩, rfl⟩
    rw [hval, div_le_iff₀ (Finset.prod_pos fun j _ => ((h3 t t.2.1 t.2.2).2 _ _).2 (h4 j))] at a1
    exact a1
  have c1 : Continuous fun t => ∏ j, M t (x j) (A (s j)) := by fun_prop
  have c2 : Continuous fun t => C * ∏ j, M t (x j) (A j) := by fun_prop
  have hT : T ∈ _root_.closure (Set.Ico 0 T) := by rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩
  have e1 : ∏ j, M T (x j) (A (s j)) ≤ C * ∏ j, M T (x j) (A j) :=
    closure_minimal (s := Set.Ico 0 T) (fun t ht => hC' ⟨t, ht⟩) (isClosed_le c1 c2) hT
  rw [h6, mul_zero] at e1
  have e2 : 0 ≤ ∏ j, M T (x j) (A (s j)) :=
    closure_minimal (s := Set.Ico 0 T) (fun t ht => Finset.prod_nonneg fun j _ => (((h3 t ht.1 ht.2).2 _ _).2 (h5 j)).le) (isClosed_le continuous_const c1) hT
  exact h7 (le_antisymm e1 e2)

end

end PT4.M4

open Module

namespace PT4.M4

/-- a polytope cone in E: the vectors x_i of the vertices and the forms y_k of the facets; the definition is symmetric in both -/
structure Cfg {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] (x : ι → E) (y : κ → Dual ℝ E) : Prop where
  nn : ∀ i k, 0 ≤ y k (x i)
  ne : ∀ k, y k ≠ 0
  ned : ∀ i, x i ≠ 0
  span : Submodule.span ℝ (Set.range x) = ⊤
  spand : Submodule.span ℝ (Set.range y) = ⊤
  gen : ∀ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) → ∃ a : κ → ℝ, (∀ k, 0 ≤ a k) ∧ f = ∑ k, a k • y k
  gend : ∀ z : E, (∀ k, 0 ≤ y k z) → ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ z = ∑ i, a i • x i
  irr : ∀ k l, (∀ i, y k (x i) = 0 → y l (x i) = 0) → k = l
  irrd : ∀ i j, (∀ k, y k (x i) = 0 → y k (x j) = 0) → i = j
  rk : ∀ k, ∀ f : Dual ℝ E, (∀ i, y k (x i) = 0 → f (x i) = 0) → ∃ c : ℝ, f = c • y k
  rkd : ∀ i, ∀ z : E, (∀ k, y k (x i) = 0 → y k z = 0) → ∃ c : ℝ, z = c • x i

/-- the slack matrix -/
def sl {ι κ E : Type} [AddCommGroup E] [Module ℝ E] (x : ι → E) (y : κ → Dual ℝ E) : ι → κ → ℝ := fun i k => y k (x i)

/-- a cycle on which the matrix M has the value 0 on one half and not on the other half -/
def Cyc {ι κ : Type} (S M : ι → κ → ℝ) : Prop :=
  ∃ (p : ℕ) (x : Fin p → ι) (A : Fin p → κ) (s : Equiv.Perm (Fin p)), (∀ j, S (x j) (A j) ≠ 0) ∧ (∀ j, S (x j) (A (s j)) ≠ 0) ∧
    ∏ j, M (x j) (A j) = 0 ∧ ∏ j, M (x j) (A (s j)) ≠ 0

theorem Cyc.swap {ι κ : Type} {S M : ι → κ → ℝ} (h : Cyc S M) : Cyc (fun k i => S i k) fun k i => M i k := by
  obtain ⟨p, x, A, s, h4, h5, h6, h7⟩ := h
  refine ⟨p, A, x, s.symm, h4, fun j => ?_, h6, ?_⟩
  · have := h5 (s.symm j); rwa [s.apply_symm_apply] at this
  · have e : ∏ j, M (x j) (A (s j)) = ∏ j, M (x (s.symm j)) (A j) :=
      Fintype.prod_equiv s _ _ fun j => by rw [s.symm_apply_apply]
    rwa [← e]

section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E]

/-- a linear slide: vertices x_i + t u_i, forms y_k + t g_k, one pattern for 0 ≤ t < T, a cycle ratio goes to 0 at T -/
def Slide (x : ι → E) (y : κ → Dual ℝ E) : Prop :=
  ∃ (T : ℝ) (u : ι → E) (g : κ → Dual ℝ E), 0 < T ∧ (∀ t, 0 ≤ t → t < T → Same (sl x y) (sl (fun i => x i + t • u i) fun k => y k + t • g k)) ∧
    Cyc (sl x y) (sl (fun i => x i + T • u i) fun k => y k + T • g k)

/-- the polar configuration -/
theorem Cfg.swap [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) : Cfg y (fun i => Dual.eval ℝ E (x i)) := by
  have ev : ∀ f : Dual ℝ (Dual ℝ E), ∃ z, f = Dual.eval ℝ E z := fun f => ⟨(evalEquiv ℝ E).symm f, by
    have := (evalEquiv ℝ E).apply_symm_apply f; exact this.symm⟩
  refine ⟨fun k i => C.nn i k, fun i h => C.ned i ((evalEquiv ℝ E).map_eq_zero_iff.1 h), C.ne, C.spand, ?_, ?_, fun f hf => ?_, C.irrd, C.irr, ?_, fun k f hf => C.rk k f hf⟩
  · have : Set.range (fun i => Dual.eval ℝ E (x i)) = (evalEquiv ℝ E).toLinearMap '' Set.range x := by rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, C.span, Submodule.map_top, LinearMap.range_eq_top]
    exact (evalEquiv ℝ E).surjective
  · intro f hf
    obtain ⟨z, rfl⟩ := ev f
    obtain ⟨a, h1, h2⟩ := C.gend z hf
    exact ⟨a, h1, by conv_lhs => rw [h2, map_sum]
                     simp only [map_smul]⟩
  · exact C.gen f hf
  · intro i f hf
    obtain ⟨z, rfl⟩ := ev f
    obtain ⟨c, hc⟩ := C.rkd i z hf
    exact ⟨c, by rw [hc, map_smul]⟩

theorem Slide.swap [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (h : Slide y (fun i => Dual.eval ℝ E (x i))) : Slide x y := by
  obtain ⟨T, u, g, h0, h1, h2⟩ := h
  have e : ∀ t : ℝ, (sl (fun i => x i + t • (evalEquiv ℝ E).symm (g i)) fun k => y k + t • u k) =
      fun i k => sl (fun k => y k + t • u k) (fun i => Dual.eval ℝ E (x i) + t • g i) k i := fun t => by
    funext i k
    have := (evalEquiv ℝ E).apply_symm_apply (g i)
    have e2 : g i = Dual.eval ℝ E ((evalEquiv ℝ E).symm (g i)) := this.symm
    show (y k + t • u k) (x i + t • _) = (Dual.eval ℝ E (x i) + t • g i) (y k + t • u k)
    conv_rhs => rw [e2, ← map_smul, ← map_add]
    rfl
  refine ⟨T, fun i => (evalEquiv ℝ E).symm (g i), u, h0, fun t a b => ?_, ?_⟩
  · rw [e]; exact fun i k => h1 t a b k i
  · rw [e]; exact h2.swap

/-- three facet forms are independent -/
theorem Cfg.indep3 {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (S : Finset κ) (hS : S.card ≤ 3) (m : κ → ℝ) (hm : ∑ k ∈ S, m k • y k = 0) : ∀ k ∈ S, m k = 0 := by
  classical
  refine PT4.Pu3.tri y (fun k => Dual.eval ℝ E (∑ i with y k (x i) = 0, x i)) C.ne (fun k => ?_) S (fun k _ l _ hl => ?_) hS m hm
  · show y k (∑ i with y k (x i) = 0, x i) = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun i hi => (Finset.mem_filter.1 hi).2
  · show 0 < y l (∑ i with y k (x i) = 0, x i)
    rw [map_sum]
    have : ¬ ∀ i, y k (x i) = 0 → y l (x i) = 0 := fun h => hl (C.irr k l h).symm
    push Not at this
    obtain ⟨i, h1, h2⟩ := this
    exact Finset.sum_pos' (fun j _ => C.nn j l) ⟨i, by simpa using h1, lt_of_le_of_ne (C.nn i l) (Ne.symm h2)⟩

theorem Cfg.li {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) {n : ℕ} (hn : n ≤ 3) (f : Fin n → κ) (hf : Function.Injective f) : LinearIndependent ℝ fun a => y (f a) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := C.indep3 (Finset.univ.map ⟨f, hf⟩) (by simpa using hn) (Function.extend f g 0) (by
    rw [Finset.sum_map]; rw [← hg]; exact Finset.sum_congr rfl fun b _ => by simp [hf.extend_apply]) (f a) (by simp)
  rwa [hf.extend_apply] at this

variable [FiniteDimensional ℝ E]

/-- two different vertices are in at most two common facets -/
theorem Cfg.two {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) {i j : ι} (hij : i ≠ j) {k l m : κ} (h1 : k ≠ l) (h2 : k ≠ m) (h3 : l ≠ m)
    (ki : y k (x i) = 0) (kj : y k (x j) = 0) (li : y l (x i) = 0) (lj : y l (x j) = 0) (mi : y m (x i) = 0) (mj : y m (x j) = 0) : False := by
  have a1 := C.li le_rfl ![k, l, m] (by
    intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
  have a2 : LinearIndependent ℝ ![x i, x j] := by
    have := C.swap.li (n := 2) (by omega) ![i, j] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    refine LinearIndependent.of_comp (evalEquiv ℝ E).toLinearMap ?_
    convert this using 1
    funext a; fin_cases a <;> rfl
  have b2 : finrank ℝ (Submodule.span ℝ (Set.range ![x i, x j])) = 2 := (finrank_span_eq_card a2).trans (by simp)
  have b1 : finrank ℝ (Submodule.span ℝ (Set.range fun a => y (![k, l, m] a))) = 3 := (finrank_span_eq_card a1).trans (by simp)
  have hs : Submodule.span ℝ (Set.range fun a => y (![k, l, m] a)) ≤ (Submodule.span ℝ (Set.range ![x i, x j])).dualAnnihilator := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨b, rfl⟩ := hw; fin_cases a <;> fin_cases b <;> assumption
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  have := Submodule.finrank_mono hs
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (Set.range ![x i, x j]))
  omega

/-- a facet has a vertex outside each pair -/
theorem Cfg.third {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (k : κ) (p q : ι) : ∃ r, y k (x r) = 0 ∧ r ≠ p ∧ r ≠ q := by
  classical
  have h1 : finrank ℝ (Submodule.span ℝ (({x p, x q} : Finset E) : Set E)) ≤ 2 := (finrank_span_finset_le_card _).trans Finset.card_le_two
  obtain ⟨f, f1, f2⟩ := PT4Fin.exists_second (Submodule.span ℝ (({x p, x q} : Finset E) : Set E)) (y k) (by omega)
  by_contra hne
  push Not at hne
  obtain ⟨c, hc⟩ := C.rk k f fun i hi => by
    refine f1 _ (Submodule.subset_span ?_)
    by_cases h : i = p
    · simp [h]
    · simp [hne i hi h]
  exact f2 c hc

theorem Cfg.deg {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (i : ι) [DecidablePred fun k => y k (x i) = 0] : 3 ≤ (Finset.univ.filter fun k => y k (x i) = 0).card := by
  classical
  have T := fun p q => C.swap.third (by rw [Subspace.dual_finrank_eq, hd]) i p q
  have hk : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := C.spand
    rw [Set.range_eq_empty, Submodule.span_empty] at this
    have e : finrank ℝ (⊤ : Submodule ℝ (Dual ℝ E)) = 0 := by rw [← this, finrank_bot]
    rw [finrank_top, Subspace.dual_finrank_eq, hd] at e
    omega
  obtain ⟨k0⟩ := hk
  obtain ⟨a, a1, -⟩ := T k0 k0
  obtain ⟨b, b1, b2, -⟩ := T a a
  obtain ⟨c, c1, c2, c3⟩ := T a b
  exact Finset.two_lt_card_iff.2 ⟨a, b, c, by simpa using a1, by simpa using b1, by simpa using c1, b2.symm, c2.symm, c3.symm⟩

/-- **The chain.** o a facet; k0, k1 other facets, i0 not on o and not on k0, i1 not on o and not on k1. Then k0 and k1 are joined by a chain of facets and vertices of o that are not incident. -/
theorem Cfg.chain {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) {o k0 k1 : κ} (h0 : k0 ≠ o) (h1 : k1 ≠ o) {i0 i1 : ι}
    (a0 : y o (x i0) ≠ 0) (b0 : y k0 (x i0) ≠ 0) (a1 : y o (x i1) ≠ 0) (b1 : y k1 (x i1) ≠ 0) :
    ∃ (k2 k3 : κ) (p r q : ι), y o (x p) = 0 ∧ y o (x r) = 0 ∧ y o (x q) = 0 ∧ y k0 (x p) ≠ 0 ∧ y k2 (x p) ≠ 0 ∧ y k2 (x r) ≠ 0 ∧ y k3 (x r) ≠ 0 ∧ y k3 (x q) ≠ 0 ∧ y k1 (x q) ≠ 0 ∧
      k2 ≠ o ∧ k3 ≠ o := by
  have ex : ∀ k, k ≠ o → ∃ p, y o (x p) = 0 ∧ y k (x p) ≠ 0 := fun k hk => by
    by_contra h; push Not at h; exact hk (C.irr o k h).symm
  have ex2 : ∀ i p, y o (x i) ≠ 0 → y o (x p) = 0 → ∃ k, y k (x i) = 0 ∧ y k (x p) ≠ 0 := fun i p h h' => by
    by_contra hh; push Not at hh
    have := C.irrd i p hh
    rw [this] at h; exact h h'
  obtain ⟨p, p1, p2⟩ := ex k0 h0
  obtain ⟨q, q1, q2⟩ := ex k1 h1
  by_cases hp : y k1 (x p) = 0
  swap
  · exact ⟨k0, k0, p, p, p, p1, p1, p1, p2, p2, p2, p2, p2, hp, h0, h0⟩
  by_cases hq : y k0 (x q) = 0
  swap
  · exact ⟨k0, k0, q, q, q, q1, q1, q1, hq, hq, hq, hq, hq, q2, h0, h0⟩
  have hpq : p ≠ q := by rintro rfl; exact q2 hp
  obtain ⟨k2, c1, c2⟩ := ex2 i0 p a0 p1
  obtain ⟨k3, d1, d2⟩ := ex2 i1 q a1 q1
  have k2o : k2 ≠ o := by rintro rfl; exact a0 c1
  have k3o : k3 ≠ o := by rintro rfl; exact a1 d1
  have k20 : k2 ≠ k0 := by rintro rfl; exact b0 c1
  have k31 : k3 ≠ k1 := by rintro rfl; exact b1 d1
  by_cases e2 : y k2 (x q) = 0
  swap
  · exact ⟨k2, k2, p, q, q, p1, q1, q1, p2, c2, e2, e2, e2, q2, k2o, k2o⟩
  by_cases e3 : y k3 (x p) = 0
  swap
  · exact ⟨k3, k3, p, p, q, p1, p1, q1, p2, e3, e3, e3, d2, q2, k3o, k3o⟩
  obtain ⟨r, r1, r2, r3⟩ := C.third hd o p q
  by_cases f2 : y k2 (x r) = 0
  · have g0 : y k0 (x r) ≠ 0 := fun h => C.two hd r3.symm h0 k20.symm k2o.symm hq h q1 r1 e2 f2
    by_cases f1 : y k1 (x r) = 0
    · have g3 : y k3 (x r) ≠ 0 := fun h => C.two hd r2.symm h1 k31.symm k3o.symm hp f1 p1 r1 e3 h
      exact ⟨k3, k3, r, r, q, r1, r1, q1, g0, g3, g3, g3, d2, q2, k3o, k3o⟩
    · exact ⟨k0, k0, r, r, r, r1, r1, r1, g0, g0, g0, g0, g0, f1, h0, h0⟩
  · by_cases f3 : y k3 (x r) = 0
    · have g1 : y k1 (x r) ≠ 0 := fun h => C.two hd r2.symm h1 k31.symm k3o.symm hp h p1 r1 e3 f3
      exact ⟨k2, k2, p, r, r, p1, r1, r1, p2, c2, f2, f2, f2, g1, k2o, k2o⟩
    · exact ⟨k2, k3, p, r, q, p1, r1, q1, p2, c2, f2, f3, d2, q2, k2o, k3o⟩

/-- **The slide with the facet o as axis.** The numbers c_k are values y_k(b_i) at each vertex i that is not on o, and they are not the values y_k(z) of one vector. -/
theorem Cfg.slide {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (o : κ) (c : κ → ℝ) (b : ι → E)
    (h : ∀ i, y o (x i) ≠ 0 → ∀ k, k ≠ o → y k (x i) = 0 → y k (b i) = c k) (hn : ¬ ∃ z, ∀ k, k ≠ o → c k = y k z) : Slide x y := by
  classical
  -- normalized vectors
  let b' : ι → E := fun i => b i - (y o (b i) / y o (x i)) • x i
  have hb1 : ∀ i, y o (x i) ≠ 0 → y o (b' i) = 0 := fun i hi => by
    show y o (b i - _ • x i) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hi, sub_self]
  have hb2 : ∀ i, y o (x i) ≠ 0 → ∀ k, k ≠ o → y k (x i) = 0 → y k (b' i) = c k := fun i hi k hk h0 => by
    show y k (b i - _ • x i) = c k
    rw [map_sub, map_smul, h0, smul_zero, sub_zero, h i hi k hk h0]
  -- the choice of the sign
  have key : ∀ (c : κ → ℝ) (b : ι → E), (∀ i, y o (x i) ≠ 0 → y o (b i) = 0) → (∀ i, y o (x i) ≠ 0 → ∀ k, k ≠ o → y k (x i) = 0 → y k (b i) = c k) →
      (¬ ∃ z, ∀ k, k ≠ o → c k = y k z) → (∃ i k, k ≠ o ∧ y o (x i) * (c k - y k (b i)) < 0) → Slide x y := by
    intro c b hb1 hb2 hn ⟨i', k', hk', hik'⟩
    let D : ι → κ → ℝ := fun i k => if k = o then 0 else y o (x i) * (c k - y k (b i))
    let g : κ → Dual ℝ E := fun k => if k = o then 0 else c k • y o
    let u : ι → E := fun i => -(y o (x i)) • b i
    have val : ∀ (t : ℝ) i k, sl (fun i => x i + t • u i) (fun k => y k + t • g k) i k = y k (x i) + t * D i k := fun t i k => by
      show (y k + t • g k) (x i + t • -(y o (x i)) • b i) = _
      by_cases hi : y o (x i) = 0
      · by_cases hk : k = o
        · simp [g, D, hk, hi]
        · simp [g, D, hk, hi]
      · have e := hb1 i hi
        by_cases hk : k = o
        · subst hk; simp [g, D, e]
        · simp only [g, D, hk, ite_false, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, e]
          ring
    have D0 : ∀ i k, y k (x i) = 0 → D i k = 0 := fun i k h0 => by
      by_cases hk : k = o
      · simp [D, hk]
      · by_cases hi : y o (x i) = 0
        · simp [D, hi]
        · simp [D, hk, hb2 i hi k hk h0]
    let P := (Finset.univ : Finset (ι × κ)).filter fun q => D q.1 q.2 < 0
    have hP : P.Nonempty := ⟨(i', k'), by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, D, hk', ite_false]; exact hik'⟩
    obtain ⟨⟨i0, k0⟩, hq, hmin⟩ := P.exists_min_image (fun q => y q.2 (x q.1) / -D q.1 q.2) hP
    have D1 : D i0 k0 < 0 := (Finset.mem_filter.1 hq).2
    have S1 : y k0 (x i0) ≠ 0 := fun h => by rw [D0 _ _ h] at D1; exact lt_irrefl _ D1
    have S2 : 0 < y k0 (x i0) := lt_of_le_of_ne (C.nn _ _) S1.symm
    have k0o : k0 ≠ o := by rintro rfl; simp [D] at D1
    have i0o : y o (x i0) ≠ 0 := fun h => by simp [D, h] at D1
    set T := y k0 (x i0) / -D i0 k0 with hT
    have T0 : 0 < T := div_pos S2 (by linarith)
    have T1 : ∀ i k, D i k < 0 → T * -D i k ≤ y k (x i) := fun i k h => by
      have := hmin (i, k) (by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
      exact (le_div_iff₀ (by linarith)).1 this
    have nnT : ∀ i k, 0 ≤ y k (x i) + T * D i k := fun i k => by
      by_cases h : D i k < 0
      · linarith [T1 i k h]
      · have := mul_nonneg T0.le (not_lt.1 h); linarith [C.nn i k]
    have zT : y k0 (x i0) + T * D i0 k0 = 0 := by
      have : T * -D i0 k0 = y k0 (x i0) := div_mul_cancel₀ _ (by linarith)
      linarith
    obtain ⟨i1, k1, i1o, k1o, hik1⟩ : ∃ i1 k1, y o (x i1) ≠ 0 ∧ k1 ≠ o ∧ y k1 (x i1) + T * D i1 k1 ≠ 0 := by
      by_contra hh
      push Not at hh
      refine hn ⟨b i0 - (T * y o (x i0))⁻¹ • x i0, fun k hk => ?_⟩
      have := hh i0 k i0o hk
      simp only [D, hk, ite_false] at this
      rw [map_sub, map_smul, smul_eq_mul]
      have t0 := T0.ne'
      field_simp
      linarith
    have S3 : y k1 (x i1) ≠ 0 := fun h => hik1 (by rw [D0 _ _ h, h]; ring)
    obtain ⟨k2, k3, p, r, q, p1, r1, q1, e1, e2, e3, e4, e5, e6, k2o, k3o⟩ := C.chain hd k0o k1o i0o S1 i1o S3
    have Do : ∀ i k, y o (x i) = 0 → D i k = 0 := fun i k hi => by simp [D, hi]
    refine ⟨T, u, g, T0, fun t a b i k => ?_, 5, ![i0, i1, q, r, p], ![k0, o, k1, k3, k2], finRotate 5, ?_, ?_, ?_, ?_⟩
    · rw [val]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h : y k (x i) = 0 := h
        rw [D0 _ _ h, h]; ring
      · have h1 : 0 < y k (x i) := lt_of_le_of_ne (C.nn i k) (Ne.symm h)
        by_cases h2 : D i k < 0
        · have := T1 i k h2
          nlinarith
        · have := mul_nonneg a (not_lt.1 h2); linarith
    · intro j; fin_cases j
      exacts [S1, i1o, e6, e4, e2]
    · intro j; fin_cases j
      exacts [i0o, S3, e5, e3, e1]
    · simp only [val, Fin.prod_univ_five]
      show (y k0 (x i0) + T * D i0 k0) * _ * _ * _ * _ = 0
      rw [zT]; ring
    · simp only [val, Fin.prod_univ_five]
      show (y o (x i0) + T * D i0 o) * (y k1 (x i1) + T * D i1 k1) * (y k3 (x q) + T * D q k3) * (y k2 (x r) + T * D r k2) * (y k0 (x p) + T * D p k0) ≠ 0
      rw [Do q _ q1, Do r _ r1, Do p _ p1]
      have : D i0 o = 0 := by simp [D]
      rw [this]
      simp only [mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero i0o hik1) e5) e3) e1
  by_cases hD : ∃ i k, k ≠ o ∧ y o (x i) * (c k - y k (b' i)) < 0
  · exact key c b' hb1 hb2 hn hD
  push Not at hD
  by_cases hD' : ∃ i k, k ≠ o ∧ 0 < y o (x i) * (c k - y k (b' i))
  · obtain ⟨i, k, h1, h2⟩ := hD'
    refine key (-c) (-b') (fun i hi => by simp [hb1 i hi]) (fun i hi k hk h0 => by simp [hb2 i hi k hk h0]) ?_ ⟨i, k, h1, ?_⟩
    · rintro ⟨z, hz⟩
      exact hn ⟨-z, fun k hk => by have := hz k hk; rw [map_neg, ← this]; simp⟩
    · simp only [Pi.neg_apply, map_neg]; nlinarith
  push Not at hD'
  obtain ⟨i, hi⟩ : ∃ i, y o (x i) ≠ 0 := by
    by_contra hh; push Not at hh
    exact C.ne o (LinearMap.ext_on_range C.span fun i => by simp [hh i])
  refine absurd ⟨b' i, fun k hk => ?_⟩ hn
  have := le_antisymm (hD' i k hk) (hD i k hk)
  linarith [(mul_eq_zero.1 this).resolve_left hi]

open Classical in
/-- the count for the axis o: if there are enough facets, there is a slide -/
theorem Cfg.slide_of_count {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (o : κ)
    (hc : (Finset.univ.filter fun q : ι × κ => y o (x q.1) ≠ 0 ∧ y q.2 (x q.1) = 0).card + 5 < Fintype.card κ + 3 * (Finset.univ.filter fun i => y o (x i) ≠ 0).card) : Slide x y := by
  let V0 := {i : ι // y o (x i) ≠ 0}
  let K := {k : κ // k ≠ o}
  let Q := {q : ι × κ // y o (x q.1) ≠ 0 ∧ y q.2 (x q.1) = 0}
  have hQ : ∀ q : Q, q.1.2 ≠ o := fun q h => q.2.1 (by have := q.2.2; rwa [h] at this)
  let Φ : ((K → ℝ) × (V0 → E)) →ₗ[ℝ] (Q → ℝ) := LinearMap.pi fun q =>
    (LinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) (⟨q.1.2, hQ q⟩ : K)).comp (LinearMap.fst ℝ (K → ℝ) (V0 → E)) - ((y q.1.2).comp (LinearMap.proj (R := ℝ) (φ := fun _ : V0 => E) (⟨q.1.1, q.2.1⟩ : V0))).comp (LinearMap.snd ℝ (K → ℝ) (V0 → E))
  have hΦ : ∀ c b q, Φ (c, b) q = c ⟨q.1.2, hQ q⟩ - y q.1.2 (b ⟨q.1.1, q.2.1⟩) := fun c b q => rfl
  let Ψ : (E × (V0 → ℝ)) →ₗ[ℝ] ((K → ℝ) × (V0 → E)) :=
    (LinearMap.pi fun k : K => (y k.1).comp (LinearMap.fst ℝ _ _)).prod
      (LinearMap.pi fun i : V0 => LinearMap.fst ℝ _ _ + ((LinearMap.toSpanSingleton ℝ E (x i.1)).comp (LinearMap.proj i)).comp (LinearMap.snd ℝ _ _))
  have hΨ : ∀ z l, Ψ (z, l) = (fun k : K => y k.1 z, fun i : V0 => z + l i • x i.1) := fun z l => rfl
  by_contra hno
  have hsub : LinearMap.ker Φ ≤ LinearMap.range Ψ := by
    rintro ⟨c, b⟩ hcb
    rw [LinearMap.mem_ker] at hcb
    have h0 : ∀ q, c ⟨q.1.2, hQ q⟩ = y q.1.2 (b ⟨q.1.1, q.2.1⟩) := fun q => by
      have := congrFun hcb q; rw [hΦ] at this; exact sub_eq_zero.1 this
    obtain ⟨z, hz⟩ : ∃ z, ∀ k, (h : k ≠ o) → c ⟨k, h⟩ = y k z := by
      by_contra hh
      refine hno (C.slide hd o (fun k => if h : k ≠ o then c ⟨k, h⟩ else 0) (fun i => if h : y o (x i) ≠ 0 then b ⟨i, h⟩ else 0) (fun i hi k hk hik => ?_) ?_)
      · simp only [hi, hk, ne_eq, not_false_eq_true, dite_eq_left]
        exact (h0 ⟨(i, k), hi, hik⟩).symm
      · rintro ⟨z, hz⟩
        exact hh ⟨z, fun k h => by have := hz k h; rwa [dite_eq_left h] at this⟩
    have : ∀ i : V0, ∃ l : ℝ, b i - z = l • x i.1 := fun i => C.rkd i.1 _ fun k hk => by
      have h1 : k ≠ o := by rintro rfl; exact i.2 hk
      rw [map_sub, ← hz k h1, h0 ⟨(i.1, k), i.2, hk⟩, sub_self]
    choose l hl using this
    exact ⟨(z, l), by rw [hΨ]; exact Prod.ext (funext fun k => (hz k.1 k.2).symm) (funext fun i => by show z + l i • x i.1 = b i; rw [← hl]; abel)⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := LinearMap.finrank_range_add_finrank_ker Φ
  have h3 : finrank ℝ (LinearMap.range Φ) ≤ Fintype.card Q := (Submodule.finrank_le _).trans (by rw [finrank_fintype_fun_eq_card])
  have h4 := LinearMap.finrank_range_le Ψ
  have h5 : finrank ℝ ((K → ℝ) × (V0 → E)) = Fintype.card K + Fintype.card V0 * 4 := by
    rw [Module.finrank_prod, finrank_fintype_fun_eq_card, Module.finrank_pi_fintype]; simp [hd]
  have h6 : finrank ℝ (E × (V0 → ℝ)) = 4 + Fintype.card V0 := by rw [Module.finrank_prod, finrank_fintype_fun_eq_card, hd]
  have h7 : Fintype.card K + 1 = Fintype.card κ := by
    have := Fintype.card_subtype_compl (fun k : κ => k = o)
    have h8 : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨o⟩
    rw [Fintype.card_subtype_eq] at this
    show Fintype.card {k // ¬ k = o} + 1 = _
    omega
  have h8 : Fintype.card V0 = (Finset.univ.filter fun i => y o (x i) ≠ 0).card := Fintype.card_subtype _
  have h9 : Fintype.card Q = (Finset.univ.filter fun q : ι × κ => y o (x q.1) ≠ 0 ∧ y q.2 (x q.1) = 0).card := Fintype.card_subtype _
  omega

open Classical in
/-- the number of the incident pairs -/
noncomputable def incs (x : ι → E) (y : κ → Dual ℝ E) : ℕ := (Finset.univ.filter fun q : ι × κ => y q.2 (x q.1) = 0).card

omit [FiniteDimensional ℝ E] in
theorem incs_swap (x : ι → E) (y : κ → Dual ℝ E) : incs y (fun i => Dual.eval ℝ E (x i)) = incs x y := by
  classical
  unfold incs
  exact Finset.card_bij' (fun q _ => (q.2, q.1)) (fun q _ => (q.2, q.1)) (fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩)
    (fun q hq => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq).2⟩) (fun _ _ => rfl) fun _ _ => rfl

theorem slide_aux {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (hI : incs x y + 4 ≤ 2 * (Fintype.card ι + Fintype.card κ))
    (hle : Fintype.card κ ≤ Fintype.card ι) (h6 : 6 ≤ Fintype.card κ) : Slide x y := by
  classical
  by_contra hno
  let d : ι → ℕ := fun i => (Finset.univ.filter fun k => y k (x i) = 0).card
  have hd3 : ∀ i, 3 ≤ d i := fun i => by have := C.deg hd i; convert this
  have hdk : ∀ i, d i ≤ Fintype.card κ := fun i => Finset.card_le_univ _
  have A : ∀ o, Fintype.card κ + 3 * (Finset.univ.filter fun i => y o (x i) ≠ 0).card ≤ (Finset.univ.filter fun q : ι × κ => y o (x q.1) ≠ 0 ∧ y q.2 (x q.1) = 0).card + 5 := fun o => by
    by_contra h
    exact hno (C.slide_of_count hd o (by convert not_le.1 h))
  have B : ∀ o, (Finset.univ.filter fun q : ι × κ => y o (x q.1) ≠ 0 ∧ y q.2 (x q.1) = 0).card = ∑ i, if y o (x i) ≠ 0 then d i else 0 := fun o => by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : y o (x i) = 0
    · simp [h]
    · simp [h, d]
  have E1 : incs x y = ∑ i, d i := by
    unfold incs
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by simp [d]
  have B' : ∀ o, (Finset.univ.filter fun i => y o (x i) ≠ 0).card = ∑ i, if y o (x i) ≠ 0 then 1 else 0 := fun o => by rw [Finset.card_filter]
  have cnt : ∀ i, ((Finset.univ.filter fun o => y o (x i) ≠ 0).card : ℤ) = Fintype.card κ - d i := fun i => by
    have : d i + (Finset.univ.filter fun o => y o (x i) ≠ 0).card = Fintype.card κ :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset κ)) (fun k => y k (x i) = 0)
    rw [← this]; push_cast; ring
  have S : ∑ o : κ, ((Fintype.card κ : ℤ) + 3 * ∑ i, if y o (x i) ≠ 0 then (1:ℤ) else 0) ≤ ∑ o : κ, ((∑ i, if y o (x i) ≠ 0 then (d i : ℤ) else 0) + 5) := by
    refine Finset.sum_le_sum fun o _ => ?_
    have := A o
    rw [B, B'] at this
    exact_mod_cast this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun o i => if y o (x i) ≠ 0 then (d i : ℤ) else 0)] at S
  have S1 : ∀ i, (∑ o : κ, if y o (x i) ≠ 0 then (1:ℤ) else 0) = Fintype.card κ - d i := fun i => by rw [← cnt, Finset.card_filter]; push_cast; rfl
  have S2 : ∀ i, (∑ o : κ, if y o (x i) ≠ 0 then (d i:ℤ) else 0) = (Fintype.card κ - d i) * d i := fun i => by
    rw [← S1, Finset.sum_mul]; exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp
  simp only [S1, S2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at S
  have S3 : ∑ i, ((Fintype.card κ - d i : ℤ) * d i) ≤ ∑ i, ((Fintype.card κ - 7 : ℤ) * d i + 12) := Finset.sum_le_sum fun i _ => by
    have h3 : (3:ℤ) ≤ d i := by exact_mod_cast hd3 i
    rcases h3.lt_or_eq with h | h
    · nlinarith
    · rw [← h]; ring_nf; rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at S3
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at S
  have E2 : ((incs x y : ℕ) : ℤ) = ∑ i, (d i : ℤ) := by rw [E1]; push_cast; rfl
  rw [← E2] at S S3
  have hI' : ((incs x y : ℕ) : ℤ) + 4 ≤ 2 * (Fintype.card ι + Fintype.card κ) := by exact_mod_cast hI
  have h6' : (6:ℤ) ≤ Fintype.card κ := by exact_mod_cast h6
  have hle' : (Fintype.card κ : ℤ) ≤ Fintype.card ι := by exact_mod_cast hle
  nlinarith [mul_nonneg (sub_nonneg.2 h6') (sub_nonneg.2 hle'), mul_nonneg (by linarith : (0:ℤ) ≤ Fintype.card κ - 4) (sub_nonneg.2 hI')]

/-- **Theorem (slide).** Each 3-polytope with at least 6 vertices and at least 6 facets has a slide. The count of the incident pairs is a hypothesis here; it holds for each 3-polytope (PT4.Pu3.total_le). -/
theorem Cfg.has_slide {x : ι → E} {y : κ → Dual ℝ E} (C : Cfg x y) (hd : finrank ℝ E = 4) (hI : incs x y + 4 ≤ 2 * (Fintype.card ι + Fintype.card κ))
    (h0 : 6 ≤ Fintype.card ι) (h2 : 6 ≤ Fintype.card κ) : Slide x y := by
  rcases le_total (Fintype.card κ) (Fintype.card ι) with h | h
  · exact slide_aux C hd hI h h2
  · exact Slide.swap (slide_aux C.swap (by rw [Subspace.dual_finrank_eq, hd]) (by rw [incs_swap]; omega) h h0)

end

end PT4.M4

open Module

namespace PT4.M4

open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)

open PT4.G (Real Cls cl)

open PT4.GConv (Fac Pos IsSlack Vf)

open PT4Fin (Eh hom)

section

variable {ι κ E E' : Type} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- the four properties from which the others follow -/
theorem Cfg.of_gen [FiniteDimensional ℝ E] {x : ι → E} {y : κ → Dual ℝ E} (nn : ∀ i k, 0 ≤ y k (x i)) (span : Submodule.span ℝ (Set.range x) = ⊤)
    (ne : ∀ k, y k ≠ 0) (e : Dual ℝ E) (he : ∀ i, 0 < e (x i))
    (gen : ∀ f : Dual ℝ E, (∀ i, 0 ≤ f (x i)) → ∃ a : κ → ℝ, (∀ k, 0 ≤ a k) ∧ f = ∑ k, a k • y k)
    (gend : ∀ z : E, (∀ k, 0 ≤ y k z) → ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ z = ∑ i, a i • x i)
    (irr : ∀ k l, (∀ i, y k (x i) = 0 → y l (x i) = 0) → k = l)
    (irrd : ∀ i j, (∀ k, y k (x i) = 0 → y k (x j) = 0) → i = j)
    (rk : ∀ k, ∀ f : Dual ℝ E, (∀ i, y k (x i) = 0 → f (x i) = 0) → ∃ c : ℝ, f = c • y k)
    (vert0 : ∀ i, ∃ g : Dual ℝ E, (∀ j, 0 ≤ g (x j)) ∧ ∀ j, g (x j) = 0 ↔ j = i) : Cfg x y := by
  have big : ∀ (α : Type) [Fintype α] (a b : α → ℝ), (∀ i, 0 ≤ a i) → (∀ i, a i = 0 → b i = 0) → ∃ s : ℝ, 0 < s ∧ (∀ i, 0 ≤ a i + s * b i) ∧ ∀ i, 0 ≤ a i - s * b i := by
    intro α _ a b ha hb
    let N : ℝ := 1 + ∑ i, if a i = 0 then 0 else |b i| / a i
    have hN : ∀ i, (if a i = 0 then 0 else |b i| / a i) ≤ N - 1 := fun i => by
      show _ ≤ (1 + ∑ i, _) - 1
      rw [add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun i => if a i = 0 then 0 else |b i| / a i) (fun i _ => by split_ifs; exacts [le_rfl, div_nonneg (abs_nonneg _) (ha i)]) (Finset.mem_univ i)
    have N0 : 0 < N := by
      have : 0 ≤ ∑ i, if a i = 0 then 0 else |b i| / a i := Finset.sum_nonneg fun i _ => by split_ifs; exacts [le_rfl, div_nonneg (abs_nonneg _) (ha i)]
      show 0 < 1 + _; linarith
    have key : ∀ i, |b i| ≤ N * a i := fun i => by
      by_cases h : a i = 0
      · rw [hb i h, h]; simp
      · have h1 := hN i
        rw [ite_eq_right h, div_le_iff₀ (lt_of_le_of_ne (ha i) (Ne.symm h))] at h1
        have := ha i
        nlinarith
    refine ⟨N⁻¹, inv_pos.2 N0, fun i => ?_, fun i => ?_⟩
    · have h1 := (abs_le.1 (key i)).1
      have : 0 ≤ N⁻¹ * (N * a i + b i) := mul_nonneg (inv_pos.2 N0).le (by linarith)
      rwa [mul_add, inv_mul_cancel_left₀ N0.ne'] at this
    · have h1 := (abs_le.1 (key i)).2
      have : 0 ≤ N⁻¹ * (N * a i - b i) := mul_nonneg (inv_pos.2 N0).le (by linarith)
      rwa [mul_sub, inv_mul_cancel_left₀ N0.ne'] at this
  refine ⟨nn, ne, fun i h => ?_, span, ?_, gen, gend, irr, irrd, rk, fun i z hz => ?_⟩
  · have := he i; rw [h, map_zero] at this; exact lt_irrefl _ this
  · rw [eq_top_iff]
    intro f _
    obtain ⟨s, s0, s1, -⟩ := big ι (fun i => e (x i)) (fun i => f (x i)) (fun i => (he i).le) fun i h => absurd h (he i).ne'
    obtain ⟨a, -, ha⟩ := gen (e + s • f) fun i => s1 i
    obtain ⟨b, -, hb⟩ := gen e fun i => (he i).le
    have mem : ∀ a : κ → ℝ, ∑ k, a k • y k ∈ Submodule.span ℝ (Set.range y) := fun a => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    have : f = s⁻¹ • ((e + s • f) - e) := by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]
    have m2 := mem b
    rw [← hb] at m2
    rw [this, ha]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem a) m2)
  · obtain ⟨g, g1, g2⟩ := vert0 i
    obtain ⟨s, s0, s1, s2⟩ := big κ (fun k => y k (x i)) (fun k => y k z) (fun k => nn i k) hz
    obtain ⟨a, a0, ha⟩ := gend (x i + s • z) fun k => by rw [map_add, map_smul]; exact s1 k
    obtain ⟨b, b0, hb⟩ := gend (x i - s • z) fun k => by rw [map_sub, map_smul]; exact s2 k
    have g3 : 0 ≤ g z := by
      have : g (x i + s • z) = ∑ j, a j * g (x j) := by rw [ha, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      rw [map_add, map_smul, (g2 i).2 rfl, zero_add, smul_eq_mul] at this
      have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (a0 j) (g1 j)
      rw [← this] at h
      exact (mul_nonneg_iff_of_pos_left s0).1 h
    have g4 : ∑ j, b j * g (x j) = 0 := by
      have : g (x i - s • z) = ∑ j, b j * g (x j) := by rw [hb, map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      rw [map_sub, map_smul, (g2 i).2 rfl, zero_sub, smul_eq_mul] at this
      have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (b0 j) (g1 j)
      have h2 := mul_nonneg s0.le g3
      linarith
    have g5 : ∀ j, j ≠ i → b j = 0 := fun j hj => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (b0 j) (g1 j)).1 g4 j (Finset.mem_univ _)
      exact (mul_eq_zero.1 this).resolve_right fun h => hj ((g2 j).1 h)
    have g6 : x i - s • z = b i • x i := by
      rw [hb]; exact Finset.sum_eq_single i (fun j _ hj => by rw [g5 j hj, zero_smul]) fun h => absurd (Finset.mem_univ i) h
    refine ⟨s⁻¹ * (1 - b i), ?_⟩
    have : s • z = (1 - b i) • x i := by rw [sub_smul, one_smul, ← g6]; abel
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ s0.ne', one_smul]

end

section

variable {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ}

/-- **The configuration of a realization**: the vertices and the facets (with the names of v). -/
theorem cfg_of (hv : IsPolytope v) (w : Real v) : ∃ y : Fac v → Dual ℝ (Eh d), Cfg (hom w.1) y ∧ ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1 := by
  classical
  have hw := w.2.1
  have h1 : ∀ Z : Fac v, ∃ f : Dual ℝ (Eh d), (∀ i, 0 ≤ f (hom w.1 i)) ∧ ∀ i, f (hom w.1 i) = 0 ↔ i ∈ Z.1 := fun Z => by
    obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff w.1 Z.1).1 ((PT4.GConv.real_face w Z.1).2 Z.2.1)
    exact ⟨f, f1, fun i => (Set.ext_iff.1 f2 i).symm⟩
  choose y y1 y2 using h1
  have hs := PT4Fin.span_of_affine w.1 hw.1
  have fv : ∀ Z, Vf (hom v) Z ↔ Vf (hom w.1) Z := fun Z => by rw [← PT4.GConv.isFace_vf, ← PT4.GConv.isFace_vf, PT4.GConv.real_face]
  have hne : ∀ Z, y Z ≠ 0 := fun Z h => Z.2.2.1 (Set.eq_univ_of_forall fun i => (y2 Z i).1 (by rw [h]; rfl))
  have hP : PT4.GConv.Pat (hom v) (fun Z : Fac v => Z.1) (hom w.1) y :=
    { zero := fun Z i hi => (y2 Z i).2 hi
      pos := fun Z i hi => lt_of_le_of_ne (y1 Z i) fun h => hi ((y2 Z i).1 h.symm)
      face := fun Z => (PT4.GConv.isFace_vf v Z.1).1 Z.2.1
      sep := PT4.GConv.fac_sep v
      empty := PT4.GConv.vf_empty v
      span := hs
      dim := by rw [PT4.GConv.rk_univ hv, PT4Fin.finrank_Eh] }
  refine ⟨y, Cfg.of_gen (fun i Z => y1 Z i) hs hne (LinearMap.fst ℝ ℝ (Fin d → ℝ)) (fun i => one_pos) ?_ ?_ ?_ ?_ ?_ (fun i => ?_), fun i Z => y2 Z i⟩
  · intro f hf
    exact hP.cone _ ∅ rfl (PT4.GConv.vf_empty v) f (fun i hi => absurd hi (Set.notMem_empty i)) fun H _ _ _ j _ => hf j
  · intro z hz
    let e : PT4Fin.Fct w.1 → Fac v := fun F => ⟨F.1, (PT4.GConv.fac_real w F.1).1 ((PT4Fin.isFacet_iff w.1 hw F.1).2 F.2)⟩
    exact PT4.Dim3.cone_comb w.1 hs (fun F => y (e F)) ⟨fun F i => y1 _ i, fun F i => y2 _ i⟩ z fun F => hz _
  · intro Z Z' h
    have hsub : Z.1 ⊆ Z'.1 := fun i hi => (y2 Z' i).1 (h i ((y2 Z i).2 hi))
    exact Subtype.ext ((Z.2.2.2 Z'.1 Z'.2.1 hsub).resolve_right Z'.2.2.1).symm
  · intro i j h
    by_contra hij
    obtain ⟨Z, z1, z2⟩ := PT4.GConv.fac_sep v {i} ((PT4.GConv.isFace_vf v _).1 (PT4Fin.face_vertex v hv.2 i)) j (fun h => hij (Set.mem_singleton_iff.1 h).symm)
    exact z2 ((y2 Z j).1 (h Z ((y2 Z i).2 (z1 rfl))))
  · intro Z f hf
    exact PT4.MirC.form_prop w Z (hne Z) (fun i hi => (y2 Z i).2 hi) fun i hi => hf i ((y2 Z i).2 hi)
  · obtain ⟨g, g1, g2⟩ := PT4Fin.vertex_form w.1 hw.2 i
    exact ⟨g, fun j => by by_cases h : j = i; exacts [by rw [h]; exact g1.ge, (g2 j h).le], fun j => ⟨fun hj => by by_contra h; exact (g2 j h).ne' hj, fun h => by rw [h]; exact g1⟩⟩

/-- the incident pairs of a 3-polytope -/
theorem incs_le {v : V → Fin 3 → ℝ} (hv : IsPolytope v) (w : Real v) (y : Fac v → Dual ℝ (Eh 3)) (h : ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1) :
    incs (hom w.1) y + 4 ≤ 2 * (Fintype.card V + Fintype.card (Fac v)) := by
  classical
  let e : PT4Fin.Fct v ≃ Fac v := Equiv.subtypeEquivRight fun Z => (PT4Fin.isFacet_iff v hv Z).symm
  have := Fintype.ofFinite (PT4Fin.Fct v)
  have h1 := PT4.Pu3.total_le hv Finset.univ
  rw [Finset.card_univ, Fintype.card_congr e] at h1
  refine le_trans (Nat.add_le_add_right (le_of_eq ?_) 4) h1
  unfold incs PT4.Pu3.inc
  refine Finset.card_bij' (fun q _ => (q.1, e.symm q.2)) (fun q _ => (q.1, e q.2)) (fun q hq => ?_) (fun q hq => ?_) (fun q _ => by simp) fun q _ => by simp
  · rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, (h _ _).1 hq.2⟩
  · rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, (h _ _).2 hq.2⟩

theorem slack_cfg (w : Real v) {y : Fac v → Dual ℝ (Eh d)} (C : Cfg (hom w.1) y) (h : ∀ i Z, y Z (hom w.1 i) = 0 ↔ i ∈ Z.1) :
    Pos v (fun q : V × Fac v => y q.2 (hom w.1 q.1)) ∧ IsSlack w.1 (fun q : V × Fac v => y q.2 (hom w.1 q.1)) :=
  ⟨⟨fun i Z hi => (h i Z).2 hi, fun i Z hi => lt_of_le_of_ne (C.nn i Z) fun e => hi ((h i Z).1 e.symm)⟩, fun _ => 1, y, fun _ => one_pos, fun _ _ => (one_mul _).symm⟩

end

end PT4.M4

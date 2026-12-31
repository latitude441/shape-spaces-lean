/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.WhichPairs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The frame data of two facets exist; constant families.
g and g' together are the vertices of a 4-polytope with the facets g, g' (`sum_hpoly`, `sum_ext`), so `nFm` gives l1, l2 in F. The second frame has l1 = l2 = 0; its coordinates in the basis g_a..g_d give M, and M has kernel 0 because the second corner is independent. Constant families: M is constant and algebraic, one step `con`.

Notes on the statements. M is the map M(k) of FACES-TEXT for the frames given by corners. No cited theorem.

=== STATEMENTS
* frame_ex : The frame data of two facets exist; constant families.
* mult : a form that vanishes on g is a multiple of l2
* sum_hpoly : The vertices of the two facets are the vertices of a 4-polytope
* frm_rel : The frames of two corners differ by an invertible matrix in the class: the frame map M(k) of the text
-/

/-! # Two facets joint: explicit frames

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Fdm

open PT4Fin (Eh hom)

theorem Pos2.symm {V V' : Type} {g : V → EV 5} {g' : V' → EV 5} {l1 l2 : EV 5} (P : Pos2 g g' l1 l2) : Pos2 g' g l2 l1 := ⟨P.b2, P.b1, P.a2, P.a1⟩

section one

variable {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : V → EV 5} {g' : V' → EV 5} {l1 l2 : EV 5}

theorem fac_ne' (K : Fac3 L g) : Nonempty V := by
  by_contra q; rw [not_nonempty_iff] at q
  have := K.rk; rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this; omega

/-- a form that vanishes on g is a multiple of l2 -/
theorem mult (K : Fac3 L g) (P : Pos2 g g' l1 l2) (v1 : V') {ψ : Dual ℝ (EV 5)} (h : ∀ v, ψ (g v) = 0) : ∃ c : ℝ, ψ = c • vd l2 := by
  have gz : ∀ χ : Dual ℝ (EV 5), (∀ v, χ (g v) = 0) → Submodule.span ℝ (Set.range g) ≤ LinearMap.ker χ := fun χ h => by
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; exact h v
  have pu : 0 < vd l2 (g' v1) := P.b2 v1
  have φ0 : vd l2 ≠ 0 := fun q => by rw [q] at pu; exact lt_irrefl _ pu
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero φ0
  rw [finrank_fin_fun] at r
  have es : Submodule.span ℝ (Set.range g) = LinearMap.ker (vd l2) := Submodule.eq_of_le_of_finrank_eq (gz _ P.a2) (by rw [K.rk]; omega)
  refine ⟨ψ (g' v1) / vd l2 (g' v1), LinearMap.ext fun z => ?_⟩
  have : z - (vd l2 z / vd l2 (g' v1)) • g' v1 ∈ LinearMap.ker ψ := gz ψ h (by
    rw [es, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ pu.ne', sub_self])
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this, LinearMap.smul_apply, smul_eq_mul]; ring

theorem sum_vert (K : Fac3 L g) (P : Pos2 g g' l1 l2) (i : V) : ∃ χ : Dual ℝ (EV 5), χ (g i) = 0 ∧ (∀ j, j ≠ i → 0 < χ (g j)) ∧ ∀ j, 0 < χ (g' j) := by
  obtain ⟨q, q1, q2⟩ := K.vt i
  obtain ⟨N, -, -, hN⟩ := big (univ_cls Unit) (ι := V') (a := fun _ u => q ⬝ᵥ g' u) (b := fun _ u => l2 ⬝ᵥ g' u) (fun _ => trivial) (fun _ => trivial) fun _ u => P.b2 u
  have val : ∀ v, (vd q + N () • vd l2) (g v) = q ⬝ᵥ g v := fun v => by
    rw [LinearMap.add_apply, LinearMap.smul_apply, vd_apply, vd_apply, P.a2, smul_zero, add_zero]
  exact ⟨vd q + N () • vd l2, by rw [val]; exact q1 i rfl, fun j hj => by rw [val]; exact q2 j hj, fun j => hN () j⟩

/-- the vertices of the two facets are the vertices of a 4-polytope -/
theorem sum_hpoly (K : Fac3 L g) (K' : Fac3 L' g') (P : Pos2 g g' l1 l2) : PU6.HPoly (Sum.elim g g') := by
  obtain ⟨v1⟩ := fac_ne' K'
  refine ⟨?_, ⟨vd l1 + vd l2, ?_⟩, ?_⟩
  · by_contra q
    obtain ⟨χ, χ0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    obtain ⟨c, rfl⟩ := mult K P v1 (ψ := χ) fun v => le (Submodule.subset_span ⟨.inl v, rfl⟩)
    have := le (Submodule.subset_span ⟨.inr v1, rfl⟩)
    rw [LinearMap.mem_ker, LinearMap.smul_apply, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right (P.b2 v1).ne', zero_smul] at χ0
    exact χ0 rfl
  · rintro (v | v)
    · show 0 < l1 ⬝ᵥ g v + l2 ⬝ᵥ g v; rw [P.a2, add_zero]; exact P.a1 v
    · show 0 < l1 ⬝ᵥ g' v + l2 ⬝ᵥ g' v; rw [P.b1, zero_add]; exact P.b2 v
  · rintro (v | v)
    · obtain ⟨χ, h1, h2, h3⟩ := sum_vert K P v
      refine ⟨χ, h1, ?_⟩
      rintro (j | j) hj; exacts [h2 j fun q => hj (q ▸ rfl), h3 j]
    · obtain ⟨χ, h1, h2, h3⟩ := sum_vert K' P.symm v
      refine ⟨χ, h1, ?_⟩
      rintro (j | j) hj; exacts [h3 j, h2 j fun q => hj (q ▸ rfl)]

theorem sum_ext (K : Fac3 L g) (P : Pos2 g g' l1 l2) (v1 : V') : Ext (Sum.elim g g') (Set.range Sum.inl) := by
  refine ⟨⟨vd l2, ?_, ?_⟩, ?_, ?_⟩
  · rintro (v | v); exacts [(P.a2 v).ge, (P.b2 v).le]
  · ext u; constructor
    · rintro ⟨v, rfl⟩; exact P.a2 v
    · rcases u with v | v
      · exact fun _ => ⟨v, rfl⟩
      · exact fun h => absurd h (P.b2 v).ne'
  · intro q; obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (.inr v1); cases hv
  · rintro ψ - h ⟨u, hu⟩ w hw
    obtain ⟨c, rfl⟩ := mult K P v1 (ψ := ψ) fun v => h _ ⟨v, rfl⟩
    rcases w with v | v
    · exact ⟨v, rfl⟩
    · rw [LinearMap.smul_apply, smul_eq_mul] at hw
      rw [(mul_eq_zero.1 hw).resolve_right (P.b2 v).ne', zero_smul] at hu
      exact absurd rfl hu

/-- each body has a corner -/
theorem crn_ex (K : Fac3 L g) (P : Pos2 g g' l1 l2) (v1 : V') : ∃ (a b c d : V) (A B : Ft L), Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B := by
  classical
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  let p : EV 5 := (l2 ⬝ᵥ g' v1)⁻¹ • g' v1
  have p2 : l2 ⬝ᵥ p = 1 := by simp only [p]; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (P.b2 v1).ne']
  let bs := finBasisOfFinrankEq ℝ (Submodule.span ℝ (Set.range g)) K.rk
  let B : Fin 4 → EV 5 := fun i => (bs i : EV 5)
  have li : LinearIndependent ℝ B := bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have U2 : ∀ i, l2 ⬝ᵥ B i = 0 := fun i => by
    refine Submodule.span_induction (p := fun z _ => l2 ⬝ᵥ z = 0) ?_ (dotProduct_zero _) (fun a b _ _ h h' => by rw [dotProduct_add, h, h', add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) (bs i).2
    rintro _ ⟨v, rfl⟩; exact P.a2 v
  have hB := Bm_det p2 U2 li
  obtain ⟨l, Q⟩ := co_fam (univ_cls Unit) (S := Unit) (p := fun _ => p) (U := fun _ => B) (fun _ => trivial) (fun _ _ => trivial) (fun _ => hB) (g := fun _ => g) (fun _ _ => trivial) (τ := fun _ => 0) (fun _ v => by rw [zero_dotProduct]; exact (co_0 hB p2 U2 _).trans (P.a2 v)) fun _ => K
  obtain ⟨A, a, h⟩ := pol_inc (Q.pol ())
  obtain ⟨b, c, d, A', C⟩ := cor_ex Q ((Q.tab () A a).1 h)
  exact ⟨a, b, c, d, A, A', C⟩

end one

section fam

variable {S : Type} {F : Set (S → ℝ)} {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5}

theorem form_ex (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2) (v1 : V') :
    ∃ l2 : S → EV 5, CV F l2 ∧ ∀ y, (∀ v, l2 y ⬝ᵥ g y v = 0) ∧ ∀ v, 0 < l2 y ⬝ᵥ g' y v := by
  refine ⟨fun y => nFm (Sum.elim (g y) (g' y)) (Set.range Sum.inl) (.inr v1), CV.nFm hF (fun v => ?_) _ _, fun y => ?_⟩
  · rcases v with v | v; exacts [gr v, gr' v]
  · obtain ⟨l1, l2, P⟩ := P y
    have val := nFm_val (sum_hpoly (K y) (K' y) P) (sum_ext (K y) P v1) (d := .inr v1) (by rintro ⟨v, hv⟩; cases hv)
    exact ⟨fun v => (val (.inl v)).2.2 ⟨v, rfl⟩, fun v => lt_of_le_of_ne (val (.inr v)).1 fun q => by obtain ⟨u, hu⟩ := (val (.inr v)).2.1 q.symm; cases hu⟩

theorem CV.co (hF : FunCls F) {p : S → EV 5} {U : S → Fin 4 → EV 5} (pr : CV F p) (Ur : ∀ i, CV F fun y => U y i) (hB : ∀ y, (Bm (p y) (U y)).det ≠ 0) {z : S → EV 5} (zr : CV F z) : CV F fun y => co (p y) (U y) (z y) := fun a => by
  have Br : ∀ i j, (fun y => Bm (p y) (U y) i j) ∈ F := fun i j => by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact pr j
    · exact Ur k j
  show (fun y => (z y) ⬝ᵥ fun i => (Bm (p y) (U y))⁻¹ i a) ∈ F
  refine cls_dot hF zr fun i => ?_
  have : (fun y => (Bm (p y) (U y))⁻¹ i a) = fun y => (Bm (p y) (U y)).det⁻¹ * (Bm (p y) (U y)).adjugate i a := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
  rw [this]
  exact hF.mul _ (hF.inv _ (cls_det hF Br) hB) _ (cls_adj hF Br _ _)

/-- the frames of two corners differ by an invertible matrix in the class: the frame map M(k) of the text -/
theorem frm_rel (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) {l1 l2 : S → EV 5} (r1 : CV F l1) (r2 : CV F l2) (ps : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y))
    {a b c d : V} {A B : Ft L} {a' b' c' d' : V'} {A' B' : Ft L'} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) (C' : Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B') :
    ∃ M : S → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, (fun y => M y i j) ∈ F) ∧ (∀ y, (M y).det ≠ 0) ∧ ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i := by
  have i1 : ∀ y v, l1 y ⬝ᵥ nr (l1 y) (g y) v = 1 := fun y v => by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ((ps y).a1 v).ne']
  have i2 : ∀ y v, l2 y ⬝ᵥ nr (l1 y) (g y) v = 0 := fun y v => by unfold nr; rw [dotProduct_smul, (ps y).a2, smul_zero]
  have i3 : ∀ y v, l1 y ⬝ᵥ nr (l2 y) (g' y) v = 0 := fun y v => by unfold nr; rw [dotProduct_smul, (ps y).b1, smul_zero]
  have i4 : ∀ y v, l2 y ⬝ᵥ nr (l2 y) (g' y) v = 1 := fun y v => by unfold nr; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ ((ps y).b2 v).ne']
  let p : S → EV 5 := fun y => nr (l2 y) (g' y) a' - nr (l1 y) (g y) a
  let U : S → Fin 4 → EV 5 := fun y => ![g y a, g y b, g y c, g y d]
  have p1 : ∀ y, l1 y ⬝ᵥ p y = -1 := fun y => by simp only [p]; rw [dotProduct_sub, i1, i3, zero_sub]
  have p2 : ∀ y, l2 y ⬝ᵥ p y = 1 := fun y => by simp only [p]; rw [dotProduct_sub, i2, i4, sub_zero]
  have U2 : ∀ y i, l2 y ⬝ᵥ U y i = 0 := fun y i => by fin_cases i <;> exact (ps y).a2 _
  have hB : ∀ y, (Bm (p y) (U y)).det ≠ 0 := fun y => Bm_det (p2 y) (U2 y) (crn_li (K y) (ps y).a1 (ps y).a2 (p1 y) (p2 y) C)
  have nr1 : ∀ v, CV F fun y => nr (l1 y) (g y) v := fun v => CV.smul hF (hF.inv _ (CV.dot hF r1 (gr v)) fun y => ((ps y).a1 v).ne') (gr v)
  have nr2 : ∀ v, CV F fun y => nr (l2 y) (g' y) v := fun v => CV.smul hF (hF.inv _ (CV.dot hF r2 (gr' v)) fun y => ((ps y).b2 v).ne') (gr' v)
  have pr : CV F p := CV.sub hF (nr2 a') (nr1 a)
  have Ur : ∀ i, CV F fun y => U y i := fun i => by fin_cases i <;> exact gr _
  let w : S → Fin 3 → EV 5 := fun y => frm (l2 y) (g' y) a' b' c' d'
  have wr : ∀ j, CV F fun y => w y j := fun j => by fin_cases j <;> exact CV.sub hF (nr2 _) (nr2 a')
  have w1 : ∀ y j, l1 y ⬝ᵥ w y j = 0 := fun y j => by fin_cases j <;> simp [w, frm, dotProduct_sub, i3]
  have w2 : ∀ y j, l2 y ⬝ᵥ w y j = 0 := fun y j => by fin_cases j <;> simp [w, frm, dotProduct_sub, i4]
  let M : S → Matrix (Fin 3) (Fin 3) ℝ := fun y i j => co (p y) (U y) (w y j) i.succ.succ * (l1 y ⬝ᵥ U y i.succ)
  have rel : ∀ y j, w y j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i := fun y j => by
    have e0 := co_exp (hB y) (w y j)
    rw [co_0 (hB y) (p2 y) (U2 y), w2, zero_smul, zero_add] at e0
    have e1 := co_1 (hB y) (p1 y) (w y j)
    rw [w1, co_0 (hB y) (p2 y) (U2 y), w2, sub_zero] at e1
    have un : ∀ v, g y v = (l1 y ⬝ᵥ g y v) • nr (l1 y) (g y) v := fun v => by unfold nr; rw [smul_smul, mul_inv_cancel₀ ((ps y).a1 v).ne', one_smul]
    simp only [dotProduct, Fin.sum_univ_four, Fin.tail] at e1
    simp only [Fin.sum_univ_four] at e0
    conv_lhs => rw [e0]
    show co (p y) (U y) (w y j) 1 • g y a + co (p y) (U y) (w y j) 2 • g y b + co (p y) (U y) (w y j) 3 • g y c + co (p y) (U y) (w y j) 4 • g y d = _
    have e1 : 0 = (l1 y ⬝ᵥ g y a) * co (p y) (U y) (w y j) 1 + (l1 y ⬝ᵥ g y b) * co (p y) (U y) (w y j) 2 + (l1 y ⬝ᵥ g y c) * co (p y) (U y) (w y j) 3 + (l1 y ⬝ᵥ g y d) * co (p y) (U y) (w y j) 4 := e1
    rw [Fin.sum_univ_three]
    show _ = (co (p y) (U y) (w y j) 2 * (l1 y ⬝ᵥ g y b)) • (nr (l1 y) (g y) b - nr (l1 y) (g y) a) + (co (p y) (U y) (w y j) 3 * (l1 y ⬝ᵥ g y c)) • (nr (l1 y) (g y) c - nr (l1 y) (g y) a) + (co (p y) (U y) (w y j) 4 * (l1 y ⬝ᵥ g y d)) • (nr (l1 y) (g y) d - nr (l1 y) (g y) a)
    conv_lhs => rw [un a, un b, un c, un d]
    linear_combination (norm := module) (-e1) • nr (l1 y) (g y) a
  refine ⟨M, fun i j => hF.mul _ (CV.co hF pr Ur hB (wr j) _) _ (CV.dot hF r1 (Ur _)), fun y q => ?_, rel⟩
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  have z : ∑ j, v j • w y j = 0 := by
    simp only [rel, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    have : ∑ j, v j * M y i j = 0 := by
      have := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, zero_smul]
  have li := crn_li (K' y) (l1 := l2 y) (l2 := l1 y) (p := -p y) (ps y).b2 (ps y).b1 (by rw [dotProduct_neg, p2]) (by rw [dotProduct_neg, p1, neg_neg]) C'
  have li := Fintype.linearIndependent_iff.1 li ![-((v 0 + v 1 + v 2) * (l2 y ⬝ᵥ g' y a')⁻¹), v 0 * (l2 y ⬝ᵥ g' y b')⁻¹, v 1 * (l2 y ⬝ᵥ g' y c')⁻¹, v 2 * (l2 y ⬝ᵥ g' y d')⁻¹] (by
    rw [Fin.sum_univ_four]
    rw [Fin.sum_univ_three] at z
    have z : v 0 • (nr (l2 y) (g' y) b' - nr (l2 y) (g' y) a') + v 1 • (nr (l2 y) (g' y) c' - nr (l2 y) (g' y) a') + v 2 • (nr (l2 y) (g' y) d' - nr (l2 y) (g' y) a') = 0 := z
    unfold nr at z
    show (-((v 0 + v 1 + v 2) * (l2 y ⬝ᵥ g' y a')⁻¹)) • g' y a' + (v 0 * (l2 y ⬝ᵥ g' y b')⁻¹) • g' y b' + (v 1 * (l2 y ⬝ᵥ g' y c')⁻¹) • g' y c' + (v 2 * (l2 y ⬝ᵥ g' y d')⁻¹) • g' y d' = 0
    rw [← z]; module)
  refine v0 (funext fun j => ?_)
  fin_cases j
  · exact (mul_eq_zero.1 (li 1)).resolve_right (inv_ne_zero ((ps y).b2 _).ne')
  · exact (mul_eq_zero.1 (li 2)).resolve_right (inv_ne_zero ((ps y).b2 _).ne')
  · exact (mul_eq_zero.1 (li 3)).resolve_right (inv_ne_zero ((ps y).b2 _).ne')

/-- THE FRAME DATA EXIST for each family in the class: the only open condition of `StepFr` is EProd -/
theorem frame_ex [Nonempty S] (hF : FunCls F) (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2) :
    ∃ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : S → Matrix (Fin 3) (Fin 3) ℝ), CV F l1 ∧ CV F l2 ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
      Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' ∧ (∀ i j, (fun y => M y i j) ∈ F) ∧ (∀ y, (M y).det ≠ 0) ∧
      ∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨v0⟩ := fac_ne' (K y0)
  obtain ⟨v1⟩ := fac_ne' (K' y0)
  obtain ⟨l2, r2, h2⟩ := form_ex hF gr gr' K K' P v1
  obtain ⟨l1, r1, h1⟩ := form_ex hF gr' gr K' K (fun y => by obtain ⟨l1, l2, P⟩ := P y; exact ⟨l2, l1, P.symm⟩) v0
  have ps : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y) := fun y => ⟨(h1 y).2, (h2 y).1, (h1 y).1, (h2 y).2⟩
  obtain ⟨a, b, c, d, A, B, C⟩ := crn_ex (K y0) (ps y0) v1
  obtain ⟨a', b', c', d', A', B', C'⟩ := crn_ex (K' y0) (ps y0).symm v0
  obtain ⟨M, h⟩ := frm_rel hF gr gr' K K' r1 r2 ps C C'
  exact ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', h⟩

end fam

/-! ## TEST 1: constant families, in particular S = one point -/
theorem alg_cls : FunCls {f : Unit → ℝ | IsAlgebraic ℚ (f ())} := ⟨fun _ h => h, fun _ h _ h' => h.add h', fun _ h _ h' => h.mul h', fun _ h _ => h.inv, fun f h p => by
  have : IsAlgebraic ℚ (Real.sqrt (f ()) ^ 2) := by rw [Real.sq_sqrt (p ()).le]; exact h
  exact (isAlgebraic_iff_isIntegral.2 (IsIntegral.of_pow two_pos (isAlgebraic_iff_isIntegral.1 this)))⟩

end PT4.Jl

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.FrameMatrices
public import Library.TwoFacetsJoint.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THEOREM 2 (a) FOR m >= 2 DISJOINT FACETS AND EVERY S: `OnlyIfM`: if the family is realized, then the joint frame map is null-homotopic in W_m.

(1) `joint_null`: sigma = the sum of the facet forms is positive at all vertices, because no vertex is in two of the facets. c_j and p are means of vertices on sigma = 1; a form that is not negative on Q is zero at c_j only if it is zero on the facet j, and it is positive at p if it is not zero. So the data are a `TD`, and `TD.core` applies.
(2) The wrapper: over the realization space take forms l_j for g and m_j for Q in the class. A linear bijection T carries the marked vertices of Q to positive multiples of the g, so l_j T = beta_j m_j. The frame maps M_g, M_Q of the pair (0, j) satisfy M_g = (beta_j / beta_0) M_Q, so beta_j / beta_0 = <M_g, M_Q> / <M_Q, M_Q> is in the class. With the forms (beta_j / beta_0) m_j for Q the matrices A_j of g and Q are equal, because T carries the frame of Q to beta_0 times the frame of g.
(3) Pull back along the inverse of theta.

Notes on the statements. The statement `OnlyIfM` is imported and not changed. No cited theorem, no topology of S.

=== STATEMENTS
* joint_null, onlyIfM : THEOREM 2 (a) FOR m >= 2 DISJOINT FACETS AND EVERY S: `OnlyIfM`: if the family is realized, then the joint frame map is null-homotopic in W_m.
* dot_mult : a form that is zero on the vertices of the facet j is a multiple of the facet form
* nr_lin : a linear map that carries the form m to beta l and h v to k g v carries the normalized vectors to beta times the normalized vectors
* quot_cls : The quotient of the factors is in the class
* mM_lin : Equal matrices for g and h
-/

/-! # Facets joint only if: frame null

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf rk vf_univ face_rk_lt isFace_vf vf_empty rk_univ)

open PT4.Au (Fl)

open PT4.Jc

open PT4.Jl PT4.Dm PT4.Fp PT4.Jf PT4.Mf

open PT4.Ari (Basic)

open PT4Fin (Eh hom)

section one

variable {U V : Type} [Fintype U]

theorem vf_ve0 (w : U → Fin 4 → ℝ) : Vf (fun u => ve (w u)) ∅ := (vf_ve w _).2 ((isFace_vf w _).2 (vf_empty w))

theorem rk_ve {w : U → Fin 4 → ℝ} (hw : PU6.IsPolytope w) : rk (fun u => ve (w u)) Set.univ = 5 := by
  refine Eq.trans ?_ (rk_univ hw)
  have e : (fun u => ve (w u)) '' Set.univ = J5 '' (PT4Fin.hom w '' Set.univ) := by
    rw [Set.image_image]; exact Set.image_congr fun u _ => (j5_ve w u).symm
  unfold rk
  rw [e, show (J5 : Eh 4 → EV 5) = ⇑(J5.toLinearMap) from rfl, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq J5 _

theorem cor_flag' {w : U → Fin 4 → ℝ} (hw : PU6.IsPolytope w) {e : V → U} (inj : Function.Injective e) (hF : PU6.IsFace w (Set.range e)) {u : U} (hu : u ∉ Set.range e) {L : Set (Set V)} (hL : ∀ Z ∈ L, PU6.IsFace w (e '' Z))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) :
    ∃ f, Fl (fun u => ve (w u)) 5 f ∧ f 0 = ∅ ∧ f 1 = {e a} ∧ f 4 = Set.range e ∧ e a ∈ f 1 ∧ e b ∈ f 2 ∧ e b ∉ f 1 ∧ e c ∈ f 3 ∧ e c ∉ f 2 ∧ e d ∈ f 4 ∧ e d ∉ f 3 ∧ u ∉ f 4 := by
  have ab : e a ≠ e b := fun q => C.eb.1 (inj q).symm
  have ac : e a ≠ e c := fun q => C.ec.1 (inj q).symm
  have bc : e b ≠ e c := fun q => C.bc (inj q)
  have dA : e d ∉ e '' A.1 := by
    rintro ⟨v, hv, q⟩
    have hv : d ∈ A.1 := inj q ▸ hv
    rcases C.inA d C.ed hv with h | h
    exacts [C.bd h.symm, C.cd h.symm]
  have eAB : e '' A.1 ∩ e '' B.1 = {e a, e b} := by
    ext v; constructor
    · rintro ⟨⟨v, h1, rfl⟩, ⟨v', h2, q⟩⟩
      have h2 : v ∈ B.1 := inj q ▸ h2
      rcases C.eb.2 v (fun f g g' => by rcases C.two f g g' with r | r <;> rw [r]; exacts [h1, h2]) with r | r
      · exact .inl (by rw [r])
      · exact .inr (by rw [r]; rfl)
    · rintro (rfl | rfl)
      exacts [⟨⟨a, C.Aa, rfl⟩, ⟨a, C.Ba, rfl⟩⟩, ⟨⟨b, C.Ab, rfl⟩, ⟨b, C.Bb, rfl⟩⟩]
  have fA := hL _ A.2.1
  have fB := hL _ B.2.1
  have fe : PU6.IsFace w {e a, e b} := by
    rw [← vf_ve] at fA fB ⊢; rw [← eAB]; exact vf_inter fA fB
  let f : ℕ → Set U := fun i => match i with
    | 0 => ∅ | 1 => {e a} | 2 => {e a, e b} | 3 => e '' A.1 | 4 => Set.range e | _ => Set.univ
  have b1 : e b ∉ ({e a} : Set U) := fun q => ab q.symm
  have c2 : e c ∉ ({e a, e b} : Set U) := by rintro (q | q); exacts [ac q.symm, bc q.symm]
  have s1 : ({e a} : Set U) ⊆ {e a, e b} := fun v hv => .inl hv
  refine ⟨f, chn_fl (rk_ve hw) (fun i hi => ?_) (fun i hi => ?_), rfl, rfl, rfl, rfl, .inr rfl, b1, ⟨c, C.Ac, rfl⟩, c2, ⟨d, rfl⟩, dA, hu⟩
  · match i, hi with
    | 0, _ => exact ⟨vf_ve0 w, Set.empty_ssubset.2 (Set.singleton_nonempty _)⟩
    | 1, _ => exact ⟨(vf_ve w _).2 (PT4Fin.face_vertex w hw.2 _), (Set.ssubset_iff_of_subset s1).2 ⟨e b, .inr rfl, b1⟩⟩
    | 2, _ => exact ⟨(vf_ve w _).2 fe, (Set.ssubset_iff_of_subset (by rintro _ (rfl | rfl); exacts [⟨a, C.Aa, rfl⟩, ⟨b, C.Ab, rfl⟩])).2 ⟨e c, ⟨c, C.Ac, rfl⟩, c2⟩⟩
    | 3, _ => exact ⟨(vf_ve w _).2 fA, (Set.ssubset_iff_of_subset (Set.image_subset_range _ _)).2 ⟨e d, ⟨d, rfl⟩, dA⟩⟩
    | 4, _ => exact ⟨(vf_ve w _).2 hF, (Set.ssubset_iff_of_subset (Set.subset_univ _)).2 ⟨u, trivial, hu⟩⟩
  · match i, hi with
    | i + 5, _ => rfl

end one

section fam

variable {S : Type} {U J : Type} [Fintype U] [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- a form that is zero on the vertices of the facet j is a multiple of the facet form -/
theorem dot_mult {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {g : V → EV 5} {g' : V' → EV 5} {l1 l2 : EV 5} (K : Fac3 L g) (P : Pos2 g g' l1 l2) (v1 : V') {n : EV 5} (h : ∀ v, n ⬝ᵥ g v = 0) : ∃ c : ℝ, ∀ z, n ⬝ᵥ z = c * (l2 ⬝ᵥ z) := by
  obtain ⟨c, hc⟩ := mult K P v1 (ψ := vd n) h
  exact ⟨c, fun z => congrArg (fun φ : Dual ℝ (EV 5) => φ z) hc⟩

theorem ctr_dot (n : EV 5) (l : J → EV 5) (g : ∀ j, V j → EV 5) (j : J) : n ⬝ᵥ ctr l g j = (Fintype.card (V j) : ℝ)⁻¹ * ∑ v, (sgm l ⬝ᵥ g j v)⁻¹ * (n ⬝ᵥ g j v) := by
  unfold ctr
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by unfold nr; rw [dotProduct_smul, smul_eq_mul]

theorem pM_dot (n : EV 5) (l : J → EV 5) (g : ∀ j, V j → EV 5) : n ⬝ᵥ pM l g = (Fintype.card J : ℝ)⁻¹ * ∑ j, n ⬝ᵥ ctr l g j := by
  unfold pM; rw [dotProduct_smul, smul_eq_mul, dotProduct_sum]

theorem joint_null [Nonempty S] {G : Set (I × S → ℝ)} (hG : KCls G) {Q : S → U → Fin 4 → ℝ} (hQ : ∀ u, VF (bc G) fun y => ve (Q y u)) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U))
    {L : ∀ j, Set (Set (V j))} {e : ∀ j, V j → U} (ie : ∀ j, Function.Injective (e j)) (hd : ∀ i j, i ≠ j → ∀ v v', e i v ≠ e j v') (hF : ∀ y j, PU6.IsFace (Q y) (Set.range (e j))) (K : ∀ y j, Fac3 (L j) fun v => ve (Q y (e j v)))
    (J2 : 2 ≤ Fintype.card J) (j0 : J) {l : J → S → EV 5} (hl : ∀ j, VF (bc G) (l j)) (P : ∀ y, PosM (fun j v => ve (Q y (e j v))) fun j => l j y)
    {a b c d : ∀ j, V j} {B B' : ∀ j, Ft (L j)} (C : ∀ j, Cor (fun (f : Ft (L j)) v => v ∈ f.1) (a j) (b j) (c j) (d j) (B j) (B' j)) :
    ∃ A : J → S → M4, (∀ y j n, mM (fun j => l j y) (fun j v => ve (Q y (e j v))) a b c d j n = ∑ i, A j y i n • mM (fun j => l j y) (fun j v => ve (Q y (e j v))) a b c d j0 i) ∧ NullW j0 G A := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty S›
  have hB := hG.toHCls.bc
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => by
    have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
    exact exists_ne j
  let x : S → U → EV 5 := fun y u => ve (Q y u)
  let g : S → ∀ j, V j → EV 5 := fun y j v => x y (e j v)
  have P2 : ∀ y i j, i ≠ j → Pos2 (g y j) (g y i) (l i y) (l j y) := fun y i j h => ⟨(P y).p i j h, (P y).z j, (P y).z i, (P y).p j i h.symm⟩
  -- the given forms are the facet forms
  have lf : ∀ y j, (∀ u ∈ Set.range (e j), l j y ⬝ᵥ x y u = 0) ∧ ∀ u, u ∉ Set.range (e j) → 0 < l j y ⬝ᵥ x y u := fun y j => by
    obtain ⟨n, n1, n2⟩ := vf_dot.1 ((vf_ve _ _).2 (hF y j))
    obtain ⟨i, hi⟩ := oth j
    have p2 : Pos2 (g y j) (g y i) (l i y) n := ⟨(P2 y i j hi).a1, fun v => n1 _ ⟨v, rfl⟩, (P2 y i j hi).b1, fun v => n2 _ fun ⟨v', q⟩ => hd _ _ hi.symm v' v q⟩
    obtain ⟨c, hc⟩ := dot_mult (K y j) p2 (a i) (n := l j y) ((P y).z j)
    have c0 : 0 < c := by
      have h1 := (P y).p j i hi.symm (a i)
      rw [hc] at h1
      exact (pos_iff_pos_of_mul_pos h1).2 (p2.b2 (a i))
    exact ⟨by rintro _ ⟨v, rfl⟩; exact (P y).z j v, fun u hu => by rw [hc]; exact mul_pos c0 (n2 u hu)⟩
  let sg : S → EV 5 := fun y => sgm fun j => l j y
  have sgd : ∀ y z, sg y ⬝ᵥ z = ∑ j, l j y ⬝ᵥ z := fun y z => sum_dotProduct _ _ _
  have ln : ∀ y j u, 0 ≤ l j y ⬝ᵥ x y u := fun y j u => by
    by_cases h : u ∈ Set.range (e j)
    exacts [((lf y j).1 u h).ge, ((lf y j).2 u h).le]
  have sx : ∀ y u, 0 < sg y ⬝ᵥ x y u := fun y u => by
    rw [sgd]
    obtain ⟨i, hi⟩ := oth j0
    refine Finset.sum_pos' (fun j _ => ln y j u) ?_
    by_cases h : u ∈ Set.range (e i)
    · exact ⟨j0, Finset.mem_univ _, (lf y j0).2 u fun ⟨v, q⟩ => by obtain ⟨v', q'⟩ := h; exact hd _ _ hi v' v (q'.trans q.symm)⟩
    · exact ⟨i, Finset.mem_univ _, (lf y i).2 u h⟩
  have cv : ∀ j, (0 : ℝ) < (Fintype.card (V j) : ℝ)⁻¹ := fun j => inv_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨a j⟩)
  have cj : (0 : ℝ) < (Fintype.card J : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (by omega : 0 < Fintype.card J))
  let ct : J → S → EV 5 := fun j y => ctr (fun j => l j y) (g y) j
  let p : S → EV 5 := fun y => pM (fun j => l j y) (g y)
  have tn : ∀ y (n : EV 5) j, NN (x y) n → ∀ v, 0 ≤ (sg y ⬝ᵥ g y j v)⁻¹ * (n ⬝ᵥ g y j v) := fun y n j hn v => mul_nonneg (inv_pos.2 (sx y _)).le (hn _)
  have sc : ∀ j y, sg y ⬝ᵥ ct j y = 1 := fun j y => by
    show sg y ⬝ᵥ ctr _ _ _ = 1
    rw [ctr_dot, Finset.sum_congr rfl fun v _ => inv_mul_cancel₀ (sx y (e j v)).ne', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (inv_pos.1 (cv j)).ne']
  have nc : ∀ j y n, NN (x y) n → 0 ≤ n ⬝ᵥ ct j y ∧ (n ⬝ᵥ ct j y = 0 → ∀ u ∈ Set.range (e j), n ⬝ᵥ x y u = 0) := fun j y n hn => by
    show 0 ≤ n ⬝ᵥ ctr _ _ _ ∧ (n ⬝ᵥ ctr _ _ _ = 0 → _)
    rw [ctr_dot]
    refine ⟨mul_nonneg (cv j).le (Finset.sum_nonneg fun v _ => tn y n j hn v), fun h => ?_⟩
    rintro _ ⟨v, rfl⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => tn y n j hn v).1 ((mul_eq_zero.1 h).resolve_left (cv j).ne') v (Finset.mem_univ v)
    exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (sx y (e j v))).ne'
  have zc : ∀ j y n, (∀ u ∈ Set.range (e j), n ⬝ᵥ x y u = 0) → n ⬝ᵥ ct j y = 0 := fun j y n h => by
    show n ⬝ᵥ ctr _ _ _ = 0
    rw [ctr_dot, Finset.sum_eq_zero fun v _ => by show _ * (n ⬝ᵥ x y (e j v)) = 0; rw [h _ ⟨v, rfl⟩, mul_zero], mul_zero]
  have pp : ∀ y n, NN (x y) n → (∃ u, 0 < n ⬝ᵥ x y u) → 0 < n ⬝ᵥ p y := fun y n hn ⟨u, hu⟩ => by
    show 0 < n ⬝ᵥ pM _ _
    rw [pM_dot]
    refine mul_pos cj (lt_of_le_of_ne (Finset.sum_nonneg fun j _ => (nc j y n hn).1) fun q => ?_)
    have z := fun j => (nc j y n hn).2 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => (nc j y n hn).1).1 q.symm j (Finset.mem_univ j))
    obtain ⟨i, hi⟩ := oth j0
    obtain ⟨c, hc⟩ := dot_mult (K y j0) (P2 y i j0 hi) (a i) (n := n) fun v => z j0 _ ⟨v, rfl⟩
    have h1 : n ⬝ᵥ x y (e i (a i)) = 0 := z i _ ⟨a i, rfl⟩
    have h2 : c = 0 := by
      have := hc (x y (e i (a i)))
      rw [h1] at this
      exact (mul_eq_zero.1 this.symm).resolve_right ((P2 y i j0 hi).b2 (a i)).ne'
    rw [hc, h2, zero_mul] at hu; exact lt_irrefl _ hu
  have sp : ∀ y, sg y ⬝ᵥ p y = 1 := fun y => by
    show sg y ⬝ᵥ pM _ _ = 1
    rw [pM_dot, Finset.sum_congr rfl fun j _ => sc j y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (inv_pos.1 cj).ne']
  have cs : VF (bc G) sg := fun i => by
    have := CV.sum hB (u := l) hl i
    exact this
  have cn : ∀ n : ℕ, (fun _ : S => ((n : ℝ))⁻¹) ∈ bc G := fun n => hB.con _ (by simpa using (isAlgebraic_algebraMap (A := ℝ) ((n : ℚ)⁻¹)))
  have cc : ∀ j, VF (bc G) (ct j) := fun j => CV.smul hB (cn _) (CV.sum hB fun v => CV.smul hB (hB.inv _ (CV.dot hB cs (hQ (e j v))) fun y => (sx y _).ne') (hQ (e j v)))
  have cp : VF (bc G) p := CV.smul hB (cn _) (CV.sum hB cc)
  have hV : ∀ y Z, Vf (x y) Z ↔ Vf (x y0) Z := fun y Z => by
    have := hC y y0 Z
    rw [show (Equiv.refl U) '' Z = Z by simp] at this
    exact (vf_ve _ _).trans (this.trans (vf_ve _ _).symm)
  have fl : ∀ j, ∃ f, Fl (x y0) 5 f ∧ f 0 = ∅ ∧ f 1 = {e j (a j)} ∧ f 4 = Set.range (e j) ∧ e j (a j) ∈ f 1 ∧ e j (b j) ∈ f 2 ∧ e j (b j) ∉ f 1 ∧ e j (c j) ∈ f 3 ∧ e j (c j) ∉ f 2 ∧ e j (d j) ∈ f 4 ∧ e j (d j) ∉ f 3 := fun j => by
    obtain ⟨i, hi⟩ := oth j
    obtain ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := cor_flag' (hP y0) (ie j) (hF y0 j) (u := e i (a i)) (fun ⟨v, q⟩ => hd _ _ hi.symm v _ q) (fun Z hZ => (fc_im (ie j) (hF y0 j) Z).1 (((K y0 j).ls Z).2 hZ)) (C j)
    exact ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  choose f f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 using fl
  have D : TD G sg p x (x y0) (fun j => Set.range (e j)) ct f j0 (e j0 (a j0)) (e j0 (b j0)) (e j0 (c j0)) :=
    ⟨hQ, hV, vf_ve0 _, rk_ve (hP y0), cs, sx, pp, cc, sc, nc, zc, fun i j h => Set.disjoint_left.2 (by rintro _ ⟨v, rfl⟩ ⟨v', q⟩; exact hd i j h v v' q.symm), f1, f2, f4, f3 j0, f6 j0, f7 j0, f8 j0, f9 j0⟩
  obtain ⟨A, h1, h2⟩ := TD.core (ca := fun j => e j (a j)) (cb := fun j => e j (b j)) (cc := fun j => e j (c j)) (cd := fun j => e j (d j)) hG D cp sp fun j => ⟨⟨f5 j, f6 j, f7 j⟩, ⟨f8 j, f9 j⟩, f10 j, f11 j⟩
  have em : ∀ y j n, mM (fun j => l j y) (g y) a b c d j n = Mc sg p x ct (fun j => e j (a j)) (fun j => e j (b j)) (fun j => e j (c j)) (fun j => e j (d j)) j y n := fun y j n => by
    fin_cases n <;> rfl
  refine ⟨A, fun y j n => (em y j n).trans ((h1 y j n).trans (Finset.sum_congr rfl fun i _ => by rw [em])), h2⟩

/-- forms in the class -/
theorem forms_cls {F : Set (S → ℝ)} (hB : FunCls F) (J2 : 2 ≤ Fintype.card J) {L : ∀ j, Set (Set (V j))} {g : S → ∀ j, V j → EV 5} (gr : ∀ j v, CV F fun y => g y j v) (K : ∀ y j, Fac3 (L j) (g y j)) (P : ∀ y, ∃ l, PosM (g y) l) (ne : ∀ j, Nonempty (V j)) :
    ∃ l : J → S → EV 5, (∀ j, CV F (l j)) ∧ ∀ y, PosM (g y) fun j => l j y := by
  have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
  choose o ho using fun j : J => exists_ne j
  have P2 : ∀ {y l} (_ : PosM (g y) l) i j, i ≠ j → Pos2 (g y j) (g y i) (l i) (l j) := fun P i j h => ⟨P.p i j h, P.z j, P.z i, P.p j i h.symm⟩
  choose l l1 l2 using fun j => form_ex hB (gr j) (gr (o j)) (fun y => K y j) (fun y => K y (o j)) (fun y => by obtain ⟨m, hm⟩ := P y; exact ⟨_, _, P2 hm _ _ (ho j)⟩) (Classical.arbitrary (V (o j)))
  refine ⟨l, l1, fun y => ⟨fun j => (l2 j y).1, fun i j ij v => ?_⟩⟩
  obtain ⟨m, hm⟩ := P y
  let v1 := Classical.arbitrary (V (o i))
  obtain ⟨c, hc⟩ := dot_mult (K y i) (P2 hm _ _ (ho i)) v1 (n := l i y) (l2 i y).1
  have c0 : 0 < c := by
    have h1 := (l2 i y).2 v1
    rw [hc] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 ((P2 hm _ _ (ho i)).b2 v1)
  rw [hc]; exact mul_pos c0 (hm.p i j ij v)

end fam

section cmp

variable {S : Type} {J : Type} [Fintype J] {V : J → Type} [∀ j, Fintype (V j)]

/-- a linear map that carries the form m to beta l and h v to k g v carries the normalized vectors to beta times the normalized vectors -/
theorem nr_lin {V : Type} {g h : V → EV 5} {T : EV 5 →ₗ[ℝ] EV 5} {l m : EV 5} {β : ℝ} (b0 : β ≠ 0) (hT : ∀ z, l ⬝ᵥ T z = β * (m ⬝ᵥ z)) {v : V} {k : ℝ} (k0 : 0 < k) (e : T (h v) = k • g v) (h0 : m ⬝ᵥ h v ≠ 0) : T (nr m h v) = β • nr l g v := by
  have q := hT (h v)
  rw [e, dotProduct_smul, smul_eq_mul] at q
  have q1 : l ⬝ᵥ g v ≠ 0 := fun z => by rw [z, mul_zero] at q; exact mul_ne_zero b0 h0 q.symm
  unfold nr
  rw [map_smul, e, smul_smul, smul_smul]
  congr 1
  have := k0.ne'
  field_simp
  linarith

/-- the quotient of the factors is in the class -/
theorem quot_cls {F : Set (S → ℝ)} [Nonempty S] (hF : FunCls F) {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g h : S → V → EV 5} {g' h' : S → V' → EV 5} (gr : ∀ v, CV F fun y => g y v) (gr' : ∀ v, CV F fun y => g' y v) (hr : ∀ v, CV F fun y => h y v) (hr' : ∀ v, CV F fun y => h' y v)
    (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (Kh : ∀ y, Fac3 L (h y)) (Kh' : ∀ y, Fac3 L' (h' y)) {l1 l2 m1 m2 : S → EV 5} (r1 : CV F l1) (r2 : CV F l2) (s1 : CV F m1) (s2 : CV F m2) (P : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) (Ph : ∀ y, Pos2 (h y) (h' y) (m1 y) (m2 y))
    {T : S → EV 5 →ₗ[ℝ] EV 5} {k : S → V → ℝ} {k' : S → V' → ℝ} (k0 : ∀ y v, 0 < k y v) (k1 : ∀ y v, 0 < k' y v) (e : ∀ y v, T y (h y v) = k y v • g y v) (e' : ∀ y v, T y (h' y v) = k' y v • g' y v)
    {α β : S → ℝ} (a0 : ∀ y, 0 < α y) (b0 : ∀ y, 0 < β y) (ha : ∀ y z, l2 y ⬝ᵥ T y z = α y * (m2 y ⬝ᵥ z)) (hb : ∀ y z, l1 y ⬝ᵥ T y z = β y * (m1 y ⬝ᵥ z)) : ∃ c ∈ F, ∀ y, β y = c y * α y := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  obtain ⟨v0⟩ := fac_ne' (K y0)
  obtain ⟨v1⟩ := fac_ne' (K' y0)
  obtain ⟨a, b, c, d, A, B, C⟩ := crn_ex (K y0) (P y0) v1
  obtain ⟨a', b', c', d', A', B', C'⟩ := crn_ex (K' y0) (P y0).symm v0
  obtain ⟨N, n1, -, hN⟩ := frm_rel hF gr gr' K K' r1 r2 P C C'
  obtain ⟨M, m1', m2', hM⟩ := frm_rel hF hr hr' Kh Kh' s1 s2 Ph C C'
  have sm : ∀ y, N y = ((α y)⁻¹ * β y) • M y := fun y => by
    refine frm_uniq (K y) (P y) C v1 (hN y) fun j => ?_
    have h1 := fun v => nr_lin (b0 y).ne' (hb y) (k0 y v) (e y v) ((Ph y).a1 v).ne'
    have h2 := fun v => nr_lin (a0 y).ne' (ha y) (k1 y v) (e' y v) ((Ph y).b2 v).ne'
    have := congrArg (T y) (hM y j)
    rw [frm_T h2, map_sum] at this
    simp only [map_smul, frm_T h1] at this
    have q : frm (l2 y) (g' y) a' b' c' d' j = (α y)⁻¹ • (α y • frm (l2 y) (g' y) a' b' c' d' j) := by rw [smul_smul, inv_mul_cancel₀ (a0 y).ne', one_smul]
    rw [q, this, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]; congr 1; ring
  have qF : ∀ {X Y : S → Matrix (Fin 3) (Fin 3) ℝ}, (∀ i j, (fun y => X y i j) ∈ F) → (∀ i j, (fun y => Y y i j) ∈ F) → (fun y => ∑ i, ∑ j, X y i j * Y y i j) ∈ F := fun {X Y} hX hY =>
    cls_sum hF Finset.univ (fun i y => ∑ j, X y i j * Y y i j) fun i _ => cls_sum hF Finset.univ (fun j y => X y i j * Y y i j) fun j _ => hF.mul _ (hX i j) _ (hY i j)
  have qp : ∀ y, ∑ i, ∑ j, M y i j * M y i j ≠ 0 := fun y z0 => m2' y (by
    have nn : ∀ i, 0 ≤ ∑ j, M y i j * M y i j := fun i => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have : M y = 0 := by
      ext i j
      have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 z0 i (Finset.mem_univ _)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 a j (Finset.mem_univ _))
    rw [this]; simp)
  refine ⟨_, hF.mul _ (qF n1 m1') _ (hF.inv _ (qF m1' m1') qp), fun y => ?_⟩
  have : ∑ i, ∑ j, N y i j * M y i j = ((α y)⁻¹ * β y) * ∑ i, ∑ j, M y i j * M y i j := by
    simp only [sm y, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  beta_reduce
  rw [this, mul_assoc _ _ (_)⁻¹, mul_inv_cancel₀ (qp y), mul_one, mul_comm, ← mul_assoc, mul_inv_cancel₀ (a0 y).ne', one_mul]

/-- equal matrices for g and h -/
theorem mM_lin {g h : ∀ j, V j → EV 5} {T : EV 5 →ₗ[ℝ] EV 5} {l m : J → EV 5} {β : ℝ} (b0 : β ≠ 0) (hT : ∀ j z, l j ⬝ᵥ T z = β * (m j ⬝ᵥ z)) {k : ∀ j, V j → ℝ} (k0 : ∀ j v, 0 < k j v) (e : ∀ j v, T (h j v) = k j v • g j v) (h0 : ∀ j v, sgm m ⬝ᵥ h j v ≠ 0) (a b c d : ∀ j, V j) (j : J) (n : Fin 4) :
    T (mM m h a b c d j n) = β • mM l g a b c d j n := by
  have hs : ∀ z, sgm l ⬝ᵥ T z = β * (sgm m ⬝ᵥ z) := fun z => by
    unfold sgm; rw [sum_dotProduct, sum_dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hT j z
  have nn := fun j v => nr_lin b0 hs (k0 j v) (e j v) (h0 j v)
  have cc : ∀ j, T (ctr m h j) = β • ctr l g j := fun j => by
    unfold ctr; rw [map_smul, map_sum, Finset.sum_congr rfl fun v _ => nn j v, ← Finset.smul_sum, smul_comm]
  have pp : T (pM m h) = β • pM l g := by
    unfold pM; rw [map_smul, map_sum, Finset.sum_congr rfl fun j _ => cc j, ← Finset.smul_sum, smul_comm]
  refine Fin.cases ?_ (fun n => ?_) n
  · show T (ctr m h j - pM m h) = β • (ctr l g j - pM l g); rw [map_sub, cc, pp, smul_sub]
  · exact frm_T (nn j) _ _ _ _ n

end cmp

/-! ## 3. The end theorem -/
theorem cdt_kcls {k : Type} [Finite k] (S : Set (k → ℝ)) : KCls (CDT S) := by
  have re : ∀ (ρ : I → I) (_ : Continuous ρ) {ρ' : (k ⊕ Unit → ℝ) → ℝ} (_ : DF ρ') (_ : ∀ (t : I) (y : k → ℝ), ρ' (Sum.elim y fun _ => t.1) = (ρ t).1), ∀ g ∈ CDT S, (fun z : I × S => g (ρ z.1, z.2)) ∈ CDT S := by
    rintro ρ cρ ρ' d1 d2 g ⟨c, f, f1, f2⟩
    refine ⟨c.comp ((cρ.comp continuous_fst).prodMk continuous_snd), _, f1.comp (f := Sum.elim (fun i z => z (.inl i)) fun _ z => ρ' z) (by rintro (i | i); exacts [DF.crd _, d1]), fun x => ?_⟩
    refine Eq.trans (congrArg f (funext fun i => ?_)) (f2 (ρ x.1, x.2))
    rcases i with i | i; exacts [rfl, d2 _ _]
  have t : DF fun z : k ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
  exact { cls := cdt_cls S
          tm := cdt_tm S
          sy := re unitInterval.symm unitInterval.continuous_symm ((DF.rat 1).sub t) fun t y => by simp
          a0 := re (fun _ => 0) continuous_const (DF.rat 0) fun t y => by simp
          r0 := re ph0 (Continuous.subtype_mk (by fun_prop) _) ((DF.rat 1).min ((DF.rat 2).mul t)) fun t y => by simp [ph0]
          r1 := re ph1 (Continuous.subtype_mk (by fun_prop) _) ((DF.rat 0).max (((DF.rat 2).mul t).sub (DF.rat 1))) fun t y => by simp [ph1] }

/-- **THEOREM 2 (a) FOR m FACETS, EVERY S** -/
theorem onlyIfM : OnlyIfM := by
  classical
  intro s _ E H hne J _ j0 V _ L g J2 gr K _ R
  obtain ⟨U, fU, Q, e, s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, q4, q5, q7⟩ := R
  have : Nonempty (Basic E1 H1) := ⟨θ.symm ⟨_, hne.some_mem⟩⟩
  have jo : ∀ y, JointM (g y) (Q y) e := fun y => by
    obtain ⟨Θ, -, t1, t2⟩ := q7 y
    let w : PT4.G.Real (Q y) := ⟨Q y, q2 y, q3 y y⟩
    have := t2 w
    rwa [(t1 w y).2 (PT4.G.proj_refl _)] at this
  -- everything over the model
  let S1 := Basic E1 H1
  let F := CD (Basic E1 H1)
  have hF : FunCls F := cd_cls _
  let x : S1 → ∀ j, V j → EV 5 := fun y j v => ve (Q (θ y) (e j v))
  have jT : ∀ y : S1, ∃ (T : EV 5 ≃ₗ[ℝ] EV 5) (k : ∀ j, V j → ℝ), ∀ j v, 0 < k j v ∧ T (x y j v) = k j v • g (θ y) j v := fun y => by
    obtain ⟨T, k, a⟩ := jo (θ y)
    exact ⟨Jh.trans T, k, fun j v => ⟨(a j v).1, by rw [LinearEquiv.trans_apply]; show T (Jh (ve _)) = _; rw [Jh_ve]; exact (a j v).2⟩⟩
  choose T k hT using jT
  have k0 := fun y j v => (hT y j v).1
  have eT := fun y j v => (hT y j v).2
  have fF : ∀ y j, PU6.IsFace (Q y) (Set.range (e j)) := fun y j => (q4 y j).1
  have oth : ∀ j : J, ∃ i, i ≠ j := fun j => by
    have : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.1 J2
    exact exists_ne j
  have Kh : ∀ y j, Fac3 (L j) (x y j) := fun y j => by
    obtain ⟨i, hi⟩ := oth j
    exact (fac_ve (q2 _) (i1 j) (i1 i) (i2 j i hi.symm) (q4 _ j) (q4 _ i) (fun Z => (fc_im (i1 j) (fF _ j) Z).trans (q5 _ j Z)) fun Z => (fc_im (i1 i) (fF _ i) Z).trans (q5 _ i Z)).1
  have xr : ∀ u, CV F fun y => ve (Q (θ y) u) := fun u i => by
    fin_cases i
    exacts [cls_one hF, expl_cd (.reg (q1 u 0)), expl_cd (.reg (q1 u 1)), expl_cd (.reg (q1 u 2)), expl_cd (.reg (q1 u 3))]
  have gr' : ∀ j v, CV F fun y => g (θ y) j v := fun j v a => expl_cd (.reg (Reg.pullM mo (gr j v a)))
  -- the forms
  have Px : ∀ y, ∃ l, PosM (x y) l := fun y => by
    choose n n1 n2 using fun j => vf_dot.1 ((vf_ve _ _).2 (fF (θ y) j))
    exact ⟨n, fun j v => n1 j _ ⟨v, rfl⟩, fun i j ij v => n2 i _ fun ⟨v', q⟩ => i2 i j ij v' v q⟩
  have Pg : ∀ y, ∃ l, PosM (g (θ y)) l := fun y => by
    obtain ⟨n, hn⟩ := Px y
    let l : J → EV 5 := fun j => (dotProductEquiv ℝ (Fin 5)).symm ((vd (n j)).comp (T y).symm.toLinearMap)
    have hl : ∀ j z, l j ⬝ᵥ T y z = n j ⬝ᵥ z := fun j z => by
      have := congrArg (fun φ : Dual ℝ (EV 5) => φ (T y z)) ((dotProductEquiv ℝ (Fin 5)).apply_symm_apply ((vd (n j)).comp (T y).symm.toLinearMap))
      refine Eq.trans this ?_
      show n j ⬝ᵥ (T y).symm (T y z) = _
      rw [LinearEquiv.symm_apply_apply]
    have hv : ∀ i j v, k y j v * (l i ⬝ᵥ g (θ y) j v) = n i ⬝ᵥ x y j v := fun i j v => by rw [← hl, eT, dotProduct_smul, smul_eq_mul]
    refine ⟨l, fun j v => ?_, fun i j ij v => ?_⟩
    · have := hv j j v; rw [hn.z] at this; exact (mul_eq_zero.1 this).resolve_left (k0 y j v).ne'
    · have := hn.p i j ij v; rw [← hv] at this; exact (pos_iff_pos_of_mul_pos this).1 (k0 y j v)
  let y0 : S1 := Classical.arbitrary _
  have ne : ∀ j, Nonempty (V j) := fun j => fac_ne' (Kh y0 j)
  obtain ⟨l, l1, l2⟩ := forms_cls hF J2 gr' (fun y => K (θ y)) Pg ne
  obtain ⟨m, m1, m2⟩ := forms_cls hF J2 (fun j v => xr (e j v)) Kh Px ne
  have P2 : ∀ {h : ∀ j, V j → EV 5} {l} (_ : PosM h l) i j, i ≠ j → Pos2 (h j) (h i) (l i) (l j) := fun P i j h => ⟨P.p i j h, P.z j, P.z i, P.p j i h.symm⟩
  have hβ : ∀ j y, ∃ β : ℝ, 0 < β ∧ ∀ z, l j y ⬝ᵥ T y z = β * (m j y ⬝ᵥ z) := fun j y => by
    obtain ⟨i, hi⟩ := oth j
    let v1 := Classical.arbitrary (V i)
    let n : EV 5 := (dotProductEquiv ℝ (Fin 5)).symm ((vd (l j y)).comp (T y).toLinearMap)
    have hn : ∀ z, n ⬝ᵥ z = l j y ⬝ᵥ T y z := fun z => congrArg (fun φ : Dual ℝ (EV 5) => φ z) ((dotProductEquiv ℝ (Fin 5)).apply_symm_apply ((vd (l j y)).comp (T y).toLinearMap))
    obtain ⟨β, hb⟩ := dot_mult (Kh y j) (P2 (m2 y) _ _ hi) v1 (n := n) fun v => by rw [hn, eT, dotProduct_smul, (l2 y).z, smul_zero]
    refine ⟨β, ?_, fun z => by rw [← hn, hb]⟩
    have h1 : 0 < l j y ⬝ᵥ T y (x y i v1) := by rw [eT, dotProduct_smul]; exact mul_pos (k0 y i v1) ((l2 y).p j i hi.symm v1)
    rw [← hn, hb] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 ((m2 y).p j i hi.symm v1)
  choose β b0 hb using hβ
  have hc : ∀ j, ∃ c ∈ F, ∀ y, β j y = c y * β j0 y := fun j => by
    by_cases h : j = j0
    · subst h; exact ⟨fun _ => 1, cls_one hF, fun y => (one_mul _).symm⟩
    · exact quot_cls (T := fun y => (T y).toLinearMap) hF (gr' j0) (gr' j) (fun v => xr (e j0 v)) (fun v => xr (e j v)) (fun y => K _ j0) (fun y => K _ j) (fun y => Kh y j0) (fun y => Kh y j) (l1 j) (l1 j0) (m1 j) (m1 j0) (fun y => P2 (l2 y) _ _ h) (fun y => P2 (m2 y) _ _ h) (fun y => k0 y j0) (fun y => k0 y j) (fun y => eT y j0) (fun y => eT y j) (b0 j0) (b0 j) (hb j0) (hb j)
  choose c cF cb using hc
  have c0 : ∀ j y, 0 < c j y := fun j y => (pos_iff_pos_of_mul_pos (cb j y ▸ b0 j y)).2 (b0 j0 y)
  let m' : J → S1 → EV 5 := fun j y => c j y • m j y
  have m1' : ∀ j, CV F (m' j) := fun j => CV.smul hF (cF j) (m1 j)
  have m2' : ∀ y, PosM (x y) fun j => m' j y := fun y => ⟨fun j v => by show (c j y • m j y) ⬝ᵥ _ = 0; rw [smul_dotProduct, (m2 y).z, smul_zero], fun i j ij v => by show 0 < (c i y • m i y) ⬝ᵥ _; rw [smul_dotProduct]; exact mul_pos (c0 i y) ((m2 y).p i j ij v)⟩
  have hb' : ∀ y j z, l j y ⬝ᵥ T y z = β j0 y * (m' j y ⬝ᵥ z) := fun y j z => by
    show _ = _ * ((c j y • m j y) ⬝ᵥ z)
    rw [hb, cb, smul_dotProduct, smul_eq_mul]; ring
  have co : ∀ j, ∃ (a b c d : V j) (B B' : Ft (L j)), Cor (fun (f : Ft (L j)) v => v ∈ f.1) a b c d B B' := fun j => by
    obtain ⟨i, hi⟩ := oth j
    exact crn_ex (Kh y0 j) (P2 (m2 y0) _ _ hi) (Classical.arbitrary (V i))
  choose ca cb' cc cd B B' C using co
  obtain ⟨A, A1, A2⟩ := joint_null (S := S1) (G := CDT (Basic E1 H1)) (cdt_kcls _) (Q := fun y => Q (θ y)) (fun u i => cdt_snd (xr u i)) (fun y => q2 _) (fun y y' => q3 _ _) i1 i2 (fun y => fF _) Kh J2 j0 (l := m') (fun j i => cdt_snd (m1' j i)) m2' C
  have sp : ∀ y j v, sgm (fun j => m' j y) ⬝ᵥ x y j v ≠ 0 := fun y j v => by
    obtain ⟨i, hi⟩ := oth j
    unfold sgm; rw [sum_dotProduct]
    refine (Finset.sum_pos' (fun i' _ => ?_) ⟨i, Finset.mem_univ _, (m2' y).p i j hi v⟩).ne'
    by_cases h : i' = j
    · subst h; exact ((m2' y).z i' v).ge
    · exact ((m2' y).p i' j h v).le
  have A3 : ∀ y j n, mM (fun j => l j y) (g (θ y)) ca cb' cc cd j n = ∑ i, A j y i n • mM (fun j => l j y) (g (θ y)) ca cb' cc cd j0 i := fun y j n => by
    have tr := mM_lin (T := (T y).toLinearMap) (b0 j0 y).ne' (hb' y) (k0 y) (eT y) (sp y) ca cb' cc cd
    have := congrArg (T y).toLinearMap (A1 y j n)
    rw [map_sum] at this
    simp only [map_smul] at this
    rw [show (T y).toLinearMap (mM (fun j => m' j y) (fun j v => ve (Q (θ y) (e j v))) ca cb' cc cd j n) = _ from tr j n] at this
    refine smul_right_injective _ (b0 j0 y).ne' ?_
    refine this.trans ?_
    beta_reduce
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (T y).toLinearMap (mM (fun j => m' j y) (fun j v => ve (Q (θ y) (e j v))) ca cb' cc cd j0 i) = _ from tr j0 i, smul_comm]
  -- the pull back
  obtain ⟨Kc, Ho, n1, n2, n3, n4, n5, n6⟩ := A2
  have sy := symm_cd θ mo
  unfold NullFrMG NFrM
  rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)]
  refine ⟨fun j y => l j (θ.symm y), ca, cb', cc, cd, B, B', fun j y => A j (θ.symm y), fun j i => cd_pullD (φ := fun y => θ.symm y) sy (l1 j i), fun y => ?_, C, fun y j n => ?_,
    Kc, fun j z => Ho j (z.1, θ.symm z.2), fun j a b => cdt_pullD (φ := fun y => θ.symm y) sy (n1 j a b), fun j z => n2 j _, fun z => n3 _, fun z => n4 _, fun j y => n5 j _, fun j y => n6 j _⟩
  · have := l2 (θ.symm y); rwa [θ.apply_symm_apply] at this
  · have := A3 (θ.symm y) j n; rwa [θ.apply_symm_apply] at this

end PT4.Jk

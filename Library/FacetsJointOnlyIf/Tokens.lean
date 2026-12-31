/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.FacetNull

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`KCls G`: a class of functions on [0,1] x S (`HCls`) that is also closed under the two reparametrizations t -> min(1, 2t) and t -> max(0, 2t - 1).

M points of the boundary of a family of 4-polytopes move to constant places, in a class of functions.

(1) Joining: g(min(1,2t)) + g'(max(0,2t-1)) - g(1). (2) Let n, n' be forms >= 0 on P_y, > 0 at p, n(u) = 0 < n(v), n'(v) = 0. If u - p = r (v - p), r > 0, then n gives r > 1 and n' gives r <= 1. If n(u) = n(v) = 0, then r = 1 and u = v.
(3) The points move one after the other. The point k goes from c_k to a vertex of F_k (form of F_k), then along edges of P (two adjacent flags have the same vertex, or two vertices of one edge: form of this edge), to the vertex a of F_i0, then on a segment to a + s (( b + c)/2 - a) (form of A), with s smaller than for the points that are there. All other points are positive on the form in use, because their faces have more vertices than an edge; on the last segment the points at rest in A are different points.
(4) At the end all points i ≠ i0 move together by the vector t (c_i0 - a). They stay in the hyperplane of F_i0, are different, and different from c_i0 by the form of A.

Notes on the statements. S is any type, no topology is used. No cited theorem, no triangulation, no isotopy extension.

=== STATEMENTS
* KCls, Hm, tokens : M points of the boundary of a family of 4-polytopes move to constant places, in a class of functions. `KCls G`: a class of functions on [0,1] x S (`HCls`) that is also closed under the two reparametrizations t -> min(1, 2t) and t -> max(0, 2t - 1).
* mv : One point moves on a segment in a face
* walk : One point goes from the centre of its facet along edges to the vertex a
* park : **the centres move into the 2-face of one facet, one after the other**
-/

/-! # Facets joint only if: tokens

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module

namespace PT4.Jk

open PT4.GConv (Vf rk face_rk_lt vf_univ)

open PT4.Au (Fl Adj flag_conn)

open PT4.Jc (FunCls)

open PT4.Jl (mem_congr cls_sub cls_dot cls_neg)

open PT4.Dm PT4.Fp

open PT4.Jo (Ok colM vf_form Chn flw seg dot_seg seg_zero seg_one fl_rank)

/-! ## 1. Joining homotopies end to end -/
def ph0 (t : I) : I := ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩

def ph1 (t : I) : I := ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩

theorem ph0_0 : ph0 0 = 0 := Subtype.ext (by simp [ph0])

theorem ph0_1 : ph0 1 = 1 := Subtype.ext (by simp [ph0])

theorem ph1_0 : ph1 0 = 0 := Subtype.ext (by simp [ph1])

theorem ph1_1 : ph1 1 = 1 := Subtype.ext (by simp [ph1]; norm_num)

theorem ph_or (t : I) : ph1 t = 0 ∨ ph0 t = 1 := by
  rcases le_total (t : ℝ) (1 / 2) with h | h
  · exact .inl (Subtype.ext (by show max 0 (2 * (t : ℝ) - 1) = 0; exact max_eq_left (by linarith)))
  · exact .inr (Subtype.ext (by show min 1 (2 * (t : ℝ)) = 1; exact min_eq_left (by linarith)))

variable {S : Type}

/-- a class with reparametrizations -/
structure KCls (G : Set (I × S → ℝ)) : Prop extends HCls G where
  r0 : ∀ g ∈ G, (fun z : I × S => g (ph0 z.1, z.2)) ∈ G
  r1 : ∀ g ∈ G, (fun z : I × S => g (ph1 z.1, z.2)) ∈ G

/-! ## 2. Two points of the boundary -/
def NM (p u v : EV 5) : Prop := ∀ r : ℝ, 0 < r → u - p ≠ r • (v - p)

theorem NM.symm {p u v : EV 5} (h : NM p u v) : NM p v u := fun r r0 e => h r⁻¹ (inv_pos.2 r0) (by rw [e, smul_smul, inv_mul_cancel₀ r0.ne', one_smul])

theorem nm_two {p u v n n' : EV 5} (h1 : n ⬝ᵥ u = 0) (h2 : 0 < n ⬝ᵥ v) (h3 : 0 < n ⬝ᵥ p) (h4 : n' ⬝ᵥ v = 0) (h5 : 0 ≤ n' ⬝ᵥ u) (h6 : 0 < n' ⬝ᵥ p) : NM p u v := fun r r0 e => by
  have e1 := congrArg (n ⬝ᵥ ·) e
  have e2 := congrArg (n' ⬝ᵥ ·) e
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h4] at e1 e2
  have a := mul_pos r0 h2
  have : 1 < r := by
    by_contra q; push Not at q
    nlinarith
  nlinarith

theorem nm_one {p u v n : EV 5} (h1 : n ⬝ᵥ u = 0) (h2 : n ⬝ᵥ v = 0) (h3 : 0 < n ⬝ᵥ p) (h : u ≠ v) : NM p u v := fun r _ e => by
  have e1 := congrArg (n ⬝ᵥ ·) e
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2] at e1
  have : r = 1 := by
    have : (r - 1) * (n ⬝ᵥ p) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right h3.ne']
  rw [this, one_smul] at e
  exact h (sub_left_injective e)

theorem ne_p {p u n : EV 5} (h1 : n ⬝ᵥ u = 0) (h3 : 0 < n ⬝ᵥ p) : u ≠ p := fun e => by rw [e] at h1; exact h3.ne' h1

variable {ι : Type}

/-- the points at one time -/
structure Okc (sg p : EV 5) (Y : ι → EV 5) : Prop where
  s : ∀ i, sg ⬝ᵥ Y i = 1
  n : ∀ i, Y i ≠ p
  m : ∀ i j, i ≠ j → NM p (Y i) (Y j)

/-- two lists are joined -/
def Hm (G : Set (I × S → ℝ)) (sg p : S → EV 5) (i0 : ι) (X X' : ι → S → EV 5) : Prop :=
  ∃ H : ι → I × S → EV 5, (∀ i, VF G (H i)) ∧ (∀ z, Okc (sg z.2) (p z.2) fun i => H i z) ∧ (∀ z, H i0 z = X i0 z.2) ∧ (∀ i y, H i (0, y) = X i y) ∧ ∀ i y, H i (1, y) = X' i y

variable {G : Set (I × S → ℝ)} {sg p : S → EV 5} {i0 : ι}

theorem Hm.trans (hG : KCls G) {X X' X'' : ι → S → EV 5} (h : Hm G sg p i0 X X') (h' : Hm G sg p i0 X' X'') : Hm G sg p i0 X X'' := by
  obtain ⟨H, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨H', b1, b2, b3, b4, b5⟩ := h'
  let K : ι → I × S → EV 5 := fun i z => H i (ph0 z.1, z.2) + H' i (ph1 z.1, z.2) - H i (1, z.2)
  have key : ∀ z : I × S, (∀ i, K i z = H i (ph0 z.1, z.2)) ∨ ∀ i, K i z = H' i (ph1 z.1, z.2) := fun z => by
    rcases ph_or z.1 with h | h
    · left; intro i; show H i _ + H' i _ - H i _ = _; rw [h, b4, a5, add_sub_cancel_right]
    · right; intro i; show H i _ + H' i _ - H i _ = _; rw [h, add_sub_cancel_left]
  refine ⟨K, fun i a => cls_sub hG.cls (hG.cls.add _ (hG.r0 _ (a1 i a)) _ (hG.r1 _ (b1 i a))) (hG.toHCls.a1 (a1 i a)), fun z => ?_, fun z => ?_, fun i y => ?_, fun i y => ?_⟩
  · rcases key z with h | h
    · rw [show (fun i => K i z) = fun i => H i (ph0 z.1, z.2) from funext h]; exact a2 (ph0 z.1, z.2)
    · rw [show (fun i => K i z) = fun i => H' i (ph1 z.1, z.2) from funext h]; exact b2 (ph1 z.1, z.2)
  · rcases key z with h | h
    · rw [h, a3]
    · rw [h, b3, ← a5, a3]
  · show H i (ph0 0, y) + H' i (ph1 0, y) - H i (1, y) = _; rw [ph0_0, ph1_0, b4, a5, a4, add_sub_cancel_right]
  · show H i (ph0 1, y) + H' i (ph1 1, y) - H i (1, y) = _; rw [ph0_1, ph1_1, b5, add_sub_cancel_left]

variable {U : Type}

def NN (x : U → EV 5) (n : EV 5) : Prop := ∀ u, 0 ≤ n ⬝ᵥ x u

/-- a list of points of the boundary -/
structure Inv (x : U → EV 5) (sg p : EV 5) (Y : ι → EV 5) : Prop where
  s : ∀ i, sg ⬝ᵥ Y i = 1
  c : ∀ i n, NN x n → 0 ≤ n ⬝ᵥ Y i
  b : ∀ i, ∃ n, NN x n ∧ 0 < n ⬝ᵥ p ∧ n ⬝ᵥ Y i = 0
  m : ∀ i j, i ≠ j → NM p (Y i) (Y j)

theorem Inv.ok {x : U → EV 5} {sg p : EV 5} {Y : ι → EV 5} (h : Inv x sg p Y) : Okc sg p Y := ⟨h.s, fun i => by obtain ⟨n, -, a, b⟩ := h.b i; exact ne_p b a, h.m⟩

theorem Hm.refl {x : S → U → EV 5} {X : ι → S → EV 5} (cX : ∀ i, VF (bc G) (X i)) (h : ∀ y, Inv (x y) (sg y) (p y) fun i => X i y) : Hm G sg p i0 X X :=
  ⟨fun i z => X i z.2, fun i a => cX i a, fun z => (h z.2).ok, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- ONE POINT MOVES ON A SEGMENT IN A FACE -/
theorem mv [DecidableEq ι] (hG : KCls G) {x : S → U → EV 5} {X : ι → S → EV 5} (cX : ∀ i, VF (bc G) (X i)) (h : ∀ y, Inv (x y) (sg y) (p y) fun i => X i y) {k : ι} (hk : k ≠ i0) {Z : S → EV 5} (cZ : VF (bc G) Z)
    (sZ : ∀ y, sg y ⬝ᵥ Z y = 1) (kZ : ∀ y n, NN (x y) n → 0 ≤ n ⬝ᵥ Z y)
    (hn : ∀ y, ∃ n, NN (x y) n ∧ 0 < n ⬝ᵥ p y ∧ n ⬝ᵥ X k y = 0 ∧ n ⬝ᵥ Z y = 0 ∧ ∀ i, i ≠ k → 0 < n ⬝ᵥ X i y ∨ (n ⬝ᵥ X i y = 0 ∧ ∀ t : I, seg t (X k y) (Z y) ≠ X i y)) :
    Hm G sg p i0 X (Function.update X k Z) ∧ ∀ y, Inv (x y) (sg y) (p y) fun i => Function.update X k Z i y := by
  let H : ι → I × S → EV 5 := fun i z => if i = k then seg z.1 (X k z.2) (Z z.2) else X i z.2
  have Hk : ∀ z, H k z = seg z.1 (X k z.2) (Z z.2) := fun z => ite_eq_left rfl
  have Hi : ∀ i, i ≠ k → ∀ z, H i z = X i z.2 := fun i hi z => ite_eq_right hi
  have inv : ∀ z : I × S, Inv (x z.2) (sg z.2) (p z.2) fun i => H i z := fun z => by
    obtain ⟨t, y⟩ := z
    obtain ⟨n, n1, n2, n3, n4, n5⟩ := hn y
    have zs : n ⬝ᵥ seg t (X k y) (Z y) = 0 := by rw [dot_seg, n3, n4]; ring
    have cs : ∀ n, NN (x y) n → 0 ≤ n ⬝ᵥ seg t (X k y) (Z y) := fun n hn => by
      rw [dot_seg]; exact add_nonneg (mul_nonneg (by linarith [t.2.2]) ((h y).c k n hn)) (mul_nonneg t.2.1 (kZ y n hn))
    have nmk : ∀ i, i ≠ k → NM (p y) (seg t (X k y) (Z y)) (X i y) := fun i hi => by
      rcases n5 i hi with a | ⟨a, b⟩
      · obtain ⟨n', m1, m2, m3⟩ := (h y).b i
        exact nm_two zs a n2 m3 (cs n' m1) m2
      · exact nm_one zs a n2 (b t)
    refine ⟨fun i => ?_, fun i m hm => ?_, fun i => ?_, fun i j ij => ?_⟩
    · by_cases q : i = k
      · subst q; simp only [Hk]; rw [dot_seg, (h y).s i, sZ]; ring
      · simp only [Hi i q]; exact (h y).s i
    · by_cases q : i = k
      · subst q; simp only [Hk]; exact cs m hm
      · simp only [Hi i q]; exact (h y).c i m hm
    · by_cases q : i = k
      · subst q; simp only [Hk]; exact ⟨n, n1, n2, zs⟩
      · simp only [Hi i q]; exact (h y).b i
    · by_cases q : i = k
      · subst q; simp only [Hk, Hi j ij.symm]; exact nmk j ij.symm
      · by_cases q' : j = k
        · subst q'; simp only [Hk, Hi i q]; exact (nmk i q).symm
        · simp only [Hi i q, Hi j q']; exact (h y).m i j ij
  have H1 : ∀ i y, H i (1, y) = Function.update X k Z i y := fun i y => by
    by_cases q : i = k
    · subst q; rw [Hk, seg_one, Function.update_self]
    · rw [Hi i q, Function.update_of_ne q]
  refine ⟨⟨H, fun i => ?_, fun z => (inv z).ok, fun z => Hi i0 hk.symm z, fun i y => ?_, H1⟩, fun y => ?_⟩
  · by_cases q : i = k
    · subst q; rw [show H i = _ from funext Hk]; exact vf_seg hG.toHCls (cX i) cZ
    · rw [show H i = _ from funext (Hi i q)]; exact cX i
  · by_cases q : i = k
    · subst q; rw [Hk, seg_zero]
    · rw [Hi i q]
  · have := inv (1, y); simp only [H1] at this; exact this

/-! ## 4. The data of the family -/
/-- a family of 4-polytopes with one lattice, marked facets with centres, and a corner a, b, c in the facet i0 -/
structure TD (G : Set (I × S → ℝ)) (sg p : S → EV 5) (x : S → U → EV 5) (x0 : U → EV 5) (F : ι → Set U) (c : ι → S → EV 5) (fl : ι → ℕ → Set U) (i0 : ι) (ua ub uc : U) : Prop where
  hx : ∀ u, VF (bc G) fun y => x y u
  hV : ∀ y Z, Vf (x y) Z ↔ Vf x0 Z
  h0 : Vf x0 ∅
  hr : rk x0 Set.univ = 5
  cs : VF (bc G) sg
  sx : ∀ y u, 0 < sg y ⬝ᵥ x y u
  pp : ∀ y n, NN (x y) n → (∃ u, 0 < n ⬝ᵥ x y u) → 0 < n ⬝ᵥ p y
  cc : ∀ i, VF (bc G) (c i)
  sc : ∀ i y, sg y ⬝ᵥ c i y = 1
  nc : ∀ i y n, NN (x y) n → 0 ≤ n ⬝ᵥ c i y ∧ (n ⬝ᵥ c i y = 0 → ∀ u ∈ F i, n ⬝ᵥ x y u = 0)
  zc : ∀ i y n, (∀ u ∈ F i, n ⬝ᵥ x y u = 0) → n ⬝ᵥ c i y = 0
  hd : ∀ i j, i ≠ j → Disjoint (F i) (F j)
  fF : ∀ i, Fl x0 5 (fl i)
  f0 : ∀ i, fl i 0 = ∅
  f4 : ∀ i, fl i 4 = F i
  a1 : fl i0 1 = {ua}
  b2 : ub ∈ fl i0 2
  b1 : ub ∉ fl i0 1
  c3 : uc ∈ fl i0 3
  c2 : uc ∉ fl i0 2

/-- the vertex u on sigma = 1 -/
noncomputable def ht (sg : S → EV 5) (x : S → U → EV 5) (u : U) (y : S) : EV 5 := (sg y ⬝ᵥ x y u)⁻¹ • x y u

/-- the direction from a to the middle of b and c -/
noncomputable def dvv (sg : S → EV 5) (x : S → U → EV 5) (ua ub uc : U) (y : S) : EV 5 := (1 / 2 : ℝ) • (ht sg x ub y - ht sg x ua y) + (1 / 2 : ℝ) • (ht sg x uc y - ht sg x ua y)

section

set_option linter.unusedSectionVars false

variable [Fintype U] {x : S → U → EV 5} {x0 : U → EV 5} {F : ι → Set U} {c : ι → S → EV 5} {fl : ι → ℕ → Set U} {ua ub uc : U}

theorem rk_mono (x0 : U → EV 5) {A B : Set U} (h : A ⊆ B) : rk x0 A ≤ rk x0 B := Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

/-- the form of a face -/
theorem TD.form (D : TD G sg p x x0 F c fl i0 ua ub uc) (y : S) {Z : Set U} (hZ : Vf x0 Z) (ne : Z ≠ Set.univ) : ∃ n, NN (x y) n ∧ 0 < n ⬝ᵥ p y ∧ ∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ Z := by
  obtain ⟨n, n1, n2⟩ := vf_form ((D.hV y Z).2 hZ)
  have nn : NN (x y) n := fun u => by by_cases h : u ∈ Z; exacts [(n1 u h).ge, (n2 u h).le]
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem Z).1 ne
  exact ⟨n, nn, D.pp y n nn ⟨u, n2 u hu⟩, fun v => ⟨fun h => by by_contra q; exact (n2 v q).ne' h, n1 v⟩⟩

theorem TD.htc (hG : KCls G) (D : TD G sg p x x0 F c fl i0 ua ub uc) (u : U) : VF (bc G) (ht sg x u) := fun a =>
  hG.toHCls.bc.mul _ (hG.toHCls.bc.inv _ (cls_dot hG.toHCls.bc D.cs (D.hx u)) fun y => (D.sx y u).ne') _ (D.hx u a)

theorem TD.hts (D : TD G sg p x x0 F c fl i0 ua ub uc) (u : U) (y : S) : sg y ⬝ᵥ ht sg x u y = 1 := by unfold ht; rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (D.sx y u).ne']

theorem TD.htn (D : TD G sg p x x0 F c fl i0 ua ub uc) (u : U) (y : S) {n : EV 5} (hn : NN (x y) n) : 0 ≤ n ⬝ᵥ ht sg x u y := by unfold ht; rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (inv_pos.2 (D.sx y u)).le (hn u)

theorem TD.htz (D : TD G sg p x x0 F c fl i0 ua ub uc) (u : U) (y : S) {n : EV 5} : n ⬝ᵥ ht sg x u y = 0 ↔ n ⬝ᵥ x y u = 0 := by
  unfold ht; rw [dotProduct_smul, smul_eq_mul, mul_eq_zero]; exact or_iff_right (inv_ne_zero (D.sx y u).ne')

theorem TD.dvc (hG : KCls G) (D : TD G sg p x x0 F c fl i0 ua ub uc) : VF (bc G) (dvv sg x ua ub uc) := fun a => by
  have hF := hG.toHCls.bc
  have half : (fun _ : S => (1 / 2 : ℝ)) ∈ bc G := by simpa using hF.con (1 / 2 : ℝ) (by simpa using (isAlgebraic_algebraMap (A := ℝ) (1 / 2 : ℚ)))
  exact hF.add _ (hF.mul _ half _ (cls_sub hF (D.htc hG ub a) (D.htc hG ua a))) _ (hF.mul _ half _ (cls_sub hF (D.htc hG uc a) (D.htc hG ua a)))

theorem dot_pk (s : ℝ) (y : S) (n : EV 5) : n ⬝ᵥ (ht sg x ua y + s • dvv sg x ua ub uc y) = (1 - s) * (n ⬝ᵥ ht sg x ua y) + s / 2 * (n ⬝ᵥ ht sg x ub y) + s / 2 * (n ⬝ᵥ ht sg x uc y) := by
  simp only [dvv, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]; ring

/-- the ranks of the flags -/
theorem TD.rkf (D : TD G sg p x x0 F c fl i0 ua ub uc) {f : ℕ → Set U} (h : Fl x0 5 f) {i : ℕ} (hi : i ≤ 5) : rk x0 (f i) = i := fl_rank (fun _ => Iff.rfl) D.hr.le h i hi

theorem TD.dv_ne (D : TD G sg p x x0 F c fl i0 ua ub uc) (y : S) : dvv sg x ua ub uc y ≠ 0 := fun e => by
  have r := D.rkf (D.fF i0) (i := 1) (by omega)
  obtain ⟨n, n1, -, n3⟩ := D.form y ((D.fF i0).1 1 (by omega)).1 (fun q => by rw [q, D.hr] at r; omega)
  have h := congrArg (n ⬝ᵥ ·) e
  simp only [dvv, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_zero] at h
  have za : n ⬝ᵥ ht sg x ua y = 0 := (D.htz ua y).2 ((n3 ua).2 (by rw [D.a1]; rfl))
  have zb : 0 < n ⬝ᵥ ht sg x ub y := lt_of_le_of_ne (D.htn ub y n1) fun q => D.b1 ((n3 ub).1 ((D.htz ub y).1 q.symm))
  have zc := D.htn uc y n1
  rw [za] at h; linarith

theorem fl_sub {f : ℕ → Set U} (h : Fl x0 5 f) {i j : ℕ} (hj : j ≤ 5) (ij : i ≤ j) : f i ⊆ f j := by
  induction j with
  | zero => rw [Nat.le_zero.1 ij]
  | succ j ih => rcases Nat.of_le_succ ij with q | q; exacts [(ih (by omega) q).trans (h.1 j (by omega)).2.1.subset, by rw [q]]

theorem vf_upd [DecidableEq ι] {X : ι → S → EV 5} (cX : ∀ i, VF (bc G) (X i)) (k : ι) {Z : S → EV 5} (cZ : VF (bc G) Z) (i : ι) : VF (bc G) (Function.update X k Z i) := by
  by_cases q : i = k
  · subst q; rw [Function.update_self]; exact cZ
  · rw [Function.update_of_ne q]; exact cX i

/-- ONE POINT GOES FROM THE CENTRE OF ITS FACET ALONG EDGES TO THE VERTEX a -/
theorem TD.walk [DecidableEq ι] (hG : KCls G) (D : TD G sg p x x0 F c fl i0 ua ub uc) {X : ι → S → EV 5} (cX : ∀ i, VF (bc G) (X i)) (hX : ∀ y, Inv (x y) (sg y) (p y) fun i => X i y) {k : ι} (hk : k ≠ i0) (Xk : X k = c k)
    (fat : ∀ i, i ≠ k → ∀ y n, NN (x y) n → ∀ Z, rk x0 Z ≤ 2 → (∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ Z) → 0 < n ⬝ᵥ X i y) (off : ∀ i, i ≠ k → ∀ y n, NN (x y) n → (∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ F k) → 0 < n ⬝ᵥ X i y) :
    Hm G sg p i0 X (Function.update X k (ht sg x ua)) ∧ ∀ y, Inv (x y) (sg y) (p y) fun i => Function.update X k (ht sg x ua) i y := by
  let P : (ℕ → Set U) → Prop := fun g => ∃ v ∈ g 1, Hm G sg p i0 X (Function.update X k (ht sg x v)) ∧ ∀ y, Inv (x y) (sg y) (p y) fun i => Function.update X k (ht sg x v) i y
  have base : P (fl k) := by
    obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset ((D.fF k).1 0 (by omega)).2.1
    have vF : v ∈ F k := by rw [← D.f4]; exact fl_sub (D.fF k) (by omega) (by omega) hv
    have r := D.rkf (D.fF k) (i := 4) (by omega)
    refine ⟨v, hv, mv hG cX hX hk (D.htc hG v) (fun y => D.hts v y) (fun y n hn => D.htn v y hn) fun y => ?_⟩
    obtain ⟨n, n1, n2, n3⟩ := D.form y (Z := F k) (by rw [← D.f4]; exact ((D.fF k).1 4 (by omega)).1) (fun q => by rw [D.f4, q, D.hr] at r; omega)
    exact ⟨n, n1, n2, by rw [Xk]; exact D.zc k y n fun u hu => (n3 u).2 hu, (D.htz v y).2 ((n3 v).2 vF), fun i hi => .inl (off i hi y n n1 n3)⟩
  have fin : P (fl i0) := by
    refine flag_conn D.h0 D.hr P 5 le_rfl (fun j g g' _ hA hg => ?_) (fl k) (fl i0) (D.fF k) (D.fF i0) (fun i hi => by rw [(D.fF k).2 i hi, (D.fF i0).2 i hi]) base
    obtain ⟨v, hv, h1, h2⟩ := hg
    by_cases j1 : j = 1
    · subst j1
      obtain ⟨w, hw, -⟩ := Set.exists_of_ssubset (hA.2.1.1 0 (by omega)).2.1
      have v2 : v ∈ g 2 := fl_sub hA.1 (by omega) (by omega) hv
      have w2 : w ∈ g 2 := by rw [← hA.2.2.1 2 (by omega)]; exact fl_sub hA.2.1 (by omega) (by omega) hw
      have r := D.rkf hA.1 (i := 2) (by omega)
      have m := mv hG (vf_upd cX k (D.htc hG v)) h2 hk (D.htc hG w) (fun y => D.hts w y) (fun y n hn => D.htn w y hn) fun y => by
        obtain ⟨n, n1, n2, n3⟩ := D.form y (hA.1.1 2 (by omega)).1 (fun q => by rw [q, D.hr] at r; omega)
        exact ⟨n, n1, n2, by rw [Function.update_self]; exact (D.htz v y).2 ((n3 v).2 v2), (D.htz w y).2 ((n3 w).2 w2), fun i hi => .inl (by rw [Function.update_of_ne hi]; exact fat i hi y n n1 _ r.le n3)⟩
      rw [Function.update_idem] at m
      exact ⟨w, hw, h1.trans hG m.1, m.2⟩
    · exact ⟨v, by rw [hA.2.2.1 1 (Ne.symm j1)]; exact hv, h1, h2⟩
  obtain ⟨v, hv, h⟩ := fin
  rw [D.a1] at hv
  rwa [Set.mem_singleton_iff.1 hv] at h

/-- the centres, with the points of T at rest in the 2-face -/
noncomputable def cf [DecidableEq ι] (sg : S → EV 5) (x : S → U → EV 5) (c : ι → S → EV 5) (ua ub uc : U) (T : Finset ι) (s : ι → ℚ) (i : ι) (y : S) : EV 5 := if i ∈ T then ht sg x ua y + (s i : ℝ) • dvv sg x ua ub uc y else c i y

theorem TD.c_inv (D : TD G sg p x x0 F c fl i0 ua ub uc) (y : S) : Inv (x y) (sg y) (p y) fun i => c i y := by
  have form : ∀ i, ∃ n, NN (x y) n ∧ 0 < n ⬝ᵥ p y ∧ ∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ F i := fun i => by
    have r := D.rkf (D.fF i) (i := 4) (by omega)
    exact D.form y (by rw [← D.f4]; exact ((D.fF i).1 4 (by omega)).1) (fun q => by rw [D.f4, q, D.hr] at r; omega)
  have neF : ∀ i, (F i).Nonempty := fun i => by
    obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset ((D.fF i).1 3 (by omega)).2.1
    exact ⟨v, by rw [← D.f4]; exact hv⟩
  refine ⟨fun i => D.sc i y, fun i n hn => (D.nc i y n hn).1, fun i => ?_, fun i j ij => ?_⟩
  · obtain ⟨n, a, b, d⟩ := form i
    exact ⟨n, a, b, D.zc i y n fun u hu => (d u).2 hu⟩
  · obtain ⟨n, a, b, d⟩ := form i
    obtain ⟨n', a', b', d'⟩ := form j
    refine nm_two (D.zc i y n fun u hu => (d u).2 hu) (lt_of_le_of_ne (D.nc j y n a).1 fun q => ?_) b (D.zc j y n' fun u hu => (d' u).2 hu) (D.nc i y n' a').1 b'
    obtain ⟨v, hv⟩ := neF j
    exact Set.disjoint_left.1 (D.hd i j ij) ((d v).1 ((D.nc j y n a).2 q.symm v hv)) hv

/-- **THE CENTRES MOVE INTO THE 2-FACE OF ONE FACET, ONE AFTER THE OTHER** -/
theorem TD.park [DecidableEq ι] (hG : KCls G) (D : TD G sg p x x0 F c fl i0 ua ub uc) (T : Finset ι) (hT : i0 ∉ T) :
    ∃ (s : ι → ℚ) (δ : ℚ), 0 < δ ∧ δ < 1 ∧ (∀ i ∈ T, δ < s i ∧ s i < 1) ∧ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → s i ≠ s j) ∧ (∀ y, Inv (x y) (sg y) (p y) fun i => cf sg x c ua ub uc T s i y) ∧ Hm G sg p i0 c (cf sg x c ua ub uc T s) := by
  have m12 : fl i0 1 ⊆ fl i0 2 := fl_sub (D.fF i0) (by omega) (by omega)
  have m23 : fl i0 2 ⊆ fl i0 3 := fl_sub (D.fF i0) (by omega) (by omega)
  have m34 : fl i0 3 ⊆ fl i0 4 := fl_sub (D.fF i0) (by omega) (by omega)
  have a1 : ua ∈ fl i0 1 := by rw [D.a1]; rfl
  have pc : ∀ s : ℚ, VF (bc G) fun y => ht sg x ua y + (s : ℝ) • dvv sg x ua ub uc y := fun s a =>
    hG.toHCls.bc.add _ (D.htc hG ua a) _ (hG.toHCls.bc.mul _ (hG.toHCls.bc.con (s : ℝ) (by simpa using (isAlgebraic_algebraMap (A := ℝ) s))) _ (D.dvc hG a))
  have pcs : ∀ (s : ℚ) y, sg y ⬝ᵥ (ht sg x ua y + (s : ℝ) • dvv sg x ua ub uc y) = 1 := fun s y => by rw [dot_pk, D.hts, D.hts, D.hts]; ring
  have pcn : ∀ s : ℚ, 0 < s → s < 1 → ∀ y n, NN (x y) n → 0 ≤ n ⬝ᵥ (ht sg x ua y + (s : ℝ) • dvv sg x ua ub uc y) := fun s s0 s1 y n hn => by
    have s0' : (0 : ℝ) < s := by exact_mod_cast s0
    have s1' : (s : ℝ) < 1 := by exact_mod_cast s1
    rw [dot_pk]
    have := mul_nonneg (sub_pos.2 s1').le (D.htn ua y hn); have := mul_nonneg (half_pos s0').le (D.htn ub y hn); have := mul_nonneg (half_pos s0').le (D.htn uc y hn)
    linarith
  -- a form that is 0 at a point at rest is 0 at a, b, c
  have pcz : ∀ s : ℚ, 0 < s → s < 1 → ∀ y n, NN (x y) n → n ⬝ᵥ (ht sg x ua y + (s : ℝ) • dvv sg x ua ub uc y) = 0 → n ⬝ᵥ x y ua = 0 ∧ n ⬝ᵥ x y ub = 0 ∧ n ⬝ᵥ x y uc = 0 := fun s s0 s1 y n hn e => by
    have s0' : (0 : ℝ) < s := by exact_mod_cast s0
    have s1' : (s : ℝ) < 1 := by exact_mod_cast s1
    rw [dot_pk] at e
    have h1 := mul_nonneg (sub_pos.2 s1').le (D.htn ua y hn); have h2 := mul_nonneg (half_pos s0').le (D.htn ub y hn); have h3 := mul_nonneg (half_pos s0').le (D.htn uc y hn)
    exact ⟨(D.htz ua y).1 ((mul_eq_zero.1 (by linarith : (1 - (s : ℝ)) * (n ⬝ᵥ ht sg x ua y) = 0)).resolve_left (sub_pos.2 s1').ne'),
      (D.htz ub y).1 ((mul_eq_zero.1 (by linarith : (s : ℝ) / 2 * (n ⬝ᵥ ht sg x ub y) = 0)).resolve_left (half_pos s0').ne'), (D.htz uc y).1 ((mul_eq_zero.1 (by linarith : (s : ℝ) / 2 * (n ⬝ᵥ ht sg x uc y) = 0)).resolve_left (half_pos s0').ne')⟩
  -- a face with a, b, c has rank at least 3
  have abc : ∀ y n, NN (x y) n → ∀ Z, rk x0 Z ≤ 2 → (∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ Z) → ¬ (n ⬝ᵥ x y ua = 0 ∧ n ⬝ᵥ x y ub = 0 ∧ n ⬝ᵥ x y uc = 0) := fun y n hn Z hr hz ⟨ha, hb, hc⟩ => by
    have fZ : Vf x0 Z := (D.hV y Z).1 (vf_dot.2 ⟨n, fun v hv => (hz v).2 hv, fun v hv => lt_of_le_of_ne (hn v) fun q => hv ((hz v).1 q.symm)⟩)
    have fI := vf_inter ((D.fF i0).1 2 (by omega)).1 fZ
    have r1 := D.rkf (D.fF i0) (i := 1) (by omega)
    have l1 := face_rk_lt ((D.fF i0).1 1 (by omega)).1 ((Set.ssubset_iff_of_subset (t := fl i0 2 ∩ Z) (by rw [D.a1]; rintro _ rfl; exact ⟨m12 a1, (hz _).1 ha⟩)).2 ⟨ub, ⟨D.b2, (hz _).1 hb⟩, D.b1⟩)
    have l2 := face_rk_lt fI ((Set.ssubset_iff_of_subset (t := Z) Set.inter_subset_right).2 ⟨uc, (hz _).1 hc, fun q => D.c2 q.1⟩)
    omega
  have rF : ∀ i, rk x0 (F i) = 4 := fun i => by rw [← D.f4]; exact D.rkf (D.fF i) (by omega)
  have cfat : ∀ i y n, NN (x y) n → ∀ Z, rk x0 Z ≤ 3 → (∀ u, n ⬝ᵥ x y u = 0 ↔ u ∈ Z) → 0 < n ⬝ᵥ c i y := fun i y n hn Z hr hz => lt_of_le_of_ne (D.nc i y n hn).1 fun q => by
    have := rk_mono x0 (fun u hu => (hz u).1 ((D.nc i y n hn).2 q.symm u hu) : F i ⊆ Z)
    rw [rF] at this; omega
  have neF : ∀ i, (F i).Nonempty := fun i => by
    obtain ⟨v, hv, -⟩ := Set.exists_of_ssubset ((D.fF i).1 3 (by omega)).2.1
    exact ⟨v, by rw [← D.f4]; exact hv⟩
  induction T using Finset.induction_on with
  | empty =>
    have e : ∀ s, cf sg x c ua ub uc ∅ s = c := fun s => by funext i y; simp [cf]
    refine ⟨fun _ => 1 / 2, 1 / 2, by norm_num, by norm_num, fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd hi (Finset.notMem_empty i), fun y => ?_, ?_⟩
    · rw [e]; exact D.c_inv y
    · rw [e]; exact Hm.refl D.cc D.c_inv
  | insert k T kT ih =>
    obtain ⟨s, δ, d0, d1, sT, sj, iX, hm⟩ := ih fun h => hT (Finset.mem_insert_of_mem h)
    have hk : k ≠ i0 := fun h => hT (h ▸ Finset.mem_insert_self k T)
    have dR : (0 : ℝ) < δ := by exact_mod_cast d0
    set X := cf sg x c ua ub uc T s with hX
    have Xk : X k = c k := funext fun y => ite_eq_right kT
    have XT : ∀ i ∈ T, ∀ y, X i y = ht sg x ua y + (s i : ℝ) • dvv sg x ua ub uc y := fun i hi y => ite_eq_left hi
    have Xc : ∀ i, i ∉ T → ∀ y, X i y = c i y := fun i hi y => ite_eq_right hi
    have cX : ∀ i, VF (bc G) (X i) := fun i => by
      by_cases h : i ∈ T
      · rw [show X i = _ from funext (XT i h)]; exact pc _
      · rw [show X i = _ from funext (Xc i h)]; exact D.cc i
    have s0 : ∀ i ∈ T, 0 < s i := fun i hi => d0.trans (sT i hi).1
    obtain ⟨w1, w2⟩ := D.walk hG cX iX hk Xk (fun i _ y n hn Z hr hz => by
        by_cases h : i ∈ T
        · rw [XT i h]; exact lt_of_le_of_ne (pcn _ (s0 i h) (sT i h).2 y n hn) fun q => abc y n hn Z hr hz (pcz _ (s0 i h) (sT i h).2 y n hn q.symm)
        · rw [Xc i h]; exact cfat i y n hn Z (by omega) hz)
      (fun i hi y n hn hz => by
        by_cases h : i ∈ T
        · rw [XT i h]
          exact lt_of_le_of_ne (pcn _ (s0 i h) (sT i h).2 y n hn) fun q => Set.disjoint_left.1 (D.hd k i0 hk) ((hz _).1 (pcz _ (s0 i h) (sT i h).2 y n hn q.symm).1) (by rw [← D.f4]; exact m34 (m23 (m12 a1)))
        · rw [Xc i h]
          refine lt_of_le_of_ne (D.nc i y n hn).1 fun q => ?_
          obtain ⟨v, hv⟩ := neF i
          exact Set.disjoint_left.1 (D.hd i k hi) hv ((hz v).1 ((D.nc i y n hn).2 q.symm v hv)))
    have mm := mv hG (vf_upd cX k (D.htc hG ua)) w2 hk (pc δ) (pcs δ) (pcn δ d0 d1) fun y => by
      have r := D.rkf (D.fF i0) (i := 3) (by omega)
      obtain ⟨n, n1, n2, n3⟩ := D.form y ((D.fF i0).1 3 (by omega)).1 (fun q => by rw [q, D.hr] at r; omega)
      have za : n ⬝ᵥ ht sg x ua y = 0 := (D.htz ua y).2 ((n3 ua).2 (m23 (m12 a1)))
      have zb : n ⬝ᵥ ht sg x ub y = 0 := (D.htz ub y).2 ((n3 ub).2 (m23 D.b2))
      have zc : n ⬝ᵥ ht sg x uc y = 0 := (D.htz uc y).2 ((n3 uc).2 D.c3)
      have zz : ∀ r : ℝ, n ⬝ᵥ (ht sg x ua y + r • dvv sg x ua ub uc y) = 0 := fun r => by rw [dot_pk, za, zb, zc]; ring
      refine ⟨n, n1, n2, by rw [Function.update_self]; exact za, zz _, fun i hi => ?_⟩
      rw [Function.update_of_ne hi]
      by_cases h : i ∈ T
      · right
        rw [XT i h]
        refine ⟨zz _, fun t e => ?_⟩
        rw [Function.update_self] at e
        have e' : ((t : ℝ) * δ - s i) • dvv sg x ua ub uc y = 0 := by
          have : seg t (ht sg x ua y) (ht sg x ua y + (δ : ℝ) • dvv sg x ua ub uc y) - (ht sg x ua y + (s i : ℝ) • dvv sg x ua ub uc y) = ((t : ℝ) * δ - s i) • dvv sg x ua ub uc y := by unfold seg; module
          rw [← this, e, sub_self]
        have := (smul_eq_zero.1 e').resolve_right (D.dv_ne y)
        have h1 : (δ : ℝ) < s i := by exact_mod_cast (sT i h).1
        nlinarith [t.2.1, t.2.2]
      · left; rw [Xc i h]; exact cfat i y n n1 _ r.le n3
    rw [Function.update_idem] at mm
    have eX : Function.update X k (fun y => ht sg x ua y + (δ : ℝ) • dvv sg x ua ub uc y) = cf sg x c ua ub uc (insert k T) (Function.update s k δ) := by
      funext i y
      by_cases h : i = k
      · subst h; rw [Function.update_self]; simp [cf]
      · rw [Function.update_of_ne h]
        by_cases h' : i ∈ T
        · rw [XT i h']; simp [cf, h', h]
        · rw [Xc i h']; simp [cf, h', h]
    rw [eX] at mm
    have ne : ∀ i ∈ T, i ≠ k := fun i hi q => kT (q ▸ hi)
    refine ⟨Function.update s k δ, δ / 2, half_pos d0, by linarith, fun i hi => ?_, fun i hi j hj ij => ?_, mm.2, hm.trans hG (w1.trans hG mm.1)⟩
    · rcases Finset.mem_insert.1 hi with rfl | h
      · rw [Function.update_self]; exact ⟨by linarith, d1⟩
      · rw [Function.update_of_ne (ne i h)]; exact ⟨by linarith [(sT i h).1], (sT i h).2⟩
    · rcases Finset.mem_insert.1 hi with rfl | h <;> rcases Finset.mem_insert.1 hj with rfl | h'
      · exact absurd rfl ij
      · rw [Function.update_self, Function.update_of_ne (ne j h')]; exact (sT j h').1.ne
      · rw [Function.update_self, Function.update_of_ne (ne i h)]; exact (sT i h).1.ne'
      · rw [Function.update_of_ne (ne i h), Function.update_of_ne (ne j h')]; exact sj i h j h' ij

/-- **THE CENTRES MOVE TO CONSTANT PLACES** -/
theorem TD.tokens [Fintype ι] [DecidableEq ι] (hG : KCls G) (D : TD G sg p x x0 F c fl i0 ua ub uc) :
    ∃ s : ι → ℚ, Hm G sg p i0 c fun i y => if i = i0 then c i0 y else c i0 y + (s i : ℝ) • dvv sg x ua ub uc y := by
  obtain ⟨s, δ, d0, -, sT, sj, -, hm⟩ := D.park hG (Finset.univ.erase i0) (Finset.notMem_erase i0 _)
  have mT : ∀ i, i ≠ i0 → i ∈ Finset.univ.erase i0 := fun i hi => Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
  refine ⟨s, hm.trans hG ?_⟩
  let H : ι → I × S → EV 5 := fun i z => if i = i0 then c i0 z.2 else c i0 z.2 + (1 - (z.1 : ℝ)) • (ht sg x ua z.2 - c i0 z.2) + (s i : ℝ) • dvv sg x ua ub uc z.2
  have H0 : ∀ z, H i0 z = c i0 z.2 := fun z => ite_eq_left rfl
  have Hi : ∀ i, i ≠ i0 → ∀ z, H i z = c i0 z.2 + (1 - (z.1 : ℝ)) • (ht sg x ua z.2 - c i0 z.2) + (s i : ℝ) • dvv sg x ua ub uc z.2 := fun i hi z => ite_eq_right hi
  have m12 : fl i0 1 ⊆ fl i0 2 := fl_sub (D.fF i0) (by omega) (by omega)
  have m23 : fl i0 2 ⊆ fl i0 3 := fl_sub (D.fF i0) (by omega) (by omega)
  have m34 : fl i0 3 ⊆ fl i0 4 := fl_sub (D.fF i0) (by omega) (by omega)
  have a1 : ua ∈ fl i0 1 := by rw [D.a1]; rfl
  refine ⟨H, fun i => ?_, fun z => ?_, fun z => ?_, fun i y => ?_, fun i y => ?_⟩
  · by_cases q : i = i0
    · subst q; rw [show H i = _ from funext H0]; exact D.cc i
    · rw [show H i = _ from funext (Hi i q)]
      have hF := hG.cls
      exact fun a => hF.add _ (hF.add _ (D.cc i0 a) _ (hF.mul _ (cls_sub hF (c1 hF) hG.tm) _ (cls_sub hF (D.htc hG ua a) (D.cc i0 a)))) _ (hF.mul _ (hF.con (s i : ℝ) (by simpa using (isAlgebraic_algebraMap (A := ℝ) (s i)))) _ (D.dvc hG a))
  · obtain ⟨t, y⟩ := z
    have r4 := D.rkf (D.fF i0) (i := 4) (by omega)
    have r3 := D.rkf (D.fF i0) (i := 3) (by omega)
    obtain ⟨n, n1, n2, n3⟩ := D.form y ((D.fF i0).1 4 (by omega)).1 (fun q => by rw [q, D.hr] at r4; omega)
    obtain ⟨m, k1, k2, k3⟩ := D.form y ((D.fF i0).1 3 (by omega)).1 (fun q => by rw [q, D.hr] at r3; omega)
    have dz : ∀ n : EV 5, n ⬝ᵥ x y ua = 0 → n ⬝ᵥ x y ub = 0 → n ⬝ᵥ x y uc = 0 → n ⬝ᵥ ht sg x ua y = 0 ∧ n ⬝ᵥ dvv sg x ua ub uc y = 0 := fun n ha hb hc => by
      have ha := (D.htz ua y).2 ha; have hb := (D.htz ub y).2 hb; have hc := (D.htz uc y).2 hc
      refine ⟨ha, ?_⟩
      simp only [dvv, dotProduct_add, dotProduct_smul, dotProduct_sub, ha, hb, hc]; simp
    have nz := dz n ((n3 _).2 (m34 (m23 (m12 a1)))) ((n3 _).2 (m34 (m23 D.b2))) ((n3 _).2 (m34 D.c3))
    have mz := dz m ((k3 _).2 (m23 (m12 a1))) ((k3 _).2 (m23 D.b2)) ((k3 _).2 D.c3)
    have nc : n ⬝ᵥ c i0 y = 0 := D.zc i0 y n fun u hu => (n3 u).2 (by rw [D.f4]; exact hu)
    have mc : 0 < m ⬝ᵥ c i0 y := lt_of_le_of_ne (D.nc i0 y m k1).1 fun q => by
      have := rk_mono x0 (fun u hu => (k3 u).1 ((D.nc i0 y m k1).2 q.symm u (by rw [← D.f4]; exact hu)) : fl i0 4 ⊆ fl i0 3)
      omega
    have sdv : sg y ⬝ᵥ dvv sg x ua ub uc y = 0 := by simp only [dvv, dotProduct_add, dotProduct_smul, dotProduct_sub, D.hts]; simp
    have nH : ∀ i, n ⬝ᵥ H i (t, y) = 0 := fun i => by
      by_cases q : i = i0
      · subst q; rw [H0]; exact nc
      · rw [Hi i q]; simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, nz.1, nz.2, nc]; simp
    have ne0 : ∀ i, i ≠ i0 → H i0 (t, y) ≠ H i (t, y) := fun i q e => by
      rw [H0, Hi i q] at e
      have e1 := congrArg (m ⬝ᵥ ·) e
      simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, mz.1, mz.2, smul_eq_mul] at e1
      have t1 : 1 - (t : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (1 - (t : ℝ)) * (m ⬝ᵥ c i0 y) = 0)).resolve_right mc.ne'
      rw [t1, zero_smul, add_zero] at e
      have e2 : (s i : ℝ) • dvv sg x ua ub uc y = 0 := by simpa using e.symm
      have := (smul_eq_zero.1 e2).resolve_right (D.dv_ne y)
      have := (d0.trans (sT i (mT i q)).1).ne'
      exact this (by exact_mod_cast ‹(s i : ℝ) = 0›)
    refine ⟨fun i => ?_, fun i => ne_p (nH i) n2, fun i j ij => nm_one (nH i) (nH j) n2 ?_⟩
    · show sg y ⬝ᵥ H i (t, y) = 1
      by_cases q : i = i0
      · subst q; rw [H0]; exact D.sc _ _
      · rw [Hi i q]; simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, D.sc, D.hts, sdv]; simp
    · show H i (t, y) ≠ H j (t, y)
      by_cases q : i = i0
      · subst q; exact ne0 j ij.symm
      · by_cases q' : j = i0
        · subst q'; exact (ne0 i q).symm
        · intro e
          rw [Hi i q, Hi j q'] at e
          have e2 : ((s i : ℝ) - s j) • dvv sg x ua ub uc y = 0 := by rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel e)
          have := (smul_eq_zero.1 e2).resolve_right (D.dv_ne y)
          exact sj i (mT i q) j (mT j q') ij (by exact_mod_cast sub_eq_zero.1 this)
  · rw [H0]; exact (ite_eq_right (Finset.notMem_erase i0 _)).symm
  · by_cases q : i = i0
    · subst q; rw [H0]; exact (ite_eq_right (Finset.notMem_erase i _)).symm
    · rw [Hi i q]; refine Eq.trans ?_ (ite_eq_left (mT i q)).symm
      show _ + (1 - ((0 : I) : ℝ)) • _ + _ = _
      rw [Set.Icc.coe_zero]; module
  · by_cases q : i = i0
    · subst q; rw [H0]; exact (ite_eq_left rfl).symm
    · rw [Hi i q]; refine Eq.trans ?_ (ite_eq_right q).symm
      show _ + (1 - ((1 : I) : ℝ)) • _ + _ = _
      rw [Set.Icc.coe_one]; module

end

end PT4.Jk

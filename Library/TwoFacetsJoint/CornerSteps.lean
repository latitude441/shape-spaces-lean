/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.CornerCut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Frames, corners and the slab theorem.
For f > 0 the simplex (T_j; T_k + f_k T_j) is the part of the simplex T at the vertex T_j, cut by the form with the values 1 at T_j and -f_k at T_k; so Lemma 5.2 gives the slab. For any f take a = f^2 + 1 > f: T ~ T + a ~ T + f, because T + a is also the part of T + f for the factors a - f > 0. Corner: take the part of D at a, and in it the part at the vertex u of the edge a b. By the table, u has exactly three edges there: to a, and to the vertices of the edges a c and a d. So the result is a simplex, and it comes from (a, b, c, d) by two moves with positive factors. End: D ~ corner ~ (moves) ~ corner' ~ D'.

Notes on the statements. The text uses the cube and prisms (Lemmas 5.4 to 5.6); they are not needed here. Marked polygons (Lemma 5.4) are not treated. `Mov` keeps all frames on the side h > 0. No cited theorem, no topology, no approximation.

=== STATEMENTS
* slab_addp, slab_add, trl, Mov, slab_mov, Cor, slab_corner, slab_thm : Frames, corners and the slab theorem.
* nb : The edges at the vertex b of the part at a
-/

/-! # Two facets joint: corner steps

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc

attribute [local instance] Classical.propDecidable

variable {S : Type} {F : Set (S → ℝ)}

/-! ## 1. Simplices -/
/-- the vertices of a simplex: a basis in the class, on the positive side of h -/
structure Good {n : ℕ} (F : Set (S → ℝ)) (h : S → EV n) (T : S → Fin n → EV n) : Prop where
  cl : ∀ k, CV F fun y => T y k
  pos : ∀ y k, 0 < h y ⬝ᵥ T y k
  sp : ∀ y (z : EV n), (∀ k, z ⬝ᵥ T y k = 0) → z = 0

/-- the forms of the simplex -/
noncomputable def dl {n : ℕ} (T : S → Fin n → EV n) : S → Fin n → EV n := fun y i a => (Matrix.of (T y)).det⁻¹ * (Matrix.of (T y)).adjugate a i

variable {n : ℕ} {h : S → EV n} {T : S → Fin n → EV n}

theorem Good.det (G : Good F h T) (y : S) : (Matrix.of (T y)).det ≠ 0 := fun q => by
  obtain ⟨z, z0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 q
  refine z0 (G.sp y z fun k => ?_)
  rw [dotProduct_comm]; exact congrFun hz k

theorem Good.dual (G : Good F h T) (y : S) (i j : Fin n) : dl T y i ⬝ᵥ T y j = if i = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_adjugate (Matrix.of (T y))) j) i
  rw [Matrix.mul_apply] at this
  have e : dl T y i ⬝ᵥ T y j = (Matrix.of (T y)).det⁻¹ * ∑ a, (Matrix.of (T y)) j a * (Matrix.of (T y)).adjugate a i := by
    unfold dl dotProduct; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.of_apply]; ring
  rw [e, this, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (G.det y), one_mul]
  simp only [eq_comm]

theorem Good.exp (G : Good F h T) (y : S) (z : EV n) : z = ∑ i, (z ⬝ᵥ T y i) • dl T y i := by
  refine sub_eq_zero.1 (G.sp y _ fun k => ?_)
  rw [sub_dotProduct, sum_dotProduct]
  simp only [smul_dotProduct, G.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ k]; simp

theorem Good.exp' (G : Good F h T) (y : S) (z : EV n) : z = ∑ i, (dl T y i ⬝ᵥ z) • T y i := by
  have key : ∀ q : EV n, q ⬝ᵥ (z - ∑ i, (dl T y i ⬝ᵥ z) • T y i) = 0 := fun q => by
    rw [dotProduct_sub, dotProduct_sum]
    conv_lhs => enter [1]; rw [G.exp y q, sum_dotProduct]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (key _))

theorem Good.fam (hF : FunCls F) (G : Good F h T) : Fam F T (dl T) (fun i j => i ≠ j) := by
  have ne : ∀ y i, dl T y i ≠ 0 := fun y i q => by have := G.dual y i i; rw [q, zero_dotProduct, ite_eq_left rfl] at this; exact zero_ne_one this
  have nT : ∀ y i, T y i ≠ 0 := fun y i q => by have := G.dual y i i; rw [q, dotProduct_zero, ite_eq_left rfl] at this; exact zero_ne_one this
  refine ⟨fun y => ⟨fun f v => ?_, ⟨h y, G.pos y⟩, fun f => ⟨f, by rw [G.dual, ite_eq_left rfl]; exact one_pos⟩, fun v z hz => ⟨dl T y v ⬝ᵥ z, ?_⟩, fun f z hz => ⟨z ⬝ᵥ T y f, ?_⟩, fun v w c e => ?_, fun f g c e => ?_, fun z hz => ⟨_, hz, G.exp' y z⟩⟩,
    fun y f w => ?_, G.cl, fun f a => ?_⟩
  · rw [G.dual]; split_ifs; exacts [zero_le_one, le_rfl]
  · conv_lhs => rw [G.exp' y z]
    exact Finset.sum_eq_single v (fun f _ hf => by rw [hz f (by rw [G.dual, ite_eq_right hf]), zero_smul]) fun q => absurd (Finset.mem_univ _) q
  · conv_lhs => rw [G.exp y z]
    exact Finset.sum_eq_single f (fun v _ hv => by rw [hz v (by rw [G.dual, ite_eq_right (Ne.symm hv)]), zero_smul]) fun q => absurd (Finset.mem_univ _) q
  · by_contra q
    have := G.dual y w w
    rw [e, dotProduct_smul, G.dual, ite_eq_right q, ite_eq_left rfl, smul_zero] at this; exact zero_ne_one this
  · by_contra q
    have := G.dual y g g
    rw [e, smul_dotProduct, G.dual, ite_eq_right (Ne.symm q), ite_eq_left rfl, smul_zero] at this; exact zero_ne_one this
  · rw [G.dual]; split_ifs with q
    · exact iff_of_false one_ne_zero (not_not.2 q)
    · exact iff_of_true rfl q
  · exact hF.mul _ (hF.inv _ (cls_det hF fun i j => G.cl i j) G.det) _ (cls_adj hF (fun i j => G.cl i j) a f)

/-- add multiples of the vector j to the other vectors -/
def tadd (T : S → Fin n → EV n) (j : Fin n) (f : S → Fin n → ℝ) : S → Fin n → EV n := fun y k => if k = j then T y j else T y k + f y k • T y j

theorem Good.add (hF : FunCls F) (G : Good F h T) (j : Fin n) {f : S → Fin n → ℝ} (fr : ∀ k, (fun y => f y k) ∈ F) (fp : ∀ y k, 0 < h y ⬝ᵥ tadd T j f y k) : Good F h (tadd T j f) := by
  refine ⟨fun k => ?_, fp, fun y z hz => G.sp y z fun k => ?_⟩
  · by_cases q : k = j
    · simpa [tadd, q] using G.cl j
    · simpa [tadd, q] using CV.add hF (G.cl k) (CV.smul hF (fr k) (G.cl j))
  · have hj : z ⬝ᵥ T y j = 0 := by simpa [tadd] using hz j
    by_cases q : k = j
    · rw [q]; exact hj
    · have := hz k
      simp only [tadd, ite_eq_right q, dotProduct_add, dotProduct_smul, hj, smul_zero, add_zero] at this; exact this

theorem Good.addp (hF : FunCls F) (G : Good F h T) (j : Fin n) {f : S → Fin n → ℝ} (fr : ∀ k, (fun y => f y k) ∈ F) (f0 : ∀ y k, 0 < f y k) : Good F h (tadd T j f) :=
  G.add hF j fr fun y k => by
    by_cases q : k = j
    · simpa [tadd, q] using G.pos y j
    · simp only [tadd, ite_eq_right q, dotProduct_add, dotProduct_smul, smul_eq_mul]
      exact add_pos (G.pos y k) (mul_pos (f0 y k) (G.pos y j))

/-- LEMMA 5.5, positive factors: a simplex cut near all vertices but one -/
theorem slab_addp (hF : FunCls F) (hn : 2 ≤ n) (hh : CV F h) (G : Good F h T) (j : Fin n) {f : S → Fin n → ℝ} (fr : ∀ k, (fun y => f y k) ∈ F) (f0 : ∀ y k, 0 < f y k) : Slab F h T (tadd T j f) := by
  let lam : S → EV n := fun y => ∑ k, (if k = j then 1 else -f y k) • dl T y k
  have ev : ∀ y w, lam y ⬝ᵥ T y w = if w = j then 1 else -f y w := fun y w => by
    simp only [lam, sum_dotProduct, smul_dotProduct, G.dual, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ w]; simp
  have lr : CV F lam := CV.sum hF fun k => CV.smul hF (by by_cases q : k = j; exacts [by simpa [q] using cls_one hF, by simpa [q] using cls_neg hF (fr k)]) ((G.fam hF).lr k)
  have ne : ∃ w, w ≠ j := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne j
  have K := (keep hF hn (G.fam hF) hh G.pos j ne (μ := f) lr (fun y => by rw [ev, ite_eq_left rfl]) (fun y w hw => by rw [ev, ite_eq_right hw]) fun y w _ => f0 y w).1
  have ed : ∀ w, w ≠ j → Ed (fun i j : Fin n => i ≠ j) j w := fun w hw => ⟨hw, fun t ht => by
    by_contra q; push Not at q
    exact ht t q.1 q.2 rfl⟩
  let s : Fin n → KV (fun i j : Fin n => i ≠ j) j := fun k => if q : k = j then none else some ⟨k, ed k q⟩
  have sb : Function.Bijective s := by
    refine ⟨fun a b q => ?_, ?_⟩
    · by_cases qa : a = j <;> by_cases qb : b = j <;> simp [s, qa, qb] at q ⊢
      exact q
    · rintro (_ | w)
      · exact ⟨j, by simp [s]⟩
      · exact ⟨w.1, by simp [s, w.2.1]⟩
  refine K.rel hF (Equiv.ofBijective s sb) (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun y k => ?_
  rw [one_smul]
  show _ = kX T _ j f y (s k)
  by_cases q : k = j
  · simp [s, q, tadd, kX]
  · simp [s, q, tadd, kX]

/-- LEMMA 5.5: any factors of the class, if the new vectors stay on the positive side -/
theorem slab_add (hF : FunCls F) (hn : 2 ≤ n) (hh : CV F h) (G : Good F h T) (j : Fin n) {f : S → Fin n → ℝ} (fr : ∀ k, (fun y => f y k) ∈ F) (fp : ∀ y k, 0 < h y ⬝ᵥ tadd T j f y k) : Slab F h T (tadd T j f) := by
  have G' := G.add hF j fr fp
  let a : S → Fin n → ℝ := fun y k => f y k * f y k + 1
  let b : S → Fin n → ℝ := fun y k => a y k - f y k
  have ar : ∀ k, (fun y => a y k) ∈ F := fun k => hF.add _ (hF.mul _ (fr k) _ (fr k)) _ (cls_one hF)
  have h1 := slab_addp hF hn hh G j ar fun y k => by have := mul_self_nonneg (f y k); show 0 < _ + 1; linarith
  have h2 := slab_addp hF hn hh G' j (f := b) (fun k => cls_sub hF (ar k) (fr k)) fun y k => by show 0 < f y k * f y k + 1 - f y k; nlinarith [sq_nonneg (f y k - 1 / 2)]
  have e : tadd (tadd T j f) j b = tadd T j a := by
    funext y k
    by_cases q : k = j
    · simp [tadd, q]
    · simp only [tadd, ite_eq_right q, if_true]; rw [add_assoc, ← add_smul]; simp [b]
  rw [e] at h2
  exact h1.trans hF hn hh (h2.symm hF hh)

/-! ## 2. Moves of frames -/
/-- LEMMA 5.1(a), translations of one end -/
theorem Slab.trl (hF : FunCls F) (hh : CV F h) {V V' : Type} {D : S → V → EV n} {D' : S → V' → EV n} (h1 : Slab F h D D') {d : S → EV n} (dr : CV F d) (d0 : ∀ y, h y ⬝ᵥ d y = 0) :
    Slab F h D fun y v => D' y v + (h y ⬝ᵥ D' y v) • d y := by
  obtain ⟨W, Φ, _, _, x, l, Z, e, e', f0, f1, Q⟩ := h1
  have k : ∀ y, (1 : ℝ) * (1 - (0 : EV n) ⬝ᵥ d y) = 1 := fun y => by rw [zero_dotProduct]; ring
  refine ⟨W, Φ, _, _, fun y w => T0 1 0 (d y) (x y w), fun y f => Tb 1 0 (d y) (l y f), Z, e, e', f0, f1,
    ⟨fun y => pol_lin (Q.fam.pol y) (Te 1 1 0 (d y) (k y)) _ (Tb_dot (k y)), fun y f w => ?_, fun w => CV.T0 hF (cls_one hF) (CV.zero hF) dr (Q.fam.xr w), fun f => CV.Tb hF (cls_one hF) (CV.zero hF) dr (Q.fam.lr f)⟩,
    fun y v => ?_, fun y v => ?_, fun y => ?_, fun y => ?_, Q.z0, Q.z1, Q.ne, Q.dj, Q.i0, Q.i1⟩
  · rw [← Q.fam.tab y]; exact iff_of_eq (congrArg (· = 0) (Tb_dot (k y) _ _))
  · rw [Q.x0, T0_up]; simp
  · rw [Q.x1, T0_up, dotProduct_add, dotProduct_smul, d0]; simp
  · rw [Q.l0, Tb_up]; simp
  · rw [Q.l1, Tb_up, d0]; simp

/-- finite products of positive factors, translations, changes of names, and one vector added to the others with factors in the class; all frames stay on the positive side -/
inductive Mov (F : Set (S → ℝ)) (h : S → EV n) (T : S → Fin n → EV n) : (S → Fin n → EV n) → Prop
  | refl : Mov F h T T
  | scale {U} (k : S → Fin n → ℝ) (kr : ∀ i, (fun y => k y i) ∈ F) (k0 : ∀ y i, 0 < k y i) : Mov F h T U → Mov F h T fun y i => k y i • U y i
  | tra {U} (d : S → EV n) (dr : CV F d) (d0 : ∀ y, h y ⬝ᵥ d y = 0) : Mov F h T U → Mov F h T fun y i => U y i + (h y ⬝ᵥ U y i) • d y
  | perm {U} (σ : Equiv.Perm (Fin n)) : Mov F h T U → Mov F h T fun y i => U y (σ i)
  | add {U} (j : Fin n) (f : S → Fin n → ℝ) (fr : ∀ k, (fun y => f y k) ∈ F) (fp : ∀ y k, 0 < h y ⬝ᵥ tadd U j f y k) : Mov F h T U → Mov F h T (tadd U j f)

theorem slab_self (hF : FunCls F) (hn : 2 ≤ n) (hh : CV F h) (G : Good F h T) : Slab F h T T := by
  have := slab_addp hF hn hh G ⟨0, by omega⟩ (f := fun _ _ => 1) (fun _ => cls_one hF) fun _ _ => one_pos
  exact this.trans hF hn hh (this.symm hF hh)

theorem slab_mov (hF : FunCls F) (hn : 2 ≤ n) (hh : CV F h) (G : Good F h T) {U : S → Fin n → EV n} (m : Mov F h T U) : Good F h U ∧ Slab F h T U := by
  induction m with
  | refl => exact ⟨G, slab_self hF hn hh G⟩
  | scale k kr k0 _ ih =>
    refine ⟨⟨fun i => CV.smul hF (kr i) (ih.1.cl i), fun y i => ?_, fun y z hz => ih.1.sp y z fun i => ?_⟩, ih.2.rel hF (Equiv.refl _) kr k0 fun _ _ => rfl⟩
    · rw [dotProduct_smul]; exact mul_pos (k0 y i) (ih.1.pos y i)
    · have := hz i; rw [dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (k0 y i).ne'
  | tra d dr d0 _ ih =>
    refine ⟨⟨fun i => CV.add hF (ih.1.cl i) (CV.smul hF (CV.dot hF hh (ih.1.cl i)) dr), fun y i => ?_, fun y z hz => ?_⟩, ih.2.trl hF hh dr d0⟩
    · rw [dotProduct_add, dotProduct_smul, d0, smul_zero, add_zero]; exact ih.1.pos y i
    · have e := ih.1.sp y (z + (z ⬝ᵥ d y) • h y) fun i => by
        have := hz i; rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
      have q := congrArg (· ⬝ᵥ d y) e
      simp only [add_dotProduct, smul_dotProduct, d0, smul_zero, add_zero, zero_dotProduct] at q
      rwa [q, zero_smul, add_zero] at e
  | perm σ _ ih =>
    refine ⟨⟨fun i => ih.1.cl _, fun y i => ih.1.pos y _, fun y z hz => ih.1.sp y z fun i => ?_⟩, ih.2.rel hF σ (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun _ _ => (one_smul _ _).symm⟩
    have := hz (σ.symm i); rwa [σ.apply_symm_apply] at this
  | add j f fr fp _ ih => exact ⟨ih.1.add hF j fr fp, ih.2.trans hF hn hh (slab_add hF hn hh ih.1 j fr fp)⟩

/-! ## 3. The corner of a body -/
/-- a corner, read from the table: a vertex a, an edge ab in exactly the two facets A, A', and the other edges ac of A and ad of A' at a -/
structure Cor {V Φ : Type} (Z : Φ → V → Prop) (a b c d : V) (A A' : Φ) : Prop where
  eb : Ed Z a b
  ec : Ed Z a c
  ed : Ed Z a d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  Aa : Z A a
  Ab : Z A b
  Ac : Z A c
  Ba : Z A' a
  Bb : Z A' b
  Bd : Z A' d
  two : ∀ f, Z f a → Z f b → f = A ∨ f = A'
  inA : ∀ w, Ed Z a w → Z A w → w = b ∨ w = c
  inB : ∀ w, Ed Z a w → Z A' w → w = b ∨ w = d

/-- the edges at the vertex b of the part at a -/
theorem Cor.nb {V Φ : Type} {Z : Φ → V → Prop} {a b c d : V} {A A' : Φ} (C : Cor Z a b c d A A') (o : KV Z a) : Ed (kZ Z a) (some ⟨b, C.eb⟩) o ↔ o = none ∨ o = some ⟨c, C.ec⟩ ∨ o = some ⟨d, C.ed⟩ := by
  constructor
  · intro E
    rcases o with _ | w
    · exact .inl rfl
    have wb : w.1 ≠ b := fun q => E.1 (congrArg some (Subtype.ext q))
    by_cases qA : Z A w.1
    · exact .inr (.inl (congrArg some (Subtype.ext ((C.inA w.1 w.2 qA).resolve_left wb))))
    by_cases qB : Z A' w.1
    · exact .inr (.inr (congrArg some (Subtype.ext ((C.inB w.1 w.2 qB).resolve_left wb))))
    refine .inr (.inl ?_)
    have := E.2 (some ⟨c, C.ec⟩) (by
      rintro (f | _) h1 h2
      · rcases C.two f.1 f.2 h1 with q | q
        · exact (qA (q ▸ h2)).elim
        · exact (qB (q ▸ h2)).elim
      · trivial)
    rcases this with q | q
    · exact absurd (congrArg Subtype.val (Option.some.inj q)).symm C.bc
    · exact q.symm
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp, ?_⟩
      rintro (_ | w) ht
      · exact .inr rfl
      · left
        have h1 : Z A w.1 := ht (.inl ⟨A, C.Aa⟩) C.Ab trivial
        have h2 : Z A' w.1 := ht (.inl ⟨A', C.Ba⟩) C.Bb trivial
        refine congrArg some (Subtype.ext ?_)
        rcases C.inA _ w.2 h1 with q | q
        · exact q
        · rcases C.inB _ w.2 h2 with q' | q'
          · exact q'
          · exact absurd (q.symm.trans q') C.cd
    · refine ⟨fun q => C.bc (congrArg Subtype.val (Option.some.inj q)).symm, ?_⟩
      rintro (_ | w) ht
      · exact (ht (.inr ()) trivial trivial).elim
      · have h1 : Z A w.1 := ht (.inl ⟨A, C.Aa⟩) C.Ab C.Ac
        exact (C.inA _ w.2 h1).imp (fun q => congrArg some (Subtype.ext q)) fun q => congrArg some (Subtype.ext q)
    · refine ⟨fun q => C.bd (congrArg Subtype.val (Option.some.inj q)).symm, ?_⟩
      rintro (_ | w) ht
      · exact (ht (.inr ()) trivial trivial).elim
      · have h1 : Z A' w.1 := ht (.inl ⟨A', C.Ba⟩) C.Bb C.Bd
        exact (C.inB _ w.2 h1).imp (fun q => congrArg some (Subtype.ext q)) fun q => congrArg some (Subtype.ext q)

/-- LEMMA 5.3: a body and the simplex of a corner -/
theorem slab_corner (hF : FunCls F) {h : S → EV 4} (hh : CV F h) {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    {a b c d : V} {A A' : Φ} (C : Cor Z a b c d A A') : Good F h (fun y => ![x y a, x y b, x y c, x y d]) ∧ Slab F h x fun y => ![x y a, x y b, x y c, x y d] := by
  have h2 : 2 ≤ 4 := by norm_num
  obtain ⟨μ, μr, μ0, s1, l1, P1⟩ := keep1 hF h2 P hh h0 a ⟨b, C.eb.1⟩
  have h1 : ∀ y o, 0 < h y ⬝ᵥ kX x Z a μ y o := by
    rintro y (_ | w)
    · exact h0 y a
    · show 0 < h y ⬝ᵥ (x y w.1 + μ y w.1 • x y a)
      rw [dotProduct_add, dotProduct_smul]; exact add_pos (h0 y _) (mul_pos (μ0 y _ w.2.1) (h0 y a))
  let u : KV Z a := some ⟨b, C.eb⟩
  obtain ⟨ν, νr, ν0, s2, l2, P2⟩ := keep1 hF h2 P1 hh h1 u ⟨none, by simp [u]⟩
  -- the four vertices
  let o1 : KV Z a := some ⟨c, C.ec⟩
  let o2 : KV Z a := some ⟨d, C.ed⟩
  let s : Fin 4 → KV (kZ Z a) u := ![some ⟨none, (C.nb _).2 (.inl rfl)⟩, none, some ⟨o1, (C.nb _).2 (.inr (.inl rfl))⟩, some ⟨o2, (C.nb _).2 (.inr (.inr rfl))⟩]
  have o12 : o1 ≠ o2 := fun q => C.cd (congrArg Subtype.val (Option.some.inj q))
  have sb : Function.Bijective s := by
    constructor
    · intro i j q
      fin_cases i <;> fin_cases j <;> simp [s, o1, o2, C.cd, C.cd.symm] at q ⊢
    · rintro (_ | ⟨o, ho⟩)
      · exact ⟨1, rfl⟩
      · rcases (C.nb o).1 ho with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
  let T : S → Fin 4 → EV 4 := fun y => ![x y a, x y b, x y c, x y d]
  let f1 : S → Fin 4 → ℝ := fun y => ![1, μ y b, μ y c, μ y d]
  let f2 : S → Fin 4 → ℝ := fun y => ![ν y none, 1, ν y o1, ν y o2]
  have eG : ∀ y k, tadd (tadd T 0 f1) 1 f2 y k = kX (kX x Z a μ) (kZ Z a) u ν y (s k) := fun y k => by
    fin_cases k <;> rfl
  have GT : Good F h T := by
    refine ⟨fun k => ?_, fun y k => ?_, fun y z hz => ?_⟩
    · fin_cases k <;> exact P.xr _
    · fin_cases k <;> exact h0 y _
    · refine zero_of (P2.pol y) none fun o => ?_
      obtain ⟨k, rfl⟩ := sb.2 o
      rw [← eG]
      have e : ∀ k, z ⬝ᵥ tadd T 0 f1 y k = 0 := fun k => by
        by_cases q : k = 0
        · simp only [tadd, ite_eq_left q]; exact hz 0
        · simp only [tadd, ite_eq_right q, dotProduct_add, dotProduct_smul, hz, smul_zero, add_zero]
      by_cases q : k = 1
      · rw [tadd, ite_eq_left q]; exact e 1
      · rw [tadd, ite_eq_right q, dotProduct_add, dotProduct_smul, e, e, smul_zero, add_zero]
  have fr1 : ∀ k, (fun y => f1 y k) ∈ F := fun k => by fin_cases k; exacts [cls_one hF, μr b, μr c, μr d]
  have fp1 : ∀ y k, 0 < f1 y k := fun y k => by fin_cases k; exacts [one_pos, μ0 y b C.eb.1, μ0 y c C.ec.1, μ0 y d C.ed.1]
  have fr2 : ∀ k, (fun y => f2 y k) ∈ F := fun k => by fin_cases k; exacts [νr none, cls_one hF, νr o1, νr o2]
  have fp2 : ∀ y k, 0 < f2 y k := fun y k => by
    fin_cases k
    exacts [ν0 y none ((C.nb _).2 (.inl rfl)).1, one_pos, ν0 y o1 ((C.nb _).2 (.inr (.inl rfl))).1, ν0 y o2 ((C.nb _).2 (.inr (.inr rfl))).1]
  have G1 := GT.addp hF 0 fr1 fp1
  have t1 := slab_addp hF h2 hh GT 0 fr1 fp1
  have t2 := slab_addp hF h2 hh G1 1 fr2 fp2
  have t3 : Slab F h x (tadd (tadd T 0 f1) 1 f2) := (s1.trans hF h2 hh s2).rel hF (Equiv.ofBijective s sb) (k := fun _ _ => 1) (fun _ => cls_one hF) (fun _ _ => one_pos) fun y k => by rw [one_smul]; exact eG y k
  exact ⟨GT, t3.trans hF h2 hh ((t1.trans hF h2 hh t2).symm hF hh)⟩

/-- two families of bodies whose corners differ by a finite product of moves are the ends of one slab -/
theorem slab_thm (hF : FunCls F) {h : S → EV 4} (hh : CV F h)
    {V Φ : Type} [Fintype V] [Fintype Φ] {x : S → V → EV 4} {l : S → Φ → EV 4} {Z : Φ → V → Prop} (P : Fam F x l Z) (h0 : ∀ y v, 0 < h y ⬝ᵥ x y v)
    {V' Φ' : Type} [Fintype V'] [Fintype Φ'] {x' : S → V' → EV 4} {l' : S → Φ' → EV 4} {Z' : Φ' → V' → Prop} (P' : Fam F x' l' Z') (h0' : ∀ y v, 0 < h y ⬝ᵥ x' y v)
    {a b c d : V} {A B : Φ} (C : Cor Z a b c d A B) {a' b' c' d' : V'} {A' B' : Φ'} (C' : Cor Z' a' b' c' d' A' B')
    (m : Mov F h (fun y => ![x y a, x y b, x y c, x y d]) fun y => ![x' y a', x' y b', x' y c', x' y d']) : Slab F h x x' := by
  have h2 : 2 ≤ 4 := by norm_num
  obtain ⟨G, s⟩ := slab_corner hF hh P h0 C
  obtain ⟨-, s'⟩ := slab_corner hF hh P' h0' C'
  exact (s.trans hF h2 hh (slab_mov hF h2 hh G m).2).trans hF h2 hh (s'.symm hF hh)

end PT4.Jl

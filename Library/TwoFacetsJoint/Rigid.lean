/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.If

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

h, h' and g, g' are cones over two disjoint facets in the position `Pos2`, with the face lists L, L'; T is linear and carries the vertices of h, h' to those of g, g' up to positive factors.

The joint class of two facets determines the frame map.
l1 o T is 0 on h', so it is β m1, and l2 o T = α m2, α, β > 0. So T(h_v / m1(h_v)) = β g_v / l1(g_v) and T(h'_v / m2(h'_v)) = α g'_v / l2(g'_v). So T carries the frames to β times, α times the frames, and M_g = (β/α) M_h. The factor c = β/α is (Σ M_g M_h) / (Σ M_h^2), so it is in the class, and ((1-t) + t c) M_h joins the two maps. For h = g: M_g = M_h, so α = β, T = β on all g_v, g'_v, which span R^5.

Notes on the statements. For polygons the corresponding statement needs a choice of the family; here the joint class determines the family up to positive factors and a linear map, so Theorem 1 speaks about the given family itself. No cited theorem.

=== STATEMENTS
* frm_same, nfr_congr : The joint class of two facets determines the frame map. h, h' and g, g' are cones over two disjoint facets in the position `Pos2`, with the face lists L, L'; T is linear and carries the vertices of h, h' to those of g, g' up to positive factors.
* nr_same : The normalized vertices are carried to the normalized vertices, up to one factor
* cdt_one : Restriction to the end t = 1
-/

/-! # Two facets joint: rigid

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Jc

open PT4.Dm PT4.Fp PT4.Jl unitInterval

section one

variable {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g h : V → EV 5} {g' h' : V' → EV 5} {l1 l2 m1 m2 : EV 5}

/-- the normalized vertices are carried to the normalized vertices, up to one factor -/
theorem nr_same (K' : Fac3 L' h') (P : Pos2 h h' m1 m2) (P' : Pos2 g g' l1 l2) (v0 : V) {T : EV 5 →ₗ[ℝ] EV 5} {k : V → ℝ} {k' : V' → ℝ} (k0 : ∀ v, 0 < k v) (e : ∀ v, T (h v) = k v • g v) (e' : ∀ v, T (h' v) = k' v • g' v) :
    ∃ β : ℝ, 0 < β ∧ ∀ v, T (nr m1 h v) = β • nr l1 g v := by
  obtain ⟨β, hβ⟩ := mult K' P.symm v0 (ψ := (vd l1).comp T) fun v => by
    rw [LinearMap.comp_apply, e', map_smul]; show k' v • (l1 ⬝ᵥ g' v) = 0; rw [P'.b1, smul_zero]
  have val : ∀ v, k v * (l1 ⬝ᵥ g v) = β * (m1 ⬝ᵥ h v) := fun v => by
    have := congrArg (fun φ : Dual ℝ (EV 5) => φ (h v)) hβ
    simp only [LinearMap.comp_apply, e, map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  refine ⟨β, ?_, fun v => ?_⟩
  · have a := mul_pos (k0 v0) (P'.a1 v0)
    rw [val] at a
    exact (pos_iff_pos_of_mul_pos a).2 (P.a1 v0)
  · unfold nr
    rw [map_smul, e, smul_smul, smul_smul]
    congr 1
    have q1 := (P.a1 v).ne'; have q2 := (P'.a1 v).ne'
    field_simp
    linarith [val v]

theorem frm_T {l m : EV 5} {T : EV 5 →ₗ[ℝ] EV 5} {β : ℝ} (e : ∀ v, T (nr m h v) = β • nr l g v) (a b c d : V) (j : Fin 3) : T (frm m h a b c d j) = β • frm l g a b c d j := by
  fin_cases j <;> simp [Jl.frm, map_sub, e, smul_sub]

/-- THE TWO FRAME MAPS DIFFER BY ONE POSITIVE FACTOR -/
theorem frm_same (Kh : Fac3 L h) (Kh' : Fac3 L' h') (K : Fac3 L g) (P : Pos2 h h' m1 m2) (P' : Pos2 g g' l1 l2) {T : EV 5 →ₗ[ℝ] EV 5} {k : V → ℝ} {k' : V' → ℝ} (k0 : ∀ v, 0 < k v) (k1 : ∀ v, 0 < k' v) (e : ∀ v, T (h v) = k v • g v) (e' : ∀ v, T (h' v) = k' v • g' v)
    {a b c d : V} {A B : Ft L} {a' b' c' d' : V'} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) {M N : M3} (hM : ∀ j, frm m2 h' a' b' c' d' j = ∑ i, M i j • frm m1 h a b c d i) (hN : ∀ j, frm l2 g' a' b' c' d' j = ∑ i, N i j • frm l1 g a b c d i) :
    ∃ r : ℝ, 0 < r ∧ N = r • M := by
  obtain ⟨β, b0, hb⟩ := nr_same Kh' P P' a k0 e e'
  obtain ⟨α, a0, ha⟩ := nr_same Kh P.symm P'.symm a' k1 e' e
  refine ⟨α⁻¹ * β, mul_pos (inv_pos.2 a0) b0, frm_uniq K P' C a' hN fun j => ?_⟩
  have := congrArg T (hM j)
  rw [frm_T ha, map_sum] at this
  simp only [map_smul, frm_T hb] at this
  have q : frm l2 g' a' b' c' d' j = α⁻¹ • (α • frm l2 g' a' b' c' d' j) := by rw [smul_smul, inv_mul_cancel₀ a0.ne', one_smul]
  rw [q, this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]; congr 1; ring

end one

theorem cd_cls {k : Type} (S : Set (k → ℝ)) : FunCls (CD S) :=
  ⟨fun a ha => ⟨continuous_const, _, DF.con ha, fun _ => rfl⟩,
    fun _ ⟨c, f, a, b⟩ _ ⟨c', f', a', b'⟩ => ⟨c.add c', _, a.add a', fun y => by rw [b, b']⟩,
    fun _ ⟨c, f, a, b⟩ _ ⟨c', f', a', b'⟩ => ⟨c.mul c', _, a.mul a', fun y => by rw [b, b']⟩,
    fun _ ⟨c, f, a, b⟩ h0 => ⟨c.inv₀ h0, _, a.inv, fun y => by rw [b]⟩,
    fun _ ⟨c, f, a, b⟩ _ => ⟨c.sqrt, _, a.sqrt, fun y => by rw [b]⟩⟩

/-- restriction to the end t = 1 -/
theorem cdt_one {k : Type} [Finite k] {S : Set (k → ℝ)} {f : I × S → ℝ} (h : f ∈ CDT S) : (fun x : I × S => f (1, x.2)) ∈ CDT S := by
  obtain ⟨c, a, a1, a2⟩ := h
  refine ⟨c.comp (continuous_const.prodMk continuous_snd), _, a1.comp (f := Sum.elim (fun i z => z (.inl i)) fun _ _ => ((1 : ℚ) : ℝ)) (by rintro (i | i); exacts [DF.crd _, DF.rat 1]), fun x => ?_⟩
  refine Eq.trans (congrArg a (funext fun i => ?_)) (a2 (1, x.2))
  rcases i with i | i
  · rfl
  · simp

/-- THE CONDITION DEPENDS ONLY ON THE JOINT CLASSES -/
theorem nfr_congr {k : Type} [Finite k] {S : Set (k → ℝ)} [ne : Nonempty S] {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {g h : S → V → EV 5} {g' h' : S → V' → EV 5} (gr : ∀ v a, (fun y => g y v a) ∈ CD S) (gr' : ∀ v a, (fun y => g' y v a) ∈ CD S)
    (Kh : ∀ y, Fac3 L (h y)) (Kh' : ∀ y, Fac3 L' (h' y)) (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (P : ∀ y, ∃ l1 l2, Pos2 (g y) (g' y) l1 l2)
    (T : ∀ y, ∃ (T : EV 5 →ₗ[ℝ] EV 5) (k : V → ℝ) (k' : V' → ℝ), (∀ v, 0 < k v ∧ T (h y v) = k v • g y v) ∧ ∀ v, 0 < k' v ∧ T (h' y v) = k' v • g' y v) (N : NFr (CD S) (CDT S) L L' h h') : NFr (CD S) (CDT S) L L' g g' := by
  obtain ⟨m1, m2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, NM⟩ := N
  have hF : FunCls (CD S) := cd_cls S
  obtain ⟨l1, l2, r1, r2, ps⟩ := forms_ex hF gr gr' K K' P
  obtain ⟨M0, u1, u2, u3⟩ := frm_rel hF gr gr' K K' r1 r2 ps h4 h5
  have sm : ∀ y, ∃ r : ℝ, 0 < r ∧ M0 y = r • M y := fun y => by
    obtain ⟨T, k, k', e, e'⟩ := T y
    exact frm_same (Kh y) (Kh' y) (K y) (h3 y) (ps y) (fun v => (e v).1) (fun v => (e' v).1) (fun v => (e v).2) (fun v => (e' v).2) h4 (h6 y) (u3 y)
  choose r r0 hr using sm
  have hG := cdt_cls S
  have M1 : ∀ i j, (fun x : I × S => M x.2 i j) ∈ CDT S := fun i j => by
    obtain ⟨Kc, Ho, k1, -, -, k4⟩ := NM
    have := cdt_one (k1 i j); simpa only [k4] using this
  have M2 : ∀ i j, (fun x : I × S => M0 x.2 i j) ∈ CDT S := fun i j => cdt_snd (u1 i j)
  have dM : ∀ y, (M y).det ≠ 0 := fun y => by obtain ⟨Kc, Ho, -, k2, -, k4⟩ := NM; rw [← k4]; exact k2 _
  let q : M3 → M3 → ℝ := fun X Y => ∑ i, ∑ j, X i j * Y i j
  have qp : ∀ y, 0 < q (M y) (M y) := fun y => by
    by_contra z; push Not at z
    have nn : ∀ i, 0 ≤ ∑ j, M y i j * M y i j := fun i => Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have z0 := le_antisymm z (Finset.sum_nonneg fun i _ => nn i)
    refine dM y ?_
    have : M y = 0 := by
      ext i j
      have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 z0 i (Finset.mem_univ _)
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 a j (Finset.mem_univ _))
    rw [this]; simp
  have rq : ∀ y, r y = q (M0 y) (M y) * (q (M y) (M y))⁻¹ := fun y => by
    have : q (M0 y) (M y) = r y * q (M y) (M y) := by
      simp only [q, hr y, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, mul_assoc, mul_inv_cancel₀ (qp y).ne', mul_one]
  have qG : ∀ {X Y : S → M3}, (∀ i j, (fun x : I × S => X x.2 i j) ∈ CDT S) → (∀ i j, (fun x : I × S => Y x.2 i j) ∈ CDT S) → (fun x : I × S => q (X x.2) (Y x.2)) ∈ CDT S := fun {X Y} hX hY => by
    have := hG.add _ (hG.add _ (hG.add _ (hG.add _ (hG.mul _ (hX 0 0) _ (hY 0 0)) _ (hG.mul _ (hX 0 1) _ (hY 0 1))) _ (hG.mul _ (hX 0 2) _ (hY 0 2))) _ (hG.add _ (hG.add _ (hG.mul _ (hX 1 0) _ (hY 1 0)) _ (hG.mul _ (hX 1 1) _ (hY 1 1))) _ (hG.mul _ (hX 1 2) _ (hY 1 2)))) _ (hG.add _ (hG.add _ (hG.mul _ (hX 2 0) _ (hY 2 0)) _ (hG.mul _ (hX 2 1) _ (hY 2 1))) _ (hG.mul _ (hX 2 2) _ (hY 2 2)))
    simpa only [q, Fin.sum_univ_three] using this
  have rG : (fun x : I × S => r x.2) ∈ CDT S := by
    simp only [rq]; exact hG.mul _ (qG M2 M1) _ (hG.inv _ (qG M1 M1) fun x => (qp x.2).ne')
  have cp : ∀ x : I × S, 0 < (1 - x.1.1) + x.1.1 * r x.2 := fun x => by
    rcases x.1.2.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h (r0 x.2); have := x.1.2.2; linarith
  refine ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M0, r1, r2, ps, h4, h5, u3, NM.cat (Q := fun x => ((1 - x.1.1) + x.1.1 * r x.2) • M x.2) (fun i j => ?_) (fun x => ?_) (fun y => ?_) fun y => ?_⟩
  · exact hG.mul _ (hG.add _ (cls_sub hG (cls_one hG) (cdt_tm S)) _ (hG.mul _ (cdt_tm S) _ rG)) _ (M1 i j)
  · rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (cp x).ne') (dM _)
  · simp
  · simp [hr y]

end PT4.Jf

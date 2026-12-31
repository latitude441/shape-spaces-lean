/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.SmallCore

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The small copies: linear maps and the growth of the slab.
(t, x) -> (t/s, A x - t (1 - 1/s) c0) is the identity at t = 0 up to A, and takes (1, x) to (1/s)(1, c0 + s (A x - c0)). The form (p, q) goes to (s p + (s - 1) q(c), q B). At (1, 0) this is l(1, 0) + (s - 1) l(1, c). The form of the first end gets the factor 1/s, the vertices of the second end get the factor s. For `box_pos`: c is the middle of the vertices of the box with the signs v and -v; some vertex of the box is not on the facet l.

Notes on the statements. No cited theorem.

=== STATEMENTS
* slab_grow, box_pos, bigK : The small copies: linear maps and the growth of the slab.
-/

/-! # Facets joint compact: small copies

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

theorem cnF (S : Type) [TopologicalSpace S] : FunCls (Cn S) := PT4.Jl.cont_cls S

/-- one constant for finitely many conditions over a compact S -/
theorem bigK {S : Type} [TopologicalSpace S] [CompactSpace S] {ι : Type} [Finite ι] {a b : S → ι → ℝ} (ha : ∀ i, Continuous fun y => a y i) (hb : ∀ i, Continuous fun y => b y i) (b0 : ∀ y i, 0 < b y i) : ∃ K : ℝ, 0 < K ∧ ∀ N, K ≤ N → ∀ y i, 0 < a y i + N * b y i := by
  obtain ⟨N, NF, N0, h⟩ := PT4.Jl.big (cnF S) ha hb b0
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := N) (Continuous.continuousOn NF)
  refine ⟨|C| + 1, by positivity, fun M hM y i => ?_⟩
  have h1 := hC y (Set.mem_univ y)
  rw [Real.norm_eq_abs] at h1
  have h2 := le_abs_self (N y); have h3 := le_abs_self C
  have := mul_le_mul_of_nonneg_right (show N y ≤ M by linarith) (b0 y i).le
  linarith [h y i]

/-- a matrix with an inverse as a linear bijection -/
def mE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : A * B = 1) (h' : B * A = 1) : EV n ≃ₗ[ℝ] EV n where
  toFun v := A *ᵥ v
  invFun v := B *ᵥ v
  map_add' := mulVec_add A
  map_smul' t v := mulVec_smul A t v
  left_inv v := by show B *ᵥ (A *ᵥ v) = v; rw [mulVec_mulVec, h', one_mulVec]
  right_inv v := by show A *ᵥ (B *ᵥ v) = v; rw [mulVec_mulVec, h, one_mulVec]

theorem mE_dot {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h' : B * A = 1) (p q : EV n) : (p ᵥ* B) ⬝ᵥ A *ᵥ q = p ⬝ᵥ q := by
  rw [dotProduct_mulVec, vecMul_vecMul, h', vecMul_one]

/-- (t, v) -> (t, A v) -/
def uE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : A * B = 1) (h' : B * A = 1) : EV (n + 1) ≃ₗ[ℝ] EV (n + 1) where
  toFun u := up (u 0) (A *ᵥ Fin.tail u)
  invFun u := up (u 0) (B *ᵥ Fin.tail u)
  map_add' u w := by
    rw [up_add]; congr 1
    rw [← mulVec_add]; rfl
  map_smul' t u := by
    rw [RingHom.id_apply, up_smul]; congr 1
    rw [← mulVec_smul]; rfl
  left_inv u := by simp only [up_zero, up_tail]; rw [mulVec_mulVec, h', one_mulVec, up_eta]
  right_inv u := by simp only [up_zero, up_tail]; rw [mulVec_mulVec, h, one_mulVec, up_eta]

theorem uE_dot {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h' : B * A = 1) (p q : EV (n + 1)) : up (p 0) (Fin.tail p ᵥ* B) ⬝ᵥ up (q 0) (A *ᵥ Fin.tail q) = p ⬝ᵥ q := by
  rw [up_dot, mE_dot h']; conv_rhs => rw [← up_eta p, ← up_eta q, up_dot]

section

variable {S : Type} [TopologicalSpace S]

theorem cv_mul {n : ℕ} {A : S → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ a b, Continuous fun y => A y a b) {u : S → EV n} (hu : CV (Cn S) u) : CV (Cn S) fun y => A y *ᵥ u y := fun a =>
  show Continuous fun y => ∑ b, A y a b * u y b from cls_sum (cnF S) _ _ fun b _ => (hA a b).mul (hu b)

theorem cv_vmul {n : ℕ} {A : S → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ a b, Continuous fun y => A y a b) {u : S → EV n} (hu : CV (Cn S) u) : CV (Cn S) fun y => u y ᵥ* A y := fun b =>
  show Continuous fun y => ∑ a, u y a * A y a b from cls_sum (cnF S) _ _ fun a _ => (hu a).mul (hA a b)

/-- **THE SLAB, MOVED TO THE CONSTANT PLACE AND WITH A LARGER SECOND END, HAS (6.1)** -/
theorem slab_grow {n : ℕ} {h : S → EV n} {V V' W Φ : Type} [Fintype W] [Fintype Φ] {D : S → V → EV n} {D' : S → V' → EV n} {x : S → W → EV (n + 1)} {l : S → Φ → EV (n + 1)} {Z : Φ → W → Prop} {e : V → W} {e' : V' → W} {f0 f1 : Φ}
    (Q : SlabD (Cn S) h D D' x l Z e e' f0 f1) (h1 : ∀ y v, h y ⬝ᵥ D' y v = 1) {A B : S → Matrix (Fin n) (Fin n) ℝ} (Ac : ∀ a b, Continuous fun y => A y a b) (Bc : ∀ a b, Continuous fun y => B y a b) (AB : ∀ y, A y * B y = 1) (BA : ∀ y, B y * A y = 1)
    {h0 c0 : EV n} {c : S → EV n} (hA : ∀ y, h0 ᵥ* A y = h y) (cA : ∀ y, A y *ᵥ c y = c0) (hc : ∀ y, h y ⬝ᵥ c y = 1) {s : ℝ} (s0 : 0 < s) (sp : ∀ y f, f ≠ f0 → f ≠ f1 → 0 < l y f ⬝ᵥ up 1 0 + (s - 1) * (l y f ⬝ᵥ up 1 (c y))) :
    SlabM (fun _ => h0) (fun y v => A y *ᵥ D y v) fun y v => c0 + s • (A y *ᵥ D' y v - c0) := by
  classical
  have hF := cnF S
  let c1 : EV n := (s⁻¹ - 1) • c0
  have k : s * (s⁻¹ - (0 : EV n) ⬝ᵥ c1) = 1 := by rw [zero_dotProduct, sub_zero, mul_inv_cancel₀ s0.ne']
  have cB : ∀ y, B y *ᵥ c0 = c y := fun y => by rw [← cA y, mulVec_mulVec, BA, one_mulVec]
  have hB : ∀ y, h y ᵥ* B y = h0 := fun y => by rw [← hA y, vecMul_vecMul, AB, vecMul_one]
  let x1 : S → W → EV (n + 1) := fun y w => T0 s⁻¹ 0 c1 (up (x y w 0) (A y *ᵥ Fin.tail (x y w)))
  let l1 : S → Φ → EV (n + 1) := fun y f => PT4.Jl.Tb s 0 c1 (up (l y f 0) (Fin.tail (l y f) ᵥ* B y))
  have dt : ∀ y f w, l1 y f ⬝ᵥ x1 y w = l y f ⬝ᵥ x y w := fun y f w => (Tb_dot k _ _).trans (uE_dot (BA y) _ _)
  have P1 : ∀ y, Pol (x1 y) (l1 y) := fun y => pol_lin (pol_lin (Q.fam.pol y) (uE (A y) (B y) (AB y) (BA y)) (fun p => up (p 0) (Fin.tail p ᵥ* B y)) (uE_dot (BA y))) (Te s⁻¹ s 0 c1 k) (PT4.Jl.Tb s 0 c1) (Tb_dot k)
  let kv : W → ℝ := fun w => if Z f1 w then s else 1
  let kf : Φ → ℝ := fun f => if f = f0 then s⁻¹ else 1
  have kv0 : ∀ w, 0 < kv w := fun w => by simp only [kv]; split_ifs; exacts [s0, one_pos]
  have kf0 : ∀ f, 0 < kf f := fun f => by simp only [kf]; split_ifs; exacts [inv_pos.2 s0, one_pos]
  have xr : ∀ w, CV (Cn S) fun y => x1 y w := fun w => CV.T0 hF continuous_const (CV.zero hF) (fun _ => continuous_const) (CV.up (Q.fam.xr w 0) (cv_mul Ac (Q.fam.xr w).tail))
  have lr : ∀ f, CV (Cn S) fun y => l1 y f := fun f => CV.Tb hF continuous_const (CV.zero hF) (fun _ => continuous_const) (CV.up (Q.fam.lr f 0) (cv_vmul Bc (Q.fam.lr f).tail))
  have l10 : ∀ y f, l1 y f = up (l y f ⬝ᵥ up 1 0 + (s - 1) * (l y f ⬝ᵥ up 1 (c y))) (Fin.tail (l y f) ᵥ* B y) := fun y f => by
    show PT4.Jl.Tb _ _ _ _ = _
    rw [Tb_up, smul_zero, sub_zero, ← dotProduct_mulVec, mulVec_smul, cB, dotProduct_smul, smul_eq_mul]
    congr 1
    conv_rhs => rw [← up_eta (l y f), up_dot, up_dot]
    simp only [up_tail, up_zero, dotProduct_zero]
    have := mul_inv_cancel₀ s0.ne'
    linear_combination -(Fin.tail (l y f) ⬝ᵥ c y) * this
  refine ⟨W, Φ, inferInstance, inferInstance, fun y w => kv w • x1 y w, fun y f => kf f • l1 y f, Z, e, e', f0, f1, ⟨⟨fun y => pol_scale (P1 y) kv0 kf0, fun y f w => ?_, fun w => CV.smul hF continuous_const (xr w), fun f => CV.smul hF continuous_const (lr f)⟩, fun y v => ?_, fun y v => ?_, fun y => ?_, fun y => ?_, Q.z0, Q.z1, Q.ne, Q.dj, Q.i0, Q.i1⟩, fun y f n0 n1 => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, dt, smul_eq_mul, smul_eq_mul, mul_eq_zero, or_iff_right (kf0 f).ne', mul_eq_zero, or_iff_right (kv0 w).ne']; exact Q.fam.tab y f w
  · have n1 : ¬ Z f1 (e v) := fun q => by
      obtain ⟨u, hu⟩ := (Q.z1 _).1 q
      exact Q.dj u (hu ▸ (Q.z0 _).2 ⟨v, rfl⟩)
    simp only [kv, if_neg n1, one_smul, x1]
    rw [Q.x0, T0_up]; simp
  · have y1 : Z f1 (e' v) := (Q.z1 _).2 ⟨v, rfl⟩
    simp only [kv, if_pos y1, x1]
    have a1 : h0 ⬝ᵥ c0 = 1 := by rw [← cA y, dotProduct_mulVec, hA, hc]
    have a2 : h0 ⬝ᵥ (A y *ᵥ D' y v) = 1 := by rw [dotProduct_mulVec, hA, h1]
    rw [Q.x1, T0_up, up_smul, h1, dotProduct_add, dotProduct_smul, dotProduct_sub, a1, a2]
    simp only [up_zero, up_tail, zero_dotProduct, sub_self, smul_zero, add_zero, mul_one, one_smul, c1]
    rw [mul_inv_cancel₀ s0.ne']
    congr 1
    rw [smul_add, smul_smul, smul_sub, mul_sub, mul_inv_cancel₀ s0.ne', mul_one, sub_smul, one_smul]; abel
  · show kf f0 • l1 y f0 = _
    rw [l10, Q.l0]; simp only [kf, if_pos rfl, up_dot, up_smul, up_tail]
    simp only [zero_vecMul, smul_zero, zero_dotProduct, add_zero, mul_one]
    congr 1
    rw [show (1 : ℝ) + (s - 1) = s by ring, inv_mul_cancel₀ s0.ne']
  · show kf f1 • l1 y f1 = _
    rw [l10, Q.l1]; simp only [kf, if_neg Q.ne.symm, one_smul, up_dot, up_tail]
    rw [hB, dotProduct_zero, hc]
    congr 1; ring
  · show 0 < (kf f • l1 y f) ⬝ᵥ _
    simp only [kf, if_neg n0, one_smul]
    rw [l10, up_dot, dotProduct_zero]
    have := sp y f n0 n1; linarith

theorem wb_neg (s : Fin 3 → Bool) : wb s + wb (fun k => !s k) = (2 : ℝ) • Pi.single 0 1 := by
  funext k; refine Fin.cases ?_ (fun k => ?_) k
  · simp [wb]; norm_num
  · simp only [wb, Pi.add_apply, cons_val_succ, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero k), smul_zero]
    by_cases q : s k = true <;> simp [q]

/-- **THE FORMS ARE POSITIVE AT THE CENTRE OF THE BOX** -/
theorem box_pos {h : S → EV 4} {V W Φ : Type} [Fintype W] [Fintype Φ] {D : S → V → EV 4} {M : S → M4} {x : S → W → EV 5} {l : S → Φ → EV 5} {Z : Φ → W → Prop} {e : V → W} {e' : (Fin 3 → Bool) → W} {f0 f1 : Φ}
    (Q : SlabD (Cn S) h D (fun y => bx (M y)) x l Z e e' f0 f1) (h1 : ∀ y v, h y ⬝ᵥ bx (M y) v = 1) (y : S) (f : Φ) (hf : f ≠ f1) : 0 < l y f ⬝ᵥ up 1 (M y *ᵥ Pi.single 0 1) := by
  obtain ⟨w, w1, w2⟩ : ∃ w, l y f1 ⬝ᵥ x y w = 0 ∧ l y f ⬝ᵥ x y w ≠ 0 := by
    by_contra q; push Not at q; exact hf (sub_eq (Q.fam.pol y) q)
  obtain ⟨v, rfl⟩ := (Q.z1 w).1 ((Q.fam.tab y f1 w).1 w1)
  have a := pol_pos (Q.fam.pol y) w2
  have b := (Q.fam.pol y).nn f (e' fun k => !v k)
  have e1 : up (1 : ℝ) (M y *ᵥ Pi.single 0 1) = (1 / 2 : ℝ) • (x y (e' v) + x y (e' fun k => !v k)) := by
    rw [Q.x1, Q.x1, h1, h1, up_add, up_smul]
    show _ = up _ ((1 / 2 : ℝ) • (M y *ᵥ wb v + M y *ᵥ wb _))
    rw [← mulVec_add, wb_neg, mulVec_smul, smul_smul]; norm_num
  rw [e1, dotProduct_smul, dotProduct_add, smul_eq_mul]; linarith

end

end PT4.Jq

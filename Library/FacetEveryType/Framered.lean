/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.StepDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The way back from the window to every star.
MAIN RESULT. The three Props stay hypotheses; nothing is said here about their truth.
WORDS. `fr A a h` = the matrix of L_h : y -> A y + (-h.y/a - tauv . A y)(1,0,0,0,0). `psh B p` = the forms p in the frame B: (psh B p) e = p e B^(-1), so p e . y = (psh B p) e . (B y).
(1) `fr_h`: tauv_0 = 1, so tauv . L_h y = -h.y/a, that is h.y = a ((-tauv) . L_h y), for each A, a /= 0, h.
(2) Let (h0; p0 + c(p0) h0) be a star, and L, a from `FrameEx`, with the matrix A. Then tauv A = -h0/a, so fr A a h0 = A, invertible. (A',a',h,p) -> psh (fr A' a' h) p is continuous where the determinant is not 0 (`psh_cont`). So by `InWinOpen` and the density of the rational numbers there are rational A', a' > 0 such that B = fr A' a' h0 is invertible and psh B (p0 + c(p0) h0) is `InWin`.
(3) phi(p) = psh B p is a homeomorphism of all lists of forms (inverse P -> P B). h0 B^(-1) = -a' tauv, so psh B (p + c(p) h0) = phi(p) + c'(phi(p)) tauv = thn c' (phi p) with c'(P) = -a' c(phi^(-1) P), and c' is continuous near phi(p0). `WinDense` gives phi(p0) in the closure of the interior of { P : WGood (thn c' P) }. Closure and interior go back through the homeomorphism phi: p0 is in the closure of the interior of { p : WGood (psh B (p + c(p) h0)) }.
(4) `frame_good`: WGood (psh B q) implies GoodStar h0 q. `star_gl` gives the star. By continuity at (h0; q) there is ONE de > 0 such that for |h - h0| < de, |p - q| < de the matrix fr A' a' h is invertible and |psh (fr A' a' h) p - psh B q| < ep, where ep is the number of WGood. de is chosen before k and does not depend on it. A list (h_j; p_j) with algebraic numbers in this neighbourhood goes to P_j = psh (fr A' a' h_j) p_j, algebraic (determinants, `alg_inv`), so (-tauv; P_j) is served, and `Served.gl` with L_(h_j) and the factors a', 1 gives Served h p.

Notes on the statements. The set of good p is a set of full lists of forms p : I -> R^5, as in `DenseHost`. No cited theorem, no table, no case list.

=== STATEMENTS
* star_gl : `Star` goes with a linear bijection and a positive factor of h
* leq : The bijection of an invertible matrix
-/

/-! # Facet every type: framered

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pf

open PT4.Fv PT4.Pa PT4.Pb

open PT4.Fk (dv vd dv_dot vd_apply)

theorem vext {x y : E5} (h : ∀ z, x ⬝ᵥ z = y ⬝ᵥ z) : x = y := by
  ext i; have := h (Pi.single i 1); simpa [dotProduct_single] using this

/-! ## 1. Stars under linear bijections -/
/-- `Star` goes with a linear bijection and a positive factor of h -/
theorem star_gl {I : Type} [Fintype I] {h h' : E5} {p p' : I → E5} (H : Star h' p') (L : E5 ≃ₗ[ℝ] E5) {a : ℝ} (a0 : 0 < a)
    (hh : ∀ y, h ⬝ᵥ y = a * (h' ⬝ᵥ L y)) (hp : ∀ e y, p e ⬝ᵥ y = p' e ⬝ᵥ L y) : Star h p where
  pt y h1 h2 := by
    have := H.pt (L y) ((mul_eq_zero.1 ((hh y).symm.trans h1)).resolve_left a0.ne') fun e => (hp e y).symm.trans (h2 e)
    exact (LinearEquiv.map_eq_zero_iff L).1 this
  ind y y0 h1 h2 b c hc hs := by
    have := H.ind (L y) (fun k => y0 ((LinearEquiv.map_eq_zero_iff L).1 k)) ((mul_eq_zero.1 ((hh y).symm.trans h1)).resolve_left a0.ne')
      (fun e => by rw [← hp]; exact h2 e) (b * a) c (fun e k => hc e (by rwa [hp])) (vext fun z => by
        have := congrArg (· ⬝ᵥ L.symm z) hs
        simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, hh, hp, LinearEquiv.apply_symm_apply, smul_eq_mul, zero_dotProduct] at this ⊢
        rw [mul_assoc]; exact this)
    exact ⟨(mul_eq_zero.1 this.1).resolve_right a0.ne', this.2⟩
  fac e := by
    obtain ⟨y, h1, h2, h3⟩ := H.fac e
    exact ⟨L.symm y, by rw [hh, LinearEquiv.apply_symm_apply, h1, mul_zero], by rw [hp, LinearEquiv.apply_symm_apply, h2], fun e' k => by rw [hp, LinearEquiv.apply_symm_apply]; exact h3 e' k⟩
  up := by
    obtain ⟨u, h1, h2⟩ := H.up
    exact ⟨L.symm u, by rw [hh, LinearEquiv.apply_symm_apply]; exact mul_neg_of_pos_of_neg a0 h1, fun e => by rw [hp, LinearEquiv.apply_symm_apply]; exact h2 e⟩

/-! ## 2. The frame of a form h -/
/-- the matrix of L_h : y ↦ A y + (- h.y / a - tauv . A y) (1,0,0,0,0) -/
noncomputable def fr (A : Fin 5 → Fin 5 → ℝ) (a : ℝ) (h : E5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => A i j + if i = 0 then -(h j / a) - ∑ l, tauv l * A l j else 0

/-- the forms p in the frame with the matrix B -/
noncomputable def psh {I : Type} (B : Matrix (Fin 5) (Fin 5) ℝ) (p : I → E5) : I → E5 := fun e => p e ᵥ* B⁻¹

theorem fr_tau (A : Fin 5 → Fin 5 → ℝ) (a : ℝ) (h : E5) (j : Fin 5) : (tauv ᵥ* fr A a h) j = -(h j / a) := by
  simp [vecMul, dotProduct, Fin.sum_univ_five, fr, tauv]; ring

theorem fr_h (A : Fin 5 → Fin 5 → ℝ) {a : ℝ} (a0 : a ≠ 0) (h : E5) (y : E5) : h ⬝ᵥ y = a * ((-tauv) ⬝ᵥ (fr A a h *ᵥ y)) := by
  have : tauv ᵥ* fr A a h = (-a⁻¹) • h := by ext j; rw [fr_tau, Pi.smul_apply, smul_eq_mul]; ring
  rw [neg_dotProduct, dotProduct_mulVec, this, smul_dotProduct, smul_eq_mul]; field_simp

theorem psh_dot {I : Type} {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : B.det ≠ 0) (p : I → E5) (e : I) (y : E5) : p e ⬝ᵥ y = psh B p e ⬝ᵥ (B *ᵥ y) := by
  rw [psh, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB), vecMul_one]

/-- the bijection of an invertible matrix -/
theorem leq {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : B.det ≠ 0) : ∃ L : E5 ≃ₗ[ℝ] E5, ∀ y, L y = B *ᵥ y := by
  have u := isUnit_iff_ne_zero.2 hB
  exact ⟨LinearEquiv.ofLinearMap (mulVecLin B) (mulVecLin B⁻¹) (by rw [← mulVecLin_mul, mul_nonsing_inv _ u, mulVecLin_one]) (by rw [← mulVecLin_mul, nonsing_inv_mul _ u, mulVecLin_one]), fun y => rfl⟩

/-! ## 4. Continuity -/
theorem cmp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) (f : X → Y) (x : X) (hg : ContinuousAt g (f x)) (hf : ContinuousAt f x) : ContinuousAt (fun x => g (f x)) x :=
  ContinuousAt.comp hg hf

theorem fr_cont {A : Fin 5 → Fin 5 → ℝ} {a : ℝ} (a0 : a ≠ 0) (h : E5) : ContinuousAt (fun x : ((Fin 5 → Fin 5 → ℝ) × ℝ) × E5 => fr x.1.1 x.1.2 x.2) ((A, a), h) := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  simp only [fr, of_apply]
  by_cases k : i = 0
  · simp only [k, ite_true]
    have : ContinuousAt (fun x : ((Fin 5 → Fin 5 → ℝ) × ℝ) × E5 => x.2 j / x.1.2) ((A, a), h) := ContinuousAt.div (by fun_prop) (by fun_prop) a0
    fun_prop
  · simp only [k, ite_false]; fun_prop

theorem inv_cont {B : Matrix (Fin 5) (Fin 5) ℝ} (hB : B.det ≠ 0) : ContinuousAt (fun B : Matrix (Fin 5) (Fin 5) ℝ => B⁻¹) B := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact ((continuous_id.matrix_det).continuousAt.inv₀ hB).smul (continuous_id.matrix_adjugate).continuousAt

theorem psh_cont {I : Type} {A : Fin 5 → Fin 5 → ℝ} {a : ℝ} (a0 : a ≠ 0) {h : E5} (hd : (fr A a h).det ≠ 0) (p : I → E5) :
    ContinuousAt (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => psh (fr x.1.1.1 x.1.1.2 x.1.2) x.2) (((A, a), h), p) := by
  have c1 : ContinuousAt (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => (fr x.1.1.1 x.1.1.2 x.1.2)⁻¹) (((A, a), h), p) :=
    cmp (fun B : Matrix (Fin 5) (Fin 5) ℝ => B⁻¹) (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => fr x.1.1.1 x.1.1.2 x.1.2) (((A, a), h), p) (inv_cont hd)
      (cmp (fun x : ((Fin 5 → Fin 5 → ℝ) × ℝ) × E5 => fr x.1.1 x.1.2 x.2) (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => x.1) (((A, a), h), p) (fr_cont a0 h) continuousAt_fst)
  have c2 : Continuous fun y : Matrix (Fin 5) (Fin 5) ℝ × (I → E5) => fun e => y.2 e ᵥ* y.1 :=
    continuous_pi fun e => Continuous.matrix_vecMul ((continuous_apply e).comp continuous_snd) continuous_fst
  exact cmp (fun y : Matrix (Fin 5) (Fin 5) ℝ × (I → E5) => fun e => y.2 e ᵥ* y.1) (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => ((fr x.1.1.1 x.1.1.2 x.1.2)⁻¹, x.2)) (((A, a), h), p)
    c2.continuousAt (c1.prodMk continuousAt_snd)

/-! ## 6. The way back -/
theorem dns : DenseRange fun x : (Fin 5 → Fin 5 → ℚ) × ℚ => ((fun i j => (x.1 i j : ℝ), (x.2 : ℝ)) : (Fin 5 → Fin 5 → ℝ) × ℝ) :=
  DenseRange.prodMap (f := fun x : Fin 5 → Fin 5 → ℚ => fun i j => (x i j : ℝ)) (DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast) Rat.denseRange_cast

end PT4.Pf

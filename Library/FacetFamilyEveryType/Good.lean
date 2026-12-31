/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef
public import Library.FacetGeneric.Family
public import Library.FacetLists.Reg
public import Library.FacetEveryType.Alg
public import Library.FacetEveryType.Cut
public import Library.FacetEveryType.HostPol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Good tables at all corners at once for families, from `FamHost`.
(gl) R_y -> M(y)^(-1) R_y; if y is over L, then M(y)^(-1) has its entries in L; the lock is the old one after M(y). (one corner, all corners) As; the points p near p0 are taken rational, so the change of frame is rational.

Notes on the statements. No cited theorem.

=== STATEMENTS
* RQ : If `FamHost` holds, then for each capped cone and each number of cuts there are RATIONAL tables, one for each edge, in a given neighbourhood of the explicit table, such that the limit star at each corner is good for families (`good_tablesR`). `RQ` is the field Q as a subfield of R; a constant in it is a regular function.
* gl_core : One linear bijection and positive factors for each state
-/

/-! # Facet family every type: good

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fa

open PT4.Fv PT4.Pa PT4.Fp PT4.Fk PT4.Cls

/-- one linear bijection and positive factors for each state -/
theorem gl_core {K I U S : Type} [Fintype I] [Fintype U] [Fintype S] {h h' : K → E5} {p p' : K → I → E5} {x : K → U → E5} {s : K → S → E5} {Z : Option I ⊕ S → U → Prop}
    (h1 : ∀ j, Pol (x j) (fct (h' j) (p' j) (s j))) (h2 : ∀ j f u, fct (h' j) (p' j) (s j) f ⬝ᵥ x j u = 0 ↔ Z f u) (h3 : ∀ j y, h' j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p' j e ⬝ᵥ y) → ∀ σ, 0 ≤ s j σ ⬝ᵥ y)
    (L : K → E5 ≃ₗ[ℝ] E5) (a : K → ℝ) (b : K → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ L j y)) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ L j y)) :
    ∃ s' : K → S → E5, (∀ j, Pol (fun u => (L j).symm (x j u)) (fct (h j) (p j) (s' j))) ∧ (∀ j f u, fct (h j) (p j) (s' j) f ⬝ᵥ (L j).symm (x j u) = 0 ↔ Z f u) ∧
      ∀ j y, h j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p j e ⬝ᵥ y) → ∀ σ, 0 ≤ s' j σ ⬝ᵥ y := by
  let s' : K → S → E5 := fun j σ => dv ((vd (s j σ)).comp (L j).toLinearMap)
  have hs : ∀ j σ y, s' j σ ⬝ᵥ y = s j σ ⬝ᵥ L j y := fun j σ y => dv_dot _ _
  -- the factor of a facet
  let κ : ∀ _ : K, Option I ⊕ S → ℝ := fun j => fun
    | .inl none => a j
    | .inl (some e) => b j e
    | .inr _ => 1
  have k0 : ∀ j f, 0 < κ j f := by rintro j ((_ | e) | σ); exacts [a0 j, b0 j e, one_pos]
  have val : ∀ j f y, fct (h j) (p j) (s' j) f ⬝ᵥ y = κ j f * (fct (h' j) (p' j) (s j) f ⬝ᵥ L j y) := by
    rintro j ((_ | e) | σ) y
    · show (-h j) ⬝ᵥ y = a j * ((-h' j) ⬝ᵥ L j y)
      rw [neg_dotProduct, neg_dotProduct, hh]; ring
    · exact hp j e y
    · show s' j σ ⬝ᵥ y = 1 * (s j σ ⬝ᵥ L j y)
      rw [hs, one_mul]
  have vx : ∀ j f u, fct (h j) (p j) (s' j) f ⬝ᵥ (L j).symm (x j u) = κ j f * (fct (h' j) (p' j) (s j) f ⬝ᵥ x j u) := fun j f u => by rw [val, LinearEquiv.apply_symm_apply]
  have cL : ∀ j y (c : ℝ) z, L j y = c • z → y = c • (L j).symm z := fun j y c z e => by rw [← map_smul, ← e, LinearEquiv.symm_apply_apply]
  -- a form in the other frame
  have fr : ∀ (j) (y : E5) z, dv ((vd y).comp (L j).symm.toLinearMap) ⬝ᵥ z = y ⬝ᵥ (L j).symm z := fun j y z => dv_dot _ _
  refine ⟨s', fun j => ?_, fun j f u => ?_, fun j y y1 y2 σ => ?_⟩
  · have P := h1 j
    refine
      { nn := fun f u => by rw [vx]; exact mul_nonneg (k0 j f).le (P.nn f u)
        pos := ?_
        nz := fun f => by obtain ⟨u, hu⟩ := P.nz f; exact ⟨u, by rw [vx]; exact mul_pos (k0 j f) hu⟩
        kv := fun u y hy => ?_
        kf := fun f y hy => ?_
        iv := fun u u' c hc => P.iv u u' c ?_
        jf := fun f g c hc => ?_
        comp := fun y hy => ?_ }
    · obtain ⟨l, hl⟩ := P.pos
      exact ⟨dv ((vd l).comp (L j).toLinearMap), fun u => by rw [dv_dot]; show 0 < l ⬝ᵥ L j ((L j).symm (x j u)); rw [LinearEquiv.apply_symm_apply]; exact hl u⟩
    · obtain ⟨c, hc⟩ := P.kv u (L j y) fun f hf => by
        have := hy f (by rw [vx, hf, mul_zero])
        rw [val] at this; exact (mul_eq_zero.1 this).resolve_left (k0 j f).ne'
      exact ⟨c, cL j y c _ hc⟩
    · obtain ⟨c, hc⟩ := P.kf f (dv ((vd y).comp (L j).symm.toLinearMap)) fun u hu => by
        rw [fr]; exact hy u (by rw [vx, hu, mul_zero])
      refine ⟨c / κ j f, ?_⟩
      have : ∀ z, y ⬝ᵥ z = (c / κ j f) * (fct (h j) (p j) (s' j) f ⬝ᵥ z) := fun z => by
        have e := congrArg (· ⬝ᵥ L j z) hc
        simp only [fr, LinearEquiv.symm_apply_apply, smul_dotProduct, smul_eq_mul] at e
        rw [e, val]; have := (k0 j f).ne'; field_simp
      ext i
      have := this (Pi.single i 1)
      simpa [dotProduct_single] using this
    · have := congrArg (L j) hc
      rwa [map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
    · refine P.jf f g (c * κ j f / κ j g) ?_
      have : ∀ z, fct (h' j) (p' j) (s j) g ⬝ᵥ z = (c * κ j f / κ j g) * (fct (h' j) (p' j) (s j) f ⬝ᵥ z) := fun z => by
        have e := congrArg (· ⬝ᵥ (L j).symm z) hc
        simp only [smul_dotProduct, smul_eq_mul, val, LinearEquiv.apply_symm_apply] at e
        have := (k0 j g).ne'
        field_simp; linarith
      ext i
      have := this (Pi.single i 1)
      simpa [dotProduct_single] using this
    · obtain ⟨c, c0, hc⟩ := P.comp (L j y) fun f => by
        have := hy f; rw [val] at this; exact nonneg_of_mul_nonneg_right this (k0 j f)
      refine ⟨c, c0, ?_⟩
      have := congrArg (L j).symm hc
      rw [LinearEquiv.symm_apply_apply, map_sum] at this
      rw [this]; exact Finset.sum_congr rfl fun u _ => by rw [map_smul]
  · rw [vx, mul_eq_zero, or_iff_right (k0 j f).ne', h2]
  · rw [hs]
    refine h3 j (L j y) ?_ (fun e => ?_) σ
    · have := hh j y; rw [y1] at this; exact (mul_eq_zero.1 this.symm).resolve_left (a0 j).ne'
    · have := y2 e; rw [hp] at this; exact nonneg_of_mul_nonneg_right this (b0 j e)

section

variable (L : Subfield ℝ)

theorem su_dot {L : Subfield ℝ} {n : Type} [Fintype n] {u v : n → ℝ} (hu : ∀ i, u i ∈ L) (hv : ∀ i, v i ∈ L) : u ⬝ᵥ v ∈ L := sum_mem fun i _ => mul_mem (hu i) (hv i)

variable {n : Type} [Fintype n] [DecidableEq n]

theorem su_iv {A : Matrix n n ℝ} (h : ∀ i j, A i j ∈ L) (i j : n) : iv A i j ∈ L := by
  let A' : Matrix n n L := fun i j => ⟨A i j, h i j⟩
  have e : A = L.subtype.mapMatrix A' := rfl
  have h1 : A.det ∈ L := by rw [e, ← RingHom.map_det]; exact (A'.det).2
  have h2 : A.adjugate i j ∈ L := by rw [e, ← RingHom.map_adjugate]; exact (A'.adjugate i j).2
  rw [iv, Matrix.smul_apply, smul_eq_mul]; exact mul_mem (inv_mem h1) h2

end

/-- the rational numbers in R -/
noncomputable def RQ : Subfield ℝ := (Rat.castHom ℝ).fieldRange

theorem rq_rat (q : ℚ) : (q : ℝ) ∈ RQ := ⟨q, rfl⟩

theorem reg_rq {s : Type} {E H : Finset (MvPolynomial s ℚ)} {x : ℝ} (h : x ∈ RQ) : Reg E H fun _ => x := by
  obtain ⟨q, rfl⟩ := h; exact Reg.const q

/-- rational points are dense -/
theorem rat_denseQ {ι κ : Type} : Dense {p : ι → κ → ℝ | ∀ i a, p i a ∈ RQ} := by
  have h1 : Dense {x : ℝ | x ∈ RQ} := Rat.denseRange_cast.mono (by rintro _ ⟨q, rfl⟩; exact rq_rat q)
  have h2 : Dense {p : κ → ℝ | ∀ a, p a ∈ RQ} := by
    refine Dense.mono ?_ (dense_pi Set.univ fun (_ : κ) _ => h1)
    intro p hp a; exact hp a trivial
  refine Dense.mono ?_ (dense_pi Set.univ fun (_ : ι) _ => h2)
  intro p hp i; exact hp i trivial

variable {μ : Type} [Fintype μ] {δ : ℝ} {q : Fin 3 → Fin 3 → Fin 4}

variable {G N L B : Type} {C : Comb G N L B}

end PT4.Fa

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SpacesWithoutNames.Main
public import Library.NamelessSpacesExact.OrbitSets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem A (iii). Written from the Lean proof.

nameless_sets. The space of the classes with names of v is homeomorphic, by a map Theta, to a basic set S over Q, with representatives W(y) whose coordinates are regular. An automorphism s changes the names of a realization. This gives a map f_s on S, f_s(y) = Theta of the class of W(y) with the names changed by s; it is regular over Q, and f_s f_t = f_(st). Two classes with names have the same class without names exactly if an automorphism takes one to the other. The theorem on orbits of finite groups of regular maps gives a locally closed semialgebraic set T and a quotient map S -> T whose fibres are the orbits. The space of the classes without names and T are quotients of the space of the realizations with the same fibres, so they are homeomorphic.
bounded_model. The map x -> (1, x)/(1 + |x|^2) is a homeomorphism from T to a bounded set. A point (v_0, v') is in the image exactly if v_0 > 0, |v'|^2 = v_0 - v_0^2 and v'/v_0 is in T. So the image is locally closed, and it is semialgebraic over Q by the projection theorem.

=== STATEMENTS
* nameless_sets : For each d-polytope, d any number, with a finite set of names the space of the classes without names is homeomorphic to a bounded set in some R^n that is semialgebraic over Q and is the intersection of a closed set and an open set.
* bounded_model : Each locally closed set in some R^n that is semialgebraic over Q is homeomorphic to a bounded set of the same kind.
* rn_cl0 : Two realizations are in one class without names if and only if an automorphism of the face lattice takes the class with names of one to that of the other.
-/

/-! # Nameless spaces exact: bounded model

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.G MvPolynomial Set Topology

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Sa (SemiAlg)

section bd

variable {κ : Type} [Fintype κ]

noncomputable def bN : MvPolynomial κ ℚ := 1 + ∑ i, X i ^ 2

theorem bN_pos (x : κ → ℝ) : 1 ≤ aeval x (bN : MvPolynomial κ ℚ) := by
  simp only [bN, map_add, map_one, map_sum, map_pow, aeval_X]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i)]

noncomputable def bm (x : κ → ℝ) : Option κ → ℝ := fun o => aeval x (o.elim (1 : MvPolynomial κ ℚ) X) / aeval x (bN : MvPolynomial κ ℚ)

theorem bm_none (x : κ → ℝ) : bm x none = 1 / aeval x (bN : MvPolynomial κ ℚ) := by simp [bm]

theorem bm_some (x : κ → ℝ) (i : κ) : bm x (some i) = x i / aeval x (bN : MvPolynomial κ ℚ) := by simp [bm]

theorem bm_pos (x : κ → ℝ) : 0 < bm x none := by rw [bm_none]; have := bN_pos x; positivity

theorem bm_sq (x : κ → ℝ) : ∑ i, bm x (some i) ^ 2 = bm x none - bm x none ^ 2 := by
  have h := bN_pos x
  have e : ∑ i, x i ^ 2 = aeval x (bN : MvPolynomial κ ℚ) - 1 := by simp [bN]
  simp only [bm_some, bm_none, div_pow]
  rw [← Finset.sum_div, e]; field_simp

theorem bm_cont : Continuous (bm : (κ → ℝ) → _) := continuous_pi fun _ => (PT4.G.aeval_cont _).div (PT4.G.aeval_cont _) fun x => by have := bN_pos x; positivity

theorem bm_back (x : κ → ℝ) (i : κ) : bm x (some i) / bm x none = x i := by
  have h := bN_pos x
  rw [bm_some, bm_none]; field_simp

theorem bounded_model {T : Set (κ → ℝ)} (h1 : SemiAlg T) (h2 : IsLocallyClosed T) : ∃ T' : Set (Option κ → ℝ), SemiAlg T' ∧ IsLocallyClosed T' ∧ Bornology.IsBounded T' ∧ Nonempty (T ≃ₜ T') := by
  refine ⟨bm '' T, ?_, ?_, ?_, ⟨?_⟩⟩
  · have := PT4.Sa.image_quot (ν := Option κ) h1 (fun o => o.elim 1 X) (fun _ => bN) fun y _ _ => by have := bN_pos y; positivity
    convert this using 1
    ext v
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, fun i => (congrFun e i).symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, funext fun i => (e i).symm⟩⟩
  · obtain ⟨W, F, hW, hF, hWF⟩ := h2
    let U : Set (Option κ → ℝ) := {v | 0 < v none}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply none)
    let g : (Option κ → ℝ) → κ → ℝ := fun v i => v (some i) / v none
    have hg : ContinuousOn g U := continuousOn_pi.2 fun i => (continuous_apply (some i)).continuousOn.div (continuous_apply none).continuousOn fun v hv => ne_of_gt hv
    have o1 : IsOpen (U ∩ g ⁻¹' W) := hg.isOpen_inter_preimage hU hW
    have o2 : IsOpen (U ∩ g ⁻¹' Fᶜ) := hg.isOpen_inter_preimage hU hF.isOpen_compl
    have c1 : IsClosed {v : Option κ → ℝ | ∑ i, v (some i) ^ 2 = v none - v none ^ 2} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply (some i)).pow 2) ((continuous_apply none).sub ((continuous_apply none).pow 2))
    have e : bm '' T = (U ∩ g ⁻¹' W) ∩ ((U ∩ g ⁻¹' Fᶜ)ᶜ ∩ {v : Option κ → ℝ | ∑ i, v (some i) ^ 2 = v none - v none ^ 2}) := by
      ext v
      constructor
      · rintro ⟨x, hx, rfl⟩
        have e1 : g (bm x) = x := funext fun i => bm_back x i
        rw [hWF] at hx
        exact ⟨⟨bm_pos x, by show g _ ∈ W; rw [e1]; exact hx.1⟩, fun h => h.2 (by show g _ ∈ F; rw [e1]; exact hx.2), bm_sq x⟩
      · rintro ⟨⟨h3, h4⟩, h5, h6⟩
        have h3' : 0 < v none := h3
        have h6' : ∑ i, v (some i) ^ 2 = v none - v none ^ 2 := h6
        refine ⟨g v, ?_, ?_⟩
        · rw [hWF]; exact ⟨h4, by by_contra h; exact h5 ⟨h3, h⟩⟩
        · have e1 : aeval (g v) (bN : MvPolynomial κ ℚ) = 1 / v none := by
            simp only [bN, map_add, map_one, map_sum, map_pow, aeval_X, g, div_pow]
            rw [← Finset.sum_div, h6']; field_simp; ring
          funext o
          rcases o with _ | i
          · rw [bm_none, e1]; simp
          · rw [bm_some, e1]; show v (some i) / v none / _ = _; field_simp
    rw [e]
    exact o1.isLocallyClosed.inter (o2.isClosed_compl.inter c1).isLocallyClosed
  · refine (Metric.isBounded_closedBall (x := (0 : Option κ → ℝ)) (r := 1)).subset ?_
    rintro _ ⟨x, -, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    have h := bN_pos x
    intro o
    have hs := bm_sq x
    have hp := bm_pos x
    have h1 : bm x none ≤ 1 := by rw [bm_none]; exact div_le_one_of_le₀ h (by positivity)
    rw [Real.norm_eq_abs]
    rcases o with _ | i
    · rw [abs_of_pos hp]; exact h1
    · have h2 := Finset.single_le_sum (f := fun i => bm x (some i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← sq_le_one_iff_abs_le_one]
      nlinarith
  · exact
      { toFun := fun x => ⟨bm x.1, x.1, x.2, rfl⟩
        invFun := fun v => ⟨fun i => v.1 (some i) / v.1 none, by obtain ⟨_, x, hx, rfl⟩ := v; simpa only [bm_back] using hx⟩
        left_inv := fun x => Subtype.ext (funext fun i => bm_back x.1 i)
        right_inv := by rintro ⟨_, x, hx, rfl⟩; exact Subtype.ext (congrArg bm (funext fun i => bm_back x i))
        continuous_toFun := (bm_cont.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          have c : Continuous fun v : (bm '' T : Set (Option κ → ℝ)) => fun i => v.1 (some i) / v.1 none :=
            continuous_pi fun i => Continuous.div ((continuous_apply (some i)).comp continuous_subtype_val) ((continuous_apply none).comp continuous_subtype_val)
              fun v => by obtain ⟨_, x, hx, rfl⟩ := v; exact (bm_pos x).ne'
          exact c.subtype_mk _ }

end bd

section nl

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

noncomputable def rn (σ : PT4.Grp.combAut v) (w : Real v) : Real v := (renamed σ.2 w).choose

theorem rn_apply (σ : PT4.Grp.combAut v) (w : Real v) (a : V) : (rn σ w).1 (σ.1 a) = w.1 a := (renamed σ.2 w).choose_spec a

theorem rn_apply' (σ : PT4.Grp.combAut v) (w : Real v) (a : V) : (rn σ w).1 a = w.1 (σ.1.symm a) := by simpa using rn_apply σ w (σ.1.symm a)

theorem rn_cl (σ : PT4.Grp.combAut v) {w w' : Real v} (h : cl w = cl w') : cl (rn σ w) = cl (rn σ w') := by
  have h1 := proj_trans (proj_symm (proj_renamed (rn_apply σ w))) (proj_trans (cl_eq.1 h) (proj_renamed (rn_apply σ w')))
  refine cl_eq.2 ?_
  convert h1 using 1
  ext a; simp

theorem rn_one (w : Real v) : rn 1 w = w := Subtype.ext (funext fun a => by rw [rn_apply']; rfl)

theorem rn_mul (σ τ : PT4.Grp.combAut v) (w : Real v) : rn σ (rn τ w) = rn (σ * τ) w := Subtype.ext (funext fun a => by rw [rn_apply', rn_apply', rn_apply']; rfl)

theorem rn_cl0 {w w' : Real v} : cl0 w = cl0 w' ↔ ∃ σ, cl (rn σ w) = cl w' := by
  rw [cl0_eq]
  constructor
  · rintro ⟨σ, h⟩
    refine ⟨⟨σ, aut_of_proj h⟩, cl_eq.2 ?_⟩
    have := proj_trans (proj_symm (proj_renamed (rn_apply ⟨σ, aut_of_proj h⟩ w))) h
    simpa using this
  · rintro ⟨σ, h⟩
    exact ⟨σ.1, by simpa using proj_trans (proj_renamed (rn_apply σ w)) (cl_eq.1 h)⟩

/-- G3, first part: the space of the classes without names is a bounded, locally closed semialgebraic set over Q -/
def NamelessSets : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → ∃ (κ : Type) (_ : Finite κ) (T : Set (κ → ℝ)), SemiAlg T ∧ IsLocallyClosed T ∧ Bornology.IsBounded T ∧ Nonempty (Cls0 v ≃ₜ T)

theorem nameless_sets : NamelessSets := by
  intro d V _ v hv
  obtain ⟨ν, S, G, Θ, hI, -, ⟨c1, c2⟩, b1, W, b2, b3⟩ := G2_all d V v hv Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
  have := hI.finν
  let f : PT4.Grp.combAut v → S → S := fun σ y => Θ (cl (rn σ (W y)))
  have fT : ∀ σ w, f σ (Θ (cl w)) = Θ (cl (rn σ w)) := fun σ w => congrArg Θ (rn_cl σ (by rw [b2, Θ.symm_apply_apply]))
  have hf : ∀ a n, Reg (Subtype.val : S → ν → ℝ) fun y => (f a y).1 n := fun a n =>
    PT4.G.Reg.comp' (co' := coord (v := v)) (m := fun y => rn a (W y)) (fun p => by
      have : (fun y => coord (rn a (W y)) p) = fun y => (W y).1 (a.1.symm p.1) p.2 := funext fun y => by show (rn a (W y)).1 p.1 p.2 = _; rw [rn_apply']
      rw [this]; exact b3 _ _) (f := fun w => (Θ (cl w)).1 n) (b1 n)
  have : Finite (PT4.Grp.combAut v) := inferInstance
  obtain ⟨κ, fκ, T, p, t1, t2, t3, t4⟩ := orbit_set hI.basic f 1 (fun y => by show Θ (cl (rn 1 (W y))) = y; rw [rn_one, b2, Θ.apply_symm_apply]) (fun a => (continuous_pi fun n => PT4.G.Reg.continuous continuous_subtype_val (hf a n)).subtype_mk _) hf
    fun a => ⟨Equiv.mulRight a, fun b y => by
      show f b (Θ (cl (rn a (W y)))) = _
      rw [fT, rn_mul]; rfl⟩
  have := Fintype.ofFinite κ
  obtain ⟨T', s1, s2, s3, ⟨H⟩⟩ := bounded_model t1 t2
  let P : Real v → T := fun w => p (Θ (cl w))
  have hP : IsQuotientMap P := t3.comp ((Homeomorph.mk Θ c1 c2).isQuotientMap.comp isQuotientMap_quot_mk)
  have key : ∀ w w' : Real v, P w = P w' ↔ cl0 w = cl0 w' := fun w w' => by
    rw [rn_cl0, show P w = P w' ↔ _ from t4 _ _]
    exact exists_congr fun σ => by rw [fT]; exact Θ.injective.eq_iff
  have h0 : IsQuotientMap (cl0 : Real v → Cls0 v) := isQuotientMap_quot_mk
  let e : Cls0 v → T := Quotient.lift (s := setoid0 v) P fun w w' h => (key w w').2 (cl0_eq.2 h)
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      obtain ⟨w, rfl⟩ := h0.surjective a
      obtain ⟨w', rfl⟩ := h0.surjective b
      exact (key w w').1 h
    · intro t
      obtain ⟨w, rfl⟩ := hP.surjective t
      exact ⟨cl0 w, rfl⟩
  let E := Equiv.ofBijective e he
  have E1 : Continuous E := h0.continuous_iff.2 hP.continuous
  have E2 : Continuous E.symm := hP.continuous_iff.2 (by
    have : E.symm ∘ P = cl0 := funext fun w => E.symm_apply_eq.2 rfl
    rw [this]; exact h0.continuous)
  exact ⟨_, inferInstance, T', s1, s2, s3, ⟨(Homeomorph.mk E E1 E2).trans H⟩⟩

end nl

end PT4.Cor

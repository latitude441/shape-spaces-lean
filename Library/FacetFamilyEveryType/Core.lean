/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Family
public import Library.FacetFamilies.Engine
public import Library.FacetEveryType.HostPol
public import Library.FacetFamilyEveryType.StepDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Hosts over a basic set with the field clauses.
(family_hostF) The point y, its graph point (y, scaled columns), the solution of the step system and the columns determine each other by formulas over Q. (gv_up) A side has polynomials in two columns; the form of a cap is the only one, up to a factor, that is 0 at its rim cells, a linear system over L (`cap_L`). (gv_down) Some linear form is > 0 on all vectors w; this is an open condition, so there is a rational form l. With the chart y -> (l.y, four coordinates of y) the points w/(l.w) are over L and are a projective image of the polytope of the host; `down_c` gives the columns in L.

Notes on the statements. L is any subfield of R. No cited theorem.

=== STATEMENTS
* gv_down, served_ofS : The host family over a basic set with the field clauses: the affine change of the window is rational, and the columns of the state v are over a subfield L exactly if the point v of S is over L. Vectors of the core and columns are over the same fields. Finitely or infinitely many cones with one lattice and a core that fixes them make a family of stars served (`served_ofS`).
* rat_form : a rational form that is > 0 on finitely many vectors
-/

/-! # Facet family every type: core

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (gvec gv VV EE Inc1 PG sv)

open PT4.Fp (WCore Reg graph)

namespace PT4.Fm

open PT4.Fv (E5 Pol)

open PT4Fin (Eh)

open PT4.Pa PT4.Fk PT4.Fb PT4.Pb

/-- a chart with explicit coordinates -/
theorem chartF (l : E5) (l0 : l ≠ 0) : ∃ (T : Eh 4 ≃ₗ[ℝ] E5) (i0 : Fin 5), ∀ y, T.symm y = (l ⬝ᵥ y, fun k => y (i0.succAbove k)) := by
  obtain ⟨i0, hi⟩ : ∃ i, l i ≠ 0 := by by_contra k; push Not at k; exact l0 (funext k)
  let φ : E5 →ₗ[ℝ] Eh 4 := LinearMap.prod (vd l) (LinearMap.pi fun k => LinearMap.proj (i0.succAbove k))
  have hφ : ∀ y, φ y = (l ⬝ᵥ y, fun k => y (i0.succAbove k)) := fun y => rfl
  have inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hφ] at hy
    have h1 : l ⬝ᵥ y = 0 := congrArg Prod.fst hy
    have h2 : ∀ k, y (i0.succAbove k) = 0 := fun k => congrFun (congrArg Prod.snd hy) k
    have h3 : l ⬝ᵥ y = l i0 * y i0 := by
      show ∑ i, l i * y i = _
      rw [Fin.sum_univ_succAbove _ i0, Finset.sum_eq_zero fun k _ => by rw [h2, mul_zero], add_zero]
    have h4 : y i0 = 0 := (mul_eq_zero.1 (h3.symm.trans h1)).resolve_left hi
    funext i
    by_cases e : i = i0
    · rw [e]; exact h4
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq e; exact h2 k
  let Φ := LinearMap.linearEquivOfInjective φ inj (by simp)
  exact ⟨Φ.symm, i0, fun y => by rw [LinearEquiv.symm_symm]; exact hφ y⟩

section

variable {ι β : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- a rational form that is > 0 on finitely many vectors -/
theorem rat_form {V : Type} [Finite V] {w : V → E5} {l : E5} (hl : ∀ v, 0 < l ⬝ᵥ w v) : ∃ l' : Fin 5 → ℚ, ∀ v, 0 < (fun a => (l' a : ℝ)) ⬝ᵥ w v := by
  have o : IsOpen {l : E5 | ∀ v, 0 < l ⬝ᵥ w v} := by
    have : {l : E5 | ∀ v, 0 < l ⬝ᵥ w v} = ⋂ v, {l : E5 | 0 < l ⬝ᵥ w v} := by ext l; simp
    rw [this]
    exact isOpen_iInter_of_finite fun v => isOpen_lt continuous_const (by simp only [dotProduct]; fun_prop)
  have d : DenseRange fun x : Fin 5 → ℚ => fun i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨l', h⟩ := d.exists_mem_open o ⟨l, hl⟩
  exact ⟨l', h⟩

/-- a linear image of the core over L has the columns in L -/
theorem gv_down [Finite ι] (hg : PT4.Arith.Good N1 X) (hc : X.card = c) {w : VV ι N1 M1 c → E5} (Ψ : E5 ≃ₗ[ℝ] E5) {k : VV ι N1 M1 c → ℝ} (h : ∀ v, 0 < k v ∧ w v = k v • Ψ (gv N1 M1 c X C v))
    {l : E5} (hl : ∀ v, 0 < l ⬝ᵥ gv N1 M1 c X C v) (L : Subfield ℝ) (hw : ∀ v a, w v a ∈ L) : ∀ x ∈ X, x ∈ L := by
  have : Finite (VV ι N1 M1 c) := inferInstance
  obtain ⟨l', hl'⟩ := rat_form (w := w) (l := dv ((vd l).comp Ψ.symm.toLinearMap)) fun v => by
    rw [dv_dot, (h v).2, map_smul, smul_eq_mul]
    refine mul_pos (h v).1 ?_
    show 0 < l ⬝ᵥ Ψ.symm (Ψ _)
    rw [LinearEquiv.symm_apply_apply]; exact hl v
  obtain ⟨m, hm⟩ : ∃ m : E5, m = fun a => (l' a : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hl'
  have lm : ∀ v, m ⬝ᵥ w v ∈ L := fun v => sum_mem fun a _ => mul_mem (by rw [hm]; exact SubfieldClass.ratCast_mem L _) (hw v a)
  have v0 : VV ι N1 M1 c := .inl 0
  obtain ⟨T, i0, hT⟩ := chartF m fun e => by have := hl' v0; rw [e, zero_dotProduct] at this; exact lt_irrefl _ this
  let P : VV ι N1 M1 c → Fin 4 → ℝ := fun v j => (m ⬝ᵥ w v)⁻¹ * w v (i0.succAbove j)
  have TP : ∀ v, T (1, P v) = (m ⬝ᵥ w v)⁻¹ • w v := fun v => by
    rw [← LinearEquiv.eq_symm_apply, map_smul, hT]
    exact Prod.ext (inv_mul_cancel₀ (hl' v).ne').symm rfl
  have ch : PT4.Fg.Chart (gv N1 M1 c X C) P := ⟨T.trans Ψ.symm, fun v => (k v)⁻¹ * (m ⬝ᵥ w v), fun v => ⟨mul_pos (inv_pos.2 (h v).1) (hl' v), by
    rw [LinearEquiv.trans_apply, TP, map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (hl' v).ne', mul_one, (h v).2, map_smul, LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ (h v).1.ne', one_smul]⟩⟩
  have pL : ∀ v j, P v j ∈ L := fun v j => mul_mem (inv_mem (lm v)) (hw v _)
  exact PT4.Eng.down_c (PT4.Fg.host (M1 := M1) hg) hc (PT4.Fg.host_proj hg hc ch) L fun _ _ => pL _ _

end

/-- `PT4.Pb.served_of` for any set K of states, with a property `ov` of the state that the lock finds -/
theorem served_ofS {K : Type} (s0 : K) {ov : K → Subfield ℝ → Prop} {I U : Type} [Fintype I] [Fintype U] {h : K → E5} {p : K → I → E5} (x : K → U → E5) (core : Set U) (Z0 : Set U) (Ze : I → Set U)
    (hx : ∀ j, PU6.HPoly (x j))
    (lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (x s u)) → ∃ φ' : Dual ℝ E5, (∀ u, 0 ≤ φ' (x s' u)) ∧ ∀ u, φ' (x s' u) = 0 ↔ φ (x s u) = 0)
    (hh : ∀ j u, 0 ≤ (-h j) ⬝ᵥ x j u ∧ ((-h j) ⬝ᵥ x j u = 0 ↔ u ∈ Z0)) (h0 : ∀ j, Ext (x j) Z0)
    (pp : ∀ j e u, 0 ≤ p j e ⬝ᵥ x j u ∧ (p j e ⬝ᵥ x j u = 0 ↔ u ∈ Ze e)) (h1 : ∀ j e, Ext (x j) (Ze e))
    (inj : Function.Injective Ze) (ne : ∀ e, Z0 ≠ Ze e) (c0 : ∀ u ∈ Z0, u ∉ core) (c1 : ∀ e, ∀ u ∈ Ze e, u ∉ core)
    (one : ∀ u u', u ∈ Z0 → (∀ e, u ∈ Ze e → u' ∈ Ze e) → u' = u)
    (gen : ∀ j y, h j ⬝ᵥ y = 0 → (∀ e, 0 ≤ p j e ⬝ᵥ y) → ∃ c : U → ℝ, (∀ u, 0 ≤ c u) ∧ (∀ u, u ∉ Z0 → c u = 0) ∧ y = ∑ u, c u • x j u)
    (lock : ∀ (s : K) (y : U → E5), (∀ φ : Dual ℝ E5, (∀ u, 0 ≤ φ (x s u)) → (∃ u ∈ core, φ (x s u) = 0) → ∃ φ' : Dual ℝ E5, ∀ u, 0 ≤ φ' (y u) ∧ (φ' (y u) = 0 ↔ φ (x s u) = 0)) →
      ∃ (j : K) (Ψ : E5 ≃ₗ[ℝ] E5) (c : U → ℝ), (∀ u, 0 < c u ∧ y u = c u • Ψ (x j u)) ∧ ∀ L : Subfield ℝ, (∀ u a, y u a ∈ L) → ov j L) :
    ∃ (S : Type) (_ : Fintype S) (f : K → S → E5) (Z : Option I ⊕ S → U → Prop), (∀ y, Pol (x y) (fct (h y) (p y) (f y))) ∧ (∀ y g u, fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
      (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧ (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
      ∀ (w : U → E5) (t : S → E5), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
        ∃ (y : K) (Ψ : E5 ≃ₗ[ℝ] E5) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ov y L := by
  classical
  let S := {Z : Set U // Ext (x s0) Z ∧ Z ≠ Z0 ∧ ∀ e, Z ≠ Ze e}
  let _ : Fintype S := Fintype.ofFinite _
  have carry : ∀ j Z, Ext (x s0) Z ↔ Ext (x j) Z := fun j Z => ⟨Ext.carry (lat s0 j) (lat j s0), Ext.carry (lat j s0) (lat s0 j)⟩
  have ex : ∀ (j : K) (σ : S), ∃ z : E5, ∀ u, 0 ≤ z ⬝ᵥ x j u ∧ (z ⬝ᵥ x j u = 0 ↔ u ∈ σ.1) := fun j σ => by
    obtain ⟨φ, h1, h2⟩ := ((carry j _).1 σ.2.1).1
    exact ⟨dv φ, fun u => by rw [dv_dot, h2]; exact ⟨h1 u, Iff.rfl⟩⟩
  choose sf hsf using ex
  let Z : Option I ⊕ S → Set U := fun
    | .inl none => Z0
    | .inl (some e) => Ze e
    | .inr σ => σ.1
  have val : ∀ j f u, 0 ≤ fct (h j) (p j) (sf j) f ⬝ᵥ x j u ∧ (fct (h j) (p j) (sf j) f ⬝ᵥ x j u = 0 ↔ u ∈ Z f) := by
    rintro j ((_ | e) | σ) u
    exacts [hh j u, pp j e u, hsf j σ u]
  have hid : ∀ T, Ext (x s0) T → (∃ u ∈ core, u ∈ T) → ∃ σ : S, σ.1 = T := fun T hT ⟨u, u1, u2⟩ => ⟨⟨T, hT, fun q => c0 u (q ▸ u2) u1, fun e q => c1 e u (q ▸ u2) u1⟩, rfl⟩
  refine ⟨S, inferInstance, sf, fun f u => u ∈ Z f, fun j => ?_, fun j f u => (val j f u).2, fun j y h2 h3 σ => ?_, fun u u' h2 h3 => one u u' h2 h3, fun y t ht => ?_⟩
  · refine pol_of (hx j) _ Z (fun f u => (val j f u).1) (fun f u => (val j f u).2) ?_ ?_ fun T hT => ?_
    · rintro ((_ | e) | σ)
      exacts [h0 j, h1 j e, (carry j _).1 σ.2.1]
    · rintro ((_ | e) | σ) ((_ | e') | σ') q
      · rfl
      · exact absurd q (ne e')
      · exact absurd q.symm σ'.2.2.1
      · exact absurd q.symm (ne e)
      · rw [inj q]
      · exact absurd q.symm (σ'.2.2.2 e)
      · exact absurd q σ.2.2.1
      · exact absurd q (σ.2.2.2 e')
      · rw [Subtype.ext q]
    · by_cases a : T = Z0
      · exact ⟨.inl none, a.symm⟩
      by_cases b : ∃ e, T = Ze e
      · obtain ⟨e, he⟩ := b; exact ⟨.inl (some e), he.symm⟩
      · push Not at b; exact ⟨.inr ⟨T, (carry j _).2 hT, a, b⟩, rfl⟩
  · obtain ⟨c, c1, -, rfl⟩ := gen j y h2 h3
    rw [dotProduct_sum]
    exact Finset.sum_nonneg fun u _ => by rw [dotProduct_smul]; exact mul_nonneg (c1 u) (hsf j σ u).1
  · refine lock s0 y fun φ hφ hc => ?_
    refine (cone_add (x s0) (spn_form (hx s0)) (fun φ => (∀ u, 0 ≤ φ (x s0 u)) ∧ ((∃ u ∈ core, φ (x s0 u) = 0) → ∃ φ' : Dual ℝ E5, ∀ u, 0 ≤ φ' (y u) ∧ (φ' (y u) = 0 ↔ φ (x s0 u) = 0)))
      ⟨fun _ => le_rfl, fun _ => ⟨0, fun _ => ⟨le_rfl, Iff.rfl⟩⟩⟩ (fun a b ha hb => ⟨fun u => add_nonneg (ha.1 u) (hb.1 u), fun ⟨u, u1, u2⟩ => ?_⟩) (fun c a c0 ha => ⟨fun u => mul_nonneg c0.le (ha.1 u), fun ⟨u, u1, u2⟩ => ?_⟩)
      (fun ψ p0 p1 p2 => ⟨p1, fun ⟨u, u1, u2⟩ => ?_⟩) φ hφ).2 hc
    · obtain ⟨k1, k2⟩ := (add_eq_zero_iff_of_nonneg (ha.1 u) (hb.1 u)).1 u2
      obtain ⟨a', a1⟩ := ha.2 ⟨u, u1, k1⟩
      obtain ⟨b', b1⟩ := hb.2 ⟨u, u1, k2⟩
      refine ⟨a' + b', fun v => ⟨add_nonneg (a1 v).1 (b1 v).1, ?_⟩⟩
      rw [LinearMap.add_apply, LinearMap.add_apply, add_eq_zero_iff_of_nonneg (a1 v).1 (b1 v).1, add_eq_zero_iff_of_nonneg (ha.1 v) (hb.1 v), (a1 v).2, (b1 v).2]
    · obtain ⟨a', a1⟩ := ha.2 ⟨u, u1, (mul_eq_zero.1 u2).resolve_left c0.ne'⟩
      refine ⟨a', fun v => ⟨(a1 v).1, (a1 v).2.trans ?_⟩⟩
      rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right c0.ne']
    · obtain ⟨σ, hσ⟩ := hid _ (Ext.of_extreme (hx s0) p0 p1 p2) ⟨u, u1, u2⟩
      exact ⟨vd (t σ), fun v => ⟨(ht σ v).1, (ht σ v).2.trans (Set.ext_iff.1 hσ v)⟩⟩

end PT4.Fm

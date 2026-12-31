/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionsCompact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

A diagonal model for an elementary abelian 2-group

=== HAND PROOF
`linear_model` (the averaged slack matrix). Let a finite group `Γ` act by automorphisms `φ(u)` that fix the class of `w`. With `S(i,Z) = y_Z(1, w_i)` there are positive factors with `S(φ_u i, φ_u Z) = k_u(i) b_u(Z) S(i,Z)`. Let `α_i` and `β_Z` be the geometric means over `u` of `k_u(i)` and `b_u(Z)`. Then `T(i,Z) = α_i β_Z S(i,Z)` is the geometric mean of the entries over the orbit of `(i,Z)`, so it is
constant on the orbits of `Γ`. The matrix `T` belongs to the vectors `x_i = α_i (1, w_i)` and the forms `β_Z y_Z`. The forms have no common zero, so the linear map that permutes the columns by `u⁻¹` induces a linear map `R_u` with `R_u x_i = x_(φ_u i)`. The sum `q` of the forms is invariant and positive at each `x_i`.
`diagonal_coordinates`. For `Γ = {1,-1}^m` the maps `R_u` commute and are involutions. Each form is a sum of common eigenforms: `f = (f + f R_u)/2 + (f - f R_u)/2`, one `u` after the other. So `q` can be extended to a basis `q, c_1, …, c_d` of common eigenforms.
`diagonal_model`. The points `w'_i = (c_j(x_i)/q(x_i))_j` are a projective image of `w`, and `φ_u` acts on them by the signs of the eigenforms.

=== FIDELITY
`diagonal_model`: `v` is a `d`-polytope, `w` a realization, `φ` a homomorphism of `{1,-1}^m` to the permutations of the vertices such that each `φ(u)` is a projective map of `w` to itself. Then there are a realization `w'` in the class of `w` with names and signs `χ(u) ∈ {1,-1}^d` with `w'_(φ(u) a) = χ(u) w'_a` for all names `a`. `m` and `d` are arbitrary.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `diagonal_model` WEAKER: missing: that `χ` is an injective homomorphism; the theorem gives only a function `χ`.
-/


open Module Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.GConv (Fac)
open PT4.M4
open PT4.Grp (combAut)

namespace NamelessShapes.Reflections

section lin

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- commuting involutions: the common eigenvectors span -/
theorem joint_eigen {Γ : Type} [CommGroup Γ] (R : Γ → E →ₗ[ℝ] E) (hc : ∀ u u' z, R u (R u' z) = R u' (R u z)) (h2 : ∀ u z, R u (R u z) = z) (s : Finset Γ) (f : E) :
    f ∈ Submodule.span ℝ {f : E | ∀ u ∈ s, R u f = f ∨ R u f = -f} := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact Submodule.subset_span (by simp)
  | insert a s _ ih =>
    refine Submodule.span_le.2 ?_ (ih f)
    intro g hg
    have hg : ∀ u ∈ s, R u g = g ∨ R u g = -g := hg
    have e : g = (1 / 2 : ℝ) • (g + R a g) + (1 / 2 : ℝ) • (g - R a g) := by module
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · left; rw [map_add, h2, add_comm]
      · rcases hg u hu with q | q
        · left; rw [map_add, hc, q]
        · right; rw [map_add, hc, q, map_neg]; abel
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · right; rw [map_sub, h2]; abel
      · rcases hg u hu with q | q
        · left; rw [map_sub, hc, q]
        · right; rw [map_sub, hc, q, map_neg]; abel

/-- **Diagonal coordinates.** Commuting involutions with an invariant form `q ≠ 0`: there are coordinates `(q, c_1, …, c_d)` in which they are diagonal. -/
theorem diagonal_coordinates [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = d + 1) {Γ : Type} [CommGroup Γ] [Fintype Γ] (R : Γ → E →ₗ[ℝ] E)
    (hc : ∀ u u' z, R u (R u' z) = R u' (R u z)) (h2 : ∀ u z, R u (R u z) = z) (q : Dual ℝ E) (q0 : q ≠ 0) (hq : ∀ u z, q (R u z) = q z) :
    ∃ (Ψ : E ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (χ : Γ → Fin d → ℤˣ), (∀ z, (Ψ z).1 = q z) ∧ ∀ u z i, (Ψ (R u z)).2 i = ((χ u i : ℤ) : ℝ) * (Ψ z).2 i := by
  classical
  let A : Set (Dual ℝ E) := {f | ∀ u ∈ (Finset.univ : Finset Γ), (R u).dualMap f = f ∨ (R u).dualMap f = -f}
  have qA : ({q} : Set (Dual ℝ E)) ⊆ A := by
    rintro _ rfl u -; left; ext z; exact hq u z
  have li : LinearIndepOn ℝ id ({q} : Set (Dual ℝ E)) := LinearIndepOn.singleton (v := id) q0
  obtain ⟨b, bA, qb, Ab, lb⟩ := exists_linearIndepOn_extension li qA
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range fun x : b => (x : Dual ℝ E)) := fun f _ => by
    have h1 := joint_eigen (fun u => (R u).dualMap) (fun u u' f => by ext z; exact congrArg f (hc u' u z)) (fun u f => by ext z; exact congrArg f (h2 u z)) Finset.univ f
    have h3 : Submodule.span ℝ A ≤ Submodule.span ℝ (id '' b) := Submodule.span_le.2 (by rwa [Set.image_id] at Ab)
    have := h3 h1
    rwa [Set.image_id, ← Subtype.range_coe (s := b)] at this
  let B : Basis b ℝ (Dual ℝ E) := Basis.mk lb sp
  have : Finite b := Module.Finite.finite_basis B
  have := Fintype.ofFinite b
  have card : Fintype.card b = d + 1 := by rw [← finrank_eq_card_basis B, Subspace.dual_finrank_eq, hd]
  let q' : b := ⟨q, qb rfl⟩
  have card' : Fintype.card {x : b // x ≠ q'} = d := by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, card]; rfl
  let e : Fin d ≃ {x : b // x ≠ q'} := (Fintype.equivFinOfCardEq card').symm
  let c : Fin d → Dual ℝ E := fun i => (e i).1.1
  let L : E →ₗ[ℝ] ℝ × (Fin d → ℝ) := q.prod (LinearMap.pi c)
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hz1 : q z = 0 := congrArg Prod.fst hz
    have hz2 : ∀ i, c i z = 0 := fun i => congrFun (congrArg Prod.snd hz) i
    have all : ∀ x : b, (x : Dual ℝ E) z = 0 := fun x => by
      by_cases h : x = q'
      · rw [h]; exact hz1
      · have := hz2 (e.symm ⟨x, h⟩)
        simp only [c, Equiv.apply_symm_apply] at this; exact this
    refine (Module.forall_dual_apply_eq_zero_iff ℝ z).1 fun f => ?_
    have : Submodule.span ℝ (Set.range fun x : b => (x : Dual ℝ E)) ≤ LinearMap.ker (Dual.eval ℝ E z) := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact all x
    exact this (sp (Submodule.mem_top : f ∈ ⊤))
  let Ψ : E ≃ₗ[ℝ] ℝ × (Fin d → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq L inj (by rw [hd]; simp [add_comm])
  have Ψv : ∀ z, Ψ z = L z := fun z => rfl
  refine ⟨Ψ, fun u i => if (R u).dualMap (c i) = c i then 1 else -1, fun z => rfl, fun u z i => ?_⟩
  show c i (R u z) = (((if (R u).dualMap (c i) = c i then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) * c i z
  have h := bA (e i).1.2 u (Finset.mem_univ _)
  by_cases k : (R u).dualMap (c i) = c i
  · rw [ite_eq_left k]
    have := LinearMap.congr_fun k z
    simp only [LinearMap.dualMap_apply] at this
    rw [this]; simp
  · rw [ite_eq_right k]
    have := LinearMap.congr_fun (h.resolve_left k) z
    simp only [LinearMap.dualMap_apply] at this
    rw [this]; simp; rfl

end lin

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

/-- **Averaged slack matrix.** If a finite group of automorphisms fixes the class of `w`, positive multiples of the vectors `(1, w_a)` are permuted by linear maps. -/
theorem linear_model (hv : IsPolytope v) (w : Real v) {Γ : Type} [Group Γ] [Fintype Γ] (φ : Γ →* Equiv.Perm V) (hφ : ∀ u, IsProjIso w.1 w.1 (φ u)) :
    ∃ (α : V → ℝ) (R : Γ → Eh d →ₗ[ℝ] Eh d) (q : Dual ℝ (Eh d)), (∀ a, 0 < α a) ∧ (∀ u a, R u (α a • hom w.1 a) = α (φ u a) • hom w.1 (φ u a)) ∧ (∀ a, 0 < q (hom w.1 a)) ∧ ∀ u z, q (R u z) = q z := by
  classical
  cases nonempty_fintype V
  obtain ⟨y, C, hy⟩ := cfg_of hv w
  have hA : ∀ u, φ u ∈ combAut v := fun u => PT4.Cor.aut_of_proj (hφ u)
  let σ : Γ → Fac v → Fac v := fun u Z => ⟨φ u '' Z.1, fac_im (hA u) Z.2⟩
  have σm : ∀ u u' Z, σ u (σ u' Z) = σ (u * u') Z := fun u u' Z => Subtype.ext (by
    show φ u '' (φ u' '' Z.1) = φ (u * u') '' Z.1
    rw [← Set.image_comp, map_mul]; rfl)
  have σ1 : ∀ Z, σ 1 Z = Z := fun Z => Subtype.ext (by show φ 1 '' Z.1 = Z.1; rw [map_one]; exact Set.image_id _)
  let S : V → Fac v → ℝ := fun i Z => y Z (hom w.1 i)
  have S0 : ∀ i Z, 0 ≤ S i Z := fun i Z => C.nn i Z
  -- the factors
  have fac : ∀ u, ∃ (k : V → ℝ) (b : Fac v → ℝ), (∀ i, 0 < k i) ∧ (∀ Z, 0 < b Z) ∧ ∀ i Z, S (φ u i) (σ u Z) = k i * b Z * S i Z := fun u => by
    obtain ⟨g, k, hk⟩ := hφ u
    have h1 : ∀ Z, ∃ b : ℝ, (y (σ u Z)).comp g.toLinearMap = b • y Z := fun Z => C.rk Z _ fun i hi => by
      show y (σ u Z) (g (hom w.1 i)) = 0
      have : g (hom w.1 i) = k i • hom w.1 (φ u i) := (hk i).2
      have h9 : φ u i ∈ (σ u Z).1 := ⟨i, (hy i Z).1 hi, rfl⟩
      rw [this, map_smul, (hy _ (σ u Z)).2 h9, smul_zero]
    choose b hb using h1
    have h2 : ∀ i Z, k i * S (φ u i) (σ u Z) = b Z * S i Z := fun i Z => by
      have h3 := LinearMap.congr_fun (hb Z) (hom w.1 i)
      have h4 : g (hom w.1 i) = k i • hom w.1 (φ u i) := (hk i).2
      have h5 : y (σ u Z) (g (hom w.1 i)) = b Z * S i Z := h3
      rw [h4, map_smul] at h5; exact h5
    have b0 : ∀ Z, 0 < b Z := fun Z => by
      obtain ⟨i, hi⟩ : ∃ i, i ∉ Z.1 := by by_contra q; push Not at q; exact Z.2.2.1 (Set.eq_univ_of_forall q)
      have p1 : 0 < S i Z := lt_of_le_of_ne (S0 _ _) fun q => hi ((hy i Z).1 q.symm)
      have p2 : 0 < S (φ u i) (σ u Z) := lt_of_le_of_ne (S0 _ _) fun q => hi (by
        obtain ⟨j, hj, e⟩ := (hy (φ u i) (σ u Z)).1 q.symm
        rwa [← (φ u).injective e])
      have := h2 i Z
      have p3 : 0 < b Z * S i Z := by rw [← this]; exact mul_pos (hk i).1 p2
      exact pos_of_mul_pos_left p3 p1.le
    refine ⟨fun i => (k i)⁻¹, b, fun i => inv_pos.2 (hk i).1, b0, fun i Z => ?_⟩
    have := h2 i Z; have k0 := (hk i).1.ne'
    field_simp; linarith
  choose k b k0 b0 hS using fac
  -- the geometric mean
  let n : ℕ := Fintype.card Γ
  have n0 : n ≠ 0 := Fintype.card_ne_zero
  let al : V → ℝ := fun i => (∏ u, k u i) ^ ((n : ℝ)⁻¹)
  let be : Fac v → ℝ := fun Z => (∏ u, b u Z) ^ ((n : ℝ)⁻¹)
  have al0 : ∀ i, 0 < al i := fun i => Real.rpow_pos_of_pos (Finset.prod_pos fun u _ => k0 u i) _
  have be0 : ∀ Z, 0 < be Z := fun Z => Real.rpow_pos_of_pos (Finset.prod_pos fun u _ => b0 u Z) _
  have aln : ∀ i, al i ^ n = ∏ u, k u i := fun i => Real.rpow_inv_natCast_pow (Finset.prod_pos fun u _ => k0 u i).le n0
  have ben : ∀ Z, be Z ^ n = ∏ u, b u Z := fun Z => Real.rpow_inv_natCast_pow (Finset.prod_pos fun u _ => b0 u Z).le n0
  have mean : ∀ i Z, (al i * be Z * S i Z) ^ n = ∏ u, S (φ u i) (σ u Z) := fun i Z => by
    rw [mul_pow, mul_pow, aln, ben, Finset.prod_congr rfl fun u _ => hS u i Z, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have inv : ∀ u i Z, al (φ u i) * be (σ u Z) * S (φ u i) (σ u Z) = al i * be Z * S i Z := fun u i Z => by
    refine (pow_left_inj₀ ?_ ?_ n0).1 ?_
    · exact mul_nonneg (mul_pos (al0 _) (be0 _)).le (S0 _ _)
    · exact mul_nonneg (mul_pos (al0 _) (be0 _)).le (S0 _ _)
    · rw [mean, mean]
      refine Fintype.prod_equiv (Equiv.mulRight u) _ _ fun u' => ?_
      show S (φ u' (φ u i)) (σ u' (σ u Z)) = S (φ (u' * u) i) (σ (u' * u) Z)
      rw [σm, map_mul]; rfl
  -- the linear maps
  let X : V → Eh d := fun i => al i • hom w.1 i
  let Y : Fac v → Dual ℝ (Eh d) := fun Z => be Z • y Z
  have YX : ∀ i Z, Y Z (X i) = al i * be Z * S i Z := fun i Z => by
    show be Z • y Z (al i • hom w.1 i) = _
    rw [map_smul, smul_eq_mul, smul_eq_mul]; show be Z * (al i * S i Z) = _; ring
  have spX : Submodule.span ℝ (Set.range X) = ⊤ := by
    refine top_le_iff.1 (C.span ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have : hom w.1 i = (al i)⁻¹ • X i := by show _ = (al i)⁻¹ • al i • _; rw [smul_smul, inv_mul_cancel₀ (al0 i).ne', one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let D : Eh d →ₗ[ℝ] (Fac v → ℝ) := LinearMap.pi Y
  have Dinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => C.kill z fun Z => (mul_eq_zero.1 (congrFun hz Z)).resolve_left (be0 Z).ne'
  have exR : ∀ u, ∃ R : Eh d →ₗ[ℝ] Eh d, ∀ i, R (X i) = X (φ u i) := fun u => by
    let Q : (Fac v → ℝ) →ₗ[ℝ] (Fac v → ℝ) := LinearMap.funLeft ℝ ℝ (σ u⁻¹)
    have QD : ∀ i, Q (D (X i)) = D (X (φ u i)) := fun i => funext fun Z => by
      show Y (σ u⁻¹ Z) (X i) = Y Z (X (φ u i))
      rw [YX, YX, ← inv u i (σ u⁻¹ Z), σm, mul_inv_cancel, σ1]
    have rg : ∀ z, Q (D z) ∈ LinearMap.range D := fun z => by
      have : Submodule.span ℝ (Set.range X) ≤ (LinearMap.range D).comap (Q ∘ₗ D) := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨_, (QD i).symm⟩
      exact this (by rw [spX]; exact Submodule.mem_top)
    refine ⟨(LinearEquiv.ofInjective D Dinj).symm.toLinearMap ∘ₗ (Q ∘ₗ D).codRestrict _ rg, fun i => ?_⟩
    apply Dinj
    show D ((LinearEquiv.ofInjective D Dinj).symm ⟨Q (D (X i)), rg _⟩) = _
    have := (LinearEquiv.ofInjective D Dinj).apply_symm_apply ⟨Q (D (X i)), rg _⟩
    rw [← QD]; exact congrArg Subtype.val this
  choose R hR using exR
  refine ⟨al, R, ∑ Z, Y Z, al0, hR, fun a => ?_, fun u z => ?_⟩
  · rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun Z _ => mul_nonneg (be0 Z).le (C.nn a Z)) ?_
    by_contra q; push Not at q
    refine C.ned a (C.kill _ fun Z => le_antisymm ?_ (C.nn a Z))
    have := q Z (Finset.mem_univ _)
    exact nonpos_of_mul_nonpos_right this (be0 Z)
  · have : (∑ Z, Y Z).comp (R u) = ∑ Z, Y Z := by
      refine LinearMap.ext_on spX ?_
      rintro _ ⟨i, rfl⟩
      show (∑ Z, Y Z) (R u (X i)) = _
      rw [hR, LinearMap.sum_apply, LinearMap.sum_apply]
      have bij : Function.Bijective (σ u) := ⟨fun Z Z' h => by
        have := congrArg (σ u⁻¹) h; rwa [σm, σm, inv_mul_cancel, σ1, σ1] at this, fun Z => ⟨σ u⁻¹ Z, by rw [σm, mul_inv_cancel, σ1]⟩⟩
      refine (Fintype.sum_bijective (σ u) bij _ _ fun Z => ?_).symm
      rw [YX, YX, inv]
    exact LinearMap.congr_fun this z

/-- **Diagonal model.** An elementary abelian 2-group of automorphisms that fixes the class of `w` acts on some realization in this class by changes of signs of the coordinates. -/
theorem diagonal_model (hv : IsPolytope v) (w : Real v) {m : ℕ} (φ : (Fin m → ℤˣ) →* Equiv.Perm V) (hφ : ∀ u, IsProjIso w.1 w.1 (φ u)) :
    ∃ (w' : Real v) (χ : (Fin m → ℤˣ) → Fin d → ℤˣ), cl w' = cl w ∧ ∀ u a, w'.1 (φ u a) = fun i => ((χ u i : ℤ) : ℝ) * w'.1 a i := by
  classical
  cases nonempty_fintype V
  obtain ⟨α, R, q, α0, hR, q0, hq⟩ := linear_model hv w φ hφ
  let X : V → Eh d := fun i => α i • hom w.1 i
  have hR : ∀ u a, R u (X a) = X (φ u a) := hR
  have sp : Submodule.span ℝ (Set.range X) = ⊤ := by
    refine top_le_iff.1 (PT4Fin.span_of_affine w.1 w.2.1.1 ▸ Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have : ((1, w.1 i) : Eh d) = (α i)⁻¹ • X i := by show _ = (α i)⁻¹ • α i • hom w.1 i; rw [smul_smul, inv_mul_cancel₀ (α0 i).ne', one_smul]
    show ((1, w.1 i) : Eh d) ∈ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have ext : ∀ {f g : Eh d →ₗ[ℝ] Eh d}, (∀ i, f (X i) = g (X i)) → ∀ z, f z = g z := fun h => LinearMap.congr_fun (LinearMap.ext_on sp (by rintro _ ⟨i, rfl⟩; exact h i))
  have hc : ∀ u u' z, R u (R u' z) = R u' (R u z) := fun u u' => ext (f := R u ∘ₗ R u') (g := R u' ∘ₗ R u) fun i => by
    show R u (R u' (X i)) = R u' (R u (X i))
    rw [hR, hR, hR, hR, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have h2 : ∀ u z, R u (R u z) = z := fun u => ext (f := R u ∘ₗ R u) (g := LinearMap.id) fun i => by
    show R u (R u (X i)) = X i
    rw [hR, hR, ← Equiv.Perm.mul_apply, ← map_mul, show u * u = 1 from funext fun j => Int.units_mul_self _, map_one]; rfl
  obtain ⟨a0⟩ : Nonempty V := by
    by_contra e
    have := not_nonempty_iff.1 e
    have h1 := w.2.1.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h1
    exact absurd h1 bot_ne_top
  obtain ⟨Ψ, χ, h3, h4⟩ := diagonal_coordinates (d := d) (by simp [add_comm]) R hc h2 q (fun e => by have := q0 a0; rw [e] at this; exact lt_irrefl _ this) hq
  have qX : ∀ a, 0 < q (X a) := fun a => by show 0 < q (α a • hom w.1 a); rw [map_smul]; exact mul_pos (α0 a) (q0 a)
  let w' : V → Fin d → ℝ := fun a => (q (X a))⁻¹ • (Ψ (X a)).2
  have pr : IsProjIso w.1 w' (Equiv.refl V) := ⟨Ψ, fun a => q (hom w.1 a), fun a => ⟨q0 a, by
    have e : Ψ (hom w.1 a) = (q (hom w.1 a), (Ψ (hom w.1 a)).2) := Prod.ext (h3 _) rfl
    refine e.trans ?_
    show _ = q (hom w.1 a) • ((1, w' a) : Eh d)
    refine Prod.ext (by simp) ?_
    show (Ψ (hom w.1 a)).2 = q (hom w.1 a) • (q (α a • hom w.1 a))⁻¹ • (Ψ (α a • hom w.1 a)).2
    rw [map_smul, map_smul, Prod.smul_snd, smul_smul, smul_smul, smul_eq_mul]
    have := (α0 a).ne'; have := (q0 a).ne'
    rw [show q (hom w.1 a) * (α a * q (hom w.1 a))⁻¹ * α a = 1 by field_simp, one_smul]⟩⟩
  have hw' : IsPolytope w' ∧ IsCombIso v w' (Equiv.refl V) := ⟨PT4.Face.proj_polytope w.2.1 pr, by
    have h5 := w.2.2; have h6 : IsCombIso w.1 w' (Equiv.refl V) := PT4.G.proj_comb' pr
    intro Z; rw [h5 Z, h6]; simp⟩
  refine ⟨⟨w', hw'⟩, χ, (Quotient.sound pr : cl w = cl ⟨w', hw'⟩).symm, fun u a => funext fun i => ?_⟩
  show (q (X (φ u a)))⁻¹ * (Ψ (X (φ u a))).2 i = _ * ((q (X a))⁻¹ * (Ψ (X a)).2 i)
  rw [← hR, hq, h4]; ring

end NamelessShapes.Reflections

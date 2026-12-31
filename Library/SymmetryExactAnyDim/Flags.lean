/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Statement
public import Library.SpacesNamelessDim.Step

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

A group of isometries acts freely on the complete flags of a polytope around 0, and only a reflection keeps a pair of neighbour flags.
WORDS. `Flag Q n Z`: Z 0 < Z 1 < .. < Z (n-1) are faces of Q, not empty, not all of Q. A flag is complete if n = d. `In0 Q`: 0 is an inner point of Q (each affine function that is >= 0 on Q and not 0 is > 0 at 0). `Sy Q g σ`: the isometry g carries the vertex a of Q to the vertex σ a.
Let nu_j be the linear form with nu_j <= 1 on Q and = 1 exactly on Z_j; it exists because 0 is an inner point. Let b_i be the mean of the vertices in Z_i. nu_j(b_i) = 1 for i <= j, and nu_j(b_i) < 1 for i > j. So the b_i are independent (`tri_ind`): if b_n is a combination sum a_i b_i of the earlier ones, nu_n gives sum a_i = 1, and nu_(n-1) gives nu_(n-1)(b_n) = sum a_i = 1, a contradiction. (a) If g keeps all d faces, it fixes d independent vectors, so g = 1. (b) If g keeps all faces but Z_i, and g /= 1, it fixes the d-1 independent vectors b_j, j /= i. On the line orthogonal to them it is 1 or -1; it is not 1; so g is the reflection. (c) If g maps the pair {c, c'} to {c, c''}, where c' differs from c at the place i and c'' at the place j, then i = j: if g c = c then g = 1; else g keeps Z_k for k /= j and for k /= i.

Notes on the statements. `free_flag` = (a), `mirror_flag` = (b), `orbit_flag` = (c). No group is needed: each g is treated alone. No cited theorem.

=== STATEMENTS
* Flag, In0, Sy, free_flag, mirror_flag : A group of isometries acts freely on the complete flags of a polytope around 0, and only a reflection keeps a pair of neighbour flags. WORDS: `Flag Q n Z`: Z 0 < Z 1 < .. < Z (n-1) are faces of Q, not empty, not all of Q. A flag is complete if n = d. `In0 Q`: 0 is an inner point of Q (each affine function that is >= 0 on Q and not 0 is > 0 at 0). `Sy Q g σ`: the isometry g carries the vertex a of Q to the vertex σ a.
* nu_ex : The normed form of a face
* flag_ind : The means of a flag are independent
-/

/-! # Symmetry exact any dim: flags

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Syd

open PT4.G PT4.Np

open PU6 (IsPolytope IsFace)

theorem tri_ind {F : Type} [AddCommGroup F] [Module ℝ F] : ∀ {n : ℕ} (b : Fin n → F) (ν : Fin n → F →ₗ[ℝ] ℝ), (∀ i j, i ≤ j → ν j (b i) = 1) → (∀ i j, j < i → ν j (b i) ≠ 1) → LinearIndependent ℝ b
  | 0, _, _, _, _ => linearIndependent_empty_type
  | n + 1, b, ν, h1, h2 => by
    rw [linearIndependent_finSucc']
    refine ⟨tri_ind (fun i => b i.castSucc) (fun j => ν j.castSucc) (fun i j h => h1 _ _ (by simpa using h)) (fun i j h => h2 _ _ (by simpa using h)), fun hm => ?_⟩
    have h3 : b (Fin.last n) ∈ Submodule.span ℝ (Set.range fun i : Fin n => b i.castSucc) := hm
    rw [Submodule.mem_span_range_iff_exists_fun] at h3
    obtain ⟨a, ha⟩ := h3
    have key : ∀ j : Fin (n + 1), (∀ i : Fin n, i.castSucc ≤ j) → ν j (b (Fin.last n)) = ∑ i, a i := fun j hj => by
      rw [← ha, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h1 _ _ (hj i), smul_eq_mul, mul_one]
    have e1 := key (Fin.last n) fun i => Fin.le_last _
    rw [h1 _ _ le_rfl] at e1
    rcases n with _ | n
    · simp at e1
    · exact h2 (Fin.last (n + 1)) (Fin.last n).castSucc (Fin.castSucc_lt_last _) ((key _ fun i => by simpa using Fin.le_last i).trans e1.symm)

section

variable {V : Type} [Fintype V] {d : ℕ} {Q : V → Fin d → ℝ}

def In0 (Q : V → Fin d → ℝ) : Prop := ∀ f : E d →ₗ[ℝ] ℝ, (∀ a, 0 ≤ f (1, Q a)) → f ≠ 0 → 0 < f (1, 0)

structure Flag (Q : V → Fin d → ℝ) (n : ℕ) (Z : Fin n → Set V) : Prop where
  face : ∀ i, IsFace Q (Z i)
  ne : ∀ i, (Z i).Nonempty
  prop : ∀ i, Z i ≠ Set.univ
  mono : StrictMono Z

def Sy (Q : V → Fin d → ℝ) (g : Ed d ≃ₗᵢ[ℝ] Ed d) (σ : Equiv.Perm V) : Prop := ∀ a, g (pE (Q a)) = pE (Q (σ a))

open Classical in
/-- the mean of the vertices with names in Z -/
noncomputable def bc (Q : V → Fin d → ℝ) (Z : Set V) : Ed d := (Z.toFinset.card : ℝ)⁻¹ • ∑ a ∈ Z.toFinset, pE (Q a)

theorem bc_fix {g : Ed d ≃ₗᵢ[ℝ] Ed d} {σ : Equiv.Perm V} (h : Sy Q g σ) {Z : Set V} (hZ : σ '' Z = Z) : g (bc Q Z) = bc Q Z := by
  classical
  unfold bc
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun a _ => σ a) (fun a ha => ?_) (fun a _ b _ e => σ.injective e) (fun b hb => ?_) fun a _ => h a
  · rw [Set.mem_toFinset] at ha ⊢; rw [← hZ]; exact Set.mem_image_of_mem _ ha
  · rw [Set.mem_toFinset, ← hZ] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, Set.mem_toFinset.2 ha, rfl⟩

omit [Fintype V] in
/-- the normed form of a face -/
theorem nu_ex (h0 : In0 Q) {Z : Set V} (hZ : IsFace Q Z) (hp : Z ≠ Set.univ) : ∃ ν : Ed d →ₗ[ℝ] ℝ, ∀ a, ν (pE (Q a)) ≤ 1 ∧ (ν (pE (Q a)) = 1 ↔ a ∈ Z) := by
  obtain ⟨f, f1, rfl⟩ := (face_iff _ _).1 hZ
  have f0 : f ≠ 0 := fun e => hp (Set.eq_univ_of_forall fun a => by show f _ = 0; rw [e]; rfl)
  have p := h0 f f1 f0
  refine ⟨(-(f (1, 0))⁻¹) • (f ∘ₗ LinearMap.inr ℝ ℝ (Fin d → ℝ) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap), fun a => ?_⟩
  have e : f (1, Q a) = f (1, 0) + f (0, Q a) := by rw [← map_add]; congr 1; ext <;> simp
  have v : ((-(f (1, 0))⁻¹) • (f ∘ₗ LinearMap.inr ℝ ℝ (Fin d → ℝ) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)) (pE (Q a)) = 1 - (f (1, 0))⁻¹ * f (1, Q a) := by
    show -(f (1, 0))⁻¹ * f (0, Q a) = _
    rw [e, mul_add, inv_mul_cancel₀ p.ne']; ring
  rw [v]
  have q := inv_pos.2 p
  refine ⟨by linarith [mul_nonneg q.le (f1 a)], ?_⟩
  show _ ↔ f (1, Q a) = 0
  constructor
  · intro h
    exact (mul_eq_zero.1 (by linarith : (f (1, 0))⁻¹ * f (1, Q a) = 0)).resolve_left q.ne'
  · intro h; rw [h]; ring

/-- the means of a flag are independent -/
theorem flag_ind (h0 : In0 Q) {n : ℕ} {Z : Fin n → Set V} (hZ : Flag Q n Z) : LinearIndependent ℝ fun i => bc Q (Z i) := by
  classical
  choose ν hν using fun i => nu_ex h0 (hZ.face i) (hZ.prop i)
  have cp : ∀ i, 0 < ((Z i).toFinset.card : ℝ) := fun i => by exact_mod_cast Finset.card_pos.2 (Set.toFinset_nonempty.2 (hZ.ne i))
  have val : ∀ i j, ν j (bc Q (Z i)) = ((Z i).toFinset.card : ℝ)⁻¹ * ∑ a ∈ (Z i).toFinset, ν j (pE (Q a)) := fun i j => by unfold bc; rw [map_smul, map_sum, smul_eq_mul]
  refine tri_ind _ ν (fun i j h => ?_) fun i j h => ?_
  · rw [val, Finset.sum_congr rfl fun a ha => (hν j a).2.2 (hZ.mono.monotone h (Set.mem_toFinset.1 ha)), Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (cp i).ne']
  · obtain ⟨a, ha, ha'⟩ := Set.exists_of_ssubset (hZ.mono h)
    have : ∑ a ∈ (Z i).toFinset, ν j (pE (Q a)) < ∑ a ∈ (Z i).toFinset, (1 : ℝ) := Finset.sum_lt_sum (fun a _ => (hν j a).1) ⟨a, Set.mem_toFinset.2 ha, lt_of_le_of_ne (hν j a).1 fun e => ha' ((hν j a).2.1 e)⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [val]
    intro e
    rw [inv_mul_eq_one₀ (cp i).ne'] at e
    exact this.ne e.symm

/-- (a) AN ISOMETRY THAT KEEPS A COMPLETE FLAG IS 1 -/
theorem free_flag (h0 : In0 Q) {Z : Fin d → Set V} (hZ : Flag Q d Z) {g : Ed d ≃ₗᵢ[ℝ] Ed d} {σ : Equiv.Perm V} (h : Sy Q g σ) (hk : ∀ i, σ '' Z i = Z i) : g = 1 := by
  have li := flag_ind h0 hZ
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  have : g.toLinearEquiv.toLinearMap = LinearMap.id := LinearMap.ext_on sp (by rintro _ ⟨i, rfl⟩; exact bc_fix h (hk i))
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun this x

/-- (b) AN ISOMETRY THAT IS NOT 1 AND KEEPS ALL FACES OF A COMPLETE FLAG BUT ONE IS A REFLECTION -/
theorem mirror_flag (h0 : In0 Q) {Z : Fin d → Set V} (hZ : Flag Q d Z) {g : Ed d ≃ₗᵢ[ℝ] Ed d} {σ : Equiv.Perm V} (h : Sy Q g σ) (i₀ : Fin d) (hk : ∀ i, i ≠ i₀ → σ '' Z i = Z i) (g1 : g ≠ 1) :
    ∃ v : Ed d, v ≠ 0 ∧ g = (Submodule.span ℝ {v})ᗮ.reflection ∧ ∀ i, i ≠ i₀ → inner ℝ v (bc Q (Z i)) = 0 := by
  have li := flag_ind h0 hZ
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp)
  let B := fun i => bc Q (Z i)
  let W := Submodule.span ℝ (Set.range fun i : {i // i ≠ i₀} => B i)
  have liW : LinearIndependent ℝ fun i : {i // i ≠ i₀} => B i := li.comp _ Subtype.val_injective
  have rW : finrank ℝ W = d - 1 := by
    rw [finrank_span_eq_card liW, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have d1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun e => (e ▸ i₀).elim0
  have rO : finrank ℝ Wᗮ = 1 := by
    have := Submodule.finrank_add_finrank_orthogonal W
    rw [rW, finrank_euclideanSpace_fin] at this; omega
  obtain ⟨u, u0, hu⟩ := finrank_eq_one_iff'.1 rO
  have v0 : (u : Ed d) ≠ 0 := fun e => u0 (Subtype.ext e)
  have gW : ∀ x ∈ W, g x = x := fun x hx => by
    have : Set.EqOn g.toLinearEquiv.toLinearMap (LinearMap.id : Ed d →ₗ[ℝ] Ed d) (Set.range fun i : {i // i ≠ i₀} => B i) := by rintro _ ⟨i, rfl⟩; exact bc_fix h (hk i i.2)
    exact LinearMap.eqOn_span this hx
  have guO : g u ∈ Wᗮ := fun x hx => by
    rw [← gW x hx, LinearIsometryEquiv.inner_map_map]; exact u.2 x hx
  obtain ⟨c, hc⟩ := hu ⟨g u, guO⟩
  have hc : c • (u : Ed d) = g u := congrArg Subtype.val hc
  have c1 : |c| = 1 := by
    have := congrArg norm hc
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at this
    exact (mul_eq_right₀ (norm_ne_zero_iff.2 v0)).1 this
  have top : ∀ x : Ed d, ∃ y ∈ W, ∃ t : ℝ, x = y + t • (u : Ed d) := fun x => by
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) x
    obtain ⟨t, ht⟩ := hu ⟨z, hz⟩
    exact ⟨y, hy, t, by rw [e, ← show t • (u : Ed d) = z from congrArg Subtype.val ht]⟩
  have cm : c = -1 := by
    rcases (abs_eq zero_le_one).1 c1 with e | e
    · exfalso
      refine g1 (LinearIsometryEquiv.ext fun x => ?_)
      obtain ⟨y, hy, t, rfl⟩ := top x
      show g _ = _
      rw [map_add, map_smul, gW y hy, ← hc, e, one_smul]; rfl
    · exact e
  have orth : ∀ y ∈ W, inner ℝ (u : Ed d) y = 0 := fun y hy => by rw [real_inner_comm]; exact u.2 y hy
  refine ⟨u, v0, LinearIsometryEquiv.ext fun x => ?_, fun i hi => orth _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)⟩
  obtain ⟨y, hy, t, rfl⟩ := top x
  rw [map_add, map_add, map_smul, map_smul, gW y hy, ← hc, cm, Submodule.reflection_orthogonalComplement_singleton_eq_neg, Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (orth y hy)), neg_one_smul]

end

end PT4.Syd

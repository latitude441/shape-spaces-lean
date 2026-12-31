/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.Challenge
public import Library.SpacesNamelessDim.Step
public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.AllDims.Base
public import Library.Universal.Map
public import Library.Universal.Normal
public import Library.Restriction.Defs
public import Library.Restrict.Main
public import Library.FaceShapes.Face
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

The wedge over a facet of a polytope (steps for Theorem 8.11)

=== HAND PROOF
The wedge over a facet of a polytope is a known construction. Its polar is the vertex splitting of P. McMullen, Constructions for projectively unique polytopes, Discrete Math. 14 (1976), 347-358. No theorem of that paper is used here; every fact is proved in this file.

Let `p` be a `D`-polytope, `m` the form of a facet `R`, with at least two vertices outside `R`. The wedge `we p m R` has the vertices `(x_a, m(x_a))` for all `a` and `(x_a, -m(x_a))` for `a` not in `R`.
Faces (`faces_we`). A form on the space of the wedge has the values `f(x_a) + t m(x_a)` and `f(x_a) - t m(x_a)`. By the sign of `t` its zeros are the two copies of a face of `p`, or lie in the first copy, or in the second copy. Conversely each face of `p` gives these three faces. So the face lattice depends only on that of `p` and on `R`.
Realizations (`we_iso`, `wf_facet`). In a realization of the wedge the two copies are realizations of `p`, and they have the facet `R` in common. If the shape of `R` determines the member of the family, both copies have the same one. So there are injective linear maps `phi`, `phi'` that take the vectors of `p` to positive multiples of those of the two copies. If the vertices of `R` leave no freedom in the factors (`Irr`), then `phi' - c phi` is `0` on `R` for a number `c`, so it is `m(.) h` with a vector `h`. This gives the linear map from the wedge.
Automorphisms (`two_aut`). An automorphism takes the first copy to the first copy, the second copy, or to the two copies of a face `Z` of `p`. In the last case with a vertex of `Z` outside `R` the conjugate of the exchange preserves the first copy, so it is `1` there, but the exchange moves a vertex of the image. So the automorphism or its product with the exchange preserves the first copy, and then it is `1`, if `p` has no automorphism other than `1`.
Restriction (`restrMap_cont`). The class of a face depends continuously on the class of the polytope.

=== FIDELITY
Auxiliary facts for `MirrorFixesShapes.lean`; the statements of the paper are there. A form is a linear form on `ℝ × ℝ^D`, and the vector of a point `x` is `(1, x)`. The paper asks for one vertex outside the facet, this file for two; the theorem has them because the number of the vertices is as large as we want.
-/

open Module

namespace NamelessShapes.MirrorWedge

open PT4.G
open PT4.Np (E)
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
export PT4.G (Real)

/-! ## 0. Vectors, forms and the restriction to a face -/

section
variable {W : Type} {D : ℕ}

theorem zero_form {p : W → Fin D → ℝ} (hp : IsPolytope p) {f : E D →ₗ[ℝ] ℝ} (h : ∀ v, f (1, p v) = 0) : f = 0 :=
  LinearMap.ext_on_range (PT4Fin.span_of_affine p hp.1) fun v => by rw [h, LinearMap.zero_apply]

theorem forms_comb {p w : W → Fin D → ℝ} (h1 : ∀ f : E D →ₗ[ℝ] ℝ, (∀ v, 0 ≤ f (1, p v)) → ∃ f' : E D →ₗ[ℝ] ℝ, (∀ v, 0 ≤ f' (1, w v)) ∧ ∀ v, f' (1, w v) = 0 ↔ f (1, p v) = 0)
    (h2 : ∀ f : E D →ₗ[ℝ] ℝ, (∀ v, 0 ≤ f (1, w v)) → ∃ f' : E D →ₗ[ℝ] ℝ, (∀ v, 0 ≤ f' (1, p v)) ∧ ∀ v, f' (1, p v) = 0 ↔ f (1, w v) = 0) : IsCombIso p w (Equiv.refl W) := by
  intro Z
  rw [show (Equiv.refl W) '' Z = Z by simp]
  constructor
  · intro hZ
    obtain ⟨f, a, b⟩ := (face_iff p Z).1 hZ
    obtain ⟨f', a', b'⟩ := h1 f a
    refine (face_iff w Z).2 ⟨f', a', ?_⟩
    rw [b]; ext v; exact (b' v).symm
  · intro hZ
    obtain ⟨f, a, b⟩ := (face_iff w Z).1 hZ
    obtain ⟨f', a', b'⟩ := h2 f a
    refine (face_iff p Z).2 ⟨f', a', ?_⟩
    rw [b]; ext v; exact (b' v).symm

theorem comb_faces {p : W → Fin D → ℝ} {w : W → Fin D → ℝ} (h : IsCombIso p w (Equiv.refl W)) (Z : Set W) : IsFace p Z ↔ IsFace w Z := by
  have := h Z
  rwa [show (Equiv.refl W) '' Z = Z by simp] at this

/-- the vector of A -/
def apx (D : ℕ) (β : ℝ) : E (D + 1) := (β + 1, Fin.snoc (α := fun _ => ℝ) 0 1)

/-- the part of a vector in the old space, along the vector of A -/
def dn (D : ℕ) (β : ℝ) : E (D + 1) →ₗ[ℝ] E D where
  toFun z := (z.1 - z.2 (Fin.last D) * (β + 1), fun j => z.2 j.castSucc)
  map_add' z z' := by
    refine Prod.ext ?_ (funext fun j => rfl)
    show z.1 + z'.1 - (z.2 (Fin.last D) + z'.2 (Fin.last D)) * (β + 1) = (z.1 - z.2 (Fin.last D) * (β + 1)) + (z'.1 - z'.2 (Fin.last D) * (β + 1))
    ring
  map_smul' t z := by
    refine Prod.ext ?_ (funext fun j => rfl)
    show t * z.1 - (t * z.2 (Fin.last D)) * (β + 1) = t * (z.1 - z.2 (Fin.last D) * (β + 1))
    ring

theorem dn_up (β : ℝ) (z : E D) : dn D β (up D z) = z := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show z.1 - (Fin.snoc (α := fun _ => ℝ) z.2 0 : Fin (D + 1) → ℝ) (Fin.last D) * (β + 1) = z.1
    simp
  · show (Fin.snoc (α := fun _ => ℝ) z.2 0 : Fin (D + 1) → ℝ) j.castSucc = z.2 j
    simp

theorem dn_apx (β : ℝ) : dn D β (apx D β) = 0 := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (β + 1) - (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) (Fin.last D) * (β + 1) = 0
    simp
  · show (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) j.castSucc = 0
    simp

theorem last_up (z : E D) : lastc D (up D z) = 0 := by
  show (Fin.snoc (α := fun _ => ℝ) z.2 0 : Fin (D + 1) → ℝ) (Fin.last D) = 0
  simp

theorem last_apx (β : ℝ) : lastc D (apx D β) = 1 := by
  show (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) (Fin.last D) = 1
  simp

theorem dec (β : ℝ) (z : E (D + 1)) : z = up D (dn D β z) + lastc D z • apx D β := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show z.1 = (z.1 - z.2 (Fin.last D) * (β + 1)) + z.2 (Fin.last D) * (β + 1)
    ring
  · show z.2 j = (Fin.snoc (α := fun _ => ℝ) (fun j => z.2 j.castSucc) 0 : Fin (D + 1) → ℝ) j + z.2 (Fin.last D) * (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- the form (f, t) -/
def fm (β : ℝ) (f : E D →ₗ[ℝ] ℝ) (t : ℝ) : E (D + 1) →ₗ[ℝ] ℝ := f ∘ₗ dn D β + t • lastc D

theorem fm_up (β : ℝ) (f : E D →ₗ[ℝ] ℝ) (t : ℝ) : (fm β f t) ∘ₗ up D = f := by
  ext z
  all_goals simp [fm, dn_up, last_up]

theorem fm_apx (β : ℝ) (f : E D →ₗ[ℝ] ℝ) (t : ℝ) : fm β f t (apx D β) = t := by
  simp [fm, dn_apx, last_apx]

theorem val_form (β : ℝ) (F : E (D + 1) →ₗ[ℝ] ℝ) (z : E (D + 1)) : F z = (F ∘ₗ up D) (dn D β z) + lastc D z * F (apx D β) := by
  conv_lhs => rw [dec β z]
  rw [map_add, map_smul, smul_eq_mul]; rfl

theorem form_zero {β : ℝ} {F : E (D + 1) →ₗ[ℝ] ℝ} (h1 : F ∘ₗ up D = 0) (h2 : F (apx D β) = 0) : F = 0 := by
  refine LinearMap.ext fun z => ?_
  rw [val_form β F z, h1, h2]; simp

end

/-- THEOREM (D): the restriction map of a marked face of any dimension is continuous -/
theorem restrMap_cont {I V : Type} [Finite V] {r d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {F : I → Fin r → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F v e) :
    Continuous (restrMap hF h) := by
  obtain ⟨ν, S, G, Θ, hI, ⟨-, h3⟩, ⟨h1, h2⟩, -⟩ := G2_all d V v hv Unit (fun _ => I) (fun _ => r) (fun _ => F) (fun _ => e) (fun _ => hF) (fun _ => h)
  have hG : ∀ y : S, IsPolytope (G () y) ∧ IsCombIso F (G () y) (Equiv.refl I) := fun y => by
    refine ⟨(hI.fam ()).1.1 y, ?_⟩
    obtain ⟨F0, k0⟩ := restr_exists hF h (Θ.symm y)
    have k1 := h3 () (Θ.symm y)
    rw [Equiv.apply_symm_apply] at k1
    obtain ⟨w, hw⟩ := cl_surj (Θ.symm y)
    exact comb_trans F0.2.2 (proj_comb ((k0 w hw).unique (k1 w hw) F0.2.1 ((hI.fam ()).1.1 y)))
  let R : S → Real F := fun y => ⟨G () y, hG y⟩
  have hR : Continuous R := Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => PT4.Topo.reg_cont continuous_subtype_val ((hI.fam ()).2 i a)) _
  have e1 : restrMap hF h = fun c => cl (R (Θ c)) := funext fun c => (restrMap_spec hF h c (R (Θ c))).2 (h3 () c)
  rw [e1]
  exact (PT4.Topo.cl_cont F).comp (hR.comp h1)


section
variable {V : Type} {D : ℕ}

/-- the names of the wedge: all vertices, and a second copy of those that are not in R -/
abbrev Wn (R : Set V) : Type := V ⊕ {a : V // a ∉ R}

/-- the wedge -/
noncomputable def we (p : V → Fin D → ℝ) (m : E D →ₗ[ℝ] ℝ) (R : Set V) : Wn R → Fin (D + 1) → ℝ
  | .inl a => Fin.snoc (α := fun _ => ℝ) (p a) (m (1, p a))
  | .inr a => Fin.snoc (α := fun _ => ℝ) (p a.1) (-(m (1, p a.1)))

/-- the hypotheses on the base: a polytope, the form m of the facet R, and two vertices off R -/
structure Bs (p : V → Fin D → ℝ) (m : E D →ₗ[ℝ] ℝ) (R : Set V) : Prop where
  poly : IsPolytope p
  nn : ∀ a, 0 ≤ m (1, p a)
  z : ∀ a, m (1, p a) = 0 ↔ a ∈ R
  uq : ∀ g : E D →ₗ[ℝ] ℝ, (∀ a ∈ R, g (1, p a) = 0) → ∃ κ : ℝ, g = κ • m
  two : ∃ a b, a ∉ R ∧ b ∉ R ∧ a ≠ b

variable {p : V → Fin D → ℝ} {m : E D →ₗ[ℝ] ℝ} {R : Set V}

theorem Bs.pos (B : Bs p m R) {a : V} (h : a ∉ R) : 0 < m (1, p a) := lt_of_le_of_ne (B.nn a) fun e => h ((B.z a).1 e.symm)

theorem vec_inl (a : V) : ((1, we p m R (.inl a)) : E (D + 1)) = up D (1, p a) + m (1, p a) • apx D (-1) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (1 : ℝ) = 1 + m (1, p a) * (-1 + 1)
    ring
  · show (Fin.snoc (α := fun _ => ℝ) (p a) (m (1, p a)) : Fin (D + 1) → ℝ) j = (Fin.snoc (α := fun _ => ℝ) (p a) 0 : Fin (D + 1) → ℝ) j + m (1, p a) * (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem vec_inr (a : {a : V // a ∉ R}) : ((1, we p m R (.inr a)) : E (D + 1)) = up D (1, p a.1) - m (1, p a.1) • apx D (-1) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · show (1 : ℝ) = 1 - m (1, p a.1) * (-1 + 1)
    ring
  · show (Fin.snoc (α := fun _ => ℝ) (p a.1) (-(m (1, p a.1))) : Fin (D + 1) → ℝ) j = (Fin.snoc (α := fun _ => ℝ) (p a.1) 0 : Fin (D + 1) → ℝ) j - m (1, p a.1) * (Fin.snoc (α := fun _ => ℝ) 0 1 : Fin (D + 1) → ℝ) j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem v_inl (F : E (D + 1) →ₗ[ℝ] ℝ) (a : V) : F (1, we p m R (.inl a)) = (F ∘ₗ up D) (1, p a) + m (1, p a) * F (apx D (-1)) := by
  rw [vec_inl, map_add, map_smul, smul_eq_mul]; rfl

theorem v_inr (F : E (D + 1) →ₗ[ℝ] ℝ) (a : {a : V // a ∉ R}) : F (1, we p m R (.inr a)) = (F ∘ₗ up D) (1, p a.1) - m (1, p a.1) * F (apx D (-1)) := by
  rw [vec_inr, map_sub, map_smul, smul_eq_mul]; rfl

/-! ## 1. The faces -/

/-- both copies, the first copy, the second copy of a set of names -/
def bo (R : Set V) (Z : Set V) : Set (Wn R) := {v | Sum.elim id Subtype.val v ∈ Z}
def pl (R : Set V) (Z : Set V) : Set (Wn R) := {v | Sum.elim (fun a => a ∈ Z) (fun _ => False) v}
def mi (R : Set V) (Z : Set V) : Set (Wn R) := {v | Sum.elim (fun a => a ∈ R ∧ a ∈ Z) (fun a => a.1 ∈ Z) v}

theorem bo_l {Z : Set V} {a : V} : (.inl a : Wn R) ∈ bo R Z ↔ a ∈ Z := Iff.rfl
theorem bo_r {Z : Set V} {a : {a : V // a ∉ R}} : (.inr a : Wn R) ∈ bo R Z ↔ a.1 ∈ Z := Iff.rfl
theorem pl_l {Z : Set V} {a : V} : (.inl a : Wn R) ∈ pl R Z ↔ a ∈ Z := Iff.rfl
theorem pl_r {Z : Set V} {a : {a : V // a ∉ R}} : (.inr a : Wn R) ∈ pl R Z ↔ False := Iff.rfl
theorem mi_l {Z : Set V} {a : V} : (.inl a : Wn R) ∈ mi R Z ↔ a ∈ R ∧ a ∈ Z := Iff.rfl
theorem mi_r {Z : Set V} {a : {a : V // a ∉ R}} : (.inr a : Wn R) ∈ mi R Z ↔ a.1 ∈ Z := Iff.rfl

theorem faces_we (B : Bs p m R) (Z' : Set (Wn R)) : IsFace (we p m R) Z' ↔ ∃ Z, IsFace p Z ∧ (Z' = bo R Z ∨ Z' = pl R Z ∨ Z' = mi R Z) := by
  constructor
  · intro h
    obtain ⟨F, h1, rfl⟩ := (face_iff _ _).1 h
    obtain ⟨f, hf⟩ : ∃ f, f = F ∘ₗ up D := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = F (apx D (-1)) := ⟨_, rfl⟩
    have vl : ∀ a, F (1, we p m R (.inl a)) = f (1, p a) + m (1, p a) * t := fun a => by rw [v_inl, hf, ht]
    have vr : ∀ a, F (1, we p m R (.inr a)) = f (1, p a.1) - m (1, p a.1) * t := fun a => by rw [v_inr, hf, ht]
    have nl := fun a => vl a ▸ h1 (.inl a)
    have nr := fun a => vr a ▸ h1 (.inr a)
    rcases lt_trichotomy t 0 with k | k | k
    · refine ⟨{a | (f + t • m) (1, p a) = 0}, (face_iff _ _).2 ⟨f + t • m, fun a => ?_, rfl⟩, Or.inr (Or.inl ?_)⟩
      · have := nl a; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
      · ext (a | a)
        · show F (1, we p m R (.inl a)) = 0 ↔ (f + t • m) (1, p a) = 0
          rw [vl]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        · show F (1, we p m R (.inr a)) = 0 ↔ False
          rw [vr, iff_false]
          have := nl a.1; have := mul_neg_of_pos_of_neg (B.pos a.2) k
          intro e; linarith
    · refine ⟨{a | f (1, p a) = 0}, (face_iff _ _).2 ⟨f, fun a => ?_, rfl⟩, Or.inl ?_⟩
      · have := nl a; rw [k, mul_zero, add_zero] at this; exact this
      · ext (a | a)
        · show F (1, we p m R (.inl a)) = 0 ↔ f (1, p a) = 0
          rw [vl, k, mul_zero, add_zero]
        · show F (1, we p m R (.inr a)) = 0 ↔ f (1, p a.1) = 0
          rw [vr, k, mul_zero, sub_zero]
    · refine ⟨{a | (f - t • m) (1, p a) = 0}, (face_iff _ _).2 ⟨f - t • m, fun a => ?_, rfl⟩, Or.inr (Or.inr ?_)⟩
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        by_cases q : a ∈ R
        · have := nl a; rw [(B.z a).2 q] at this ⊢; linarith
        · have := nr ⟨a, q⟩; simp only at this; linarith
      · ext (a | a)
        · show F (1, we p m R (.inl a)) = 0 ↔ a ∈ R ∧ (f - t • m) (1, p a) = 0
          rw [vl]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          by_cases q : a ∈ R
          · rw [(B.z a).2 q]; simp [q]
          · simp only [q, false_and, iff_false]
            have := nr ⟨a, q⟩; have := mul_pos (B.pos q) k
            intro e; simp only at *; linarith
        · show F (1, we p m R (.inr a)) = 0 ↔ (f - t • m) (1, p a.1) = 0
          rw [vr]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨Z, hZ, h⟩
    obtain ⟨g, g1, rfl⟩ := (face_iff _ _).1 hZ
    have ev : ∀ (f : E D →ₗ[ℝ] ℝ) (t : ℝ), (∀ a, fm (-1) f t (1, we p m R (.inl a)) = f (1, p a) + m (1, p a) * t) ∧ ∀ a, fm (-1) f t (1, we p m R (.inr a)) = f (1, p a.1) - m (1, p a.1) * t := fun f t =>
      ⟨fun a => by rw [v_inl, fm_up, fm_apx], fun a => by rw [v_inr, fm_up, fm_apx]⟩
    rcases h with rfl | rfl | rfl
    · refine (face_iff _ _).2 ⟨fm (-1) g 0, ?_, ?_⟩
      · rintro (a | a)
        · rw [(ev g 0).1, mul_zero, add_zero]; exact g1 a
        · rw [(ev g 0).2, mul_zero, sub_zero]; exact g1 a.1
      · ext (a | a)
        · show g (1, p a) = 0 ↔ fm (-1) g 0 (1, we p m R (.inl a)) = 0
          rw [(ev g 0).1, mul_zero, add_zero]
        · show g (1, p a.1) = 0 ↔ fm (-1) g 0 (1, we p m R (.inr a)) = 0
          rw [(ev g 0).2, mul_zero, sub_zero]
    · refine (face_iff _ _).2 ⟨fm (-1) (g + m) (-1), ?_, ?_⟩
      · rintro (a | a)
        · rw [(ev _ _).1, LinearMap.add_apply]; have := g1 a; linarith
        · rw [(ev _ _).2, LinearMap.add_apply]; have := g1 a.1; have := B.nn a.1; linarith
      · ext (a | a)
        · show g (1, p a) = 0 ↔ fm (-1) (g + m) (-1) (1, we p m R (.inl a)) = 0
          rw [(ev _ _).1, LinearMap.add_apply]; constructor <;> intro h <;> linarith
        · show False ↔ fm (-1) (g + m) (-1) (1, we p m R (.inr a)) = 0
          rw [(ev _ _).2, LinearMap.add_apply, false_iff]; have := g1 a.1; have := B.pos a.2
          intro h; linarith
    · refine (face_iff _ _).2 ⟨fm (-1) (g + m) 1, ?_, ?_⟩
      · rintro (a | a)
        · rw [(ev _ _).1, LinearMap.add_apply]; have := g1 a; have := B.nn a; linarith
        · rw [(ev _ _).2, LinearMap.add_apply]; have := g1 a.1; linarith
      · ext (a | a)
        · show a ∈ R ∧ g (1, p a) = 0 ↔ fm (-1) (g + m) 1 (1, we p m R (.inl a)) = 0
          rw [(ev _ _).1, LinearMap.add_apply]; have h1 := g1 a; have h2 := B.nn a
          rw [← B.z a]
          exact ⟨fun h => by rw [h.1, h.2]; ring, fun h => ⟨by linarith, by linarith⟩⟩
        · show g (1, p a.1) = 0 ↔ fm (-1) (g + m) 1 (1, we p m R (.inr a)) = 0
          rw [(ev _ _).2, LinearMap.add_apply]; constructor <;> intro h <;> linarith

/-- the wedge is a polytope -/
theorem poly_we [Finite V] (B : Bs p m R) : IsPolytope (we p m R) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {a : V // a ∉ R}
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ ?_⟩
  · by_contra h
    obtain ⟨F, F0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    have hv : ∀ v, F (1, we p m R v) = 0 := fun v => hF (Submodule.subset_span ⟨v, rfl⟩)
    obtain ⟨a, -, ha, -, -⟩ := B.two
    have h1 := hv (.inl a); have h2 := hv (.inr ⟨a, ha⟩)
    rw [v_inl] at h1; rw [v_inr] at h2; simp only at h2
    have t0 : F (apx D (-1)) = 0 := by
      have : m (1, p a) * F (apx D (-1)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (B.pos ha).ne'
    exact F0 (form_zero (β := -1) (zero_form B.poly fun v => by have := hv (.inl v); rw [v_inl, t0, mul_zero, add_zero] at this; exact this) t0)
  · have fv := fun v => PT4Fin.face_vertex p B.poly.2 v
    rintro (a | a)
    · by_cases q : a ∈ R
      · refine (faces_we B _).2 ⟨{a}, fv a, Or.inl ?_⟩
        ext (b | b)
        · show (Sum.inl b : Wn R) = .inl a ↔ b = a
          simp
        · show (Sum.inr b : Wn R) = .inl a ↔ b.1 = a
          simp only [reduceCtorEq, false_iff]; exact fun e => b.2 (e ▸ q)
      · refine (faces_we B _).2 ⟨{a}, fv a, Or.inr (Or.inl ?_)⟩
        ext (b | b)
        · show (Sum.inl b : Wn R) = .inl a ↔ b = a
          simp
        · show (Sum.inr b : Wn R) = .inl a ↔ False
          simp
    · refine (faces_we B _).2 ⟨{a.1}, fv a.1, Or.inr (Or.inr ?_)⟩
      ext (b | b)
      · show (Sum.inl b : Wn R) = .inr a ↔ b ∈ R ∧ b = a.1
        simp only [reduceCtorEq, false_iff]; rintro ⟨h, rfl⟩; exact a.2 h
      · show (Sum.inr b : Wn R) = .inr a ↔ b.1 = a.1
        rw [Sum.inr.injEq, Subtype.ext_iff]

/-- the faces of the wedge depend only on the faces of the base and on R -/
theorem comb_we {p' : V → Fin D → ℝ} {m' : E D →ₗ[ℝ] ℝ} (B : Bs p m R) (B' : Bs p' m' R) (h : IsCombIso p p' (Equiv.refl V)) : IsCombIso (we p m R) (we p' m' R) (Equiv.refl _) := fun Z => by
  rw [show (Equiv.refl _) '' Z = Z by simp, faces_we B, faces_we B']
  exact exists_congr fun Y => and_congr (comb_faces h Y) Iff.rfl

/-- the first copy is a face, and it is the base -/
theorem face_we (B : Bs p m R) : FaceAs p (we p m R) (Sum.inl : V → Wn R) := by
  refine ⟨Sum.inl_injective, ?_, up D + m.smulRight (apx D (-1)), fun _ => 1, ?_, fun a => ⟨one_pos, by rw [one_smul, vec_inl]; rfl⟩⟩
  · refine (faces_we B _).2 ⟨Set.univ, (face_iff _ _).2 ⟨0, fun _ => le_rfl, by ext; simp⟩, Or.inr (Or.inl ?_)⟩
    ext (a | a) <;> simp [pl]
  · refine Function.LeftInverse.injective (g := dn D (-1)) fun z => ?_
    show dn D (-1) (up D z + m z • apx D (-1)) = z
    rw [map_add, map_smul, dn_up, dn_apx, smul_zero, add_zero]

/-! ## 2. The realizations -/

/-- EVERY REALIZATION WITH ONE CENTRE h IS THE WEDGE -/
theorem we_iso [Finite V] (B : Bs p m R) {w : Wn R → Fin (D + 1) → ℝ} (hw : IsPolytope w) (com : IsCombIso (we p m R) w (Equiv.refl _)) (r : FaceAs p w (Sum.inl : V → Wn R)) (h : E (D + 1))
    (hh : ∀ a : {a : V // a ∉ R}, ∃ x x' : ℝ, ((1, w (.inr a)) : E (D + 1)) = x • (1, w (.inl a.1)) + x' • h) : IsProjIso (we p m R) w (Equiv.refl _) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {a : V // a ∉ R}
  obtain ⟨-, -, φ, k, φi, hk⟩ := r
  have fw := fun Z => comb_faces com Z
  have full : IsFace p Set.univ := (face_iff _ _).2 ⟨0, fun _ => le_rfl, by ext; simp⟩
  -- the form of the second copy
  obtain ⟨F, F1, F2⟩ := (face_iff w _).1 ((fw _).1 ((faces_we B _).2 ⟨Set.univ, full, Or.inr (Or.inr rfl)⟩))
  have Fl : ∀ a, F (1, w (.inl a)) = 0 ↔ a ∈ R := fun a => by
    have : (.inl a : Wn R) ∈ mi R Set.univ ↔ (.inl a : Wn R) ∈ {i | F (1, w i) = 0} := by rw [F2]
    rw [mi_l] at this; simpa using this.symm
  have Fr : ∀ a, F (1, w (.inr a)) = 0 := fun a => by
    have : (.inr a : Wn R) ∈ {i | F (1, w i) = 0} := F2 ▸ (mi_r.2 trivial)
    exact this
  have Fp : ∀ a, (F ∘ₗ φ) (1, p a) = k a * F (1, w (.inl a)) := fun a => by
    show F (φ _) = _; rw [(hk a).2, map_smul, smul_eq_mul]
  obtain ⟨κ, hκ⟩ := B.uq (F ∘ₗ φ) fun a ha => by rw [Fp, (Fl a).2 ha, mul_zero]
  have Fm : ∀ a, κ * m (1, p a) = k a * F (1, w (.inl a)) := fun a => by rw [← Fp, hκ]; rfl
  have Fpos : ∀ a, a ∉ R → 0 < F (1, w (.inl a)) := fun a ha => lt_of_le_of_ne (F1 _) fun e => ha ((Fl a).1 e.symm)
  -- the numbers x, x'
  choose x x' hx using hh
  have x'0 : ∀ a, x' a ≠ 0 := fun a e => by
    have h1 := hx a
    rw [e, zero_smul, add_zero] at h1
    have h2 := Fr a
    rw [h1, map_smul, smul_eq_mul] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right (Fpos a.1 a.2).ne'
    rw [h3, zero_smul] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  have x0 : ∀ a, 0 < x a := fun a => by
    obtain ⟨b, hb, ba⟩ : ∃ b, b ∉ R ∧ b ≠ a.1 := by
      obtain ⟨b, b', h1, h2, h3⟩ := B.two
      by_cases e : b = a.1
      · exact ⟨b', h2, fun q => h3 (e.trans q.symm)⟩
      · exact ⟨b, h1, e⟩
    obtain ⟨G, G1, G2⟩ := (face_iff w _).1 ((fw _).1 ((faces_we B _).2 ⟨{b}, PT4Fin.face_vertex p B.poly.2 b, Or.inl rfl⟩))
    have Gz : ∀ v, G (1, w v) = 0 ↔ v ∈ bo R {b} := fun v => by rw [G2]; rfl
    have g1 : G (1, w (.inl b)) = 0 := (Gz _).2 (bo_l.2 rfl)
    have g2 : G (1, w (.inr ⟨b, hb⟩)) = 0 := (Gz _).2 (bo_r.2 rfl)
    have g3 : 0 < G (1, w (.inl a.1)) := lt_of_le_of_ne (G1 _) fun e => ba (Set.mem_singleton_iff.1 (bo_l.1 ((Gz _).1 e.symm))).symm
    have g4 : 0 < G (1, w (.inr a)) := lt_of_le_of_ne (G1 _) fun e => ba (Set.mem_singleton_iff.1 (bo_r.1 ((Gz _).1 e.symm))).symm
    rw [hx ⟨b, hb⟩, map_add, map_smul, map_smul, g1, smul_zero, zero_add, smul_eq_mul] at g2
    have g5 := (mul_eq_zero.1 g2).resolve_left (x'0 _)
    rw [hx a, map_add, map_smul, map_smul, g5, smul_zero, add_zero, smul_eq_mul] at g4
    exact (pos_iff_pos_of_mul_pos g4).2 g3
  have Fh : ∀ a, x a * F (1, w (.inl a.1)) + x' a * F h = 0 := fun a => by
    have := Fr a; rwa [hx a, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  have h0 : F h ≠ 0 := fun e => by
    obtain ⟨a, -, ha, -, -⟩ := B.two
    have := Fh ⟨a, ha⟩
    rw [e, mul_zero, add_zero] at this
    exact (mul_pos (x0 _) (Fpos a ha)).ne' this
  -- the map
  obtain ⟨la, hla⟩ : ∃ la, la = - κ / (2 * F h) := ⟨_, rfl⟩
  have e2 : 2 * la * F h = -κ := by rw [hla]; field_simp
  let g : E (D + 1) →ₗ[ℝ] E (D + 1) := φ ∘ₗ dn D (-1) - (lastc D - m ∘ₗ dn D (-1)).smulRight (la • h)
  have gv : ∀ z, g z = φ (dn D (-1) z) - (lastc D z - m (dn D (-1) z)) • (la • h) := fun z => rfl
  have gl : ∀ a, g (1, we p m R (.inl a)) = k a • (1, w (.inl a)) := fun a => by
    have d1 : dn D (-1) (up D (1, p a) + m (1, p a) • apx D (-1)) = (1, p a) := by rw [map_add, map_smul, dn_up, dn_apx, smul_zero, add_zero]
    have d2 : lastc D (up D (1, p a) + m (1, p a) • apx D (-1)) = m (1, p a) := by rw [map_add, map_smul, last_up, last_apx, zero_add, smul_eq_mul, mul_one]
    rw [gv, vec_inl, d1, d2, sub_self, zero_smul, sub_zero, (hk a).2]
  have gr : ∀ a : {a : V // a ∉ R}, g (1, we p m R (.inr a)) = (k a.1 / x a) • (1, w (.inr a)) := fun a => by
    have xa := (x0 a).ne'
    have d1 : dn D (-1) (up D (1, p a.1) - m (1, p a.1) • apx D (-1)) = (1, p a.1) := by rw [map_sub, map_smul, dn_up, dn_apx, smul_zero, sub_zero]
    have d2 : lastc D (up D (1, p a.1) - m (1, p a.1) • apx D (-1)) = - m (1, p a.1) := by rw [map_sub, map_smul, last_up, last_apx, zero_sub, smul_eq_mul, mul_one]
    rw [gv, vec_inr, d1, d2, (hk a.1).2, hx a, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ xa, sub_eq_add_neg]
    congr 1
    rw [← neg_smul, smul_smul]
    congr 1
    have e1 := Fm a.1; have e3 := Fh a
    refine mul_right_cancel₀ h0 (mul_right_cancel₀ xa ?_)
    have : k a.1 / x a * x' a * F h * x a = k a.1 * (x' a * F h) := by field_simp
    rw [this]
    linear_combination (m (1, p a.1) * x a) * e2 - x a * e1 - k a.1 * e3
  have gs : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← PT4Fin.span_of_affine w hw.1, Submodule.span_le]
    rintro _ ⟨v | a, rfl⟩
    · exact ⟨(k v)⁻¹ • (1, we p m R (.inl v)), by rw [map_smul, gl, smul_smul, inv_mul_cancel₀ (hk v).1.ne', one_smul]⟩
    · have := div_pos (hk a.1).1 (x0 a)
      exact ⟨(k a.1 / x a)⁻¹ • (1, we p m R (.inr a)), by rw [map_smul, gr, smul_smul, inv_mul_cancel₀ this.ne', one_smul]⟩
  refine ⟨LinearEquiv.ofInjectiveEndo g (LinearMap.injective_iff_surjective.2 gs), fun v => match v with
    | .inl v => k v
    | .inr a => k a.1 / x a, ?_⟩
  rintro (v | a)
  · exact ⟨(hk v).1, gl v⟩
  · exact ⟨div_pos (hk a.1).1 (x0 a), gr a⟩

end


/-! ## 1. The exchange of the two copies -/

section
variable {V : Type} {D : ℕ} {p : V → Fin D → ℝ} {m : E D →ₗ[ℝ] ℝ} {R : Set V}

open Classical in
noncomputable def swf (R : Set V) : Wn R → Wn R
  | .inl a => if h : a ∈ R then .inl a else .inr ⟨a, h⟩
  | .inr a => .inl a.1

theorem swf_in {a : V} (h : a ∈ R) : swf R (.inl a) = .inl a := dite_eq_left h
theorem swf_off {a : V} (h : a ∉ R) : swf R (.inl a) = .inr ⟨a, h⟩ := dite_eq_right h
theorem swf_r (a : {a : V // a ∉ R}) : swf R (.inr a) = .inl a.1 := rfl

theorem swf_swf (v : Wn R) : swf R (swf R v) = v := by
  rcases v with a | a
  · by_cases h : a ∈ R
    · rw [swf_in h, swf_in h]
    · rw [swf_off h, swf_r]
  · rw [swf_r, swf_off a.2]

noncomputable def sw (R : Set V) : Equiv.Perm (Wn R) := ⟨swf R, swf R, swf_swf, swf_swf⟩

theorem sw_sw (v : Wn R) : sw R (sw R v) = v := swf_swf v

theorem sw_mem (T : Set (Wn R)) (v : Wn R) : v ∈ sw R '' T ↔ sw R v ∈ T := by
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [sw_sw]
  · intro h; exact ⟨_, h, sw_sw v⟩

theorem sw_bo (Z : Set V) : sw R '' bo R Z = bo R Z := by
  ext (a | a)
  · rw [sw_mem]
    by_cases h : a ∈ R
    · rw [show sw R (.inl a) = .inl a from swf_in h]
    · rw [show sw R (.inl a) = .inr ⟨a, h⟩ from swf_off h]; rfl
  · rw [sw_mem]; rfl

theorem sw_pl (Z : Set V) : sw R '' pl R Z = mi R Z := by
  ext (a | a)
  · rw [sw_mem, mi_l]
    by_cases h : a ∈ R
    · rw [show sw R (.inl a) = .inl a from swf_in h, pl_l]; simp [h]
    · rw [show sw R (.inl a) = .inr ⟨a, h⟩ from swf_off h, pl_r]; simp [h]
  · rw [sw_mem]; rfl

theorem sw_mi (Z : Set V) : sw R '' mi R Z = pl R Z := by
  ext v; rw [← sw_pl, sw_mem, sw_mem, sw_sw]

theorem sw_comb (B : Bs p m R) : IsCombIso (we p m R) (we p m R) (sw R) := by
  have k : ∀ Z, IsFace (we p m R) Z → IsFace (we p m R) (sw R '' Z) := fun Z h => by
    obtain ⟨Y, hY, e⟩ := (faces_we B Z).1 h
    refine (faces_we B _).2 ⟨Y, hY, ?_⟩
    rcases e with rfl | rfl | rfl
    · exact Or.inl (sw_bo _)
    · exact Or.inr (Or.inr (sw_pl _))
    · exact Or.inr (Or.inl (sw_mi _))
  refine fun Z => ⟨k Z, fun h => ?_⟩
  have := k _ h
  rwa [show sw R '' (sw R '' Z) = Z by ext v; rw [sw_mem, sw_mem, sw_sw]] at this

/-! ## 2. Two automorphisms -/

/-- an automorphism that keeps the first copy is 1 there -/
theorem fix_first [Finite V] (B : Bs p m R) (ns : NoSym p) {τ : Equiv.Perm (Wn R)} (h : IsCombIso (we p m R) (we p m R) τ) (hP : τ '' Set.range (Sum.inl : V → Wn R) = Set.range (Sum.inl : V → Wn R)) (a : V) : τ (.inl a) = .inl a := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {a : V // a ∉ R}
  have ex : ∀ a, ∃ b, (.inl b : Wn R) = τ (.inl a) := fun a => (Set.ext_iff.1 hP _).1 (Set.mem_image_of_mem τ (Set.mem_range_self a))
  choose f hf using ex
  have fi : Function.Injective f := fun x y e => Sum.inl_injective (τ.injective (by rw [← hf, ← hf, e]))
  let ρ : V ≃ V := Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi)
  have e := ns ρ fun Z => by
    rw [face_of_face (face_we B) Z, h, face_of_face (face_we B)]
    have : τ '' (Sum.inl '' Z) = Sum.inl '' (ρ '' Z) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr fun z _ => (hf z).symm
    rw [this]
  rw [← hf a]
  exact congrArg Sum.inl (Equiv.congr_fun e a)

theorem comb_mul {W : Type} {q : W → Fin D → ℝ} {σ τ : Equiv.Perm W} (h : IsCombIso q q σ) (h' : IsCombIso q q τ) : IsCombIso q q (σ * τ) := comb_trans h' h

theorem range_pl : Set.range (Sum.inl : V → Wn R) = pl R Set.univ := by ext (a | a) <;> simp [pl]

/-- one of σ, s σ keeps the first copy -/
theorem keep [Finite V] (B : Bs p m R) (ns : NoSym p) {σ : Equiv.Perm (Wn R)} (h : IsCombIso (we p m R) (we p m R) σ) :
    σ '' Set.range (Sum.inl : V → Wn R) = Set.range (Sum.inl : V → Wn R) ∨ (sw R * σ) '' Set.range (Sum.inl : V → Wn R) = Set.range (Sum.inl : V → Wn R) := by
  obtain ⟨P, hP⟩ : ∃ P, P = Set.range (Sum.inl : V → Wn R) := ⟨_, rfl⟩
  have sm : ∀ τ : Equiv.Perm (Wn R), τ '' P ⊆ P → τ '' P = P := fun τ h => Set.eq_of_subset_of_ncard_le h (by rw [Set.ncard_image_of_injective _ τ.injective]) (Set.toFinite _)
  obtain ⟨Z, -, e⟩ := (faces_we B _).1 ((h _).1 (face_we B).2.1)
  rw [← hP] at e ⊢
  rcases e with e | e | e
  · by_cases q : ∃ b ∈ Z, b ∉ R
    · exfalso
      obtain ⟨b, bZ, bR⟩ := q
      let τ : Equiv.Perm (Wn R) := σ⁻¹ * (sw R * σ)
      have hi : IsCombIso (we p m R) (we p m R) σ⁻¹ := comb_symm h
      have t1 : τ '' P = P := by
        show (σ⁻¹ * (sw R * σ) : Equiv.Perm (Wn R)) '' P = P
        rw [Equiv.Perm.coe_mul, Set.image_comp, Equiv.Perm.coe_mul, Set.image_comp, e, sw_bo, ← e, ← Set.image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel]; simp
      obtain ⟨c', hc, hcb⟩ : (.inl b : Wn R) ∈ σ '' P := e ▸ bZ
      rw [hP] at hc t1
      obtain ⟨c, rfl⟩ := hc
      have t2 := fix_first B ns (comb_mul hi (comb_mul (sw_comb B) h)) t1 c
      have t3 : σ⁻¹ (sw R (σ (.inl c))) = .inl c := t2
      rw [hcb, Equiv.Perm.inv_eq_iff_eq, hcb] at t3
      rw [show sw R (.inl b) = .inr ⟨b, bR⟩ from swf_off bR] at t3
      cases t3
    · left
      refine sm σ ?_
      rw [e, hP, range_pl]
      rintro (a | a) ha
      · exact pl_l.2 trivial
      · exact (q ⟨a.1, ha, a.2⟩).elim
  · left
    refine sm σ ?_
    rw [e, hP, range_pl]
    rintro (a | a) ha
    · exact pl_l.2 trivial
    · exact ha.elim
  · right
    refine sm _ ?_
    rw [Equiv.Perm.coe_mul, Set.image_comp, e, sw_mi, hP, range_pl]
    rintro (a | a) ha
    · exact pl_l.2 trivial
    · exact ha.elim

/-- EXACTLY TWO AUTOMORPHISMS -/
theorem two_aut [Finite V] (B : Bs p m R) (ns : NoSym p) (σ : Equiv.Perm (Wn R)) (h : IsCombIso (we p m R) (we p m R) σ) : σ = 1 ∨ σ = sw R := by
  have one : ∀ τ : Equiv.Perm (Wn R), IsCombIso (we p m R) (we p m R) τ → τ '' Set.range (Sum.inl : V → Wn R) = Set.range (Sum.inl : V → Wn R) → τ = 1 := fun τ ht hP => by
    have f1 := fix_first B ns ht hP
    have hs := comb_mul (sw_comb B) (comb_mul ht (sw_comb B))
    have off : ∀ a : {a : V // a ∉ R}, τ (.inr a) = .inr a := by
      rcases keep B ns hs with k | k
      · intro a
        have := fix_first B ns hs k a.1
        have e : sw R (τ (sw R (.inl a.1))) = .inl a.1 := this
        have e' := congrArg (sw R) e
        rw [sw_sw] at e'
        rwa [show sw R (.inl a.1) = .inr a from swf_off a.2] at e'
      · exfalso
        obtain ⟨b, -, hb, -, -⟩ := B.two
        have k' := fun v => (Set.ext_iff.1 k v).1
        have m1 := k' _ (Set.mem_image_of_mem _ (Set.mem_range_self b))
        have e : (sw R * (sw R * (τ * sw R))) (.inl b) = τ (.inr ⟨b, hb⟩) := by
          show sw R (sw R (τ (sw R (.inl b)))) = _
          rw [sw_sw, show sw R (.inl b) = .inr ⟨b, hb⟩ from swf_off hb]
        rw [e] at m1
        obtain ⟨c, hc⟩ := m1
        rw [← f1 c] at hc
        cases τ.injective hc
    refine Equiv.ext fun v => ?_
    rcases v with a | a
    · exact f1 a
    · exact off a
  rcases keep B ns h with k | k
  · exact Or.inl (one σ h k)
  · right
    have := one _ (comb_mul (sw_comb B) h) k
    refine Equiv.ext fun v => ?_
    have e : sw R (σ v) = v := Equiv.congr_fun this v
    rw [← sw_sw (σ v), e]

/-! ## 3. The mirror -/

theorem mirror_ex (D : ℕ) : ∃ r : NamelessShapes.Challenge.O (D + 1), NamelessShapes.Challenge.IsReflection r ∧ ∀ (x : Fin D → ℝ) (t : ℝ), r (NamelessShapes.Challenge.point (Fin.snoc (α := fun _ => ℝ) x t)) = NamelessShapes.Challenge.point (Fin.snoc (α := fun _ => ℝ) x (-t)) := by
  have u0 : (EuclideanSpace.single (Fin.last D) (1 : ℝ) : EuclideanSpace ℝ (Fin (D + 1))) ≠ 0 := fun h => by
    have := congrArg norm h; simp at this
  refine ⟨_, ⟨_, u0, rfl⟩, fun x t => ?_⟩
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [EuclideanSpace.inner_single_left]; ring
  · simp [EuclideanSpace.inner_single_left, Fin.castSucc_ne_last]

theorem sw_mirror (B : Bs p m R) (a : Wn R) : ∃ (x : Fin D → ℝ) (t : ℝ), we p m R a = Fin.snoc (α := fun _ => ℝ) x t ∧ we p m R (sw R a) = Fin.snoc (α := fun _ => ℝ) x (-t) := by
  rcases a with a | a
  · refine ⟨_, _, rfl, ?_⟩
    by_cases h : a ∈ R
    · rw [show sw R (.inl a) = .inl a from swf_in h]
      show Fin.snoc (α := fun _ => ℝ) (p a) (m (1, p a)) = _
      rw [(B.z a).2 h, neg_zero]
    · rw [show sw R (.inl a) = .inr ⟨a, h⟩ from swf_off h]; rfl
  · refine ⟨_, _, rfl, ?_⟩
    rw [neg_neg]; rfl
end

/-! ## 4. Families -/

/-- a family of polytopes with one marked facet R, whose wedges have one centre in each realization -/
structure Wf {Y V : Type} {D : ℕ} (p : Y → V → Fin D → ℝ) (m : Y → E D →ₗ[ℝ] ℝ) (R : Set V) : Prop where
  bs : ∀ y, Bs (p y) (m y) R
  comb : ∀ y y', IsCombIso (p y) (p y') (Equiv.refl V)
  rig : ∀ y (w : V → Fin D → ℝ), IsPolytope w → IsCombIso (p y) w (Equiv.refl V) → ∃ y', IsProjIso (p y') w (Equiv.refl V)
  inj : ∀ y y', IsProjIso (p y) (p y') (Equiv.refl V) → y = y'
  nosym : ∀ y, NoSym (p y)
  cen : ∀ y (w : Wn R → Fin (D + 1) → ℝ), IsPolytope w → IsCombIso (we (p y) (m y) R) w (Equiv.refl _) → FaceAs (p y) w (Sum.inl : V → Wn R) →
    ∃ h : E (D + 1), ∀ a : {a : V // a ∉ R}, ∃ x x' : ℝ, ((1, w (.inr a)) : E (D + 1)) = x • (1, w (.inl a.1)) + x' • h

section
variable {Y V : Type} {D : ℕ} {p : Y → V → Fin D → ℝ} {m : Y → E D →ₗ[ℝ] ℝ} {R : Set V} [Finite V] (H : Wf p m R)
include H

omit [Finite V] in
theorem Wf.comb_q (y y' : Y) : IsCombIso (we (p y) (m y) R) (we (p y') (m y') R) (Equiv.refl _) := comb_we (H.bs y) (H.bs y') (H.comb y y')

/-- a first copy of a realization is a member of the family -/
theorem Wf.base (y : Y) {w : Wn R → Fin (D + 1) → ℝ} (hw : IsPolytope w) (com : IsCombIso (we (p y) (m y) R) w (Equiv.refl _)) : ∃ y', FaceAs (p y') w (Sum.inl : V → Wn R) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {a : V // a ∉ R}
  let w0 : Real (we (p y) (m y) R) := ⟨w, hw, com⟩
  obtain ⟨g, hg⟩ := cl_surj (restrMap (H.bs y).poly (face_we (H.bs y)) (cl w0))
  have r : FaceAs g.1 w (Sum.inl : V → Wn R) := (restr_iff w0).1 ((restrMap_spec (H.bs y).poly (face_we (H.bs y)) (cl w0) g).1 hg.symm)
  obtain ⟨y', h'⟩ := H.rig y g.1 g.2.1 g.2.2
  exact ⟨y', r.source h'⟩

/-- EVERY REALIZATION OF THE WEDGE IS A WEDGE OF THE FAMILY -/
theorem Wf.rig_q (y : Y) (w : Wn R → Fin (D + 1) → ℝ) (hw : IsPolytope w) (com : IsCombIso (we (p y) (m y) R) w (Equiv.refl _)) : ∃ y', IsProjIso (we (p y') (m y') R) w (Equiv.refl _) := by
  obtain ⟨y', r⟩ := H.base y hw com
  have com' := comb_trans (H.comb_q y' y) com
  obtain ⟨h, hh⟩ := H.cen y' w hw com' r
  exact ⟨y', we_iso (H.bs y') hw com' r h hh⟩

omit [Finite V] in
theorem Wf.inj_q (y y' : Y) (h : IsProjIso (we (p y) (m y) R) (we (p y') (m y') R) (Equiv.refl _)) : y = y' :=
  H.inj y y' (((face_we (H.bs y)).move h).unique (face_we (H.bs y')) (H.bs y).poly (H.bs y').poly)

end

/-- The words of the theorem: there are a `d`-polytope `v'` with more than `N` vertices, a permutation `s ≠ 1` such that `1` and `s` are all automorphisms, a reflection `r` in `O(d)`, a homeomorphism `Θ` from the shape space with names onto `Y`,
and realizations `W y` in the class `Θ⁻¹(y)`, continuous in `y`, such that `r` takes the vertex `a` of `W y` to the vertex `s a` of `W y`. -/
def FixingMirror (d : ℕ) (Y : Type) [TopologicalSpace Y] (N : ℕ) : Prop :=
  ∃ (V' : Type) (_ : Fintype V') (v' : V' → Fin d → ℝ) (s : Equiv.Perm V') (r : NamelessShapes.Challenge.O d) (Θ : NamelessShapes.Challenge.ShapeSpace v' ≃ₜ Y) (W : Y → NamelessShapes.Challenge.Realization v'),
    N < Fintype.card V' ∧ NamelessShapes.Challenge.IsPolytope v' ∧ s ≠ 1 ∧ (∀ σ : Equiv.Perm V', NamelessShapes.Challenge.IsCombIso v' v' σ ↔ σ = 1 ∨ σ = s) ∧
    NamelessShapes.Challenge.IsReflection r ∧ Continuous W ∧ (∀ y, NamelessShapes.Challenge.cls (W y) = Θ.symm y) ∧
    ∀ y a, r (NamelessShapes.Challenge.point ((W y).1 a)) = NamelessShapes.Challenge.point ((W y).1 (s a))

/-- THE WEDGES OF THE FAMILY: space of classes S, exactly two automorphisms, a mirror that fixes every class -/
theorem wedge_mir {Y V : Type} [TopologicalSpace Y] [Fintype V] {D : ℕ} {p : Y → V → Fin D → ℝ} {m : Y → E D →ₗ[ℝ] ℝ} {R : Set V} (H : Wf p m R) (y0 : Y) (cp : ∀ a, Continuous fun y => p y a) (cm : ∀ a, Continuous fun y => m y (1, p y a))
    (Θ : Cls (p y0) ≃ₜ Y) (hΘ : ∀ (w : Real (p y0)) (y : Y), Θ (cl w) = y ↔ IsProjIso (p y) w.1 (Equiv.refl V)) {N : ℕ} (hN : N < Fintype.card V) : FixingMirror (D + 1) Y N := by
  classical
  let q : Y → Wn R → Fin (D + 1) → ℝ := fun y => we (p y) (m y) R
  let rm := restrMap (H.bs y0).poly (face_we (H.bs y0))
  have crm : Continuous rm := restrMap_cont (poly_we (H.bs y0)) (H.bs y0).poly (face_we (H.bs y0))
  let W : Y → Real (q y0) := fun y => ⟨q y, poly_we (H.bs y), H.comb_q y0 y⟩
  have cW : Continuous W := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    rcases v with a | a
    · refine continuous_pi fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · show Continuous fun y => (Fin.snoc (α := fun _ => ℝ) (p y a) (m y (1, p y a)) : Fin (D + 1) → ℝ) (Fin.last D)
        simpa using cm a
      · show Continuous fun y => (Fin.snoc (α := fun _ => ℝ) (p y a) (m y (1, p y a)) : Fin (D + 1) → ℝ) j.castSucc
        simpa [Function.comp_def] using (continuous_apply j).comp (cp a)
    · refine continuous_pi fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · show Continuous fun y => (Fin.snoc (α := fun _ => ℝ) (p y a.1) (-(m y (1, p y a.1))) : Fin (D + 1) → ℝ) (Fin.last D)
        simpa using (cm a.1).neg
      · show Continuous fun y => (Fin.snoc (α := fun _ => ℝ) (p y a.1) (-(m y (1, p y a.1))) : Fin (D + 1) → ℝ) j.castSucc
        simpa [Function.comp_def] using (continuous_apply j).comp (cp a.1)
  have key : ∀ (w : Real (q y0)) (y : Y), IsProjIso (q y) w.1 (Equiv.refl _) → Θ (rm (cl w)) = y := fun w y h => by
    have f : FaceAs (p y) w.1 (Sum.inl : V → Wn R) := (face_we (H.bs y)).move h
    have e : rm (cl w) = cl (⟨p y, (H.bs y).poly, H.comb y0 y⟩ : Real (p y0)) := (restrMap_spec _ _ _ _).2 ((restr_iff w).2 f)
    rw [e]; exact (hΘ _ _).2 (proj_refl _)
  let T : Cls (q y0) ≃ₜ Y :=
    { toFun := fun c => Θ (rm c)
      invFun := fun y => cl (W y)
      left_inv := fun c => by
        obtain ⟨w, rfl⟩ := cl_surj c
        obtain ⟨y, hy⟩ := H.rig_q y0 w.1 w.2.1 w.2.2
        show cl (W (Θ (rm (cl w)))) = cl w
        rw [key w y hy]; exact cl_eq.2 hy
      right_inv := fun y => key (W y) y (proj_refl _)
      continuous_toFun := Θ.continuous.comp crm
      continuous_invFun := continuous_quotient_mk'.comp cW }
  obtain ⟨r, r1, r2⟩ := mirror_ex D
  refine ⟨Wn R, inferInstance, q y0, sw R, r, T, W, ?_, poly_we (H.bs y0), ?_, fun σ => ⟨two_aut (H.bs y0) (H.nosym y0) σ, ?_⟩, r1, cW, fun _ => rfl, fun y a => ?_⟩
  · rw [Fintype.card_sum]; omega
  · intro e
    obtain ⟨b, -, hb, -, -⟩ := (H.bs y0).two
    have := Equiv.congr_fun e (.inl b)
    rw [show sw R (.inl b) = .inr ⟨b, hb⟩ from swf_off hb] at this
    cases this
  · rintro (rfl | rfl)
    · exact comb_refl _
    · exact sw_comb (H.bs y0)
  · obtain ⟨x, t, e1, e2⟩ := sw_mirror (H.bs y) a
    show r (NamelessShapes.Challenge.point (we (p y) (m y) R a)) = NamelessShapes.Challenge.point (we (p y) (m y) R (sw R a))
    rw [e1, e2, r2]


/-! ## 1. Irreducible polytopes -/

def Irr {V : Type} {D : ℕ} (F : V → Fin D → ℝ) : Prop :=
  ∀ (M : ℕ) (φ φ' : E D →ₗ[ℝ] E M), Function.Injective φ → (∀ i, ∃ k : ℝ, φ' (1, F i) = k • φ (1, F i)) → ∃ c : ℝ, φ' = c • φ

theorem two_ind {D : ℕ} {x y : Fin D → ℝ} (h : x ≠ y) {s t : ℝ} (e : s • ((1, x) : E D) = t • (1, y)) : s = 0 ∧ t = 0 := by
  have e1 : s * 1 = t * 1 := congrArg Prod.fst e
  have e2 : s • x = t • y := congrArg Prod.snd e
  rw [mul_one, mul_one] at e1
  subst e1
  rw [← sub_eq_zero, ← smul_sub] at e2
  have := (smul_eq_zero.1 e2).resolve_right (sub_ne_zero.2 h)
  exact ⟨this, this⟩

/-- the wedge over an irreducible polytope is irreducible -/
theorem irr_we {V : Type} {D : ℕ} {p : V → Fin D → ℝ} {m : E D →ₗ[ℝ] ℝ} {R : Set V} [Finite V] (B : Bs p m R) (hp : Irr p) : Irr (we p m R) := fun M φ φ' hφ hk => by
  let u : E D →ₗ[ℝ] E (D + 1) := up D + m.smulRight (apx D (-1))
  have uv : ∀ z, u z = up D z + m z • apx D (-1) := fun z => rfl
  have ui : Function.Injective u := Function.LeftInverse.injective (g := dn D (-1)) fun z => by rw [uv, map_add, map_smul, dn_up, dn_apx, smul_zero, add_zero]
  obtain ⟨c, hc⟩ := hp M (φ ∘ₗ u) (φ' ∘ₗ u) (hφ.comp ui) fun i => by
    obtain ⟨k, h⟩ := hk (.inl i)
    refine ⟨k, ?_⟩
    rw [vec_inl] at h; exact h
  refine ⟨c, ?_⟩
  have d1 : ∀ z, φ' (u z) = c • φ (u z) := fun z => LinearMap.congr_fun hc z
  -- the apex
  have key : ∀ a : {a : V // a ∉ R}, ∃ k : ℝ, k • φ (1, we p m R (.inr a)) = φ' (apx D (-1)) - c • φ (apx D (-1)) := fun a => by
    obtain ⟨k, h⟩ := hk (.inr a)
    have mp := B.pos a.2
    have e : ((1, we p m R (.inr a)) : E (D + 1)) = u (1, p a.1) - (2 * m (1, p a.1)) • apx D (-1) := by
      rw [vec_inr, uv, two_mul, add_smul]; abel
    refine ⟨(c - k) / (2 * m (1, p a.1)), ?_⟩
    have h2 : (2 * m (1, p a.1)) • (φ' (apx D (-1)) - c • φ (apx D (-1))) = (c - k) • φ (1, we p m R (.inr a)) := by
      have h3 : φ' (1, we p m R (.inr a)) = c • φ (u (1, p a.1)) - (2 * m (1, p a.1)) • φ' (apx D (-1)) := by rw [e, map_sub, map_smul, d1]
      have h4 : φ (1, we p m R (.inr a)) = φ (u (1, p a.1)) - (2 * m (1, p a.1)) • φ (apx D (-1)) := by rw [e, map_sub, map_smul]
      rw [sub_smul, ← h, h3, h4, smul_sub, smul_sub, smul_comm c]
      abel
    rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  obtain ⟨a, b, ha, hb, ab⟩ := B.two
  obtain ⟨k, h1⟩ := key ⟨a, ha⟩
  obtain ⟨l, h2⟩ := key ⟨b, hb⟩
  have pab : we p m R (.inr ⟨a, ha⟩) ≠ we p m R (.inr ⟨b, hb⟩) := fun h => by
    have := (poly_we B).2.injective h
    exact ab (congrArg Subtype.val (Sum.inr_injective this))
  have z : φ' (apx D (-1)) = c • φ (apx D (-1)) := by
    have := (two_ind pab (hφ (by rw [map_smul, map_smul, h1, h2]))).1
    rw [this, zero_smul] at h1
    exact (sub_eq_zero.1 h1.symm)
  refine LinearMap.ext fun x => ?_
  have e : x = u (dn D (-1) x) + (lastc D x - m (dn D (-1) x)) • apx D (-1) := by
    rw [uv, sub_smul, add_assoc, add_sub_cancel]; exact dec (-1) x
  rw [e, map_add, map_smul, d1, z, LinearMap.smul_apply, map_add, map_smul, smul_add, smul_comm c]

/-! ## 2. Lemma W -/

/-- a form that is 0 on a facet is a multiple of the form of the facet -/
theorem uq_facet {I V : Type} {D : ℕ} {F : I → Fin D → ℝ} {w : V → Fin (D + 1) → ℝ} {e : I → V} (hF : IsPolytope F) (h : FaceAs F w e) {m : E (D + 1) →ₗ[ℝ] ℝ} (mz : ∀ a, m (1, w a) = 0 ↔ a ∈ Set.range e) (g : E (D + 1) →ₗ[ℝ] ℝ)
    (hg : ∀ a ∈ Set.range e, g (1, w a) = 0) (off : ∃ v, v ∉ Set.range e) : ∃ κ : ℝ, g = κ • m := by
  obtain ⟨-, -, φ, c, φi, hc⟩ := h
  obtain ⟨v, hv⟩ := off
  have mv : m (1, w v) ≠ 0 := fun h => hv ((mz v).1 h)
  have on : ∀ f : E (D + 1) →ₗ[ℝ] ℝ, (∀ a ∈ Set.range e, f (1, w a) = 0) → f ∘ₗ φ = 0 := fun f hf => zero_form hF fun i => by
    show f (φ (1, F i)) = 0
    rw [(hc i).2, map_smul, hf _ ⟨i, rfl⟩, smul_zero]
  have m0 := on m fun a ha => (mz a).2 ha
  have g0 := on g hg
  have rk1 : finrank ℝ (LinearMap.range φ) = D + 1 := by rw [LinearMap.finrank_range_of_inj φi, PT4Fin.finrank_Eh]
  have hle : LinearMap.range φ ≤ LinearMap.ker m := by rintro _ ⟨z, rfl⟩; exact LinearMap.congr_fun m0 z
  have rk2 : finrank ℝ (LinearMap.ker m) = D + 1 := by
    have a1 := LinearMap.finrank_range_add_finrank_ker m
    rw [PT4Fin.finrank_Eh] at a1
    have a2 : finrank ℝ (LinearMap.range m) ≤ 1 := by simpa using Submodule.finrank_le (LinearMap.range m)
    have a3 : 0 < finrank ℝ (LinearMap.range m) := Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, ⟨(1, w v), rfl⟩⟩, fun h => mv (congrArg Subtype.val h)⟩
    omega
  have eq := Submodule.eq_of_le_of_finrank_eq hle (rk1.trans rk2.symm)
  refine ⟨g (1, w v) / m (1, w v), LinearMap.ext fun z => ?_⟩
  have hz : m (z - (m z / m (1, w v)) • (1, w v)) = 0 := by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ mv, sub_self]
  have : z - (m z / m (1, w v)) • (1, w v) ∈ LinearMap.range φ := eq ▸ hz
  obtain ⟨x, hx⟩ := this
  have h2 : g (φ x) = 0 := LinearMap.congr_fun g0 x
  rw [hx, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
  rw [h2, LinearMap.smul_apply, smul_eq_mul]; ring

/-- LEMMA W: the wedges over the polytopes Q y at the facet F y -/
theorem wf_facet {Y I V : Type} {D : ℕ} [Finite V] {F : Y → I → Fin D → ℝ} {Q : Y → V → Fin (D + 1) → ℝ} {e : I → V} {m : Y → E (D + 1) →ₗ[ℝ] ℝ} (hF : ∀ y, IsPolytope (F y)) (irr : ∀ y, Irr (F y)) (det : ∀ y y', IsProjIso (F y) (F y') (Equiv.refl I) → y = y')
    (poly : ∀ y, IsPolytope (Q y)) (comb : ∀ y y', IsCombIso (Q y) (Q y') (Equiv.refl V)) (rig : ∀ y (w : V → Fin (D + 1) → ℝ), IsPolytope w → IsCombIso (Q y) w (Equiv.refl V) → ∃ y', IsProjIso (Q y') w (Equiv.refl V))
    (ns : ∀ y, NoSym (Q y)) (f : ∀ y, FaceAs (F y) (Q y) e) (nn : ∀ y a, 0 ≤ m y (1, Q y a) ∧ (m y (1, Q y a) = 0 ↔ a ∈ Set.range e)) (two : ∃ a b, a ∉ Set.range e ∧ b ∉ Set.range e ∧ a ≠ b) : Wf Q m (Set.range e) := by
  have bs : ∀ y, Bs (Q y) (m y) (Set.range e) := fun y => ⟨poly y, fun a => (nn y a).1, fun a => (nn y a).2, fun g hg => uq_facet (hF y) (f y) (fun a => (nn y a).2) g hg (by obtain ⟨a, -, h, -⟩ := two; exact ⟨a, h⟩), two⟩
  refine ⟨bs, comb, rig, fun y y' h => det y y' (((f y).move h).unique (f y') (hF y) (hF y')), ns, fun y w hw com r => ?_⟩
  have := Fintype.ofFinite V
  have := Fintype.ofFinite {a : V // a ∉ Set.range e}
  -- the second copy
  have hw' : IsPolytope (w ∘ sw (Set.range e)) := by
    refine ⟨?_, hw.2.comp_embedding (sw (Set.range e)).toEmbedding⟩
    rw [Set.range_comp, (sw (Set.range e)).surjective.range_eq, Set.image_univ]; exact hw.1
  have com' : IsCombIso (we (Q y) (m y) (Set.range e)) (w ∘ sw (Set.range e)) (Equiv.refl _) := fun Z => by
    rw [sw_comb (bs y) Z]
    rw [comb_faces com, show (Equiv.refl _) '' Z = Z by simp, face_iff, face_iff]
    refine exists_congr fun g => and_congr ⟨fun h v => h _, fun h v => by have := h (sw _ v); rwa [Function.comp, sw_sw] at this⟩ ?_
    rw [Set.ext_iff, Set.ext_iff]
    exact ⟨fun h v => by have := h (sw _ v); rw [sw_mem, sw_sw] at this; exact this, fun h v => by have := h (sw _ v); rw [← sw_mem] at this; simpa only [Set.mem_ofPred_eq, Function.comp, sw_sw] using this⟩
  obtain ⟨y', r'⟩ : ∃ y', FaceAs (Q y') (w ∘ sw (Set.range e)) (Sum.inl : V → Wn (Set.range e)) := by
    let w0 : Real (we (Q y) (m y) (Set.range e)) := ⟨_, hw', com'⟩
    obtain ⟨g, hg⟩ := cl_surj (restrMap (poly y) (face_we (bs y)) (cl w0))
    have r : FaceAs g.1 (w ∘ sw (Set.range e)) (Sum.inl : V → Wn (Set.range e)) := (restr_iff w0).1 ((restrMap_spec (poly y) (face_we (bs y)) (cl w0) g).1 hg.symm)
    obtain ⟨y', h'⟩ := rig y g.1 g.2.1 g.2.2
    exact ⟨y', r.source h'⟩
  -- the common facet
  have on : ∀ i, sw (Set.range e) (.inl (e i)) = .inl (e i) := fun i => swf_in ⟨i, rfl⟩
  obtain rfl : y = y' := by
    refine det y y' ?_
    obtain ⟨-, -, ψ, k, ψi, hk⟩ := PT4.Fd.FaceAs.trans (f y) r
    obtain ⟨-, -, ψ', k', ψi', hk'⟩ := PT4.Fd.FaceAs.trans (f y') r'
    have h0 : IsFace w (Set.range fun i => (.inl (e i) : Wn (Set.range e))) := (PT4.Fd.FaceAs.trans (f y) r).2.1
    have a1 : FaceAs (F y) w fun i => (.inl (e i) : Wn (Set.range e)) := ⟨(PT4.Fd.FaceAs.trans (f y) r).1, h0, ψ, k, ψi, hk⟩
    have a2 : FaceAs (F y') w fun i => (.inl (e i) : Wn (Set.range e)) := ⟨(PT4.Fd.FaceAs.trans (f y) r).1, h0, ψ', k', ψi', fun i => ⟨(hk' i).1, by rw [(hk' i).2, Function.comp, on]⟩⟩
    exact a1.unique a2 (hF y) (hF y')
  obtain ⟨-, -, φ, k, φi, hk⟩ := r
  obtain ⟨-, -, φ', k', φi', hk'⟩ := r'
  obtain ⟨-, -, χ, s, χi, hs⟩ := f y
  obtain ⟨c, hc⟩ := irr y (D + 1 + 1) (φ ∘ₗ χ) (φ' ∘ₗ χ) (φi.comp χi) fun i => by
    refine ⟨k' (e i) / k (e i), ?_⟩
    show φ' (χ _) = _ • φ (χ _)
    rw [(hs i).2, map_smul, map_smul, (hk _).2, (hk' _).2, Function.comp, on, smul_comm _ (s i), smul_smul (k' (e i) / k (e i)), div_mul_cancel₀ _ (hk _).1.ne']
  have dz : ∀ a ∈ Set.range e, (φ' - c • φ) (1, Q y a) = 0 := by
    rintro _ ⟨i, rfl⟩
    have h1 := LinearMap.congr_fun hc (1, F y i)
    have h2 : φ' (χ (1, F y i)) = c • φ (χ (1, F y i)) := h1
    rw [(hs i).2, map_smul, map_smul, smul_comm c] at h2
    have h3 := smul_right_injective _ (hs i).1.ne' h2
    show φ' _ - c • φ _ = 0
    exact sub_eq_zero.2 h3
  obtain ⟨b, -, hb, -, -⟩ := two
  have mb := (bs y).pos hb
  have dm : ∀ z, (φ' - c • φ) z = m y z • ((m y (1, Q y b))⁻¹ • (φ' - c • φ) (1, Q y b)) := fun z => by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro g
    obtain ⟨κ, hκ⟩ := (bs y).uq (g ∘ₗ (φ' - c • φ)) fun a ha => by show g _ = 0; rw [dz a ha, map_zero]
    have h1 : ∀ x, g ((φ' - c • φ) x) = κ * m y x := fun x => LinearMap.congr_fun hκ x
    rw [map_sub, map_smul, map_smul, h1, h1, smul_eq_mul, smul_eq_mul]
    field_simp; ring
  refine ⟨(m y (1, Q y b))⁻¹ • (φ' - c • φ) (1, Q y b), fun a => ⟨c * k a.1 / k' a.1, m y (1, Q y a.1) / k' a.1, ?_⟩⟩
  have h1 := dm (1, Q y a.1)
  have h2 : (φ' - c • φ) (1, Q y a.1) = φ' (1, Q y a.1) - c • φ (1, Q y a.1) := rfl
  have kp := (hk' a.1).1.ne'
  rw [h2, (hk _).2, (hk' _).2, Function.comp, show sw (Set.range e) (.inl a.1) = .inr a from swf_off a.2, sub_eq_iff_eq_add, smul_smul] at h1
  have h3 := congrArg (fun z => (k' a.1)⁻¹ • z) h1
  simp only [smul_add, smul_smul, inv_mul_cancel₀ kp, one_smul] at h3
  rw [h3]
  module


end NamelessShapes.MirrorWedge

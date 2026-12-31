/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.NullHomotopy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

`HCls G`: G is a class of functions on [0,1] x S that is closed under +, x, inverse, square root (`FunCls`), has the function t, and is closed under t -> 1 - t and under t = 0. `bc G`: the functions of S that are in G.

Homotopies in a class of functions, and the retraction to so(3) in the class.

Each homotopy there is a formula in the entries: products and inverses of matrices (det, adjugate), t -> 1 - t, t = 0, and the retraction `rh` = Gram-Schmidt of two quaternion products (polynomials, one inverse, one square root of a positive number). So the entries stay in the class.

Notes on the statements. S is any type, no topology is used. The facts at one matrix are imported and not changed. No cited theorem.

=== STATEMENTS
* refl, move : Homotopies in a class of functions, and the retraction to so(3) in the class.
* Nl, Rel : as, with all entries of the homotopies in G.
-/

/-! # Two polygons joint all: class homotopy

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval

namespace PT4.Jk

open PT4.Jc (SO3 FunCls EntM)

open PT4.Jl (mem_congr cls_sum cls_neg cls_sub cls_det cls_adj cls_dot)

open PT4.Jo (M5 Ok ok_div ok_one qn nm nq cr nq_pos cr_ne gs fr3)

section

variable {X : Type} {F : Set (X → ℝ)}

def MF (F : Set (X → ℝ)) (U : X → M5) : Prop := ∀ i j, (fun x => U x i j) ∈ F

def VF {n : ℕ} (F : Set (X → ℝ)) (u : X → Fin n → ℝ) : Prop := ∀ i, (fun x => u x i) ∈ F

theorem c0 (hF : FunCls F) : (fun _ : X => (0 : ℝ)) ∈ F := hF.con 0 isAlgebraic_zero

theorem c1 (hF : FunCls F) : (fun _ : X => (1 : ℝ)) ∈ F := hF.con 1 isAlgebraic_one

theorem MF.mul (hF : FunCls F) {U U' : X → M5} (h : MF F U) (h' : MF F U') : MF F fun x => U x * U' x := fun i j =>
  mem_congr (cls_sum hF Finset.univ (fun k x => U x i k * U' x k j) fun k _ => hF.mul _ (h i k) _ (h' k j)) fun _ => (Matrix.mul_apply).symm

theorem MF.inv (hF : FunCls F) {U : X → M5} (h : MF F U) (h0 : ∀ x, (U x).det ≠ 0) : MF F fun x => (U x)⁻¹ := fun i j => by
  refine mem_congr (hF.mul _ (hF.inv _ (cls_det hF h) h0) _ (cls_adj hF h i j)) fun x => ?_
  beta_reduce; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

theorem vf3 {f g h : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) (hh : h ∈ F) : VF F fun x => ![f x, g x, h x] := fun i => by
  fin_cases i
  exacts [hf, hg, hh]

theorem vf4 {f g h k : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) (hh : h ∈ F) (hk : k ∈ F) : VF F fun x => ![f x, g x, h x, k x] := fun i => by
  fin_cases i
  exacts [hf, hg, hh, hk]

end

variable {S : Type}

/-- a class of functions on [0,1] x S -/
structure HCls (G : Set (I × S → ℝ)) : Prop where
  cls : FunCls G
  tm : (fun z : I × S => (z.1 : ℝ)) ∈ G
  sy : ∀ g ∈ G, (fun z : I × S => g (unitInterval.symm z.1, z.2)) ∈ G
  a0 : ∀ g ∈ G, (fun z : I × S => g (0, z.2)) ∈ G

/-- the functions of S in the class -/
def bc (G : Set (I × S → ℝ)) : Set (S → ℝ) := {f | (fun z : I × S => f z.2) ∈ G}

variable {G : Set (I × S → ℝ)}

theorem HCls.bc (h : HCls G) : FunCls (bc G) :=
  ⟨fun a ha => h.cls.con a ha, fun _ hf _ hg => h.cls.add _ hf _ hg, fun _ hf _ hg => h.cls.mul _ hf _ hg, fun _ hf h0 => h.cls.inv _ hf fun z => h0 z.2, fun _ hf h0 => h.cls.sqrt _ hf fun z => h0 z.2⟩

theorem HCls.a1 (h : HCls G) {g : I × S → ℝ} (hg : g ∈ G) : (fun z : I × S => g (1, z.2)) ∈ G := by
  have := h.a0 _ (h.sy _ hg)
  simpa only [unitInterval.symm_zero] using this

theorem HCls.mf0 (h : HCls G) {U : I × S → M5} (hU : MF G U) : MF G fun z => U (0, z.2) := fun i j => h.a0 _ (hU i j)

theorem HCls.mfs (h : HCls G) {U : I × S → M5} (hU : MF G U) : MF G fun z => U (unitInterval.symm z.1, z.2) := fun i j => h.sy _ (hU i j)

/-- joined to a constant diagonal matrix inside Ok, by a homotopy in the class -/
def Nl (G : Set (I × S → ℝ)) (C : S → M5) : Prop := ∃ (H : I × S → M5) (k : Fin 5 → ℝ), MF G H ∧ (∀ x, Ok (H x)) ∧ (∀ y, H (0, y) = C y) ∧ ∀ y, H (1, y) = diagonal k

theorem Nl.mul (hG : HCls G) {C C' : S → M5} (h : Nl G C) (h' : Nl G C') : Nl G fun y => C y * C' y := by
  obtain ⟨H, k, a, b, c, d⟩ := h
  obtain ⟨H', k', a', b', c', d'⟩ := h'
  exact ⟨fun x => H x * H' x, fun i => k i * k' i, a.mul hG.cls a', fun x => (b x).mul (b' x), fun y => by beta_reduce; rw [c, c'], fun y => by beta_reduce; rw [d, d', diagonal_mul_diagonal]⟩

/-- two frames that differ by a null-homotopic map -/
def Rel (G : Set (I × S → ℝ)) (U U' : S → M5) : Prop := ∃ C, Nl G C ∧ ∀ y, U' y = U y * C y

theorem Rel.trans (hG : HCls G) {U U' U'' : S → M5} (h : Rel G U U') (h' : Rel G U' U'') : Rel G U U'' := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨C', a', b'⟩ := h'
  exact ⟨_, a.mul hG a', fun y => by rw [b', b, Matrix.mul_assoc]⟩

theorem mf_one {X : Type} {F : Set (X → ℝ)} (hF : FunCls F) : MF F fun _ => 1 := fun i j => by
  by_cases h : i = j
  · subst h; exact mem_congr (c1 hF) fun _ => (one_apply_eq i).symm
  · exact mem_congr (c0 hF) fun _ => (one_apply_ne h).symm

theorem Rel.refl (hG : HCls G) (U : S → M5) : Rel G U U := ⟨fun _ => 1, ⟨fun _ => 1, fun _ => 1, mf_one hG.cls, fun _ => ok_one, fun _ => rfl, fun _ => diagonal_one.symm⟩, fun y => by rw [mul_one]⟩

/-- a homotopy of two frames that have the same last column at all times -/
theorem move (hG : HCls G) {U U' : I × S → M5} (hU : MF G U) (hU' : MF G U') (d : ∀ x, (U x).det ≠ 0) (d' : ∀ x, (U' x).det ≠ 0) (c : ∀ x i, U' x i 4 = U x i 4)
    (h : Rel G (fun y => U (0, y)) fun y => U' (0, y)) : Rel G (fun y => U (1, y)) fun y => U' (1, y) := by
  obtain ⟨C, ⟨H, k, a1, a2, a3, a4⟩, b⟩ := h
  let D : I × S → M5 := fun x => (U x)⁻¹ * U' x
  have cD : MF G D := (hU.inv hG.cls d).mul hG.cls hU'
  have oD : ∀ x, Ok (D x) := fun x => ok_div (d x) (d' x) (c x)
  have e : ∀ y, D (0, y) = C y := fun y => by
    show (U (0, y))⁻¹ * U' (0, y) = _
    have b' : U' (0, y) = U (0, y) * C y := b y
    rw [b', ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (d _)), one_mul]
  refine ⟨fun y => D (1, y), ⟨fun x => D (unitInterval.symm x.1, x.2) * (D (0, x.2))⁻¹ * H x, k, ?_, fun x => ((oD _).mul (oD _).inv).mul (a2 x), fun y => ?_, fun y => ?_⟩, fun y => ?_⟩
  · exact ((hG.mfs cD).mul hG.cls ((hG.mf0 cD).inv hG.cls fun x => (oD _).d)).mul hG.cls a1
  · simp only [unitInterval.symm_zero]
    rw [a3, ← e, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (oD _).d), mul_one]
  · simp only [unitInterval.symm_one]
    rw [a4, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (oD _).d), one_mul]
  · show U' (1, y) = U (1, y) * ((U (1, y))⁻¹ * U' (1, y))
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (d _)), one_mul]

end PT4.Jk

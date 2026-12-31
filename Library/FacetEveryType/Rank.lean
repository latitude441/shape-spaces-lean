/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Local
public import Library.FacetEveryType.LatConst

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

TOOLS FOR THE THIN FAMILY: ranks of lists with the same independent subsets (`rk_eq`), a form that is 0 on a list of rank <= 4 (`kill`), the further vector of a plane (`geo`: the vector W with three given numbers on the plane r = 0), `shift` (move it on the plane so that a pin has a given height), `two_forms` (a form that is 0 at all further vectors of r with one fixed height of a pin is a sum of r and the pin), `pin_tab` (the zeros of a pin do not depend on the shape), `x4_ne` (a form >= 0 on the window is a multiple of a point (p,r) of the product of the polygons).

Linear algebra in R^5; `pin_tab` is read from the fields of the window of one shape (`win4`); `x4_ne` is `norm_form` for the bare grid.

Notes on the statements. No cited theorem.

=== STATEMENTS
* geo, shift, two_forms : Linear algebra in R^5 for the window: the vector W on a given plane with three given numbers (`geo`), the shift of it on the plane that gives a pin a given height (`shift`), the forms that are 0 at all such vectors with one height fixed (`two_forms`), the zeros of a pin (`pin_tab`), and the points that belong to non-negative forms on the window (`x4_ne`).
-/

/-! # Facet every type: rank

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per Filter Topology

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C norm_form)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

/-! ## 1. Ranks -/
theorem rk_le {U : Type} [Finite U] {y y' : U → E5} (h : ∀ A : Set U, LinearIndependent ℝ (fun a : A => y a) → LinearIndependent ℝ (fun a : A => y' a)) (A : Set U) :
    finrank ℝ (Submodule.span ℝ (y '' A)) ≤ finrank ℝ (Submodule.span ℝ (y' '' A)) := by
  classical
  obtain ⟨B, hB, sB, iB⟩ := exists_linearIndepOn_extension (K := ℝ) (v := y) (s := (∅ : Set U)) (t := A) (linearIndepOn_empty ℝ y) (Set.empty_subset _)
  have : Fintype B := Fintype.ofFinite _
  have sp : y '' A ⊆ Submodule.span ℝ (y '' B) := iB.1
  have iB : LinearIndependent ℝ (fun a : B => y a) := iB.2
  have e : Submodule.span ℝ (y '' A) = Submodule.span ℝ (y '' B) := le_antisymm (Submodule.span_le.2 sp) (Submodule.span_mono (Set.image_mono hB))
  have r1 : Set.range (fun a : B => y a) = y '' B := by ext v; simp
  have r2 : Set.range (fun a : B => y' a) = y' '' B := by ext v; simp
  rw [e, ← r1, finrank_span_eq_card iB, ← finrank_span_eq_card (h B iB), r2]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono hB))

theorem rk_eq {U : Type} [Finite U] {y y' : U → E5} (h : ∀ A : Set U, LinearIndependent ℝ (fun a : A => y a) ↔ LinearIndependent ℝ (fun a : A => y' a)) (A : Set U) :
    finrank ℝ (Submodule.span ℝ (y '' A)) = finrank ℝ (Submodule.span ℝ (y' '' A)) := le_antisymm (rk_le (fun A => (h A).1) A) (rk_le (fun A => (h A).2) A)

theorem kill {U : Type} {y : U → E5} {A : Set U} (h : finrank ℝ (Submodule.span ℝ (y '' A)) ≤ 4) : ∃ z : E5, z ≠ 0 ∧ ∀ a ∈ A, z ⬝ᵥ y a = 0 := by
  have lt : Submodule.span ℝ (y '' A) < ⊤ := lt_top_iff_ne_top.2 fun e => by
    rw [e, finrank_top] at h; simp at h
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  refine ⟨dv f, fun e => f0 (LinearMap.ext fun x => by rw [← dv_dot, e]; simp), fun a ha => ?_⟩
  rw [dv_dot]; exact hf (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem vd_ne {z : E5} (hz : z ≠ 0) : vd z ≠ 0 := fun e => hz (by
  ext i; have := LinearMap.congr_fun e (Pi.single i 1); simpa [vd_apply] using this)

theorem rk_of_kill {U : Type} {y : U → E5} {A : Set U} {z : E5} (hz : z ≠ 0) (h : ∀ a ∈ A, z ⬝ᵥ y a = 0) : finrank ℝ (Submodule.span ℝ (y '' A)) ≤ 4 := by
  have le : Submodule.span ℝ (y '' A) ≤ LinearMap.ker (vd z) := Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
  have ne : LinearMap.ker (vd z) ≠ ⊤ := fun e => vd_ne hz (LinearMap.ker_eq_top.1 e)
  have := (Submodule.finrank_mono le).trans_lt (Submodule.finrank_lt ne)
  simp at this; omega

theorem rk_insert {U : Type} (y : U → E5) (A : Set U) (a : U) : finrank ℝ (Submodule.span ℝ (y '' (insert a A))) ≤ finrank ℝ (Submodule.span ℝ (y '' A)) + 1 := by
  rw [Set.image_insert_eq, Submodule.span_insert]
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ y a) (Submodule.span ℝ (y '' A))
  have h2 : finrank ℝ (ℝ ∙ y a) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({y a} : Set E5)
  omega

/-! ## 2. The further vector of a plane -/
def tauv : E5 := ![1, 0, 1, 0, 18]

theorem dot5 (r v : E5) : r ⬝ᵥ v = r 0 * v 0 + r 1 * v 1 + r 2 * v 2 + r 3 * v 3 + r 4 * v 4 := by
  simp only [dotProduct, Fin.sum_univ_five]

theorem dotW (r : E5) (g : Fin 4 → ℝ) : r ⬝ᵥ Wv4 g = r 0 * (-19 - g 1 + g 3) + r 1 * g 0 + r 2 * (1 + g 1) + r 3 * g 2 + r 4 := by
  rw [dot5]; simp [Wv4]

theorem tau_W (g : Fin 4 → ℝ) : tauv ⬝ᵥ Wv4 g = g 3 := by rw [dotW]; simp [tauv]; ring

noncomputable def geo (r : E5) (G : Fin 3 → ℝ) : Fin 4 → ℝ := ![G 0, G 1, G 2, -(r 0 * (-19 - G 1) + r 1 * G 0 + r 2 * (1 + G 1) + r 3 * G 2 + r 4) / r 0]

theorem geo_zero {r : E5} (h : r 0 ≠ 0) (G : Fin 3 → ℝ) : r ⬝ᵥ Wv4 (geo r G) = 0 := by
  rw [dotW]; simp only [geo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring

/-- the pin as a vector -/
def pnv (u z Z : ℝ) : E5 := ![1, u, u ^ 2, z, Z]

theorem pnv_T (u z Z : ℝ) (v : E5) : pnv u z Z ⬝ᵥ v = T (pt u) (z, Z) v := by
  rw [dot5]; simp only [pnv, T, pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- move G along the first axis to give the pin (u,z) the height t -/
noncomputable def shift (r : E5) (u z : ℝ) (G : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := ![G 0 + (t - gm4 (geo r G) u z) / (u - r 1 / r 0), G 1, G 2]

theorem shift_spec {r : E5} (h : r 0 ≠ 0) {u z : ℝ} (hu : u - r 1 / r 0 ≠ 0) (G : Fin 3 → ℝ) (t : ℝ) : gm4 (geo r (shift r u z G t)) u z = t := by
  have e : gm4 (geo r (shift r u z G t)) u z = gm4 (geo r G) u z + (t - gm4 (geo r G) u z) / (u - r 1 / r 0) * (u - r 1 / r 0) := by
    simp only [shift]
    generalize (t - gm4 (geo r G) u z) / (u - r 1 / r 0) = s
    simp only [gm4, geo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp; ring
  rw [e, div_mul_cancel₀ _ hu]; ring

theorem geo_cont {X : Type} [TopologicalSpace X] {x0 : X} {r : X → E5} {G : X → Fin 3 → ℝ} (hr : ContinuousAt r x0) (hG : ContinuousAt G x0) (h : r x0 0 ≠ 0) : ContinuousAt (fun x => geo (r x) (G x)) x0 := by
  have r' := fun i => (continuousAt_pi.1 hr) i
  have G' := fun i => (continuousAt_pi.1 hG) i
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact G' 0
  · exact G' 1
  · exact G' 2
  · show ContinuousAt (fun x => -(r x 0 * (-19 - G x 1) + r x 1 * G x 0 + r x 2 * (1 + G x 1) + r x 3 * G x 2 + r x 4) / r x 0) x0
    have a0 := r' 0; have a1 := r' 1; have a2 := r' 2; have a3 := r' 3; have a4 := r' 4
    have b0 := G' 0; have b1 := G' 1; have b2 := G' 2
    exact ContinuousAt.div (by fun_prop) a0 h

theorem gm4_at {X : Type} [TopologicalSpace X] {x0 : X} {g : X → Fin 4 → ℝ} (h : ContinuousAt g x0) (u z : ℝ) : ContinuousAt (fun x => gm4 (g x) u z) x0 := by
  have g' := fun i => (continuousAt_pi.1 h) i
  have a0 := g' 0; have a1 := g' 1; have a2 := g' 2; have a3 := g' 3
  unfold gm4; fun_prop

theorem shift_cont {X : Type} [TopologicalSpace X] {x0 : X} {r : X → E5} {t : X → ℝ} (hr : ContinuousAt r x0) (ht : ContinuousAt t x0) (h : r x0 0 ≠ 0) {u z : ℝ} (hu : u - r x0 1 / r x0 0 ≠ 0) (G : Fin 3 → ℝ) : ContinuousAt (fun x => shift (r x) u z G (t x)) x0 := by
  have r' := fun i => (continuousAt_pi.1 hr) i
  have a0 := r' 0; have a1 := r' 1
  have a3 := gm4_at (geo_cont hr (continuousAt_const (y := G)) h) u z
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · show ContinuousAt (fun x => G 0 + (t x - gm4 (geo (r x) G) u z) / (u - r x 1 / r x 0)) x0
    exact continuousAt_const.add ((ht.sub a3).div (continuousAt_const.sub (a1.div a0 h)) hu)
  · exact continuousAt_const
  · exact continuousAt_const

/-- a form that is 0 at the further vectors with one fixed height is a sum of the plane and the pin -/
theorem two_forms {r n : E5} (r0 : r 0 ≠ 0) {u z Z : ℝ} (hu : u - r 1 / r 0 ≠ 0) (G : Fin 3 → ℝ) (hp : pnv u z Z ⬝ᵥ Wv4 (geo r G) = 0) (hn : n ⬝ᵥ Wv4 (geo r G) = 0)
    (h1 : n ⬝ᵥ (Wv4 (geo r (G + ![-((u ^ 2 - r 2 / r 0) / (u - r 1 / r 0)), 1, 0])) - Wv4 (geo r G)) = 0) (h2 : n ⬝ᵥ (Wv4 (geo r (G + ![-((z - r 3 / r 0) / (u - r 1 / r 0)), 0, 1])) - Wv4 (geo r G)) = 0) :
    ∃ al be : ℝ, n = al • r + be • pnv u z Z := by
  obtain ⟨a, ha⟩ : ∃ a, a = r 1 / r 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = r 2 / r 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = r 3 / r 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ a, a = r 4 / r 0 := ⟨_, rfl⟩
  rw [← ha] at hu h1 h2
  rw [← hb] at h1
  rw [← hc] at h2
  have r1 : r 1 = a * r 0 := by rw [ha]; field_simp
  have r2 : r 2 = b * r 0 := by rw [hb]; field_simp
  have r3 : r 3 = c * r 0 := by rw [hc]; field_simp
  have r4 : r 4 = d * r 0 := by rw [hd]; field_simp
  obtain ⟨be, hbe⟩ : ∃ be, be = (n 1 - a * n 0) / (u - a) := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k, k = (u ^ 2 - b) / (u - a) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, k = (z - c) / (u - a) := ⟨_, rfl⟩
  have b1 : be * (u - a) = n 1 - a * n 0 := by rw [hbe]; exact div_mul_cancel₀ _ hu
  have c1 : k1 * (u - a) = u ^ 2 - b := by rw [hk1]; exact div_mul_cancel₀ _ hu
  have c2 : k2 * (u - a) = z - c := by rw [hk2]; exact div_mul_cancel₀ _ hu
  rw [← hk1] at h1
  rw [← hk2] at h2
  have g3 : ∀ G : Fin 3 → ℝ, geo r G 3 = -(-19 - G 1 + a * G 0 + b * (1 + G 1) + c * G 2 + d) := fun G => by
    show -(r 0 * (-19 - G 1) + r 1 * G 0 + r 2 * (1 + G 1) + r 3 * G 2 + r 4) / r 0 = _
    rw [r1, r2, r3, r4]; field_simp
  have e0 : ∀ G : Fin 3 → ℝ, geo r G 0 = G 0 := fun _ => rfl
  have e1 : ∀ G : Fin 3 → ℝ, geo r G 1 = G 1 := fun _ => rfl
  have e2 : ∀ G : Fin 3 → ℝ, geo r G 2 = G 2 := fun _ => rfl
  rw [dotProduct_sub, dotW, dotW] at h1 h2
  rw [dotW] at hp hn
  simp only [g3, e0, e1, e2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pnv] at h1 h2 hp hn
  have q1 : n 2 = n 0 * b + be * (u ^ 2 - b) := by linear_combination h1 + be * c1 - k1 * b1
  have q2 : n 3 = n 0 * c + be * (z - c) := by linear_combination h2 + be * c2 - k2 * b1
  have q0 : n 1 = n 0 * a + be * (u - a) := by linear_combination -b1
  have q4 : n 4 = n 0 * d + be * (Z - d) := by rw [q0, q1, q2] at hn; linear_combination hn - be * hp
  refine ⟨(n 0 - be) / r 0, be, ?_⟩
  have al : (n 0 - be) / r 0 * r 0 = n 0 - be := div_mul_cancel₀ _ r0
  generalize (n 0 - be) / r 0 = l at al
  ext i
  fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pnv]
  · show n 0 = l * r 0 + be * 1
    linear_combination -al
  · show n 1 = l * r 1 + be * u
    rw [q0, r1]; linear_combination -a * al
  · show n 2 = l * r 2 + be * u ^ 2
    rw [q1, r2]; linear_combination -b * al
  · show n 3 = l * r 3 + be * z
    rw [q2, r3]; linear_combination -c * al
  · show n 4 = l * r 4 + be * Z
    rw [q4, r4]; linear_combination -d * al

section

variable {O : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} {g : O → Fin 4 → ℝ}

def PTab (q : Fin m → Option O) (j : Fin m) : Nm m O → Prop
  | .inl t => t.val + 1 < 7 * m + 2 ∧ (t.val = 7 * j + 2 ∨ t.val = 7 * j + 3)
  | .inr (.inl _) => False
  | .inr (.inr (.inl k)) => k.1 = j
  | .inr (.inr (.inr o)) => q j = some o

end

end PT4.Pb

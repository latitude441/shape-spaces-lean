/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointOnlyIf.Triple
public import Library.TwoFacetsJoint.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Example 5: each pair of the three tetrahedra is realized over the 2-sphere.
Put E(x) = (e <u, x>, x, f <u, x>)/10 with constants e, f. Let g(v) = (l1 . g(v)) c + E(q_v) and g'(v) = (l2 . g'(v)) c' + E(G q_v), G = G(u) a matrix. On the planes l1 = 1, l2 = 1 the vertices are c + E(β_v q_v), β_v = 1/(l1 . g(v)), and c' + E(G β'_v q_v). With Φ(β) = the matrix with the columns β_j q_j - β_0 q_0 the frames are E Φ(β), E G Φ(β'), so M = Φ(β)^(-1) G Φ(β'). det Φ(β) = -4 (sum of the products of three of the β) is not 0 for β > 0. So M is joined to Φ(1)^(-1) K Φ(1) when G is joined to a constant K in GL_3: take β_t = (1 - t) + t β. The data, with h = <u, q_v>/10: (F_0, F_1): l1 = t, l2 = 4 - t, e = f = 0, G = 1.
(F_0, F_2): l1 = 1 - 2<u, x> + t, l2 = 4 - t, e = 2/5, f = 8/5, G = 1 + (2/3) u u^T, joined to 1 by 1 + (2t/3) u u^T, determinant 1 + 2t/3. (F_1, F_2): l1 = 1 - 2<u, x> + t, l2 = t, e = 2, f = 0, G = 1 - 2 u u^T, joined to -1 by -((a^2 - b^2) 1 + 2ab [u] + 2 b^2 u u^T), a = 1 - t, b = t: this is -(a^2 + b^2) times the rotation of the quaternion a + b u, determinant -(a^2 + b^2)^3.

Notes on the statements. `NullFrN`, `IsSys`, `RealizedF` unchanged; face lists Set.univ. No cited theorem.

=== STATEMENTS
* pair_null, null01, null02, null12, pair_sys, pair_real : Example 5: each pair of the three tetrahedra is realized over the 2-sphere.
* frm_em : The frame of the corner 0; 1, 2, 3
* example5 : **EXAMPLE 5** (the half "only if" of Theorem 2 is the only hypothesis): each member is a system, each pair is realized, the three together are not
-/

/-! # Facets joint only if: pairs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Js

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf unitInterval

/-- the columns β_j q_j - β_0 q_0 -/
def Ph (β : Fin 4 → ℝ) : M3 := fun i j => β j.succ * q4 j.succ i - β 0 * q4 0 i

theorem ph_det (β : Fin 4 → ℝ) : (Ph β).det = -4 * (β 1 * β 2 * β 3 + β 0 * β 2 * β 3 + β 0 * β 1 * β 3 + β 0 * β 1 * β 2) := by
  have e : Ph β = !![β 1 * 1 - β 0 * 1, β 2 * (-1) - β 0 * 1, β 3 * (-1) - β 0 * 1; β 1 * (-1) - β 0 * 1, β 2 * 1 - β 0 * 1, β 3 * (-1) - β 0 * 1; β 1 * (-1) - β 0 * 1, β 2 * (-1) - β 0 * 1, β 3 * 1 - β 0 * 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e, det_fin_three]; simp; ring

theorem ph_ne {β : Fin 4 → ℝ} (h : ∀ v, 0 < β v) : (Ph β).det ≠ 0 := by
  have := h 0; have := h 1; have := h 2; have := h 3
  rw [ph_det]; exact mul_ne_zero (by norm_num) (by positivity)

theorem ph_c {X : Type} [TopologicalSpace X] {β : X → Fin 4 → ℝ} (h : ∀ v, Continuous fun x => β x v) : Continuous fun x => Ph (β x) :=
  continuous_matrix fun i j => ((h _).mul continuous_const).sub ((h _).mul continuous_const)

noncomputable def Iv (A : M3) : M3 := A.det⁻¹ • A.adjugate

theorem iv_mul {A : M3} (h : A.det ≠ 0) : A * Iv A = 1 := by unfold Iv; rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]

theorem iv_ne {A : M3} (h : A.det ≠ 0) : (Iv A).det ≠ 0 := fun q => by
  have := congrArg Matrix.det (iv_mul h); rw [Matrix.det_mul, q, mul_zero, det_one] at this; exact zero_ne_one this

theorem iv_c {X : Type} [TopologicalSpace X] {A : X → M3} (hA : Continuous A) (h : ∀ x, (A x).det ≠ 0) : Continuous fun x => Iv (A x) := (hA.matrix_det.inv₀ h).smul hA.matrix_adjugate

noncomputable def Em (e f : ℝ) (u x : Fin 3 → ℝ) : EV 5 := ![e * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) / 10, x 0 / 10, x 1 / 10, x 2 / 10, f * (u 0 * x 0 + u 1 * x 1 + u 2 * x 2) / 10]

theorem em_sum (e f : ℝ) (u : Fin 3 → ℝ) (c : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ) : ∑ i, c i • Em e f u (x i) = Em e f u fun k => ∑ i, x i k * c i := by
  funext a; rw [Finset.sum_apply]
  fin_cases a <;> simp [Em, Fin.sum_univ_three] <;> ring

theorem em_sub (e f : ℝ) (u x x' : Fin 3 → ℝ) : Em e f u x - Em e f u x' = Em e f u (x - x') := by
  funext a; fin_cases a <;> simp [Em] <;> ring

theorem em_smul (e f k : ℝ) (u x : Fin 3 → ℝ) : k • Em e f u x = Em e f u (k • x) := by
  funext a; fin_cases a <;> simp [Em] <;> ring

/-- the frame of the corner 0; 1, 2, 3 -/
theorem frm_em {g : Fin 4 → EV 5} {l c : EV 5} {e f : ℝ} {u : Fin 3 → ℝ} {G : M3} (h0 : ∀ v, l ⬝ᵥ g v ≠ 0) (h : ∀ v, g v = (l ⬝ᵥ g v) • c + Em e f u (G *ᵥ q4 v)) (j : Fin 3) :
    PT4.Jl.frm l g 0 1 2 3 j = Em e f u fun k => (G * Ph fun v => (l ⬝ᵥ g v)⁻¹) k j := by
  have n : ∀ v, nr l g v = c + Em e f u ((l ⬝ᵥ g v)⁻¹ • G *ᵥ q4 v) := fun v => by
    unfold nr; nth_rewrite 2 [h v]
    rw [smul_add, smul_smul, inv_mul_cancel₀ (h0 v), one_smul, em_smul]
  have d : PT4.Jl.frm l g 0 1 2 3 j = nr l g j.succ - nr l g 0 := by fin_cases j <;> rfl
  rw [d, n, n, add_sub_add_left_eq_sub, em_sub]
  congr 1; funext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.mul_apply, Ph, Fin.sum_univ_three]; ring

/-- A CRITERION for two tetrahedra: the frame map is Φ(β)^(-1) G Φ(β') and is null-homotopic when G is -/
theorem pair_null {S : Type} [TopologicalSpace S] {g g' : S → Fin 4 → EV 5} {l1 l2 : S → EV 5} (u : S → Fin 3 → ℝ) (e f : ℝ) (c c' : S → EV 5) (G : I × S → M3) (K : M3)
    (h1 : ∀ i, Continuous fun y => l1 y i) (h2 : ∀ i, Continuous fun y => l2 y i) (P : ∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y))
    (b1 : ∀ v, Continuous fun y => l1 y ⬝ᵥ g y v) (b2 : ∀ v, Continuous fun y => l2 y ⬝ᵥ g' y v)
    (r1 : ∀ y v, g y v = (l1 y ⬝ᵥ g y v) • c y + Em e f (u y) (q4 v)) (r2 : ∀ y v, g' y v = (l2 y ⬝ᵥ g' y v) • c' y + Em e f (u y) (G (1, y) *ᵥ q4 v))
    (cG : Continuous G) (dG : ∀ x, (G x).det ≠ 0) (G0 : ∀ y, G (0, y) = K) : NullFrN (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) g g' := by
  let β : S → Fin 4 → ℝ := fun y v => (l1 y ⬝ᵥ g y v)⁻¹
  let β' : S → Fin 4 → ℝ := fun y v => (l2 y ⬝ᵥ g' y v)⁻¹
  have p : ∀ y v, 0 < β y v := fun y v => inv_pos.2 ((P y).a1 v)
  have p' : ∀ y v, 0 < β' y v := fun y v => inv_pos.2 ((P y).b2 v)
  let sh : (S → Fin 4 → ℝ) → I × S → Fin 4 → ℝ := fun β x v => (1 - (x.1 : ℝ)) + x.1 * β x.2 v
  have shp : ∀ β : S → Fin 4 → ℝ, (∀ y v, 0 < β y v) → ∀ x v, 0 < sh β x v := fun β hβ x v => by
    have := hβ x.2 v
    rcases x.1.2.1.eq_or_lt with h | h
    · show 0 < (1 - (x.1 : ℝ)) + x.1 * β x.2 v; rw [← h]; norm_num
    · have := mul_pos h this; have := x.1.2.2; show 0 < (1 - (x.1 : ℝ)) + x.1 * β x.2 v; linarith
  have shc : ∀ β : S → Fin 4 → ℝ, (∀ v, Continuous fun y => β y v) → ∀ v, Continuous fun x => sh β x v := fun β hβ v =>
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add ((continuous_subtype_val.comp continuous_fst).mul ((hβ v).comp continuous_snd))
  have sh1 : ∀ (β : S → Fin 4 → ℝ) y, sh β (1, y) = β y := fun β y => funext fun v => by simp [sh]
  have sh0 : ∀ (β : S → Fin 4 → ℝ) y, sh β (0, y) = fun _ => 1 := fun β y => funext fun v => by simp [sh]
  let H : I × S → M3 := fun x => Iv (Ph (sh β x)) * G x * Ph (sh β' x)
  have cH : Continuous H := ((iv_c (ph_c (shc β fun v => (b1 v).inv₀ fun y => ((P y).a1 v).ne')) fun x => ph_ne (shp β p x)).matrix_mul cG).matrix_mul (ph_c (shc β' fun v => (b2 v).inv₀ fun y => ((P y).b2 v).ne'))
  refine ⟨l1, l2, 0, 1, 2, 3, cot 3, cot 2, 0, 1, 2, 3, cot 3, cot 2, fun y => H (1, y), h1, h2, P, cor_cot, cor_cot, fun y j => ?_,
    Iv (Ph fun _ => 1) * K * Ph fun _ => 1, H, fun i j => cH.matrix_elem i j, fun x => ?_, fun y => ?_, fun y => rfl⟩
  · have a : ∀ i, PT4.Jl.frm (l1 y) (g y) 0 1 2 3 i = Em e f (u y) fun k => Ph (β y) k i := fun i => by
      have := frm_em (G := 1) (fun v => ((P y).a1 v).ne') (fun v => by rw [one_mulVec]; exact r1 y v) i
      rw [this, Matrix.one_mul]
    rw [frm_em (fun v => ((P y).b2 v).ne') (r2 y) j]
    simp only [a]
    rw [em_sum]
    congr 1; funext k
    show _ = ∑ i, Ph (β y) k i * H (1, y) i j
    rw [← Matrix.mul_apply]
    have : Ph (β y) * H (1, y) = G (1, y) * Ph (β' y) := by
      show Ph (β y) * (Iv (Ph (sh β (1, y))) * G (1, y) * Ph (sh β' (1, y))) = _
      rw [sh1, sh1, Matrix.mul_assoc, ← Matrix.mul_assoc, iv_mul (ph_ne (p y)), Matrix.one_mul]
    rw [this]
  · show (Iv _ * G x * Ph _).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (iv_ne (ph_ne (shp β p x))) (dG x)) (ph_ne (shp β' p' x))
  · show Iv (Ph (sh β (0, y))) * G (0, y) * Ph (sh β' (0, y)) = _
    rw [sh0, sh0, G0]

/-! ## The three pairs -/
theorem comp_sp : IsCompact (Basic Esp ∅) := by
  have : Basic Esp ∅ = {u : Fin 3 → ℝ | u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1} := Set.ext fun _ => mem_sp
  rw [this]; exact isCompact_iff_compactSpace.2 (inferInstance : CompactSpace Sph)

theorem pos_pair {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) {i j : Fin 3} (hij : i ≠ j) : Pos2 (g3 u i) (g3 u j) (l3 u j) (l3 u i) :=
  ⟨(l3_pos h).p _ _ hij.symm, (l3_pos h).z _, (l3_pos h).z _, (l3_pos h).p _ _ hij⟩

theorem l3_c (j : Fin 3) (i : Fin 5) : Continuous fun y : Basic Esp ∅ => l3 y.1 j i := by
  have : Continuous fun u : Fin 3 → ℝ => l3 u j i := by fin_cases j <;> fin_cases i <;> simp [l3] <;> fun_prop
  exact this.comp continuous_subtype_val

theorem lg_c (i j : Fin 3) (v : Fin 4) : Continuous fun y : Basic Esp ∅ => l3 y.1 i ⬝ᵥ g3 y.1 j v := by
  have : ∀ a, Continuous fun y : Basic Esp ∅ => g3 y.1 j v a := fun a => by
    have : Continuous fun u : Fin 3 → ℝ => g3 u j v a := by fin_cases j <;> fin_cases a <;> simp [g3, uq] <;> fun_prop
    exact this.comp continuous_subtype_val
  simp only [dotProduct]; exact continuous_finsetSum _ fun a _ => (l3_c i a).mul (this a)

theorem null01 : NullFrN (S := Basic Esp ∅) (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 0) fun y => g3 y.1 1 := by
  refine pair_null (l1 := fun y => l3 y.1 1) (l2 := fun y => l3 y.1 0) (fun y => y.1) 0 0 (fun _ => ![1 / 4, 0, 0, 0, 1]) (fun _ => ![1 / 4, 0, 0, 0, 0]) (fun _ => 1) 1 (l3_c 1) (l3_c 0) (fun y => pos_pair (mem_sp.1 y.2) (by decide)) (lg_c 1 0) (lg_c 0 1)
    (fun y v => ?_) (fun y v => ?_) continuous_const (fun _ => by rw [det_one]; exact one_ne_zero) fun _ => rfl
  · funext a; fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five]
  · rw [one_mulVec]; funext a; fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five]

/-- 1 + k u u^T -/
def Rk (k : ℝ) (u : Fin 3 → ℝ) : M3 := !![1 + k * (u 0 * u 0), k * (u 0 * u 1), k * (u 0 * u 2); k * (u 1 * u 0), 1 + k * (u 1 * u 1), k * (u 1 * u 2); k * (u 2 * u 0), k * (u 2 * u 1), 1 + k * (u 2 * u 2)]

theorem rk_det {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) (k : ℝ) : (Rk k u).det = 1 + k := by
  rw [Rk, det_fin_three]; simp; linear_combination k * h

theorem rk_mul (k : ℝ) (u : Fin 3 → ℝ) (v : Fin 4) : Rk k u *ᵥ q4 v = fun i => q4 v i + k * uq u v * u i := by
  funext i; fin_cases i <;> simp [Rk, mulVec, dotProduct, Fin.sum_univ_three, uq] <;> ring

theorem rk_c : Continuous fun p : ℝ × (Fin 3 → ℝ) => Rk p.1 p.2 := continuous_matrix fun i j => by
  fin_cases i <;> fin_cases j <;> simp [Rk] <;> fun_prop

theorem null02 : NullFrN (S := Basic Esp ∅) (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 0) fun y => g3 y.1 2 := by
  refine pair_null (l1 := fun y => l3 y.1 2) (l2 := fun y => l3 y.1 0) (fun y => y.1) (2 / 5) (8 / 5) (fun _ => ![1 / 5, 0, 0, 0, 4 / 5]) (fun y => ![1 / 3, y.1 0 / 3, y.1 1 / 3, y.1 2 / 3, 1 / 3]) (fun x => Rk (2 / 3 * (x.1 : ℝ)) x.2.1) 1 (l3_c 2) (l3_c 0) (fun y => pos_pair (mem_sp.1 y.2) (by decide)) (lg_c 2 0) (lg_c 0 2)
    (fun y v => ?_) (fun y v => ?_) ?_ (fun x => ?_) fun y => ?_
  · funext a; fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five] <;> ring
  · have h := mem_sp.1 y.2
    rw [rk_mul]; funext a
    fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five]
    · unfold uq; linear_combination (-(2 / 5) * (2 / 3) * (y.1 0 * q4 v 0 + y.1 1 * q4 v 1 + y.1 2 * q4 v 2) / 10) * h
    · ring
    · ring
    · ring
    · unfold uq; linear_combination (-(8 / 5) * (2 / 3) * (y.1 0 * q4 v 0 + y.1 1 * q4 v 1 + y.1 2 * q4 v 2) / 10) * h
  · exact rk_c.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_snd))
  · show (Rk _ _).det ≠ 0
    rw [rk_det (mem_sp.1 x.2.2)]; have := x.1.2.1; positivity
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Rk]

/-- -((a^2 - b^2) 1 + 2ab [u] + 2 b^2 u u^T): minus the matrix of the quaternion a + b u -/
def Qt (a b : ℝ) (u : Fin 3 → ℝ) : M3 := !![-(a * a - b * b + 2 * (b * b) * (u 0 * u 0)), -(2 * (b * b) * (u 0 * u 1) - 2 * (a * b) * u 2), -(2 * (b * b) * (u 0 * u 2) + 2 * (a * b) * u 1);
  -(2 * (b * b) * (u 1 * u 0) + 2 * (a * b) * u 2), -(a * a - b * b + 2 * (b * b) * (u 1 * u 1)), -(2 * (b * b) * (u 1 * u 2) - 2 * (a * b) * u 0);
  -(2 * (b * b) * (u 2 * u 0) - 2 * (a * b) * u 1), -(2 * (b * b) * (u 2 * u 1) + 2 * (a * b) * u 0), -(a * a - b * b + 2 * (b * b) * (u 2 * u 2))]

theorem qt_det {u : Fin 3 → ℝ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1) (a b : ℝ) : (Qt a b u).det = -(a * a + b * b) ^ 3 := by
  have e : (Qt a b u).det = -((a * a - b * b) ^ 3 + (a * a - b * b) ^ 2 * (2 * (b * b)) * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) + (a * a - b * b) * (4 * (a * a) * (b * b)) * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) + 2 * (b * b) * (4 * (a * a) * (b * b)) * (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) ^ 2) := by
    rw [Qt, det_fin_three]; simp; ring
  rw [e, h]; ring

theorem qt_c : Continuous fun p : ℝ × (Fin 3 → ℝ) => Qt (1 - p.1) p.1 p.2 := continuous_matrix fun i j => by
  fin_cases i <;> fin_cases j <;> simp [Qt] <;> fun_prop

theorem null12 : NullFrN (S := Basic Esp ∅) (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 1) fun y => g3 y.1 2 := by
  have q1 : ∀ u : Fin 3 → ℝ, Qt (1 - ((1 : I) : ℝ)) ((1 : I) : ℝ) u = Rk (-2) u := fun u => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Qt, Rk] <;> ring
  refine pair_null (l1 := fun y => l3 y.1 2) (l2 := fun y => l3 y.1 1) (fun y => y.1) 2 0 (fun _ => ![1, 0, 0, 0, 0]) (fun y => ![1, y.1 0, y.1 1, y.1 2, 1]) (fun x => Qt (1 - (x.1 : ℝ)) x.1 x.2.1) (-1) (l3_c 2) (l3_c 1) (fun y => pos_pair (mem_sp.1 y.2) (by decide)) (lg_c 2 1) (lg_c 1 2)
    (fun y v => ?_) (fun y v => ?_) ?_ (fun x => ?_) fun y => ?_
  · funext a; fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five] <;> ring
  · have h := mem_sp.1 y.2
    show _ = _ + Em 2 0 y.1 (Qt (1 - ((1 : I) : ℝ)) ((1 : I) : ℝ) y.1 *ᵥ q4 v)
    rw [q1, rk_mul]; funext a
    fin_cases a <;> simp [g3, l3, Em, dotProduct, Fin.sum_univ_five]
    · unfold uq; linear_combination (4 * (y.1 0 * q4 v 0 + y.1 1 * q4 v 1 + y.1 2 * q4 v 2) / 10) * h
    · ring
    · ring
    · ring
  · exact qt_c.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  · show (Qt _ _ _).det ≠ 0
    rw [qt_det (mem_sp.1 x.2.2)]
    have : 0 < (1 - (x.1 : ℝ)) * (1 - x.1) + x.1 * x.1 := by nlinarith [mul_self_nonneg ((x.1 : ℝ) - 1 / 2)]
    exact neg_ne_zero.2 (pow_ne_zero 3 this.ne')
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Qt]

theorem pair_sys {i j : Fin 3} (hij : i ≠ j) (y : Basic Esp ∅) : IsSys (g3 y.1 i) (g3 y.1 j) := (sysIff _ _ _ _ _ _ (g3_fac y.1 i) (g3_fac y.1 j)).2 ⟨_, _, pos_pair (mem_sp.1 y.2) hij⟩

theorem pair_nullFr : ∀ {i j : Fin 3}, i < j → NullFrN (S := Basic Esp ∅) (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 i) fun y => g3 y.1 j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact null01 | exact null02 | exact null12 | exact absurd h (by decide)

/-- **EACH PAIR OF THE THREE TETRAHEDRA IS REALIZED OVER S^2** -/
theorem pair_real {i j : Fin 3} (h : i < j) : RealizedF Esp ∅ (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 i) fun y => g3 y.1 j :=
  (PT4.Jk.facetIffC (Fin 3) Esp ∅ sp_ne comp_sp (Fin 4) (Fin 4) _ _ _ _ (ex_reg i) (ex_reg j) (fun y => g3_fac y.1 i) (fun y => g3_fac y.1 j) (pair_sys h.ne)).2 (pair_nullFr h)

/-- **EXAMPLE 5** (the half "only if" of Theorem 2 is the only hypothesis): each member is a system, each pair is realized, the three together are not -/
theorem example5 (T : PT4.Mf.OnlyIfM) : (∀ y : Basic Esp ∅, PT4.Mf.IsSysM (g3 y.1)) ∧
    (∀ i j : Fin 3, i < j → RealizedF Esp ∅ (Set.univ : Set (Set (Fin 4))) (Set.univ : Set (Set (Fin 4))) (fun y => g3 y.1 i) fun y => g3 y.1 j) ∧
    ¬ PT4.Mf.RealizedM Esp ∅ (fun _ => (Set.univ : Set (Set (Fin 4)))) fun y => g3 y.1 := ⟨ex_sys, fun _ _ h => pair_real h, not_real T⟩

end PT4.Js

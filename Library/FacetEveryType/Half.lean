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
The file holds a part of the argument that follows: only the facts that are used in this repository.

TOOLS FOR THE WINDOW THEOREM: the form of q0 = (0,1;0,18) is > 0 on all sides, rows and caps (`exp_q0`, `tau_core`); the numbers `nor` of a vertex (`nor_W`); two lists of vertices of one star are equal up to names and positive factors (`verts_match`); the window with other names of the vectors W (`Pn4.re`, `Good4.re`, `x4_re`).

(verts_match) Each vertex of one list is a sum of vertices of the other with at least the same planes; by `incI` the two maps are inverse, and the sum has one term.

Notes on the statements. No cited theorem.

=== STATEMENTS
* verts_match : The linear form of the point (0,1;0,18) is positive on all sides, rows and caps of the window (`exp_q0`, `tau_core`). Two lists of vertices of one star are equal up to names and positive factors (`verts_match`). The window with other names of the vectors W.
-/

/-! # Facet every type: half

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_reg sv_cl T_A T_B T_C)

namespace PT4.Pb

open PT4.Fv (E5)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fb

/-! ## 2. The numbers of a vertex -/
theorem nor_W {x : E5} (h : x 4 ≠ 0) (t : tauv ⬝ᵥ x = 0) : Wv4 (nor x) = (x 4)⁻¹ • x := by
  rw [dot5] at t
  simp only [tauv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t
  have t0 : x 0 = -x 2 - 18 * x 4 := by linarith
  ext i
  fin_cases i
  · show -19 - (x 2 / x 4 - 1) + 0 = (x 4)⁻¹ * x 0
    rw [t0]; field_simp; ring
  · show x 1 / x 4 = (x 4)⁻¹ * x 1
    field_simp
  · show 1 + (x 2 / x 4 - 1) = (x 4)⁻¹ * x 2
    field_simp; ring
  · show x 3 / x 4 = (x 4)⁻¹ * x 3
    field_simp
  · show 1 = (x 4)⁻¹ * x 4
    field_simp

theorem nor_smul {c : ℝ} (hc : c ≠ 0) (x : E5) : nor (c • x) = nor x := by
  unfold nor
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

theorem geo_hat (n r : E5) (G : Fin 3 → ℝ) : n ⬝ᵥ Wv4 (geo r G) = n ⬝ᵥ Wv4 (hat G) + n 0 * geo r G 3 := by
  rw [dotW, dotW]
  show n 0 * (-19 - G 1 + geo r G 3) + n 1 * G 0 + n 2 * (1 + G 1) + n 3 * G 2 + n 4 = n 0 * (-19 - G 1 + 0) + n 1 * G 0 + n 2 * (1 + G 1) + n 3 * G 2 + n 4 + _
  ring

theorem geo_3 {r : E5} (G : Fin 3 → ℝ) : geo r G 3 = -(r ⬝ᵥ Wv4 (hat G)) / r 0 := by
  rw [dotW]
  show -(r 0 * (-19 - G 1) + r 1 * G 0 + r 2 * (1 + G 1) + r 3 * G 2 + r 4) / r 0 = -(r 0 * (-19 - G 1 + 0) + r 1 * G 0 + r 2 * (1 + G 1) + r 3 * G 2 + r 4) / r 0
  rw [add_zero]

theorem tau_hat (G : Fin 3 → ℝ) : tauv ⬝ᵥ Wv4 (hat G) = 0 := by rw [tau_W]; rfl

/-! ## 3. Two lists of vertices of one star -/
theorem Verts.cov {I V V' : Type} [Fintype V] [Fintype V'] {P : I → E5} {x : V → E5} {x' : V' → E5} {inc : V → I → Prop} {inc' : V' → I → Prop} (A : Verts P x inc) (B : Verts P x' inc') (f' : V') :
    ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ x' f' = ∑ f, c f • x f ∧ (∀ f, c f ≠ 0 → ∀ e, inc' f' e → inc f e) ∧ ∃ f, c f ≠ 0 := by
  obtain ⟨c, c0, hc⟩ := A.gen (x' f') (B.tau f') fun e => (B.tab e f').1
  refine ⟨c, c0, hc, fun f hf e he => (A.tab e f).2.1 ?_, ?_⟩
  · have s := (B.tab e f').2.2 he
    rw [hc, dotProduct_sum] at s
    have := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => by rw [dotProduct_smul]; exact mul_nonneg (c0 f) (A.tab e f).1).1 s f (Finset.mem_univ _)
    rw [dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hf
  · by_contra k; push Not at k
    exact B.ne f' (by rw [hc]; exact Finset.sum_eq_zero fun f _ => by rw [k f, zero_smul])

theorem verts_match {I V V' : Type} [Fintype V] [Fintype V'] {P : I → E5} {x : V → E5} {x' : V' → E5} {inc : V → I → Prop} {inc' : V' → I → Prop} (A : Verts P x inc) (B : Verts P x' inc') :
    ∃ σ : V' ≃ V, ∀ f', ∃ c : ℝ, 0 < c ∧ x (σ f') = c • x' f' := by
  classical
  have s1 : ∀ f', ∃ f, ∀ e, inc' f' e → inc f e := fun f' => by
    obtain ⟨c, -, -, h, f, hf⟩ := A.cov B f'; exact ⟨f, h f hf⟩
  have s2 : ∀ f, ∃ f', ∀ e, inc f e → inc' f' e := fun f => by
    obtain ⟨c, -, -, h, f', hf⟩ := B.cov A f; exact ⟨f', h f' hf⟩
  choose s hs using s1
  choose t ht using s2
  have ts : ∀ f', t (s f') = f' := fun f' => (B.incI f' _ fun e h => ht _ e (hs f' e h)).symm
  have st : ∀ f, s (t f) = f := fun f => (A.incI f _ fun e h => hs _ e (ht f e h)).symm
  refine ⟨⟨s, t, ts, st⟩, fun f' => ?_⟩
  show ∃ c : ℝ, 0 < c ∧ x (s f') = c • x' f'
  obtain ⟨c, c0, hc, h, -⟩ := A.cov B f'
  have only : ∀ f, f ≠ s f' → c f = 0 := fun f hf => by
    by_contra k
    refine hf (A.incI (s f') f fun e he => h f k e ?_).symm
    have := ht (s f') e he; rwa [ts] at this
  rw [Finset.sum_eq_single (s f') (fun f _ hf => by rw [only f hf, zero_smul]) fun h => absurd (Finset.mem_univ _) h] at hc
  have cne : c (s f') ≠ 0 := fun k => B.ne f' (by rw [hc, k, zero_smul])
  exact ⟨(c (s f'))⁻¹, inv_pos.2 (lt_of_le_of_ne (c0 _) cne.symm), by rw [hc, smul_smul, inv_mul_cancel₀ cne, one_smul]⟩

section

variable {O O' : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} (τ : O' ≃ O) (g : O → Fin 4 → ℝ)

def req (q : Fin m → Option O) (τ : O' ≃ O) (j : Fin m) : Option O' := (q j).map τ.symm

theorem req_iff (j : Fin m) (o : O') : req q τ j = some o ↔ q j = some (τ o) := by
  unfold req
  rcases q j with _ | f
  · simp
  · simp [Equiv.symm_apply_eq]

theorem Good4.re {g : O → Fin 4 → ℝ} (h : Good4 u z q g) : Good4 u z (req q τ) fun o => g (τ o) :=
  ⟨fun o => h.1 _, fun j f hj o ho => h.2 j _ ((req_iff τ j f).1 hj) _ fun k => ho (τ.injective k)⟩

theorem Z4_re : Z4 u z (req q τ) (fun o => g (τ o)) = Z4 u z q g := by
  funext j
  unfold Z4 req
  rcases q j with _ | f
  · rfl
  · simp

def nre (τ : O' ≃ O) : Nm m O' → Nm m O
  | .inl t => .inl t
  | .inr (.inl r) => .inr (.inl r)
  | .inr (.inr (.inl k)) => .inr (.inr (.inl k))
  | .inr (.inr (.inr o)) => .inr (.inr (.inr (τ o)))

theorem nre_W (v : Nm m O') : IsW (nre τ v) ↔ IsW v := by rcases v with t | r | k | o <;> exact Iff.rfl

end

end PT4.Pb

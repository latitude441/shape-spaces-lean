/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.MoveCalculus

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
One step and the path for `Move`.
`cutStep`: g_j = sum_A min(k_jA x, 0)^2 >= 0 is C^1 and zero exactly on C_j. h_j = prod over i ≠ j of g_i. Off 0 at most one g_j is 0, so sum h_i > 0. chi_j = h_j / sum h_i is homogeneous of degree 0, 1 on C_j and 0 on C_i, i ≠ j. E = sum_j chi_j (B_j - 1) x. `path_iso`: `cutStep` over X = I x I x S with C_j(t, y) and B_j(t, u, y) = N_j(u, y) N_j(t, y)^-1. For u = t the derivative of E is 0. The set of (t, u, y, x), |x| = 1, with |DE| >= 1/2 is compact, so |u - t| >= d > 0 on it. For |u - t| < d the map x + E is an `Iso` (`iso_near`). It takes N_j(t, y) z to N_j(u, y) z for z in C_j(y). Cut I into n + 1 parts, 1/(n+1) < d, and compose (`iso_comp`).

Notes on the statements. `Iso` is used with no change. J empty is allowed.

=== STATEMENTS
* cutStep, inv_cont, path_iso : One step and the path for `Move`.
-/

/-! # Facets joint compact: move path

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval Topology

section

variable {X : Type} [TopologicalSpace X] {J : Type} [Fintype J] {Φ : J → Type} [∀ j, Fintype (Φ j)]

/-- zero exactly on the cone j -/
def gg (k : X → ∀ j, Φ j → EV 4) (j : J) (a : X) (x : EV 4) : ℝ := ∑ A, (min (k a j A ⬝ᵥ x) 0) ^ 2

theorem gg_nn (k : X → ∀ j, Φ j → EV 4) (j : J) (a : X) (x : EV 4) : 0 ≤ gg k j a x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gg_zero {k : X → ∀ j, Φ j → EV 4} {j : J} {a : X} {x : EV 4} : gg k j a x = 0 ↔ ∀ A, 0 ≤ k a j A ⬝ᵥ x := by
  unfold gg
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h A
    have := h A (Finset.mem_univ A)
    exact min_eq_right_iff.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h A _; rw [min_eq_right (h A)]; norm_num

theorem gg_smul (k : X → ∀ j, Φ j → EV 4) (j : J) (a : X) (t : ℝ) (ht : 0 ≤ t) (x : EV 4) : gg k j a (t • x) = t ^ 2 * gg k j a x := by
  unfold gg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have : min (t * (k a j A ⬝ᵥ x)) 0 = t * min (k a j A ⬝ᵥ x) 0 := by rw [mul_min_of_nonneg _ _ ht, mul_zero]
  rw [dotProduct_smul, smul_eq_mul, this, mul_pow]

/-- ONE STEP -/
theorem cutStep {k : X → ∀ j, Φ j → EV 4} {B : X → J → M4} (kc : ∀ j A, Continuous fun a => k a j A) (Bc : ∀ j b, Continuous fun a => B a j b)
    (dis : ∀ a i j, i ≠ j → ∀ x, (∀ A, 0 ≤ k a i A ⬝ᵥ x) → (∀ A, 0 ≤ k a j A ⬝ᵥ x) → x = 0) :
    ∃ E : X → EV 4 → EV 4, CD E ∧ (∀ a (t : ℝ) x, 0 ≤ t → E a (t • x) = t • E a x) ∧ (∀ a j x, (∀ A, 0 ≤ k a j A ⬝ᵥ x) → x + E a x = B a j *ᵥ x) ∧ ∀ a, (∀ j, B a j = 1) → ∀ x, E a x = 0 := by
  classical
  let h : J → X → EV 4 → ℝ := fun j a x => ∏ i ∈ Finset.univ.erase j, gg k i a x
  let χ : J → X → EV 4 → ℝ := fun j a x => h j a x * (∑ i, h i a x)⁻¹
  let E : X → EV 4 → EV 4 := fun a x => ∑ j, χ j a x • ((B a j - 1) *ᵥ x)
  have hnn : ∀ j a x, 0 ≤ h j a x := fun j a x => Finset.prod_nonneg fun i _ => gg_nn k i a x
  have hz : ∀ i j a x, i ≠ j → gg k j a x = 0 → h i a x = 0 := fun i j a x ij q => Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ij.symm, Finset.mem_univ j⟩) q
  have hp : ∀ j a x, x ≠ 0 → gg k j a x = 0 → 0 < h j a x := fun j a x hx q => Finset.prod_pos fun i hi =>
    lt_of_le_of_ne (gg_nn k i a x) fun r => hx (dis a i j (Finset.ne_of_mem_erase hi) x (gg_zero.1 r.symm) (gg_zero.1 q))
  have sp : ∀ (j : J) a x, x ≠ 0 → 0 < ∑ i, h i a x := fun j a x hx => by
    by_cases q : ∃ i, gg k i a x = 0
    · obtain ⟨i, hi⟩ := q
      exact Finset.sum_pos' (fun i _ => hnn i a x) ⟨i, Finset.mem_univ i, hp i a x hx hi⟩
    · push Not at q
      exact Finset.sum_pos' (fun i _ => hnn i a x) ⟨j, Finset.mem_univ j, Finset.prod_pos fun i _ => lt_of_le_of_ne (gg_nn k i a x) (q i).symm⟩
  have hc : ∀ j, CD (h j) := fun j => CD.prod _ fun i => CD.sum _ fun A => (CD.lin (kc i A)).neg2
  have χc : ∀ j, CD (χ j) := fun j => (hc j).mul ((CD.sum _ hc).inv fun a x hx => (sp j a x hx).ne')
  have hs : ∀ j a (t : ℝ) x, 0 < t → χ j a (t • x) = χ j a x := fun j a t x ht => by
    have c : ∀ i, h i a (t • x) = (t ^ 2) ^ (Fintype.card J - 1) * h i a x := fun i => by
      show ∏ l ∈ Finset.univ.erase i, gg k l a (t • x) = _
      rw [Finset.prod_congr rfl fun l _ => gg_smul k l a t ht.le x, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    show h j a (t • x) * (∑ i, h i a (t • x))⁻¹ = h j a x * (∑ i, h i a x)⁻¹
    have p : (t ^ 2) ^ (Fintype.card J - 1) ≠ 0 := by positivity
    simp only [c]
    rw [← Finset.mul_sum, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ p, one_mul]
  refine ⟨E, ?_, fun a t x ht => ?_, fun a j x hx => ?_, fun a ha x => ?_⟩
  · have e : E = fun a x => ∑ j, ∑ b, (χ j a x * ((B a j - 1) b ⬝ᵥ x)) • (Pi.single b 1 : EV 4) := by
      funext a x
      refine Finset.sum_congr rfl fun j _ => ?_
      funext c
      rw [Finset.sum_apply]
      simp [Pi.single_apply, mulVec]
      exact Or.inl rfl
    rw [e]
    refine CD.sum _ fun j => CD.sum _ fun b => ((χc j).mul (CD.lin ?_)).vec _
    exact (Bc j b).sub continuous_const
  · rcases ht.eq_or_lt with q | q
    · subst q; show ∑ j, χ j a _ • _ = _; simp
    · show ∑ j, χ j a (t • x) • _ = t • ∑ j, _
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j a t x q, mulVec_smul, smul_comm]
  · rcases eq_or_ne x 0 with q | q
    · subst q; show 0 + ∑ j, χ j a _ • _ = _; simp
    · have g0 := gg_zero.2 hx
      have z : ∀ i, i ≠ j → h i a x = 0 := fun i ij => hz i j a x ij g0
      have s1 : ∑ i, h i a x = h j a x := Finset.sum_eq_single j (fun i _ ij => z i ij) fun r => absurd (Finset.mem_univ j) r
      have x1 : χ j a x = 1 := by show h j a x * (∑ i, h i a x)⁻¹ = 1; rw [s1, mul_inv_cancel₀ (hp j a x q g0).ne']
      have x0 : ∀ i, i ≠ j → χ i a x = 0 := fun i ij => by show h i a x * _ = 0; rw [z i ij, zero_mul]
      show x + ∑ i, χ i a x • ((B a i - 1) *ᵥ x) = _
      rw [Finset.sum_eq_single j (fun i _ ij => by rw [x0 i ij, zero_smul]) fun r => absurd (Finset.mem_univ j) r, x1, one_smul, sub_mulVec, one_mulVec, add_sub_cancel]
  · show ∑ j, χ j a x • ((B a j - 1) *ᵥ x) = 0
    exact Finset.sum_eq_zero fun j _ => by rw [ha j, sub_self, zero_mulVec, smul_zero]

theorem inv_cont {N : X → M4} (h : Continuous N) (d : ∀ a, (N a).det ≠ 0) : Continuous fun a => (N a)⁻¹ := by
  have e : (fun a => (N a)⁻¹) = fun a => (N a).det⁻¹ • (N a).adjugate := by funext a; rw [inv_def, Ring.inverse_eq_inv']
  rw [e]; exact (h.matrix_det.inv₀ d).smul h.matrix_adjugate

end

section

variable {S : Type} [TopologicalSpace S] [CompactSpace S] {J : Type} [Fintype J] {Φ : J → Type} [∀ j, Fintype (Φ j)]

/-- THE PATH -/
theorem path_iso {N : J → I × S → M4} {m : S → ∀ j, Φ j → EV 4} (ct : ∀ j, Continuous (N j)) (dt : ∀ j x, (N j x).det ≠ 0) (mc : ∀ j A, Continuous fun y => m y j A)
    (dis : ∀ z : I × S, ∀ i j, i ≠ j → ∀ x, (∀ A, 0 ≤ m z.2 i A ⬝ᵥ ((N i z)⁻¹ *ᵥ x)) → (∀ A, 0 ≤ m z.2 j A ⬝ᵥ ((N j z)⁻¹ *ᵥ x)) → x = 0) :
    ∃ Ψ : S → EV 4 → EV 4, Iso Ψ ∧ ∀ y j x, (∀ A, 0 ≤ m y j A ⬝ᵥ ((N j (0, y))⁻¹ *ᵥ x)) → Ψ y x = (N j (1, y) * (N j (0, y))⁻¹) *ᵥ x := by
  have ic : ∀ j, Continuous fun z => (N j z)⁻¹ := fun j => inv_cont (ct j) (dt j)
  have c1 : Continuous fun a : I × I × S => (a.1, a.2.2) := by fun_prop
  have c2 : Continuous fun a : I × I × S => (a.2.1, a.2.2) := by fun_prop
  obtain ⟨E, ⟨D, d1, d2, d3⟩, hom, lin, van⟩ := cutStep (X := I × I × S) (k := fun a j A => m a.2.2 j A ᵥ* (N j (a.1, a.2.2))⁻¹) (B := fun a j => N j (a.2.1, a.2.2) * (N j (a.1, a.2.2))⁻¹)
    (fun j A => ((mc j A).comp (continuous_snd.comp continuous_snd)).matrix_vecMul ((ic j).comp c1))
    (fun j b => (continuous_apply b).comp (((ct j).comp c2).matrix_mul ((ic j).comp c1)))
    (fun a i j ij x h h' => dis (a.1, a.2.2) i j ij x (fun A => by have := h A; rwa [← dotProduct_mulVec] at this) fun A => by have := h' A; rwa [← dotProduct_mulVec] at this)
  -- the derivative is small for small steps
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ (t u : I) (y : S) (x : EV 4), ‖x‖ = 1 → |(u : ℝ) - t| < δ → ‖D (t, u, y) x‖ ≤ 1 / 2 := by
    have nz : ∀ x : Metric.sphere (0 : EV 4) 1, x.1 ≠ 0 := fun x q => by have := mem_sphere_zero_iff_norm.1 x.2; rw [q, norm_zero] at this; exact zero_ne_one this
    have dc : Continuous fun z : (I × I × S) × Metric.sphere (0 : EV 4) 1 => ‖D z.1 z.2.1‖ := by
      have : Continuous fun z : (I × I × S) × Metric.sphere (0 : EV 4) 1 => D z.1 z.2.1 := d2.comp_continuous (f := fun z : (I × I × S) × Metric.sphere (0 : EV 4) 1 => (z.1, z.2.1)) (by fun_prop) fun z => nz z.2
      exact this.norm
    have K : IsCompact {z : (I × I × S) × Metric.sphere (0 : EV 4) 1 | 1 / 2 ≤ ‖D z.1 z.2.1‖} := (isClosed_le continuous_const dc).isCompact
    have fc : ContinuousOn (fun z : (I × I × S) × Metric.sphere (0 : EV 4) 1 => |(z.1.2.1 : ℝ) - z.1.1|) {z : (I × I × S) × Metric.sphere (0 : EV 4) 1 | 1 / 2 ≤ ‖D z.1 z.2.1‖} := by
      refine Continuous.continuousOn ?_; fun_prop
    obtain ⟨δ, δ0, h⟩ := K.exists_forall_le' fc (a := 0) fun z hz => by
      refine abs_pos.2 fun q => ?_
      have e : z.1.2.1 = z.1.1 := Subtype.ext (sub_eq_zero.1 q)
      have E0 : E z.1 = fun _ => 0 := by
        funext x; exact van z.1 (fun j => by rw [e]; exact mul_nonsing_inv _ (dt j _).isUnit) x
      have h0 := d1 z.1 z.2.1 (nz z.2)
      rw [E0] at h0
      have := h0.unique (hasFDerivAt_const _ _)
      have hz' : 1 / 2 ≤ ‖D z.1 z.2.1‖ := hz
      rw [this, norm_zero] at hz'; norm_num at hz'
    refine ⟨δ, δ0, fun t u y x hx h' => ?_⟩
    by_contra q; push Not at q
    exact absurd (h ((t, u, y), ⟨x, mem_sphere_zero_iff_norm.2 hx⟩) q.le) (not_le.2 h')
  have st : ∀ t u : I, |(u : ℝ) - t| < δ → Iso fun y x => x + E (t, u, y) x := fun t u h => by
    have c : ContinuousOn (fun z : S × EV 4 => ((t, u, z.1), z.2)) {z | z.2 ≠ 0} := by refine Continuous.continuousOn ?_; fun_prop
    exact iso_near (fun y => hom (t, u, y)) (fun y => d1 (t, u, y)) (d2.comp (t := {z : (I × I × S) × EV 4 | z.2 ≠ 0}) c fun z hz => hz) (d3.comp (t := {z : (I × I × S) × EV 4 | z.2 ≠ 0}) c fun z hz => hz) fun y x hx => hδ t u y x hx h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
  have n1 : (0 : ℝ) < n + 1 := by positivity
  let q : ℕ → I := fun i => Set.projIcc (0 : ℝ) 1 zero_le_one (i / (n + 1))
  have qv : ∀ i : ℕ, i ≤ n + 1 → (q i : ℝ) = i / (n + 1) := fun i hi => by
    have : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, (div_le_one n1).2 this⟩)
  have main : ∀ i : ℕ, i ≤ n + 1 → ∃ Ψ : S → EV 4 → EV 4, Iso Ψ ∧ ∀ y j x, (∀ A, 0 ≤ m y j A ⬝ᵥ ((N j (0, y))⁻¹ *ᵥ x)) → Ψ y x = (N j (q i, y) * (N j (0, y))⁻¹) *ᵥ x := by
    intro i
    induction i with
    | zero =>
      intro _
      have q0 : q 0 = 0 := Subtype.ext (by rw [qv 0 (Nat.zero_le _)]; simp)
      exact ⟨fun _ x => x, iso_id, fun y j x _ => by rw [q0, mul_nonsing_inv _ (dt j _).isUnit, one_mulVec]⟩
    | succ i ih =>
      intro hi
      obtain ⟨Ψ, h1, h2⟩ := ih (by omega)
      refine ⟨_, iso_comp h1 (st (q i) (q (i + 1)) ?_), fun y j x hx => ?_⟩
      · rw [qv _ hi, qv i (by omega)]
        have : ((i + 1 : ℕ) : ℝ) / (n + 1) - i / (n + 1) = 1 / (n + 1) := by push_cast; ring
        rw [this, abs_of_pos (by positivity)]; exact hn
      · have e : (N j (q i, y))⁻¹ *ᵥ Ψ y x = (N j (0, y))⁻¹ *ᵥ x := by
          rw [h2 y j x hx, mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ (dt j _).isUnit, Matrix.one_mul]
        have := lin (q i, q (i + 1), y) j (Ψ y x) fun A => by rw [← dotProduct_mulVec]; show 0 ≤ m y j A ⬝ᵥ ((N j (q i, y))⁻¹ *ᵥ Ψ y x); rw [e]; exact hx A
        show Ψ y x + E (q i, q (i + 1), y) (Ψ y x) = _
        rw [this]
        show (N j (q (i + 1), y) * (N j (q i, y))⁻¹) *ᵥ Ψ y x = _
        rw [← mulVec_mulVec, e, mulVec_mulVec]
  obtain ⟨Ψ, h1, h2⟩ := main (n + 1) le_rfl
  have q1 : q (n + 1) = 1 := Subtype.ext (by rw [qv _ le_rfl]; push_cast; exact div_self n1.ne')
  exact ⟨Ψ, h1, fun y j x hx => by rw [h2 y j x hx, q1]⟩

end

end PT4.Jq

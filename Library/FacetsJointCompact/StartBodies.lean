/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.RoadDefs
public import Library.TwoFacetsJoint.OnePoint
public import Library.FacetsJointOnlyIf.Tetrahedra

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Tests of the definitions on instances.
The forms and the vertices of the tetrahedron are dual bases up to the factor 4. For the fan: x = sum a_i r_i with min a_i = 0 is unique: a_5 = max(0, -min x_i). The box is described by y_0 ± y_k >= 0; y = sum over the signs s of prod (y_0 + s_k y_k) / (8 y_0^2) times the vertex s.

Notes on the statements. The tests use the definitions with no change.

=== STATEMENTS
* fan_str : Tests of the definitions on instances.
-/

/-! # Facets joint compact: start bodies

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jq

export PT4.Js (q4)

end PT4.Jq

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

/-- the sign -/
def sn (b : Bool) : ℝ := if b then 1 else -1

theorem sn2 (b : Bool) : sn b * sn b = 1 := by cases b <;> simp [sn]

theorem sn3 (b : Bool) : sn b ≠ 0 := by cases b <;> simp [sn]

def ax (t : ℝ) : EV 4 := ![t, 0, 0, 0]

/-- the path is constant: diag(±1, 1, 1, 1) -/
def pT (b : Bool) : M4 := diagonal ![sn b, 1, 1, 1]

def s1 (b : Bool) : ℝ := if b then 1 else -1

theorem bx_eq (b : Bool) (s : Fin 3 → Bool) : bx (pT b) s = ![sn b, s1 (s 0), s1 (s 1), s1 (s 2)] := by
  funext k; unfold bx pT; rw [mulVec_diagonal]; fin_cases k <;> simp [s1]

/-- the forms of the box -/
def bf (b : Bool) (f : Fin 3 × Bool) : EV 4 := vecCons (sn b) fun k => if k = f.1 then s1 f.2 else 0

theorem bf_dot (b : Bool) (f : Fin 3 × Bool) (y : EV 4) : bf b f ⬝ᵥ y = sn b * y 0 + s1 f.2 * y f.1.succ := by
  obtain ⟨k, t⟩ := f; rw [dotProduct, Fin.sum_univ_succ]; simp [bf]

theorem bx_dot (b : Bool) (f : Fin 3 × Bool) (s : Fin 3 → Bool) : bf b f ⬝ᵥ bx (pT b) s = if s f.1 = f.2 then 2 else 0 := by
  have := sn2 b
  rw [bf_dot, bx_eq]; obtain ⟨k, t⟩ := f
  have e : (![sn b, s1 (s 0), s1 (s 1), s1 (s 2)] : EV 4) k.succ = s1 (s k) := by fin_cases k <;> rfl
  rw [e]; show sn b * sn b + s1 t * s1 (s k) = _
  rw [this]; cases t <;> cases h : s k <;> simp [s1] <;> norm_num

theorem bx_pol (b : Bool) : Pol (bx (pT b)) (bf b) where
  nn f s := by rw [bx_dot]; split_ifs <;> norm_num
  pos := ⟨ax (sn b), fun s => by have := sn2 b; rw [bx_eq]; simp [ax, dotProduct, Fin.sum_univ_four]; first | exact sn3 b | linarith⟩
  nz f := ⟨fun _ => f.2, by rw [bx_dot, if_pos rfl]; norm_num⟩
  kv s y h := ⟨sn b * y 0, by
    have h2 := sn2 b
    have a : ∀ k : Fin 3, y k.succ = sn b * y 0 * s1 (s k) := fun k => by
      have := h (k, !s k) (by rw [bx_dot]; simp)
      rw [bf_dot] at this; cases q : s k <;> simp [q, s1] at this ⊢ <;> linarith
    rw [bx_eq]; funext k; fin_cases k
    · simp; linear_combination -(y 0) * h2
    · exact a 0
    · exact a 1
    · exact a 2⟩
  kf f y h := by
    have h2 := sn2 b
    obtain ⟨k, t⟩ := f
    have a : ∀ s : Fin 3 → Bool, s k = !t → y 0 * sn b + y 1 * s1 (s 0) + y 2 * s1 (s 1) + y 3 * s1 (s 2) = 0 := fun s hs => by
      have := h s (by rw [bx_dot, if_neg (by rw [hs]; cases t <;> simp)])
      rw [bx_eq] at this; simpa [dotProduct, Fin.sum_univ_four] using this
    refine ⟨sn b * y 0, ?_⟩
    fin_cases k
    · have a1 := a ![!t, true, true] rfl; have a2 := a ![!t, true, false] rfl; have a3 := a ![!t, false, true] rfl
      cases t <;> simp [s1] at a1 a2 a3 <;> (funext k; fin_cases k <;> simp [bf, s1] <;> first | (linear_combination -(y 0) * h2) | linarith)
    · have a1 := a ![true, !t, true] rfl; have a2 := a ![true, !t, false] rfl; have a3 := a ![false, !t, true] rfl
      cases t <;> simp [s1] at a1 a2 a3 <;> (funext k; fin_cases k <;> simp [bf, s1] <;> first | (linear_combination -(y 0) * h2) | linarith)
    · have a1 := a ![true, true, !t] rfl; have a2 := a ![true, false, !t] rfl; have a3 := a ![false, true, !t] rfl
      cases t <;> simp [s1] at a1 a2 a3 <;> (funext k; fin_cases k <;> simp [bf, s1] <;> first | (linear_combination -(y 0) * h2) | linarith)
  iv s s' c h := by
    have h2 := sn2 b
    rw [bx_eq, bx_eq] at h
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3
    simp at e0 e1 e2 e3
    have c1 : c = 1 := by have : (1 - c) * (sn b * sn b) = 0 := by linear_combination sn b * e0
                          rw [h2] at this; linarith
    rw [c1, one_mul] at e1 e2 e3
    have inj : ∀ u v : Bool, s1 u = s1 v → u = v := fun u v q => by cases u <;> cases v <;> simp [s1] at q ⊢ <;> norm_num at q
    funext k; fin_cases k; exacts [inj _ _ e1, inj _ _ e2, inj _ _ e3]
  jf f g c h := by
    by_contra q
    have h1 := congrArg (· ⬝ᵥ bx (pT b) fun k => if k = f.1 then !f.2 else g.2) h
    simp only [smul_dotProduct, bx_dot, smul_eq_mul] at h1
    obtain ⟨k, t⟩ := f; obtain ⟨k', t'⟩ := g
    by_cases kk : k' = k
    · subst kk
      have : t' = !t := by cases t <;> cases t' <;> simp_all
      subst this; simp at h1
    · simp [kk] at h1
  comp y h := by
    have h2 := sn2 b
    set z := sn b * y 0 with hz
    have a : ∀ k : Fin 3, 0 ≤ z + y k.succ ∧ 0 ≤ z - y k.succ := fun k => by
      have p := h (k, true); have q := h (k, false)
      rw [bf_dot] at p q; simp [s1] at p q; constructor <;> linarith
    have y0 : y 0 = sn b * z := by rw [hz]; linear_combination -(y 0) * h2
    have z0 : 0 ≤ z := by have := a 0; linarith [this.1, this.2]
    rcases eq_or_lt_of_le z0 with q | q
    · refine ⟨0, fun _ => le_rfl, ?_⟩
      have : ∀ k : Fin 3, y k.succ = 0 := fun k => by have := a k; rw [← q] at this; linarith [this.1, this.2]
      funext k; simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      refine Fin.cases ?_ this k; rw [y0, ← q, mul_zero]
    · refine ⟨fun s => (z + s1 (s 0) * y 1) * (z + s1 (s 1) * y 2) * (z + s1 (s 2) * y 3) / (8 * z ^ 2), fun s => ?_, ?_⟩
      · have : ∀ (k : Fin 3) (t : Bool), 0 ≤ z + s1 t * y k.succ := fun k t => by have := a k; cases t <;> simp [s1] <;> linarith [this.1, this.2]
        exact div_nonneg (mul_nonneg (mul_nonneg (this 0 _) (this 1 _)) (this 2 _)) (by positivity)
      · have sm : ∀ f : (Fin 3 → Bool) → ℝ, ∑ s, f s = ∑ u, ∑ v, ∑ w, f ![u, v, w] := fun f => by
          rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Fintype.sum_unique]; congr 1
        funext k
        rw [Finset.sum_apply, sm]
        simp only [Pi.smul_apply, smul_eq_mul, bx_eq, Fintype.sum_bool]
        fin_cases k <;> simp [s1] <;> [rw [y0]; skip; skip; skip] <;> (field_simp; try ring)

/-! ## Fans -/
/-- EACH FAN IS A STRAIGHT FAMILY -/
theorem fan_str {S : Type} [TopologicalSpace S] [Nonempty S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {q : S → ∀ j, U j → EV 4} {c : J → S → EV 4} {Z : ∀ j, Φ j → U j → Prop}
    (h : Fan q c Z) (i0 : ∀ y j, Function.Injective (q y j)) (i1 : ∀ y j v, q y j v ≠ c j y) : Str q c Z := by
  classical
  obtain ⟨W, iW, K, w, e0, e, k1, k2, k3, k4, k5, k6⟩ := h
  obtain ⟨y0⟩ := ‹Nonempty S›
  have ei : ∀ j, Function.Injective (e j) := fun j u v h => i0 y0 j (by rw [← k5, ← k5, h])
  have en : ∀ j v, e j v ≠ e0 j := fun j v h => i1 y0 j v (by rw [← k5, ← k4, h])
  refine ⟨W, iW, K, W, iW, fun (i : W) (a : W → ℝ) => a i, w, e0, e, k1, fun i => ⟨∅, fun a b _ => rfl, fun t a _ => rfl⟩, k2, k3, ei, en, k6, fun y j A a ha => ?_⟩
  have : ∑ i, a.1 i • w y i = ∑ i ∈ insert (e0 j) (Finset.univ.image (e j)), a.1 i • w y i := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    by_cases q : a.1 i = 0
    · rw [q, zero_smul]
    · refine absurd ?_ hi
      rcases ha q with r | ⟨v, -, r⟩
      · rw [r]; exact Finset.mem_insert_self _ _
      · rw [← r]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  rw [this, Finset.sum_insert (by simp [en]), Finset.sum_image fun u _ v _ h => ei j h, k4]
  simp only [k5]

end PT4.Jq

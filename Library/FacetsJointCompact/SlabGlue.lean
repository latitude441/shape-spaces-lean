/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Slabs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The glue of many slabs at the same time.
`multi_glue`: induction on the set of the j that are done: glue one Q_j by `glue_pol2`. The vertices of the union that are on K_j are the vertices of C on K_j, because the form of K_j is > 0 at the new vertices of the other Q_i. The two positivity conditions of `glue_pol2` are the conditions above. `pol_sh`: the map is bijective with the inverse v -> v - (a.v)/(1 + a.d) d, and the pairing is multiplied by 1 + a.d.

Notes on the statements. One point y, any dimension m >= 3 of the space of the cone. No cited theorem.

=== STATEMENTS
* fac_vtx, pol_sh, multi_glue : The glue of many slabs at the same time.
-/

/-! # Facets joint compact: slab glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Jl

section

variable {m : ℕ} {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV m} {l : Φ → EV m}

theorem pol_via (P : Pol x l) {V' Φ' : Type} [Fintype V'] [Fintype Φ'] {x' : V' → EV m} {l' : Φ' → EV m} (h : V → V') (hb : Function.Bijective h) (k : Φ → Φ') (kb : Function.Bijective k) (hx : ∀ v, x' (h v) = x v) (hl : ∀ f, l' (k f) = l f) : Pol x' l' := by
  have := pol_reix P (Equiv.ofBijective h hb).symm (Equiv.ofBijective k kb).symm
  convert this using 1
  · funext v; rw [← hx]; exact congrArg x' ((Equiv.ofBijective h hb).apply_symm_apply v).symm
  · funext v; rw [← hl]; exact congrArg l' ((Equiv.ofBijective k kb).apply_symm_apply v).symm

/-- each facet has a vertex -/
theorem fac_vtx (hm : 2 ≤ m) (P : Pol x l) (f : Φ) : ∃ v, l f ⬝ᵥ x v = 0 := by
  by_contra q
  push Not at q
  have k : ∀ y : EV m, ∃ c : ℝ, y = c • l f := fun y => P.kf f y fun v hv => (q v hv).elim
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have n : i0 ≠ i1 := by simp [i0, i1]
  obtain ⟨c, hc⟩ := k (Pi.single i0 1)
  obtain ⟨c', hc'⟩ := k (Pi.single i1 1)
  have a0 : 1 = c * l f i0 := by simpa using congrFun hc i0
  have a1 : 0 = c * l f i1 := by simpa [n.symm] using congrFun hc i1
  have b1 : 1 = c' * l f i1 := by simpa using congrFun hc' i1
  rcases mul_eq_zero.1 a1.symm with r | r
  · rw [r, zero_mul] at a0; exact one_ne_zero a0
  · rw [r, mul_zero] at b1; exact one_ne_zero b1

/-! ## A map of rank one plus the identity -/
/-- v + (a.v) d -/
def sh (a d v : EV m) : EV m := v + (a ⬝ᵥ v) • d

/-- the forms -/
def sf (a d p : EV m) : EV m := (1 + a ⬝ᵥ d) • p - (p ⬝ᵥ d) • a

theorem sh_dot (a d p v : EV m) : sf a d p ⬝ᵥ sh a d v = (1 + a ⬝ᵥ d) * (p ⬝ᵥ v) := by
  simp only [sf, sh, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

theorem pol_sh (P : Pol x l) {a d : EV m} (h : 0 < 1 + a ⬝ᵥ d) : Pol (fun v => sh a d (x v)) fun f => sf a d (l f) := by
  let A : EV m ≃ₗ[ℝ] EV m :=
    { toFun := sh a d
      invFun := fun v => v - ((1 + a ⬝ᵥ d)⁻¹ * (a ⬝ᵥ v)) • d
      map_add' := fun u v => by simp only [sh, dotProduct_add, add_smul]; abel
      map_smul' := fun c v => by simp only [sh, dotProduct_smul, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply]
      left_inv := fun v => by
        simp only [sh, dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [add_sub_assoc, ← sub_smul]
        have : a ⬝ᵥ v - (1 + a ⬝ᵥ d)⁻¹ * (a ⬝ᵥ v + a ⬝ᵥ v * a ⬝ᵥ d) = 0 := by field_simp; ring
        rw [this, zero_smul, add_zero]
      right_inv := fun v => by
        simp only [sh, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [sub_add, ← sub_smul]
        have : (1 + a ⬝ᵥ d)⁻¹ * a ⬝ᵥ v - (a ⬝ᵥ v - (1 + a ⬝ᵥ d)⁻¹ * a ⬝ᵥ v * a ⬝ᵥ d) = 0 := by field_simp; ring
        rw [this, zero_smul, sub_zero] }
  have Q := pol_scale (pol_lin P A (fun p => (1 + a ⬝ᵥ d)⁻¹ • sf a d p) fun p q => by
    show _ ⬝ᵥ sh a d q = _
    rw [smul_dotProduct, sh_dot, smul_eq_mul, inv_mul_cancel_left₀ h.ne']) (k := fun _ => 1) (a := fun _ => 1 + a ⬝ᵥ d) (fun _ => one_pos) fun _ => h
  convert Q using 1
  · funext v; rw [one_smul]; rfl
  · funext f; rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

end

section

variable {m : ℕ} {W Φ J : Type} [Fintype W] [Fintype Φ] {Wj Φj : J → Type} [∀ j, Fintype (Wj j)] [∀ j, Fintype (Φj j)] (x : W → EV m) (l : Φ → EV m) (u : ∀ j, Wj j → EV m) (n : ∀ j, Φj j → EV m) (f : J → Φ) (t : ∀ j, Φj j)

def pV (T : Finset J) : W ⊕ (Σ j, Wj j) → Prop := Sum.elim (fun _ => True) fun w => w.1 ∈ T ∧ n w.1 (t w.1) ⬝ᵥ u w.1 w.2 ≠ 0

def pF (T : Finset J) : Φ ⊕ (Σ j, Φj j) → Prop := Sum.elim (fun k => ∀ j ∈ T, k ≠ f j) fun k => k.1 ∈ T ∧ k.2 ≠ t k.1

def xA : W ⊕ (Σ j, Wj j) → EV m := Sum.elim x fun w => u w.1 w.2

def lA : Φ ⊕ (Σ j, Φj j) → EV m := Sum.elim l fun k => n k.1 k.2

variable {x l u n f t}

theorem multi_glue (h3 : 3 ≤ m) [Fintype J] (P : Pol x l) (Q : ∀ j, Pol (u j) (n j)) (fi : Function.Injective f) (hf : ∀ j, ∃ r : ℝ, 0 < r ∧ n j (t j) = -(r • l (f j)))
    (k1 : ∀ j w, l (f j) ⬝ᵥ x w = 0 → ∃ w', n j (t j) ⬝ᵥ u j w' = 0 ∧ x w = u j w') (k2 : ∀ j w', n j (t j) ⬝ᵥ u j w' = 0 → ∃ w, l (f j) ⬝ᵥ x w = 0 ∧ u j w' = x w)
    (a : ∀ j k, k ≠ f j → ∀ w, n j (t j) ⬝ᵥ u j w ≠ 0 → 0 < l k ⬝ᵥ u j w) (b : ∀ j k, k ≠ t j → ∀ w, l (f j) ⬝ᵥ x w ≠ 0 → 0 < n j k ⬝ᵥ x w)
    (c : ∀ i j, i ≠ j → ∀ k, k ≠ t j → ∀ w, n i (t i) ⬝ᵥ u i w ≠ 0 → 0 < n j k ⬝ᵥ u i w) (T : Finset J) :
    ∀ (_ : Fintype {w // pV (W := W) u n t T w}) (_ : Fintype {k // pF (Φ := Φ) f t T k}), Pol (fun w : {w // pV (W := W) u n t T w} => xA x u w.1) fun k : {k // pF (Φ := Φ) f t T k} => lA l n k.1 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    refine pol_via P (fun w => ⟨.inl w, trivial⟩) ⟨fun a b h => Sum.inl.inj (congrArg Subtype.val h), ?_⟩ (fun k => ⟨.inl k, by simp [pF]⟩) ⟨fun a b h => Sum.inl.inj (congrArg Subtype.val h), ?_⟩ (fun _ => rfl) fun _ => rfl
    · rintro ⟨w | w, h⟩
      exacts [⟨w, rfl⟩, absurd h.1 (Finset.notMem_empty _)]
    · rintro ⟨w | w, h⟩
      exacts [⟨w, rfl⟩, absurd h.1 (Finset.notMem_empty _)]
  | insert j T hj ih =>
    intro _ _
    let _ : Fintype {w // pV (W := W) u n t T w} := Fintype.ofFinite _
    let _ : Fintype {k // pF (Φ := Φ) f t T k} := Fintype.ofFinite _
    have P1 := ih inferInstance inferInstance
    let F0 : {k // pF (Φ := Φ) f t T k} := ⟨.inl (f j), fun i hi h => hj (fi h ▸ hi)⟩
    obtain ⟨r, r0, hr⟩ := hf j
    have ne : ∀ i ∈ T, i ≠ j := fun i hi h => hj (h ▸ hi)
    have G := glue_pol2 P1 (Q j) (f0 := F0) (f0' := t j) r0 hr ?_ ?_ ?_ ?_ h3
    · refine pol_via G (Sum.elim (fun w => ⟨w.1, ?_⟩) fun w => ⟨.inr ⟨j, w.1⟩, Finset.mem_insert_self _ _, w.2⟩) ⟨?_, ?_⟩ (Sum.elim (fun k => ⟨k.1.1, ?_⟩) fun k => ⟨.inr ⟨j, k.1⟩, Finset.mem_insert_self _ _, k.2⟩) ⟨?_, ?_⟩ ?_ ?_
      · obtain ⟨w | w, h⟩ := w
        exacts [trivial, ⟨Finset.mem_insert_of_mem h.1, h.2⟩]
      · rintro (⟨w, h⟩ | w) (⟨w', h'⟩ | w') q
        · have e : w = w' := congrArg Subtype.val q
          exact congrArg Sum.inl (Subtype.ext e)
        · obtain rfl : w = _ := congrArg Subtype.val q
          exact absurd h.1 hj
        · obtain rfl : _ = w' := congrArg Subtype.val q
          exact absurd h'.1 hj
        · have := Sum.inr.inj (congrArg Subtype.val q)
          exact congrArg Sum.inr (Subtype.ext (eq_of_heq (Sigma.mk.inj this).2))
      · rintro ⟨w | ⟨i, w⟩, h⟩
        · exact ⟨.inl ⟨.inl w, trivial⟩, rfl⟩
        · rcases Finset.mem_insert.1 h.1 with e | e
          · obtain rfl : i = j := e
            exact ⟨.inr ⟨w, h.2⟩, rfl⟩
          · exact ⟨.inl ⟨.inr ⟨i, w⟩, e, h.2⟩, rfl⟩
      · obtain ⟨⟨k | k, h⟩, h'⟩ := k
        · intro i hi q
          rcases Finset.mem_insert.1 hi with e | e
          · subst e; exact h' (Subtype.ext (congrArg Sum.inl q))
          · exact h i e q
        · exact ⟨Finset.mem_insert_of_mem h.1, h.2⟩
      · rintro (⟨⟨w, h⟩, k⟩ | w) (⟨⟨w', h'⟩, k'⟩ | w') q
        · have e : w = w' := congrArg Subtype.val q
          exact congrArg Sum.inl (Subtype.ext (Subtype.ext e))
        · obtain rfl : w = _ := congrArg Subtype.val q
          exact absurd h.1 hj
        · obtain rfl : _ = w' := congrArg Subtype.val q
          exact absurd h'.1 hj
        · have := Sum.inr.inj (congrArg Subtype.val q)
          exact congrArg Sum.inr (Subtype.ext (eq_of_heq (Sigma.mk.inj this).2))
      · rintro ⟨w | ⟨i, w⟩, h⟩
        · exact ⟨.inl ⟨⟨.inl w, fun i hi => h i (Finset.mem_insert_of_mem hi)⟩, fun q => h j (Finset.mem_insert_self _ _) (Sum.inl.inj (congrArg Subtype.val q))⟩, rfl⟩
        · rcases Finset.mem_insert.1 h.1 with e | e
          · obtain rfl : i = j := e
            exact ⟨.inr ⟨w, h.2⟩, rfl⟩
          · exact ⟨.inl ⟨⟨.inr ⟨i, w⟩, e, h.2⟩, fun q => by cases congrArg Subtype.val q⟩, rfl⟩
      · rintro (w | w) <;> rfl
      · rintro (w | w) <;> rfl
    · rintro ⟨w | w, h⟩ q
      · obtain ⟨w', h1, h2⟩ := k1 j w q
        exact ⟨w', 1, one_pos, h1, by rw [one_smul]; exact h2⟩
      · exact absurd q (a w.1 (f j) (fun e => ne _ h.1 (fi e).symm) w.2 h.2).ne'
    · intro w' q
      obtain ⟨w, h1, h2⟩ := k2 j w' q
      exact ⟨⟨.inl w, trivial⟩, 1, one_pos, h1, by rw [one_smul]; exact h2⟩
    · rintro ⟨k | k, h⟩ q w hw
      · exact a j k (fun e => q (Subtype.ext (congrArg Sum.inl e))) w hw
      · exact c j k.1 (ne _ h.1).symm k.2 h.2 w hw
    · rintro k hk ⟨w | w, h⟩ hw
      · exact b j k hk w hw
      · exact c w.1 j (ne _ h.1) k hk w.2 h.2

end

end PT4.Jp

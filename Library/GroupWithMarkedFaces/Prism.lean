/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.StarSum

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

The vertices are (c, i) with c = bottom or top and i = 0, .., D. Each form has the value 0 or 1 at each vertex: one form is 0 on the bottom copy, one is 0 on the top copy, and the form "off i" is 1 at the two copies of i and 0 at the others. This is the table (p_tab).
p_comp. Let all forms be >= 0 at z and let t be the last coordinate of z. The D + 1 values w_i of the forms "off i" have the sum t, and the two values b_c of the other forms have the sum t. If t = 0, then z = 0. If not, z is the sum over (c, i) of b_c w_i / t times the vertex (c, i).
p_kv. A vector at which all forms of one vertex are 0 is a multiple of this vertex, because only one of the numbers w_i and only one of the two copies stay.
pHs. The facets at (c, i) are one copy and the D forms with an index other than i.

=== STATEMENTS
* p_pol : For D >= 1 the list of the vertices and the list of the forms are a double description of the cone over the prism over a D-simplex.
* p_tab : The table of the zeros of the forms at the vertices of the prism is the one described above.
* pHs : Each vertex of the prism is on exactly D + 1 facets.
-/

/-! # Group with marked faces: prism

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd PT4.Dma

open PT4.Fa (Reg.one Reg.zero)

variable {D : ℕ}

/-- the vertices of the prism over a simplex: a bottom or a top copy of the vertex i; the corner is (false, 0) -/
def pV (p : Bool × Fin (D + 1)) : EV (D + 2) := Fin.snoc (fun m : Fin (D + 1) => if m = 0 then (if p.1 = true then 1 else 0) else if m = p.2 then 1 else 0) 1

/-- its forms -/
def pL : Fin (D + 1) ⊕ Bool → EV (D + 2)
  | .inl m => eh D m
  | .inr false => ez D - eh D 0
  | .inr true => ez D - ∑ m, if m = 0 then 0 else eh D m

/-- the form that is zero on the copy β -/
def pB : Bool → Fin (D + 1) ⊕ Bool
  | false => .inl 0
  | true => .inr false

/-- the form that is zero off the vertex j -/
def pT (j : Fin (D + 1)) : Fin (D + 1) ⊕ Bool := if j = 0 then .inr true else .inl j

/-- the table -/
def pZ (f : Fin (D + 1) ⊕ Bool) (p : Bool × Fin (D + 1)) : Prop := match f with
  | .inl m => if m = 0 then p.1 = false else p.2 ≠ m
  | .inr false => p.1 = true
  | .inr true => p.2 ≠ 0

theorem eh_v (m : Fin (D + 1)) (p) : eh D m ⬝ᵥ pV p = if m = 0 then (if p.1 = true then 1 else 0) else if m = p.2 then 1 else 0 := by simp [eh, pV]

theorem ez_v (p : Bool × Fin (D + 1)) : ez D ⬝ᵥ pV p = 1 := by simp [ez, pV]

theorem pZ_B (β) (p : Bool × Fin (D + 1)) : pZ (pB β) p ↔ p.1 = β := by cases β <;> simp [pZ, pB]

theorem pZ_T (j) (p : Bool × Fin (D + 1)) : pZ (pT j) p ↔ p.2 ≠ j := by
  by_cases h : j = 0
  · subst h; simp [pZ, pT]
  · simp [pZ, pT, h]

theorem pZ_l {m : Fin (D + 1)} (h : m ≠ 0) (p : Bool × Fin (D + 1)) : pZ (.inl m) p ↔ p.2 ≠ m := by simp [pZ, h]

theorem pZ_0 (p : Bool × Fin (D + 1)) : pZ (.inl 0) p ↔ p.1 = false := by simp [pZ]

theorem p_all (f : Fin (D + 1) ⊕ Bool) : (∃ β, f = pB β) ∨ ∃ j, f = pT j := by
  rcases f with m | (_ | _)
  · by_cases h : m = 0
    · exact .inl ⟨false, by rw [h]; rfl⟩
    · exact .inr ⟨m, by simp [pT, h]⟩
  · exact .inl ⟨true, rfl⟩
  · exact .inr ⟨0, by simp [pT]⟩

theorem su_v (p : Bool × Fin (D + 1)) : (∑ m, if m = 0 then 0 else eh D m) ⬝ᵥ pV p = if p.2 = 0 then 0 else 1 := by
  rw [sum_dotProduct]
  have e : ∀ m : Fin (D + 1), (if m = 0 then (0 : EV (D + 2)) else eh D m) ⬝ᵥ pV p = if m = p.2 then (if p.2 = 0 then 0 else 1) else 0 := fun m => by
    by_cases h : m = 0
    · subst h; by_cases k : (0 : Fin (D + 1)) = p.2
      · simp [← k]
      · simp [k]
    · rw [ite_eq_right h, eh_v, ite_eq_right h]
      by_cases k : m = p.2
      · have : p.2 ≠ 0 := k ▸ h
        simp [k, this]
      · simp [k]
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_ite_eq' Finset.univ p.2 fun _ => if p.2 = 0 then (0 : ℝ) else 1]; simp

theorem p_val (f) (p : Bool × Fin (D + 1)) : pL f ⬝ᵥ pV p = 0 ∧ pZ f p ∨ pL f ⬝ᵥ pV p = 1 ∧ ¬ pZ f p := by
  rcases f with m | (_ | _)
  · rw [pL, eh_v]; unfold pZ
    by_cases h : m = 0
    · subst h; rcases h : p.1 <;> simp
    · by_cases k : m = p.2
      · right; simp [h, k.symm]
      · left; simp [h, k, Ne.symm k]
  · rw [pL, sub_dotProduct, ez_v, eh_v]; unfold pZ; rcases h : p.1 <;> simp
  · rw [pL, sub_dotProduct, ez_v, su_v]; unfold pZ
    by_cases k : p.2 = 0 <;> simp [k]

theorem p_nn (f) (p : Bool × Fin (D + 1)) : 0 ≤ pL f ⬝ᵥ pV p := by rcases p_val f p with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact zero_le_one

theorem p_tab (f) (p : Bool × Fin (D + 1)) : pL f ⬝ᵥ pV p = 0 ↔ pZ f p := by
  rcases p_val f p with ⟨h, k⟩ | ⟨h, k⟩
  · exact iff_of_true h k
  · exact iff_of_false (by rw [h]; exact one_ne_zero) k

/-- the forms at a vertex -/
def pH (p : Bool × Fin (D + 1)) (m : Fin (D + 1)) : Fin (D + 1) ⊕ Bool := if m = 0 then pB p.1 else pT (Equiv.swap 0 p.2 m)

theorem pBT (β) (j : Fin (D + 1)) : pB β ≠ pT j := by
  intro h
  have := (pZ_B β (β, j)).2 rfl
  rw [h, pZ_T] at this; exact this rfl

theorem pTi : Function.Injective (pT : Fin (D + 1) → _) := fun i j h => by
  by_contra k
  have := (pZ_T j (false, i)).2 k
  rw [← h, pZ_T] at this; exact this rfl

theorem pHi (p : Bool × Fin (D + 1)) : Function.Injective (pH p) := fun m m' h => by
  unfold pH at h
  split_ifs at h with a b b
  · rw [a, b]
  · exact absurd h (pBT _ _)
  · exact absurd h.symm (pBT _ _)
  · exact (Equiv.swap 0 p.2).injective (pTi h)

theorem pHs (p : Bool × Fin (D + 1)) (f) : pZ f p ↔ ∃ m, pH p m = f := by
  constructor
  · intro h
    rcases p_all f with ⟨β, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨0, by rw [(pZ_B _ _).1 h |>.symm]; simp [pH]⟩
    · have h := (pZ_T _ _).1 h
      refine ⟨Equiv.swap 0 p.2 j, ?_⟩
      have : Equiv.swap 0 p.2 j ≠ 0 := fun k => h (by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at k; exact k.symm)
      rw [pH, ite_eq_right this, Equiv.swap_apply_self]
  · rintro ⟨m, rfl⟩
    unfold pH; split_ifs with h
    · exact (pZ_B _ _).2 rfl
    · refine (pZ_T _ _).2 fun k => h ?_
      rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at k; exact k

theorem p_kv (p : Bool × Fin (D + 1)) (z : EV (D + 2)) (h : ∀ f, pZ f p → pL f ⬝ᵥ z = 0) : ∃ c : ℝ, z = c • pV p := by
  have eL : ∀ m, eh D m ⬝ᵥ z = z m.castSucc := fun m => by simp [eh]
  have eZ : ez D ⬝ᵥ z = z (Fin.last (D + 1)) := by simp [ez]
  have a : ∀ m : Fin (D + 1), m ≠ 0 → m ≠ p.2 → z m.castSucc = 0 := fun m h1 h2 => by
    have := h (.inl m) (by unfold pZ; simp [h1, Ne.symm h2]); rwa [pL, eL] at this
  refine ⟨z (Fin.last (D + 1)), ?_⟩
  funext i
  refine Fin.lastCases (by simp [pV]) (fun m => ?_) i
  simp only [pV, Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
  by_cases h1 : m = 0
  · subst h1; rw [ite_eq_left rfl]
    rcases k : p.1
    · have := h (.inl 0) (by unfold pZ; simp [k]); rw [pL, eL] at this; rw [this]; simp
    · have := h (.inr false) (by unfold pZ; exact k); rw [pL, sub_dotProduct, eL, eZ] at this; rw [ite_eq_left rfl, mul_one]; linarith
  · rw [ite_eq_right h1]
    by_cases h2 : m = p.2
    · rw [ite_eq_left h2, mul_one]
      have := h (.inr true) (by unfold pZ; exact fun q => h1 (h2.trans q))
      rw [pL, sub_dotProduct, eZ, sum_dotProduct, Finset.sum_eq_single m, ite_eq_right h1, eL] at this
      · linarith
      · intro m' _ hm
        by_cases q : m' = 0
        · simp [q]
        · rw [ite_eq_right q, eL]; exact a m' q fun k => hm (k.trans h2.symm)
      · simp
    · rw [ite_eq_right h2, mul_zero]; exact a m h1 h2

theorem p_comp (z : EV (D + 2)) (h : ∀ f, 0 ≤ pL f ⬝ᵥ z) : ∃ c : Bool × Fin (D + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i • pV i := by
  have eL : ∀ m, eh D m ⬝ᵥ z = z m.castSucc := fun m => by simp [eh]
  have eZ : ez D ⬝ᵥ z = z (Fin.last (D + 1)) := by simp [ez]
  obtain ⟨t, ht⟩ : ∃ t, t = z (Fin.last (D + 1)) := ⟨_, rfl⟩
  have z0 : ∀ m : Fin (D + 1), 0 ≤ z m.castSucc := fun m => by rw [← eL]; exact h (.inl m)
  have h1 : z (0 : Fin (D + 1)).castSucc ≤ t := by have := h (.inr false); rw [pL, sub_dotProduct, eL, eZ] at this; linarith
  let w' : Fin (D + 1) → ℝ := fun m => if m = 0 then 0 else z m.castSucc
  have w0' : ∀ m, 0 ≤ w' m := fun m => by simp only [w']; split_ifs; exacts [le_rfl, z0 m]
  have h2 : ∑ m, w' m ≤ t := by
    have := h (.inr true)
    rw [pL, sub_dotProduct, eZ, sum_dotProduct] at this
    have e : ∀ m, (if m = 0 then (0 : EV (D + 2)) else eh D m) ⬝ᵥ z = w' m := fun m => by simp only [w']; split_ifs; exacts [zero_dotProduct _, eL m]
    rw [Finset.sum_congr rfl fun m _ => e m] at this; linarith
  have t0 : 0 ≤ t := (z0 0).trans h1
  rcases eq_or_lt_of_le t0 with e | tp
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    simp only [zero_smul, Finset.sum_const_zero]
    funext i
    refine Fin.lastCases (by rw [← ht, ← e]; rfl) (fun m => ?_) i
    refine le_antisymm ?_ (z0 m)
    show _ ≤ (0 : ℝ)
    by_cases k : m = 0
    · rw [k, e]; exact h1
    · have := Finset.single_le_sum (f := w') (fun m _ => w0' m) (Finset.mem_univ m)
      have q : w' m = z m.castSucc := ite_eq_right k
      rw [← q, e]; exact this.trans h2
  let w : Fin (D + 1) → ℝ := fun m => if m = 0 then t - ∑ m, w' m else w' m
  have ww : ∀ m, m ≠ 0 → w m = z m.castSucc := fun m k => by simp only [w, w', ite_eq_right k]
  have wn : ∀ m, 0 ≤ w m := fun m => by simp only [w]; split_ifs; exacts [by linarith, w0' m]
  have ws : ∑ m, w m = t := by
    have : ∀ m, w m = (if m = 0 then t - ∑ m, w' m else 0) + w' m := fun m => by
      by_cases k : m = 0
      · have : w' m = 0 := ite_eq_left k
        simp only [w, ite_eq_left k, this, add_zero]
      · simp only [w, ite_eq_right k, zero_add]
    rw [Finset.sum_congr rfl fun m _ => this m, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (D + 1)) fun _ => t - ∑ m, w' m]; simp
  let β : Bool → ℝ := fun b => if b = true then z (0 : Fin (D + 1)).castSucc else t - z (0 : Fin (D + 1)).castSucc
  have βn : ∀ b, 0 ≤ β b := by rintro (_ | _); exacts [by show 0 ≤ t - _; linarith, z0 0]
  refine ⟨fun p => t⁻¹ * (β p.1 * w p.2), fun p => mul_nonneg (inv_nonneg.2 t0) (mul_nonneg (βn _) (wn _)), ?_⟩
  have sm : ∀ g : Bool × Fin (D + 1) → ℝ, ∑ p, t⁻¹ * (β p.1 * w p.2) * g p = t⁻¹ * ((t - z (0 : Fin (D + 1)).castSucc) * ∑ m, w m * g (false, m) + z (0 : Fin (D + 1)).castSucc * ∑ m, w m * g (true, m)) := fun g => by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_
    · show t⁻¹ * ((t - z (0 : Fin (D + 1)).castSucc) * w m) * g (false, m) = _; ring
    · show t⁻¹ * (z (0 : Fin (D + 1)).castSucc * w m) * g (true, m) = _; ring
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sm]
  refine Fin.lastCases ?_ (fun m => ?_) i
  · simp only [pV, Fin.snoc_last, mul_one, ws, ← ht]; field_simp; ring
  · simp only [pV, Fin.snoc_castSucc]
    by_cases k : m = 0
    · subst k
      simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero, mul_one, ws, zero_add]
      field_simp
    · simp only [ite_eq_right k]
      have : ∑ m', w m' * (if m = m' then (1 : ℝ) else 0) = z m.castSucc := by
        simp only [mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq Finset.univ m w]; simp [ww m k]
      rw [this]; field_simp; ring

theorem p_pol (hD : 1 ≤ D) : Pol (pV (D := D)) pL := by
  have hs : ∀ p : Bool × Fin (D + 1), ez D ⬝ᵥ pV p ≠ 0 := fun p => by rw [ez_v]; exact one_ne_zero
  have hz : ∀ (p : Bool × Fin (D + 1)) f, pL f ⬝ᵥ pV p = 0 ↔ ∃ m, pH p m = f := fun p f => (p_tab f p).trans (pHs p f)
  have kv : ∀ (p : Bool × Fin (D + 1)) z, (∀ m, pL (pH p m) ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • pV p := fun p z h => p_kv p z fun f hf => by obtain ⟨m, rfl⟩ := (pHs p f).1 hf; exact h m
  have ex : ∀ f : Fin (D + 1) ⊕ Bool, (∃ p m, pH p m = f) ∧ ∃ p, ¬ pZ f p := fun f => by
    rcases p_all f with ⟨β, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨⟨(β, 0), (pHs _ _).1 ((pZ_B _ _).2 rfl)⟩, (!β, 0), by rw [pZ_B]; cases β <;> simp⟩
    · have : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨i, hi⟩ := exists_ne j
      exact ⟨⟨(false, i), (pHs _ _).1 ((pZ_T _ _).2 hi)⟩, (false, j), by rw [pZ_T]; simp⟩
  refine ⟨p_nn, ⟨ez D, fun p => by rw [ez_v]; exact one_pos⟩, fun f => ?_, fun p y h => p_kv p y fun f hf => h f ((p_tab f p).2 hf), fun f y h => ?_, fun p q c h => ?_, fun f g c h => ?_, p_comp⟩
  · obtain ⟨-, p, hp⟩ := ex f
    rcases p_val f p with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h hp
    · exact ⟨p, by rw [h]; exact one_pos⟩
  · obtain ⟨⟨p, m, rfl⟩, -⟩ := ex f
    exact kf_simple (hv := pH p) p_nn p_comp (pHi p) (hz p) (kv p) (hs p) m y h
  · have c1 : c = 1 := by have := congrArg (ez D ⬝ᵥ ·) h; simp only [dotProduct_smul, ez_v, smul_eq_mul, mul_one] at this; exact this.symm
    rw [c1, one_smul] at h
    have e : ∀ f, pZ f q ↔ pZ f p := fun f => by rw [← p_tab, ← p_tab, h]
    refine Prod.ext ((pZ_B _ _).1 ((e (pB p.1)).2 ((pZ_B _ _).2 rfl))) ?_
    by_contra k
    exact (pZ_T _ _).1 ((e (pT q.2)).2 ((pZ_T _ _).2 (Ne.symm k))) rfl
  · obtain ⟨⟨p, m, rfl⟩, -⟩ := ex f
    exact jf_simple (hv := pH p) (pHi p) (hz p) (kv p) (hs p) h

end PT4.Gf

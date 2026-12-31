/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.PointsBeyond
public import Library.FacetsJointCompact.OneStepSlab

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The slab from D to K.
A point (t, z) with all forms >= 0: by `Bey.dec` z is in the cone of D, or z = z' + r w_A with z' in the cone of A and r <= t (form of A). A point (t, z') with 0 <= t <= phi(z') is a combination of the (0, x_v) and (1, x_v) (`Bey.low`). The other conditions of `Pol` are read from the table.

Notes on the statements. Here K has the factor 1, so (6.1) fails for the facets (A, E); No cited theorem.

=== STATEMENTS
* spol : The slab from D to K.
* low : a point of the part over D
-/

/-! # Facets joint compact: triangle slab

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.JqT

open PT4.Dm PT4.Jc PT4.Jp PT4.Fp PT4.Fdm

open PT4.Jl (up up_dot up_add up_smul up_inj up_eta Rdg tb T0 Tb Te Tb_dot T0_up Tb_up pol_lin pol_scale)

variable {V Φ : Type} [Fintype V] [Fintype Φ]

/-- the vertices of the slab from D to K, before the scaling -/
def sX (x : V → EV 4) (w : Φ → EV 4) : V ⊕ (V ⊕ Φ) → EV 5 := Sum.elim (fun v => up 0 (x v)) fun u => up 1 (kX x w u)

/-- its forms: the two ends, one for each facet A of D, one for each facet of K -/
def sL (Z : Φ → V → Prop) (l : Φ → EV 4) (w : Φ → EV 4) (φ : EV 4) : Bool ⊕ (Φ ⊕ Rg Z) → EV 5 :=
  Sum.elim (fun b => cond b (up (-1) φ) (up 1 0)) (Sum.elim (fun A => up (-(l A ⬝ᵥ w A)) (l A)) fun p => up 0 (kL Z l w p))

/-- its table -/
def sT (Z : Φ → V → Prop) : Bool ⊕ (Φ ⊕ Rg Z) → V ⊕ (V ⊕ Φ) → Prop
  | .inl false => Sum.elim (fun _ => True) fun _ => False
  | .inl true => Sum.elim (fun _ => False) fun _ => True
  | .inr (.inl A) => Sum.elim (fun v => Z A v) (Sum.elim (fun _ => False) fun C => C = A)
  | .inr (.inr p) => Sum.elim (fun v => kT Z p (.inl v)) (kT Z p)

variable {x : V → EV 4} {l : Φ → EV 4} {Z : Φ → V → Prop} {w : Φ → EV 4} {φ : EV 4}

theorem s0 (s : ℝ) (n : EV 4) (v : V) : up s n ⬝ᵥ sX x w (.inl v) = n ⬝ᵥ x v := by show up s n ⬝ᵥ up 0 (x v) = _; rw [up_dot]; simp

theorem s1 (s : ℝ) (n : EV 4) (u : V ⊕ Φ) : up s n ⬝ᵥ sX x w (.inr u) = s + n ⬝ᵥ kX x w u := by show up s n ⬝ᵥ up 1 (kX x w u) = _; rw [up_dot, mul_one]

namespace Bey

variable (H : Bey x l Z w φ)

include H

theorem sval (f) (u) : 0 ≤ sL Z l w φ f ⬝ᵥ sX x w u ∧ (sL Z l w φ f ⬝ᵥ sX x w u = 0 ↔ sT Z f u) := by
  rcases f with (_ | _) | A | p
  · show 0 ≤ up 1 0 ⬝ᵥ _ ∧ (up 1 0 ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [s0]; simp [sT]
    · rw [s1]; simp [sT]
  · show 0 ≤ up (-1) φ ⬝ᵥ _ ∧ (up (-1) φ ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [s0, H.h1]; simp [sT]
    · rw [s1, H.kph]; simp [sT]
  · show 0 ≤ up (-(l A ⬝ᵥ w A)) (l A) ⬝ᵥ _ ∧ (up (-(l A ⬝ᵥ w A)) (l A) ⬝ᵥ _ = 0 ↔ _)
    have a := H.ng A
    rcases u with v | v | C
    · rw [s0]; exact ⟨H.nn A v, H.tab A v⟩
    · rw [s1]
      have : 0 < -(l A ⬝ᵥ w A) + l A ⬝ᵥ kX x w (.inl v) := by have b : 0 ≤ l A ⬝ᵥ kX x w (.inl v) := H.nn A v; linarith
      exact ⟨this.le, iff_of_false this.ne' id⟩
    · rw [s1]
      by_cases h : C = A
      · subst h
        have : -(l C ⬝ᵥ w C) + l C ⬝ᵥ kX x w (.inr C) = 0 := neg_add_cancel _
        exact ⟨this.ge, iff_of_true this rfl⟩
      · have : 0 < -(l A ⬝ᵥ w A) + l A ⬝ᵥ kX x w (.inr C) := by have b : 0 < l A ⬝ᵥ kX x w (.inr C) := H.ps A C (Ne.symm h); linarith
        exact ⟨this.le, iff_of_false this.ne' h⟩
  · show 0 ≤ up 0 (kL Z l w p) ⬝ᵥ _ ∧ (up 0 (kL Z l w p) ⬝ᵥ _ = 0 ↔ _)
    rcases u with v | u
    · rw [s0]; exact H.kval p (.inl v)
    · rw [s1, zero_add]; exact H.kval p u

/-- a point of the part over D -/
theorem low {t : ℝ} {z : EV 4} (h : ∀ A, 0 ≤ l A ⬝ᵥ z) (t0 : 0 ≤ t) (t1 : t ≤ φ ⬝ᵥ z) : ∃ a b : V → ℝ, (∀ v, 0 ≤ a v) ∧ (∀ v, 0 ≤ b v) ∧ up t z = ∑ v, a v • up 0 (x v) + ∑ v, b v • up 1 (x v) := by
  obtain ⟨c, c0, hc⟩ := H.P.comp z h
  have e : φ ⬝ᵥ z = ∑ v, c v := by rw [hc, dotProduct_sum]; exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, H.h1, smul_eq_mul, mul_one]
  have us : ∀ (s : ℝ) (d : V → ℝ), ∑ v, d v • up s (x v) = up (s * ∑ v, d v) (∑ v, d v • x v) := fun s d => by
    funext i; rw [Finset.sum_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [PT4.Jl.up, Finset.mul_sum, mul_comm]
    · simp [PT4.Jl.up, Finset.sum_apply]
  rcases (t0.trans t1).eq_or_lt with k | k
  · have z0 : ∀ v, c v = 0 := fun v => (Finset.sum_eq_zero_iff_of_nonneg fun v _ => c0 v).1 (by rw [← e, ← k]) v (Finset.mem_univ v)
    have : t = 0 := le_antisymm (by rw [k]; exact t1) t0
    refine ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
    rw [us, us, hc, this]; simp only [z0, Pi.zero_apply]; simp [up_add]
  · set r := t / (φ ⬝ᵥ z) with hr
    have r0 : 0 ≤ r := div_nonneg t0 k.le
    have r1 : r ≤ 1 := (div_le_one k).2 t1
    refine ⟨fun v => (1 - r) * c v, fun v => r * c v, fun v => mul_nonneg (by linarith) (c0 v), fun v => mul_nonneg r0 (c0 v), ?_⟩
    rw [us, us, up_add]
    congr 1
    · rw [zero_mul, zero_add, one_mul, ← Finset.mul_sum, ← e, hr, div_mul_cancel₀ _ k.ne']
    · rw [← Finset.sum_add_distrib, hc]; exact Finset.sum_congr rfl fun v _ => by rw [← add_smul]; congr 1; ring

/-- **THE SLAB IS A POLYTOPE** -/
theorem spol [Fintype (Rg Z)] : Pol (sX x w) (sL Z l w φ) := by
  classical
  have nV : ∀ A : Φ, ∃ v, Z A v := fun A => by obtain ⟨v, hv⟩ := fac_vtx (by norm_num) H.P A; exact ⟨v, (H.tab _ _).1 hv⟩
  have ed : ∀ p : Rg Z, ∃ v, Z p.1.1 v ∧ Z p.1.2 v := fun p => by obtain ⟨a, b, -, h⟩ := edge2 H.P H.tab H.h1 p.2; exact ⟨a, (h a).2 (.inl rfl)⟩
  obtain ⟨v0⟩ : Nonempty V := by
    by_contra k; have := not_nonempty_iff.1 k
    have : (Pi.single 0 1 : EV 4) = 0 := spn0 H.P fun v => (k ⟨v⟩).elim
    have := congrFun this 0; simp at this
  have nz : ∀ f, ∃ u, 0 < sL Z l w φ f ⬝ᵥ sX x w u := by
    rintro ((_ | _) | A | p)
    · exact ⟨.inr (.inl v0), by show 0 < up 1 0 ⬝ᵥ _; rw [s1]; simp⟩
    · exact ⟨.inl v0, by show 0 < up (-1) φ ⬝ᵥ _; rw [s0, H.h1]; exact one_pos⟩
    · obtain ⟨v, hv⟩ := H.P.nz A; exact ⟨.inl v, by show 0 < up _ (l A) ⬝ᵥ _; rw [s0]; exact hv⟩
    · obtain ⟨v, hv⟩ := H.knz p; exact ⟨.inl v, by show 0 < up 0 _ ⬝ᵥ _; rw [s0]; exact hv⟩
  have fl : ∀ (n : EV 4) (s t : ℝ) (z : EV 4), up s n ⬝ᵥ up t z = s * t + n ⬝ᵥ z := fun n s t z => up_dot s t n z
  refine ⟨fun f u => (H.sval f u).1, ⟨up 0 φ, ?_⟩, nz, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (v | u)
    · rw [s0, H.h1]; exact one_pos
    · rw [s1, H.kph]; norm_num
  · -- vertices
    intro u y h
    have h' : ∀ f, sT Z f u → sL Z l w φ f ⬝ᵥ y = 0 := fun f k => h f ((H.sval f u).2.2 k)
    rw [← up_eta y] at h' ⊢
    set t := y 0; set z := Fin.tail y
    rcases u with v | u
    · have t0 : t = 0 := by have : up 1 0 ⬝ᵥ up t z = 0 := h' (.inl false) trivial; rw [fl] at this; simpa using this
      obtain ⟨c, hc⟩ := H.P.kv v z fun A hA => by
        have : up _ (l A) ⬝ᵥ up t z = 0 := h' (.inr (.inl A)) ((H.tab _ _).1 hA)
        rw [fl, t0, mul_zero, zero_add] at this; exact this
      exact ⟨c, by show _ = c • up 0 (x v); rw [up_smul, mul_zero, t0, hc]⟩
    · have t0 : -t + φ ⬝ᵥ z = 0 := by have : up (-1) φ ⬝ᵥ up t z = 0 := h' (.inl true) trivial; rw [fl] at this; linarith
      obtain ⟨c, hc⟩ := H.kkv u z fun p hp => by
        have : up 0 (kL Z l w p) ⬝ᵥ up t z = 0 := h' (.inr (.inr p)) hp
        rw [fl, zero_mul, zero_add] at this; exact this
      have : t = c := by rw [hc, dotProduct_smul, H.kph, smul_eq_mul, mul_one] at t0; linarith
      exact ⟨c, by show _ = c • up 1 (kX x w u); rw [up_smul, mul_one, this, hc]⟩
  · -- forms
    intro f y h
    have h' : ∀ u, sT Z f u → y ⬝ᵥ sX x w u = 0 := fun u k => h u ((H.sval f u).2.2 k)
    rw [← up_eta y] at h' ⊢
    set s := y 0; set n := Fin.tail y
    rcases f with (_ | _) | A | p
    · have : n = 0 := spn0 H.P fun v => by have := h' (.inl v) trivial; rwa [s0] at this
      exact ⟨s, by show _ = s • up 1 0; rw [up_smul, this]; simp⟩
    · have : n + s • φ = 0 := spn0 H.P fun v => by
        have := h' (.inr (.inl v)) trivial; rw [s1] at this
        rw [add_dotProduct, smul_dotProduct, H.h1, smul_eq_mul, mul_one, add_comm]; exact this
      exact ⟨-s, by show _ = (-s) • up (-1) φ; rw [up_smul, neg_smul, eq_neg_of_add_eq_zero_left this]; simp⟩
    · obtain ⟨c, hc⟩ := H.P.kf A n fun v hv => by have := h' (.inl v) ((H.tab _ _).1 hv); rwa [s0] at this
      have e : s + n ⬝ᵥ w A = 0 := by have := h' (.inr (.inr A)) rfl; rwa [s1] at this
      rw [hc, smul_dotProduct, smul_eq_mul] at e
      exact ⟨c, by show _ = c • up (-(l A ⬝ᵥ w A)) (l A); rw [up_smul, hc]; congr 1; linarith⟩
    · obtain ⟨v, hv⟩ := ed p
      have e1 : n ⬝ᵥ x v = 0 := by have := h' (.inl v) hv; rwa [s0] at this
      have e2 : s + n ⬝ᵥ x v = 0 := by have := h' (.inr (.inl v)) hv; rwa [s1] at this
      have e3 : s = 0 := by linarith
      obtain ⟨c, hc⟩ := H.kkf p n fun u hu => by have := h' (.inr u) hu; rwa [s1, e3, zero_add] at this
      exact ⟨c, by show _ = c • up 0 (kL Z l w p); rw [up_smul, mul_zero, e3, hc]⟩
  · -- different vertices
    intro u u' c h
    have ph : ∀ u, up 0 φ ⬝ᵥ sX x w u = 1 := by rintro (v | u); exacts [by rw [s0, H.h1], by rw [s1, H.kph, zero_add]]
    have c1 : c = 1 := by have := congrArg (up 0 φ ⬝ᵥ ·) h; simp only [dotProduct_smul, ph, smul_eq_mul, mul_one] at this; exact this.symm
    rw [c1, one_smul] at h
    rcases u with v | u <;> rcases u' with v' | u'
    · exact congrArg _ (H.P.iv v v' 1 (by rw [one_smul]; exact (up_inj (show up 0 (x v') = up 0 (x v) from h)).2))
    · exact absurd (up_inj (show up 1 (kX x w u') = up 0 (x v) from h)).1 one_ne_zero
    · exact absurd (up_inj (show up 0 (x v') = up 1 (kX x w u) from h)).1 zero_ne_one
    · exact congrArg _ (H.kiv u u' (up_inj (show up 1 (kX x w u') = up 1 (kX x w u) from h)).2)
  · -- different forms
    intro f g c h
    have c0 : c ≠ 0 := fun k => by obtain ⟨u, hu⟩ := nz g; rw [h, k, zero_smul, zero_dotProduct] at hu; exact lt_irrefl _ hu
    have z : ∀ u, sT Z g u ↔ sT Z f u := fun u => by rw [← (H.sval g u).2, ← (H.sval f u).2, h, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right c0]
    rcases f with (_ | _) | A | p <;> rcases g with (_ | _) | A' | p'
    · rfl
    · exact ((z (.inl v0)).2 trivial).elim
    · exact ((z (.inr (.inr A'))).1 rfl).elim
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inr (.inl v))).1 hv).elim
    · exact ((z (.inl v0)).1 trivial).elim
    · rfl
    · exact ((z (.inr (.inl v0))).2 trivial).elim
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inl v)).1 hv).elim
    · exact ((z (.inr (.inr A))).2 rfl).elim
    · exact ((z (.inr (.inl v0))).1 trivial).elim
    · have : A' = A := (z (.inr (.inr A'))).1 rfl
      rw [this]
    · obtain ⟨v, hv⟩ := ed p'; exact ((z (.inr (.inl v))).1 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inr (.inl v))).2 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inl v)).2 hv).elim
    · obtain ⟨v, hv⟩ := ed p; exact ((z (.inr (.inl v))).2 hv).elim
    · have k : kL Z l w p' = c • kL Z l w p := (up_inj (show up 0 (kL Z l w p') = up (c * 0) (c • kL Z l w p) by rw [← up_smul]; exact h)).2
      rw [H.kjf p p' c k]
  · -- the forms describe the cone
    intro y hy
    rw [← up_eta y] at hy ⊢
    set t := y 0; set z := Fin.tail y
    have t0 : 0 ≤ t := by have : 0 ≤ up 1 0 ⬝ᵥ up t z := hy (.inl false); rw [fl] at this; simpa using this
    have t1 : t ≤ φ ⬝ᵥ z := by have : 0 ≤ up (-1) φ ⬝ᵥ up t z := hy (.inl true); rw [fl] at this; linarith
    have hA : ∀ A, 0 ≤ -(l A ⬝ᵥ w A) * t + l A ⬝ᵥ z := fun A => by have : 0 ≤ up _ (l A) ⬝ᵥ up t z := hy (.inr (.inl A)); rwa [fl] at this
    have hp : ∀ p, 0 ≤ kL Z l w p ⬝ᵥ z := fun p => by have : 0 ≤ up 0 _ ⬝ᵥ up t z := hy (.inr (.inr p)); rwa [fl, zero_mul, zero_add] at this
    obtain k | ⟨A, r, z', r0, e, k, q⟩ := H.dec hp
    · obtain ⟨a, b, a0, b0, hab⟩ := H.low k t0 t1
      refine ⟨Sum.elim a (Sum.elim b 0), by rintro (v | v | A); exacts [a0 v, b0 v, le_rfl], ?_⟩
      rw [hab]; simp [sX, kX, Fintype.sum_sum_type]
    · have a := H.ng A
      have rt : r ≤ t := by
        have := hA A; rw [q] at this
        by_contra k; push Not at k; nlinarith
      obtain ⟨a', b, a0, b0, hab⟩ := H.low (t := t - r) k (by linarith) (by rw [e, dotProduct_add, dotProduct_smul, H.hw, smul_eq_mul, mul_one] at t1; linarith)
      refine ⟨Sum.elim a' (Sum.elim b (Pi.single A r)), ?_, ?_⟩
      · rintro (v | v | B)
        · exact a0 v
        · exact b0 v
        · show 0 ≤ (Pi.single A r : Φ → ℝ) B
          by_cases k : B = A
          · subst k; rw [Pi.single_eq_same]; exact r0.le
          · rw [Pi.single_eq_of_ne k]
      · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sX, kX]
        rw [Finset.sum_eq_single A (fun B _ k => by rw [Pi.single_eq_of_ne k, zero_smul]) fun k => (k (Finset.mem_univ _)).elim, Pi.single_eq_same, ← add_assoc, ← hab, up_smul, up_add, e]
        congr 1; ring

end Bey

end PT4.JqT

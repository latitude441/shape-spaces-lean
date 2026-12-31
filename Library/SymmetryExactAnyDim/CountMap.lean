/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.HostFacts
public import Library.FacetFamilyNameless.Same
public import Library.FacetFamilyNameless.Sym

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The linear map of a host on the columns, known at the base names only.
That; the equation is used there at columns and at the filler caps cD only.

Notes on the statements. No cited theorem.

=== STATEMENTS
* same_linB, no_mirrorC : The linear map of a host on the columns, known at the base names only.
-/

/-! # Symmetry exact any dim: count map

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Nls PT4.Ng

open PT4.Cls (VV Qc gv)

namespace PT4.Syd.Ln

open PT4.Fw

section

variable {ι W : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell} {z z' : W → Fin 5 → ℝ}

variable {σ : VV ι N1 M1 c ⊕ W ≃ VV ι N1 M1 c ⊕ W} {Φ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)} {l : VV ι N1 M1 c ⊕ W → ℝ}

theorem colsB [Fintype ι] [Fintype W] (hA : Wk N1 X C) (hA' : Wk N1 X' C') (h : X.card = c) (h' : X'.card = c) (nz : ∀ w, ¬ (z' w 3 = 0 ∧ z' w 4 = 0)) (F0 : ZMod (N1 + c + 100 + 1) → VV ι N1 M1 c ⊕ W) (Fi : Function.Injective F0)
    {l0 : ZMod (N1 + c + 100 + 1) → ℝ} (hl : ∀ v, 0 < l0 v)
    (H3 : ∀ t, Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) 3 = l0 t * gw N1 M1 c X' C' z' (F0 t) 3) (H4 : ∀ t, Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) 4 = l0 t * gw N1 M1 c X' C' z' (F0 t) 4)
    (big : 2 * (9 * (M1 + 101) + Fintype.card ι + Fintype.card W) + 1000 ≤ N1) (t : ZMod (N1 + c + 100 + 1)) :
    ∃ t', F0 t = .inl (.inl t') := by
  classical
  let u : YW ι W N1 M1 c → ℝ := fun y => gw N1 M1 c X' C' z' (nc y) 3
  let v : YW ι W N1 M1 c → ℝ := fun y => gw N1 M1 c X' C' z' (nc y) 4
  obtain ⟨e, he⟩ := shear u v (by
    rintro (y | w)
    · exact fun q => gv4_ne hA' y q.2
    · exact nz w)
  let asc : VV ι N1 M1 c ⊕ W ≃ ZMod (N1 + c + 100 + 1) ⊕ YW ι W N1 M1 c := Equiv.sumAssoc _ _ _
  have a1 : ∀ x t', asc x = .inl t' → x = .inl (.inl t') := fun x t' q => by rw [← asc.symm_apply_apply x, q]; rfl
  have a2 : ∀ x y, asc x = .inr y → x = nc y := fun x y q => by rw [← asc.symm_apply_apply x, q]; rcases y with y | w <;> rfl
  have par : ∀ y y', u y * (v y' + e * u y') = u y' * (v y + e * u y) ↔ u y * v y' = u y' * v y := fun y y' => ⟨fun q => by linear_combination q, fun q => by linear_combination q⟩
  suffices q : ∃ t', asc (F0 t) = .inl t' by
    obtain ⟨t', ht'⟩ := q
    exact ⟨t', a1 _ _ ht'⟩
  refine toCols (R := RR ι M1 ⊕ W) (Y := YW ι W N1 M1 c) (fun t => side (N1 + c + 100 + 1) (col N1 X) t.val) (fun ψ hψ S hS => two (colu_c hA h) ψ hψ S hS)
    (LinearMap.proj 3 ∘ₗ Φ ∘ₗ em) (LinearMap.proj 4 ∘ₗ Φ ∘ₗ em + e • (LinearMap.proj 3 ∘ₗ Φ ∘ₗ em)) (fun t => asc (F0 t)) (fun a b q => Fi (asc.injective q)) l0 (fun t => (hl _).ne')
    u (fun y => v y + e * u y) he ?_ ?_
    (Sum.elim (fun y => Sum.map Sum.inl id (key y)) fun w => .inl (.inr w)) ?_ (Sum.elim (fun y => Sum.map Sum.inl id (half y)) fun w => .inl (.inr w)) ?_ ?_ (by rw [Fintype.card_sum, card_RR]; omega) t
  · intro t t' q
    have k3 := H3 t; have k4 := H4 t
    rw [a1 _ _ q] at k3 k4
    have k3 : Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) 3 = 0 := k3.trans (mul_zero _)
    have k4 : Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) 4 = 0 := k4.trans (mul_zero _)
    refine ⟨k3, ?_⟩
    show Φ (em _) 4 + e * Φ (em _) 3 = 0
    rw [k3, k4]; ring
  · intro t y q
    have k3 := H3 t; have k4 := H4 t
    rw [a2 _ _ q] at k3 k4
    refine ⟨k3, ?_⟩
    show Φ (em _) 4 + e * Φ (em _) 3 = _
    rw [k3, k4]; ring
  · rintro (y | w) (y' | w') q
    · refine (par _ _).2 (key_par h' y y' ?_)
      exact Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩ q
    · simp only [Sum.elim_inl, Sum.elim_inr] at q
      rcases k : key y with r | r <;> simp [k] at q
    · simp only [Sum.elim_inl, Sum.elim_inr] at q
      rcases k : key y' with r | r <;> simp [k] at q
    · simp only [Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at q
      rw [q]
  · rintro (y | w) i q
    · refine half_bd y i ?_
      simp only [Sum.elim_inl] at q
      rcases k : half y with r | r <;> simp [k] at q
      rw [q]
    · simp at q
  · rintro (y | w) (y' | w') p q
    · refine congrArg _ (half_par h' y y' ((par _ _).1 p) ?_)
      exact Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩ q
    · simp only [Sum.elim_inl, Sum.elim_inr] at q
      rcases k : half y with r | r <;> simp [k] at q
    · simp only [Sum.elim_inl, Sum.elim_inr] at q
      rcases k : half y' with r | r <;> simp [k] at q
    · simp only [Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at q
      rw [q]

/-- step (B) -/
theorem thirdB [Fintype ι] [Fintype W] (hA' : Wk N1 X' C') (h' : X'.card = c) (hl : ∀ v, 0 < l v)
    (H : ∀ v, Φ (gv N1 M1 c X C v) = l (.inl v) • gw N1 M1 c X' C' z' (σ (.inl v))) (big : 3 * (9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3) + 4 ≤ N1)
    (hr : ∀ y : YW ι W N1 M1 c, ∃ y', σ (nc y) = nc y') (z3 : ∀ w, Φ (em w) 3 = 0) (z4 : ∀ w, Φ (em w) 4 = 0) :
    Φ (em ![1, 0, 0]) 2 = 0 ∧ Φ (em ![0, 1, 0]) 2 = 0 := by
  classical
  let J := 9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3
  have ex : ∀ j, j ∈ Finset.Icc 1 J → ∃ (y : YW ι W N1 M1 c) (m : ℝ), m ≠ 0 ∧ Φ (PT4.Nls.cv M1 j) = m • gw N1 M1 c X' C' z' (nc y) ∧ ∀ o, σ (nc (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))) = nc y := by
    intro j hj
    have b := Finset.mem_Icc.1 hj
    have hj4 : 3 * j + 4 ≤ N1 := by simp only [J] at b; omega
    have o : (Ix0.cD (3 * j)).Ok N1 M1 c := by simp only [Ix0.Ok]; omega
    obtain ⟨y, hy⟩ := hr (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))
    refine ⟨y, l (nc (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))), (hl _).ne', ?_, fun _ => hy⟩
    rw [← hy]; exact (congrArg Φ (cv_eq o hj4).symm).trans (H _)
  choose! y m hm hy hs using ex
  have inj : Set.InjOn y (Finset.Icc 1 J : Finset ℕ) := by
    intro a ha b hb e
    have ba := Finset.mem_Icc.1 ha
    have bb := Finset.mem_Icc.1 hb
    have oa : (Ix0.cD (3 * a)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have ob : (Ix0.cD (3 * b)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have k := nc_inj (σ.injective ((hs a ha oa).trans ((congrArg nc e).trans (hs b hb ob).symm)))
    simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Ix0.cD.injEq] at k
    omega
  have cG : 2 < ((Finset.Icc 1 J).filter fun j => Gw N1 M1 c X' (y j)).card := by
    have a := bad2 hA' h' ((Finset.Icc 1 J).filter fun j => ¬ Gw N1 M1 c X' (y j)) y (fun a ha b hb e => inj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 e) (fun j hj => (Finset.mem_filter.1 hj).2)
    have b := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 J) (fun j => Gw N1 M1 c X' (y j))
    rw [Nat.card_Icc] at b
    simp only [J] at a b ⊢
    omega
  have df : ∀ (i j : ℕ) (k : Fin 5), Φ (PT4.Nls.cv M1 i) k - Φ (PT4.Nls.cv M1 j) k = ((3 * (i : ℝ) + 1 / 2) ^ 2 - (3 * (j : ℝ) + 1 / 2) ^ 2) / 2 * Φ (em ![1, 0, 0]) k - ((3 * (i : ℝ) + 1 / 2) - (3 * (j : ℝ) + 1 / 2)) * Φ (em ![0, 1, 0]) k := by
    intro i j k
    have e := congrFun (congrArg Φ (cv_sub M1 i j)) k
    rw [map_sub, map_sub, map_smul, map_smul] at e
    exact e
  have eq : ∀ i ∈ (Finset.Icc 1 J).filter (fun j => Gw N1 M1 c X' (y j)), ∀ j ∈ (Finset.Icc 1 J).filter (fun j => Gw N1 M1 c X' (y j)), Φ (PT4.Nls.cv M1 i) 2 = Φ (PT4.Nls.cv M1 j) 2 := by
    intro i hi j hj
    obtain ⟨hi, yi, ei, gi⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, yj, ej, gj⟩ := Finset.mem_filter.1 hj
    have hyi : Φ (PT4.Nls.cv M1 i) = m i • gv N1 M1 c X' C' (.inr yi) := by rw [hy i hi, ei]; rfl
    have hyj : Φ (PT4.Nls.cv M1 j) = m j • gv N1 M1 c X' C' (.inr yj) := by rw [hy j hj, ej]; rfl
    have d3 := df i j 3
    have d4 := df i j 4
    rw [z3, z3] at d3
    rw [z4, z4] at d4
    rw [hyi, hyj] at d3 d4 ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at d3 d4 ⊢
    have q : gv N1 M1 c X' C' (.inr yi) 3 * gv N1 M1 c X' C' (.inr yj) 4 = gv N1 M1 c X' C' (.inr yj) 3 * gv N1 M1 c X' C' (.inr yi) 4 := by
      apply mul_left_cancel₀ (mul_ne_zero (hm i hi) (hm j hj))
      linear_combination (m j * gv N1 M1 c X' C' (.inr yj) 4) * d3 - (m j * gv N1 M1 c X' C' (.inr yj) 3) * d4
    obtain ⟨a, b⟩ := good_eq h' gi gj q
    rw [b] at d4
    have : m i = m j := by
      apply mul_right_cancel₀ (gv4_ne hA' yj)
      linear_combination d4
    rw [a, this]
  obtain ⟨a, ha, b, hb, d, hd, e1, e2, e3⟩ := Finset.two_lt_card.1 cG
  exact tang (g := fun j => Φ (PT4.Nls.cv M1 j) 2) e1 e2 e3 (fun i j => df i j 2) (eq a ha b hb) (eq a ha d hd)

/-- A LINEAR MAP THAT PERMUTES THE VERTEX RAYS OF TWO SYSTEMS WITH FURTHER VECTORS IS, ON THE COLUMN SIDES, A FACTOR TIMES THE IDENTITY (then the further columns are the same) or a factor times the reflection -/
theorem same_linB [Fintype ι] [Fintype W] (hA : Wk N1 X C) (hA' : Wk N1 X' C') (h : X.card = c) (h' : X'.card = c)
    (big : 3 * (9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3) + 1000 ≤ N1) (Φi : ∀ w, Φ (em w) = 0 → em w = 0) (hl : ∀ v, 0 < l v) (hc : ∀ t, ∃ t', σ (.inl (.inl t)) = .inl (.inl t'))
    (H : ∀ v, Φ (gv N1 M1 c X C v) = l (.inl v) • gw N1 M1 c X' C' z' (σ (.inl v))) :
    ∃ κ : ℝ, κ ≠ 0 ∧ Φ (em ![0, 0, 1]) 2 = κ ∧ Φ (em ![1, 0, 0]) 2 = 0 ∧ Φ (em ![0, 1, 0]) 2 = 0 ∧ (∀ w, Φ (em w) 3 = 0) ∧ (∀ w, Φ (em w) 4 = 0) ∧
      ((X = X' ∧ ∀ w, Φ (em w) = κ • em w) ∨ ∀ x ∈ X, (N1 : ℝ) + 100 - x ∈ X') := by

  have hr := rest hc
  have cu := colu_c hA h
  have cu' := colu_c hA' h'
  choose τ hτ using hc
  have Hc : ∀ t, Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) = l (.inl (.inl t)) • em (side (N1 + c + 100 + 1) (col N1 X') (τ t).val) := fun t => by
    have k := H (.inl t); rw [hτ] at k; exact k
  have zz : ∀ k : Fin 5, (∀ w, em w k = 0) → ∀ w, Φ (em w) k = 0 := by
    intro k hk w
    have : (LinearMap.proj k ∘ₗ Φ ∘ₗ em : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 0 := by
      by_contra q
      have a := two cu _ q Finset.univ (fun t _ => by
        show Φ (em (side (N1 + c + 100 + 1) (col N1 X) t.val)) k = 0
        rw [Hc, Pi.smul_apply, hk, smul_zero])
      rw [Finset.card_univ, ZMod.card] at a
      omega
    exact congrFun (congrArg DFunLike.coe this) w
  have z3 := zz 3 (fun w => rfl)
  have z4 := zz 4 (fun w => rfl)
  obtain ⟨t0, t1⟩ := thirdB (C := C) (X := X) hA' h' hl H (by omega) hr z3 z4
  -- the map in coordinates
  have ex : ∀ (a b d : ℝ) (k : Fin 5), Φ (em ![a, b, d]) k = a * Φ (em ![1, 0, 0]) k + b * Φ (em ![0, 1, 0]) k + d * Φ (em ![0, 0, 1]) k := by
    intro a b d k
    have : em ![a, b, d] = a • em ![1, 0, 0] + b • em ![0, 1, 0] + d • em ![0, 0, 1] := by ext i; fin_cases i <;> simp [PT4.Nls.em]
    rw [this, map_add, map_add, map_smul, map_smul, map_smul]; rfl
  set κ := Φ (em ![0, 0, 1]) 2 with hκ
  have eqs : ∀ t : ZMod (N1 + c + 100 + 1), ep (N1 + c + 100 + 1) t.val * κ = l (.inl (.inl t)) * ep (N1 + c + 100 + 1) (τ t).val ∧
      ep (N1 + c + 100 + 1) t.val * (pp (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![1, 0, 0]) 0 - qq (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![0, 1, 0]) 0 + Φ (em ![0, 0, 1]) 0) = l (.inl (.inl t)) * (ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val) ∧
      ep (N1 + c + 100 + 1) t.val * (pp (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![1, 0, 0]) 1 - qq (N1 + c + 100 + 1) (col N1 X) t.val * Φ (em ![0, 1, 0]) 1 + Φ (em ![0, 0, 1]) 1) = l (.inl (.inl t)) * -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val) := by
    intro t
    have k := Hc t
    rw [side_eq, side_eq] at k
    have k0 := congrFun k 0; have k1 := congrFun k 1; have k2 := congrFun k 2
    rw [ex] at k0 k1 k2
    rw [t0, t1] at k2
    refine ⟨?_, ?_, ?_⟩
    · have : (l (.inl (.inl t)) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 2 = l (.inl (.inl t)) * ep (N1 + c + 100 + 1) (τ t).val := rfl
      rw [this] at k2; linear_combination k2
    · have : (l (.inl (.inl t)) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 0 = l (.inl (.inl t)) * (ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val) := rfl
      rw [this] at k0; linear_combination k0
    · have : (l (.inl (.inl t)) • em ![ep (N1 + c + 100 + 1) (τ t).val * pp (N1 + c + 100 + 1) (col N1 X') (τ t).val, -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val), ep (N1 + c + 100 + 1) (τ t).val]) 1 = l (.inl (.inl t)) * -(ep (N1 + c + 100 + 1) (τ t).val * qq (N1 + c + 100 + 1) (col N1 X') (τ t).val) := rfl
      rw [this] at k1; linear_combination k1
  have en : ∀ t, ep (N1 + c + 100 + 1) t ≠ 0 := fun t => by rcases ep_sq (N1 + c + 100 + 1) t with k | k <;> rw [k] <;> norm_num
  have κn : κ ≠ 0 := by
    intro q
    have k := (eqs 0).1
    rw [q, mul_zero] at k
    exact mul_ne_zero (hl _).ne' (en _) k.symm
  have vn : ∀ t : ℕ, t < (N1 + c + 100 + 1) → ((t : ℕ) : ZMod (N1 + c + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
  refine ⟨κ, κn, rfl, t0, t1, z3, z4, ?_⟩
  refine (plane3 cu cu' (by have : (0 : ℝ) ≤ N1 := Nat.cast_nonneg _; linarith) (h.trans h'.symm) (by omega) (fun t => (τ (t : ZMod (N1 + c + 100 + 1))).val) (fun t _ => ZMod.val_lt _) ?_
    (A0 := Φ (em ![0, 0, 1]) 0 / κ) (A1 := Φ (em ![1, 0, 0]) 0 / κ) (A2 := -(Φ (em ![0, 1, 0]) 0 / κ)) (B0 := -(Φ (em ![0, 0, 1]) 1 / κ)) (B1 := -(Φ (em ![1, 0, 0]) 1 / κ)) (B2 := Φ (em ![0, 1, 0]) 1 / κ) ?_ ?_).imp (fun q => ?_) fun q => q.2.2.2.2.2.2
  · intro a b ha hb e
    have e1 := ZMod.val_injective (N1 + c + 100 + 1) e
    have e2 : σ (.inl (.inl (a : ZMod (N1 + c + 100 + 1)))) = σ (.inl (.inl (b : ZMod (N1 + c + 100 + 1)))) := by rw [hτ, hτ, e1]
    have e3 := congrArg ZMod.val (Sum.inl_injective (Sum.inl_injective (σ.injective e2)))
    rwa [vn a ha, vn b hb] at e3
  · rintro ⟨q0, q1⟩
    have r0 : Φ (em ![1, 0, 0]) 0 = 0 := (div_eq_zero_iff.1 q0).resolve_right κn
    have r1 : Φ (em ![1, 0, 0]) 1 = 0 := (div_eq_zero_iff.1 (neg_eq_zero.1 q1)).resolve_right κn
    have r : Φ (em ![1, 0, 0]) = 0 := by
      ext i; fin_cases i
      · exact r0
      · exact r1
      · exact t0
      · exact z3 _
      · exact z4 _
    have r' := Φi _ r
    have := congrFun r' 0
    simp [PT4.Nls.em] at this
  · intro t ht
    obtain ⟨k2, k0, k1⟩ := eqs (t : ZMod (N1 + c + 100 + 1))
    rw [vn t ht] at k0 k1 k2
    constructor
    · show pp (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val = _
      apply mul_left_cancel₀ (mul_ne_zero (en t) κn)
      field_simp
      linear_combination (pp (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val) * k2 - k0
    · show qq (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val = _
      apply mul_left_cancel₀ (mul_ne_zero (en t) κn)
      field_simp
      linear_combination (qq (N1 + c + 100 + 1) (col N1 X') (τ (t : ZMod (N1 + c + 100 + 1))).val) * k2 + k1
  · obtain ⟨a0, a1, a2, b0, b1, b2, e⟩ := q
    refine ⟨e, fun w => ?_⟩
    have u0 := (div_eq_zero_iff.1 a0).resolve_right κn
    have u1 := (div_eq_one_iff_eq κn).1 a1
    have u2 := (div_eq_zero_iff.1 (neg_eq_zero.1 a2)).resolve_right κn
    have w0 := (div_eq_zero_iff.1 (neg_eq_zero.1 b0)).resolve_right κn
    have w1 := (div_eq_zero_iff.1 (neg_eq_zero.1 b1)).resolve_right κn
    have w2 := (div_eq_one_iff_eq κn).1 b2
    have ew : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [ew]
    ext i
    rw [ex]
    fin_cases i
    · show _ * Φ (em ![1, 0, 0]) 0 + _ * Φ (em ![0, 1, 0]) 0 + _ * Φ (em ![0, 0, 1]) 0 = κ * w 0
      rw [u0, u1, u2]; ring
    · show _ * Φ (em ![1, 0, 0]) 1 + _ * Φ (em ![0, 1, 0]) 1 + _ * Φ (em ![0, 0, 1]) 1 = κ * w 1
      rw [w0, w1, w2]; ring
    · show _ * Φ (em ![1, 0, 0]) 2 + _ * Φ (em ![0, 1, 0]) 2 + _ * Φ (em ![0, 0, 1]) 2 = κ * w 2
      rw [t0, t1]; ring
    · show _ * Φ (em ![1, 0, 0]) 3 + _ * Φ (em ![0, 1, 0]) 3 + _ * Φ (em ![0, 0, 1]) 3 = κ * 0
      rw [z3, z3, z3]; ring
    · show _ * Φ (em ![1, 0, 0]) 4 + _ * Φ (em ![0, 1, 0]) 4 + _ * Φ (em ![0, 0, 1]) 4 = κ * 0
      rw [z4, z4, z4]; ring

/-- (4): the reflection of the rows is excluded -/
theorem no_mirrorC {z : W → Fin 5 → ℝ} [Fintype ι] [Fintype W] (hM : 86 ≤ M1) (hA : Wk N1 X C') (h : X.card = c) (big : 3 * (9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3) + 1000 ≤ N1)
    (H : ∀ v, Φ (gv N1 M1 c X C v) = l (.inl v) • gw N1 M1 c X C' z (σ (.inl v))) (hr : ∀ y : YW ι W N1 M1 c, ∃ y', σ (nc y) = nc y') {κ : ℝ} (κ0 : 0 < κ)
    (m3 : ∀ e, Φ e 3 = -κ * (e 3 + 2 * (M1 + 100) * e 4)) (m4 : ∀ e, Φ e 4 = κ * e 4) : False := by
  classical
  let J := 9 * (M1 + 101) + Fintype.card ι + Fintype.card W + 5 * (4 * c + 2) + 3
  have ex : ∀ j, j ∈ Finset.Icc 1 J → ∃ (y : YW ι W N1 M1 c) (m : ℝ), Φ (PT4.Nls.cv M1 j) = m • gw N1 M1 c X C' z (nc y) ∧ ∀ o, σ (nc (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))) = nc y := by
    intro j hj
    have b := Finset.mem_Icc.1 hj
    have hj4 : 3 * j + 4 ≤ N1 := by simp only [J] at b; omega
    have o : (Ix0.cD (3 * j)).Ok N1 M1 c := by simp only [Ix0.Ok]; omega
    obtain ⟨y, hy⟩ := hr (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))
    exact ⟨y, l (nc (.inl (.inr (.inr ⟨.cD (3 * j), o⟩)))), by rw [← hy]; exact (congrArg Φ (cv_eq o hj4).symm).trans (H _), fun _ => hy⟩
  choose! y m hy hs using ex
  have inj : Set.InjOn y (Finset.Icc 1 J : Finset ℕ) := by
    intro a ha b hb e
    have ba := Finset.mem_Icc.1 ha
    have bb := Finset.mem_Icc.1 hb
    have oa : (Ix0.cD (3 * a)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have ob : (Ix0.cD (3 * b)).Ok N1 M1 c := by simp only [Ix0.Ok, J] at *; omega
    have k := nc_inj (σ.injective ((hs a ha oa).trans ((congrArg nc e).trans (hs b hb ob).symm)))
    simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Ix0.cD.injEq] at k
    omega
  obtain ⟨j, hj, y0, e0, d, p, e1, e2', -⟩ : ∃ j ∈ Finset.Icc 1 J, Gw N1 M1 c X (y j) := by
    by_contra k
    push Not at k
    have a := bad2 hA h (Finset.Icc 1 J) y inj k
    rw [Nat.card_Icc] at a
    simp only [J] at a; omega
  have hyj : Φ (PT4.Nls.cv M1 j) = m j • gv N1 M1 c X C' (.inr (.inr (.inr d))) := by rw [hy j hj, e0, e1]; rfl
  have a3 := congrFun hyj 3
  have a4 := congrFun hyj 4
  rw [m3] at a3
  rw [m4] at a4
  simp only [Pi.smul_apply, smul_eq_mul] at a3 a4
  rw [gv3] at a3
  rw [gv4] at a4
  have v3 : PT4.Nls.cv M1 j 3 = -2 * (M1 + 15) := by simp [PT4.Nls.cv, eD, Ell.vec]
  have v4 : PT4.Nls.cv M1 j 4 = 1 := by simp [PT4.Nls.cv, eD, Ell.vec]
  rw [v3, v4] at a3
  rw [v4] at a4
  have ce := cen (N1 := N1) (M1 := M1) (X := X) d.1 (by rw [e2']; rfl)
  rw [h] at ce
  have E : (e2 N1 M1 c d.1 : ℝ) = 170 := by
    rw [← ce]
    apply mul_left_cancel₀ κ0.ne'
    have : m j * (cap0 N1 M1 X d.1).mu = κ := by linarith
    linear_combination a3 - 2 * (cap0 N1 M1 X d.1).d * this
  have E' : e2 N1 M1 c d.1 = 170 := by exact_mod_cast E
  have := (e2_bd (N1 := N1) (M1 := M1) c d.1 (by rw [e2']; rfl)).1
  omega

end

end PT4.Syd.Ln

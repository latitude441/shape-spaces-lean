/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Neighbours
public import Library.TwoFacetsJoint.GeneralCut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE RIGID CLAUSE FOR k COPIES FROM PROPERTIES OF ONE HOST. `rig_of`: a host family with the properties `One` for the number L >= B + k |R|, L < n, satisfies RigC for B further vectors and k copies.
WORDS. x y: the vertices of the host of the state y; h, p: the old facet forms, f: the hidden ones. c: names of the n columns; R: names of the old vertices. `One`: (old) a vertex on an old facet has its name in R; (cinn) a column is on no old facet; (h1) one vertex rho (the hub) lies with each column on a hidden facet; (h2) if a linear bijection carries all but L columns of x y to vertex rays of x y', then at least three of them go to columns;
(k3) a form that is 0 at three columns is 0 at all columns; (k4a) a vertex that is no column is not in the space of the columns; (k4b) nor is a vector on which all hidden forms are > 0 and which some form, > 0 at all columns, sends to 0;
(k5) each vertex is on a hidden facet with a column; (k6) a linear bijection from x y to x y' that permutes the vertex rays and the column rays is a positive factor, and y = y'.
Let Phi carry a configuration to another one, and let a be a copy. (1) At most B + k |R| columns of a go to further vectors or to old vertices. All others go to inner vertices. If the column t goes to an inner vertex of the copy b, then the hub goes to the copy b also (`nb_copy`, h1). So all these columns go to ONE copy b.
(2) By (h2) three columns of a go to columns of b. By (k3) each form that is 0 on the columns of b is 0 on the images of all columns of a. By (k4a), (k4b) these images are columns of b.
(3) By (k5) and `nb_copy` each vertex of the copy a goes to the copy b. So Phi gives a linear bijection from x y_a to x y'_b as in (k6).

Notes on the statements. `One` is a list of hypotheses on one host; it is not proved here for a host. No cited theorem.

=== STATEMENTS
* rig_of, One : THE RIGID CLAUSE FOR k COPIES FROM PROPERTIES OF ONE HOST.
-/

/-! # Symmetry exact any dim: one host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Syd

open PT4.Dm

variable {m : ℕ} {K U S A W I : Type} [Fintype U] [Fintype S] [Fintype I]

/-- the properties of one host family -/
structure One (x : K → U → EV m) (f : K → S → EV m) (h : K → EV m) (p : K → I → EV m) {n : ℕ} (c : Fin n → U) (R : Finset U) (L : ℕ) : Prop where
  inj : Function.Injective c
  old : ∀ y u (i : Option I), Dm.fct (h y) (p y) (f y) (.inl i) ⬝ᵥ x y u = 0 → u ∈ R
  cinn : ∀ y t (i : Option I), 0 < Dm.fct (h y) (p y) (f y) (.inl i) ⬝ᵥ x y (c t)
  h1 : ∃ ρ : U, ∀ y t, ∃ s, f y s ⬝ᵥ x y (c t) = 0 ∧ f y s ⬝ᵥ x y ρ = 0
  h2 : ∀ y y' (Ψ : EV m ≃ₗ[ℝ] EV m) (T : Finset (Fin n)) (τ : Fin n → U) (l : Fin n → ℝ), n ≤ T.card + L → Set.InjOn τ T → (∀ t ∈ T, 0 < l t ∧ Ψ (x y (c t)) = l t • x y' (τ t)) →
    ∃ t1 ∈ T, ∃ t2 ∈ T, ∃ t3 ∈ T, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ τ t1 ∈ Set.range c ∧ τ t2 ∈ Set.range c ∧ τ t3 ∈ Set.range c
  k3 : ∀ y (φ : EV m) t1 t2 t3, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 → φ ⬝ᵥ x y (c t1) = 0 → φ ⬝ᵥ x y (c t2) = 0 → φ ⬝ᵥ x y (c t3) = 0 → ∀ t, φ ⬝ᵥ x y (c t) = 0
  k4a : ∀ y u, u ∉ Set.range c → ∃ φ : EV m, (∀ t, φ ⬝ᵥ x y (c t) = 0) ∧ φ ⬝ᵥ x y u ≠ 0
  k4b : ∀ y (e : EV m), (∀ s, 0 < f y s ⬝ᵥ e) → (∃ φ : EV m, φ ⬝ᵥ e = 0 ∧ ∀ t, 0 < φ ⬝ᵥ x y (c t)) → ∃ φ : EV m, (∀ t, φ ⬝ᵥ x y (c t) = 0) ∧ φ ⬝ᵥ e ≠ 0
  k5 : ∀ y u, ∃ s t, f y s ⬝ᵥ x y (c t) = 0 ∧ f y s ⬝ᵥ x y u = 0
  k6 : ∀ y y' (Ψ : EV m ≃ₗ[ℝ] EV m) (τ : U ≃ U) (l : U → ℝ), (∀ u, 0 < l u ∧ Ψ (x y u) = l u • x y' (τ u)) → (∀ t, τ (c t) ∈ Set.range c) → y = y' ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∀ e, Ψ e = c0 • e

section

variable {x : K → U → EV m} {f : K → S → EV m} {h : K → EV m} {p : K → I → EV m} {n L : ℕ} {c : Fin n → U} {R : Finset U}
  {y y' : A → K} {M M' : A → EV m ≃ₗ[ℝ] EV m} {z z' : W → EV m}

/-- THE RIGID CLAUSE FOR k COPIES FROM ONE HOST -/
theorem rig_of (P : ∀ y, Dm.Pol (x y) (Dm.fct (h y) (p y) (f y))) (O : One x f h p c R L) {B k : ℕ} (big : B + k * R.card ≤ L) (Ln : L < n) : RigC x f B k := by
  classical
  intro A W _ _ hA hW y y' M M' z z' C C' Φ σ l H a
  -- the inner images of the columns lie in the copy of the hub
  obtain ⟨ρ, hρ⟩ := O.h1
  let Q : Finset ((A × U) ⊕ W) := (Finset.univ ×ˢ R).disjSum Finset.univ
  let T : Finset (Fin n) := Finset.univ.filter fun t => σ (.inl (a, c t)) ∉ Q
  have inj : Function.Injective fun t => σ (.inl (a, c t)) := fun t t' k => O.inj (congrArg Prod.snd (Sum.inl_injective (σ.injective k)))
  have Tc : n ≤ T.card + L := by
    have h1 : (Finset.univ.filter fun t => ¬ σ (.inl (a, c t)) ∉ Q).card ≤ Fintype.card A * R.card + Fintype.card W := by
      refine (Finset.card_le_card_of_injOn (t := Q) (fun t => σ (.inl (a, c t))) (fun t ht => not_not.1 (Finset.mem_filter.1 ht).2) inj.injOn).trans ?_
      rw [Finset.card_disjSum, Finset.card_product, Finset.card_univ, Finset.card_univ]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun t => σ (.inl (a, c t)) ∉ Q
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : Fintype.card A * R.card ≤ k * R.card := Nat.mul_le_mul_right _ hA
    show n ≤ (Finset.univ.filter fun t => σ (.inl (a, c t)) ∉ Q).card + L
    omega
  have inn : ∀ t ∈ T, ∃ b w, σ (.inl (a, c t)) = .inl (b, w) ∧ ∀ i : Option I, 0 < Dm.fct (h (y' b)) (p (y' b)) (f (y' b)) (.inl i) ⬝ᵥ x (y' b) w := fun t ht => by
    have ht := (Finset.mem_filter.1 ht).2
    rcases e : σ (.inl (a, c t)) with ⟨b, w⟩ | w
    · refine ⟨b, w, rfl, fun i => lt_of_le_of_ne ((P (y' b)).nn (.inl i) w) fun k => ht ?_⟩
      rw [e]; exact Finset.inl_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, O.old _ _ i k.symm⟩)
    · exact absurd (by rw [e]; exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)) ht
  obtain ⟨t0, ht0⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b, w0, e0, i0⟩ := inn t0 ht0
  have hub : ∀ t ∈ T, ∀ b' w, σ (.inl (a, c t)) = .inl (b', w) → (∀ i : Option I, 0 < Dm.fct (h (y' b')) (p (y' b')) (f (y' b')) (.inl i) ⬝ᵥ x (y' b') w) → ∃ w', σ (.inl (a, ρ)) = .inl (b', w') := fun t _ b' w e i => by
    obtain ⟨s, s1, s2⟩ := hρ (y a) t
    exact nb_copy P C C' Φ σ l H s1 s2 e i
  have inb : ∀ t ∈ T, ∃ w, σ (.inl (a, c t)) = .inl (b, w) := fun t ht => by
    obtain ⟨b', w, e, i⟩ := inn t ht
    obtain ⟨w1, e1⟩ := hub t ht b' w e i
    obtain ⟨w2, e2⟩ := hub t0 ht0 b w0 e0 i0
    have : b' = b := congrArg Prod.fst (Sum.inl_injective (e1.symm.trans e2))
    subst this; exact ⟨w, e⟩
  -- the map in the frames of a and b
  let Ψ : EV m ≃ₗ[ℝ] EV m := ((M a).trans Φ).trans (M' b).symm
  have hΨ : ∀ u w, σ (.inl (a, u)) = .inl (b, w) → Ψ (x (y a) u) = l (.inl (a, u)) • x (y' b) w := fun u w e => by
    have h2 : Φ (M a (x (y a) u)) = l (.inl (a, u)) • M' b (x (y' b) w) := by have := (H (.inl (a, u))).2; rw [e] at this; exact this
    show (M' b).symm (Φ (M a (x (y a) u))) = _
    rw [h2, map_smul, LinearEquiv.symm_apply_apply]
  -- three columns go to columns of b
  obtain ⟨t1, t2, t3, n12, n13, n23, m1, m2, m3⟩ : ∃ (t1 t2 t3 : Fin n), t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ (∃ t', σ (.inl (a, c t1)) = .inl (b, c t')) ∧ (∃ t', σ (.inl (a, c t2)) = .inl (b, c t')) ∧ ∃ t', σ (.inl (a, c t3)) = .inl (b, c t') := by
    let τ : Fin n → U := fun t => if k : ∃ w, σ (.inl (a, c t)) = .inl (b, w) then k.choose else ρ
    have hτ : ∀ t ∈ T, σ (.inl (a, c t)) = .inl (b, τ t) := fun t ht => by
      have k := inb t ht
      show _ = Sum.inl (b, dite _ _ _)
      rw [dite_eq_left k]; exact k.choose_spec
    obtain ⟨t1, h1, t2, h2, t3, h3, n1, n2, n3, ⟨u1, r1⟩, ⟨u2, r2⟩, ⟨u3, r3⟩⟩ := O.h2 (y a) (y' b) Ψ T τ (fun t => l (.inl (a, c t))) Tc (fun t ht t' ht' k => inj (by
      show σ _ = σ _
      rw [hτ t ht, hτ t' ht', k])) fun t ht => ⟨(H _).1, hΨ _ _ (hτ t ht)⟩
    exact ⟨t1, t2, t3, n1, n2, n3, ⟨u1, by rw [hτ t1 h1, r1]⟩, ⟨u2, by rw [hτ t2 h2, r2]⟩, ⟨u3, by rw [hτ t3 h3, r3]⟩⟩
  -- a form that is 0 on the columns of b is 0 on the images of the columns of a
  have pl : ∀ φ : EV m, (∀ t, φ ⬝ᵥ x (y' b) (c t) = 0) → ∀ t, φ ⬝ᵥ Ψ (x (y a) (c t)) = 0 := fun φ hφ => by
    obtain ⟨ω, hω⟩ : ∃ ω : EV m, ∀ v, ω ⬝ᵥ v = φ ⬝ᵥ Ψ v := ⟨dv ((vd φ).comp Ψ.toLinearMap), fun v => by rw [dv_dot]; rfl⟩
    have zz : ∀ t, (∃ t', σ (.inl (a, c t)) = .inl (b, c t')) → ω ⬝ᵥ x (y a) (c t) = 0 := fun t ⟨t', e⟩ => by rw [hω, hΨ _ _ e, dotProduct_smul, hφ, smul_zero]
    intro t
    rw [← hω]; exact O.k3 (y a) ω t1 t2 t3 n12 n13 n23 (zz _ m1) (zz _ m2) (zz _ m3) t
  -- columns go to columns
  have cc : ∀ t, ∃ t', σ (.inl (a, c t)) = .inl (b, c t') := fun t => by
    by_contra no
    push Not at no
    let v' := σ (.inl (a, c t))
    let E := (M' b).symm (cv x y' M' z' v')
    have hE : Ψ (x (y a) (c t)) = l (.inl (a, c t)) • E := by
      show (M' b).symm (Φ (cv x y M z (.inl (a, c t)))) = _
      rw [(H _).2, map_smul]
    have fin : ∀ φ : EV m, (∀ t, φ ⬝ᵥ x (y' b) (c t) = 0) → φ ⬝ᵥ E = 0 := fun φ hφ => by
      have := pl φ hφ t
      rw [hE, dotProduct_smul, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (H _).1.ne'
    by_cases k : ∃ w, v' = .inl (b, w)
    · obtain ⟨w, hw⟩ := k
      have Ew : E = x (y' b) w := by show (M' b).symm (cv x y' M' z' v') = _; rw [hw]; exact (M' b).symm_apply_apply _
      obtain ⟨φ, h1, h2⟩ := O.k4a (y' b) w (by rintro ⟨t', rfl⟩; exact no t' hw)
      exact h2 (by rw [← Ew]; exact fin φ h1)
    · push Not at k
      obtain ⟨φ, h1, h2⟩ := O.k4b (y' b) E (fun s => C'.hid b s v' k) (by
        obtain ⟨φ, h1, h2⟩ := C'.ext v'
        obtain ⟨ω, hω⟩ : ∃ ω : EV m, ∀ v, ω ⬝ᵥ v = φ ⬝ᵥ M' b v := ⟨dv ((vd φ).comp (M' b).toLinearMap), fun v => by rw [dv_dot]; rfl⟩
        exact ⟨ω, by rw [hω, LinearEquiv.apply_symm_apply]; exact h1, fun t' => by rw [hω]; exact h2 (.inl (b, c t')) (Ne.symm (k _))⟩)
      exact h2 (fin φ h1)
  -- the whole copy a goes to the copy b
  have al : ∀ u, ∃ w, σ (.inl (a, u)) = .inl (b, w) := fun u => by
    obtain ⟨s, t, s1, s2⟩ := O.k5 (y a) u
    obtain ⟨t', e⟩ := cc t
    exact nb_copy P C C' Φ σ l H s1 s2 e (O.cinn _ t')
  choose τ hτ using al
  have τi : Function.Injective τ := fun u u' k => by
    have : σ (.inl (a, u)) = σ (.inl (a, u')) := by rw [hτ, hτ, k]
    exact congrArg Prod.snd (Sum.inl_injective (σ.injective this))
  obtain ⟨yy, c0, c0p, hc0⟩ := O.k6 (y a) (y' b) Ψ (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 τi)) (fun u => l (.inl (a, u))) (fun u => ⟨(H _).1, hΨ u _ (hτ u)⟩) fun t => by
    obtain ⟨t', e⟩ := cc t
    refine ⟨t', ?_⟩
    have := (hτ (c t)).symm.trans e
    exact (congrArg Prod.snd (Sum.inl_injective this)).symm
  refine ⟨b, yy, c0, c0p, fun e => ?_⟩
  have h1 : (M' b).symm (Φ (M a e)) = c0 • e := hc0 e
  rw [← map_smul, ← h1, LinearEquiv.apply_symm_apply]

end

end PT4.Syd

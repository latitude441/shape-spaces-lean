/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.EveryGroupActionOccurs.Isometries

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 2.1, Theorem C and Corollary 1.1.

names_forgotten. Let a projective map take w to w' with a bijection q of the names. It takes faces to faces, so q is an automorphism of the face lattice, and q = s(g) for one g. Let u be w with the names changed by q. Then u and w' are in one class with names, so Theta(w') = g Theta(w). Conversely, if Theta(w') = g Theta(w), then w' is in the class of w with the names changed by s(g), and this is the class of w without names. So the map from the class without names of w to the orbit of Theta(w) is well defined and injective, and it is onto. It and its inverse are continuous, because both spaces have quotient topologies.
abstract_group. Let r be an injective homomorphism from G to the linear isometries of R^(d-1). Then g -> diag(det r(g), r(g)) is injective, and no value is a reflection. So the condition on the reflections holds without any assumption on the action, and the theorem on the exact group of automorphisms gives v, s and Theta. The last claim is names_forgotten.
class_numbers. Let m = k - l + 1 and let S be the set of the points 0, .., k-1 of the line. The cyclic group of order m permutes m of the points in a cycle and fixes the others. Each map from a finite set of rational points to itself has a finite graph, so it is a basic map. abstract_group gives v with k classes with names. The number of the orbits is 1 + (k - m) = l.
class_numbers_only. The map from the classes with names to the classes without names is onto, and v itself has a class.

=== STATEMENTS
* names_forgotten : Let s be an isomorphism from a group G to the group of the automorphisms of a polytope v with a finite set of names, S a space with an action of G by continuous maps, and Theta a homeomorphism from the space of the classes with names to S such that a change of the names by s(g) goes to g. Then there is a homeomorphism from the space of the classes without names to S/G that takes the class of each realization w to the orbit of Theta(class of w).
* abstract_group : For each d >= 4 the first part of Theorem C holds: for each finite group G with an injective homomorphism into the linear isometries of R^(d-1), each action of G by basic maps on a non-empty basic set S and each N there are a d-polytope with more than N vertices, an isomorphism from G to the group of its automorphisms, a homeomorphism Theta from the space of its classes with names to S that commutes with G, and a homeomorphism from the space of its classes without names to S/G that Theta induces.
* class_numbers : For each d >= 4, each N and all numbers 1 <= l <= k there is a d-polytope with more than N vertices that has exactly k classes with names and exactly l classes without names.
* class_numbers_only : If a polytope of any dimension has exactly k classes with names and exactly l classes without names, k and l finite, then 1 <= l <= k.
-/

/-! # Every group action occurs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Cor

export PT4.G (Real)

end PT4.Cor

open Module PT4.G

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Syd (Ed)

open PT4.Grp (combAut)

/-! ## 1. The classes without names are the orbits of the automorphisms -/
/-- S/G: the space of the orbits, with the quotient topology -/
abbrev Orb (G : Type) [Group G] (S : Type) [MulAction G S] : Type := Quot fun y y' : S => ∃ g : G, g • y = y'

section

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-- the realization with the names changed by an automorphism -/
theorem renamed {σ : Equiv.Perm V} (h : σ ∈ combAut v) (w : Real v) : ∃ w' : Real v, ∀ a, w'.1 (σ a) = w.1 a := by
  refine ⟨⟨fun a => w.1 (σ.symm a), poly_rename w.2.1 σ.symm, fun Z => ?_⟩, fun a => congrArg w.1 (σ.symm_apply_apply a)⟩
  have h1 : IsCombIso v v σ.symm := comb_symm (show IsCombIso v v σ from h)
  have h2 := w.2.2 (σ.symm '' Z)
  rw [face_rename, h1 Z, h2]; simp

/-- a projective map between two realizations, by any bijection of the names, gives an automorphism -/
theorem aut_of_proj {w w' : Real v} {σ : Equiv.Perm V} (h : IsProjIso w.1 w'.1 σ) : σ ∈ combAut v := by
  have h1 : IsCombIso v v ((Equiv.refl V).trans (σ.trans (Equiv.refl V).symm)) := comb_trans w.2.2 (comb_trans (proj_comb' h) (comb_symm w'.2.2))
  exact h1

/-- the change of the names is a projective map by σ -/
theorem proj_renamed {σ : Equiv.Perm V} {w w' : Real v} (h : ∀ a, w'.1 (σ a) = w.1 a) : IsProjIso w.1 w'.1 σ :=
  ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun i => ⟨one_pos, by simp [h i]⟩⟩

variable {G S : Type} [Group G] [TopologicalSpace S] [MulAction G S]

/-- LEMMA G0: Th carries the renaming by s g to the action of g; then the space of the classes without names is S/G -/
theorem names_forgotten (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (h : ∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) :
    ∃ Θ₀ : Cls0 v ≃ₜ Orb G S, ∀ w : Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w)) := by
  -- equivalent without names = in one orbit
  have key : ∀ w w' : Real v, cl0 w = cl0 w' ↔ ∃ g : G, g • Θ (cl w) = Θ (cl w') := by
    intro w w'
    rw [cl0_eq]
    constructor
    · rintro ⟨σ, hσ⟩
      have hm := aut_of_proj hσ
      refine ⟨s.symm ⟨σ, hm⟩, ?_⟩
      obtain ⟨u, hu⟩ := renamed hm w
      have e : ((s (s.symm ⟨σ, hm⟩) : combAut v) : Equiv.Perm V) = σ := by rw [s.apply_symm_apply]
      rw [← h (s.symm ⟨σ, hm⟩) w u (fun a => by rw [e]; exact hu a)]
      congr 1
      refine cl_eq.2 ?_
      have h1 := proj_trans (proj_symm (proj_renamed hu)) hσ
      rwa [Equiv.symm_trans_self] at h1
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu⟩ := renamed (s g).2 w
      rw [← h g w u hu] at hg
      exact ⟨_, proj_trans (proj_renamed hu) (cl_eq.1 (Θ.injective hg))⟩
  let f : Cls0 v → Orb G S := Quotient.lift (fun w : Real v => Quot.mk _ (Θ (cl w))) fun w w' hw => Quot.sound ((key w w').1 (Quotient.sound hw))
  have hf : ∀ w : Real v, f (cl0 w) = Quot.mk _ (Θ (cl w)) := fun w => rfl
  let p : Cls v → Cls0 v := Quotient.lift (fun w : Real v => cl0 w) fun w w' hw => cl0_eq.2 ⟨_, hw⟩
  have hp : ∀ w : Real v, p (cl w) = cl0 w := fun w => rfl
  have cp : Continuous p := Continuous.quotient_lift continuous_quotient_mk' _
  let b : Orb G S → Cls0 v := Quot.lift (fun y => p (Θ.symm y)) fun y y' => by
    rintro ⟨g, rfl⟩
    obtain ⟨w, hw⟩ := cl_surj (Θ.symm y)
    obtain ⟨w', hw'⟩ := cl_surj (Θ.symm (g • y))
    show p (Θ.symm y) = p (Θ.symm (g • y))
    rw [← hw, ← hw', hp, hp, key, hw, hw']
    exact ⟨g, by simp⟩
  have hb : ∀ y, b (Quot.mk _ y) = p (Θ.symm y) := fun y => rfl
  refine ⟨⟨⟨f, b, fun c => ?_, fun o => ?_⟩, ?_, ?_⟩, hf⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    show b (f (cl0 w)) = cl0 w
    rw [hf, hb, Θ.symm_apply_apply, hp]
  · obtain ⟨y, rfl⟩ := Quot.exists_rep o
    obtain ⟨w, hw⟩ := cl_surj (Θ.symm y)
    rw [hb, ← hw, hp, hf, hw, Θ.apply_symm_apply]
  · exact Continuous.quotient_lift (continuous_quot_mk.comp (Θ.continuous.comp continuous_quotient_mk')) _
  · exact continuous_quot_lift _ (cp.comp Θ.symm.continuous)

end

/-! ## 2. Corollary H -/
/-- THE CONCLUSION OF H for the dimension d and one number N -/
def AbsPoly (G : Type) [Group G] (S : Type) [TopologicalSpace S] [MulAction G S] (d N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* combAut v) (Θ : Cls v ≃ₜ S) (Θ₀ : Cls0 v ≃ₜ Orb G S),
    N < Fintype.card V ∧ IsPolytope v ∧
    (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧
    ∀ w : Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))

/-- H: G is isomorphic to a finite group of linear isometries of R^(d-1); any action by basic maps -/
def AbstractGroup : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ (G : Type) [Group G] [Finite G] (r : G →* (Ed (d - 1) ≃ₗᵢ[ℝ] Ed (d - 1))), Function.Injective r → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], Basic S → S.Nonempty →
    (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) → ∀ N : ℕ, AbsPoly G S d N

theorem abstract_group : AbstractGroup := by
  intro d hd G _ _ r hr ν _ S _ hS hn hb N
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨V, fV, v, s, Θ, h1, h2, h3, -⟩ := PT4.SyeE.exact_any_dim.1 (n + 1) hd G ((ext1 n).comp r) ((ext1_inj n).comp hr) ν S hS hn hb (fun g hg => absurd hg (ext1_not (r g))) N
  obtain ⟨Θ₀, h4⟩ := names_forgotten s Θ h3
  exact ⟨V, fV, v, s, Θ, Θ₀, h1, h2, h3, h4⟩

/-! ## 3. Corollary I -/
/-- I: exactly k classes with names and exactly l without -/
def ClassNumbers : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ (N k l : ℕ), 1 ≤ l → l ≤ k →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧ Nonempty (Cls v ≃ Fin k) ∧ Nonempty (Cls0 v ≃ Fin l)

/-- the condition 1 <= l <= k is necessary, in every dimension -/
def ClassNumbersOnly : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] (v : V → Fin d → ℝ), IsPolytope v → ∀ k l : ℕ, Nonempty (Cls v ≃ Fin k) → Nonempty (Cls0 v ≃ Fin l) → 1 ≤ l ∧ l ≤ k

/-- the points 0, .., k-1 of a line -/
def Pt (k : ℕ) : Set (Option Empty → ℝ) := Set.range (pts fun (_ : Fin k) (e : Empty) => e.elim)

theorem Pt_basic (k : ℕ) : Basic (Pt k) := basic_points _ fun _ e => e.elim

noncomputable def Pe (k : ℕ) : Pt k ≃ Fin k := (Equiv.ofInjective _ (pts_inj _)).symm

/-- each map between finite sets of this kind is a basic map -/
theorem Pt_map {k : ℕ} (f : Pt k → Pt k) : PT4.Equi.BasicMap (S := Pt k) fun y => (f y : Option Empty → ℝ) := by
  have : Finite (Pt k) := Set.finite_range _
  refine ⟨continuous_of_discreteTopology, PEmpty, inferInstance, fun _ => PEmpty.elim, continuous_const, ?_⟩
  let x : Fin k → (PEmpty ⊕ Option Empty) → ℝ := fun i => Sum.elim PEmpty.elim (f ((Pe k).symm i)).1
  have hx : ∀ i n, IsAlgebraic ℚ (x i n) := by
    rintro i (n | n)
    · exact n.elim
    · obtain ⟨j, hj⟩ := (f ((Pe k).symm i)).2
      show IsAlgebraic ℚ ((f ((Pe k).symm i)).1 n)
      rw [← hj]
      rcases n with _ | n
      · exact isAlgebraic_natCast _
      · exact n.elim
  have h1 := PT4.Equi.Basic.pull (basic_points x hx) (fun o : Option (PEmpty ⊕ Option Empty) => (o.elim (.inl none) .inr : Option Empty ⊕ (PEmpty ⊕ Option Empty)))
  refine (congrArg Basic ?_).mp h1
  ext z
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(Pe k).symm i, funext fun q => ?_⟩
    rcases q with (_ | q) | q
    · exact congrFun hi none
    · exact q.elim
    · exact congrFun hi (some q)
  · rintro ⟨y, rfl⟩
    refine ⟨Pe k y, funext fun o => ?_⟩
    rcases o with _ | o
    · exact congrFun (congrArg Subtype.val ((Pe k).symm_apply_apply y)) none
    · show Sum.elim PEmpty.elim (f ((Pe k).symm (Pe k y))).1 o = _
      rw [(Pe k).symm_apply_apply]; rfl

section

variable {k m c : ℕ} (e : Pt k ≃ ZMod m ⊕ Fin c)

/-- the cyclic group of order m turns m of the points and fixes the c others -/
@[instance_reducible] def turn : MulAction (Multiplicative (ZMod m)) (Pt k) where
  smul g y := e.symm (Sum.map (fun a => Multiplicative.toAdd g + a) id (e y))
  one_smul y := by
    show e.symm (Sum.map (fun a => (0 : ZMod m) + a) id (e y)) = y
    rw [e.symm_apply_eq]; rcases e y with a | a <;> simp
  mul_smul g h y := by
    show e.symm (Sum.map (fun a => (Multiplicative.toAdd g + Multiplicative.toAdd h) + a) id (e y)) = e.symm (Sum.map (fun a => Multiplicative.toAdd g + a) id (e (e.symm (Sum.map (fun a => Multiplicative.toAdd h + a) id (e y)))))
    rw [e.apply_symm_apply]; rcases e y with a | a <;> simp [add_assoc]

theorem turn_apply (g : Multiplicative (ZMod m)) (y : Pt k) : e ((turn e).toSMul.smul g y) = Sum.map (fun a => Multiplicative.toAdd g + a) id (e y) := e.apply_symm_apply _

/-- it has c + 1 orbits -/
theorem turn_orb : letI := turn e; Nonempty (Orb (Multiplicative (ZMod m)) (Pt k) ≃ Unit ⊕ Fin c) := by
  let _ := turn e
  have ta : ∀ (g : Multiplicative (ZMod m)) (y : Pt k), e (g • y) = Sum.map (fun a => Multiplicative.toAdd g + a) id (e y) := turn_apply e
  let q : ZMod m ⊕ Fin c → Unit ⊕ Fin c := Sum.map (fun _ => ()) id
  refine ⟨Equiv.ofBijective (Quot.lift (fun y => q (e y)) ?_) ⟨?_, ?_⟩⟩
  · rintro y y' ⟨g, rfl⟩
    show q (e y) = q (e (g • y))
    rw [ta]; rcases e y with a | a <;> rfl
  · intro o o'
    obtain ⟨y, rfl⟩ := Quot.exists_rep o
    obtain ⟨y', rfl⟩ := Quot.exists_rep o'
    intro h
    have h' : q (e y) = q (e y') := h
    refine Quot.sound ?_
    rcases h1 : e y with a | a <;> rcases h2 : e y' with b | b <;> rw [h1, h2] at h'
    · exact ⟨Multiplicative.ofAdd (b - a), e.injective (by rw [ta, h1, h2]; simp)⟩
    · cases h'
    · cases h'
    · have : a = b := Sum.inr_injective h'
      exact ⟨1, by rw [one_smul]; exact e.injective (by rw [h1, h2, this])⟩
  · rintro (a | a)
    · exact ⟨Quot.mk _ (e.symm (.inl 0)), by show q (e (e.symm _)) = _; rw [e.apply_symm_apply]; rfl⟩
    · exact ⟨Quot.mk _ (e.symm (.inr a)), by show q (e (e.symm _)) = _; rw [e.apply_symm_apply]; rfl⟩

end

theorem class_numbers : ClassNumbers := by
  intro d hd N k l hl hk
  -- k = m + c, l = c + 1
  obtain ⟨c, rfl⟩ : ∃ c, l = c + 1 := ⟨l - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = (m + 1) + c := ⟨k - c - 1, by omega⟩
  let e : Pt (m + 1 + c) ≃ ZMod (m + 1) ⊕ Fin c := (Pe _).trans finSumFinEquiv.symm
  let _ := turn e
  have : Nonempty (Fin (m + 1 + c)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr⟩ := cyc_rep (m + 1) (d - 1) (by omega)
  obtain ⟨V, fV, v, s, Θ, Θ₀, h1, h2, -, -⟩ := abstract_group d hd (Multiplicative (ZMod (m + 1))) r hr (Option Empty) (Pt (m + 1 + c)) (Pt_basic _) (Set.range_nonempty _) (fun g => Pt_map _) N
  obtain ⟨o⟩ := turn_orb e
  exact ⟨V, fV, v, h1, h2, ⟨Θ.toEquiv.trans (Pe _)⟩, ⟨(Θ₀.toEquiv.trans o).trans ((Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv))⟩⟩

theorem class_numbers_only : ClassNumbersOnly := by
  rintro d V _ v hv k l ⟨a⟩ ⟨b⟩
  let p : Cls v → Cls0 v := Quotient.lift (fun w : Real v => cl0 w) fun w w' hw => cl0_eq.2 ⟨_, hw⟩
  have hp : Function.Surjective p := fun c => by
    obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    exact ⟨cl w, rfl⟩
  constructor
  · exact Nat.succ_le_of_lt (Fin.pos (b (cl0 (base hv))))
  · have h : Function.Surjective fun i => b (p (a.symm i)) := b.surjective.comp (hp.comp a.symm.surjective)
    simpa using Fintype.card_le_of_surjective _ h

end PT4.Cor

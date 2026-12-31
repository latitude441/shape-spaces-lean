/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.Chambers
public import Library.TwoFacetsJoint.OnePoint

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The bodies in a straight family, and the convex function near one point. Part B of `Weld`.
(bod_of) x in the cone of p_j: subtract s c_j until a facet form m_B is 0; so x = s c + sum of b_v p_v over B, and p_v = (q_v + tau c)/(1 + tau): the coordinates in the cell (c_j, B) do not depend on y. (loc) eta = h o T_y0. Add to A0 the forms (psi - psi') o M_Q: then eta is one form psi on each chamber P. If psi(T v) = eta(v) at y0, then T v is in the contact set of psi, which has T P also: by the third property of Gauge they are in one cell (c_j, B), or in one chamber of A0 (the forms f o M_Q^-1 have one sign), or psi = phi_j and both are in the body j. Then the value at v is the same for all y. Else it is < 0 at y0. There are finitely many chambers and generators, so a neighbourhood N keeps all these signs at the generators; each v is a nonnegative combination of the generators of ITS chamber, on which eta and T_y are additive: so the signs hold for all v.

Notes on the statements. The generators of a later common refinement are covered, because v is any point.

=== STATEMENTS
* Bod, bod_of, Rl, loc : The bodies in a straight family, and the convex function near one point. Part B of `Weld`.
* dcp : a point of a body is in the cone of the centre and one 2-face
* const : (i): for related P and v the value at v does not depend on the point
* prop : The signs at the generators give the signs at all nonnegative combinations
-/

/-! # Facets joint compact: straight family

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace PT4.Jq

open PT4.Dm PT4.Jl

section

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

/-- a point of a body is in the cone of the centre and one 2-face -/
theorem dcp (C : Cfg p m Z φ a c) (y : S) (j : J) {x : EV 4} (hx : InC (p y j) x) : ∃ (B : Φ j) (s : ℝ) (b : U j → ℝ), 0 ≤ s ∧ (∀ v, 0 ≤ b v) ∧ (∀ v, b v ≠ 0 → Z j B v) ∧ x = s • c j y + ∑ v, b v • p y j v := by
  classical
  have P := (C.fam j).pol y
  obtain ⟨A0, -, -⟩ := pol_inc P
  obtain ⟨B, -, hB⟩ := Finset.exists_min_image Finset.univ (fun A => (m y j A ⬝ᵥ x) / (m y j A ⬝ᵥ c j y)) ⟨A0, Finset.mem_univ _⟩
  have nn : ∀ A, 0 ≤ m y j A ⬝ᵥ x := fun A => by
    obtain ⟨b, b0, rfl⟩ := hx
    rw [dotProduct_sum]; exact Finset.sum_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (b0 v) (P.nn A v)
  set s := (m y j B ⬝ᵥ x) / (m y j B ⬝ᵥ c j y) with sd
  have hs : ∀ A, 0 ≤ m y j A ⬝ᵥ (x - s • c j y) := fun A => by
    have := (le_div_iff₀ (C.inn y j A)).1 (hB A (Finset.mem_univ _))
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; linarith
  have h0 : m y j B ⬝ᵥ (x - s • c j y) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sd, div_mul_cancel₀ _ (C.inn y j B).ne', sub_self]
  obtain ⟨d, d0, hd⟩ := P.comp _ hs
  refine ⟨B, s, d, div_nonneg (nn B) (C.inn y j B).le, d0, fun v hv => ?_, by rw [← hd]; abel⟩
  rw [hd, dotProduct_sum] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => by rw [dotProduct_smul]; exact mul_nonneg (d0 v) (P.nn B v)).1 h0 v (Finset.mem_univ _)
  rw [dotProduct_smul, smul_eq_mul] at this
  exact ((C.fam j).tab y B v).1 ((mul_eq_zero.1 this).resolve_left hv)

/-- a configuration at one point -/
theorem Cfg.at (C : Cfg p m Z φ a c) (y : S) : Cfg (S := Unit) (fun _ => p y) (fun _ => m y) Z (fun j _ => φ j y) (fun j _ => a j y) fun j _ => c j y where
  fam j := ⟨fun _ => (C.fam j).pol y, fun _ => (C.fam j).tab y, fun _ _ => continuous_const, fun _ _ => continuous_const⟩
  tri := C.tri
  fc _ _ := continuous_const
  ac _ := continuous_const
  cc _ _ := continuous_const
  one _ := C.one y
  lt _ := C.lt y
  a0 _ := C.a0 y
  az _ := C.az y
  a1 _ := C.a1 y
  oc _ := C.oc y
  inn _ := C.inn y
  bal _ := C.bal y

/-- what is used of the bodies -/
structure Bod {W : Type} [Fintype W] (K : Set (Set W)) (T : S → (W → ℝ) → EV 4) (p : S → ∀ j, U j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (c : J → S → EV 4) (τ : ℝ) : Prop where
  all : ∀ y j, ∀ x ∈ Cc K, InC (p y j) (T y x) → (∀ y', InC (p y' j) (T y' x)) ∧ ∀ y', φ j y' ⬝ᵥ T y' x = φ j y ⬝ᵥ T y x
  pt : ∀ j v, ∃ x ∈ Cc K, (∀ y, T y x = p y j v) ∧ ∑ i, x i = 1
  cell : ∀ j B, ∃ L, Ln K T L ∧ ∀ y (s : ℝ) (b : U j → ℝ), 0 ≤ s → (∀ v, 0 ≤ b v) → (∀ v, b v ≠ 0 → Z j B v) → ∃ x ∈ L, T y x = s • c j y + ∑ v, b v • hc p c (1 + τ) y j v

theorem bod_of [ne : Nonempty S] (C : Cfg p m Z φ a c) {τ : ℝ} (t0 : 0 < τ) (St : Str (hc p c (1 + τ)) c Z) :
    ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (A0 : Finset (W → ℝ)) (T : S → (W → ℝ) → EV 4), Sd K A0 T ∧ Bod K T p Z φ c τ := by
  classical
  obtain ⟨W, _, K, Q, _, β, u, e0, e, dn, pl, uc, bij, ei, en, ce, mk⟩ := St
  choose Az pa ph using pl
  let T : S → (W → ℝ) → EV 4 := fun y a => ∑ z, β z a • u y z
  have hm : ∀ y (t : ℝ) a, 0 ≤ t → T y (t • a) = t • T y a := fun y t a ht => by
    show ∑ z, _ = t • ∑ z, _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [ph z t a ht, smul_smul]
  have co : ∀ (i : W) (a : W → ℝ), (Pi.single i 1 : W → ℝ) ⬝ᵥ a = a i := fun i a => by simp
  have D : Sd K ((Finset.univ.image fun i => (Pi.single i 1 : W → ℝ)) ∪ Finset.univ.biUnion Az) T := by
    refine ⟨fun i => ⟨Pi.single i 1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), co i⟩, dn, fun y a b h => ?_, hm, fun a => ?_, fun y a ha b hb h => ?_, fun y x => ?_⟩
    · show ∑ z, _ = ∑ z, _ + ∑ z, _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by rw [pa z a b fun f hf => h f (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, Finset.mem_univ _, hf⟩)), add_smul]
    · have cz : ∀ z, Continuous fun y => u y z := fun z => continuous_pi fun i => uc z i
      show Continuous fun y => ∑ z, β z a • u y z
      fun_prop
    · exact congrArg Subtype.val ((bij y).1 (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
    · obtain ⟨a, ha⟩ := (bij y).2 x; exact ⟨a.1, a.2, ha⟩
  -- the element of the cell with given coordinates
  let el : ∀ j, ℝ → (U j → ℝ) → W → ℝ := fun j s b i => (if i = e0 j then s else 0) + ∑ v, if i = e j v then b v else 0
  have el0 : ∀ j s b, el j s b (e0 j) = s := fun j s b => by
    show (if _ then _ else _) + _ = _
    rw [if_pos rfl, Finset.sum_eq_zero fun v _ => if_neg fun h => en j v h.symm, add_zero]
  have elv : ∀ j s b v, el j s b (e j v) = b v := fun j s b v => by
    show (if _ then _ else _) + _ = _
    rw [if_neg (en j v), zero_add, Finset.sum_eq_single v (fun w _ q => if_neg fun h => q (ei j h).symm) (fun q => absurd (Finset.mem_univ v) q), if_pos rfl]
  have els : ∀ j (B : Φ j) s b, (∀ v, b v ≠ 0 → Z j B v) → {i | el j s b i ≠ 0} ⊆ insert (e0 j) (e j '' {v | Z j B v}) := fun j B s b hb i hi => by
    by_contra q
    rw [Set.mem_insert_iff, not_or] at q
    refine hi ?_
    show (if _ then _ else _) + _ = _
    rw [if_neg q.1, zero_add]
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h
    · by_contra k; exact q.2 ⟨v, hb v k, h.symm⟩
    · rfl
  have eln : ∀ j s b, 0 ≤ s → (∀ v, 0 ≤ b v) → ∀ i, 0 ≤ el j s b i := fun j s b hs hb i => add_nonneg (by split_ifs; exacts [hs, le_rfl]) (Finset.sum_nonneg fun v _ => by split_ifs; exacts [hb v, le_rfl])
  have elC : ∀ j (B : Φ j) s b, 0 ≤ s → (∀ v, 0 ≤ b v) → (∀ v, b v ≠ 0 → Z j B v) → el j s b ∈ Cc K := fun j B s b hs hb h => ⟨eln j s b hs hb, dn _ (ce j B) _ (els j B s b h)⟩
  have Tel : ∀ y j (B : Φ j) s b, 0 ≤ s → (∀ v, 0 ≤ b v) → (∀ v, b v ≠ 0 → Z j B v) → T y (el j s b) = s • c j y + ∑ v, b v • hc p c (1 + τ) y j v := fun y j B s b hs hb h => by
    have : T y (el j s b) = el j s b (e0 j) • c j y + ∑ v, el j s b (e j v) • hc p c (1 + τ) y j v := mk y j B ⟨_, elC j B s b hs hb h⟩ (els j B s b h)
    rw [el0] at this; simp only [elv] at this; exact this
  have t1 : (1 + τ) ≠ 0 := by positivity
  have elS : ∀ j s b, ∑ i, el j s b i = s + ∑ v, b v := fun j s b => by
    show ∑ i, ((if i = e0 j then s else 0) + ∑ v, if i = e j v then b v else 0) = _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (e0 j), if_pos (Finset.mem_univ _), Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- the same with the vertices p
  have Tp : ∀ j (B : Φ j) s (b : U j → ℝ), 0 ≤ s → (∀ v, 0 ≤ b v) → (∀ v, b v ≠ 0 → Z j B v) → ∃ x ∈ Cc K, (∀ y, T y x = s • c j y + ∑ v, b v • p y j v) ∧ ∑ i, x i = s + ∑ v, b v := fun j B s b hs hb h => by
    have h' : ∀ v, (1 + τ)⁻¹ * b v ≠ 0 → Z j B v := fun v q => h v (right_ne_zero_of_mul q)
    have s' : 0 ≤ s + ∑ v, (τ * (1 + τ)⁻¹) * b v := add_nonneg hs (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hb v))
    have b' : ∀ v, 0 ≤ (1 + τ)⁻¹ * b v := fun v => mul_nonneg (by positivity) (hb v)
    refine ⟨el j _ _, elC j B _ _ s' b' h', fun y => ?_, ?_⟩
    · rw [Tel y j B _ _ s' b' h', add_smul, Finset.sum_smul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold hc
      have k : ∀ x c : EV 4, (τ * (1 + τ)⁻¹ * b v) • c + ((1 + τ)⁻¹ * b v) • (c + (1 + τ) • (x - c)) = b v • x := fun x c => by
        funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
      exact k _ _
    · rw [elS, add_assoc, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun v _ => by field_simp; ring
  refine ⟨W, _, K, _, T, D, fun y j x hx h => ?_, fun j v => ?_, fun j B => ?_⟩
  · obtain ⟨B, s, b, s0, b0, hb, e1⟩ := dcp C y j h
    obtain ⟨x', x1, x2, -⟩ := Tp j B s b s0 b0 hb
    obtain rfl : x = x' := D.inj y x hx x' x1 (by rw [e1, x2])
    have val : ∀ y', φ j y' ⬝ᵥ T y' x = s + ∑ v, b v := fun y' => by
      rw [x2, dotProduct_add, dotProduct_smul, C.oc, dotProduct_sum, smul_eq_mul, mul_one]; congr 1
      exact Finset.sum_congr rfl fun v _ => by rw [dotProduct_smul, C.one, smul_eq_mul, mul_one]
    refine ⟨fun y' => ?_, fun y' => by rw [val, val]⟩
    obtain ⟨d, d0, hd⟩ := C.inC y' j
    refine ⟨fun v => s * d v + b v, fun v => add_nonneg (mul_nonneg s0 (d0 v)) (b0 v), ?_⟩
    rw [x2]
    conv_lhs => rw [hd]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [add_smul, smul_smul]
  · by_cases h : ∃ B, Z j B v
    · obtain ⟨B, hB⟩ := h
      have pn : ∀ w, 0 ≤ (Pi.single v 1 : U j → ℝ) w := fun w => by
        by_cases q : w = v
        · subst q; simp
        · simp [q]
      obtain ⟨x, h1, h2, h3⟩ := Tp j B 0 (Pi.single v 1) le_rfl pn fun w q => by
        by_cases k : w = v
        · rwa [k]
        · simp [k] at q
      refine ⟨x, h1, fun y => ?_, by rw [h3]; simp⟩
      rw [h2, zero_smul, zero_add, Finset.sum_eq_single v (fun w _ q => by simp [q]) fun q => absurd (Finset.mem_univ v) q]; simp
    · exfalso; push Not at h
      obtain ⟨y⟩ := ne
      have P := (C.fam j).pol y
      have := fun z => P.kv v z fun A hA => (h A (((C.fam j).tab y A v).1 hA)).elim
      obtain ⟨s, hs⟩ := this (Pi.single 0 1); obtain ⟨t, ht⟩ := this (Pi.single 1 1)
      have s0 := congrFun hs 0; have s1 := congrFun hs 1; have t0 := congrFun ht 0; have t1 := congrFun ht 1
      simp at s0 s1 t0 t1
      rcases s1 with r | r
      · rw [r] at s0; simp at s0
      · rw [r] at t1; simp at t1
  · let L : Set (W → ℝ) := {x | x ∈ Cc K ∧ {i | x i ≠ 0} ⊆ insert (e0 j) (e j '' {v | Z j B v})}
    have sup : ∀ {x : W → ℝ}, (∀ i, 0 ≤ x i) → {i | x i ≠ 0} ⊆ insert (e0 j) (e j '' {v | Z j B v}) → x ∈ L := fun h1 h2 => ⟨⟨h1, dn _ (ce j B) _ h2⟩, h2⟩
    have Ad : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L := fun x hx y hy => sup (fun i => add_nonneg (hx.1.1 i) (hy.1.1 i)) fun i hi => by
      by_cases q : x i = 0
      · exact hy.2 fun k => hi (by rw [Pi.add_apply, q, k, add_zero])
      · exact hx.2 q
    refine ⟨L, ⟨fun x hx => hx.1, sup (fun i => le_rfl) fun i hi => absurd rfl hi, Ad, fun t ht x hx => sup (fun i => mul_nonneg ht (hx.1.1 i)) fun i hi => hx.2 (right_ne_zero_of_mul hi), fun y x hx x' hx' => ?_⟩, fun y s b s0 b0 hb => ⟨el j s b, ⟨elC j B s b s0 b0 hb, els j B s b hb⟩, Tel y j B s b s0 b0 hb⟩⟩
    have k := fun x (hx : x ∈ L) => mk y j B ⟨x, hx.1⟩ hx.2
    refine (k _ (Ad x hx x' hx')).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (k x hx) (k x' hx')).symm
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

variable {W : Type} [Fintype W] {K : Set (Set W)} {A0 A : Finset (W → ℝ)} {T : S → (W → ℝ) → EV 4} {τ : ℝ}

/-- P and v are in one cone on which all T_y are additive, or both in one body -/
def Rl (K : Set (Set W)) (T : S → (W → ℝ) → EV 4) (p : S → ∀ j, U j → EV 4) (P : Set (W → ℝ)) (v : W → ℝ) : Prop :=
  (∃ L, Ln K T L ∧ P ⊆ L ∧ v ∈ L) ∨ ∃ j, (∀ x ∈ P, ∀ y, InC (p y j) (T y x)) ∧ ∀ y, InC (p y j) (T y v)

theorem Rl.mono {P P' : Set (W → ℝ)} {v : W → ℝ} (h : P' ⊆ P) (r : Rl K T p P v) : Rl K T p P' v := by
  rcases r with ⟨L, a, b, c⟩ | ⟨j, a, b⟩
  · exact .inl ⟨L, a, h.trans b, c⟩
  · exact .inr ⟨j, fun x hx => a x (h hx), b⟩

/-- (i): for related P and v the value at v does not depend on the point -/
theorem Rl.const [Nonempty S] (D : Sd K A0 T) {P : Set (W → ℝ)} (PC : P ⊆ Cc K) (sp : Sp T P) {η : (W → ℝ) → ℝ} (hη : ∀ j, ∀ x ∈ Cc K, (∀ y, InC (p y j) (T y x)) → ∀ y, η x = φ j y ⬝ᵥ T y x) {v : W → ℝ} (vC : v ∈ Cc K) (r : Rl K T p P v) :
    ∃ κ : ℝ, ∀ y θ, (∀ a ∈ P, θ ⬝ᵥ T y a = η a) → θ ⬝ᵥ T y v = κ := by
  rcases r with ⟨L, a, b, c⟩ | ⟨j, a, b⟩
  · exact PT4.Jq.const D a sp b η c
  · refine ⟨η v, fun y θ h => ?_⟩
    have e : θ = φ j y := form_un sp fun x hx => by rw [h x hx, hη j x (PC hx) (a x hx) y]
    rw [e, ← hη j v vC b y]

/-- the signs at the generators give the signs at all nonnegative combinations -/
theorem prop (R : Finset (W → ℝ)) (b d d0 : (W → ℝ) → ℝ) (b0 : ∀ r, 0 ≤ b r) (h : ∀ r ∈ R, (d0 r = 0 ∧ d r = 0) ∨ (0 < d0 r ∧ 0 < d r)) : 0 ≤ ∑ r ∈ R, b r * d r ∧ (∑ r ∈ R, b r * d r = 0 → ∑ r ∈ R, b r * d0 r = 0) := by
  have nn : ∀ r ∈ R, 0 ≤ b r * d r := fun r hr => mul_nonneg (b0 r) (by rcases h r hr with q | q; exacts [q.2.ge, q.2.le])
  refine ⟨Finset.sum_nonneg nn, fun e => Finset.sum_eq_zero fun r hr => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).1 e r hr
  rcases h r hr with q | q
  · rw [q.1, mul_zero]
  · rw [(mul_eq_zero.1 this).resolve_right q.2.ne', zero_mul]

/-- THE FUNCTION AT ONE POINT y0 AND ITS NEIGHBOURHOOD -/
theorem loc (G0 : Gauge) (J2 : 2 ≤ Fintype.card J) (C : Cfg p m Z φ a c) (t0 : 0 < τ) (D : Sd K A0 T) (Bo : Bod K T p Z φ c τ) (y0 : S) :
    ∃ (A : Finset (W → ℝ)) (η : (W → ℝ) → ℝ) (N : Set S), A0 ⊆ A ∧ IsOpen N ∧ y0 ∈ N ∧ (∀ g ∈ Cc K, Add (cl A g) η) ∧
      (∀ j, ∀ x ∈ Cc K, (∀ y, InC (p y j) (T y x)) → ∀ y, η x = φ j y ⬝ᵥ T y x) ∧ (∀ x ∈ Cc K, x ≠ 0 → 0 < η x) ∧
      (∀ y ∈ N, ∀ g ∈ Cc K, Sp T (cl A g) → ∀ θ : EV 4, (∀ x ∈ cl A g, θ ⬝ᵥ T y x = η x) → ∀ v ∈ Cc K, 0 ≤ η v - θ ⬝ᵥ T y v ∧ (η v - θ ⬝ᵥ T y v = 0 → Rl K T p (cl A g) v)) ∧
      ∀ y ∈ N, ∀ j, ∀ v ∈ Cc K, 0 ≤ η v - φ j y ⬝ᵥ T y v ∧ (η v - φ j y ⬝ᵥ T y v = 0 → ∀ y', InC (p y' j) (T y' v)) := by
  classical
  have neS : Nonempty S := ⟨y0⟩
  obtain ⟨G, GC, hG⟩ := cl_fin A0 (Cc K)
  have LG : ∀ g ∈ Cc K, Ln K T (cl A0 g) := fun g hg => ln_cl D (Finset.Subset.refl _) hg
  choose! M hM using fun (g : W → ℝ) (hg : g ∈ Cc K) => ((LG g hg).add D y0).ext
  have exN : ∀ g : W → ℝ, ∃ N : EV 4 →ₗ[ℝ] (W → ℝ), g ∈ Cc K → Sp T (cl A0 g) → (∀ a ∈ cl A0 g, N (T y0 a) = a) ∧ (∀ z, N z = 0 → z = 0) ∧ ∀ z, N z ∈ Submodule.span ℝ (cl A0 g) := fun g => by
    by_cases h : g ∈ Cc K ∧ Sp T (cl A0 g)
    · obtain ⟨N, hN⟩ := inv_ex D (LG g h.1) h.2 y0; exact ⟨N, fun _ _ => hN⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose N hN using exN
  have fv : ∀ (f g : W → ℝ), ∃ w : EV 4, ∀ x, w ⬝ᵥ x = f ⬝ᵥ N g x := fun f g => by
    obtain ⟨w, hw⟩ := rep (W := Fin 4) ((dotProductBilin ℝ ℝ f).comp (N g)); exact ⟨w, hw⟩
  choose w hw using fv
  obtain ⟨Ψ, h, h1, h2, h3, h4, h5, h6⟩ := G0 J U Φ _ _ Z _ _ _ J2 (C.at y0) τ t0 ((A0 ×ˢ G).image fun u => w u.1 u.2)
  have fd : ∀ (ψ : EV 4) (g : W → ℝ), ∃ w : W → ℝ, ∀ x, w ⬝ᵥ x = ψ ⬝ᵥ M g x := fun ψ g => by
    obtain ⟨w, hw⟩ := rep ((dotProductBilin ℝ ℝ ψ).comp (M g)); exact ⟨w, hw⟩
  choose e he using fd
  let A : Finset (W → ℝ) := A0 ∪ ((Ψ ×ˢ Ψ) ×ˢ G).image fun u => e (u.1.1 - u.1.2) u.2
  have hA : A0 ⊆ A := Finset.subset_union_left
  let η : (W → ℝ) → ℝ := fun x => h (T y0 x)
  -- one form on each chamber
  have one : ∀ g ∈ Cc K, ∃ ψ ∈ Ψ, ∀ x ∈ cl A g, ψ ⬝ᵥ T y0 x = η x := fun g hg => by
    obtain ⟨ψ, hψ, e1⟩ := h2 (T y0 g)
    refine ⟨ψ, hψ, fun x hx => le_antisymm (h1 _ _ hψ) ?_⟩
    obtain ⟨ψ', hψ', e2⟩ := h2 (T y0 x)
    obtain ⟨g', gG, eg⟩ := hG g hg
    have m1 : g ∈ cl A0 g' := by rw [eg]; exact cl_self _ _
    have m2 : x ∈ cl A0 g' := by rw [eg]; exact cl_mono hA g hx
    have := (hx (e (ψ - ψ') g') (Finset.mem_union_right _ (Finset.mem_image.2 ⟨((ψ, ψ'), g'), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hψ, hψ'⟩, gG⟩, rfl⟩))).1
    rw [he, he, hM g' (GC g' gG) _ m1, hM g' (GC g' gG) _ m2, sub_dotProduct, sub_dotProduct] at this
    have := this (by have := h1 (T y0 g) ψ' hψ'; linarith)
    show h _ ≤ _
    linarith
  have Ad : ∀ g ∈ Cc K, Add (cl A g) η := fun g hg => by
    obtain ⟨ψ, -, k⟩ := one g hg
    have B := (ln_cl D hA hg).add D y0
    exact ⟨B.z, B.a, B.s, fun x hx x' hx' => by rw [← k _ (B.a x hx x' hx'), ← k x hx, ← k x' hx', B.ga x hx x' hx', dotProduct_add],
      fun t ht x hx => by rw [← k _ (B.s t ht x hx), ← k x hx, B.gs t ht x hx, dotProduct_smul]⟩
  have bod : ∀ j, ∀ x ∈ Cc K, (∀ y, InC (p y j) (T y x)) → ∀ y, η x = φ j y ⬝ᵥ T y x := fun j x hx hb y => by
    rw [(Bo.all y0 j x hx (hb y0)).2 y]; exact ((h5 j _).2 (hb y0)).symm
  have ctc : ∀ j, ∀ x ∈ Cc K, φ j y0 ⬝ᵥ T y0 x = η x → ∀ y, InC (p y j) (T y x) := fun j x hx q => (Bo.all y0 j x hx ((h5 j _).1 q)).1
  -- the three cases
  have tri : ∀ g ∈ Cc K, Sp T (cl A g) → ∀ ψ ∈ Ψ, (∀ x ∈ cl A g, ψ ⬝ᵥ T y0 x = η x) → ∀ v ∈ Cc K, ψ ⬝ᵥ T y0 v = η v → Rl K T p (cl A g) v := fun g hg sp ψ hψ k v hv kv => by
    have PC := cl_sub D hA hg
    by_cases q : ∃ j, ψ = φ j y0
    · obtain ⟨j, rfl⟩ := q
      exact .inr ⟨j, fun x hx => ctc j x (PC hx) (k x hx), ctc j v hv kv⟩
    · push Not at q
      rcases h6 ψ hψ q with ⟨j, B, r⟩ | r
      · obtain ⟨L, hL, hx⟩ := Bo.cell j B
        have inL : ∀ x ∈ Cc K, ψ ⬝ᵥ T y0 x = η x → x ∈ L := fun x xC kx => by
          obtain ⟨s, b, s0, b0, hb, e1⟩ := r _ kx
          obtain ⟨x', x1, x2⟩ := hx y0 s b s0 b0 hb
          rwa [D.inj y0 x xC x' (hL.1 x1) (e1.trans x2.symm)]
        exact .inl ⟨L, hL, fun x hx => inL x (PC hx) (k x hx), inL v hv kv⟩
      · obtain ⟨g', gG, eg⟩ := hG g hg
        have sub : cl A g ⊆ cl A0 g' := by rw [eg]; exact cl_mono hA g
        have sp' : Sp T (cl A0 g') := by obtain ⟨b, b1, b2⟩ := sp; exact ⟨b, fun i => sub (b1 i), b2⟩
        obtain ⟨N1, N2, N3⟩ := hN g' (GC g' gG) sp'
        have gm : g ∈ cl A0 g' := sub (cl_self _ _)
        refine .inl ⟨cl A0 g', LG g' (GC g' gG), sub, ?_⟩
        have key : N g' (T y0 v) ∈ cl A0 g' := by
          rw [eg]; intro f hf
          have side := r (w f g') (Finset.mem_image.2 ⟨(f, g'), Finset.mem_product.2 ⟨hf, gG⟩, rfl⟩)
          have eg1 : w f g' ⬝ᵥ T y0 g = f ⬝ᵥ g := by rw [hw, N1 g gm]
          have cg := k g (cl_self _ _)
          rcases lt_trichotomy (f ⬝ᵥ g) 0 with s | s | s
          · refine ⟨fun q => absurd q (not_le.2 s), fun _ => ?_⟩
            rcases side with u | u
            · have := u _ cg; rw [eg1] at this; exact absurd this (not_le.2 s)
            · rw [← hw]; exact u _ kv
          · have z : f ⬝ᵥ N g' (T y0 v) = 0 := by
              refine Submodule.span_induction (p := fun x _ => f ⬝ᵥ x = 0) (fun x hx => ?_) (dotProduct_zero f) (fun x y _ _ a b => by rw [dotProduct_add, a, b, add_zero]) (fun t x _ a => by rw [dotProduct_smul, a, smul_zero]) (N3 (T y0 v))
              rw [eg] at hx
              exact le_antisymm ((hx f hf).2 s.le) ((hx f hf).1 s.ge)
            rw [z]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
          · refine ⟨fun _ => ?_, fun q => absurd q (not_le.2 s)⟩
            rcases side with u | u
            · rw [← hw]; exact u _ kv
            · have := u _ cg; rw [eg1] at this; exact absurd this (not_le.2 s)
        have e1 : T y0 (N g' (T y0 v)) = T y0 v := sub_eq_zero.1 (N2 _ (by rw [map_sub, N1 _ key, sub_self]))
        rwa [D.inj y0 _ ((LG g' (GC g' gG)).1 key) v hv e1] at key
  -- the pieces of eta and their generators
  obtain ⟨H, HC, hH⟩ := cl_fin A (Cc K)
  choose! R R1 R2 using fun (g : W → ℝ) (hg : g ∈ Cc K) => cl_gen A g fun x hx => (cl_sub D hA hg hx).1
  have exθ : ∀ g : W → ℝ, ∃ θ : S → EV 4, (∀ i, Continuous fun y => θ y i) ∧ (g ∈ Cc K → Sp T (cl A g) → ∀ y, ∀ x ∈ cl A g, θ y ⬝ᵥ T y x = η x) := fun g => by
    by_cases q : g ∈ Cc K ∧ Sp T (cl A g)
    · obtain ⟨θ, a, b⟩ := form_ex D (ln_cl D hA q.1) q.2 (Ad g q.1); exact ⟨θ, a, fun _ _ => b⟩
    · exact ⟨0, fun i => continuous_const, fun a b => absurd ⟨a, b⟩ q⟩
  choose θ θc hθ using exθ
  let RR := H.biUnion R
  have cd : ∀ (ϑ : S → EV 4), (∀ i, Continuous fun y => ϑ y i) → ∀ r, Continuous fun y => η r - ϑ y ⬝ᵥ T y r := fun ϑ hc r => by
    have := D.ct r
    have h' : Continuous ϑ := continuous_pi hc
    exact continuous_const.sub (h'.dotProduct this)
  have ev : ∀ᶠ y in 𝓝 y0, (∀ g ∈ H, ∀ r ∈ RR, 0 < η r - θ g y0 ⬝ᵥ T y0 r → 0 < η r - θ g y ⬝ᵥ T y r) ∧ ∀ j, ∀ r ∈ RR, 0 < η r - φ j y0 ⬝ᵥ T y0 r → 0 < η r - φ j y ⬝ᵥ T y r := by
    have one : ∀ (ϑ : S → EV 4), (∀ i, Continuous fun y => ϑ y i) → ∀ r, ∀ᶠ y in 𝓝 y0, 0 < η r - ϑ y0 ⬝ᵥ T y0 r → 0 < η r - ϑ y ⬝ᵥ T y r := fun ϑ hc r => by
      by_cases q : 0 < η r - ϑ y0 ⬝ᵥ T y0 r
      · exact ((cd ϑ hc r).continuousAt.eventually (lt_mem_nhds q)).mono fun y hy _ => hy
      · exact .of_forall fun y hy => absurd hy q
    refine .and ((Finset.eventually_all H).2 fun g _ => (Finset.eventually_all RR).2 fun r _ => one _ (θc g) r) (eventually_all.2 fun j => (Finset.eventually_all RR).2 fun r _ => one _ (C.fc j) r)
  obtain ⟨V, hV, Vo, Vy⟩ := eventually_nhds_iff.1 ev
  -- a linear difference at v from the generators
  have dec : ∀ v ∈ Cc K, ∃ (R' : Finset (W → ℝ)) (b : (W → ℝ) → ℝ), (∀ r ∈ R', r ∈ RR ∧ r ∈ Cc K) ∧ (∀ r, 0 ≤ b r) ∧ ∀ y (θ : EV 4), η v - θ ⬝ᵥ T y v = ∑ r ∈ R', b r * (η r - θ ⬝ᵥ T y r) := fun v hv => by
    obtain ⟨g, gH, eg⟩ := hH v hv
    have vm : v ∈ cl A g := by rw [eg]; exact cl_self _ _
    obtain ⟨b, b0, eb⟩ := R2 g (HC g gH) v vm
    refine ⟨R g, b, fun r hr => ⟨Finset.mem_biUnion.2 ⟨g, gH, hr⟩, cl_sub D hA (HC g gH) (R1 g (HC g gH) r hr)⟩, b0, fun y θ => ?_⟩
    have s1 := ((Ad g (HC g gH)).sum (R g) b id (fun r _ => b0 r) fun r hr => R1 g (HC g gH) r hr).2
    have s2 := (((ln_cl D hA (HC g gH)).add D y).sum (R g) b id (fun r _ => b0 r) fun r hr => R1 g (HC g gH) r hr).2
    simp only [id] at s1 s2
    rw [← eb] at s1 s2
    rw [s1, s2, dotProduct_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_sub]
  refine ⟨A, η, V, hA, Vo, Vy, Ad, bod, fun x hx x0 => h3 _ fun q => x0 ?_, fun y hy g hg sp ϑ hϑ v hv => ?_, fun y hy j v hv => ?_⟩
  · have z : (0 : W → ℝ) ∈ Cc K := (LG x hx).1 (LG x hx).2.1
    refine D.inj y0 x hx 0 z ?_
    have := D.hm y0 0 0 le_rfl; rw [zero_smul, zero_smul] at this
    rw [q, this]
  · obtain ⟨g', gH, eg⟩ := hH g hg
    obtain ⟨ψ, hψ, kψ⟩ := one g hg
    have sp' : Sp T (cl A g') := by rw [eg]; exact sp
    have PC := cl_sub D hA hg
    have e1 : ϑ = θ g' y := form_un sp fun x hx => by rw [hϑ x hx, hθ g' (HC g' gH) sp' y x (by rw [eg]; exact hx)]
    have e0 : ψ = θ g' y0 := form_un sp fun x hx => by rw [kψ x hx, hθ g' (HC g' gH) sp' y0 x (by rw [eg]; exact hx)]
    obtain ⟨R', b, r1, b0, r2⟩ := dec v hv
    have sg : ∀ r ∈ R', (η r - ψ ⬝ᵥ T y0 r = 0 ∧ η r - ϑ ⬝ᵥ T y r = 0) ∨ (0 < η r - ψ ⬝ᵥ T y0 r ∧ 0 < η r - ϑ ⬝ᵥ T y r) := fun r hr => by
      obtain ⟨m1, m2⟩ := r1 r hr
      rcases (sub_nonneg.2 (h1 (T y0 r) ψ hψ)).eq_or_lt with q | q
      · have q' : η r - ψ ⬝ᵥ T y0 r = 0 := q.symm
        obtain ⟨κ, hκ⟩ := (tri g hg sp ψ hψ kψ r m2 (sub_eq_zero.1 q').symm).const (φ := φ) D PC sp bod m2
        exact .inl ⟨q', by rw [hκ y ϑ hϑ, ← hκ y0 ψ kψ]; exact q'⟩
      · refine .inr ⟨q, ?_⟩
        have := (hV y hy).1 g' gH r m1
        rw [← e0, ← e1] at this; exact this q
    obtain ⟨p1, p2⟩ := prop R' b (fun r => η r - ϑ ⬝ᵥ T y r) (fun r => η r - ψ ⬝ᵥ T y0 r) b0 sg
    rw [r2 y ϑ]
    exact ⟨p1, fun q => tri g hg sp ψ hψ kψ v hv (by have := p2 q; rw [← r2 y0 ψ] at this; linarith)⟩
  · obtain ⟨R', b, r1, b0, r2⟩ := dec v hv
    have sg : ∀ r ∈ R', (η r - φ j y0 ⬝ᵥ T y0 r = 0 ∧ η r - φ j y ⬝ᵥ T y r = 0) ∨ (0 < η r - φ j y0 ⬝ᵥ T y0 r ∧ 0 < η r - φ j y ⬝ᵥ T y r) := fun r hr => by
      obtain ⟨m1, m2⟩ := r1 r hr
      rcases (sub_nonneg.2 (h1 (T y0 r) _ (h4 j))).eq_or_lt with q | q
      · have q' : η r - φ j y0 ⬝ᵥ T y0 r = 0 := q.symm
        exact .inl ⟨q', by rw [bod j r m2 (ctc j r m2 (sub_eq_zero.1 q').symm) y, sub_self]⟩
      · exact .inr ⟨q, (hV y hy).2 j r m1 q⟩
    obtain ⟨p1, p2⟩ := prop R' b (fun r => η r - φ j y ⬝ᵥ T y r) (fun r => η r - φ j y0 ⬝ᵥ T y0 r) b0 sg
    rw [r2 y (φ j y)]
    exact ⟨p1, fun q => ctc j v hv (by have := p2 q; rw [← r2 y0 (φ j y0)] at this; linarith)⟩

end

end PT4.Jq

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutForms
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: cut edges

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2

open Module Matrix

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet isFacet_iff face_vertex finrank_Eh)

open scoped Classical

section core

variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [Fintype ι]

/-- what the forms `h i`, `i ∈ W`, of the facets through an edge, the form `one` and the form `τ` of the edge say: `e` is the middle and `e ± f` are the ends of the edge -/
structure Fr (W : Set ι) (h : ι → Dual ℝ E) (one τ : Dual ℝ E) (e f : E) : Prop where
  he : ∀ i ∈ W, h i e = 0
  hf : ∀ i ∈ W, h i f = 0
  e1 : one e = 1
  eτ : τ e = 0
  f1 : one f = 0
  fτ : τ f = 1
  ker : ∀ z, (∀ i ∈ W, h i z = 0) → ∃ α β : ℝ, z = α • e + β • f
  dual : ∀ i ∈ W, ∃ z, h i z = 1 ∧ (∀ j ∈ W, j ≠ i → h j z = 0) ∧ one z = 0 ∧ τ z = 0

/-- a cut along the edge -/
noncomputable def Ct (W : Set ι) (h : ι → Dual ℝ E) (one τ : Dual ℝ E) (a : ι → ℝ) (ε κη : ℝ) : Dual ℝ E :=
  (∑ i, if i ∈ W then a i • h i else 0) - ε • (one + κη • τ)

theorem Ct_apply (W : Set ι) (h : ι → Dual ℝ E) (one τ : Dual ℝ E) (a : ι → ℝ) (ε κη : ℝ) (z : E) :
    Ct W h one τ a ε κη z = (∑ i, if i ∈ W then a i * h i z else 0) - ε * (one z + κη * τ z) := by
  unfold Ct
  rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

variable {W : Set ι} {h h' h'' : ι → Dual ℝ E} {one τ τ' τ'' : Dual ℝ E} {e f e' f' e'' f'' : E}

theorem Ct_ker (a : ι → ℝ) (ε κη : ℝ) {z : E} (hz : ∀ i ∈ W, h i z = 0) : Ct W h one τ a ε κη z = - (ε * (one z + κη * τ z)) := by
  rw [Ct_apply, Finset.sum_eq_zero, zero_sub]
  intro i _; split_ifs with q; exacts [by rw [hz i q, mul_zero], rfl]

/-- the map of the planes over the edge -/
theorem plane (F' : Fr W h' one τ' e' f') (F'' : Fr W h'' one τ'' e'' f'') {A : E →ₗ[ℝ] E} (hA : ∀ i ∈ W, ∃ c : ℝ, 0 < c ∧ ∀ z, h'' i (A z) = c * h' i z)
    {R : Type} {a : R → ι → ℝ} {ε' ε'' : ℝ} (p' : 0 < ε') (p'' : 0 < ε'') {k' k'' : R → ℝ}
    (hC : ∀ r, ∃ c : ℝ, 0 < c ∧ ∀ z, Ct W h'' one τ'' (a r) ε'' (k'' r) (A z) = c * Ct W h' one τ' (a r) ε' (k' r) z) :
    ∃ p q u s : ℝ, A e' = p • e'' + q • f'' ∧ A f' = u • e'' + s • f'' ∧ ∀ r, 0 < p + k'' r * q ∧ u + k'' r * s = k' r * (p + k'' r * q) := by
  obtain ⟨p, q, h1⟩ := F''.ker (A e') fun i hi => by obtain ⟨c, -, hc⟩ := hA i hi; rw [hc, F'.he i hi, mul_zero]
  obtain ⟨u, s, h2⟩ := F''.ker (A f') fun i hi => by obtain ⟨c, -, hc⟩ := hA i hi; rw [hc, F'.hf i hi, mul_zero]
  refine ⟨p, q, u, s, h1, h2, fun r => ?_⟩
  obtain ⟨c, c0, hc⟩ := hC r
  have k1 : ∀ α β : ℝ, ∀ i ∈ W, h'' i (α • e'' + β • f'') = 0 := fun α β i hi => by rw [map_add, map_smul, map_smul, F''.he i hi, F''.hf i hi, smul_zero, smul_zero, add_zero]
  have a1 := hc e'
  have a2 := hc f'
  rw [h1, Ct_ker _ _ _ (k1 p q), Ct_ker _ _ _ F'.he] at a1
  rw [h2, Ct_ker _ _ _ (k1 u s), Ct_ker _ _ _ F'.hf] at a2
  simp only [map_add, map_smul, smul_eq_mul, F''.e1, F''.f1, F''.eτ, F''.fτ, F'.e1, F'.f1, F'.eτ, F'.fτ, mul_zero, mul_one, add_zero, zero_add] at a1 a2
  have e1 : ε'' * (p + k'' r * q) = c * ε' := by linarith
  have pos : 0 < p + k'' r * q := pos_of_mul_pos_right (by rw [e1]; exact mul_pos c0 p') p''.le
  refine ⟨pos, mul_left_cancel₀ p''.ne' ?_⟩
  linear_combination -a2 - k' r * e1

/-- if the forms and three cuts with the slopes `0, ζ, 2ζ` are eigenvectors, the map is a multiple of the identity -/
theorem same (F : Fr W h one τ e f) {A : E →ₗ[ℝ] E} (hA : ∀ i ∈ W, ∃ c : ℝ, 0 < c ∧ ∀ z, h i (A z) = c * h i z)
    {a : Fin 3 → ι → ℝ} {ε : ℝ} (ε0 : 0 < ε) {ζ : ℝ} (ζ0 : ζ ≠ 0)
    (hC : ∀ r : Fin 3, ∃ c : ℝ, 0 < c ∧ ∀ z, Ct W h one τ (a r) ε ((r : ℕ) * ζ) (A z) = c * Ct W h one τ (a r) ε ((r : ℕ) * ζ) z)
    (hB : ∀ i ∈ W, a 0 i - 2 * a 1 i + a 2 i ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z := by
  obtain ⟨p, q, u, s, h1, h2, h3⟩ := plane F F hA ε0 ε0 hC
  have r0 := h3 0
  have r1 := (h3 1).2
  have r2 := (h3 2).2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at r0 r1 r2
  obtain ⟨p0, u0⟩ := r0
  have q0 : q = 0 := by
    have : ζ * ζ * q = 0 := by rw [u0] at r1 r2; linear_combination r1 - r2 / 2
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero ζ0 ζ0)
  have s0 : s = p := by rw [u0, q0] at r1; exact mul_left_cancel₀ ζ0 (by linear_combination r1)
  rw [q0, zero_smul, add_zero] at h1
  rw [u0, s0, zero_smul, zero_add] at h2
  -- the cuts have the eigenvalue p
  have hC' : ∀ (r : Fin 3) z, Ct W h one τ (a r) ε ((r : ℕ) * ζ) (A z) = p * Ct W h one τ (a r) ε ((r : ℕ) * ζ) z := fun r z => by
    obtain ⟨c, -, hc⟩ := hC r
    have := hc e
    rw [h1, map_smul, Ct_ker _ _ _ F.he, F.e1, F.eτ, smul_eq_mul] at this
    have : c = p := mul_right_cancel₀ ε0.ne' (by linear_combination this)
    rw [← this]; exact hc z
  refine ⟨p, p0, fun z => ?_⟩
  -- the dual vectors
  have key : ∀ i ∈ W, ∀ y, h i y = 1 → (∀ j ∈ W, j ≠ i → h j y = 0) → one y = 0 → τ y = 0 → A y = p • y := by
    intro i hi y y1 y2 y3 y4
    obtain ⟨c, -, hc⟩ := hA i hi
    obtain ⟨α, β, hk⟩ := F.ker (A y - c • y) fun j hj => by
      rw [map_sub, map_smul]
      by_cases q : j = i
      · rw [q, hc, y1]; simp
      · obtain ⟨c', -, hc'⟩ := hA j hj
        rw [hc', y2 j hj q]; simp
    have hk : A y = c • y + (α • e + β • f) := by rw [← hk]; abel
    have cy : ∀ r : Fin 3, Ct W h one τ (a r) ε ((r : ℕ) * ζ) y = a r i := fun r => by
      rw [Ct_apply, y3, y4, Finset.sum_eq_single i]
      · rw [ite_eq_left hi, y1]; ring
      · intro j _ q; split_ifs with w; exacts [by rw [y2 j w q, mul_zero], rfl]
      · exact fun q => absurd (Finset.mem_univ i) q
    have ck : ∀ r : Fin 3, (c - p) * a r i = ε * (α + (r : ℕ) * ζ * β) := fun r => by
      have := hC' r y
      rw [hk, map_add, map_smul, cy, Ct_ker (z := α • e + β • f) _ _ _ fun j hj => by rw [map_add, map_smul, map_smul, F.he j hj, F.hf j hj, smul_zero, smul_zero, add_zero]] at this
      simp only [map_add, map_smul, smul_eq_mul, F.e1, F.f1, F.eτ, F.fτ, mul_zero, mul_one, add_zero, zero_add] at this
      linear_combination this
    have c0 := ck 0
    have c1 := ck 1
    have c2 := ck 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at c0 c1 c2
    have cp : c - p = 0 := by
      have : (c - p) * (a 0 i - 2 * a 1 i + a 2 i) = 0 := by linear_combination c0 - 2 * c1 + c2
      exact (mul_eq_zero.1 this).resolve_right (hB i hi)
    have α0 : α = 0 := by rw [cp, zero_mul] at c0; exact (mul_eq_zero.1 c0.symm).resolve_left ε0.ne'
    have β0 : β = 0 := by
      rw [cp, zero_mul, α0, zero_add] at c1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 c1.symm).resolve_left ε0.ne')).resolve_left ζ0
    rw [hk, α0, β0, zero_smul, zero_smul, add_zero, add_zero, sub_eq_zero.1 cp]
  choose! d d1 d2 d3 d4 using F.dual
  obtain ⟨α, β, hz⟩ := F.ker (z - ∑ i, if i ∈ W then h i z • d i else 0) fun j hj => by
    rw [map_sub, map_sum, Finset.sum_eq_single j]
    · rw [ite_eq_left hj, map_smul, d1 j hj, smul_eq_mul, mul_one, sub_self]
    · intro i _ q; split_ifs with w; exacts [by rw [map_smul, d2 i w j hj (Ne.symm q), smul_zero], map_zero _]
    · exact fun q => absurd (Finset.mem_univ j) q
  have hz : z = α • e + β • f + ∑ i, if i ∈ W then h i z • d i else 0 := by rw [← hz]; abel
  have hs : A (∑ i, if i ∈ W then h i z • d i else 0) = p • ∑ i, if i ∈ W then h i z • d i else 0 := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with w
    · rw [map_smul, key i w (d i) (d1 i w) (d2 i w) (d3 i w) (d4 i w), smul_comm]
    · rw [map_zero, smul_zero]
  rw [hz, map_add, hs, map_add, map_smul, map_smul, h1, h2, smul_add, smul_add, smul_comm α, smul_comm β]

end core

variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

/-- the orthogonal matrix `M` is a reflection: the orthogonal reflection in the hyperplane `n^⊥` -/
def IsRefl {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop := ∃ u : Fin d → ℝ, u ≠ 0 ∧ ∀ x, M *ᵥ x = x - (2 * (u ⬝ᵥ x) / (u ⬝ᵥ u)) • u

/-- `{v, w}` is an edge of the graph `Γ₀`: an edge of `X_y` with both ends in `V₀` -/
def Eg (X : S → V → Fin (m + 1) → ℝ) (V0 : Set V) (v w : V) : Prop := v ∈ V0 ∧ w ∈ V0 ∧ v ≠ w ∧ ∀ y, IsFace (X y) {v, w}

/-- `Z` is the set of names of a facet of `X_y` -/
def Fc (X : S → V → Fin (m + 1) → ℝ) (Z : Set V) : Prop := ∀ y, IsFacet (X y) Z

/-- A `G`-CARRIER (Section "Carriers with a group", (eq:equi), (P1)-(P3), (G1)-(G4)). `s(v, w)` is the unordered pair of `v` and `w`; `d = m + 1`. -/
structure Carrier (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (X : S → V → Fin (m + 1) → ℝ) (V0 : Set V) : Prop where
  poly : ∀ y, IsPolytope (X y)
  reg : ∀ a k, PT4.G.Reg (Subtype.val : S → Fin n → ℝ) fun y => X y a k
  lat : ∀ y y', IsCombIso (X y) (X y') (Equiv.refl V)
  equi : ∀ g y a, X (g • y) (g • a) = (ρ g).1 *ᵥ X y a
  inv0 : ∀ (g : G) a, a ∈ V0 → g • a ∈ V0
  P1 : ∀ v ∈ V0, ∀ y, Nat.card {Z : Set V // IsFacet (X y) Z ∧ v ∈ Z} = m + 1
  P2 : ∀ v ∈ V0, ∀ w ∈ V0, Relation.ReflTransGen (Eg X V0) v w
  P3 : ∀ a, a ∉ V0 → ∀ y, finrank ℝ (Submodule.span ℝ {φ | ∃ Z, IsFacet (X y) Z ∧ a ∈ Z ∧ (∃ v ∈ V0, v ∈ Z) ∧ φ = HF (X y) Z}) = m + 1
  G1 : ∀ v ∈ V0, ∀ g : G, g • v = v → g = 1
  G2 : ∀ v w w', Eg X V0 v w → Eg X V0 v w' → w ≠ w' → ∀ g : G, s(g • v, g • w) ≠ s(v, w')
  G3 : ∀ g : G, g ≠ 1 → ∀ v w, Eg X V0 v w → s(g • v, g • w) = s(v, w) → IsRefl (ρ g).1 ∧ ∀ Z, Fc X Z → v ∈ Z → w ∈ Z → (g • ·) '' Z = Z
  G4 : ∃ v w, Eg X V0 v w ∧ ∀ g : G, s(g • v, g • w) = s(v, w) → g = 1

/-- the hypothesis on the reflections: no reflection in `G` fixes a point of `S` -/
def NoFix (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (S : Set (Fin n → ℝ)) [MulAction G S] : Prop := ∀ g : G, IsRefl (ρ g).1 → ∀ y : S, g • y ≠ y

/-- `|y|²` -/
def nsq (y : Fin n → ℝ) : ℝ := ∑ i, y i ^ 2

theorem nsq_nonneg (y : Fin n → ℝ) : 0 ≤ nsq y := Finset.sum_nonneg fun i _ => sq_nonneg _

/-! ### 3. The slopes and the cuts -/
/-- `b(y) = (y, 1)/(1 + |y|²)`; the index `none` is the last one -/
noncomputable def bb (y : Fin n → ℝ) : Option (Fin n) → ℝ
  | some i => y i / (1 + nsq y)
  | none => 1 / (1 + nsq y)

/-- the names of the slopes of a free edge: `0, 1/4, 1/2; (6 + b_i)/8` -/
inductive FI (n : ℕ)
  | c0 | c1 | c2
  | co (i : Option (Fin n))

/-- the names of the slopes of a mirror edge: `0; o_i/2, o_i, o_i³; o_i e_j` -/
inductive MI (n : ℕ)
  | zero
  | half (i : Fin n) | one (i : Fin n) | cube (i : Fin n)
  | mix (i : Fin n) (j : Option (Fin n))

/-- the names of the slopes; `t = none`: a free edge, `t = some s`: a mirror edge with the reflection `s` -/
def Idx (n : ℕ) : Option G → Type
  | none => FI n
  | some _ => MI n

/-- `o_i = (b_i - b_i ∘ s)/2` and `e_i = (b_i + b_i ∘ s)/2` -/
noncomputable def oo (s : G) (i : Option (Fin n)) (y : S) : ℝ := (bb y.1 i - bb (s • y).1 i) / 2

noncomputable def ee (s : G) (i : Option (Fin n)) (y : S) : ℝ := (bb y.1 i + bb (s • y).1 i) / 2

/-- the slopes, (eq:slopes) -/
noncomputable def slo : (t : Option G) → Idx n t → S → ℝ
  | none, .c0, _ => 0
  | none, .c1, _ => 1 / 4
  | none, .c2, _ => 1 / 2
  | none, .co i, y => (6 + bb y.1 i) / 8
  | some _, .zero, _ => 0
  | some s, .half i, y => oo s (some i) y / 2
  | some s, .one i, y => oo s (some i) y
  | some s, .cube i, y => oo s (some i) y ^ 3
  | some s, .mix i j, y => oo s (some i) y * ee s j y

/-- `some s` if the element `s ≠ 1` keeps the edge `{v, w}` (a mirror edge), `none` if there is none (a free edge) -/
noncomputable def turn (G : Type) [Group G] [MulAction G V] (p : V × V) : Option G :=
  if h : ∃ s : G, s ≠ 1 ∧ s(s • p.1, s • p.2) = s(p.1, p.2) then some h.choose else none

/-- `τ_l(x) = 2⟨x - (v+w)/2, w - v⟩/|w - v|²` as a form on `E` -/
noncomputable def ta {d : ℕ} (v w : Fin d → ℝ) : Dual ℝ (Eh d) :=
  (2 / ((w - v) ⬝ᵥ (w - v))) • (dt (w - v) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ) - ((w - v) ⬝ᵥ ((1 / 2 : ℝ) • (v + w))) • LinearMap.fst ℝ ℝ (Fin d → ℝ))

/-- (eq:B): the second difference of the entries at the first three slopes of a free edge, and at `0, o_i/2, o_i` of a mirror edge, is not 0 -/
def NonDeg : (t : Option G) → (Idx n t → ℝ) → Prop
  | none, a => a .c0 - 2 * a .c1 + a .c2 ≠ 0
  | some _, a => ∀ i, a .zero - 2 * a (.half i) + a (.one i) ≠ 0

/-- the choices for the cuts: one edge `rep l` with an order of its ends in each orbit of edges `l` of `Γ₀`, an element `mv l` with `l = (mv l) (rep l)`,
the vectors `a^r_l` with (eq:B), `κ ∈ (0, 1)` and `ε(y) = (C (1 + |y|²)^k)⁻¹` -/
structure CutData (G : Type) [Group G] [MulAction G V] (X : S → V → Fin (m + 1) → ℝ) (V0 : Set V) where
  rep : Sym2 V → V × V
  mv : Sym2 V → G
  edge : ∀ v w, Eg X V0 v w → Eg X V0 (rep s(v, w)).1 (rep s(v, w)).2
  mv_rep : ∀ v w, Eg X V0 v w → s(mv s(v, w) • (rep s(v, w)).1, mv s(v, w) • (rep s(v, w)).2) = s(v, w)
  orbit : ∀ v w, Eg X V0 v w → ∀ g : G, rep s(g • v, g • w) = rep s(v, w)
  a : (p : V × V) → Idx n (turn G p) → Set V → ℝ
  eqB : ∀ v w, Eg X V0 v w → ∀ Z, Fc X Z → (rep s(v, w)).1 ∈ Z → (rep s(v, w)).2 ∈ Z → NonDeg (turn G (rep s(v, w))) fun r => a (rep s(v, w)) r Z
  κ : ℝ
  κ0 : 0 < κ
  κ1 : κ < 1
  C : ℕ
  C0 : 0 < C
  k : ℕ

variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V}

/-- `ε(y)` -/
noncomputable def CutData.ep (D : CutData G X V0) (y : S) : ℝ := ((D.C : ℝ) * (1 + nsq y.1) ^ D.k)⁻¹

theorem CutData.ep_pos (D : CutData G X V0) (y : S) : 0 < D.ep y :=
  inv_pos.2 (mul_pos (Nat.cast_pos.2 D.C0) (pow_pos (by have := nsq_nonneg y.1; linarith) _))

/-- the first formula of (eq:cuts), for an edge `p = (v, w)` with an order of its ends:
`E^r_p[y] = Σ_{H ⊃ p} a^r_{p,H} H[y] - ε(y)(1 + κ η_r(y) τ_p[y])` -/
noncomputable def CutData.Eo (D : CutData G X V0) (p : V × V) (r : Idx n (turn G p)) (y : S) : Dual ℝ (Eh (m + 1)) :=
  Ct {Z | Fc X Z ∧ p.1 ∈ Z ∧ p.2 ∈ Z} (HF (X y)) (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)) (ta (X y p.1) (X y p.2)) (D.a p r) (D.ep y) (D.κ * slo (turn G p) r y)

/-- the second formula of (eq:cuts): `E^r_{gl}[y](x) = E^r_l[g⁻¹y](g⁻¹x)` for the chosen edge `l = rep l'` and the chosen `g = mv l'` -/
noncomputable def CutData.Ec (D : CutData G X V0) (ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) (l : Sym2 V) (r : Idx n (turn G (D.rep l))) (y : S) : Dual ℝ (Eh (m + 1)) :=
  D.Eo (D.rep l) r ((D.mv l)⁻¹ • y) ∘ₗ ac (ρ (D.mv l)⁻¹).1

variable {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

theorem det_sq (g : G) : (ρ g).1.det * (ρ g).1.det = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).1 (ρ g).2
  have := congrArg Matrix.det h
  rwa [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at this

theorem mx_dot (g : G) (u w : Fin (m + 1) → ℝ) : ((ρ g).1 *ᵥ u) ⬝ᵥ ((ρ g).1 *ᵥ w) = u ⬝ᵥ w := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).1 (ρ g).2
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, h, Matrix.one_mulVec]

theorem ac_mul (g h : G) (z : Eh (m + 1)) : ac (ρ g).1 (ac (ρ h).1 z) = ac (ρ (g * h)).1 z := by
  rw [ac_apply, ac_apply, ac_apply, map_mul]
  show (z.1, (ρ g).1 *ᵥ ((ρ h).1 *ᵥ z.2)) = (z.1, ((ρ g).1 * (ρ h).1) *ᵥ z.2)
  rw [Matrix.mulVec_mulVec]

theorem ac_one (z : Eh (m + 1)) : ac (ρ 1).1 z = z := by
  rw [ac_apply, map_one]
  show (z.1, (1 : Matrix _ _ ℝ) *ᵥ z.2) = z
  rw [Matrix.one_mulVec]

theorem ta_iso (g : G) (v w : Fin (m + 1) → ℝ) (z : Eh (m + 1)) : ta ((ρ g).1 *ᵥ v) ((ρ g).1 *ᵥ w) (ac (ρ g).1 z) = ta v w z := by
  show 2 / _ * ((((ρ g).1 *ᵥ w - (ρ g).1 *ᵥ v) ⬝ᵥ ((ρ g).1 *ᵥ z.2)) - (((ρ g).1 *ᵥ w - (ρ g).1 *ᵥ v) ⬝ᵥ ((1 / 2 : ℝ) • ((ρ g).1 *ᵥ v + (ρ g).1 *ᵥ w))) * z.1) = _
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_add, ← Matrix.mulVec_smul, mx_dot, mx_dot, mx_dot]; rfl

theorem ta_swap (v w : Fin (m + 1) → ℝ) (z : Eh (m + 1)) : ta w v z = - ta v w z := by
  show 2 / _ * (((v - w) ⬝ᵥ z.2) - ((v - w) ⬝ᵥ ((1 / 2 : ℝ) • (w + v))) * z.1) = -(2 / _ * (((w - v) ⬝ᵥ z.2) - ((w - v) ⬝ᵥ ((1 / 2 : ℝ) • (v + w))) * z.1))
  rw [show v - w = -(w - v) by abel, add_comm w v, neg_dotProduct_neg]
  simp only [neg_dotProduct]; ring

theorem fac_const (C : Carrier ρ X V0) {y : S} {Z : Set V} (h : IsFacet (X y) Z) : Fc X Z := fun y' => by
  have e : ∀ Z, IsFace (X y) Z ↔ IsFace (X y') Z := fun Z => by have := C.lat y y' Z; rwa [Equiv.coe_refl, Set.image_id] at this
  exact ⟨(e Z).1 h.1, h.2.1, fun Z' h1 h2 => h.2.2 Z' ((e Z').2 h1) h2⟩

theorem HF_smul (C : Carrier ρ X V0) (g : G) (y : S) (Z : Set V) (z : Eh (m + 1)) : HF (X (g • y)) ((g • ·) '' Z) (ac (ρ g).1 z) = HF (X y) Z z :=
  HF_iso (det_sq g) (MulAction.toPerm g) (fun a => C.equi g y a) Z z

theorem face_smul (C : Carrier ρ X V0) (g : G) (y : S) {Z : Set V} (h : IsFace (X y) Z) : IsFace (X (g • y)) ((g • ·) '' Z) := by
  obtain ⟨f, f0, f1⟩ := (PT4.GConv.isFace_vf _ _).1 h
  refine (PT4.GConv.isFace_vf _ _).2 ⟨f ∘ₗ ac (ρ g⁻¹).1, ?_, fun i hi => ?_⟩
  all_goals have e : ∀ a, (f ∘ₗ ac (ρ g⁻¹).1) (hom (X (g • y)) (g • a)) = f (hom (X y) a) := fun a => by
              have : hom (X (g • y)) (g • a) = ac (ρ g).1 (hom (X y) a) := by rw [ac_hom, ← C.equi]
              rw [LinearMap.comp_apply, this, ac_mul, inv_mul_cancel, ac_one]
  · rintro _ ⟨a, ha, rfl⟩; exact (e a).trans (f0 a ha)
  · have := e (g⁻¹ • i); rw [smul_inv_smul] at this
    rw [this]; exact f1 _ fun q => hi ⟨_, q, smul_inv_smul g i⟩

theorem face_smul' (C : Carrier ρ X V0) (g : G) {Z : Set V} (h : ∀ y, IsFace (X y) Z) (y : S) : IsFace (X y) ((g • ·) '' Z) := by
  have := face_smul C g (g⁻¹ • y) (h _); rwa [smul_inv_smul] at this

theorem eg_smul (C : Carrier ρ X V0) (g : G) {v w : V} (h : Eg X V0 v w) : Eg X V0 (g • v) (g • w) :=
  ⟨C.inv0 g v h.1, C.inv0 g w h.2.1, fun q => h.2.2.1 (smul_left_cancel g q), fun y => by have := face_smul' C g h.2.2.2 y; rwa [Set.image_pair] at this⟩

theorem fc_smul (C : Carrier ρ X V0) (g : G) {Z : Set V} (h : Fc X Z) : Fc X ((g • ·) '' Z) := fun y => by
  refine ⟨face_smul' C g (fun y => (h y).1) y, fun q => (h y).2.1 ?_, fun Z' h1 h2 => ?_⟩
  · exact (MulAction.injective g).image_injective (q.trans (Set.image_univ_of_surjective (MulAction.surjective g)).symm)
  · have cc : ∀ T : Set V, (g • ·) '' ((g⁻¹ • ·) '' T) = T := fun T => by rw [Set.image_image]; simp
    have h1' : ∀ y, IsFace (X y) Z' := fun y' => by have := C.lat y y' Z'; rw [Equiv.coe_refl, Set.image_id] at this; exact this.1 h1
    rcases (h y).2.2 ((g⁻¹ • ·) '' Z') (face_smul' C g⁻¹ h1' y) (fun a ha => ⟨g • a, h2 ⟨a, ha, rfl⟩, inv_smul_smul g a⟩) with q | q
    · left; rw [← cc Z', q]
    · right; rw [← cc Z', q]; exact Set.image_univ_of_surjective (MulAction.surjective g)

/-- an element `s ≠ 1` that keeps an edge exchanges its ends and has the order 2 -/
theorem mirror (C : Carrier ρ X V0) {v w : V} (e : Eg X V0 v w) {s : G} (s1 : s ≠ 1) (h : s(s • v, s • w) = s(v, w)) : s • v = w ∧ s • w = v ∧ s * s = 1 := by
  rcases Sym2.eq_iff.1 h with ⟨a, -⟩ | ⟨a, b⟩
  · exact absurd (C.G1 v e.1 s a) s1
  · exact ⟨a, b, C.G1 v e.1 _ (by rw [mul_smul, a, b])⟩

theorem turn_some {p : V × V} {s : G} (h : turn G p = some s) : s ≠ 1 ∧ s(s • p.1, s • p.2) = s(p.1, p.2) := by
  unfold turn at h
  split_ifs at h with q
  · rw [← Option.some.inj h]; exact q.choose_spec

theorem turn_none {p : V × V} (h : turn G p = none) (g : G) (hg : s(g • p.1, g • p.2) = s(p.1, p.2)) : g = 1 := by
  unfold turn at h
  split_ifs at h with q
  by_contra r; exact q ⟨g, r, hg⟩

theorem turn_eq (C : Carrier ρ X V0) {p : V × V} (e : Eg X V0 p.1 p.2) {h : G} (h1 : h ≠ 1) (hk : s(h • p.1, h • p.2) = s(p.1, p.2)) : turn G p = some h := by
  rcases q : turn G p with _ | s
  · exact absurd (turn_none q h hk) h1
  · obtain ⟨a, b⟩ := turn_some q
    have := (mirror C e a b).1.trans (mirror C e h1 hk).1.symm
    have : h⁻¹ * s = 1 := C.G1 _ e.1 _ (by rw [mul_smul, this, inv_smul_smul])
    rw [← inv_mul_eq_one.1 this]

/-- (eq:odd): the slopes of a mirror edge are odd -/
theorem slo_odd {t : Option G} {s : G} (ht : t = some s) (ss : s * s = 1) (r : Idx n t) (y : S) : slo t r (s • y) = - slo t r y := by
  subst ht
  have e : s • s • y = y := by rw [← mul_smul, ss, one_smul]
  have o : ∀ i, oo s i (s • y) = - oo s i y := fun i => by unfold oo; rw [e]; ring
  have o' : ∀ i, ee s i (s • y) = ee s i y := fun i => by unfold ee; rw [e]; ring
  cases r <;> simp only [slo, o, o'] <;> ring

theorem ep_smul (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) (g : G) (y : S) : D.ep (g • y) = D.ep y := by
  unfold CutData.ep; rw [hn]

/-- the first formula of (eq:cuts) is kept by an element that keeps the edge -/
theorem Eo_keep (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {p : V × V} (e : Eg X V0 p.1 p.2) (h : G)
    (hk : s(h • p.1, h • p.2) = s(p.1, p.2)) (r : Idx n (turn G p)) (y : S) (z : Eh (m + 1)) : D.Eo p r (h • y) (ac (ρ h).1 z) = D.Eo p r y z := by
  by_cases h1 : h = 1
  · rw [h1, one_smul, ac_one]
  obtain ⟨m1, m2, m3⟩ := mirror C e h1 hk
  have t1 := turn_eq C e h1 hk
  unfold CutData.Eo
  rw [Ct_apply, Ct_apply, ep_smul hn, slo_odd t1 m3]
  congr 1
  · refine Finset.sum_congr rfl fun Z _ => ?_
    split_ifs with q
    · have := HF_smul C h y Z z
      rw [(C.G3 h h1 _ _ e hk).2 Z q.1 q.2.1 q.2.2] at this
      rw [this]
    · rfl
  · have a1 : X (h • y) p.1 = (ρ h).1 *ᵥ X y p.2 := by rw [← C.equi, m2]
    have a2 : X (h • y) p.2 = (ρ h).1 *ᵥ X y p.1 := by rw [← C.equi, m1]
    rw [a1, a2, ta_iso, ta_swap]
    show _ * (z.1 + _) = _ * (z.1 + _)
    ring

/-- SOURCE: "The second formula in (eq:cuts) does not depend on the choice of g.
So E^r_{gl}[gy](gx) = E^r_l[y](x) for all edges l of Γ₀ and all g ∈ G."
HAND PROOF. Let `l'` be an edge of `Γ₀`, let `l` be the chosen edge of its orbit and `g l = g' l = l'`. Then `h = g⁻¹g'` keeps `l`, and we have to show `E^r_l[hy](hx) = E^r_l[y](x)`. For `h = 1` nothing is to
show. Otherwise `l` is a mirror edge and `h` is its reflection `s`, which exchanges the ends `v, w` of `l` (G1) and has `s² = 1`. By (G3) `s` keeps each facet that contains `l`, so
`H[sy](sx) = H[y](x)` for these facets, since the forms `H_F` are carried along by isometries: `δ_c` gets the factor `det s` twice. The end `v` at `y` goes to the end `w` at `sy`, so `τ_l[sy](sx) = -τ_l[y](x)`. The slopes are odd,
`η(sy) = -η(y)`, and `ε(sy) = ε(y)` as `|sy| = |y|`. So all terms agree. The second sentence follows: if `l' = k l`, then `g l' = (gk) l`, and both sides are `E^r_l[k⁻¹y](k⁻¹x)`.
FIDELITY. `Carrier` is the definition of a `G`-carrier with (eq:equi), (P1)-(P3), (G1)-(G4); `ρ` gives the orthogonal matrices of the elements of `G` (it need not be injective); `hn` is (eq:isom).
`CutData` holds the choices of the section: `rep l` the chosen edge in the orbit of the edge `l`, with an order of its ends, `mv l` an element that carries it to `l`, the vectors `a`, `κ`, `ε`.
Edges are unordered pairs `s(v, w)`. The forms, `τ`, `b`, `o`, `e`, the slopes and the cuts are defined by the printed formulas, as forms on `E = ℝ × ℝ^d` (the first coordinate is the one that the paper writes last; the value at the point `x` is the value at `(1, x)`).
(1) says that each `g` with `g (rep l) = l` gives the same form; (2) is the displayed equation; the names `r`, `r'` of the slopes of `gl` and of `l` belong to the same chosen edge, and `HEq r r'` says that they are the same.
The dimension `d = m + 1 ≥ 1` is any; the paper has `d ≥ 4`. (eq:B), `κ`, the integer `C` play no role here. The finiteness of `G`, that `S` is closed and that `G` permutes the coordinates of `ℝ^n` are not needed. No difference otherwise. -/
theorem cuts_well_defined (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) :
    (∀ v w, Eg X V0 v w → ∀ g : G, s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) → ∀ r y z,
      D.Eo (D.rep s(v, w)) r (g⁻¹ • y) (ac (ρ g⁻¹).1 z) = D.Ec ρ s(v, w) r y z) ∧
    ∀ v w, Eg X V0 v w → ∀ (g : G) (r : Idx n (turn G (D.rep s(g • v, g • w)))) (r' : Idx n (turn G (D.rep s(v, w)))), HEq r r' → ∀ y z,
      D.Ec ρ s(g • v, g • w) r (g • y) (ac (ρ g).1 z) = D.Ec ρ s(v, w) r' y z := by
  have one : ∀ v w, Eg X V0 v w → ∀ g : G, s(g • (D.rep s(v, w)).1, g • (D.rep s(v, w)).2) = s(v, w) → ∀ r y z,
      D.Eo (D.rep s(v, w)) r (g⁻¹ • y) (ac (ρ g⁻¹).1 z) = D.Ec ρ s(v, w) r y z := by
    intro v w e g hg r y z
    have hm := D.mv_rep v w e
    have smul_sym : ∀ (k : G) {a b c d : V}, s(a, b) = s(c, d) → s(k • a, k • b) = s(k • c, k • d) := fun k {a b c d} q => by
      rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
    have hk : s(((D.mv s(v, w))⁻¹ * g) • (D.rep s(v, w)).1, ((D.mv s(v, w))⁻¹ * g) • (D.rep s(v, w)).2) = s((D.rep s(v, w)).1, (D.rep s(v, w)).2) := by
      have := smul_sym (D.mv s(v, w))⁻¹ (hg.trans hm.symm)
      rwa [inv_smul_smul, inv_smul_smul, ← mul_smul, ← mul_smul] at this
    have := Eo_keep C hn D (D.edge v w e) _ hk r (g⁻¹ • y) (ac (ρ g⁻¹).1 z)
    rw [← this, ac_mul, ← mul_smul, mul_inv_cancel_right]; rfl
  refine ⟨one, fun v w e g r r' hr y z => ?_⟩
  have o := D.orbit v w e g
  have h1 := one (g • v) (g • w) (eg_smul C g e) (g * D.mv s(v, w)) (by
    rw [o, mul_smul, mul_smul]
    rcases Sym2.eq_iff.1 (D.mv_rep v w e) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]; exact Sym2.eq_swap) r (g • y) (ac (ρ g).1 z)
  rw [← h1, ac_mul, ← mul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
  clear h1
  generalize D.rep s(g • v, g • w) = p at o r
  subst o
  rw [eq_of_heq hr]; rfl

/-! ### 5. What an edge knows -/
theorem ta_ends {d : ℕ} {v w : Fin d → ℝ} (h : v ≠ w) : ta v w (1, v) = -1 ∧ ta v w (1, w) = 1 := by
  have h0 : (w - v) ⬝ᵥ (w - v) ≠ 0 := fun q => h (sub_eq_zero.1 (dotProduct_self_eq_zero.1 q)).symm
  have e : ∀ x, ta v w (1, x) = 2 / ((w - v) ⬝ᵥ (w - v)) * (((w - v) ⬝ᵥ x) - ((w - v) ⬝ᵥ ((1 / 2 : ℝ) • (v + w))) * 1) := fun x => rfl
  have e2 : (w - v) ⬝ᵥ (w - v) = (w - v) ⬝ᵥ w - (w - v) ⬝ᵥ v := dotProduct_sub _ _ _
  rw [e, e, dotProduct_smul, dotProduct_add, smul_eq_mul]
  constructor
  · field_simp; rw [e2]; ring
  · field_simp; rw [e2]; ring

theorem frame (C : Carrier ρ X V0) {v w : V} (e : Eg X V0 v w) (y : S) :
    Fr {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z} (HF (X y)) (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ)) (ta (X y v) (X y w))
      ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)) := by
  have inj : X y v ≠ X y w := fun q => e.2.2.1 ((C.poly y).2.injective q)
  obtain ⟨t1, t2⟩ := ta_ends inj
  have t1 : ta (X y v) (X y w) (hom (X y) v) = -1 := t1
  have t2 : ta (X y v) (X y w) (hom (X y) w) = 1 := t2
  have h1 : ∀ i, LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) (hom (X y) i) = 1 := fun i => rfl
  have zv : ∀ Z ∈ {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z}, HF (X y) Z (hom (X y) v) = 0 := fun Z hZ => (HF_form (C.poly y) (hZ.1 y)).1 v hZ.2.1
  have zw : ∀ Z ∈ {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z}, HF (X y) Z (hom (X y) w) = 0 := fun Z hZ => (HF_form (C.poly y) (hZ.1 y)).1 w hZ.2.2
  have ee : ∀ Z ∈ {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z}, HF (X y) Z ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) = 0 := fun Z hZ => by rw [map_smul, map_add, zv Z hZ, zw Z hZ, add_zero, smul_zero]
  have ff : ∀ Z ∈ {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z}, HF (X y) Z ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)) = 0 := fun Z hZ => by rw [map_smul, map_sub, zv Z hZ, zw Z hZ, sub_zero, smul_zero]
  have e1 : LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) = 1 := by rw [map_smul, map_add, h1, h1, smul_eq_mul]; norm_num
  have e2 : ta (X y v) (X y w) ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) = 0 := by rw [map_smul, map_add, t1, t2, smul_eq_mul]; norm_num
  have f1 : LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)) = 0 := by rw [map_smul, map_sub, h1, h1, smul_eq_mul]; norm_num
  have f2 : ta (X y v) (X y w) ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)) = 1 := by rw [map_smul, map_sub, t1, t2, smul_eq_mul]; norm_num
  refine ⟨ee, ff, e1, e2, f1, f2, fun z hz => ?_, fun Z hZ => ?_⟩
  · have := ker_face (C.poly y) (e.2.2.2 y) z fun Z h1 h2 => hz Z ⟨fac_const C h1, h2 (Or.inl rfl), h2 (Or.inr rfl)⟩
    rw [Set.image_pair, Submodule.mem_span_pair] at this
    obtain ⟨α, β, rfl⟩ := this
    refine ⟨α + β, β - α, ?_⟩
    module
  · obtain ⟨z, z1, z2⟩ := dual_vec (C.poly y) (C.P1 v e.1 y) (hZ.1 y) hZ.2.1
    refine ⟨z - (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) z) • ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) - (ta (X y v) (X y w) z) • ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)), ?_, fun Z' hZ' ne => ?_, ?_, ?_⟩
    · rw [map_sub, map_sub, map_smul (HF (X y) Z) _ ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)), map_smul (HF (X y) Z) _ ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)), ee Z hZ, ff Z hZ, z1]; simp
    · rw [map_sub, map_sub, map_smul (HF (X y) Z') _ ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)), map_smul (HF (X y) Z') _ ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)), ee Z' hZ', ff Z' hZ', z2 Z' (hZ'.1 y) hZ'.2.1 ne]; simp
    · rw [map_sub, map_sub, map_smul _ (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) z), map_smul _ (ta (X y v) (X y w) z), e1, f1]; simp
    · rw [map_sub, map_sub, map_smul _ (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) z), map_smul _ (ta (X y v) (X y w) z), e2, f2]; simp

/-- the point `y` is determined by `b(y)` -/
theorem bb_inj {y y' : Fin n → ℝ} (h : ∀ i, bb y i = bb y' i) : y = y' := by
  have p : 0 < 1 + nsq y := by have := nsq_nonneg y; linarith
  have p' : 0 < 1 + nsq y' := by have := nsq_nonneg y'; linarith
  have h0 : 1 / (1 + nsq y) = 1 / (1 + nsq y') := h none
  have e : 1 + nsq y = 1 + nsq y' := by rw [one_div, one_div] at h0; exact inv_injective h0
  funext i
  have := h (some i)
  simp only [bb] at this
  rw [e] at this
  exact (div_left_inj' p'.ne').1 this

/-- the two points of an edge, from the projective map of the line -/
theorem states (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {κ : ℝ} (κ0 : 0 < κ) {p q u s : ℝ} : ∀ (t : Option G) (y' y'' : S), (∀ g : G, t = some g → ∃ i, oo g (some i) y' ≠ 0) →
    (∀ r : Idx n t, 0 < p + κ * slo t r y'' * q ∧ u + κ * slo t r y'' * s = κ * slo t r y' * (p + κ * slo t r y'' * q)) → y'' = y' ∨ ∃ g, t = some g ∧ y'' = g • y'
  | none, y', y'', _, h => by
    left
    have h0 := h FI.c0
    have h1 := (h FI.c1).2
    have h2 := (h FI.c2).2
    simp only [slo, mul_zero, zero_mul, add_zero] at h0 h1 h2
    obtain ⟨p0, u0⟩ := h0
    have q0 : q = 0 := by
      have : κ * κ * q = 0 := by rw [u0] at h1 h2; linear_combination 16 * h1 - 8 * h2
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero κ0.ne' κ0.ne')
    have s0 : s = p := by rw [u0, q0] at h1; exact mul_left_cancel₀ κ0.ne' (by linear_combination 4 * h1)
    refine Subtype.ext (bb_inj fun i => ?_)
    have := (h (FI.co i)).2
    simp only [slo] at this
    rw [u0, q0, s0] at this
    exact mul_left_cancel₀ (mul_pos κ0 p0).ne' (by linear_combination 8 * this)
  | some g, y', y'', ho, h => by
    obtain ⟨i, hi⟩ := ho g rfl
    have h0 := h MI.zero
    have h1 := (h (MI.half i)).2
    have h2 := h (MI.one i)
    simp only [slo, mul_zero, zero_mul, add_zero] at h0 h1 h2
    obtain ⟨p0, u0⟩ := h0
    obtain ⟨pp, h2⟩ := h2
    set P := oo g (some i) y' with hP
    set Q := oo g (some i) y'' with hQ
    have q0 : q = 0 := by
      have e : κ * κ * P * (Q * q) = 0 := by rw [u0] at h1 h2; linear_combination 4 * h1 - 2 * h2
      rcases mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (mul_ne_zero (mul_ne_zero κ0.ne' κ0.ne') hi)) with r | r
      · exfalso
        rw [r, u0] at h2
        have : κ * P * p = 0 := by linear_combination -h2
        exact (mul_ne_zero (mul_ne_zero κ0.ne' hi) p0.ne') this
      · exact r
    have L : ∀ r : MI n, slo (some g) r y'' * s = p * slo (some g) r y' := fun r => by
      have := (h r).2
      rw [u0, q0] at this
      exact mul_left_cancel₀ κ0.ne' (by linear_combination this)
    have l1 : Q * s = p * P := L (MI.one i)
    have l3 : Q ^ 3 * s = p * P ^ 3 := L (MI.cube i)
    have Q0 : Q ≠ 0 := fun r => by rw [r, zero_mul] at l1; exact mul_ne_zero p0.ne' hi l1.symm
    have QP : Q ^ 2 = P ^ 2 := by
      have : p * P * (Q ^ 2 - P ^ 2) = 0 := by linear_combination l3 - Q ^ 2 * l1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero p0.ne' hi))
    have gen : ∀ lam : ℝ, lam * lam = 1 → s = lam * p → (∀ j, oo g (some j) y'' = lam * oo g (some j) y') ∧ ∀ j, ee g j y'' = ee g j y' := fun lam hl hs => by
      have a1 : ∀ j, oo g (some j) y'' = lam * oo g (some j) y' := fun j => by
        have := L (MI.one j)
        simp only [slo] at this
        rw [hs] at this
        exact mul_left_cancel₀ p0.ne' (by linear_combination lam * this - p * oo g (some j) y'' * hl)
      refine ⟨a1, fun j => ?_⟩
      have := L (MI.mix i j)
      simp only [slo] at this
      rw [a1 i, hs, ← hP] at this
      exact mul_left_cancel₀ (mul_ne_zero p0.ne' hi) (by linear_combination this - p * P * ee g j y'' * hl)
    have sm : ∀ j (y : S), bb y.1 j = ee g j y + oo g j y := fun j y => by unfold ee oo; ring
    have df : ∀ j (y : S), bb (g • y).1 j = ee g j y - oo g j y := fun j y => by unfold ee oo; ring
    have fin : ∀ y3 : S, (∀ j : Fin n, bb y''.1 (some j) = bb y3.1 (some j)) → nsq y''.1 = nsq y3.1 → y'' = y3 := fun y3 h1 h2 => Subtype.ext (bb_inj fun j => by
      rcases j with _ | j
      · simp only [bb]; rw [h2]
      · exact h1 j)
    have on : ∀ y : S, ee g none y = 1 / (1 + nsq y.1) := fun y => by unfold ee; simp only [bb]; rw [hn]; ring
    have nn : ee g none y'' = ee g none y' → nsq y''.1 = nsq y'.1 := fun h => by
      rw [on, on, one_div, one_div] at h
      have := inv_injective h; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 QP with r | r
    · have hs : s = 1 * p := by rw [r] at l1; exact mul_left_cancel₀ hi (by linear_combination l1)
      obtain ⟨g1, g2⟩ := gen 1 (by norm_num) hs
      exact Or.inl (fin y' (fun j => by rw [sm, sm, g1, g2, one_mul]) (nn (g2 none)))
    · have hs : s = -1 * p := by rw [r] at l1; exact mul_left_cancel₀ hi (by linear_combination -l1)
      obtain ⟨g1, g2⟩ := gen (-1) (by norm_num) hs
      exact Or.inr ⟨g, rfl, fin (g • y') (fun j => by rw [sm, df, g1, g2]; ring) (by rw [hn]; exact nn (g2 none))⟩

/-- the three cuts with the slopes `0, ζ, 2ζ` -/
theorem three {κ : ℝ} (κ0 : 0 < κ) : ∀ (t : Option G) (y : S), (∀ g : G, t = some g → ∃ i, oo g (some i) y ≠ 0) →
    ∃ (r3 : Fin 3 → Idx n t) (ζ : ℝ), ζ ≠ 0 ∧ (∀ r : Fin 3, κ * slo t (r3 r) y = (r : ℕ) * ζ) ∧ ∀ a : Idx n t → ℝ, NonDeg t a → a (r3 0) - 2 * a (r3 1) + a (r3 2) ≠ 0
  | none, y, _ => ⟨![FI.c0, FI.c1, FI.c2], κ / 4, (by positivity : κ / 4 ≠ 0), fun r => by
      fin_cases r
      · show κ * 0 = ((0 : ℕ) : ℝ) * _; simp
      · show κ * (1 / 4) = ((1 : ℕ) : ℝ) * _; push_cast; ring
      · show κ * (1 / 2) = ((2 : ℕ) : ℝ) * _; push_cast; ring, fun a h => h⟩
  | some g, y, ho => by
    obtain ⟨i, hi⟩ := ho g rfl
    refine ⟨![MI.zero, MI.half i, MI.one i], κ * oo g (some i) y / 2, div_ne_zero (mul_ne_zero κ0.ne' hi) two_ne_zero, fun r => ?_, fun a h => h i⟩
    fin_cases r
    · show κ * 0 = ((0 : ℕ) : ℝ) * _; simp
    · show κ * (oo g (some i) y / 2) = ((1 : ℕ) : ℝ) * _; push_cast; ring
    · show κ * oo g (some i) y = ((2 : ℕ) : ℝ) * _; push_cast; ring

/-- on a mirror edge some `o_i(y)` is not 0 -/
theorem oo_ne (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {p : V × V} (e : Eg X V0 p.1 p.2) (y : S) (g : G) (h : turn G p = some g) :
    ∃ i, oo g (some i) y ≠ 0 := by
  by_contra q
  push Not at q
  obtain ⟨g1, g2⟩ := turn_some h
  refine nf g (C.G3 g g1 _ _ e g2).1 y (Subtype.ext (bb_inj fun j => ?_))
  rcases j with _ | j
  · simp only [bb]; rw [hn]
  · have := q j
    unfold oo at this; linarith

/-- the same up to a positive factor: `φ ≈ ψ` -/
def Ap {E : Type} [AddCommGroup E] [Module ℝ E] (φ ψ : Dual ℝ E) : Prop := ∃ c : ℝ, 0 < c ∧ φ = c • ψ

/-- one point: the map is a multiple of the identity -/
theorem edge_same (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (y : S) (A : Eh (m + 1) →ₗ[ℝ] Eh (m + 1))
    (hH : ∀ Z, Fc X Z → (D.rep s(v, w)).1 ∈ Z → (D.rep s(v, w)).2 ∈ Z → ∃ c : ℝ, 0 < c ∧ ∀ z, HF (X y) Z (A z) = c * HF (X y) Z z)
    (hE : ∀ r, ∃ c : ℝ, 0 < c ∧ ∀ z, D.Eo (D.rep s(v, w)) r y (A z) = c * D.Eo (D.rep s(v, w)) r y z) : ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z := by
  have ep := D.edge v w e
  obtain ⟨r3, ζ, z0, z1, z2⟩ := three D.κ0 (turn G (D.rep s(v, w))) y (oo_ne C nf hn ep y)
  refine same (frame C ep y) (fun Z hZ => hH Z hZ.1 hZ.2.1 hZ.2.2) (a := fun r => D.a _ (r3 r)) (D.ep_pos y) z0 (fun r => ?_) fun Z hZ => z2 (fun r => D.a _ r Z) (D.eqB v w e Z hZ.1 hZ.2.1 hZ.2.2)
  rw [← z1]; exact hE (r3 r)

theorem edge_chosen (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (y' y'' : S) (A : Eh (m + 1) →ₗ[ℝ] Eh (m + 1))
    (hH : ∀ Z, Fc X Z → (D.rep s(v, w)).1 ∈ Z → (D.rep s(v, w)).2 ∈ Z → ∃ c : ℝ, 0 < c ∧ ∀ z, HF (X y'') Z (A z) = c * HF (X y') Z z)
    (hE : ∀ r, ∃ c : ℝ, 0 < c ∧ ∀ z, D.Eo (D.rep s(v, w)) r y'' (A z) = c * D.Eo (D.rep s(v, w)) r y' z) :
    (y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∨ ∃ s, turn G (D.rep s(v, w)) = some s ∧ y'' = s • y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • ac (ρ s).1 z := by
  have ep := D.edge v w e
  obtain ⟨p, q, u, s, -, -, h3⟩ := plane (frame C ep y') (frame C ep y'') (A := A) (fun Z hZ => hH Z hZ.1 hZ.2.1 hZ.2.2) (D.ep_pos y') (D.ep_pos y'') hE
  rcases states hn D.κ0 (turn G (D.rep s(v, w))) y' y'' (oo_ne C nf hn ep y') h3 with rfl | ⟨g, hg, rfl⟩
  · exact Or.inl ⟨rfl, edge_same C nf hn D e _ A hH hE⟩
  · right
    refine ⟨g, hg, rfl, ?_⟩
    obtain ⟨g1, g2⟩ := turn_some hg
    have gg := (mirror C ep g1 g2).2.2
    have ii : ∀ z : Eh (m + 1), ac (ρ g).1 (ac (ρ g).1 z) = z := fun z => by rw [ac_mul, gg, ac_one]
    obtain ⟨c, c0, hc⟩ := edge_same C nf hn D e (g • y') (A ∘ₗ ac (ρ g).1) (fun Z a b d => by
      obtain ⟨c, c0, hc⟩ := hH Z a b d
      refine ⟨c, c0, fun z => ?_⟩
      have := HF_smul C g y' Z (ac (ρ g).1 z)
      rw [(C.G3 g g1 _ _ ep g2).2 Z a b d, ii] at this
      rw [LinearMap.comp_apply, hc, this]) fun r => by
      obtain ⟨c, c0, hc⟩ := hE r
      refine ⟨c, c0, fun z => ?_⟩
      have := Eo_keep C hn D ep g g2 r y' (ac (ρ g).1 z)
      rw [ii] at this
      rw [LinearMap.comp_apply, hc, this]
    exact ⟨c, c0, fun z => by rw [← hc, LinearMap.comp_apply, ii]⟩

/-- SOURCE: "Let l be an edge of Γ₀, let y', y'' ∈ S, and let A be a linear bijection of E such that p[y''] ∘ A ≈ p[y'] for each of the
forms p = H, H ⊃ l, and p = E^r_l, 1 ≤ r ≤ R. (a) If l is free, then y'' = y' and A is a positive multiple of the identity. (b) If l is a mirror edge with the reflection s, then either y'' = y' and A is a positive multiple of the identity, or y'' = sy' and
A is a positive multiple of s."
HAND PROOF. Let `l = g l₀` with the chosen edge `l₀ = {v, w}` of the orbit. The forms at `l` and `y` are the forms at `l₀` and `g⁻¹y`, composed with `g⁻¹`. So `g⁻¹Ag` satisfies the hypothesis for `l₀`, `g⁻¹y'`, `g⁻¹y''`, and we may assume `l = l₀`.
At a point `y` let `e` be the middle of the vectors of the ends and `e ± f` the ends. The vectors on which all `H ⊃ l` vanish are the combinations of `e` and `f`: each face is cut out by the facets through it. At `e`, `f` the form `1` has the values `1, 0`, the form `τ_l` the values `0, 1`, and the cut
`E^r` the values `-ε, -εκη_r`. As `A` takes the common zeros of the `H ⊃ l` at `y'` to those at `y''`, `Ae' = pe'' + qf''` and `Af' = ue'' + sf''`, and the cuts give `p + κη_r(y'')q > 0` and `u + κη_r(y'')s = κη_r(y')(p + κη_r(y'')q)` for all `r`.
(a) The slopes `0, 1/4, 1/2` give `u = 0`, `q = 0`, `s = p > 0`, so `η_r(y'') = η_r(y')` for all `r`, `b(y'') = b(y')` and `y'' = y'`.
(b) The slope `0` gives `u = 0`, `p > 0`. Some `P = o_i(y')` is not `0`, as `s_l` has no fixed point on `S`. Let `Q = o_i(y'')`. The slopes `P/2`, `P` give `PQq = 0`, and `Q = 0` is impossible, so `q = 0`. Then `η_r(y'')s = pη_r(y')` for all `r`; the slopes `o_i`, `o_i³` give `Q² = P²`, so `s = ±p`, and the other slopes give
`o(y'') = ±o(y')`, `e(y'') = e(y')`. So `y'' = y'` or `y'' = s_l y'`. In the second case `A s_l` satisfies the hypothesis with `y''` in both places, by Lemma `lem:cuts` and (G3).
So let `y'' = y'`, and take the three cuts with the slopes `0, ζ, 2ζ`, `ζ ≠ 0`. They give `q = u = 0`, `s = p`, and the three cuts are eigenvectors with the eigenvalue `p`. The facets at `v` are `d` independent forms, by (P1). So for each `H ⊃ l` there is a vector `x_H` with `H(x_H) = 1`, on which the other `H' ⊃ l`, `1` and `τ_l` vanish.
`Ax_H = cx_H + αe + βf` with a number `c`. The three cuts give `(c - p)a^{r_k}_H = ε(α + κη_{r_k}β)`, and the second difference gives `(c - p)(a^{r_1}_H - 2a^{r_2}_H + a^{r_3}_H) = 0`. So `c = p` by (eq:B), and `α = β = 0`. The vectors `e, f, x_H` span `E`, so `A = p`.
FIDELITY. The definitions are those of `cuts_well_defined`. `NoFix` is the hypothesis of Theorem D that no reflection in `G` fixes a point of `S`. `Ap φ ψ` is `φ ≈ ψ`. An edge `{v, w}` is free if only `1` keeps it, and it is a mirror edge with the reflection `s` if `s ≠ 1` keeps it (then `s` is a reflection by (G3)). `A = c` and `A = c s` are written at all vectors,
with `s` acting on `E` by `s(t, x) = (t, sx)`. The slopes are those of (eq:slopes), with names instead of numbers `1..R`. The dimension `d = m + 1 ≥ 1` is any. No difference to the printed statement. The printed proof works in the quotient `E^*/⟨H⟩`, this one with the dual vectors `e, f, x_H`. -/
theorem edge_knows (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (D : CutData G X V0) {v w : V} (e : Eg X V0 v w) (y' y'' : S) (A : Eh (m + 1) ≃ₗ[ℝ] Eh (m + 1))
    (hH : ∀ Z, Fc X Z → v ∈ Z → w ∈ Z → Ap (HF (X y'') Z ∘ₗ A.toLinearMap) (HF (X y') Z))
    (hE : ∀ r, Ap (D.Ec ρ s(v, w) r y'' ∘ₗ A.toLinearMap) (D.Ec ρ s(v, w) r y')) :
    ((∀ g : G, s(g • v, g • w) = s(v, w) → g = 1) → y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∧
    ∀ s : G, s ≠ 1 → s(s • v, s • w) = s(v, w) → (y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z) ∨ (y'' = s • y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • ac (ρ s).1 z) := by
  set g := D.mv s(v, w) with hg
  set p := D.rep s(v, w) with hp
  have hm : s(g • p.1, g • p.2) = s(v, w) := D.mv_rep v w e
  have cc : ∀ z : Eh (m + 1), ac (ρ g⁻¹).1 (ac (ρ g).1 z) = z := fun z => by rw [ac_mul, inv_mul_cancel, ac_one]
  have cc' : ∀ z : Eh (m + 1), ac (ρ g).1 (ac (ρ g⁻¹).1 z) = z := fun z => by rw [ac_mul, mul_inv_cancel, ac_one]
  have mm : ∀ Z : Set V, p.1 ∈ Z → p.2 ∈ Z → v ∈ (g • ·) '' Z ∧ w ∈ (g • ·) '' Z := fun Z a b => by
    rcases Sym2.eq_iff.1 hm with ⟨q, r⟩ | ⟨q, r⟩
    · exact ⟨⟨_, a, q⟩, ⟨_, b, r⟩⟩
    · exact ⟨⟨_, b, r⟩, ⟨_, a, q⟩⟩
  have tr : ∀ (y : S) (Z : Set V) z, HF (X (g⁻¹ • y)) Z z = HF (X y) ((g • ·) '' Z) (ac (ρ g).1 z) := fun y Z z => by
    have := HF_smul C g (g⁻¹ • y) Z z; rw [smul_inv_smul] at this; exact this.symm
  have key := edge_chosen C nf hn D e (g⁻¹ • y') (g⁻¹ • y'') (ac (ρ g⁻¹).1 ∘ₗ A.toLinearMap ∘ₗ ac (ρ g).1) (fun Z a b d => by
    obtain ⟨m1, m2⟩ := mm Z b d
    obtain ⟨c, c0, hc⟩ := hH _ (fc_smul C g a) m1 m2
    refine ⟨c, c0, fun z => ?_⟩
    rw [tr, tr]
    show HF (X y'') _ (ac (ρ g).1 (ac (ρ g⁻¹).1 (A (ac (ρ g).1 z)))) = _
    rw [cc']; exact LinearMap.congr_fun hc _) fun r => by
    obtain ⟨c, c0, hc⟩ := hE r
    refine ⟨c, c0, fun z => ?_⟩
    have := LinearMap.congr_fun hc (ac (ρ g).1 z)
    refine this.trans ?_
    show c * D.Eo p r (g⁻¹ • y') (ac (ρ g⁻¹).1 (ac (ρ g).1 z)) = _
    rw [cc]
  have back : ∀ (B : Eh (m + 1) → Eh (m + 1)) (c : ℝ), (∀ z, ac (ρ g⁻¹).1 (A (ac (ρ g).1 z)) = c • B z) → ∀ z, A z = c • ac (ρ g).1 (B (ac (ρ g⁻¹).1 z)) := fun B c h z => by
    rw [← map_smul, ← h, cc', cc']
  have smul_sym : ∀ (k : G) {a b c d : V}, s(a, b) = s(c, d) → s(k • a, k • b) = s(k • c, k • d) := fun k {a b c d} q => by
    rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
  have sameA : g⁻¹ • y'' = g⁻¹ • y' ∧ (∃ c : ℝ, 0 < c ∧ ∀ z, (ac (ρ g⁻¹).1 ∘ₗ A.toLinearMap ∘ₗ ac (ρ g).1) z = c • z) → y'' = y' ∧ ∃ c : ℝ, 0 < c ∧ ∀ z, A z = c • z := by
    rintro ⟨a, c, c0, hc⟩
    exact ⟨smul_left_cancel _ a, c, c0, fun z => by have := back id c hc z; rwa [id, cc'] at this⟩
  refine ⟨fun free => ?_, fun s s1 hs => ?_⟩
  · rcases key with k | ⟨s, hs, -⟩
    · exact sameA k
    · exfalso
      obtain ⟨s1, s2⟩ := turn_some hs
      have : g * s * g⁻¹ = 1 := free _ (by
        have a := smul_sym (g * s * g⁻¹) hm
        rw [← a, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_smul, mul_smul]
        exact (smul_sym g s2).trans hm)
      exact s1 (conj_eq_one_iff.1 this)
  · rcases key with k | ⟨s', hs', a, c, c0, hc⟩
    · exact Or.inl (sameA k)
    · right
      have e' : turn G p = some (g⁻¹ * s * g) := turn_eq C (D.edge v w e) (fun q => s1 (by rw [show s = g * (g⁻¹ * s * g) * g⁻¹ by group, q]; group)) (by
        rw [mul_smul, mul_smul, mul_smul, mul_smul]
        have b := smul_sym g⁻¹ ((smul_sym s hm).trans (hs.trans hm.symm))
        rwa [inv_smul_smul, inv_smul_smul] at b)
      obtain rfl : s' = g⁻¹ * s * g := Option.some.inj (hs'.symm.trans e')
      refine ⟨?_, c, c0, fun z => ?_⟩
      · have := congrArg (g • ·) a
        simp only [smul_inv_smul, ← mul_smul] at this
        rw [mul_inv_cancel, one_smul, show g * (g⁻¹ * s * g * g⁻¹) = s by group] at this
        exact this
      · rw [back _ c hc z, ac_mul, ac_mul]; congr 4; group

end PL.N2

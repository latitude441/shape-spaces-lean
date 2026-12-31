/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.ExtensionDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Only definitions, propositions and the end proof `ifC_of`: all lemmas together give `IfC`. R^4 = the affine space sigma = 1 with the origin p^ (the mean of the centres c_j); R^5 has the first coordinate sigma.

The lemmas of the hand road for theorem 2(b), S compact, and the end proof.
`Start` gives a configuration with a path. `SmallExt`: small copies at the constant places have an extension; `Stack` makes its other facets simplicial; `FanOf`: a fan; `Move`: homeomorphisms that move the small copies to the bodies and are linear near them; `Push`: the piecewise linear interpolation; `Weld`: an extension; `RealC`: realized.

=== STATEMENTS
* ifC_of, IfC, Cfg, Hom4, Fan, Str, Iso : Definitions, the eleven propositions of the road, and `ifC_of`: eight of them together give `IfC`. Only definitions, propositions and the end proof `ifC_of`: all lemmas together give `IfC`. R^4 = the affine space sigma = 1 with the origin p^ (the mean of the centres c_j); R^5 has the first coordinate sigma.
-/

/-! # Facets joint compact: road defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Mf

open Module Matrix PT4.Ari

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf unitInterval

/-- THEOREM 2(b) for a compact S, with a continuous homotopy -/
def IfC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) →
  ∀ (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → (∀ y, IsSysM (g y)) → NullFrMN j0 L g → RealizedM E H L g

end PT4.Mf

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace PT4.Jq

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf PT4.Jp unitInterval

/-- the class of the continuous functions -/
abbrev Cn (S : Type) [TopologicalSpace S] : Set (S → ℝ) := {f : S → ℝ | Continuous f}

/-- x is in the cone of the vectors p -/
def InC {n : ℕ} {V : Type} [Fintype V] (p : V → EV n) (x : EV n) : Prop := ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ x = ∑ v, b v • p v

/-- the form of the hyperplane j in R^5; the forms are scaled so that their sum is the first coordinate -/
def lf {S J : Type} (φ : J → S → EV 4) (a : J → S → ℝ) (j : J) (y : S) : EV 5 := a j y • up 1 (-φ j y)

/-- the homothetic copy of the body p_j with the centre c_j and the factor r -/
def hc {S J : Type} {U : J → Type} (p : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (r : ℝ) (y : S) (j : J) (v : U j) : EV 4 := c j y + r • (p y j v - c j y)

/-- the box of the matrix M = (c | frame): c + frame [-1,1]^3 -/
def bx (M : M4) (s : Fin 3 → Bool) : EV 4 := M *ᵥ vecCons 1 fun k => if s k then 1 else -1

section

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)]

/-- A CONFIGURATION: the body j has the vertices p_j on the hyperplane phi_j = 1 of R^4, the other bodies are on the side phi_j < 1; m, Z are the facet forms and the table of the cone over p_j (a 4-dimensional cone in R^4); each 2-face is a triangle; c_j is an inner point of the body j, and the sum of the c_j is 0; sum a_j phi_j = 0, sum a_j = 1 -/
structure Cfg (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) : Prop where
  fam : ∀ j, Fam (Cn S) (fun y => p y j) (fun y => m y j) (Z j)
  tri : ∀ j A, {v | Z j A v}.ncard = 3
  fc : ∀ j, CV (Cn S) (φ j)
  ac : ∀ j, Continuous (a j)
  cc : ∀ j, CV (Cn S) (c j)
  one : ∀ y j v, φ j y ⬝ᵥ p y j v = 1
  lt : ∀ y i j, i ≠ j → ∀ v, φ i y ⬝ᵥ p y j v < 1
  a0 : ∀ y j, 0 < a j y
  az : ∀ y, ∑ j, a j y • φ j y = 0
  a1 : ∀ y, ∑ j, a j y = 1
  oc : ∀ y j, φ j y ⬝ᵥ c j y = 1
  inn : ∀ y j A, 0 < m y j A ⬝ᵥ c j y
  bal : ∀ y, ∑ j, c j y = 0

/-- THE PATH: P_j(q, y) in GL_4, the first columns (the positions) never on one ray; it starts at the constant value P_j(1, y0) and ends at (c_j | frame), the frame in the directions of the hyperplane of the body j; there is a slab from the body j to the box of this frame -/
structure Hom4 (p : S → ∀ j, U j → EV 4) (φ : J → S → EV 4) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S) : Prop where
  ct : ∀ j a b, Continuous fun x => P j x a b
  dt : ∀ j x, (P j x).det ≠ 0
  ray : ∀ x i j, i ≠ j → ∀ t : ℝ, 0 < t → (fun a => P i x a 0) ≠ t • fun a => P j x a 0
  st : ∀ j y, P j (0, y) = P j (1, y0)
  c1 : ∀ j y a, P j (1, y) a 0 = c j y a
  fr : ∀ j y (k : Fin 3), φ j y ⬝ᵥ (fun a => P j (1, y) a k.succ) = 0
  sl : ∀ j, Slab (Cn S) (φ j) (fun y => p y j) fun y => bx (P j (1, y))

/-- the small copy of the body j(y) at the constant place y0: c_j(y0) + r P_j(y0) P_j(y)^-1 (p_j - c_j) -/
noncomputable def sm (p : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S) (r : ℝ) (y : S) (j : J) (v : U j) : EV 4 := (P j (1, y0) * (P j (1, y))⁻¹) *ᵥ hc p c r y j v

/-- the cone complex of K: coefficient lists a >= 0 with support in K -/
def Ck {W : Type} (K : Set (Set W)) : Type := {a : W → ℝ // (∀ i, 0 ≤ a i) ∧ {i | a i ≠ 0} ∈ K}

/-- A COMPLETE SIMPLICIAL FAN with one table K and rays w, for all y; the vectors c_j and q_jv are rays, and for each 2-face A of the body j the cone of c_j and A is a cone of the fan -/
def Fan (q : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (Z : ∀ j, Φ j → U j → Prop) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (w : S → W → EV 4) (e0 : J → W) (e : ∀ j, U j → W), (∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K) ∧ (∀ i, CV (Cn S) fun y => w y i) ∧
    (∀ y, Function.Bijective fun a : Ck K => ∑ i, a.1 i • w y i) ∧ (∀ y j, w y (e0 j) = c j y) ∧ (∀ y j v, w y (e j v) = q y j v) ∧ ∀ j A, insert (e0 j) (e j '' {v | Z j A v}) ∈ K

/-- a constant piecewise linear function: linear on each closed chamber of finitely many hyperplanes -/
def PL {W : Type} [Fintype W] (β : (W → ℝ) → ℝ) : Prop :=
  ∃ A : Finset (W → ℝ), (∀ a b : W → ℝ, (∀ f ∈ A, 0 ≤ (f ⬝ᵥ a) * (f ⬝ᵥ b)) → β (a + b) = β a + β b) ∧ ∀ (t : ℝ) (a : W → ℝ), 0 ≤ t → β (t • a) = t * β a

/-- A STRAIGHT FAMILY: maps T_y(a) = sum_z beta_z(a) u_z(y), beta_z constant and piecewise linear, from a constant complex, bijective for each y; T_y is linear on the cell of c_j and A, with the values c_j(y), q_jv(y) at its rays -/
def Str (q : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (Z : ∀ j, Φ j → U j → Prop) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (K : Set (Set W)) (Q : Type) (_ : Fintype Q) (β : Q → (W → ℝ) → ℝ) (u : S → Q → EV 4) (e0 : J → W) (e : ∀ j, U j → W), (∀ s ∈ K, ∀ s' ⊆ s, s' ∈ K) ∧ (∀ z, PL (β z)) ∧ (∀ z, CV (Cn S) fun y => u y z) ∧
    (∀ y, Function.Bijective fun a : Ck K => ∑ z, β z a.1 • u y z) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ j v, e j v ≠ e0 j) ∧ (∀ j A, insert (e0 j) (e j '' {v | Z j A v}) ∈ K) ∧
    ∀ y j A, ∀ a : Ck K, {i | a.1 i ≠ 0} ⊆ insert (e0 j) (e j '' {v | Z j A v}) → ∑ z, β z a.1 • u y z = a.1 (e0 j) • c j y + ∑ v, a.1 (e j v) • q y j v

/-- THE MAPS OF LEMMA 7.1: -/
structure Iso (Ψ : S → EV 4 → EV 4) : Prop where
  hom : ∀ y (t : ℝ) x, 0 ≤ t → Ψ y (t • x) = t • Ψ y x
  ct : Continuous fun z : S × EV 4 => Ψ z.1 z.2
  bij : ∀ y, Function.Bijective (Ψ y)
  df : ∃ D : S → EV 4 → (EV 4 →L[ℝ] EV 4), (∀ y x, x ≠ 0 → HasFDerivAt (Ψ y) (D y x) x) ∧ ContinuousOn (fun z : S × EV 4 => D z.1 z.2) {z | z.2 ≠ 0}
  low : ∃ n : ℝ, 0 < n ∧ ∀ y x x', n * ‖x - x'‖ ≤ ‖Ψ y x - Ψ y x'‖

/-- a slab with the condition (6.1): each form but those of the two ends is positive at the vector (1, 0) -/
def SlabM {n : ℕ} (h : S → EV n) {V V' : Type} (D : S → V → EV n) (D' : S → V' → EV n) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV (n + 1)) (l : S → Φ → EV (n + 1)) (Z : Φ → W → Prop) (e : V → W) (e' : V' → W) (f0 f1 : Φ), SlabD (Cn S) h D D' x l Z e e' f0 f1 ∧ ∀ y f, f ≠ f0 → f ≠ f1 → 0 < l y f ⬝ᵥ up 1 0

/-- an extension whose other facets are simplices, or pyramids over a part of ONE marked body: the vertices outside of this part are independent modulo it -/
def ExtS {V : J → Type} (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5) : Prop :=
  ∃ (W Φ : Type) (_ : Fintype W) (_ : Fintype Φ) (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop) (e : ∀ j, V j → W) (f : J → Φ), Fam (Cn S) x m Z ∧
    (∀ y j v, x y (e j v) = g y j v) ∧ (∀ y j, m y (f j) = l j y) ∧ (∀ j w, Z (f j) w ↔ ∃ v, w = e j v) ∧ (∀ j, Function.Injective (e j)) ∧ (∀ i j, i ≠ j → ∀ w, Z (f i) w → ¬ Z (f j) w) ∧
    ∀ F, (∀ j, F ≠ f j) → (∀ y, LinearIndependent ℝ fun w : {w // Z F w} => x y w.1) ∨
      ∃ j, (∀ i v, Z F (e i v) → i = j) ∧ ∀ y (b : W → ℝ), (∀ w, b w ≠ 0 → Z F w) → ∑ w, b w • x y w = 0 → ∀ w, (∀ v, w ≠ e j v) → b w = 0

end

/-! ## The lemmas -/
/-- (T) TRIANGLES: a body has a slab with (6.1) to a body near it with triangles as 2-faces -/
def TriStep : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (V Φ : Type) [Fintype V] [Fintype Φ] (x : S → V → EV 4) (l : S → Φ → EV 4) (Z : Φ → V → Prop) (φ c : S → EV 4), Fam (Cn S) x l Z → CV (Cn S) φ → CV (Cn S) c →
  (∀ y v, φ y ⬝ᵥ x y v = 1) → (∀ y, φ y ⬝ᵥ c y = 1) → (∀ y A, 0 < l y A ⬝ᵥ c y) → ∀ ε : ℝ, 0 < ε →
  ∃ (U Φ' : Type) (_ : Fintype U) (_ : Fintype Φ') (k : S → U → EV 4) (m : S → Φ' → EV 4) (Z' : Φ' → U → Prop), Fam (Cn S) k m Z' ∧ (∀ A, {v | Z' A v}.ncard = 3) ∧ (∀ y v, φ y ⬝ᵥ k y v = 1) ∧ (∀ y A, 0 < m y A ⬝ᵥ c y) ∧ SlabM φ x k ∧
    ∀ y u, ∃ b : V → ℝ, (∀ v, 0 ≤ b v) ∧ ∑ v, b v = 1 ∧ k y u = c y + (1 + ε) • (∑ v, b v • x y v - c y)

/-- (G) a slab with (6.1) in the hyperplane phi_j = 1 is one step of `GrowStep` -/
def GrowOf : Prop := ∀ (S : Type) [TopologicalSpace S] (V V' : Type) (φ : S → EV 4) (a : S → ℝ) (D : S → V → EV 4) (D' : S → V' → EV 4), CV (Cn S) φ → Continuous a → (∀ y, 0 < a y) → (∀ y v, φ y ⬝ᵥ D y v = 1) → (∀ y v, φ y ⬝ᵥ D' y v = 1) → SlabM φ D D' →
  Grow (Cn S) (fun y => a y • up 1 (-φ y)) (fun _ => up 1 0) (fun y v => up 1 (D y v)) fun y v => up 1 (D' y v)

/-- (A) THE START: from the hypotheses of `IfC` to a configuration with a path -/
def Start : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (j0 : J) (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : S → ∀ j, V j → EV 5), 2 ≤ Fintype.card J →
  (∀ j v, CV (Cn S) fun y => g y j v) → (∀ y j, Fac3 (L j) (g y j)) → NullFrMN j0 L g →
  ∃ (U Φ : J → Type) (_ : ∀ j, Fintype (U j)) (_ : ∀ j, Fintype (Φ j)) (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S) (l : J → S → EV 5),
    Cfg p m Z φ a c ∧ Hom4 p φ c P y0 ∧ (ExtM (Cn S) (lf φ a) (fun y j v => up 1 (p y j v)) → ExtM (Cn S) l g)

/-- (B) SMALL COPIES at the constant places have an extension -/
def SmallExt : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S),
  2 ≤ Fintype.card J → Cfg p m Z φ a c → Hom4 p φ c P y0 → ∃ r0 : ℝ, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 →
    (∃ m', Cfg (sm p c P y0 r) m' Z (fun j _ => φ j y0) (fun j _ => a j y0) fun j _ => c j y0) ∧ ExtM (Cn S) (lf (fun j _ => φ j y0) fun j _ => a j y0) fun y j v => up 1 (sm p c P y0 r y j v)

/-- (S) STACK: after more vertices beyond the other facets, ridges (and edges) these facets are simplices or pyramids -/
def Stack : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (l : J → S → EV 5) (g : S → ∀ j, V j → EV 5), ExtM (Cn S) l g → ExtS l g

/-- (F) the facets of a stacked extension, seen from the origin, are a complete simplicial fan -/
def FanOf : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4),
  2 ≤ Fintype.card J → Cfg p m Z φ a c → ExtS (lf φ a) (fun y j v => up 1 (p y j v)) → Fan p c Z

/-- (M) LEMMA 7.1, with the growth: one family of homeomorphisms that takes the small copies at the constant places to the bodies, linear on the copies with the factor 1 + τ -/
def Move : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (P : J → I × S → M4) (y0 : S),
  Cfg p m Z φ a c → Hom4 p φ c P y0 → ∃ r1 : ℝ, 0 < r1 ∧ ∀ r, 0 < r → r ≤ r1 → ∃ (τ : ℝ) (Ψ : S → EV 4 → EV 4) (G : S → J → M4), 0 < τ ∧ τ ≤ 1 ∧ Iso Ψ ∧
    (∀ y j x, InC (sm p c P y0 ((1 + τ) * r) y j) x → Ψ y x = G y j *ᵥ x) ∧ (∀ y j, G y j *ᵥ c j y0 = c j y) ∧ ∀ y j v, G y j *ᵥ sm p c P y0 r y j v = p y j v

/-- (P) LEMMA 7.2: a fan and homeomorphisms, linear on the marked bodies: a straight family for the images -/
def Push : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (q : S → ∀ j, U j → EV 4) (c : J → S → EV 4) (Z : ∀ j, Φ j → U j → Prop) (Ψ : S → EV 4 → EV 4) (G : S → J → M4) [Nonempty S],
  Fan q c Z → (∀ y j, Function.Injective (q y j)) → (∀ y j v, q y j v ≠ c j y) → Iso Ψ → (∀ y j x, InC (q y j) x → Ψ y x = G y j *ᵥ x) → (∀ y j, InC (q y j) (c j y)) → Str (fun y j v => G y j *ᵥ q y j v) (fun j y => G y j *ᵥ c j y) Z

/-- (H) LEMMA 6.4 in a new form, one point: a convex function h = the maximum of finitely many forms, positive off 0; it is phi_j exactly on the cone of p_j; each other form is h only inside one cell of c_j and A with the factor 1 + τ, or on one side of each hyperplane of a given finite list -/
def Gauge : Prop := ∀ (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (p : Unit → ∀ j, U j → EV 4) (m : Unit → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → Unit → EV 4) (a : J → Unit → ℝ) (c : J → Unit → EV 4),
  2 ≤ Fintype.card J → Cfg p m Z φ a c → ∀ τ : ℝ, 0 < τ → ∀ A : Finset (EV 4), ∃ (Ψ : Finset (EV 4)) (h : EV 4 → ℝ), (∀ x, ∀ ψ ∈ Ψ, ψ ⬝ᵥ x ≤ h x) ∧ (∀ x, ∃ ψ ∈ Ψ, h x = ψ ⬝ᵥ x) ∧ (∀ x, x ≠ 0 → 0 < h x) ∧
    (∀ j, φ j () ∈ Ψ) ∧ (∀ j x, φ j () ⬝ᵥ x = h x ↔ InC (p () j) x) ∧
    ∀ ψ ∈ Ψ, (∀ j, ψ ≠ φ j ()) → (∃ (j : J) (B : Φ j), ∀ x, ψ ⬝ᵥ x = h x → ∃ (s : ℝ) (b : U j → ℝ), 0 ≤ s ∧ (∀ v, 0 ≤ b v) ∧ (∀ v, b v ≠ 0 → Z j B v) ∧ x = s • c j () + ∑ v, b v • hc p c (1 + τ) () j v) ∨
      ∀ f ∈ A, (∀ x, ψ ⬝ᵥ x = h x → 0 ≤ f ⬝ᵥ x) ∨ ∀ x, ψ ⬝ᵥ x = h x → f ⬝ᵥ x ≤ 0

/-- (C) FROM A CONSTANT TABLE TO A FAMILY OF POLYTOPES: vectors x and forms m with constant signs, the forms describe the cone of the vectors; then a part of the vectors and of the forms is a family with one lattice; a vector with a minimal face keeps its ray, a form with four independent zeros keeps its facet -/
def TabFam : Prop := ∀ (S : Type) [Nonempty S] (F : Set (S → ℝ)) (W Φ : Type) [Fintype W] [Fintype Φ] (x : S → W → EV 5) (m : S → Φ → EV 5) (Z : Φ → W → Prop), (∀ w, CV F fun y => x y w) → (∀ f, CV F fun y => m y f) →
  (∀ y f w, 0 ≤ m y f ⬝ᵥ x y w) → (∀ y f w, m y f ⬝ᵥ x y w = 0 ↔ Z f w) → (∀ y, ∃ l : EV 5, ∀ w, 0 < l ⬝ᵥ x y w) → (∀ y, Submodule.span ℝ (Set.range (x y)) = ⊤) → (∀ f, ∃ w, ¬ Z f w) → (∀ y z, (∀ f, 0 ≤ m y f ⬝ᵥ z) → InC (x y) z) →
  ∃ (A : Finset W) (B : Finset Φ), Fam F (fun y (w : A) => x y w.1) (fun y (f : B) => m y f.1) (fun f w => Z f.1 w.1) ∧
    (∀ w : W, (∀ w', (∀ f, Z f w → Z f w') → ∀ f, Z f w' → Z f w) → ∃ w' ∈ A, (∀ f, Z f w' ↔ Z f w) ∧ ∀ y, ∃ t : ℝ, 0 < t ∧ x y w' = t • x y w) ∧
    ∀ f, (∀ y, 4 ≤ finrank ℝ (Submodule.span ℝ (x y '' {w | Z f w}))) → ∃ f' ∈ B, ∀ w, Z f' w ↔ Z f w

/-- (W) LEMMA 6.5: a straight family for the bodies with the factor 1 + τ gives an extension -/
def Weld : Prop := ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [Nonempty S] (J : Type) [Fintype J] (U Φ : J → Type) [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] (p : S → ∀ j, U j → EV 4) (m : S → ∀ j, Φ j → EV 4) (Z : ∀ j, Φ j → U j → Prop) (φ : J → S → EV 4) (a : J → S → ℝ) (c : J → S → EV 4) (τ : ℝ),
  2 ≤ Fintype.card J → Cfg p m Z φ a c → 0 < τ → Str (hc p c (1 + τ)) c Z → ExtM (Cn S) (lf φ a) fun y j v => up 1 (p y j v)

/-- (R) LEMMA 5.4 for a compact S: a continuous extension gives "realized" (`ExtRealK` of pt-g-l-layer) -/
def RealC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) → ∀ (J : Type) [Fintype J] (V : J → Type) [∀ j, Fintype (V j)] (L : ∀ j, Set (Set (V j))) (g : Basic E H → ∀ j, V j → EV 5) (l : J → Basic E H → EV 5), 2 ≤ Fintype.card J →
  (∀ j v a, Reg E H fun y => g y j v a) → (∀ y j, Fac3 (L j) (g y j)) → ExtM (Cn (Basic E H)) l g → RealizedM E H L g

section

variable {S : Type} [TopologicalSpace S] {J : Type} [Fintype J] {U Φ : J → Type} [∀ j, Fintype (U j)] [∀ j, Fintype (Φ j)] {p : S → ∀ j, U j → EV 4} {m : S → ∀ j, Φ j → EV 4} {Z : ∀ j, Φ j → U j → Prop} {φ : J → S → EV 4} {a : J → S → ℝ} {c : J → S → EV 4}

theorem Cfg.inC (C : Cfg p m Z φ a c) (y : S) (j : J) : InC (p y j) (c j y) := (((C.fam j).pol y).comp _ fun A => (C.inn y j A).le)

theorem Cfg.inj (C : Cfg p m Z φ a c) (y : S) (j : J) : Function.Injective (p y j) := fun v w h => ((C.fam j).pol y).iv w v 1 (by rw [one_smul]; exact h)

theorem Cfg.nec (C : Cfg p m Z φ a c) (y : S) (j : J) (v : U j) : p y j v ≠ c j y := fun h => by
  -- a vertex is on some facet, the inner point is on none
  have P := (C.fam j).pol y
  by_cases q : ∃ A, m y j A ⬝ᵥ p y j v = 0
  · obtain ⟨A, hA⟩ := q; rw [h] at hA; exact (C.inn y j A).ne' hA
  · push Not at q
    have := fun z => P.kv v z fun A hA => (q A hA).elim
    obtain ⟨s, hs⟩ := this (Pi.single 0 1); obtain ⟨t, ht⟩ := this (Pi.single 1 1)
    have s0 := congrFun hs 0; have s1 := congrFun hs 1; have t0 := congrFun ht 0; have t1 := congrFun ht 1
    simp at s0 s1 t0 t1
    rcases s1 with r | r
    · rw [r] at s0; simp at s0
    · rw [r] at t1; simp at t1

theorem sm_hc {P : J → I × S → M4} {y0 : S} (N : Hom4 p φ c P y0) (r t : ℝ) (y : S) (j : J) (v : U j) : sm p c P y0 (t * r) y j v = hc (sm p c P y0 r) (fun j _ => c j y0) t y j v := by
  have hP : IsUnit (P j (1, y)).det := (N.dt j _).isUnit
  have e : ∀ y, P j (1, y) *ᵥ Pi.single 0 1 = c j y := fun y => by rw [mulVec_single_one]; funext a; exact N.c1 j y a
  have k : (P j (1, y0) * (P j (1, y))⁻¹) *ᵥ c j y = c j y0 := by rw [← mulVec_mulVec, ← e y, mulVec_mulVec _ (P j (1, y))⁻¹, nonsing_inv_mul _ hP, one_mulVec, e]
  have f : ∀ t, sm p c P y0 t y j v = c j y0 + t • ((P j (1, y0) * (P j (1, y))⁻¹) *ᵥ (p y j v - c j y)) := fun t => by
    unfold sm hc; rw [mulVec_add, mulVec_smul, k]
  show _ = c j y0 + t • (sm p c P y0 r y j v - c j y0)
  rw [f, f, add_sub_cancel_left, mul_smul]

end

theorem ifC_of (hA : Start) (hB : SmallExt) (hS : Stack) (hF : FanOf) (hM : Move) (hP : Push) (hW : Weld) (hR : RealC) : IfC := by
  intro s _ E H ne co J _ j0 V _ L g J2 gr fac sys N
  have : Nonempty (Basic E H) := ne.to_subtype
  have : CompactSpace (Basic E H) := isCompact_iff_compactSpace.1 co
  obtain ⟨U, Φ, _, _, p, m, Z, φ, a, c, P, y0, l, C, N4, back⟩ := hA (Basic E H) J j0 V L g J2 (fun j v a => reg_cont (gr j v a)) fac N
  refine hR s E H ne co J V L g l J2 gr fac (back ?_)
  obtain ⟨r0, r00, h0⟩ := hB _ J U Φ p m Z φ a c P y0 J2 C N4
  obtain ⟨r1, r10, h1⟩ := hM _ J U Φ p m Z φ a c P y0 C N4
  set r := min (r0 / 2) r1 with hr
  have rp : 0 < r := lt_min (half_pos r00) r10
  obtain ⟨τ, Ψ, G, t0, t1, iso, lin, g1, g2⟩ := h1 r rp (min_le_right _ _)
  have rr : (1 + τ) * r ≤ r0 := by have : r ≤ r0 / 2 := min_le_left _ _
                                   nlinarith
  obtain ⟨⟨m', C'⟩, X⟩ := h0 ((1 + τ) * r) (by positivity) rr
  have fan := hF _ J U Φ _ _ _ _ _ _ J2 C' (hS _ J _ _ _ X)
  have str := hP _ J U Φ _ _ Z Ψ G fan (fun y j => C'.inj y j) (fun y j v => C'.nec y j v) iso lin fun y j => C'.inC y j
  refine hW _ J U Φ p m Z φ a c τ J2 C t0 ?_
  have e1 : (fun (y : Basic E H) j v => G y j *ᵥ sm p c P y0 ((1 + τ) * r) y j v) = hc p c (1 + τ) := by
    funext y j v
    rw [sm_hc N4]; unfold hc
    rw [mulVec_add, mulVec_smul, mulVec_sub, g1, g2]
  have e2 : (fun j (y : Basic E H) => G y j *ᵥ c j y0) = c := by funext j y; exact g1 y j
  rw [e1, e2] at str
  exact str

end PT4.Jq

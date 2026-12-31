/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef
public import Library.FacetEveryType.Cut

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE WORDS FOR EVERY DIMENSION. Definitions, their agreement with the words of the case d = 4, and a star in each dimension. Nothing is proved here about the Host Lemma.
(words at m = 5) field by field the same texts. (simplex) h = the last coordinate, p_e = the other coordinates.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm

abbrev EV (m : ℕ) := Fin m → ℝ

/-! ## 1. Cones, stars, hosts -/
/-- x lists the extreme rays, h the facet forms of a pointed cone with inner points, each once -/
structure Pol {m : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] (x : ι → EV m) (h : φ → EV m) : Prop where
  nn : ∀ f i, 0 ≤ h f ⬝ᵥ x i
  pos : ∃ l : EV m, ∀ i, 0 < l ⬝ᵥ x i
  nz : ∀ f, ∃ i, 0 < h f ⬝ᵥ x i
  kv : ∀ i y, (∀ f, h f ⬝ᵥ x i = 0 → h f ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • x i
  kf : ∀ f y, (∀ i, h f ⬝ᵥ x i = 0 → y ⬝ᵥ x i = 0) → ∃ c : ℝ, y = c • h f
  iv : ∀ i j, ∀ c : ℝ, x j = c • x i → j = i
  jf : ∀ f g, ∀ c : ℝ, h g = c • h f → g = f
  comp : ∀ y, (∀ f, 0 ≤ h f ⬝ᵥ y) → ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • x i

/-- a star: h = 0, p_e >= 0 is the cone over a simple (m-2)-polytope with exactly the facets p_e, and the side h < 0 is open -/
structure Star {m : ℕ} {I : Type} [Fintype I] (h : EV m) (p : I → EV m) : Prop where
  pt : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → y = 0
  ind : ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∀ (a : ℝ) (c : I → ℝ), (∀ e, p e ⬝ᵥ y ≠ 0 → c e = 0) → a • h + ∑ e, c e • p e = 0 → a = 0 ∧ ∀ e, c e = 0
  fac : ∀ e, ∃ y, h ⬝ᵥ y = 0 ∧ p e ⬝ᵥ y = 0 ∧ ∀ e', e' ≠ e → 0 < p e' ⬝ᵥ y
  up : ∃ u, h ⬝ᵥ u < 0 ∧ ∀ e, 0 < p e ⬝ᵥ u

/-- the facet forms of a host: -h, the second facets p, the hidden facets s -/
def fct {m : ℕ} {I S : Type} (h : EV m) (p : I → EV m) (s : S → EV m) : Option I ⊕ S → EV m
  | .inl none => -h
  | .inl (some e) => p e
  | .inr σ => s σ

/-! ## 2. The table of the cuts and the names of the capped cone -/
/-- what the cuts use of the numbers a^r_s, r = 1..4, s = 1..D; the right sides may move by η -/
structure Tab {D : ℕ} (η : ℝ) (α : Fin 4 → Fin D → ℝ) : Prop where
  lo : ∀ r s, 4 / 5 ≤ α r s
  four : ∀ (z : Fin D → ℝ) (b : Fin 4 → ℝ), (∀ s, 0 ≤ z s) → (∀ r, |b r - 1| ≤ η) → (∀ r, b r ≤ ∑ s, α r s * z s) →
    ∀ [DecidablePred (Sum.elim (fun s => z s = 0) fun r => ∑ s, α r s * z s = b r)], (Finset.univ.filter (Sum.elim (fun s => z s = 0) fun r => ∑ s, α r s * z s = b r)).card ≤ D
  col : ∀ r r', r ≠ r' → ∀ s, α r s ≠ α r' s
  gp : ∀ (M : Finset (Fin D)) (R : Finset (Fin 4)) (c : Fin 4 → ℝ), R.card ≤ M.card → (∀ r, r ∉ R → c r = 0) → (∀ s ∈ M, ∑ r, c r * α r s = 0) → ∀ r, c r = 0
  three : ∀ d : Fin 4 → ℝ, (∃ r, d r = 0) → ∑ r, d r = 0 → (∀ s, ∑ r, d r * α r s = 0) → ∀ r, d r = 0
  fac : ∀ r, ∃ z : Fin D → ℝ, (∀ s, 0 < z s) ∧ ∑ s, α r s * z s = 1 ∧ ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s
  dt : ∀ s, α 0 s - 2 * α 1 s + α 2 s ≠ 0

/-- the names: forms N, corners G, edges L, bottom vertices B; a corner lies in D+1 forms, the edge ed v a in the D forms of v without Hv v a; the last form of a corner is in each of its edges -/
structure Comb (D : ℕ) (G N L B : Type) where
  Hv : G → Fin (D + 1) → N
  e0 : L → G
  e1 : L → G
  tri : L → Fin D → N
  ed : G → Fin D → L
  q : G → Fin D → Fin D → Fin (D + 1)
  Zn : N → B → Prop
  qt : ∀ v a i, Hv v (q v a i) = tri (ed v a) i
  qi : ∀ v a, Function.Injective (q v a)
  qa : ∀ v a i, q v a i ≠ a.castSucc
  hv : ∀ v, Function.Injective (Hv v)
  ends : ∀ v a, v = e0 (ed v a) ∨ v = e1 (ed v a)
  at0 : ∀ l, ∃ a, ed (e0 l) a = l
  at1 : ∀ l, ∃ a, ed (e1 l) a = l
  only : ∀ l v, (∀ i, ∃ m, Hv v m = tri l i) → v = e0 l ∨ v = e1 l
  inj : ∀ v w, (∀ m, ∃ m', Hv w m' = Hv v m) → v = w
  ne : ∀ l, e0 l ≠ e1 l
  bz : ∀ l b, ∃ i, ¬ Zn (tri l i) b
  cov : ∀ n, ∃ v m, Hv v m = n
  fi : ∀ b b', (∀ n, Zn n b → Zn n b') → b' = b
  con : ∀ v w, Relation.ReflTransGen (fun v w => ∃ l, (v = e0 l ∧ w = e1 l) ∨ (v = e1 l ∧ w = e0 l)) v w

/-- vectors and forms with the tables of C: H the forms, ph the marked facet, s = 1 on the vertices, u the corners, f the bottom vertices -/
structure Rlz {D : ℕ} {G N L B : Type} [Fintype G] [Fintype B] (C : Comb D G N L B) (H : N → EV (D + 2)) (ph s : EV (D + 2)) (u : G → EV (D + 2)) (f : B → EV (D + 2)) : Prop where
  un : ∀ n v, 0 ≤ H n ⬝ᵥ u v ∧ (H n ⬝ᵥ u v = 0 ↔ ∃ m, C.Hv v m = n)
  uk : ∀ v y, (∀ m, H (C.Hv v m) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • u v
  up : ∀ v, 0 < ph ⬝ᵥ u v
  us : ∀ v, s ⬝ᵥ u v = 1
  fn : ∀ n b, 0 ≤ H n ⬝ᵥ f b ∧ (H n ⬝ᵥ f b = 0 ↔ C.Zn n b)
  fp : ∀ b, ph ⬝ᵥ f b = 0
  fs : ∀ b, s ⬝ᵥ f b = 1
  fk : ∀ b y, (∀ n, C.Zn n b → H n ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • f b
  k0 : ∀ y, (∀ b, y ⬝ᵥ f b = 0) → ∃ c : ℝ, y = c • ph
  comp : ∀ y, (∀ n, 0 ≤ H n ⬝ᵥ y) → 0 ≤ ph ⬝ᵥ y → ∃ (c : G → ℝ) (d : B → ℝ), (∀ v, 0 ≤ c v) ∧ (∀ b, 0 ≤ d b) ∧ y = ∑ v, c v • u v + ∑ b, d b • f b

/-! ## 3. What the glueing uses -/
/-- what is used of the cones X+ and of the cuts; K any type of states, A the forms, h the caps of the corners, f the bottom vertices, r v i the names of the forms of the star at v, p0 the marked facet -/
structure Geo {m : ℕ} {K P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I] (A : K → P → EV m) (h : K → G → EV m) (f : K → B → EV m) (r : G → I → P) (p0 : P) (Zf : P → B → Prop) (adj : G → G → Prop) : Prop where
  ln : ∀ j, ∃ l : EV m, ∀ y, y ≠ 0 → (∀ p, 0 ≤ A j p ⬝ᵥ y) → 0 < l ⬝ᵥ y
  cov : ∀ p, p ≠ p0 → ∃ v i, r v i = p
  unc : ∀ v i, r v i ≠ p0
  k1 : ∀ j y, (∀ p, 0 ≤ A j p ⬝ᵥ y) → (∀ v, 0 ≤ h j v ⬝ᵥ y) →
    ∃ (c : B → ℝ) (z : G → EV m), (∀ b, 0 ≤ c b) ∧ (∀ v, h j v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ A j (r v i) ⬝ᵥ z v) ∧ y = ∑ b, c b • f j b + ∑ v, z v
  far : ∀ j v y, y ≠ 0 → h j v ⬝ᵥ y ≤ 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ y) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ y
  fn : ∀ j p b, 0 ≤ A j p ⬝ᵥ f j b ∧ (A j p ⬝ᵥ f j b = 0 ↔ Zf p b)
  fh : ∀ j v b, 0 < h j v ⬝ᵥ f j b
  f0 : ∀ b, ∃ v i, ¬ Zf (r v i) b
  fk : ∀ j b y, (∀ v i, Zf (r v i) b → A j (r v i) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • f j b
  fi : ∀ b b', (∀ p, Zf p b → Zf p b') → b' = b
  z0 : ∀ b, Zf p0 b
  k0 : ∀ j y, (∀ b, y ⬝ᵥ f j b = 0) → ∃ c : ℝ, y = c • A j p0
  frame : ∀ v v', adj v v' → ∀ j j' (Θ : EV m ≃ₗ[ℝ] EV m), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A j' (r v i) ⬝ᵥ Θ y = c * (A j (r v i) ⬝ᵥ y)) →
    j = j' ∧ ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y
  con : ∀ v v', Relation.ReflTransGen adj v v'
  edge : ∃ v v', adj v v'

/-! ## 4. The end words -/
/-- the points w (e i) are the vertices of a facet of w, each listed once, and one projective map carries each F i to w (e i), with positive factors -/
def FacetProj {D : ℕ} {ι κ : Type} (F : ι → Fin D → ℝ) (w : κ → Fin (D + 1) → ℝ) (e : ι → κ) : Prop :=
  Function.Injective e ∧ PT4Fin.IsFacet w (Set.range e) ∧
    ∃ (φ : (ℝ × (Fin D → ℝ)) →ₗ[ℝ] (ℝ × (Fin (D + 1) → ℝ))) (c : ι → ℝ), Function.Injective φ ∧ ∀ i, 0 < c i ∧ φ (1, F i) = c i • ((1 : ℝ), w (e i))

theorem Pol5 {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV 5} {h : φ → EV 5} : Pol x h ↔ PT4.Fv.Pol x h :=
  ⟨fun p => ⟨p.nn, p.pos, p.nz, p.kv, p.kf, p.iv, p.jf, p.comp⟩, fun p => ⟨p.nn, p.pos, p.nz, p.kv, p.kf, p.iv, p.jf, p.comp⟩⟩

theorem Star5 {I : Type} [Fintype I] {h : EV 5} {p : I → EV 5} : Star h p ↔ PT4.Pa.Star h p :=
  ⟨fun s => ⟨s.pt, s.ind, s.fac, s.up⟩, fun s => ⟨s.pt, s.ind, s.fac, s.up⟩⟩

theorem fct5 {I S : Type} (h : EV 5) (p : I → EV 5) (s : S → EV 5) : fct h p s = PT4.Pa.fct h p s := by
  funext f; rcases f with (_ | e) | σ <;> rfl

end PT4.Dm

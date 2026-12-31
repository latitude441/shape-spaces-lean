/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.GoodStar
public import Library.FacetEveryDimension.Triang

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The core K_y: a simple cone with cuts along all its edges and a cap at each corner.
WORDS. `SCmb`: names N of the forms, corners C; c v i = the form number i at v; fl v i = the other end of the edge number i at v (the one that changes the form number i); each form has one number `lab`. For the flags of a polytope: c v i = the face of dimension i of the flag v. `SRl`: the forms H n, the corners u v with s(u v) = 1; H n is 0 at u v exactly if n is one of the c v i. `tau v i`: linear, -1 at u v, 1 at the other end. `cut`: sum_k t^i_(r k) H_(c v (i.succAbove k)) - ep (s + ka sl(v,i,r) tau v i), with odd slopes sl. `cap v` = sum_m H_(c v m) - 40 ep s. `Eg`: the edges, as pairs (number, set of the two ends). `Sml`: the finite list of conditions on small ka, ep.
(`extrS`) Let y /= 0 have all forms >= 0 and all caps > 0, and let y be extreme. If the cut r0 of the edge (v,i) is 0 at y, the forms H of this edge have a sum <= 13/10 ep s(y). So by the caps the two other forms at the ends are > 38 ep s(y), and by `ne` all forms off the edge are. So a cut of another edge is not 0. So all zero forms at y are forms of this edge, at most D of them (table lemma), so y is not extreme. If no cut is 0 at y, then y is a corner u v, where the cap is < 0. (`farS`) under a cap at v all forms not at v and all other caps are > 0. (`k1S`) each y with all forms and caps >= 0 is a sum of extreme ones, and these lie on a cap. (`sml_ex`) `ne`: sum_k H_(c v k) + H_n > 0 at each corner. `nc`: H_n = H_n(u v) s + a combination of the H_(c v m). Both give a bound for ep; |tau v i| <= M s on the cone gives the bound for ka.

Notes on the statements. Finite combinatorics and linear inequalities; no compactness, no state. The slopes sl are any numbers in [-1,1], odd under the change of the ends. D >= 1. No cited theorem.

=== STATEMENTS
* SCmb, SRl, tau, cut, cap, Eg, Sml : The core K_y: a simple cone with cuts along all its edges and a cap at each corner. WORDS: `SCmb`: names N of the forms, corners C; c v i = the form number i at v; fl v i = the other end of the edge number i at v (the one that changes the form number i); each form has one number `lab`. For the flags of a polytope: c v i = the face of dimension i of the flag v.
* offE : Another edge at v' has a form that is not a form of the edge (v,i)
* offV : An edge that is not at v has a form that is not a form of v
* extrS : No extreme vector is off all caps
* sml_ex : SMALL NUMBERS: all small ep and all small ka will do
-/

/-! # Symmetry exact any dim: core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct

open PT4.Dm.Prm (raysB moreB)

structure SCmb (D : ℕ) (N C : Type) where
  c : C → Fin (D + 1) → N
  fl : C → Fin (D + 1) → C
  lab : N → Fin (D + 1)
  lc : ∀ v i, lab (c v i) = i
  inj : ∀ v w, (∀ i, c v i = c w i) → v = w
  f1 : ∀ v i j, j ≠ i → c (fl v i) j = c v j
  f2 : ∀ v i, c (fl v i) i ≠ c v i
  f3 : ∀ v w i, (∀ j, j ≠ i → c w j = c v j) → w = v ∨ w = fl v i
  con : ∀ v w, Relation.ReflTransGen (fun v w => ∃ i, w = fl v i) v w
  cov : ∀ n, ∃ v i, c v i = n

section

variable {D : ℕ} {N C : Type} (X : SCmb D N C)

theorem SCmb.ff (v i) : X.fl (X.fl v i) i = v := by
  rcases X.f3 (X.fl v i) v i fun j h => (X.f1 v i j h).symm with h | h
  · exact absurd (congrArg (fun w => X.c w i) h).symm (X.f2 v i)
  · exact h.symm

theorem SCmb.fne (v i) : X.fl v i ≠ v := fun h => X.f2 v i (by rw [h])

theorem SCmb.lj {v w i j} (h : X.c v i = X.c w j) : i = j := by rw [← X.lc v i, h, X.lc]

/-- the name of an edge -/
def SCmb.e (v : C) (i : Fin (D + 1)) : Fin (D + 1) × Set C := (i, {v, X.fl v i})

abbrev SCmb.Eg : Type := {p : Fin (D + 1) × Set C // ∃ v i, p = X.e v i}

def SCmb.eg (v : C) (i : Fin (D + 1)) : X.Eg := ⟨X.e v i, v, i, rfl⟩

theorem SCmb.eg_fl (v i) : X.eg (X.fl v i) i = X.eg v i := Subtype.ext (Prod.ext rfl (by show ({X.fl v i, X.fl (X.fl v i) i} : Set C) = {v, X.fl v i}; rw [X.ff, Set.pair_comm]))

theorem SCmb.eg_eq {v w i j} (h : X.eg v i = X.eg w j) : i = j ∧ (v = w ∨ v = X.fl w j) := by
  have h1 : i = j := congrArg (fun p : X.Eg => p.1.1) h
  have h2 : ({v, X.fl v i} : Set C) = {w, X.fl w j} := congrArg (fun p : X.Eg => p.1.2) h
  have : v ∈ ({w, X.fl w j} : Set C) := h2 ▸ Set.mem_insert _ _
  exact ⟨h1, by simpa using this⟩

/-- another edge at v' has a form that is not a form of the edge (v,i) -/
theorem SCmb.offE {v w i j} (h : X.eg w j ≠ X.eg v i) : ∃ k, k ≠ j ∧ ∀ m, m ≠ i → X.c v m ≠ X.c w k := by
  by_contra hc
  push Not at hc
  have ij : i = j := by
    by_contra q
    obtain ⟨m, m1, m2⟩ := hc i q
    exact m1 (X.lj m2)
  subst ij
  rcases X.f3 v w i fun k hk => by
    obtain ⟨m, -, m2⟩ := hc k hk
    rw [← m2, X.lj m2] with e | e
  · exact h (by rw [e])
  · exact h (by rw [e, X.eg_fl])

/-- an edge that is not at v has a form that is not a form of v -/
theorem SCmb.offV {v w j} (h : ∀ i, X.eg v i ≠ X.eg w j) : ∃ k, k ≠ j ∧ ∀ m, X.c v m ≠ X.c w k := by
  by_contra hc
  push Not at hc
  rcases X.f3 w v j fun k hk => by
    obtain ⟨m, m2⟩ := hc k hk
    rw [← m2, X.lj m2] with e | e
  · exact h j (by rw [e])
  · exact h j (by rw [e, X.eg_fl])

end

section

variable {D : ℕ} {N C : Type} [Fintype C]

structure SRl (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : C → EV (D + 2)) : Prop where
  un : ∀ n v, 0 ≤ H n ⬝ᵥ u v ∧ (H n ⬝ᵥ u v = 0 ↔ ∃ i, X.c v i = n)
  uk : ∀ v y, (∀ i, H (X.c v i) ⬝ᵥ y = 0) → ∃ t : ℝ, y = t • u v
  us : ∀ v, s ⬝ᵥ u v = 1
  comp : ∀ y, (∀ n, 0 ≤ H n ⬝ᵥ y) → ∃ t : C → ℝ, (∀ v, 0 ≤ t v) ∧ y = ∑ v, t v • u v

variable {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)}

theorem SRl.low (R : SRl X H s u) (z : EV (D + 2)) {b : ℝ} (hz : ∀ v, b ≤ z ⬝ᵥ u v) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) : b * (s ⬝ᵥ y) ≤ z ⬝ᵥ y := by
  obtain ⟨t, t0, rfl⟩ := R.comp y hy
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, R.us, mul_one, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hz v) (t0 v)

theorem SRl.pos (R : SRl X H s u) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) (y0 : y ≠ 0) : 0 < s ⬝ᵥ y := by
  obtain ⟨t, t0, rfl⟩ := R.comp y hy
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, R.us, mul_one]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun v _ => t0 v) fun h => y0 ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => t0 v).1 h.symm
  exact Finset.sum_eq_zero fun v hv => by rw [this v hv, zero_smul]

/-- the coordinate along an edge -/
noncomputable def tau (X : SCmb D N C) (H : N → EV (D + 2)) (u : C → EV (D + 2)) (v : C) (i : Fin (D + 1)) : EV (D + 2) :=
  (H (X.c v i) ⬝ᵥ u (X.fl v i))⁻¹ • H (X.c v i) - (H (X.c (X.fl v i) i) ⬝ᵥ u v)⁻¹ • H (X.c (X.fl v i) i)

theorem tau_fl (v i) : tau X H u (X.fl v i) i = -tau X H u v i := by unfold tau; rw [X.ff, neg_sub]

theorem SRl.en (R : SRl X H s u) (v i) : 0 < H (X.c v i) ⬝ᵥ u (X.fl v i) := lt_of_le_of_ne (R.un _ _).1 fun h => by
  obtain ⟨j, hj⟩ := (R.un _ _).2.1 h.symm
  obtain rfl := X.lj hj
  exact X.f2 v j hj

theorem SRl.en' (R : SRl X H s u) (v i) : 0 < H (X.c (X.fl v i) i) ⬝ᵥ u v := by have := R.en (X.fl v i) i; rwa [X.ff] at this

theorem SRl.t0 (R : SRl X H s u) (v i) : tau X H u v i ⬝ᵥ u v = -1 := by
  rw [tau, sub_dotProduct, smul_dotProduct, smul_dotProduct, (R.un _ v).2.2 ⟨i, rfl⟩, smul_zero, smul_eq_mul, inv_mul_cancel₀ (R.en' v i).ne', zero_sub]

theorem SRl.t1 (R : SRl X H s u) (v i) : tau X H u v i ⬝ᵥ u (X.fl v i) = 1 := by
  have := R.t0 (X.fl v i) i
  rw [tau_fl, neg_dotProduct] at this; linarith

variable {ρ : Type} {τ : Fin (D + 1) → ρ → Fin D → ℝ} {ep ka : ℝ} {sl : C → Fin (D + 1) → ρ → ℝ}

noncomputable def cut (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : C → EV (D + 2)) (τ : Fin (D + 1) → ρ → Fin D → ℝ) (ep ka : ℝ) (sl : C → Fin (D + 1) → ρ → ℝ) (v : C) (i : Fin (D + 1)) (r : ρ) : EV (D + 2) :=
  ∑ k, τ i r k • H (X.c v (i.succAbove k)) - ep • (s + (ka * sl v i r) • tau X H u v i)

theorem cut_dot (v i r) (y : EV (D + 2)) : cut X H s u τ ep ka sl v i r ⬝ᵥ y = ∑ k, τ i r k * (H (X.c v (i.succAbove k)) ⬝ᵥ y) - ep * (s ⬝ᵥ y + ka * sl v i r * (tau X H u v i ⬝ᵥ y)) := by
  simp only [cut, sub_dotProduct, sum_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul]

def Odd (X : SCmb D N C) (sl : C → Fin (D + 1) → ρ → ℝ) : Prop := ∀ v i r, sl (X.fl v i) i r = -sl v i r

theorem cut_fl (os : Odd X sl) (v i r) : cut X H s u τ ep ka sl (X.fl v i) i r = cut X H s u τ ep ka sl v i r := by
  unfold cut
  rw [os, tau_fl]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [X.f1 v i _ (Fin.succAbove_ne _ _)]
  · rw [smul_neg, mul_neg, neg_smul, neg_neg]

/-- the cap -/
def cap (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (ep : ℝ) (v : C) : EV (D + 2) := ∑ m, H (X.c v m) - (40 * ep) • s

theorem cap_dot (v) (y : EV (D + 2)) : cap X H s ep v ⬝ᵥ y = ∑ m, H (X.c v m) ⬝ᵥ y - 40 * (ep * (s ⬝ᵥ y)) := by
  simp only [cap, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- all forms of the core -/
noncomputable def FS (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : C → EV (D + 2)) (τ : Fin (D + 1) → ρ → Fin D → ℝ) (ep ka : ℝ) (sl : C → Fin (D + 1) → ρ → ℝ) : N ⊕ X.Eg × ρ → EV (D + 2)
  | .inl n => H n
  | .inr (p, r) => cut X H s u τ ep ka sl p.2.choose p.2.choose_spec.choose r

/-- the names of the forms at a corner -/
def rS (X : SCmb D N C) (v : C) : Fin (D + 1) ⊕ Fin (D + 1) × ρ → N ⊕ X.Eg × ρ
  | .inl m => .inl (X.c v m)
  | .inr (i, r) => .inr (X.eg v i, r)

theorem FS_eg (os : Odd X sl) (v i r) : FS X H s u τ ep ka sl (.inr (X.eg v i, r)) = cut X H s u τ ep ka sl v i r := by
  have h : X.eg v i = X.eg (X.eg v i).2.choose (X.eg v i).2.choose_spec.choose := Subtype.ext (X.eg v i).2.choose_spec.choose_spec
  show cut X H s u τ ep ka sl (X.eg v i).2.choose (X.eg v i).2.choose_spec.choose r = _
  obtain ⟨h1, h2⟩ := X.eg_eq h
  rw [← h1] at h2 ⊢
  rcases h2 with h2 | h2
  · rw [← h2]
  · conv_rhs => rw [h2, cut_fl os]

/-- small numbers -/
structure Sml (X : SCmb D N C) (H : N → EV (D + 2)) (s : EV (D + 2)) (u : C → EV (D + 2)) (δ ep ka : ℝ) : Prop where
  e0 : 0 < ep
  k0 : 0 < ka
  nc : ∀ v (y : EV (D + 2)), y ≠ 0 → (∀ m, 0 ≤ H (X.c v m) ⬝ᵥ y) → cap X H s ep v ⬝ᵥ y ≤ 0 → 0 < s ⬝ᵥ y ∧ ∀ n, (∀ m, X.c v m ≠ n) → 100 * (ep * (s ⬝ᵥ y)) < H n ⬝ᵥ y
  ne : ∀ v i (y : EV (D + 2)), (∀ n, 0 ≤ H n ⬝ᵥ y) → ∀ n, (∀ m, X.c v m ≠ n) → (∀ m, X.c (X.fl v i) m ≠ n) → 100 * (ep * (s ⬝ᵥ y)) ≤ ∑ k, H (X.c v (i.succAbove k)) ⬝ᵥ y + H n ⬝ᵥ y
  kb : ∀ v i (y : EV (D + 2)), (∀ n, 0 ≤ H n ⬝ᵥ y) → ka * |tau X H u v i ⬝ᵥ y| ≤ δ * (s ⬝ᵥ y)

end

section

variable {D : ℕ} {N C μ : Type} [Fintype C] [Fintype μ] {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)}
  {τ : Fin (D + 1) → (Fin 3 ⊕ μ) → Fin D → ℝ} {δ ep ka : ℝ} {sl : C → Fin (D + 1) → (Fin 3 ⊕ μ) → ℝ}

variable (R : SRl X H s u) (S : Sml X H s u δ ep ka) (hT : ∀ a, Fdm.TabR δ (τ a)) (os : Odd X sl) (bs : ∀ v i r, |sl v i r| ≤ 1)

include R S hT bs

theorem kbS (v i r) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) : |ka * sl v i r * (tau X H u v i ⬝ᵥ y)| ≤ δ * (s ⬝ᵥ y) := by
  rw [abs_mul, abs_mul, abs_of_pos S.k0]
  calc ka * |sl v i r| * |tau X H u v i ⬝ᵥ y| ≤ ka * 1 * |tau X H u v i ⬝ᵥ y| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (bs v i r) S.k0.le) (abs_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact S.kb v i y hy

theorem elowS (v i r) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) (s0 : 0 ≤ s ⬝ᵥ y) : 4 / 5 * ∑ k, H (X.c v (i.succAbove k)) ⬝ᵥ y - 1001 / 1000 * (ep * (s ⬝ᵥ y)) ≤ cut X H s u τ ep ka sl v i r ⬝ᵥ y := by
  rw [cut_dot]
  have a : ka * sl v i r * (tau X H u v i ⬝ᵥ y) ≤ 1 / 1000 * (s ⬝ᵥ y) := (le_abs_self _).trans ((kbS R S hT bs v i r hy).trans (mul_le_mul_of_nonneg_right (hT i).d1 s0))
  have b := mul_le_mul_of_nonneg_left a S.e0.le
  have d : 4 / 5 * ∑ k, H (X.c v (i.succAbove k)) ⬝ᵥ y ≤ ∑ k, τ i r k * (H (X.c v (i.succAbove k)) ⬝ᵥ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((hT i).lo r k) (hy _)
  linarith

theorem elow1 (v i r) {k} (hk : k ≠ i) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) (s0 : 0 ≤ s ⬝ᵥ y) : 4 / 5 * (H (X.c v k) ⬝ᵥ y) - 1001 / 1000 * (ep * (s ⬝ᵥ y)) ≤ cut X H s u τ ep ka sl v i r ⬝ᵥ y := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
  have := Finset.single_le_sum (f := fun k => H (X.c v (i.succAbove k)) ⬝ᵥ y) (fun k _ => hy _) (Finset.mem_univ k)
  have := elowS R S hT bs v i r hy s0
  linarith

include os in
/-- no extreme vector is off all caps -/
theorem extrS {y : EV (D + 2)} (y0 : y ≠ 0) (hy : ∀ p, 0 ≤ FS X H s u τ ep ka sl p ⬝ᵥ y) (hh : ∀ v, 0 < cap X H s ep v ⬝ᵥ y)
    (hx : ∀ z, (∀ p, FS X H s u τ ep ka sl p ⬝ᵥ y = 0 → FS X H s u τ ep ka sl p ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y) : False := by
  classical
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => hy (.inl n)
  have s0 := R.pos h1 y0
  have e0 := S.e0
  have es : 0 < ep * (s ⬝ᵥ y) := mul_pos e0 s0
  by_cases hE : ∃ v i r, cut X H s u τ ep ka sl v i r ⬝ᵥ y = 0
  · obtain ⟨v, i, r0, hr⟩ := hE
    have sm : ∑ k, H (X.c v (i.succAbove k)) ⬝ᵥ y ≤ 13 / 10 * (ep * (s ⬝ᵥ y)) := by have := elowS R S hT bs v i r0 h1 s0.le; linarith
    have en : ∀ w, (∀ k, X.c w (i.succAbove k) = X.c v (i.succAbove k)) → 38 * (ep * (s ⬝ᵥ y)) < H (X.c w i) ⬝ᵥ y := fun w hw => by
      have := hh w
      rw [cap_dot, qs_split i fun m => H (X.c w m) ⬝ᵥ y] at this
      simp only [hw] at this
      linarith
    have off : ∀ n, (∀ k, X.c v (i.succAbove k) ≠ n) → 38 * (ep * (s ⬝ᵥ y)) < H n ⬝ᵥ y := fun n hn => by
      have one : ∀ w, (∀ k, X.c w (i.succAbove k) = X.c v (i.succAbove k)) → (∃ m, X.c w m = n) → 38 * (ep * (s ⬝ᵥ y)) < H n ⬝ᵥ y := by
        rintro w hw ⟨m, rfl⟩
        rcases qs_cases i m with rfl | ⟨k, rfl⟩
        · exact en w hw
        · exact absurd (hw k).symm (hn k)
      by_cases p0 : ∃ m, X.c v m = n
      · exact one v (fun _ => rfl) p0
      by_cases p1 : ∃ m, X.c (X.fl v i) m = n
      · exact one (X.fl v i) (fun k => X.f1 v i _ (Fin.succAbove_ne _ _)) p1
      push Not at p0 p1
      have := S.ne v i y h1 n p0 p1
      linarith
    let g : Fin D ⊕ (Fin 3 ⊕ μ) → EV (D + 2) := Sum.elim (fun k => H (X.c v (i.succAbove k))) fun r => cut X H s u τ ep ka sl v i r
    let Y := Finset.univ.filter fun j => g j ⬝ᵥ y = 0
    have cX : Y.card ≤ D := by
      let z : Fin D → ℝ := fun k => H (X.c v (i.succAbove k)) ⬝ᵥ y / (ep * (s ⬝ᵥ y))
      let b : Fin 3 ⊕ μ → ℝ := fun r => 1 + ka * sl v i r * (tau X H u v i ⬝ᵥ y) / (s ⬝ᵥ y)
      have key : ∀ r, cut X H s u τ ep ka sl v i r ⬝ᵥ y = (ep * (s ⬝ᵥ y)) * (∑ k, τ i r k * z k - b r) := fun r => by
        rw [cut_dot, mul_sub, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [z]; field_simp
        · simp only [b]; field_simp
      have four := (hT i).four z b (fun k => div_nonneg (h1 _) es.le) (fun r => by
        simp only [b]
        rw [add_sub_cancel_left, abs_div, abs_of_pos s0, div_le_iff₀ s0]; exact kbS R S hT bs v i r h1) (fun r => by
        have := hy (.inr (X.eg v i, r)); rw [FS_eg os, key] at this
        linarith [nonneg_of_mul_nonneg_right this es])
        (Finset.univ.filter fun k => z k = 0) (Finset.univ.filter fun r => ∑ k, τ i r k * z k = b r) (fun i hi => (Finset.mem_filter.1 hi).2) (fun r hr => (Finset.mem_filter.1 hr).2)
      refine le_trans ?_ four
      rw [← Finset.card_disjSum]
      refine Finset.card_le_card fun j hj => ?_
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases j with k | r
      · rw [Finset.inl_mem_disjSum, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show H (X.c v (i.succAbove k)) ⬝ᵥ y / (ep * (s ⬝ᵥ y)) = 0
        rw [show H (X.c v (i.succAbove k)) ⬝ᵥ y = 0 from hj, zero_div]
      · rw [Finset.inr_mem_disjSum, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hi' : cut X H s u τ ep ka sl v i r ⬝ᵥ y = 0 := hj
        rw [key] at hi'
        exact sub_eq_zero.1 ((mul_eq_zero.1 hi').resolve_left es.ne')
    obtain ⟨z, z1, z2⟩ := moreB g Y (by omega) y0
    have z1' : ∀ j, g j ⬝ᵥ y = 0 → g j ⬝ᵥ z = 0 := fun j hj => z1 j (by simp [Y, hj])
    obtain ⟨d, hd⟩ := hx z (by
      rintro (n | ⟨⟨p, w, j, rfl⟩, r⟩) hp
      · by_cases k : ∃ k, X.c v (i.succAbove k) = n
        · obtain ⟨k, rfl⟩ := k; exact z1' (.inl k) hp
        · push Not at k; have := off n k; have hp' : H n ⬝ᵥ y = 0 := hp; linarith
      · have hp : FS X H s u τ ep ka sl (.inr (X.eg w j, r)) ⬝ᵥ y = 0 := hp
        show FS X H s u τ ep ka sl (.inr (X.eg w j, r)) ⬝ᵥ z = 0
        by_cases q : X.eg w j = X.eg v i
        · rw [q, FS_eg os] at hp ⊢; exact z1' (.inr r) hp
        · exfalso
          rw [FS_eg os] at hp
          obtain ⟨k, k1, k2⟩ := X.offE q
          have a1 := elow1 R S hT bs w j r k1 h1 s0.le
          have a2 := off _ fun m => k2 (i.succAbove m) (Fin.succAbove_ne _ _)
          rw [hp] at a1; linarith)
    exact z2 d hd
  · push Not at hE
    obtain ⟨cu, u0, hv⟩ := R.comp y h1
    have van : ∀ (z : EV (D + 2)), (∀ n, H n ⬝ᵥ y = 0 → H n ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • y := fun z hz =>
      hx z (by
        rintro (n | ⟨⟨p, w, j, rfl⟩, r⟩) hp
        · exact hz n hp
        · have hp : FS X H s u τ ep ka sl (.inr (X.eg w j, r)) ⬝ᵥ y = 0 := hp
          rw [FS_eg os] at hp; exact absurd hp (hE _ _ _))
    have zz : ∀ n, H n ⬝ᵥ y = 0 → ∀ v, cu v ≠ 0 → H n ⬝ᵥ u v = 0 := fun n hp => by
      have q : H n ⬝ᵥ y = ∑ v, cu v * (H n ⬝ᵥ u v) := by conv_lhs => rw [hv]
                                                         simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [q] at hp
      have s1 := fun v (_ : v ∈ Finset.univ) => mul_nonneg (u0 v) (R.un n v).1
      exact fun v hv => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg s1).1 hp v (Finset.mem_univ v))).resolve_left hv
    by_cases k : ∃ v, cu v ≠ 0
    · obtain ⟨v, hv0⟩ := k
      obtain ⟨d, hd⟩ := van (u v) fun p hp => zz p hp v hv0
      have q1 : s ⬝ᵥ u v = d * (s ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      have q2 : cap X H s ep v ⬝ᵥ u v = d * (cap X H s ep v ⬝ᵥ y) := by conv_lhs => rw [hd, dotProduct_smul, smul_eq_mul]
      rw [R.us] at q1
      rw [cap_dot, R.us, Finset.sum_eq_zero fun m _ => (R.un _ v).2.2 ⟨m, rfl⟩] at q2
      have d0 : 0 < d := pos_of_mul_pos_left (by linarith) s0.le
      have := mul_pos d0 (hh v)
      linarith
    · push Not at k
      exact absurd (by rw [hv]; simp [k]) y0

include os in
theorem farS (v : C) (y : EV (D + 2)) (y0 : y ≠ 0) (hh : cap X H s ep v ⬝ᵥ y ≤ 0) (hy : ∀ i, 0 ≤ FS X H s u τ ep ka sl (rS X v i) ⬝ᵥ y) :
    (∀ p, (∀ i, rS X v i ≠ p) → 0 < FS X H s u τ ep ka sl p ⬝ᵥ y) ∧ ∀ w, w ≠ v → 0 < cap X H s ep w ⬝ᵥ y := by
  obtain ⟨s0, h3⟩ := S.nc v y y0 (fun m => hy (.inl m)) hh
  have es : 0 < ep * (s ⬝ᵥ y) := mul_pos S.e0 s0
  have h1 : ∀ n, 0 ≤ H n ⬝ᵥ y := fun n => by
    by_cases k : ∃ m, X.c v m = n
    · obtain ⟨m, rfl⟩ := k; exact hy (.inl m)
    · push Not at k; have := h3 n k; linarith
  refine ⟨?_, fun w hw => ?_⟩
  · rintro (n | ⟨⟨p, w, j, rfl⟩, r⟩) hp
    · have := h3 n fun m k => hp (.inl m) (by rw [← k]; rfl)
      show 0 < H n ⬝ᵥ y; linarith
    · show 0 < FS X H s u τ ep ka sl (.inr (X.eg w j, r)) ⬝ᵥ y
      rw [FS_eg os]
      obtain ⟨k, k1, k2⟩ := X.offV (v := v) (w := w) (j := j) fun i q => hp (.inr (i, r)) (congrArg (fun e => (Sum.inr (e, r) : N ⊕ X.Eg × (Fin 3 ⊕ μ))) q)
      have a1 := elow1 R S hT bs w j r k1 h1 s0.le
      have a2 := h3 _ k2
      linarith
  · obtain ⟨m, hm⟩ : ∃ m, ∀ m', X.c v m' ≠ X.c w m := by
      by_contra k; push Not at k
      exact hw (X.inj w v fun i => by obtain ⟨m', h⟩ := k i; rw [← h, X.lj h])
    have a1 := h3 _ hm
    have a2 : H (X.c w m) ⬝ᵥ y ≤ ∑ m, H (X.c w m) ⬝ᵥ y := Finset.single_le_sum (f := fun m => H (X.c w m) ⬝ᵥ y) (fun m _ => h1 _) (Finset.mem_univ m)
    rw [cap_dot]; linarith

include os in
theorem k1S [Fintype N] : ∀ y, (∀ p, 0 ≤ FS X H s u τ ep ka sl p ⬝ᵥ y) → (∀ v, 0 ≤ cap X H s ep v ⬝ᵥ y) →
    ∃ z : C → EV (D + 2), (∀ v, cap X H s ep v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ FS X H s u τ ep ka sl (rS X v i) ⬝ᵥ z v) ∧ y = ∑ v, z v := by
  classical
  have : Fintype X.Eg := Fintype.ofFinite _
  intro y hA hh
  refine raysB (κ := (N ⊕ X.Eg × (Fin 3 ⊕ μ)) ⊕ C) (Sum.elim (FS X H s u τ ep ka sl) (cap X H s ep)) ?_
    (fun y => ∃ z : C → EV (D + 2), (∀ v, cap X H s ep v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ FS X H s u τ ep ka sl (rS X v i) ⬝ᵥ z v) ∧ y = ∑ v, z v)
    ?_ ?_ ?_ ?_ y (by rintro (p | v); exacts [hA p, hh v])
  · intro y hy
    by_contra y0
    have a1 : ∀ n, H n ⬝ᵥ y = 0 := fun n => hy (.inl (.inl n))
    have b1 := R.pos (fun n => (a1 n).ge) y0
    have b2 := R.pos (y := -y) (fun n => by rw [dotProduct_neg, a1, neg_zero]) (neg_ne_zero.2 y0)
    rw [dotProduct_neg] at b2; linarith
  · exact ⟨0, fun v => ⟨by simp, fun i => by simp⟩, by simp⟩
  · rintro y y' ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    refine ⟨z + z', fun v => ⟨by rw [Pi.add_apply, dotProduct_add, (hz v).1, (hz' v).1, add_zero], fun i => by
      rw [Pi.add_apply, dotProduct_add]; exact add_nonneg ((hz v).2 i) ((hz' v).2 i)⟩, ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  · rintro t y t0 ⟨z, hz, rfl⟩
    refine ⟨fun v => t • z v, fun v => ⟨by rw [dotProduct_smul, (hz v).1, smul_zero], fun i => by
      rw [dotProduct_smul]; exact mul_nonneg t0 ((hz v).2 i)⟩, ?_⟩
    simp only [Finset.smul_sum]
  · intro y y0 hy hx
    by_cases k : ∃ v, cap X H s ep v ⬝ᵥ y = 0
    · obtain ⟨v, hv⟩ := k
      refine ⟨Pi.single v y, fun w => ?_, by simp⟩
      by_cases h : w = v
      · subst h; rw [Pi.single_eq_same]; exact ⟨hv, fun i => hy (.inl _)⟩
      · rw [Pi.single_eq_of_ne h]; simp
    · push Not at k
      exact (extrS R S hT os bs y0 (fun p => hy (.inl p)) (fun v => lt_of_le_of_ne (hy (.inr v)) (k v).symm) fun z hz => hx z (by
        rintro (p | v) hp; exacts [hz p hp, absurd hp (k v)])).elim

end

section

variable {D : ℕ} {N C : Type} [Fintype C] [Finite N] {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)}

/-- each form at a corner -/
theorem SRl.dec (R : SRl X H s u) (v : C) (z : EV (D + 2)) : ∃ g : Fin (D + 1) → ℝ, ∀ y, z ⬝ᵥ y = (z ⬝ᵥ u v) * (s ⬝ᵥ y) + ∑ m, g m * (H (X.c v m) ⬝ᵥ y) := by
  have fr : ∀ w : EV (D + 2), ∃ φ : EV (D + 2) →ₗ[ℝ] ℝ, ∀ y, φ y = w ⬝ᵥ y := fun w => ⟨dotProductBilin ℝ ℝ w, fun y => rfl⟩
  obtain ⟨φ, hφ⟩ := fr (z - (z ⬝ᵥ u v) • s)
  choose ψ hψ using fun m => fr (H (X.c v m))
  have := (mem_span_of_iInf_ker_le_ker (L := ψ) (K := φ) (fun y hy => by
    obtain ⟨t, rfl⟩ := R.uk v y fun m => by have := (Submodule.mem_iInf _).1 hy m; rwa [LinearMap.mem_ker, hψ] at this
    rw [LinearMap.mem_ker, hφ, sub_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, R.us]; simp only [smul_eq_mul]; ring))
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨g, fun y => ?_⟩
  have h := LinearMap.congr_fun hg y
  rw [hφ, sub_dotProduct, smul_dotProduct, LinearMap.sum_apply] at h
  simp only [LinearMap.smul_apply, hψ, smul_eq_mul] at h
  linarith

/-- finitely many bounds -/
theorem fin_bd {ι : Type} [Finite ι] (P : ι → ℝ → Prop) (h : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ e, 0 < e → e ≤ b → P i e) : ∃ b : ℝ, 0 < b ∧ ∀ e, 0 < e → e ≤ b → ∀ i, P i e := by
  choose b b0 hb using h
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun _ _ _ i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min b
    exact ⟨b i, b0 i, fun e e0 e1 j => hb j e e0 (e1.trans (hi j))⟩

/-- SMALL NUMBERS: all small ep and all small ka will do -/
theorem sml_ex (R : SRl X H s u) {δ : ℝ} (d0 : 0 < δ) : ∃ b : ℝ, 0 < b ∧ ∀ ep ka, 0 < ep → ep ≤ b → 0 < ka → ka ≤ b → Sml X H s u δ ep ka := by
  classical
  -- far from a corner
  obtain ⟨b1, b10, h1⟩ := fin_bd (fun (p : C × N) ep => ∀ (y : EV (D + 2)), (∀ m, 0 ≤ H (X.c p.1 m) ⬝ᵥ y) → cap X H s ep p.1 ⬝ᵥ y ≤ 0 → 0 < s ⬝ᵥ y → (∀ m, X.c p.1 m ≠ p.2) → 100 * (ep * (s ⬝ᵥ y)) < H p.2 ⬝ᵥ y) (by
    rintro ⟨v, n⟩
    by_cases k : ∃ m, X.c v m = n
    · obtain ⟨m, hm⟩ := k; exact ⟨1, one_pos, fun _ _ _ _ _ _ _ q => absurd hm (q m)⟩
    · push Not at k
      have p0 : 0 < H n ⬝ᵥ u v := lt_of_le_of_ne (R.un n v).1 fun q => by obtain ⟨m, hm⟩ := (R.un n v).2.1 q.symm; exact k m hm
      obtain ⟨g, hg⟩ := R.dec v (H n)
      let Γ := ∑ m, |g m|
      have G0 : 0 ≤ Γ := Finset.sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨H n ⬝ᵥ u v / (101 + 40 * Γ), by positivity, fun ep e0 e1 y hy hc s0 _ => ?_⟩
      show _ < H n ⬝ᵥ y
      rw [le_div_iff₀ (by positivity)] at e1
      rw [cap_dot] at hc
      have a1 : ∀ m, |g m * (H (X.c v m) ⬝ᵥ y)| ≤ |g m| * (40 * (ep * (s ⬝ᵥ y))) := fun m => by
        rw [abs_mul, abs_of_nonneg (hy m)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have := Finset.single_le_sum (f := fun m => H (X.c v m) ⬝ᵥ y) (fun m _ => hy m) (Finset.mem_univ m)
        have := this.trans (by linarith : ∑ m, H (X.c v m) ⬝ᵥ y ≤ 40 * (ep * (s ⬝ᵥ y)))
        exact this
      have a2 : |∑ m, g m * (H (X.c v m) ⬝ᵥ y)| ≤ Γ * (40 * (ep * (s ⬝ᵥ y))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ => a1 m
      have a3 := (abs_le.1 a2).1
      rw [hg y]
      have a4 := mul_le_mul_of_nonneg_right e1 s0.le
      have a5 := mul_pos e0 s0
      linarith)
  -- off an edge
  obtain ⟨b2, b20, h2⟩ := fin_bd (fun (p : C × Fin (D + 1) × N) ep => ∀ (y : EV (D + 2)), (∀ n, 0 ≤ H n ⬝ᵥ y) → (∀ m, X.c p.1 m ≠ p.2.2) → (∀ m, X.c (X.fl p.1 p.2.1) m ≠ p.2.2) → 100 * (ep * (s ⬝ᵥ y)) ≤ ∑ k, H (X.c p.1 (p.2.1.succAbove k)) ⬝ᵥ y + H p.2.2 ⬝ᵥ y) (by
    rintro ⟨v, i, n⟩
    by_cases k : (∃ m, X.c v m = n) ∨ ∃ m, X.c (X.fl v i) m = n
    · refine ⟨1, one_pos, fun _ _ _ _ _ q q' => ?_⟩
      rcases k with ⟨m, hm⟩ | ⟨m, hm⟩
      exacts [absurd hm (q m), absurd hm (q' m)]
    · push Not at k
      have pos : ∀ w, 0 < (∑ k, H (X.c v (i.succAbove k)) + H n) ⬝ᵥ u w := fun w => by
        rw [add_dotProduct, sum_dotProduct]
        have n1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (R.un (X.c v (i.succAbove k)) w).1
        have n2 := (R.un n w).1
        refine lt_of_le_of_ne (by linarith) fun q => ?_
        have q1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (R.un (X.c v (i.succAbove k)) w).1).1 (by linarith)
        obtain ⟨m, hm⟩ := (R.un n w).2.1 (by linarith)
        rcases X.f3 v w i fun j hj => by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
          obtain ⟨m, hm⟩ := (R.un _ w).2.1 (q1 j (Finset.mem_univ j))
          rw [← hm, X.lj hm] with e | e
        · exact k.1 m (e ▸ hm)
        · exact k.2 m (e ▸ hm)
      obtain ⟨w0, hw0⟩ := haveI : Nonempty C := ⟨v⟩; Finite.exists_min fun w => (∑ k, H (X.c v (i.succAbove k)) + H n) ⬝ᵥ u w
      refine ⟨(∑ k, H (X.c v (i.succAbove k)) + H n) ⬝ᵥ u w0 / 100, div_pos (pos w0) (by norm_num), fun ep e0 e1 y hy _ _ => ?_⟩
      have a := R.low _ hw0 hy
      rw [add_dotProduct _ _ y, sum_dotProduct] at a
      rw [le_div_iff₀ (by norm_num)] at e1
      have s0 : 0 ≤ s ⬝ᵥ y := by
        have := R.low s (b := 0) (fun v => by rw [R.us]; exact zero_le_one) hy; linarith
      have := mul_le_mul_of_nonneg_right e1 s0
      show 100 * (ep * (s ⬝ᵥ y)) ≤ _
      linarith)
  obtain ⟨b3, b30, h3⟩ := fin_bd (fun (p : C × Fin (D + 1)) ka => ∀ (y : EV (D + 2)), (∀ n, 0 ≤ H n ⬝ᵥ y) → ka * |tau X H u p.1 p.2 ⬝ᵥ y| ≤ δ * (s ⬝ᵥ y)) (by
    rintro ⟨v, i⟩
    let M := 1 + ∑ w, |tau X H u v i ⬝ᵥ u w|
    have M0 : 0 < M := by have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => abs_nonneg (tau X H u v i ⬝ᵥ u w); linarith
    refine ⟨δ / M, div_pos d0 M0, fun ka k0 k1 y hy => ?_⟩
    have b : ∀ w, |tau X H u v i ⬝ᵥ u w| ≤ M := fun w => by
      have := Finset.single_le_sum (f := fun w => |tau X H u v i ⬝ᵥ u w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w); linarith
    have a1 := R.low (tau X H u v i) (b := -M) (fun w => (abs_le.1 (b w)).1) hy
    have a2 := R.low (-tau X H u v i) (b := -M) (fun w => by rw [neg_dotProduct]; linarith [(abs_le.1 (b w)).2]) hy
    rw [neg_dotProduct] at a2
    have a3 : |tau X H u v i ⬝ᵥ y| ≤ M * (s ⬝ᵥ y) := abs_le.2 ⟨by linarith, by linarith⟩
    rw [le_div_iff₀ M0] at k1
    have s0 : 0 ≤ s ⬝ᵥ y := by
      have := R.low s (b := 0) (fun v => by rw [R.us]; exact zero_le_one) hy; linarith
    calc ka * |tau X H u v i ⬝ᵥ y| ≤ ka * (M * (s ⬝ᵥ y)) := mul_le_mul_of_nonneg_left a3 k0.le
      _ = ka * M * (s ⬝ᵥ y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 s0)
  refine ⟨min b1 (min b2 b3), lt_min b10 (lt_min b20 b30), fun ep ka e0 e1 k0 k1 => ⟨e0, k0, fun v y y0 hy hc => ?_, fun v i y hy n q q' => h2 ep e0 (e1.trans ((min_le_right _ _).trans (min_le_left _ _))) (v, i, n) y hy q q', fun v i y hy => h3 ka k0 (k1.trans ((min_le_right _ _).trans (min_le_right _ _))) (v, i) y hy⟩⟩
  have s0 : 0 < s ⬝ᵥ y := by
    by_contra q
    push Not at q
    have hc' := hc
    rw [cap_dot] at hc'
    have n1 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) => hy m
    have q2 : ep * (s ⬝ᵥ y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos e0.le q
    have z1 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hy m).1 (by linarith)
    obtain ⟨t, rfl⟩ := R.uk v y fun m => z1 m (Finset.mem_univ m)
    have q3 : ep * (s ⬝ᵥ (t • u v)) = 0 := by linarith
    rw [dotProduct_smul, R.us, smul_eq_mul, mul_one] at q3
    exact y0 (by rw [(mul_eq_zero.1 q3).resolve_left e0.ne', zero_smul])
  exact ⟨s0, fun n hn => h1 ep e0 (e1.trans (min_le_left _ _)) (v, n) y hy hc s0 hn⟩

end

end PT4.Syd

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StepPoly
public import Library.KeptPolygonExact.FacetFix

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the facets of a large host and the count (L5) in Section 4.1. Written from the Lean proof.

A host is described by the polytope Q of the points at which all its vertices, seen as affine functions, are >= 0. The facets of the host belong to the vertices of Q.
fn_comb. The sides, cube forms and caps are affine functions.
zer_inj. The functions that are 0 at the point of a cell (x, z) and a level J determine x, z and J: exactly two neighbouring sides of each polygon are 0 there, and one of the two cube forms for each i.
pt_ex. If the triple is valid, its point is in Q. It is an extreme point of the product of the two polygons and the cube, and Q is contained in this product, so it is an extreme point of Q.
ex_prod. Let q be a vertex of Q at which no cap that depends on the level is 0. These caps are positive near q. So q is a vertex of the product of Q' and the cube: its first part is a vertex of Q', and its last coordinates are 0 or 1.
side_a and side_b. The vertices of Q on a side a_i are of two kinds. At most b of them are on a cap that depends on the level. The others are vertices of Q' with one of 2^r levels. The vertices of Q' on the side a_i are cells in one of two columns, points inside the edges of these two columns, or points inside the edges along the side, at most one for each edge. So there are at most 5 n_B of them.

=== STATEMENTS
* pt_ex : A valid triple of a column, a row and a level is a vertex of Q.
* zer_inj : Two triples of a column, a row and a level whose points have the same set of zero functions are equal.
* ex_prod : A vertex of Q at which no cap that depends on the level is 0 is a pair of a vertex of Q' and a vertex of the cube.
* side_a : Under the list of facts with the bound b, a side of the first polygon is 0 at no more than b + 5 n_B 2^r vertices of Q.
* side_b : Under the list of facts with the bound b, a side of the second polygon is 0 at no more than b + 5 n_A 2^r vertices of Q.
-/

/-! # Nameless spaces: step exact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (IsFacet)

open scoped Classical

/-! ### 1. The large host -/
/-- the plane pair `ℝ² × ℝ²` and `ℝ² × ℝ² × ℝ^r` -/
abbrev Pl : Type := (ℝ × ℝ) × (ℝ × ℝ)

abbrev Pt (r : ℕ) : Type := Pl × (Fin r → ℝ)

/-- the data of a large host (Section "The large hosts"): `N = N_* = N₁ = M₁`; the columns `xs`, in their order: the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5`; the rows `0..N+100`; -/
structure Host (r : ℕ) where
  N : ℕ
  f : ℕ
  f1 : 1 ≤ f
  xs : Fin (N + 101 + f) → ℝ
  mono : StrictMono xs
  int : ∀ k : ℕ, k ≤ N + 100 → ∃ i, xs i = k
  non : ∀ i, (∃ k : ℕ, k ≤ N + 100 ∧ xs i = k) ∨ xs i < N - 5
  Kn : Type
  [fKn : Fintype Kn]
  Ku : Type
  [fKu : Fintype Ku]
  capn : Kn → Pl →ᵃ[ℝ] ℝ
  capu : Ku → Pt r →ᵃ[ℝ] ℝ

variable {r : ℕ}

namespace Host

variable (H : Host r)

instance : Fintype H.Kn := H.fKn

instance : Fintype H.Ku := H.fKu

/-- the numbers of the columns and of the rows -/
abbrev nA : ℕ := H.N + 101 + H.f

abbrev nB : ℕ := H.N + 101

/-- the rows -/
def zs (j : Fin H.nB) : ℝ := (j.val : ℝ)

/-- the names of the vertices of the host: the sides of `A`, the sides of `B`, the cube forms `s_i` (`true`) and `1 - s_i` (`false`), the caps -/
inductive U
  | a (i : Fin H.nA)
  | b (j : Fin H.nB)
  | c (i : Fin r) (t : Bool)
  | k (k : H.Kn)
  | u (k : H.Ku)

/-- the vertices of the host as functions on `ℝ² × ℝ² × ℝ^r` -/
noncomputable def fn : H.U → Pt r → ℝ
  | .a i, q => sd H.xs i q.1.1
  | .b j, q => sd H.zs j q.1.2
  | .c i true, q => q.2 i
  | .c i false, q => 1 - q.2 i
  | .k k, q => H.capn k q.1
  | .u k, q => H.capu k q

/-- the polytope `Q = {q ∈ A × B × [0,1]^r : all caps are ≥ 0 at q}` -/
def Q : Set (Pt r) := {q | ∀ u, 0 ≤ H.fn u q}

/-- the vertices of `Q` -/
def Ex : Set (Pt r) := Set.extremePoints ℝ H.Q

/-- the polytope `{p ∈ A × B : all frame caps and arithmetic caps are ≥ 0}` and its vertices -/
def Q' : Set Pl := {p | (∀ i, 0 ≤ sd H.xs i p.1) ∧ (∀ j, 0 ≤ sd H.zs j p.2) ∧ ∀ k, 0 ≤ H.capn k p}

def Ex' : Set Pl := Set.extremePoints ℝ H.Q'

/-- the facet of the host that belongs to the vertex `q` of `Q`: the vertices of the host that are 0 at `q` -/
def zer (q : Pt r) : Set H.U := {u | H.fn u q = 0}

/-- the cell `(x, z)` as a point, and the point of the cell at the level `J` -/
def cell (x : Fin H.nA) (z : Fin H.nB) : Pl := (vt H.xs x, vt H.zs z)

noncomputable def pt (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)) : Pt r := (H.cell x z, fun i => if i ∈ J then 1 else 0)

/-- `((x, z), J)` is valid -/
def valid (x : Fin H.nA) (z : Fin H.nB) (J : Finset (Fin r)) : Prop := H.pt x z J ∈ H.Q

/-- the cell is empty -/
def emp (x : Fin H.nA) (z : Fin H.nB) : Prop := ∀ J, ¬ H.valid x z J

/-- `p` is inside the edge (side `i` of `A`) × (row `z`), or (column `x`) × (side `j` of `B`) -/
def EA (i : Fin H.nA) (z : Fin H.nB) (p : Pl) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = ((1 - t) • vt H.xs i + t • vt H.xs (i + 1), vt H.zs z)

def EB (x : Fin H.nA) (j : Fin H.nB) (p : Pl) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (vt H.xs x, (1 - t) • vt H.zs j + t • vt H.zs (j + 1))

/-- the vertex is a side, a cube form -/
def sideU : H.U → Prop
  | .a _ => True
  | .b _ => True
  | _ => False

def cubeU : H.U → Prop
  | .c _ _ => True
  | _ => False

/-- THE FACTS of Lemma `lem:facts` that the five steps use, with `b` as the bound of all "bounded numbers", and `N_*` large compared with `b` and `2^r` -/
structure Facts (b : ℕ) : Prop where
  fb : H.f ≤ b
  /-- (b) -/
  row : ∀ z, H.N ≤ 4 * ((Finset.univ.filter fun x => ∀ J, H.valid x z J).card + b)
  col : ∀ x, H.N ≤ 4 * ((Finset.univ.filter fun z => ∀ J, H.valid x z J).card + b)
  /-- (c) -/
  c1A : ∀ x, x = 0 ∨ x + 1 = 0 → ∀ z, ¬ H.emp x z
  c1B : ∀ z, z = 0 ∨ z + 1 = 0 → ∀ x, ¬ H.emp x z
  c2A : ∀ x, x ≠ 0 → x + 1 ≠ 0 → ∃ z, H.emp x z
  c2B : ∀ z, z ≠ 0 → z + 1 ≠ 0 → ∃ x, H.emp x z
  c3A : ∀ x, H.xs x = H.N + 1 → H.N ≤ 2 * ((Finset.univ.filter fun z => H.emp x z).card + b)
  c3B : ∀ z, H.zs z = H.N + 1 → H.N ≤ 2 * ((Finset.univ.filter fun x => H.emp x z).card + b)
  c4A : ∀ x, H.xs x ≤ 100 → (Finset.univ.filter fun z => H.emp x z).card ≤ b
  c4B : ∀ z, H.zs z ≤ 100 → (Finset.univ.filter fun x => H.emp x z).card ≤ b
  /-- (d) -/
  d1 : ∀ k, {F | ∃ q ∈ H.Ex, F = H.zer q ∧ H.fn (.k k) q = 0}.ncard ≤ b
  d2 : {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0}.Finite ∧ {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0}.ncard ≤ b
  d3 : ∀ p ∈ H.Ex', (∃ x z, p = H.cell x z) ∨ (∃ i z, H.EA i z p) ∨ ∃ x j, H.EB x j p
  d3A : ∀ i z, ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EA i z p → H.EA i z p' → p = p'
  d3B : ∀ x j, ∀ p ∈ H.Ex', ∀ p' ∈ H.Ex', H.EB x j p → H.EB x j p' → p = p'
  /-- (e) -/
  e : ∀ i, ∃ x z, ∀ J, H.valid x z J ↔ i ∈ J
  /-- (f) -/
  f : ∀ x z, H.xs x = 0 → 0 < H.zs z → H.zs z < H.N → ∀ J, (∀ k, 0 < H.capn k (H.cell x z)) ∧ ∀ k, 0 < H.capu k (H.pt x z J)
  /-- `N_*` is large -/
  big : 2 ^ (r + 8) * (b + 1) ≤ H.N

variable {H}

theorem zs_mono : StrictMono H.zs := fun i j h => by
  show (i.val : ℝ) < j.val; exact_mod_cast h

theorem hA : 3 ≤ H.nA := by show 3 ≤ H.N + 101 + H.f; omega

theorem hB : 3 ≤ H.nB := by show 3 ≤ H.N + 101; omega

theorem fn_comb (u : H.U) {a b : ℝ} (h : a + b = 1) (p q : Pt r) : H.fn u (a • p + b • q) = a * H.fn u p + b * H.fn u q := by
  rcases u with i | j | ⟨i, _ | _⟩ | k | k
  · exact sd_comb i h _ _
  · exact sd_comb j h _ _
  · show 1 - (a * p.2 i + b * q.2 i) = a * (1 - p.2 i) + b * (1 - q.2 i); linear_combination -h
  · rfl
  · show H.capn k (a • p.1 + b • q.1) = _
    rw [Convex.combo_affine_apply h]; rfl
  · show H.capu k (a • p + b • q) = _
    rw [Convex.combo_affine_apply h]; rfl

theorem a_pt {i x z J} : (.a i : H.U) ∈ H.zer (H.pt x z J) ↔ x = i ∨ x = i + 1 := sd_vt_zero H.mono hA i x

theorem b_pt {j x z J} : (.b j : H.U) ∈ H.zer (H.pt x z J) ↔ z = j ∨ z = j + 1 := sd_vt_zero zs_mono hB j z

theorem ct_pt {i x z J} : (.c i true : H.U) ∈ H.zer (H.pt x z J) ↔ i ∉ J := by
  show (if i ∈ J then (1 : ℝ) else 0) = 0 ↔ _
  split_ifs with h <;> simp [h]

theorem cf_pt {i x z J} : (.c i false : H.U) ∈ H.zer (H.pt x z J) ↔ i ∈ J := by
  show 1 - (if i ∈ J then (1 : ℝ) else 0) = 0 ↔ _
  split_ifs with h <;> simp [h]

theorem sub_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n} (h1 : i = j ∨ i = j + 1) (h2 : i = j - 1 ∨ i = j - 1 + 1) : i = j := by
  rcases h2 with h2 | h2
  · rcases h1 with h1 | h1
    · exact h1
    · exfalso; rw [h2] at h1
      exact two_ne hn (by have := congrArg (fun u => 1 - j + u) h1; rw [show 1 - j + (j - 1) = 0 by abel, show 1 - j + (j + 1) = 1 + 1 by abel] at this; exact this.symm)
  · rw [h2]; abel

theorem zer_inj {x x' z z' J J'} (h : H.zer (H.pt x z J) = H.zer (H.pt x' z' J')) : x = x' ∧ z = z' ∧ J = J' := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (.a x : H.U) ∈ H.zer (H.pt x' z' J') := h ▸ a_pt.2 (Or.inl rfl)
    have h2 : (.a (x - 1) : H.U) ∈ H.zer (H.pt x' z' J') := h ▸ a_pt.2 (Or.inr (by abel))
    exact (sub_ne hA (a_pt.1 h1) (a_pt.1 h2)).symm
  · have h1 : (.b z : H.U) ∈ H.zer (H.pt x' z' J') := h ▸ b_pt.2 (Or.inl rfl)
    have h2 : (.b (z - 1) : H.U) ∈ H.zer (H.pt x' z' J') := h ▸ b_pt.2 (Or.inr (by abel))
    exact (sub_ne hB (b_pt.1 h1) (b_pt.1 h2)).symm
  · ext i
    rw [← cf_pt (H := H) (x := x) (z := z), h, cf_pt]

/-- a valid pair is a vertex of `Q` -/
theorem pt_ex {x z J} (h : H.valid x z J) : H.pt x z J ∈ H.Ex := by
  refine mem_extremePoints_iff_left.2 ⟨h, fun p hp q hq hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  have zz : ∀ u, H.fn u (H.pt x z J) = 0 → H.fn u p = 0 := fun u hu => by
    rw [← e, fn_comb u ab] at hu
    nlinarith [mul_nonneg a0.le (hp u), mul_nonneg b0.le (hq u), hp u]
  have e1 : p.1.1 = vt H.xs x := vt_ext H.mono hA (fun i => hp (.a i)) (fun i => hq (.a i)) a0 b0 ab (congrArg (fun q => q.1.1) e)
  have e2 : p.1.2 = vt H.zs z := vt_ext zs_mono hB (fun i => hp (.b i)) (fun i => hq (.b i)) a0 b0 ab (congrArg (fun q => q.1.2) e)
  refine Prod.ext (Prod.ext e1 e2) (funext fun i => ?_)
  show p.2 i = if i ∈ J then 1 else 0
  split_ifs with hi
  · have := zz (.c i false) (cf_pt.2 hi); exact (sub_eq_zero.1 this).symm
  · exact zz (.c i true) (ct_pt.2 hi)

theorem ex_local {q : Pt r} (hq : q ∈ H.Ex) (hu : ∀ k, H.capu k q ≠ 0) {q1 q2 : Pt r} (h1 : ∀ u, (∀ k, u ≠ .u k) → 0 ≤ H.fn u q1 ∧ 0 ≤ H.fn u q2) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b = 1)
    (e : a • q1 + b • q2 = q) : q1 = q := by
  obtain ⟨qQ, ext⟩ := mem_extremePoints_iff_left.1 hq
  have pos : ∀ k, 0 < H.capu k q := fun k => lt_of_le_of_ne (qQ (.u k)) (hu k).symm
  have near : ∀ p : Pt r, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ k, 0 < (1 - ε) * H.capu k q + ε * H.capu k p := fun p => by
    refine Filter.eventually_all.2 fun k => ?_
    refine Filter.Tendsto.eventually_const_lt (u := 0) (v := (1 - 0) * H.capu k q + 0 * H.capu k p) (by simpa using pos k) ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  have small : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  obtain ⟨ε, ⟨⟨n1, n2⟩, e1⟩, e0⟩ := (((near q1).and (near q2)).and small).and self_mem_nhdsWithin |>.exists
  have e0 : 0 < ε := e0
  have inQ : ∀ p : Pt r, (∀ u, (∀ k, u ≠ .u k) → 0 ≤ H.fn u p) → (∀ k, 0 < (1 - ε) * H.capu k q + ε * H.capu k p) → (1 - ε) • q + ε • p ∈ H.Q := fun p hp hk u => by
    rw [fn_comb u (by ring)]
    by_cases h : ∃ k, u = .u k
    · obtain ⟨k, rfl⟩ := h; exact (hk k).le
    · push Not at h
      exact add_nonneg (mul_nonneg (by linarith) (qQ u)) (mul_nonneg e0.le (hp u h))
  have key := ext _ (inQ q1 (fun u h => (h1 u h).1) n1) _ (inQ q2 (fun u h => (h1 u h).2) n2) ⟨a, b, a0, b0, ab, by
    obtain rfl : b = 1 - a := by linarith
    rw [← e]; module⟩
  have : ε • (q1 - q) = 0 := by
    have k : ε • (q1 - q) = ((1 - ε) • q + ε • q1) - q := by module
    rw [k, key, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left e0.ne')

theorem ex_prod {q : Pt r} (hq : q ∈ H.Ex) (hu : ∀ k, H.capu k q ≠ 0) : q.1 ∈ H.Ex' ∧ ∃ J : Finset (Fin r), q.2 = fun i => if i ∈ J then 1 else 0 := by
  have qQ := (mem_extremePoints_iff_left.1 hq).1
  constructor
  · refine mem_extremePoints_iff_left.2 ⟨⟨fun i => qQ (.a i), fun i => qQ (.b i), fun k => qQ (.k k)⟩, fun p hp p' hp' hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    have m : ∀ p ∈ H.Q', ∀ u, (∀ k, u ≠ .u k) → 0 ≤ H.fn u ((p, q.2) : Pt r) := fun p hp u h => by
      rcases u with i | j | ⟨i, _ | _⟩ | k | k
      exacts [hp.1 i, hp.2.1 j, qQ (.c i false), qQ (.c i true), hp.2.2 k, absurd rfl (h k)]
    refine congrArg Prod.fst (ex_local hq hu (q1 := (p, q.2)) (q2 := (p', q.2)) (fun u h => ⟨m p hp u h, m p' hp' u h⟩) a0 b0 ab ?_)
    refine Prod.ext e ?_
    show a • q.2 + b • q.2 = q.2
    rw [← add_smul, ab, one_smul]
  · refine ⟨Finset.univ.filter fun i => q.2 i = 1, funext fun i => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · by_contra h0
      have t0 : 0 < q.2 i := lt_of_le_of_ne (qQ (.c i true)) (Ne.symm h0)
      have t1 : q.2 i < 1 := lt_of_le_of_ne (sub_nonneg.1 (qQ (.c i false))) h
      have m : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ u, (∀ k, u ≠ .u k) → 0 ≤ H.fn u ((q.1, Function.update q.2 i t) : Pt r) := fun t t0' t1' u h => by
        rcases u with i' | j | ⟨i', _ | _⟩ | k | k
        · exact qQ (.a i')
        · exact qQ (.b j)
        · show 0 ≤ 1 - Function.update q.2 i t i'
          rcases eq_or_ne i' i with rfl | ne
          · rw [Function.update_self]; linarith
          · rw [Function.update_of_ne ne]; exact qQ (.c i' false)
        · show 0 ≤ Function.update q.2 i t i'
          rcases eq_or_ne i' i with rfl | ne
          · rw [Function.update_self]; exact t0'
          · rw [Function.update_of_ne ne]; exact qQ (.c i' true)
        · exact qQ (.k k)
        · exact absurd rfl (h k)
      have := ex_local hq hu (q1 := (q.1, Function.update q.2 i 1)) (q2 := (q.1, Function.update q.2 i 0)) (fun u h => ⟨m 1 zero_le_one le_rfl u h, m 0 le_rfl zero_le_one u h⟩) t0 (sub_pos.2 t1) (by ring) (by
        refine Prod.ext ?_ (funext fun j => ?_)
        · show q.2 i • q.1 + (1 - q.2 i) • q.1 = q.1
          rw [← add_smul, add_sub_cancel, one_smul]
        · show q.2 i * Function.update q.2 i 1 j + (1 - q.2 i) * Function.update q.2 i 0 j = q.2 j
          rcases eq_or_ne j i with rfl | ne
          · rw [Function.update_self, Function.update_self]; ring
          · rw [Function.update_of_ne ne, Function.update_of_ne ne]; ring)
      have := congrFun (congrArg Prod.snd this) i
      simp only [Function.update_self] at this
      linarith

/-! ### 3. Counting -/
theorem le_ncard {β γ : Type} [Finite γ] (T : Finset β) (S : Set γ) (φ : β → γ) (hm : ∀ b ∈ T, φ b ∈ S) (hi : ∀ b ∈ T, ∀ c ∈ T, φ b = φ c → b = c) : T.card ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card S S.toFinite]
  exact Finset.card_le_card_of_injOn φ (fun b hb => by simpa using hm b hb) fun b hb c hc h => hi b hb c hc h

theorem ncard_le {β γ : Type} [Fintype γ] (S : Set β) (R : β → γ → Prop) (ex : ∀ s ∈ S, ∃ c, R s c) (un : ∀ s ∈ S, ∀ t ∈ S, ∀ c, R s c → R t c → s = t) : S.Finite ∧ S.ncard ≤ Fintype.card γ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · simp
  haveI : Nonempty γ := ⟨(ex s0 hs0).choose⟩
  choose! g hg using ex
  have inj : Set.InjOn g S := fun s hs t ht h => un s hs t ht _ (hg s hs) (h ▸ hg t ht)
  have fin : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) inj
  refine ⟨fin, ?_⟩
  rw [← inj.ncard_image, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

theorem side_a {b : ℕ} (F : H.Facts b) (i : Fin H.nA) : {q | q ∈ H.Ex ∧ H.fn (.a i) q = 0}.Finite ∧ {q | q ∈ H.Ex ∧ H.fn (.a i) q = 0}.ncard ≤ b + 2 ^ r * (5 * H.nB) := by
  have key := ncard_le (γ := ((Bool × Fin H.nB) ⊕ Fin H.nB ⊕ (Bool × Fin H.nB)) × Finset (Fin r)) {q | q ∈ H.Ex ∧ H.fn (.a i) q = 0 ∧ ∀ k, H.capu k q ≠ 0}
    (fun q c => q.2 = (fun i => if i ∈ c.2 then (1 : ℝ) else 0) ∧ match c.1 with
      | .inl (t, z) => q.1 = H.cell (if t then i else i + 1) z
      | .inr (.inl z) => H.EA i z q.1
      | .inr (.inr (t, j)) => H.EB (if t then i else i + 1) j q.1) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hq
      obtain ⟨m, J, hJ⟩ := ex_prod h1 h3
      have h2 : sd H.xs i q.1.1 = 0 := h2
      rcases F.d3 _ m with ⟨x, z, e⟩ | ⟨i', z, t, t0, t1, e⟩ | ⟨x, j, t, t0, t1, e⟩
      · rw [e] at h2
        rcases (sd_vt_zero H.mono hA _ _).1 h2 with rfl | rfl
        · exact ⟨(.inl (true, z), J), hJ, e⟩
        · exact ⟨(.inl (false, z), J), hJ, e⟩
      · rw [e] at h2
        obtain rfl := inside H.mono hA t0 t1 h2
        exact ⟨(.inr (.inl z), J), hJ, t, t0, t1, e⟩
      · rw [e] at h2
        rcases (sd_vt_zero H.mono hA _ _).1 h2 with rfl | rfl
        · exact ⟨(.inr (.inr (true, j)), J), hJ, t, t0, t1, e⟩
        · exact ⟨(.inr (.inr (false, j)), J), hJ, t, t0, t1, e⟩) (fun q hq q' hq' c hc hc' => by
      have m := (ex_prod hq.1 hq.2.2).1
      have m' := (ex_prod hq'.1 hq'.2.2).1
      obtain ⟨c, J⟩ := c
      refine Prod.ext ?_ (hc.1.trans hc'.1.symm)
      rcases c with ⟨t, z⟩ | z | ⟨t, j⟩
      · exact hc.2.trans hc'.2.symm
      · exact F.d3A _ _ _ m _ m' hc.2 hc'.2
      · exact F.d3B _ _ _ m _ m' hc.2 hc'.2)
  have sub : {q | q ∈ H.Ex ∧ H.fn (.a i) q = 0} ⊆ {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0} ∪ {q | q ∈ H.Ex ∧ H.fn (.a i) q = 0 ∧ ∀ k, H.capu k q ≠ 0} := fun q hq => by
    by_cases h : ∃ k, H.capu k q = 0
    · exact Or.inl ⟨hq.1, h⟩
    · push Not at h; exact Or.inr ⟨hq.1, hq.2, h⟩
  have fin := F.d2.1.union key.1
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ((Set.ncard_union_le _ _).trans (add_le_add F.d2.2 (key.2.trans (le_of_eq ?_))))⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset]
  ring

theorem side_b {b : ℕ} (F : H.Facts b) (i : Fin H.nB) : {q | q ∈ H.Ex ∧ H.fn (.b i) q = 0}.Finite ∧ {q | q ∈ H.Ex ∧ H.fn (.b i) q = 0}.ncard ≤ b + 2 ^ r * (5 * H.nA) := by
  have key := ncard_le (γ := ((Bool × Fin H.nA) ⊕ Fin H.nA ⊕ (Bool × Fin H.nA)) × Finset (Fin r)) {q | q ∈ H.Ex ∧ H.fn (.b i) q = 0 ∧ ∀ k, H.capu k q ≠ 0}
    (fun q c => q.2 = (fun i => if i ∈ c.2 then (1 : ℝ) else 0) ∧ match c.1 with
      | .inl (t, x) => q.1 = H.cell x (if t then i else i + 1)
      | .inr (.inl x) => H.EB x i q.1
      | .inr (.inr (t, j)) => H.EA j (if t then i else i + 1) q.1) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hq
      obtain ⟨m, J, hJ⟩ := ex_prod h1 h3
      have h2 : sd H.zs i q.1.2 = 0 := h2
      rcases F.d3 _ m with ⟨x, z, e⟩ | ⟨i', z, t, t0, t1, e⟩ | ⟨x, j, t, t0, t1, e⟩
      · rw [e] at h2
        rcases (sd_vt_zero zs_mono hB _ _).1 h2 with rfl | rfl
        · exact ⟨(.inl (true, x), J), hJ, e⟩
        · exact ⟨(.inl (false, x), J), hJ, e⟩
      · rw [e] at h2
        rcases (sd_vt_zero zs_mono hB _ _).1 h2 with rfl | rfl
        · exact ⟨(.inr (.inr (true, i')), J), hJ, t, t0, t1, e⟩
        · exact ⟨(.inr (.inr (false, i')), J), hJ, t, t0, t1, e⟩
      · rw [e] at h2
        obtain rfl := inside zs_mono hB t0 t1 h2
        exact ⟨(.inr (.inl x), J), hJ, t, t0, t1, e⟩) (fun q hq q' hq' c hc hc' => by
      have m := (ex_prod hq.1 hq.2.2).1
      have m' := (ex_prod hq'.1 hq'.2.2).1
      obtain ⟨c, J⟩ := c
      refine Prod.ext ?_ (hc.1.trans hc'.1.symm)
      rcases c with ⟨t, z⟩ | z | ⟨t, j⟩
      · exact hc.2.trans hc'.2.symm
      · exact F.d3B _ _ _ m _ m' hc.2 hc'.2
      · exact F.d3A _ _ _ m _ m' hc.2 hc'.2)
  have sub : {q | q ∈ H.Ex ∧ H.fn (.b i) q = 0} ⊆ {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0} ∪ {q | q ∈ H.Ex ∧ H.fn (.b i) q = 0 ∧ ∀ k, H.capu k q ≠ 0} := fun q hq => by
    by_cases h : ∃ k, H.capu k q = 0
    · exact Or.inl ⟨hq.1, h⟩
    · push Not at h; exact Or.inr ⟨hq.1, hq.2, h⟩
  have fin := F.d2.1.union key.1
  refine ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans ((Set.ncard_union_le _ _).trans (add_le_add F.d2.2 (key.2.trans (le_of_eq ?_))))⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset]
  ring

end Host

end PL.N2.Ex

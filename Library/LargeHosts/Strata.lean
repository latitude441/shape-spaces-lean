/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactA
public import Library.NamelessSpaces.FactB
public import Library.NamelessSpaces.FiveSteps
public import Library.NamelessSpaces.StepExact
public import Library.NamelessSpaces.StepPoly
public import Library.NamelessSpaces.LargeHost
public import Library.NamelessSpaces.HostFacts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`strat_of`. The facets of the host are the vertices q of the polytope Q. The facet of q is the set of the vertices u of the host with u(q) = 0. Sides of A and B, forms s_i, 1 - s_i and caps are functions on A × B × [0,1]^r.
Corner facets. If the facet of q contains the two sides of A at the column x, the two sides of B at the row z and one of s_i, 1 - s_i for each i, then q is the corner of A × B × [0,1]^r at (x, z, J). So there is at most one such facet, and there is one exactly if no cap is negative at this corner.
(S1) is the clause on the facets of -h and the p_i. (S2) At a point of a convex polygon no side, one side or the two sides at a vertex are 0, and s_i and 1 - s_i are not both 0.
(S3), (S4), (S6), (S7) are the counts of the hole cells of the caps: in a row the caps of the types 1, 2, 3 and 7 have holes in a bounded number of columns; those of the types 4, 5, 6 have holes in the rows M₁, …, M₁ + 34 only, in one residue class modulo 2, 3 or 4 of the columns; the same with rows and columns exchanged. A linking cap for i gives a cell with corner facets exactly at the levels that contain i. In the first column no cap is ≤ 0 at the rows 0 < z < N.
(S5) The facets on a vertex u are different vertices q of Q with u(q) = 0. Such a q is a corner, or a point on an edge of A × B at which a cap is 0 that is negative at one end of the edge, or one of a bounded number of points of the window. A side has at most 5 · 2^r · n_A such points and a bounded number of others, so for large N at most 2^(r+3) N. Each cap is ≤ 0 at a bounded number of cells, so it is on a bounded number of facets.

Notes on the statements. No cited theorem. There are N + 101 + f columns and N + 101 rows, numbered from 0. The bound b does not depend on N. The hypotheses P1, P2 and inj of `strat_of` say that the facets are the vertices of Q; x0, x99, xN say which columns have the numbers 0, 99 and N + 1 + f.

=== STATEMENTS
* Strat : the incidence bounds (S1) to (S7) for a table of vertices and facets.
* strat_of : a large host of the construction has the incidence bounds.
* the lemmas on columns : the columns with given numbers, and the number of the cells of the window.
-/

/-! # Hosts of every large size: the incidence bounds -/

open scoped Classical

set_option linter.unusedSectionVars false

namespace PL.HostP
open PL.N2.Ex

/-- the names of the vertices of a host: `a i`, `i < nA`, the sides of the polygon A in their cyclic order; `b j`, `j < nB`, the sides of B; `c i true`, `c i false`, `i < r`, the two cube forms number i; `k`, the caps -/
inductive Nm (nA nB r : ℕ) (K : Type)
  | a (i : Fin nA)
  | b (j : Fin nB)
  | c (i : Fin r) (t : Bool)
  | k (k : K)

section
variable {N f r : ℕ} {K Φ : Type} (Z : Φ → Nm (N + 101 + f) (N + 101) r K → Prop)

/-- the facet φ is THE CORNER FACET at the column x, the row z and the level J: of the sides it contains exactly the two sides of A at x (the numbers x - 1 and x in the cyclic order) and the two sides of B at z, and of the cube forms `c i false` for i ∈ J and `c i true` for i ∉ J -/
def Corner (φ : Φ) (x : Fin (N + 101 + f)) (z : Fin (N + 101)) (J : Finset (Fin r)) : Prop :=
  (∀ i, Z φ (.a i) ↔ x = i ∨ x = i + 1) ∧ (∀ j, Z φ (.b j) ↔ z = j ∨ z = j + 1) ∧ (∀ i, Z φ (.c i true) ↔ i ∉ J) ∧ ∀ i, Z φ (.c i false) ↔ i ∈ J

/-- there is a corner facet at (x, z, J) -/
def Val (x : Fin (N + 101 + f)) (z : Fin (N + 101)) (J : Finset (Fin r)) : Prop := ∃ φ, Corner Z φ x z J
/-- the cell (x, z) has corner facets at all levels -/
def Full (x : Fin (N + 101 + f)) (z : Fin (N + 101)) : Prop := ∀ J : Finset (Fin r), Val Z x z J
/-- the cell (x, z) has a corner facet at no level -/
def Emp (x : Fin (N + 101 + f)) (z : Fin (N + 101)) : Prop := ∀ J : Finset (Fin r), ¬ Val Z x z J

/-- THE INCIDENCE BOUNDS. `Z φ u`: the vertex u lies on the facet φ; `own`: the facets given by -h and by the p_i; b: the bound that does not depend on N = N_*. There are N + 101 + f columns 0, 1, ... and N + 101 rows 0, 1, ... -/
structure Strat (own : Φ → Prop) (b : ℕ) : Prop where
  /-- (S1) on the facets -h = 0 and p_i = 0 there are only caps -/
  own : ∀ φ, own φ → ∀ u, Z φ u → ∃ k, u = .k k
  /-- (S2) a facet contains no side of A, or one, or exactly the two sides at one column -/
  sideA : ∀ φ, (∀ i, ¬ Z φ (.a i)) ∨ (∃ i0, ∀ i, Z φ (.a i) ↔ i = i0) ∨ ∃ x, ∀ i, Z φ (.a i) ↔ x = i ∨ x = i + 1
  sideB : ∀ φ, (∀ j, ¬ Z φ (.b j)) ∨ (∃ j0, ∀ j, Z φ (.b j) ↔ j = j0) ∨ ∃ z, ∀ j, Z φ (.b j) ↔ z = j ∨ z = j + 1
  /-- (S2) and at most one of the two cube forms number i -/
  cube : ∀ φ i, ¬ (Z φ (.c i true) ∧ Z φ (.c i false))
  /-- (S2) at each (x, z, J) there is at most one corner facet -/
  uniq : ∀ φ φ' x z J, Corner Z φ x z J → Corner Z φ' x z J → φ = φ'
  /-- (S3) in each row and in each column at least N/4 - b cells have corner facets at all levels -/
  row : ∀ z, N ≤ 4 * ({x | Full Z x z}.ncard + b)
  col : ∀ x, N ≤ 4 * ({z | Full Z x z}.ncard + b)
  /-- (S3) at most b cells are neither of this kind nor empty -/
  mixed : {c : Fin (N + 101 + f) × Fin (N + 101) | ¬ Full Z c.1 c.2 ∧ ¬ Emp Z c.1 c.2}.ncard ≤ b
  /-- (S4) the first and the last column and row have no empty cell, all others have one -/
  endA : ∀ x, (∃ z, Emp Z x z) ↔ x ≠ 0 ∧ x + 1 ≠ 0
  endB : ∀ z, (∃ x, Emp Z x z) ↔ z ≠ 0 ∧ z + 1 ≠ 0
  /-- (S4) the column 99 and the row 99 have at most b empty cells, the 100th column and row from the end at least N/2 - b -/
  lowA : ∀ x : Fin (N + 101 + f), x.val = 99 → {z | Emp Z x z}.ncard ≤ b
  lowB : ∀ z : Fin (N + 101), z.val = 99 → {x | Emp Z x z}.ncard ≤ b
  highA : ∀ x : Fin (N + 101 + f), x.val = N + 1 + f → N ≤ 2 * ({z | Emp Z x z}.ncard + b)
  highB : ∀ z : Fin (N + 101), z.val = N + 1 → N ≤ 2 * ({x | Emp Z x z}.ncard + b)
  /-- (S5) the numbers of the facets that contain a vertex: a cap, a side, a cube form -/
  cap : ∀ k, {φ | Z φ (.k k)}.ncard ≤ b
  sideA_le : ∀ i, {φ | Z φ (.a i)}.ncard ≤ 2 ^ (r + 3) * N
  sideB_le : ∀ j, {φ | Z φ (.b j)}.ncard ≤ 2 ^ (r + 3) * N
  sideA_ge : ∀ i, N ≤ 4 * ({φ | Z φ (.a i)}.ncard + b)
  sideB_ge : ∀ j, N ≤ 4 * ({φ | Z φ (.b j)}.ncard + b)
  cube_ge : ∀ i t, (N + 101) * N ≤ 4 * ({φ | Z φ (.c i t)}.ncard + (N + 101) * b)
  /-- (S6) for each i there is a cell with corner facets exactly at the levels that contain i -/
  lev : ∀ i : Fin r, ∃ x z, ∀ J, Val Z x z J ↔ i ∈ J
  /-- (S7) in the first column, at the rows 0 < z < N and at all levels, the corner facet contains no cap -/
  simp : ∀ z : Fin (N + 101), 0 < z.val → z.val < N → ∀ J, ∃ φ, Corner Z φ 0 z J ∧ ∀ k, ¬ Z φ (.k k)
end

/-! ### From the list of a host to the incidence bounds -/

/-- the names of the list of a host in the new notation -/
def nmU {r : ℕ} (H : Host r) : H.U → Nm (H.N + 101 + H.f) (H.N + 101) r (H.Kn ⊕ H.Ku)
  | .a i => .a i
  | .b j => .b j
  | .c i t => .c i t
  | .k k => .k (.inl k)
  | .u k => .k (.inr k)

/-- the names in the other direction -/
def nmV {r : ℕ} (H : Host r) : Nm (H.N + 101 + H.f) (H.N + 101) r (H.Kn ⊕ H.Ku) → H.U
  | .a i => .a i
  | .b j => .b j
  | .c i t => .c i t
  | .k (.inl k) => .k k
  | .k (.inr k) => .u k

def nmEq {r : ℕ} (H : Host r) : H.U ≃ Nm (H.N + 101 + H.f) (H.N + 101) r (H.Kn ⊕ H.Ku) where
  toFun := nmU H
  invFun := nmV H
  left_inv u := by rcases u with i | j | ⟨i, t⟩ | k | k <;> rfl
  right_inv u := by rcases u with i | j | ⟨i, t⟩ | k | k <;> rfl

theorem poly_shape {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ Pg x) :
    (∀ i, ¬ sd x i p = 0) ∨ (∃ i0, ∀ i, sd x i p = 0 ↔ i = i0) ∨ ∃ k, ∀ i, sd x i p = 0 ↔ k = i ∨ k = i + 1 := by
  by_cases h : ∃ k, p = vt x k
  · obtain ⟨k, rfl⟩ := h; exact Or.inr (Or.inr ⟨k, fun i => sd_vt_zero hx hn i k⟩)
  · by_cases h0 : ∃ i0, sd x i0 p = 0
    · obtain ⟨i0, h0⟩ := h0
      refine Or.inr (Or.inl ⟨i0, fun i => ⟨fun hi => ?_, fun e => e ▸ h0⟩⟩)
      by_contra q; exact h (two_sides hx hn q hp hi h0)
    · exact Or.inl fun i hi => h0 ⟨i, hi⟩

section
variable {r : ℕ} {H : Host r} {b : ℕ} {Φ : Type} [Finite Φ] {Z : Φ → H.U → Prop}

/-- the incidence relation in the new names -/
def Zn (H : Host r) (Z : Φ → H.U → Prop) : Φ → Nm (H.N + 101 + H.f) (H.N + 101) r (H.Kn ⊕ H.Ku) → Prop := fun φ u => Z φ (nmV H u)

theorem corner_pt {q : Pt r} (hq : q ∈ H.Q) {φ : Φ} (h : ∀ u, Z φ u ↔ H.fn u q = 0) {x z J} : Corner (Zn H Z) φ x z J ↔ q = H.pt x z J := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have ka : ∀ i, x = i ∨ x = i + 1 → sd H.xs i q.1.1 = 0 := fun i hi => (h (.a i)).1 ((h1 i).2 hi)
    have kb : ∀ i, z = i ∨ z = i + 1 → sd H.zs i q.1.2 = 0 := fun i hi => (h (.b i)).1 ((h2 i).2 hi)
    obtain ⟨k, hk⟩ := two_sides H.mono Host.hA (Large.pred_ne Host.hA x) (fun i => hq (.a i)) (ka x (Or.inl rfl)) (ka (x - 1) (Or.inr (by abel)))
    obtain ⟨l, hl⟩ := two_sides Host.zs_mono Host.hB (Large.pred_ne Host.hB z) (fun i => hq (.b i)) (kb z (Or.inl rfl)) (kb (z - 1) (Or.inr (by abel)))
    have ex : k = x := by
      have a := ka x (Or.inl rfl); have b := ka (x - 1) (Or.inr (by abel))
      rw [hk] at a b
      exact Host.sub_ne Host.hA ((sd_vt_zero H.mono Host.hA _ _).1 a) ((sd_vt_zero H.mono Host.hA _ _).1 b)
    have ez : l = z := by
      have a := kb z (Or.inl rfl); have b := kb (z - 1) (Or.inr (by abel))
      rw [hl] at a b
      exact Host.sub_ne Host.hB ((sd_vt_zero Host.zs_mono Host.hB _ _).1 a) ((sd_vt_zero Host.zs_mono Host.hB _ _).1 b)
    subst ex; subst ez
    refine Prod.ext (Prod.ext hk hl) (funext fun i => ?_)
    show q.2 i = if i ∈ J then 1 else 0
    split_ifs with hi
    · have := (h (.c i false)).1 ((h4 i).2 hi); exact (sub_eq_zero.1 this).symm
    · exact (h (.c i true)).1 ((h3 i).2 hi)
  · rintro rfl
    exact ⟨fun i => (h _).trans Host.a_pt, fun i => (h _).trans Host.b_pt, fun i => (h _).trans Host.ct_pt, fun i => (h _).trans Host.cf_pt⟩

theorem nc {α : Type} [Fintype α] (p : α → Prop) : {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

section
variable (P1 : ∀ φ, ∃ q ∈ H.Ex, ∀ u, Z φ u ↔ H.fn u q = 0) (P2 : ∀ q ∈ H.Ex, ∃ φ, ∀ u, Z φ u ↔ H.fn u q = 0)
include P1

theorem corner_inj {φ : Φ} {x x' z z' J J'} (h : Corner (Zn H Z) φ x z J) (h' : Corner (Zn H Z) φ x' z' J') : x = x' ∧ z = z' ∧ J = J' := by
  obtain ⟨q, hq, hz⟩ := P1 φ
  have qQ := (mem_extremePoints_iff_left.1 hq).1
  exact Host.zer_inj (congrArg H.zer (((corner_pt qQ hz).1 h).symm.trans ((corner_pt qQ hz).1 h')))

include P2
theorem val_iff {x z J} : Val (Zn H Z) x z J ↔ H.valid x z J := by
  constructor
  · rintro ⟨φ, h⟩
    obtain ⟨q, hq, hz⟩ := P1 φ
    have qQ := (mem_extremePoints_iff_left.1 hq).1
    have e := (corner_pt qQ hz).1 h
    show H.pt x z J ∈ H.Q
    rw [← e]; exact qQ
  · intro h
    obtain ⟨φ, hz⟩ := P2 _ (Host.pt_ex h)
    exact ⟨φ, (corner_pt h hz).2 rfl⟩

theorem full_iff' {x z} : Full (Zn H Z) x z ↔ ∀ J, H.valid x z J := forall_congr' fun _ => val_iff P1 P2
theorem emp_iff' {x z} : Emp (Zn H Z) x z ↔ H.emp x z := forall_congr' fun _ => not_congr (val_iff P1 P2)

/-- THE BRIDGE: a large host with the facts of the structure `Facts`, whose facets are the vertices of Q, has the incidence bounds.

HAND PROOF. A facet is the set of the vertices that are 0 at a vertex q of Q. If it contains the two sides of A at x, the two sides of B at z and one cube form for each i, as in `Corner`, then q is the point ((x,x²),(z,z²);1_J); so corner facets are the valid pairs. (S2): at a point of a convex polygon no side, one side, or the two sides at a vertex are 0, and s_i, 1 - s_i are not both 0.
(S3), (S4), (S6), (S7) are the facts in this language. (S5): the facets on a vertex u are different vertices q of Q with u(q) = 0; the lemmas `side_a`, `side_b` and part (d) count them. The lower bounds count corner facets.

FIDELITY. The hypotheses `P1`, `P2`, `inj` say that the facets are the vertices of Q; `x0`, `x99`, `xN` say which columns have the numbers 0, 99 and N + 1 + f. -/
theorem strat_of (F : H.Facts b) (inj : ∀ φ φ', (∀ u, Z φ u ↔ Z φ' u) → φ = φ') (own : Φ → Prop) (ho : ∀ φ, own φ → ∀ u, Z φ u → ¬ (H.sideU u ∨ H.cubeU u))
    (x0 : H.xs 0 = 0) (x99 : ∀ x : Fin H.nA, x.val = 99 → H.xs x ≤ 100) (xN : ∀ x : Fin H.nA, x.val = H.N + 1 + H.f → H.xs x = H.N + 1)
    (mx : {c : Fin H.nA × Fin H.nB | ¬ (∀ J, H.valid c.1 c.2 J) ∧ ¬ H.emp c.1 c.2}.ncard ≤ b) : Strat (Zn H Z) own b := by
  have fu := fun x z => full_iff' P1 P2 (x := x) (z := z)
  have em := fun x z => emp_iff' P1 P2 (x := x) (z := z)
  choose q hq hz using P1
  have qQ : ∀ φ, q φ ∈ H.Q := fun φ => (mem_extremePoints_iff_left.1 (hq φ)).1
  have P1 : ∀ φ, ∃ q ∈ H.Ex, ∀ u, Z φ u ↔ H.fn u q = 0 := fun φ => ⟨q φ, hq φ, hz φ⟩
  have qi : ∀ φ φ', q φ = q φ' → φ = φ' := fun φ φ' e => inj _ _ fun u => by rw [hz, hz, e]
  have up : ∀ (u) (c : ℕ), {p | p ∈ H.Ex ∧ H.fn u p = 0}.Finite ∧ {p | p ∈ H.Ex ∧ H.fn u p = 0}.ncard ≤ c → {φ | Z φ u}.ncard ≤ c := fun u c h =>
    (Set.ncard_le_ncard_of_injOn q (fun φ (hφ : Z φ u) => (⟨hq φ, (hz φ u).1 hφ⟩ : q φ ∈ {p | p ∈ H.Ex ∧ H.fn u p = 0})) (fun φ _ φ' _ e => qi φ φ' e) h.1).trans h.2
  have cn : ∀ {x z J}, H.valid x z J → ∃ φ, Corner (Zn H Z) φ x z J := fun h => (val_iff P1 P2).2 h
  have fin : Finite H.U := by
    have : Function.Injective (fun u : H.U => (match u with
      | .a i => .inl i | .b j => .inr (.inl j) | .c i t => .inr (.inr (.inl (i, t))) | .k k => .inr (.inr (.inr (.inl k))) | .u k => .inr (.inr (.inr (.inr k))) : Fin H.nA ⊕ Fin H.nB ⊕ (Fin r × Bool) ⊕ H.Kn ⊕ H.Ku)) := by
      intro u v h; rcases u with i | j | ⟨i, t⟩ | k | k <;> rcases v with i' | j' | ⟨i', t'⟩ | k' | k' <;> simp at h ⊢ <;> exact h
    exact Finite.of_injective _ this
  obtain ⟨φ0, -⟩ : ∃ φ : Φ, True := by
    have h := F.c1A 0 (Or.inl rfl) 0
    unfold Host.emp at h; push Not at h
    obtain ⟨J, hJ⟩ := h
    obtain ⟨φ, -⟩ := P2 _ (Host.pt_ex hJ); exact ⟨φ, trivial⟩
  have : Nonempty Φ := ⟨φ0⟩
  have bg : b + 2 ^ r * (5 * H.nA) ≤ 2 ^ (r + 3) * H.N := by
    have h1 := F.big; have h2 := F.fb
    have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have e1 : 2 ^ (r + 8) = 256 * 2 ^ r := by ring
    have e2 : 2 ^ (r + 3) = 8 * 2 ^ r := by ring
    have h3 : 256 * (b + 1) ≤ H.N := (Nat.mul_le_mul_right (b + 1) (by omega : 256 ≤ 2 ^ (r + 8))).trans h1
    have e3 : H.nA = H.N + 101 + H.f := rfl
    calc b + 2 ^ r * (5 * H.nA) ≤ 2 ^ r * b + 2 ^ r * (5 * H.nA) := Nat.add_le_add_right (by nlinarith) _
      _ = 2 ^ r * (b + 5 * H.nA) := by ring
      _ ≤ 2 ^ r * (8 * H.N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [e2]; ring
  exact {
    own := fun φ hφ u hu => by
      have k := ho φ hφ _ hu
      rcases u with i | j | ⟨i, t⟩ | k'
      · exact absurd (Or.inl trivial : H.sideU (.a i) ∨ H.cubeU (.a i)) k
      · exact absurd (Or.inl trivial : H.sideU (.b j) ∨ H.cubeU (.b j)) k
      · exact absurd (Or.inr trivial : H.sideU (.c i t) ∨ H.cubeU (.c i t)) k
      · exact ⟨k', rfl⟩
    sideA := fun φ => by
      have h := poly_shape H.mono Host.hA (p := (q φ).1.1) fun i => qQ φ (.a i)
      have e : ∀ i, Zn H Z φ (.a i) ↔ sd H.xs i (q φ).1.1 = 0 := fun i => hz φ (.a i)
      simp only [e]; exact h
    sideB := fun φ => by
      have h := poly_shape Host.zs_mono Host.hB (p := (q φ).1.2) fun i => qQ φ (.b i)
      have e : ∀ i, Zn H Z φ (.b i) ↔ sd H.zs i (q φ).1.2 = 0 := fun i => hz φ (.b i)
      simp only [e]; exact h
    cube := fun φ i ⟨h1, h2⟩ => by
      have a : (q φ).2 i = 0 := (hz φ (.c i true)).1 h1
      have b : 1 - (q φ).2 i = 0 := (hz φ (.c i false)).1 h2
      linarith
    uniq := fun φ φ' x z J h h' => qi _ _ (((corner_pt (qQ φ) (hz φ)).1 h).trans ((corner_pt (qQ φ') (hz φ')).1 h').symm)
    row := fun z => by rw [nc]; simp only [fu]; exact F.row z
    col := fun x => by rw [nc]; simp only [fu]; exact F.col x
    mixed := by simp only [fu, em]; exact mx
    endA := fun x => by
      simp only [em]
      exact ⟨fun ⟨z, h⟩ => ⟨fun e => F.c1A x (Or.inl e) z h, fun e => F.c1A x (Or.inr e) z h⟩, fun h => F.c2A x h.1 h.2⟩
    endB := fun z => by
      simp only [em]
      exact ⟨fun ⟨x, h⟩ => ⟨fun e => F.c1B z (Or.inl e) x h, fun e => F.c1B z (Or.inr e) x h⟩, fun h => F.c2B z h.1 h.2⟩
    lowA := fun x hx => by rw [nc]; simp only [em]; exact F.c4A x (x99 x hx)
    lowB := fun z hz' => by
      rw [nc]; simp only [em]
      exact F.c4B z (by show ((z.val : ℕ) : ℝ) ≤ 100; rw [hz']; norm_num)
    highA := fun x hx => by rw [nc]; simp only [em]; exact F.c3A x (xN x hx)
    highB := fun z hz' => by
      rw [nc]; simp only [em]
      exact F.c3B z (by show ((z.val : ℕ) : ℝ) = _; rw [hz']; push_cast; ring)
    cap := fun k => by
      have key : ∀ (u : H.U) (T : Set (Set H.U)), T.ncard ≤ b → (∀ p ∈ H.Ex, H.fn u p = 0 → H.zer p ∈ T) → {φ | Z φ u}.ncard ≤ b := fun u T hT hs => by
        refine (Set.ncard_le_ncard_of_injOn (fun φ => H.zer (q φ)) (fun φ hφ => hs _ (hq φ) ((hz φ u).1 hφ)) (fun φ _ φ' _ e => inj _ _ fun v => ?_) (Set.toFinite T)).trans hT
        have e : H.zer (q φ) = H.zer (q φ') := e
        have : v ∈ H.zer (q φ) ↔ v ∈ H.zer (q φ') := by rw [e]
        exact (hz φ v).trans (this.trans (hz φ' v).symm)
      rcases k with k | k
      · exact key (.k k) _ (F.d1 k) fun p hp h => ⟨p, hp, rfl, h⟩
      · exact key (.u k) (H.zer '' {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0}) ((Set.ncard_image_le F.d2.1).trans F.d2.2) fun p hp h => ⟨p, ⟨hp, k, h⟩, rfl⟩
    sideA_le := fun i => by
      refine (up (.a i) _ (Host.side_a F i)).trans ?_
      have : 2 ^ r * (5 * H.nB) ≤ 2 ^ r * (5 * H.nA) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by show H.N + 101 ≤ H.N + 101 + H.f; omega))
      show _ ≤ 2 ^ (r + 3) * H.N; omega
    sideB_le := fun j => by
      refine (up (.b j) _ (Host.side_b F j)).trans ?_
      show _ ≤ 2 ^ (r + 3) * H.N; omega
    sideA_ge := fun i => by
      refine (F.col i).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b))
      have ex : ∀ z ∈ Finset.univ.filter (fun z => ∀ J, H.valid i z J), ∃ φ, Corner (Zn H Z) φ i z ∅ := fun z hz => cn ((Finset.mem_filter.1 hz).2 ∅)
      choose! φ hφ using ex
      exact Host.le_ncard _ _ φ (fun z hz => ((hφ z hz).1 i).2 (Or.inl rfl)) fun z hz z' hz' e => (corner_inj P1 (hφ z hz) (e ▸ hφ z' hz')).2.1
    sideB_ge := fun j => by
      refine (F.row j).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b))
      have ex : ∀ x ∈ Finset.univ.filter (fun x => ∀ J, H.valid x j J), ∃ φ, Corner (Zn H Z) φ x j ∅ := fun z hz => cn ((Finset.mem_filter.1 hz).2 ∅)
      choose! φ hφ using ex
      exact Host.le_ncard _ _ φ (fun z hz => ((hφ z hz).2.1 j).2 (Or.inl rfl)) fun z hz z' hz' e => (corner_inj P1 (hφ z hz) (e ▸ hφ z' hz')).1
    cube_ge := fun i t => by
      obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), ∀ φ x z, Corner (Zn H Z) φ x z J → Z φ (.c i t) := by
        cases t
        · exact ⟨Finset.univ, fun φ x z h => (h.2.2.2 i).2 (Finset.mem_univ i)⟩
        · exact ⟨∅, fun φ x z h => (h.2.2.1 i).2 (Finset.notMem_empty i)⟩
      have ex : ∀ c ∈ (Finset.univ.sigma fun z : Fin H.nB => Finset.univ.filter fun x => ∀ J, H.valid x z J), ∃ φ, Corner (Zn H Z) φ c.2 c.1 J := fun c hc => cn ((Finset.mem_filter.1 (Finset.mem_sigma.1 hc).2).2 J)
      choose! φ hφ using ex
      have h1 : (Finset.univ.sigma fun z : Fin H.nB => Finset.univ.filter fun x => ∀ J, H.valid x z J).card ≤ {φ | Z φ (.c i t)}.ncard := by
        refine Host.le_ncard _ _ φ (fun c hc => hJ _ _ _ (hφ c hc)) fun c hc c' hc' e => ?_
        obtain ⟨h1, h2, -⟩ := corner_inj P1 (hφ c hc) (e ▸ hφ c' hc')
        rcases c with ⟨p1, p2⟩; rcases c' with ⟨q1, q2⟩
        dsimp only at h1 h2; subst h1; subst h2; rfl
      rw [Finset.card_sigma] at h1
      have h2 : ∑ _z : Fin H.nB, H.N ≤ ∑ z : Fin H.nB, 4 * ((Finset.univ.filter fun x => ∀ J, H.valid x z J).card + b) := Finset.sum_le_sum fun z _ => F.row z
      rw [Finset.sum_const, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at h2
      show H.nB * H.N ≤ 4 * ({φ | Z φ (.c i t)}.ncard + H.nB * b)
      omega
    lev := fun i => by
      obtain ⟨x, z, h⟩ := F.e i
      exact ⟨x, z, fun J => (val_iff P1 P2).trans (h J)⟩
    simp := fun z h0 h1 J => by
      have k := F.f 0 z x0 (by show (0 : ℝ) < ((z.val : ℕ) : ℝ); exact_mod_cast h0) (by show ((z.val : ℕ) : ℝ) < _; exact_mod_cast h1) J
      have v : H.valid 0 z J := by
        rintro (i | j | ⟨i, _ | _⟩ | k' | k')
        · exact sd_vt_nonneg H.mono Host.hA i 0
        · exact sd_vt_nonneg Host.zs_mono Host.hB j z
        · show 0 ≤ 1 - (if i ∈ J then (1 : ℝ) else 0); split_ifs <;> norm_num
        · show 0 ≤ (if i ∈ J then (1 : ℝ) else 0); split_ifs <;> norm_num
        · exact (k.1 k').le
        · exact (k.2 k').le
      obtain ⟨φ, h⟩ := P2 _ (Host.pt_ex v)
      refine ⟨φ, (corner_pt v h).2 rfl, ?_⟩
      rintro (k' | k') hk
      · exact (k.1 k').ne' ((h (.k k')).1 hk)
      · exact (k.2 k').ne' ((h (.u k')).1 hk) }
end
end

/-! ### The columns with given numbers, and the mixed cells -/

section
variable {r : ℕ} (S : Src r) {N : ℕ} (hN : S.L + 10 ≤ N)

theorem x_zero : (S.host N hN).xs 0 = 0 := by
  obtain ⟨s, hs⟩ := (S.rng N ((0 : ℕ) : ℝ)).2 (Or.inl ⟨0, by omega, rfl⟩)
  have a : S.xs N 0 ≤ S.xs N s := (S.mono N).monotone (Fin.zero_le _)
  rw [hs] at a
  have b : (0 : ℝ) ≤ S.xs N 0 := by
    rcases S.isCol N 0 with ⟨k, h⟩ | ⟨i, h⟩
    · rw [h]; exact Nat.cast_nonneg k
    · obtain ⟨p, p1, -⟩ := S.wp i
      rw [h]; have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      linarith
  show S.xs N 0 = 0
  push_cast at a; linarith

theorem x_low (x : Fin (S.host N hN).nA) (h : x.val = 99) : (S.host N hN).xs x ≤ 100 := by
  have a : S.xs N x ≤ x.val := Src.le_idx hN x
  show S.xs N x ≤ 100
  rw [h] at a; push_cast at a; linarith

theorem x_high (x : Fin (S.host N hN).nA) (h : x.val = N + 1 + S.f) : (S.host N hN).xs x = N + 1 := by
  obtain ⟨t, h1, h2⟩ := Src.idx (S := S) (N := N) (i := N + 1) (by omega) (by omega) hN
  have : x = t := Fin.ext (h.trans h1.symm)
  rw [this]; show S.xs N t = _; rw [h2]; push_cast; rfl

/-- the number of the cells of the window -/
def bW (S : Src r) : ℕ := (2 * S.W + 1 + S.f) * (2 * S.W + 1)

theorem mixed_le : {c : Fin (S.host N hN).nA × Fin (S.host N hN).nB | ¬ (∀ J, (S.host N hN).valid c.1 c.2 J) ∧ ¬ (S.host N hN).emp c.1 c.2}.ncard ≤ bW S := by
  have a := Src.colcount (S := S) (hN := hN) ((S.k0 : ℤ) - S.W) (2 * S.W)
  have b := Src.rowcount (S := S) (hN := hN) ((S.b0 : ℤ) - S.W) (2 * S.W)
  refine le_trans ?_ (Nat.mul_le_mul a b)
  rw [← Finset.card_product, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun c hc => ?_) (Finset.finite_toSet _)
  have w : |S.xs N c.1 - S.k0| ≤ (S.W : ℝ) ∧ |(c.2.val : ℝ) - S.b0| ≤ (S.W : ℝ) := by
    by_contra q
    rcases Src.all_or c.1 c.2 q with h | h
    · exact hc.1 h
    · exact hc.2 h
  have eW : (S.W : ℝ) = S.H' + 20 * r + 20 := by simp only [Src.W]; push_cast; rfl
  obtain ⟨w1, w2⟩ := abs_le.1 w.1
  obtain ⟨w3, w4⟩ := abs_le.1 w.2
  refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩)
  · exact (Src.col_L (hN := hN) c.1 _).2.1 (by push_cast; push_cast at w1; linarith)
  · exact (Src.col_L (hN := hN) c.1 _).1.1 (by push_cast; push_cast at w2; linarith)
  · have : ((S.b0 : ℤ) - S.W : ℝ) ≤ ((c.2.val : ℤ) : ℝ) := by push_cast; push_cast at w3; linarith
    exact_mod_cast this
  · have : ((c.2.val : ℤ) : ℝ) ≤ ((S.b0 : ℤ) - S.W + (2 * S.W : ℕ) : ℝ) := by push_cast; push_cast at w4; linarith
    exact_mod_cast this
end

end PL.HostP

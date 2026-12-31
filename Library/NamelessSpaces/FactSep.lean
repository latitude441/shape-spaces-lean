/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the separation of the frame caps of the large hosts in Section 4.1. Written from the Lean proof.

The places where a frame cap can be <= 0 or negative are written with the code of the column, the row and the number of the column. The caps that belong to rows have their places in the regions I and II, the caps that belong to columns in III and IV, and the single caps in V. Two different regions have no common cell and no neighbouring cells, by the bounds for the codes and the rows.
Two caps of one kind belong to different rows, or to one row and different numbers s. The offsets of their columns differ by the residue of the row modulo 2, 3 or 4, and by 4s. Two caps of different kinds in one region have offsets in disjoint intervals. The same holds for the caps that belong to columns, where the places of the columns that are not integers are congruent to 3 or 7 modulo 12. So in each case the lists of places are disjoint and have no neighbours. The cases are finitely many systems of linear inequalities between integers and congruences, and each of them has no solution.

=== STATEMENTS
* fS0 : Let k and k' be two different frame caps. If k can be negative at a cell by its list of places, then the cell is not in the list of the places where k' can be <= 0.
* fS1A : Let k and k' be two different frame caps. If k can be negative at a cell, then k' cannot be negative at the cell in the next column and the same row.
* fS1B : Let k and k' be two different frame caps. If k can be negative at a cell, then k' cannot be negative at the cell in the same column and the next row.
-/

/-! # Nameless spaces: fact sep

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

variable {N f : ℕ}

namespace Fr

def ty : Fr N f → ℕ
  | .a _ _ => 0 | .b _ => 1 | .c _ => 2 | .d _ _ => 3 | .e _ => 4 | .g _ => 5 | .l _ => 6

def v1 : Fr N f → ℕ
  | .a z _ => z | .b z => z | .c z => z | .d t _ => t | .e i => i | .g i => i | .l q => q

def v2 : Fr N f → ℕ
  | .a _ s => s | .d _ s => s | _ => 0

theorem id_inj {k k' : Fr N f} (h : k ≠ k') : ¬ (k.ty = k'.ty ∧ k.v1 = k'.v1 ∧ k.v2 = k'.v2) := by
  rintro ⟨h1, h2, h3⟩
  apply h
  rcases k with ⟨z, s⟩ | z | z | ⟨z, s⟩ | z | z | z <;> rcases k' with ⟨z', s'⟩ | z' | z' | ⟨z', s'⟩ | z' | z' | z' <;> simp only [ty, v1, v2] at h1 h2 h3 <;> first | omega | (rw [Fin.ext h2, Fin.ext h3]) | rw [Fin.ext h2]

end Fr

/-- the values of `n` and `m` and the bounds of the names -/
def Fct (N f : ℕ) (C : ℕ → ℤ) (t : ℕ) : Fr N f → Prop
  | .a z0 s => ((nn N (z0 + 1) = N + 60 ∧ (N : ℤ) + 57 ≤ (z0 + 1 : ℤ) ∧ (z0 + 1 : ℤ) ≤ N + 97) ∨ (nn N (z0 + 1) = N ∧ ((z0 + 1 : ℤ) < N + 57 ∨ (N : ℤ) + 97 < z0 + 1))) ∧ z0.val < N + 99 ∧ s.val < 3
  | .b z0 => ((nn N (z0 + 1) = N + 60 ∧ (N : ℤ) + 57 ≤ (z0 + 1 : ℤ) ∧ (z0 + 1 : ℤ) ≤ N + 97) ∨ (nn N (z0 + 1) = N ∧ ((z0 + 1 : ℤ) < N + 57 ∨ (N : ℤ) + 97 < z0 + 1))) ∧ z0.val < N + 98
  | .c z0 => ((nn N (z0 + 2) = N + 60 ∧ (N : ℤ) + 57 ≤ (z0 + 2 : ℤ) ∧ (z0 + 2 : ℤ) ≤ N + 97) ∨ (nn N (z0 + 2) = N ∧ ((z0 + 2 : ℤ) < N + 57 ∨ (N : ℤ) + 97 < z0 + 2))) ∧ z0.val < N + 97
  | .d t0 s => ((mm N (C (t0 + 1)) = N + 60 ∧ 2 * ((N : ℤ) - 3) ≤ C (t0 + 1) ∧ C (t0 + 1) ≤ 2 * (N + 37)) ∨ (mm N (C (t0 + 1)) = N ∧ (C (t0 + 1) < 2 * ((N : ℤ) - 3) ∨ 2 * ((N : ℤ) + 37) < C (t0 + 1)))) ∧ s.val < 3 ∧
      (C t0 ≤ C (t0 + 1) ∧ C (t0 + 1) ≤ 2 * (C t0 / 2) + 2) ∧ (C (t0 + 1) ≤ C (t0 + 2) ∧ C (t0 + 2) ≤ 2 * (C (t0 + 1) / 2) + 2) ∧
      ((t : ℤ) = t0 → C t = C t0) ∧ ((t : ℤ) = t0 + 1 → C t = C (t0 + 1)) ∧ ((t : ℤ) = t0 + 2 → C t = C (t0 + 2))
  | .e i => ((mm N (2 * (i + 1)) = N + 60 ∧ 2 * ((N : ℤ) - 3) ≤ 2 * (i + 1) ∧ 2 * ((i : ℤ) + 1) ≤ 2 * (N + 37)) ∨ (mm N (2 * (i + 1)) = N ∧ (2 * ((i : ℤ) + 1) < 2 * ((N : ℤ) - 3) ∨ 2 * ((N : ℤ) + 37) < 2 * (i + 1)))) ∧ i.val < N + 98
  | .g i => ((mm N (2 * (i + 2)) = N + 60 ∧ 2 * ((N : ℤ) - 3) ≤ 2 * (i + 2) ∧ 2 * ((i : ℤ) + 2) ≤ 2 * (N + 37)) ∨ (mm N (2 * (i + 2)) = N ∧ (2 * ((i : ℤ) + 2) < 2 * ((N : ℤ) - 3) ∨ 2 * ((N : ℤ) + 37) < 2 * (i + 2)))) ∧ i.val < N + 97
  | .l _ => True

theorem fct {C : ℕ → ℤ} (ok : CodeOK N f C) (t : ℕ) (k : Fr N f) : Fct N f C t k := by
  rcases k with ⟨z, s⟩ | z | z | ⟨t0, s⟩ | i | i | q
  · exact ⟨nn_cases _ _, z.2, s.2⟩
  · exact ⟨nn_cases _ _, z.2⟩
  · exact ⟨nn_cases _ _, z.2⟩
  · have a := ok.n t0 (by omega)
    have b := ok.n (t0 + 1) (by omega)
    exact ⟨mm_cases _ _, s.2, ⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩, fun h => by rw [Int.ofNat_inj.1 h], fun h => by rw [Int.ofNat_inj.1 (by push_cast; exact h : ((t : ℕ) : ℤ) = ((t0 + 1 : ℕ) : ℤ))], fun h => by
      rw [Int.ofNat_inj.1 (by push_cast; exact h : ((t : ℕ) : ℤ) = ((t0 + 2 : ℕ) : ℤ))]⟩
  · exact ⟨mm_cases _ _, i.2⟩
  · exact ⟨mm_cases _ _, i.2⟩
  · trivial

/-! The two families. Family A: the types 1, 2, 3, with `u = C t - 2 n`; family B: the types 4, 5, 6, with `w = z - m`. The numbers `N`, `n`, `m` do not occur any more. -/
/-- family A: the type `τ`, the row `ζ` of the cap, `s`; the column offset `u`, the row `z` -/
def PA (τ : ℕ) (ζ s u z : ℤ) : Prop := match τ with
  | 0 => (z = ζ ∧ 2 * (1 + 4 * s + 2 * (ζ % 2)) - 2 ≤ u ∧ u ≤ 2 * (1 + 4 * s + 2 * (ζ % 2)) + 4) ∨ ((z = ζ - 1 ∨ z = ζ + 1) ∧ 2 * (1 + 4 * s + 2 * (ζ % 2)) ≤ u ∧ u ≤ 2 * (1 + 4 * s + 2 * (ζ % 2)) + 2)
  | 1 => s = 0 ∧ (((z = ζ ∨ z = ζ + 1) ∧ 2 * (15 + 3 * (ζ % 3)) - 2 ≤ u ∧ u ≤ 2 * (15 + 3 * (ζ % 3)) + 2) ∨ ((z = ζ - 1 ∨ z = ζ + 2) ∧ u = 2 * (15 + 3 * (ζ % 3))))
  | _ => s = 0 ∧ ((z = ζ ∧ 2 * (24 + 3 * (ζ % 4)) - 3 ≤ u ∧ u ≤ 2 * (24 + 3 * (ζ % 4)) + 3) ∨ ((z = ζ - 1 ∨ z = ζ + 1) ∧ 2 * (24 + 3 * (ζ % 4)) - 2 ≤ u ∧ u ≤ 2 * (24 + 3 * (ζ % 4)) + 2) ∨ ((z = ζ - 2 ∨ z = ζ + 2) ∧ u = 2 * (24 + 3 * (ζ % 4))))

def GA (τ : ℕ) (ζ s u z : ℤ) : Prop := match τ with
  | 0 => (z = ζ ∧ 2 * (1 + 4 * s + 2 * (ζ % 2)) - 2 < u ∧ u < 2 * (1 + 4 * s + 2 * (ζ % 2)) + 4) ∨ ((z = ζ - 1 ∨ z = ζ + 1) ∧ 2 * (1 + 4 * s + 2 * (ζ % 2)) < u ∧ u < 2 * (1 + 4 * s + 2 * (ζ % 2)) + 2)
  | 1 => s = 0 ∧ (z = ζ ∨ z = ζ + 1) ∧ 2 * (15 + 3 * (ζ % 3)) - 2 < u ∧ u < 2 * (15 + 3 * (ζ % 3)) + 2
  | _ => s = 0 ∧ ((z = ζ ∧ 2 * (24 + 3 * (ζ % 4)) - 3 ≤ u ∧ u ≤ 2 * (24 + 3 * (ζ % 4)) + 3) ∨ ((z = ζ - 1 ∨ z = ζ + 1) ∧ 2 * (24 + 3 * (ζ % 4)) - 2 < u ∧ u < 2 * (24 + 3 * (ζ % 4)) + 2))

/-- family B: the type, the number `κ` (the number of the column of type 4, the integer of the types 5, 6), `s`; the number `t` and the code `e` of the column, the row offset `w` -/
def PB (τ : ℕ) (κ s t e w : ℤ) : Prop := match τ with
  | 3 => ((w = 1 + 4 * s + 2 * (κ % 2) ∨ w = 2 + 4 * s + 2 * (κ % 2)) ∧ κ - 1 ≤ t ∧ t ≤ κ + 1) ∨ ((w = 4 * s + 2 * (κ % 2) ∨ w = 3 + 4 * s + 2 * (κ % 2)) ∧ t = κ)
  | 4 => s = 0 ∧ ((w = 15 + 3 * (κ % 3) ∧ 2 * κ - 2 ≤ e ∧ e ≤ 2 * κ + 4) ∨ ((w = 14 + 3 * (κ % 3) ∨ w = 16 + 3 * (κ % 3)) ∧ 2 * κ ≤ e ∧ e ≤ 2 * κ + 2))
  | _ => s = 0 ∧ ((w = 24 + 3 * (κ % 4) ∧ 2 * κ - 4 ≤ e ∧ e ≤ 2 * κ + 4) ∨ ((w = 23 + 3 * (κ % 4) ∨ w = 25 + 3 * (κ % 4)) ∧ 2 * κ - 2 ≤ e ∧ e ≤ 2 * κ + 2))

def GB (τ : ℕ) (κ s t e w : ℤ) : Prop := match τ with
  | 3 => (w = 1 + 4 * s + 2 * (κ % 2) ∨ w = 2 + 4 * s + 2 * (κ % 2)) ∧ t = κ
  | 4 => s = 0 ∧ ((w = 15 + 3 * (κ % 3) ∧ 2 * κ - 2 < e ∧ e < 2 * κ + 4) ∨ ((w = 14 + 3 * (κ % 3) ∨ w = 16 + 3 * (κ % 3)) ∧ 2 * κ < e ∧ e < 2 * κ + 2))
  | _ => s = 0 ∧ ((w = 24 + 3 * (κ % 4) ∧ 2 * κ - 4 < e ∧ e < 2 * κ + 4) ∨ ((w = 23 + 3 * (κ % 4) ∨ w = 25 + 3 * (κ % 4)) ∧ 2 * κ - 2 < e ∧ e < 2 * κ + 2))

/-- a code of a column of family A is even, one of family B is even or has a place `≡ 3, 7` modulo 12 -/
def Ev (e : ℤ) : Prop := e % 2 = 0 ∨ (e % 2 = 1 ∧ (e / 2 % 12 = 3 ∨ e / 2 % 12 = 7))

/-- the next column -/
def Nx (e e' : ℤ) : Prop := e ≤ e' ∧ e' ≤ 2 * (e / 2) + 2 ∧ (e % 2 = 0 → e < e')

theorem A0 {τ τ' : ℕ} (h : τ ≤ 2) (h' : τ' ≤ 2) {ζ s ζ' s' u z : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (eu : u % 2 = 0) (g : GA τ ζ s u z) (p : PA τ' ζ' s' u z) : τ = τ' ∧ ζ = ζ' ∧ s = s' := by
  interval_cases τ <;> interval_cases τ' <;> simp only [GA, PA] at g p <;> omega

theorem A1 {τ τ' : ℕ} (h : τ ≤ 2) (h' : τ' ≤ 2) {ζ s ζ' s' u z : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (eu : u % 2 = 0) (g : GA τ ζ s u z) (p : GA τ' ζ' s' (u + 2) z) : τ = τ' ∧ ζ = ζ' ∧ s = s' := by
  interval_cases τ <;> interval_cases τ' <;> simp only [GA] at g p <;> omega

theorem A2 {τ τ' : ℕ} (h : τ ≤ 2) (h' : τ' ≤ 2) {ζ s ζ' s' u z : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (eu : u % 2 = 0) (g : GA τ ζ s u z) (p : GA τ' ζ' s' u (z + 1)) : τ = τ' ∧ ζ = ζ' ∧ s = s' := by
  interval_cases τ <;> interval_cases τ' <;> simp only [GA] at g p <;> omega

theorem B0 {τ τ' : ℕ} (h : 3 ≤ τ) (h1 : τ ≤ 5) (h' : 3 ≤ τ') (h1' : τ' ≤ 5) {κ s κ' s' t e w : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (ev : Ev e) (g : GB τ κ s t e w) (p : PB τ' κ' s' t e w) : τ = τ' ∧ κ = κ' ∧ s = s' := by
  unfold Ev at ev
  interval_cases τ <;> interval_cases τ' <;> simp only [GB, PB] at g p <;> omega

theorem B1 {τ τ' : ℕ} (h : 3 ≤ τ) (h1 : τ ≤ 5) (h' : 3 ≤ τ') (h1' : τ' ≤ 5) {κ s κ' s' t e e' w : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (nx : Nx e e') (g : GB τ κ s t e w) (p : GB τ' κ' s' (t + 1) e' w) : τ = τ' ∧ κ = κ' ∧ s = s' := by
  unfold Nx at nx
  interval_cases τ <;> interval_cases τ' <;> simp only [GB] at g p <;> omega

theorem B2 {τ τ' : ℕ} (h : 3 ≤ τ) (h1 : τ ≤ 5) (h' : 3 ≤ τ') (h1' : τ' ≤ 5) {κ s κ' s' t e w : ℤ} (s0 : 0 ≤ s) (s2 : s ≤ 2) (s0' : 0 ≤ s') (s2' : s' ≤ 2) (ev : Ev e) (g : GB τ κ s t e w) (p : GB τ' κ' s' t e (w + 1)) : τ = τ' ∧ κ = κ' ∧ s = s' := by
  unfold Ev at ev
  interval_cases τ <;> interval_cases τ' <;> simp only [GB] at g p <;> omega

/-- the number of a cap in its family: the row, the number of the column, the integer -/
def Fr.nr : Fr N f → ℤ
  | .a z _ => z + 1 | .b z => z + 1 | .c z => z + 2 | .d t _ => t + 1 | .e i => i + 1 | .g i => i + 2 | .l q => q

theorem Fr.ne {k k' : Fr N f} (h : k ≠ k') : ¬ (k.ty = k'.ty ∧ k.nr = k'.nr ∧ (k.v2 : ℤ) = k'.v2) := by
  rintro ⟨h1, h2, h3⟩
  refine Fr.id_inj h ⟨h1, ?_, by exact_mod_cast h3⟩
  cases k <;> cases k' <;> simp only [ty, v1, nr] at h1 h2 ⊢ <;> omega

theorem Fr.v2_le (k : Fr N f) : (0 : ℤ) ≤ k.v2 ∧ (k.v2 : ℤ) ≤ 2 := by
  cases k <;> simp only [v2] <;> omega

/-- the regions I, II -/
def RA (N : ℕ) (n e z : ℤ) : Prop := (n = N ∧ 2 * (N : ℤ) ≤ e ∧ e ≤ 2 * N + 69 ∧ (z ≤ N + 58 ∨ (N : ℤ) + 96 ≤ z)) ∨ (n = N + 60 ∧ 2 * (N : ℤ) + 120 ≤ e ∧ e ≤ 2 * N + 189 ∧ (N : ℤ) + 55 ≤ z ∧ z ≤ N + 99)

/-- the regions III, IV -/
def RB (N : ℕ) (m e z : ℤ) : Prop := (m = N ∧ (N : ℤ) ≤ z ∧ z ≤ N + 34 ∧ (e ≤ 2 * N - 4 ∨ 2 * (N : ℤ) + 72 ≤ e)) ∨ (m = N + 60 ∧ (N : ℤ) + 60 ≤ z ∧ z ≤ N + 94 ∧ 2 * (N : ℤ) - 10 ≤ e ∧ e ≤ 2 * N + 78)

/-- region V -/
def RV (N : ℕ) (e z : ℤ) : Prop := 2 * (N : ℤ) + 75 ≤ e ∧ e ≤ 2 * N + 110 ∧ (N : ℤ) + 37 ≤ z ∧ z ≤ N + 58

theorem ng_np {C : ℕ → ℤ} (k : Fr N f) (t : ℕ) (z : ℤ) (h : Ng C k t z) : Np C k t z := by
  rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> (try fin_cases q) <;> simp only [Ng, Np] at h ⊢ <;> omega

variable {C : ℕ → ℤ}

theorem toA (k : Fr N f) (hk : k.ty ≤ 2) (t : ℕ) (z : ℤ) (h : Np C k t z) : ∃ n, RA N n (C t) z ∧ PA k.ty k.nr k.v2 (C t - 2 * n) z ∧ (Ng C k t z → GA k.ty k.nr k.v2 (C t - 2 * n) z) := by
  rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at hk <;> try omega
  · refine ⟨nn N (z0 + 1), ?_, ?_, fun h' => ?_⟩
    · have := nn_cases N (z0 + 1); simp only [Np] at h; unfold RA; omega
    · clear hk; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PA]; omega
    · clear hk h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GA]; omega
  · refine ⟨nn N (z0 + 1), ?_, ?_, fun h' => ?_⟩
    · have := nn_cases N (z0 + 1); simp only [Np] at h; unfold RA; omega
    · clear hk; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PA]; omega
    · clear hk h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GA]; omega
  · refine ⟨nn N (z0 + 2), ?_, ?_, fun h' => ?_⟩
    · have := nn_cases N (z0 + 2); simp only [Np] at h; unfold RA; omega
    · clear hk; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PA]; omega
    · clear hk h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GA]; omega

theorem toB (ok : CodeOK N f C) (k : Fr N f) (hk : 3 ≤ k.ty) (hk' : k.ty ≤ 5) (t : ℕ) (z : ℤ) (h : Np C k t z) : ∃ m, RB N m (C t) z ∧ PB k.ty k.nr k.v2 t (C t) (z - m) ∧ (Ng C k t z → GB k.ty k.nr k.v2 t (C t) (z - m)) := by
  have F := fct ok t k
  rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at hk hk' <;> try omega
  · refine ⟨mm N (C (t0 + 1)), ?_, ?_, fun h' => ?_⟩
    · obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := F
      have rel : C t ≤ 2 * (C (t0 + 1) / 2) + 2 ∧ C (t0 + 1) ≤ 2 * (C t / 2) + 2 := by
        have : (t : ℤ) = t0 ∨ (t : ℤ) = t0 + 1 ∨ (t : ℤ) = t0 + 2 := by simp only [Np] at h; omega
        rcases this with q | q | q
        · rw [F5 q]; omega
        · rw [F6 q]; omega
        · rw [F7 q]; omega
      clear F3 F4 F5 F6 F7
      have w : 0 ≤ z - mm N (C (t0 + 1)) ∧ z - mm N (C (t0 + 1)) ≤ 13 := by clear F1 rel; simp only [Np] at h; omega
      clear h hk hk'; unfold RB; omega
    · clear hk hk' F; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PB]; omega
    · clear hk hk' F h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GB]; omega
  · refine ⟨mm N (2 * (i0 + 1)), ?_, ?_, fun h' => ?_⟩
    · obtain ⟨F1, F2⟩ := F; clear hk hk'; simp only [Np] at h; unfold RB; omega
    · clear hk hk' F; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PB]; omega
    · clear hk hk' F h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GB]; omega
  · refine ⟨mm N (2 * (i0 + 2)), ?_, ?_, fun h' => ?_⟩
    · obtain ⟨F1, F2⟩ := F; clear hk hk'; simp only [Np] at h; unfold RB; omega
    · clear hk hk' F; simp only [Np] at h; simp only [Fr.ty, Fr.nr, Fr.v2, PB]; omega
    · clear hk hk' F h; simp only [Ng] at h'; simp only [Fr.ty, Fr.nr, Fr.v2, GB]; omega

theorem toV (k : Fr N f) (hk : 6 ≤ k.ty) (t : ℕ) (z : ℤ) (h : Np C k t z) : RV N (C t) z := by
  rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at hk <;> try omega
  fin_cases q <;> simp only [Np] at h <;> unfold RV <;> omega

theorem fam (k : Fr N f) : k.ty ≤ 2 ∨ (3 ≤ k.ty ∧ k.ty ≤ 5) ∨ 6 ≤ k.ty := by omega

/-- the columns of the regions I, II, V are integers -/
theorem even_of {e n z : ℤ} (c : e % 2 = 0 ∨ (e % 2 = 1 ∧ (e / 2 % 12 = 3 ∨ e / 2 % 12 = 7) ∧ e < 2 * N - 12)) (h : RA N n e z) : e % 2 = 0 := by
  unfold RA at h; omega

theorem fS0 (ok : CodeOK N f C) {k k' : Fr N f} (kk : k ≠ k') {t : ℕ} (ht : t < N + 101 + f) {z : ℤ} (h : Ng C k t z) (h' : Np C k' t z) : False := by
  have hp := ng_np k t z h
  have c := (ok.c t ht).2
  have i := Fr.ne kk
  have ev : Ev (C t) := by unfold Ev; omega
  have s1 := k.v2_le
  have s2 := k'.v2_le
  rcases fam k with a | a | a <;> rcases fam k' with b | b | b
  · obtain ⟨n, r, -, g⟩ := toA k a t z hp
    obtain ⟨n', r', p, -⟩ := toA k' b t z h'
    have e := even_of c r
    obtain rfl : n = n' := by unfold RA at r r'; omega
    exact i (A0 a b s1.1 s1.2 s2.1 s2.2 (by omega) (g h) p)
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 t z h'
    clear i kk c ev h hp h'; unfold RA at r; unfold RB at r'; omega
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    have r' := toV k' b t z h'
    clear i kk c ev h hp h'; unfold RA at r; unfold RV at r'; omega
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', -⟩ := toA k' b t z h'
    clear i kk c ev h hp h'; unfold RA at r'; unfold RB at r; omega
  · obtain ⟨n, r, -, g⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', p, -⟩ := toB ok k' b.1 b.2 t z h'
    obtain rfl : n = n' := by unfold RB at r r'; omega
    exact i (B0 a.1 a.2 b.1 b.2 s1.1 s1.2 s2.1 s2.2 ev (g h) p)
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    have r' := toV k' b t z h'
    clear i kk c ev h hp h'; unfold RB at r; unfold RV at r'; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toA k' b t z h'
    clear i kk c ev h hp h'; unfold RA at r'; unfold RV at r; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 t z h'
    clear i kk c ev h hp h'; unfold RB at r'; unfold RV at r; omega
  · clear ev s1 s2 hp ok
    rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at a <;> try omega
    rcases k' with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q' <;> simp only [Fr.ty] at b <;> try omega
    fin_cases q <;> fin_cases q' <;> first | exact kk rfl | (clear i kk; simp only [Ng, Np] at h h'; omega)

theorem fS1A (ok : CodeOK N f C) {k k' : Fr N f} (kk : k ≠ k') {t : ℕ} (ht : t + 1 < N + 101 + f) {z : ℤ} (h : Ng C k t z) (h' : Ng C k' (t + 1) z) : False := by
  have hp := ng_np k t z h
  have hp' := ng_np k' (t + 1) z h'
  have c := (ok.c t (by omega)).2
  have c' := (ok.c (t + 1) ht).2
  have nx : Nx (C t) (C (t + 1)) := ok.n t ht
  have i := Fr.ne kk
  have s1 := k.v2_le
  have s2 := k'.v2_le
  rcases fam k with a | a | a <;> rcases fam k' with b | b | b
  · obtain ⟨n, r, -, g⟩ := toA k a t z hp
    obtain ⟨n', r', -, g'⟩ := toA k' b (t + 1) z hp'
    have e := even_of c r
    have e' := even_of c' r'
    unfold Nx at nx
    have st : C (t + 1) = C t + 2 := by omega
    obtain rfl : n = n' := by unfold RA at r r'; omega
    have g' := g' h'
    rw [st, show C t + 2 - 2 * n = C t - 2 * n + 2 by ring] at g'
    exact i (A1 a b s1.1 s1.2 s2.1 s2.2 (by omega) (g h) g')
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RA at r; unfold RB at r'; omega
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    have r' := toV k' b (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RA at r; unfold RV at r'; omega
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', -⟩ := toA k' b (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RA at r'; unfold RB at r; omega
  · obtain ⟨n, r, -, g⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', -, g'⟩ := toB ok k' b.1 b.2 (t + 1) z hp'
    obtain rfl : n = n' := by unfold RB at r r'; omega
    have g' := g' h'
    rw [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by push_cast; rfl] at g'
    exact i (B1 a.1 a.2 b.1 b.2 s1.1 s1.2 s2.1 s2.2 nx (g h) g')
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    have r' := toV k' b (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RB at r; unfold RV at r'; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toA k' b (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RA at r'; unfold RV at r; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 (t + 1) z hp'
    clear i kk c c' h hp h' hp'; unfold Nx at nx; unfold RB at r'; unfold RV at r; omega
  · clear s1 s2 hp hp' ok
    unfold Nx at nx
    rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at a <;> try omega
    rcases k' with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q' <;> simp only [Fr.ty] at b <;> try omega
    fin_cases q <;> fin_cases q' <;> first | exact kk rfl | (clear i kk; simp only [Ng] at h h'; omega)

theorem fS1B (ok : CodeOK N f C) {k k' : Fr N f} (kk : k ≠ k') {t : ℕ} (ht : t < N + 101 + f) {z : ℤ} (h : Ng C k t z) (h' : Ng C k' t (z + 1)) : False := by
  have hp := ng_np k t z h
  have hp' := ng_np k' t (z + 1) h'
  have c := (ok.c t ht).2
  have i := Fr.ne kk
  have ev : Ev (C t) := by unfold Ev; omega
  have s1 := k.v2_le
  have s2 := k'.v2_le
  rcases fam k with a | a | a <;> rcases fam k' with b | b | b
  · obtain ⟨n, r, -, g⟩ := toA k a t z hp
    obtain ⟨n', r', -, g'⟩ := toA k' b t (z + 1) hp'
    have e := even_of c r
    obtain rfl : n = n' := by unfold RA at r r'; omega
    exact i (A2 a b s1.1 s1.2 s2.1 s2.2 (by omega) (g h) (g' h'))
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RA at r; unfold RB at r'; omega
  · obtain ⟨n, r, -⟩ := toA k a t z hp
    have r' := toV k' b t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RA at r; unfold RV at r'; omega
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', -⟩ := toA k' b t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RA at r'; unfold RB at r; omega
  · obtain ⟨n, r, -, g⟩ := toB ok k a.1 a.2 t z hp
    obtain ⟨n', r', -, g'⟩ := toB ok k' b.1 b.2 t (z + 1) hp'
    obtain rfl : n = n' := by unfold RB at r r'; omega
    have g' := g' h'
    rw [show z + 1 - n = z - n + 1 by ring] at g'
    exact i (B2 a.1 a.2 b.1 b.2 s1.1 s1.2 s2.1 s2.2 ev (g h) g')
  · obtain ⟨n, r, -⟩ := toB ok k a.1 a.2 t z hp
    have r' := toV k' b t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RB at r; unfold RV at r'; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toA k' b t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RA at r'; unfold RV at r; omega
  · have r := toV k a t z hp
    obtain ⟨n', r', -⟩ := toB ok k' b.1 b.2 t (z + 1) hp'
    clear i kk c ev h hp h' hp'; unfold RB at r'; unfold RV at r; omega
  · clear ev s1 s2 hp hp' ok
    rcases k with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q <;> simp only [Fr.ty] at a <;> try omega
    rcases k' with ⟨z0, s⟩ | z0 | z0 | ⟨t0, s⟩ | i0 | i0 | q' <;> simp only [Fr.ty] at b <;> try omega
    fin_cases q <;> fin_cases q' <;> first | exact kk rfl | (clear i kk; simp only [Ng] at h h'; omega)

end PL.N2.Ex

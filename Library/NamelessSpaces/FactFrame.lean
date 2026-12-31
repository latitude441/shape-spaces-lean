/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FactLattice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the frame caps of the large hosts in Section 4.1. Written from the Lean proof.

A frame cap is a function alpha (x - p)(x - q) + beta (z - p')(z - q') + c on the columns x and the rows z, written as an affine function in x, x^2, z and z^2. There are three kinds that depend on a row, three kinds that depend on a column, and three single caps. At an integer z the factor (z - p')(z - q') is an integer from a short list if it is small. So the condition that the cap is <= 0 leaves a short list of rows, and for each of them an interval for x with integer or half integer ends. This interval is written with the code of x (Cod.le and the lemmas after it). The three single caps have c = -64, and the squares give the bounds of a box.
For a column that is not an integer the cap uses the column itself and its two neighbours, so it is negative at this column and at two rows only.

=== STATEMENTS
* sD : The cap with the centre between i and i + 1 and the row j is <= 0 only in the row j for i - 1 <= x <= i + 2 and in the rows j - 1 and j + 1 for i <= x <= i + 1; it is negative only inside these intervals.
* sX : The cap with the centre i and the row j is <= 0 only in the row j for i - 2 <= x <= i + 2 and in the rows j - 1 and j + 1 for i - 1 <= x <= i + 1; it is negative only inside these intervals.
* sE : The cap at a column x between its neighbours l and r and at the rows j and j + 1 is <= 0 at the columns only at l, x and r in the rows j and j + 1 and at x in the rows j - 1 and j + 2; it is negative only at x in the rows j and j + 1, and it is negative there.
* sL : A single cap with the constant -64 is <= 0 only in an explicit box around its centre and is negative only inside this box.
-/

/-! # Nameless spaces: fact frame

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

/-- `α (x - p)(x - q) + β (z - p')(z - q') + c` at the cell `(x, z)` -/
noncomputable def qd (α p q β p' q' c : ℝ) : Pl →ᵃ[ℝ] ℝ := af α (-(α * (p + q))) β (-(β * (p' + q'))) (α * (p * q) + β * (p' * q') + c)

theorem qd_apply (α p q β p' q' c x z : ℝ) : qd α p q β p' q' c ((x, x ^ 2), (z, z ^ 2)) = α * ((x - p) * (x - q)) + β * ((z - p') * (z - q')) + c := by
  unfold qd; rw [af_apply]; ring

/-- the caps with the names `D`, `D'`, `X`, `X'`, `E`, `L₁`, `L₂`, `L₃` in [MF, Table "caps with integer zeros"] -/
noncomputable def cD (i j : ℤ) := qd (1 / 2) i (i + 1) 1 j j (-1)

noncomputable def cD' (i j : ℤ) := qd 1 i i (1 / 2) j (j + 1) (-1)

noncomputable def cX (i j : ℤ) := qd (1 / 3) i i 1 j j (-4 / 3)

noncomputable def cX' (i j : ℤ) := qd 1 i i (1 / 3) j j (-4 / 3)

noncomputable def cE (l x r : ℝ) (j : ℤ) := qd (1 / ((x - l) * (r - x))) l r (1 / 2) j (j + 1) 0

noncomputable def cL1 (i j : ℤ) := qd 15 i i 1 j j (-64)

noncomputable def cL2 (i j : ℤ) := qd 15 i i 4 j j (-256)

noncomputable def cL3 (i j : ℤ) := qd 1 i i 15 j j (-64)

/-- the names of the frame caps: the seven types of Table `tab:frame`. The row of type 1 is `z + 1`, of type 2 `z + 1`, of type 3 `z + 2`; the column of type 4 has the number `t + 1`; the integer of type 5 is `i + 1`, of type 6 `i + 2` -/
inductive Fr (N f : ℕ)
  | a (z : Fin (N + 99)) (s : Fin 3)
  | b (z : Fin (N + 98))
  | c (z : Fin (N + 97))
  | d (t : Fin (N + 99 + f)) (s : Fin 3)
  | e (i : Fin (N + 98))
  | g (i : Fin (N + 97))
  | l (q : Fin 3)

deriving Fintype

/-- the numbers `n(z)` and `m(x)`, the second one as a function of the code `⌊x⌋ + ⌈x⌉` of `x` -/
def nn (N : ℕ) (z : ℤ) : ℤ := if (N : ℤ) + 57 ≤ z ∧ z ≤ N + 97 then N + 60 else N

def mm (N : ℕ) (e : ℤ) : ℤ := if 2 * ((N : ℤ) - 3) ≤ e ∧ e ≤ 2 * (N + 37) then N + 60 else N

theorem nn_cases (N : ℕ) (z : ℤ) : (nn N z = N + 60 ∧ (N : ℤ) + 57 ≤ z ∧ z ≤ N + 97) ∨ (nn N z = N ∧ (z < N + 57 ∨ (N : ℤ) + 97 < z)) := by
  unfold nn; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · right; refine ⟨rfl, ?_⟩; omega

theorem mm_cases (N : ℕ) (e : ℤ) : (mm N e = N + 60 ∧ 2 * ((N : ℤ) - 3) ≤ e ∧ e ≤ 2 * (N + 37)) ∨ (mm N e = N ∧ (e < 2 * ((N : ℤ) - 3) ∨ 2 * ((N : ℤ) + 37) < e)) := by
  unfold mm; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · right; refine ⟨rfl, ?_⟩; omega

variable {N f : ℕ}

/-- the frame cap `k`, for the columns `x 0 < x 1 < ...` with the codes `C 0, C 1, ...`; `N = N₁ = M₁` -/
noncomputable def fcap (x : ℕ → ℝ) (C : ℕ → ℤ) : Fr N f → Pl →ᵃ[ℝ] ℝ
  | .a z s => cD (nn N (z + 1) + 1 + 4 * s + 2 * ((z + 1) % 2)) (z + 1)
  | .b z => cD' (nn N (z + 1) + 15 + 3 * ((z + 1) % 3)) (z + 1)
  | .c z => cX' (nn N (z + 2) + 24 + 3 * ((z + 2) % 4)) (z + 2)
  | .d t s => cE (x t) (x (t + 1)) (x (t + 2)) (mm N (C (t + 1)) + 1 + 4 * s + 2 * ((t + 1) % 2))
  | .e i => cD (i + 1) (mm N (2 * (i + 1)) + 15 + 3 * ((i + 1) % 3))
  | .g i => cX (i + 2) (mm N (2 * (i + 2)) + 24 + 3 * ((i + 2) % 4))
  | .l 0 => cL1 (N + 40) (N + 45)
  | .l 1 => cL2 (N + 48) (N + 45)
  | .l 2 => cL3 (N + 47) (N + 56)

/-- where the cap can be `≤ 0`, at the column number `t` with the code `C t` and the row `z` -/
def Np (C : ℕ → ℤ) : Fr N f → ℕ → ℤ → Prop
  | .a z0 s, t, z => let i := nn N (z0 + 1) + 1 + 4 * s + 2 * ((z0 + 1) % 2); (z = z0 + 1 ∧ 2 * i - 2 ≤ C t ∧ C t ≤ 2 * i + 4) ∨ ((z = z0 ∨ z = z0 + 2) ∧ 2 * i ≤ C t ∧ C t ≤ 2 * i + 2)
  | .b z0, t, z => let i := nn N (z0 + 1) + 15 + 3 * ((z0 + 1) % 3); ((z = z0 + 1 ∨ z = z0 + 2) ∧ 2 * i - 2 ≤ C t ∧ C t ≤ 2 * i + 2) ∨ ((z = z0 ∨ z = z0 + 3) ∧ C t = 2 * i)
  | .c z0, t, z => let i := nn N (z0 + 2) + 24 + 3 * ((z0 + 2) % 4); (z = z0 + 2 ∧ 2 * i - 3 ≤ C t ∧ C t ≤ 2 * i + 3) ∨ ((z = z0 + 1 ∨ z = z0 + 3) ∧ 2 * i - 2 ≤ C t ∧ C t ≤ 2 * i + 2) ∨ ((z = z0 ∨ z = z0 + 4) ∧ C t = 2 * i)
  | .d t0 s, t, z => let j := mm N (C (t0 + 1)) + 1 + 4 * s + 2 * ((t0 + 1) % 2); ((z = j ∨ z = j + 1) ∧ ((t : ℤ) = t0 ∨ (t : ℤ) = t0 + 1 ∨ (t : ℤ) = t0 + 2)) ∨ ((z = j - 1 ∨ z = j + 2) ∧ (t : ℤ) = t0 + 1)
  | .e i, t, z => let j := mm N (2 * (i + 1)) + 15 + 3 * ((i + 1) % 3); (z = j ∧ 2 * i ≤ C t ∧ C t ≤ 2 * i + 6) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i + 2 ≤ C t ∧ C t ≤ 2 * i + 4)
  | .g i, t, z => let j := mm N (2 * (i + 2)) + 24 + 3 * ((i + 2) % 4); (z = j ∧ 2 * i ≤ C t ∧ C t ≤ 2 * i + 8) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i + 2 ≤ C t ∧ C t ≤ 2 * i + 6)
  | .l 0, t, z => 2 * (N : ℤ) + 75 ≤ C t ∧ C t ≤ 2 * N + 85 ∧ (N : ℤ) + 37 ≤ z ∧ z ≤ N + 53
  | .l 1, t, z => 2 * (N : ℤ) + 87 ≤ C t ∧ C t ≤ 2 * N + 105 ∧ (N : ℤ) + 37 ≤ z ∧ z ≤ N + 53
  | .l 2, t, z => 2 * (N : ℤ) + 78 ≤ C t ∧ C t ≤ 2 * N + 110 ∧ (N : ℤ) + 54 ≤ z ∧ z ≤ N + 58

/-- where the cap can be `< 0` -/
def Ng (C : ℕ → ℤ) : Fr N f → ℕ → ℤ → Prop
  | .a z0 s, t, z => let i := nn N (z0 + 1) + 1 + 4 * s + 2 * ((z0 + 1) % 2); (z = z0 + 1 ∧ 2 * i - 2 < C t ∧ C t < 2 * i + 4) ∨ ((z = z0 ∨ z = z0 + 2) ∧ 2 * i < C t ∧ C t < 2 * i + 2)
  | .b z0, t, z => let i := nn N (z0 + 1) + 15 + 3 * ((z0 + 1) % 3); (z = z0 + 1 ∨ z = z0 + 2) ∧ 2 * i - 2 < C t ∧ C t < 2 * i + 2
  | .c z0, t, z => let i := nn N (z0 + 2) + 24 + 3 * ((z0 + 2) % 4); (z = z0 + 2 ∧ 2 * i - 3 ≤ C t ∧ C t ≤ 2 * i + 3) ∨ ((z = z0 + 1 ∨ z = z0 + 3) ∧ 2 * i - 2 < C t ∧ C t < 2 * i + 2)
  | .d t0 s, t, z => let j := mm N (C (t0 + 1)) + 1 + 4 * s + 2 * ((t0 + 1) % 2); (z = j ∨ z = j + 1) ∧ (t : ℤ) = t0 + 1
  | .e i, t, z => let j := mm N (2 * (i + 1)) + 15 + 3 * ((i + 1) % 3); (z = j ∧ 2 * i < C t ∧ C t < 2 * i + 6) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i + 2 < C t ∧ C t < 2 * i + 4)
  | .g i, t, z => let j := mm N (2 * (i + 2)) + 24 + 3 * ((i + 2) % 4); (z = j ∧ 2 * i < C t ∧ C t < 2 * i + 8) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i + 2 < C t ∧ C t < 2 * i + 6)
  | .l 0, t, z => 2 * (N : ℤ) + 75 ≤ C t ∧ C t ≤ 2 * N + 85 ∧ (N : ℤ) + 38 ≤ z ∧ z ≤ N + 52
  | .l 1, t, z => 2 * (N : ℤ) + 87 ≤ C t ∧ C t ≤ 2 * N + 105 ∧ (N : ℤ) + 38 ≤ z ∧ z ≤ N + 52
  | .l 2, t, z => 2 * (N : ℤ) + 78 < C t ∧ C t < 2 * N + 110 ∧ (N : ℤ) + 54 ≤ z ∧ z ≤ N + 58

/-! ### Signs -/
/-- `e = ⌊x⌋ + ⌈x⌉` -/
def Cod (x : ℝ) (e : ℤ) : Prop := (∃ k : ℤ, x = k ∧ e = 2 * k) ∨ ∃ p : ℤ, (p : ℝ) < x ∧ x < p + 1 ∧ e = 2 * p + 1

section

variable {x : ℝ} {e : ℤ} (h : Cod x e) (i : ℤ)

include h

theorem Cod.le : (i : ℝ) ≤ x ↔ 2 * i ≤ e := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨p, h1, h2, rfl⟩
  · rw [Int.cast_le]; omega
  · constructor
    · intro h; have : (i : ℝ) < (p + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this; omega
    · intro h; have : (i : ℝ) ≤ p := Int.cast_le.2 (by omega)
      linarith

theorem Cod.ge : x ≤ (i : ℝ) ↔ e ≤ 2 * i := by
  rcases h with ⟨k, rfl, rfl⟩ | ⟨p, h1, h2, rfl⟩
  · rw [Int.cast_le]; omega
  · constructor
    · intro h; have : (p : ℝ) < i := by linarith
      have := Int.cast_lt.1 this; omega
    · intro h; have : ((p + 1 : ℤ) : ℝ) ≤ i := Int.cast_le.2 (by omega)
      push_cast at this; linarith

theorem Cod.lt : (i : ℝ) < x ↔ 2 * i < e := by rw [← not_le, h.ge, not_le]

theorem Cod.gt : x < (i : ℝ) ↔ e < 2 * i := by rw [← not_le, h.le, not_le]

end

/-- the squares of an integer: `v` is in a list or `v²` is large -/
theorem zc (z j : ℤ) : z = j ∨ (z = j - 1 ∨ z = j + 1) ∨ (z = j - 2 ∨ z = j + 2) ∨ (9 : ℝ) ≤ ((z : ℝ) - j) ^ 2 := by
  by_cases h : z = j ∨ (z = j - 1 ∨ z = j + 1) ∨ (z = j - 2 ∨ z = j + 2)
  · tauto
  · right; right; right
    have : 3 ≤ |z - j| := by
      rcases abs_cases (z - j) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega
    have h2 : (3 : ℝ) ≤ |(z : ℝ) - j| := by exact_mod_cast this
    rw [← sq_abs]; nlinarith

section

variable {x : ℝ} {e : ℤ} (h : Cod x e) (i j z : ℤ)

include h

theorem sD : (cD i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → (z = j ∧ 2 * i - 2 ≤ e ∧ e ≤ 2 * i + 4) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i ≤ e ∧ e ≤ 2 * i + 2)) ∧
    (cD i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → (z = j ∧ 2 * i - 2 < e ∧ e < 2 * i + 4) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i < e ∧ e < 2 * i + 2)) := by
  unfold cD
  rw [qd_apply]
  have a1 := h.le (i - 1); have a2 := h.ge (i + 2); have a3 := h.le i; have a4 := h.ge (i + 1)
  have b1 := h.lt (i - 1); have b2 := h.gt (i + 2); have b3 := h.lt i; have b4 := h.gt (i + 1)
  push_cast at a1 a2 a3 a4 b1 b2 b3 b4
  have sq := sq_nonneg (x - i - 1 / 2)
  rcases zc z j with rfl | hz | hz | hz
  · constructor <;> intro q <;> left <;> refine ⟨rfl, ?_⟩
    · have c1 : (i : ℝ) - 1 ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 2 := by nlinarith
      have := a1.1 c1; have := a2.1 c2; omega
    · have c1 : (i : ℝ) - 1 < x := by nlinarith
      have c2 : x < (i : ℝ) + 2 := by nlinarith
      have := b1.1 c1; have := b2.1 c2; omega
  · have e1 : ((z : ℝ) - j) * (z - j) = 1 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]
    constructor <;> intro q <;> right <;> refine ⟨hz, ?_⟩
    · have c1 : (i : ℝ) ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 1 := by nlinarith
      have := a3.1 c1; have := a4.1 c2; omega
    · have c1 : (i : ℝ) < x := by nlinarith
      have c2 : x < (i : ℝ) + 1 := by nlinarith
      have := b3.1 c1; have := b4.1 c2; omega
  · have e1 : ((z : ℝ) - j) * (z - j) = 4 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]; constructor <;> intro q <;> exfalso <;> nlinarith
  · constructor <;> intro q <;> exfalso <;> nlinarith

theorem sD' : (cD' i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → ((z = j ∨ z = j + 1) ∧ 2 * i - 2 ≤ e ∧ e ≤ 2 * i + 2) ∨ ((z = j - 1 ∨ z = j + 2) ∧ e = 2 * i)) ∧
    (cD' i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → (z = j ∨ z = j + 1) ∧ 2 * i - 2 < e ∧ e < 2 * i + 2) := by
  unfold cD'
  rw [qd_apply]
  have a1 := h.le (i - 1); have a2 := h.ge (i + 1); have a3 := h.le i; have a4 := h.ge i
  have b1 := h.lt (i - 1); have b2 := h.gt (i + 1)
  push_cast at a1 a2 a3 a4 b1 b2
  have sq := sq_nonneg (x - i)
  by_cases h1 : z = j ∨ z = j + 1
  · have e1 : ((z : ℝ) - j) * (z - (j + 1)) = 0 := by rcases h1 with rfl | rfl <;> push_cast <;> ring
    rw [e1]
    constructor <;> intro q
    · left; refine ⟨h1, ?_⟩
      have c1 : (i : ℝ) - 1 ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 1 := by nlinarith
      have := a1.1 c1; have := a2.1 c2; omega
    · refine ⟨h1, ?_⟩
      have c1 : (i : ℝ) - 1 < x := by nlinarith
      have c2 : x < (i : ℝ) + 1 := by nlinarith
      have := b1.1 c1; have := b2.1 c2; omega
  · by_cases h2 : z = j - 1 ∨ z = j + 2
    · have e1 : ((z : ℝ) - j) * (z - (j + 1)) = 2 := by rcases h2 with rfl | rfl <;> push_cast <;> ring
      rw [e1]
      constructor <;> intro q
      · right; refine ⟨h2, ?_⟩
        have z0 : (x - i) ^ 2 = 0 := by nlinarith
        have z1 : x - i = 0 := by simpa using z0
        have := a3.1 (by linarith); have := a4.1 (by linarith); omega
      · exfalso; nlinarith
    · have : (6 : ℝ) ≤ ((z : ℝ) - j) * (z - (j + 1)) := by
        have : 6 ≤ (z - j) * (z - (j + 1)) := by
          rcases lt_or_ge z j with q | q
          · nlinarith [show z - j ≤ -2 by omega]
          · nlinarith [show 3 ≤ z - j by omega]
        exact_mod_cast this
      constructor <;> intro q <;> exfalso <;> nlinarith

theorem sX : (cX i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → (z = j ∧ 2 * i - 4 ≤ e ∧ e ≤ 2 * i + 4) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i - 2 ≤ e ∧ e ≤ 2 * i + 2)) ∧
    (cX i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → (z = j ∧ 2 * i - 4 < e ∧ e < 2 * i + 4) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i - 2 < e ∧ e < 2 * i + 2)) := by
  unfold cX
  rw [qd_apply]
  have a1 := h.le (i - 2); have a2 := h.ge (i + 2); have a3 := h.le (i - 1); have a4 := h.ge (i + 1)
  have b1 := h.lt (i - 2); have b2 := h.gt (i + 2); have b3 := h.lt (i - 1); have b4 := h.gt (i + 1)
  push_cast at a1 a2 a3 a4 b1 b2 b3 b4
  have sq := sq_nonneg (x - i)
  rcases zc z j with rfl | hz | hz | hz
  · constructor <;> intro q <;> left <;> refine ⟨rfl, ?_⟩
    · have c1 : (i : ℝ) - 2 ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 2 := by nlinarith
      have := a1.1 c1; have := a2.1 c2; omega
    · have c1 : (i : ℝ) - 2 < x := by nlinarith
      have c2 : x < (i : ℝ) + 2 := by nlinarith
      have := b1.1 c1; have := b2.1 c2; omega
  · have e1 : ((z : ℝ) - j) * (z - j) = 1 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]
    constructor <;> intro q <;> right <;> refine ⟨hz, ?_⟩
    · have c1 : (i : ℝ) - 1 ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 1 := by nlinarith
      have := a3.1 c1; have := a4.1 c2; omega
    · have c1 : (i : ℝ) - 1 < x := by nlinarith
      have c2 : x < (i : ℝ) + 1 := by nlinarith
      have := b3.1 c1; have := b4.1 c2; omega
  · have e1 : ((z : ℝ) - j) * (z - j) = 4 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]; constructor <;> intro q <;> exfalso <;> nlinarith
  · constructor <;> intro q <;> exfalso <;> nlinarith

theorem sX' : (cX' i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → (z = j ∧ 2 * i - 3 ≤ e ∧ e ≤ 2 * i + 3) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i - 2 ≤ e ∧ e ≤ 2 * i + 2) ∨ ((z = j - 2 ∨ z = j + 2) ∧ e = 2 * i)) ∧
    (cX' i j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → (z = j ∧ 2 * i - 3 ≤ e ∧ e ≤ 2 * i + 3) ∨ ((z = j - 1 ∨ z = j + 1) ∧ 2 * i - 2 < e ∧ e < 2 * i + 2)) := by
  unfold cX'
  rw [qd_apply]
  have a1 := h.lt (i - 2); have a2 := h.gt (i + 2); have a3 := h.le (i - 1); have a4 := h.ge (i + 1)
  have b1 := h.le i; have b2 := h.ge i; have b3 := h.lt (i - 1); have b4 := h.gt (i + 1)
  push_cast at a1 a2 a3 a4 b1 b2 b3 b4
  have sq := sq_nonneg (x - i)
  rcases zc z j with rfl | hz | hz | hz
  · have k : 1 * ((x - i) * (x - i)) + 1 / 3 * (((z : ℝ) - z) * (z - z)) + -4 / 3 ≤ 0 → 2 * i - 3 ≤ e ∧ e ≤ 2 * i + 3 := fun q => by
      have c1 : (i : ℝ) - 2 < x := by nlinarith
      have c2 : x < (i : ℝ) + 2 := by nlinarith
      have := a1.1 c1; have := a2.1 c2; omega
    exact ⟨fun q => Or.inl ⟨rfl, k q⟩, fun q => Or.inl ⟨rfl, k q.le⟩⟩
  · have e1 : ((z : ℝ) - j) * (z - j) = 1 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]
    constructor <;> intro q <;> right
    · left; refine ⟨hz, ?_⟩
      have c1 : (i : ℝ) - 1 ≤ x := by nlinarith
      have c2 : x ≤ (i : ℝ) + 1 := by nlinarith
      have := a3.1 c1; have := a4.1 c2; omega
    · refine ⟨hz, ?_⟩
      have c1 : (i : ℝ) - 1 < x := by nlinarith
      have c2 : x < (i : ℝ) + 1 := by nlinarith
      have := b3.1 c1; have := b4.1 c2; omega
  · have e1 : ((z : ℝ) - j) * (z - j) = 4 := by rcases hz with rfl | rfl <;> push_cast <;> ring
    rw [e1]
    constructor <;> intro q
    · right; right; refine ⟨hz, ?_⟩
      have z0 : (x - i) ^ 2 = 0 := by nlinarith
      have z1 : x - i = 0 := by simpa using z0
      have := b1.1 (by linarith); have := b2.1 (by linarith); omega
    · exfalso; nlinarith
  · constructor <;> intro q <;> exfalso <;> nlinarith

theorem sL (α β : ℝ) (α0 : 0 < α) (β0 : 0 < β) (w v : ℕ) (hw : 64 ≤ α * w ^ 2) (hv : 64 ≤ β * v ^ 2) : (qd α i i β j j (-64) ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → 2 * i - 2 * w ≤ e ∧ e ≤ 2 * i + 2 * w ∧ j - v ≤ z ∧ z ≤ j + v) ∧
    (qd α i i β j j (-64) ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → 2 * i - 2 * w < e ∧ e < 2 * i + 2 * w ∧ j - v < z ∧ z < j + v) ∧
    (64 < α * w ^ 2 → qd α i i β j j (-64) ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → 2 * i - 2 * w < e ∧ e < 2 * i + 2 * w) := by
  rw [qd_apply]
  have a1 := h.le (i - w); have a2 := h.ge (i + w)
  have b1 := h.lt (i - w); have b2 := h.gt (i + w)
  push_cast at a1 a2 b1 b2
  have s1 := mul_nonneg α0.le (sq_nonneg (x - i))
  have s2 := mul_nonneg β0.le (sq_nonneg ((z : ℝ) - j))
  refine ⟨fun q => ?_, fun q => ?_, fun w1 q => ?_⟩
  · have c1 : (x - i) ^ 2 ≤ (w : ℝ) ^ 2 := le_of_mul_le_mul_left (a := α) (by nlinarith) α0
    have c2 : ((z : ℝ) - j) ^ 2 ≤ (v : ℝ) ^ 2 := le_of_mul_le_mul_left (a := β) (by nlinarith) β0
    have d1 := abs_le.1 (abs_le_of_sq_le_sq c1 (Nat.cast_nonneg _))
    have d2 := abs_le.1 (abs_le_of_sq_le_sq c2 (Nat.cast_nonneg _))
    have e1 := a1.1 (by linarith)
    have e2 := a2.1 (by linarith)
    have e3 : ((j - v : ℤ) : ℝ) ≤ z := by push_cast; linarith
    have e4 : (z : ℝ) ≤ ((j + v : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_le.1 e3; have := Int.cast_le.1 e4; omega
  · have c1 : (x - i) ^ 2 < (w : ℝ) ^ 2 := lt_of_mul_lt_mul_left (a := α) (by nlinarith) α0.le
    have c2 : ((z : ℝ) - j) ^ 2 < (v : ℝ) ^ 2 := lt_of_mul_lt_mul_left (a := β) (by nlinarith) β0.le
    have d1 := abs_lt.1 (abs_lt_of_sq_lt_sq c1 (Nat.cast_nonneg _))
    have d2 := abs_lt.1 (abs_lt_of_sq_lt_sq c2 (Nat.cast_nonneg _))
    have e1 := b1.1 (by linarith)
    have e2 := b2.1 (by linarith)
    have e3 : ((j - v : ℤ) : ℝ) < z := by push_cast; linarith
    have e4 : (z : ℝ) < ((j + v : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 e3; have := Int.cast_lt.1 e4; omega
  · have c1 : (x - i) ^ 2 < (w : ℝ) ^ 2 := lt_of_mul_lt_mul_left (a := α) (by nlinarith) α0.le
    have d1 := abs_lt.1 (abs_lt_of_sq_lt_sq c1 (Nat.cast_nonneg _))
    exact ⟨by have := b1.1 (by linarith); omega, by have := b2.1 (by linarith); omega⟩

end

/-- the signs of the cap at a column that is not an integer -/
theorem sE {l x r y : ℝ} (h1 : l < x) (h2 : x < r) (j z : ℤ) (hy : y = l ∨ y = x ∨ y = r ∨ y < l ∨ r < y) :
    (cE l x r j ((y, y ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) ≤ 0 → ((z = j ∨ z = j + 1) ∧ (y = l ∨ y = x ∨ y = r)) ∨ ((z = j - 1 ∨ z = j + 2) ∧ y = x)) ∧
    (cE l x r j ((y, y ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0 → (z = j ∨ z = j + 1) ∧ y = x) ∧
    ((z = j ∨ z = j + 1) → cE l x r j ((x, x ^ 2), ((z : ℝ), (z : ℝ) ^ 2)) < 0) := by
  unfold cE
  rw [qd_apply, qd_apply]
  have p : 0 < (x - l) * (r - x) := mul_pos (by linarith) (by linarith)
  have p' : 0 < 1 / ((x - l) * (r - x)) := one_div_pos.2 p
  have ex : 1 / ((x - l) * (r - x)) * ((x - l) * (x - r)) = -1 := by field_simp; ring
  have q0 : (0 : ℝ) ≤ ((z : ℝ) - j) * (z - (j + 1)) := by
    have : 0 ≤ (z - j) * (z - (j + 1)) := by
      rcases lt_or_ge z j with q | q
      · nlinarith
      · rcases q.eq_or_lt with rfl | q
        · simp
        · nlinarith [show 1 ≤ z - j by omega]
    exact_mod_cast this
  have qz : (z = j ∨ z = j + 1) ∨ (z = j - 1 ∨ z = j + 2) ∨ (6 : ℝ) ≤ ((z : ℝ) - j) * (z - (j + 1)) := by
    by_cases h1 : z = j ∨ z = j + 1
    · exact Or.inl h1
    · by_cases h2 : z = j - 1 ∨ z = j + 2
      · exact Or.inr (Or.inl h2)
      · right; right
        have : 6 ≤ (z - j) * (z - (j + 1)) := by
          rcases lt_or_ge z j with q | q
          · nlinarith [show z - j ≤ -2 by omega]
          · nlinarith [show 3 ≤ z - j by omega]
        exact_mod_cast this
  have z1 : (z = j ∨ z = j + 1) → ((z : ℝ) - j) * (z - (j + 1)) = 0 := by rintro (rfl | rfl) <;> push_cast <;> ring
  have z2 : (z = j - 1 ∨ z = j + 2) → ((z : ℝ) - j) * (z - (j + 1)) = 2 := by rintro (rfl | rfl) <;> push_cast <;> ring
  refine ⟨?_, ?_, fun h => by rw [ex, z1 h]; norm_num⟩
  · intro q
    rcases hy with rfl | rfl | rfl | hy | hy
    · rw [sub_self, zero_mul, mul_zero] at q
      rcases qz with a | a | a
      · exact Or.inl ⟨a, Or.inl rfl⟩
      · rw [z2 a] at q; norm_num at q
      · linarith
    · rw [ex] at q
      rcases qz with a | a | a
      · exact Or.inl ⟨a, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨a, rfl⟩
      · linarith
    · rw [sub_self, mul_zero, mul_zero] at q
      rcases qz with a | a | a
      · exact Or.inl ⟨a, Or.inr (Or.inr rfl)⟩
      · rw [z2 a] at q; norm_num at q
      · linarith
    · have : 0 < 1 / ((x - l) * (r - x)) * ((y - l) * (y - r)) := mul_pos p' (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      linarith
    · have : 0 < 1 / ((x - l) * (r - x)) * ((y - l) * (y - r)) := mul_pos p' (mul_pos (by linarith) (by linarith))
      linarith
  · intro q
    rcases hy with rfl | rfl | rfl | hy | hy
    · rw [sub_self, zero_mul, mul_zero] at q; linarith
    · rw [ex] at q
      rcases qz with a | a | a
      · exact ⟨a, rfl⟩
      · rw [z2 a] at q; norm_num at q
      · linarith
    · rw [sub_self, mul_zero, mul_zero] at q; linarith
    · have : 0 < 1 / ((x - l) * (r - x)) * ((y - l) * (y - r)) := mul_pos p' (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      linarith
    · have : 0 < 1 / ((x - l) * (r - x)) * ((y - l) * (y - r)) := mul_pos p' (mul_pos (by linarith) (by linarith))
      linarith

/-! ### (S0) and (S1) as statements on integers -/
/-- the codes of the columns: a column that is not an integer has a place `≡ 3` or `7` modulo 12 and is less than `N - 6`; a column and the next one have no integer between them -/
structure CodeOK (N f : ℕ) (C : ℕ → ℤ) : Prop where
  c : ∀ t, t < N + 101 + f → 0 ≤ C t ∧ (C t % 2 = 0 ∨ (C t % 2 = 1 ∧ (C t / 2 % 12 = 3 ∨ C t / 2 % 12 = 7) ∧ C t < 2 * N - 12))
  n : ∀ t, t + 1 < N + 101 + f → C t ≤ C (t + 1) ∧ C (t + 1) ≤ 2 * (C t / 2) + 2 ∧ (C t % 2 = 0 → C t < C (t + 1))

end PL.N2.Ex

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetGeneric.Family

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

ONE EXPLICIT WINDOW FOR ANY LIST OF PINS. Rows -8, .., 8. For each pin j a number u j and two caps with the centre column u j: Y+ = K (x-u)^2 + (z+7)(z-a),   Y- = (11/10) K (x-u)^2 + (z-7)(z+b),   5/2 <= a, b <= 8/3, and seven columns: u and u +- sqrt(c/K) for the numbers c at which Y+ and Y- have exact zero cells in the rows -7, -6, -5 and 7, 6, 5. Border columns -5, 5. Further vectors W o = (x^2-1) + (z^2-18) + g1 x + g2 (x^2-1) + g3 z with small g. `exp_win`: these data are a window (`Win`) if each W o is >= 0 at the pins with constant zeros, each W o is 0 at four pins in general position, and condition (6) holds.
In a column of the pin j the values of its two caps in the row z are c + (z+7)(z-a) and (11/10) c + (z-7)(z+b); for each of the 7 numbers c and each row their signs do not depend on a, b in [5/2, 8/3] (`tabp`, `tabm`: linear in a, b). In the rows -4..4 one of the two is < 0 (`cover`), so a valid cell has |z| >= 5 or a border column, and there all W are > 0. The caps of the other pins are > 0 because K gap^2 >= 400. Y+ is known from (u,-7), (u +- d, -6), (u+d', -5), Y- in the same way. Over the column u the two caps are 0 along two lines through the pin (0-set of Y+ : Z + (7-a) z - 7 a = 0), which gives the pin.

Notes on the statements. All fields of `Win` are proved for all real K, gap, a, b in the ranges; `lat` = condition (6) stays a hypothesis here. The rows are the integers -8..8 only: the tables are 7 x 17 linear inequalities checked by linarith, no search. No cited theorem.

=== STATEMENTS
* Dc, Ex, cl : The explicit window: rows -8, .., 8, border columns -5 and 5, and for each pin j a number u_j, two caps with the centre column u_j and seven columns at u_j and near it. The signs of the two caps in all rows at these seven columns do not depend on the parameters a, b in [5/2, 8/3] (`tabp`, `tabm`), and in the rows -4, .., 4 one of the two caps is negative (`cover`).
-/

/-! # Facet generic: caps

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (gvec Inc1 PG sv sv_pt sv_reg sv_cl T_A T_B T_C)

namespace PT4.Fb

open PT4.Fv (E5)

/-- the seven numbers c -/
noncomputable def cc (a b : ℝ) : Fin 7 → ℝ := ![6 + a, (6 + b) * 10 / 11, 0, (6 + b) * 10 / 11, 6 + a, (5 + b) * 20 / 11, (5 + a) * 2]

def sg7 : Fin 7 → ℝ := ![-1, -1, 0, 1, 1, 1, 1]

/-- the seven offsets -/
noncomputable def ofs (K a b : ℝ) (i : Fin 7) : ℝ := sg7 i * √(cc a b i / K)

/-- the allowed numbers -/
def Rg (a : ℝ) : Prop := 5 / 2 ≤ a ∧ a ≤ 8 / 3

theorem cc_bd {a b : ℝ} (ha : Rg a) (hb : Rg b) (i : Fin 7) : 0 ≤ cc a b i ∧ cc a b i ≤ 16 := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  fin_cases i <;> simp [cc] <;> (try constructor) <;> linarith

theorem ofs_sq {K a b : ℝ} (hK : 0 < K) (ha : Rg a) (hb : Rg b) (i : Fin 7) : K * ofs K a b i ^ 2 = cc a b i := by
  have h := (cc_bd ha hb i).1
  have e : K * ofs K a b i ^ 2 = sg7 i ^ 2 * cc a b i := by
    unfold ofs; rw [mul_pow, Real.sq_sqrt (div_nonneg h hK.le)]; field_simp
  rw [e]
  fin_cases i <;> simp [sg7, cc]

theorem ofs_mono {K a b : ℝ} (hK : 0 < K) (ha : Rg a) (hb : Rg b) : StrictMono (ofs K a b) := by
  have h := fun i => (cc_bd ha hb i).1
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have sq : ∀ i j, cc a b i < cc a b j → √(cc a b i / K) < √(cc a b j / K) := fun i j k => Real.sqrt_lt_sqrt (div_nonneg (h i) hK.le) (div_lt_div_of_pos_right k hK)
  have ps : ∀ i, 0 < cc a b i → 0 < √(cc a b i / K) := fun i k => Real.sqrt_pos.2 (div_pos k hK)
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · have := sq 1 0 (by simp [cc]; linarith); simp [ofs, sg7]; exact this
  · have := ps 1 (by simp [cc]; linarith); simp [ofs, sg7]; simpa using this
  · have := ps 3 (by simp [cc]; linarith); simp [ofs, sg7]; simpa using this
  · have := sq 3 4 (by simp [cc]; linarith); simp [ofs, sg7]; exact this
  · have := sq 4 5 (by simp [cc]; linarith); simp [ofs, sg7]; exact this
  · have := sq 5 6 (by simp [cc]; linarith); simp [ofs, sg7]; exact this

/-- the value of Y+ and Y- at a cell of its own columns, in the row -8 + r -/
noncomputable def vp (a b : ℝ) (i : Fin 7) (r : ℕ) : ℝ := cc a b i + (-8 + (r : ℝ) + 7) * (-8 + (r : ℝ) - a)

/-- the caps -/
noncomputable def Dc {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) : Fin m × Bool → Ell
  | (j, true) => { la := K, mu := 1, c := u j, d := (a j - 7) / 2, rho := ((a j + 7) / 2) ^ 2 }
  | (j, false) => { la := 11 / 10 * K, mu := 1, c := u j, d := (7 - b j) / 2, rho := ((b j + 7) / 2) ^ 2 }

theorem Dp_T {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) (j : Fin m) (p q : ℝ × ℝ) : T p q (Dc K u a b (j, true)).vec = K * (p.2 - 2 * u j * p.1 + u j ^ 2) + (q.2 + (7 - a j) * q.1 - 7 * a j) := by
  rw [PT4.Fk.T_ell]; simp only [Dc]; ring

theorem Dm_T {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) (j : Fin m) (p q : ℝ × ℝ) : T p q (Dc K u a b (j, false)).vec = 11 / 10 * K * (p.2 - 2 * u j * p.1 + u j ^ 2) + (q.2 - (7 - b j) * q.1 - 7 * b j) := by
  rw [PT4.Fk.T_ell]; simp only [Dc]; ring

/-- the numbers of one window -/
structure Ex {m : ℕ} (K γ : ℝ) (u a b : Fin m → ℝ) : Prop where
  γ0 : 0 < γ
  γ1 : γ ≤ 1
  K1 : 400 ≤ K * γ ^ 2
  gap : ∀ i j, i < j → u i + γ ≤ u j
  ub : ∀ j, |u j| ≤ 3 / 2
  ra : ∀ j, Rg (a j)
  rb : ∀ j, Rg (b j)

/-- the inner columns -/
noncomputable def cx {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) (t : Fin (7 * m)) : ℝ :=
  u ⟨t / 7, by omega⟩ + ofs K (a ⟨t / 7, by omega⟩) (b ⟨t / 7, by omega⟩) ⟨t % 7, by omega⟩

/-- all columns -/
noncomputable abbrev cl {m : ℕ} (K : ℝ) (u a b : Fin m → ℝ) : ℕ → ℝ := bx (-5) 5 (cx K u a b)

section one

variable {m : ℕ} {K γ : ℝ} {u a b : Fin m → ℝ}

theorem cl_in (j : Fin m) (i : Fin 7) : cl K u a b (7 * j + i + 1) = u j + ofs K (a j) (b j) i := by
  have := j.2; have := i.2
  have e1 : (7 * (j : ℕ) + i + 1 - 1) / 7 = j := by omega
  have e2 : (7 * (j : ℕ) + i + 1 - 1) % 7 = i := by omega
  unfold cl bx
  rw [ite_eq_right (by omega), dite_eq_left (by omega : 7 * (j : ℕ) + i + 1 - 1 < 7 * m)]
  unfold cx
  simp only [e1, e2]

theorem cl_cases {t : ℕ} (ht : t < 7 * m + 2) : (t = 0 ∧ cl K u a b t = -5) ∨ (t = 7 * m + 1 ∧ cl K u a b t = 5) ∨ ∃ (j : Fin m) (i : Fin 7), t = 7 * j + i + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · exact Or.inl ⟨rfl, rfl⟩
  · by_cases k : t = 7 * m + 1
    · right; left
      refine ⟨k, ?_⟩
      unfold cl bx
      rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    · right; right
      exact ⟨⟨(t - 1) / 7, by omega⟩, ⟨(t - 1) % 7, by omega⟩, by show t = 7 * ((t - 1) / 7) + (t - 1) % 7 + 1; omega⟩

theorem Ex.K0 (E : Ex K γ u a b) : 400 ≤ K := by
  have := E.K1; have := E.γ0; have := E.γ1
  have : γ ^ 2 ≤ 1 := by nlinarith
  have : 0 < γ ^ 2 := by positivity
  nlinarith

theorem Ex.ofs_le (E : Ex K γ u a b) (j : Fin m) (i : Fin 7) : |ofs K (a j) (b j) i| ≤ γ / 5 := by
  have K0 := E.K0
  have h := ofs_sq (by linarith) (E.ra j) (E.rb j) i
  have h2 := (cc_bd (E.ra j) (E.rb j) i).2
  have := E.K1; have g0 := E.γ0
  suffices q : ofs K (a j) (b j) i ^ 2 ≤ (γ / 5) ^ 2 from abs_le_of_sq_le_sq q (by linarith)
  have : K * ofs K (a j) (b j) i ^ 2 ≤ K * (γ / 5) ^ 2 := by rw [h]; nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

theorem Ex.rng (E : Ex K γ u a b) (t : Fin (7 * m)) : |cx K u a b t| ≤ 2 := by
  unfold cx
  have h1 := abs_le.1 (E.ub ⟨(t : ℕ) / 7, by omega⟩)
  have h2 := abs_le.1 (E.ofs_le ⟨(t : ℕ) / 7, by omega⟩ ⟨(t : ℕ) % 7, by omega⟩)
  have := E.γ1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem low_p {a z : ℝ} (ha : Rg a) : -24 ≤ (z + 7) * (z - a) := by
  obtain ⟨a1, a2⟩ := ha
  nlinarith [sq_nonneg (z - (a - 7) / 2)]

theorem low_m {b z : ℝ} (hb : Rg b) : -24 ≤ (z - 7) * (z + b) := by
  obtain ⟨a1, a2⟩ := hb
  nlinarith [sq_nonneg (z - (7 - b) / 2)]

end one

end PT4.Fb

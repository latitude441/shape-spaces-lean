/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.WinDefs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A window for all dimensions whose caps and columns are regular over Q: the words.
WORDS. g = `A.ρ`, R = 105 g^2, m = i + 1, e = +1 for i /= 1 and -1 for i = 1. On the cap i of the pin j put t = ka (x - u)/m - 21 g and n = e (z - v) + R. The cap is al t^2 + be t + n^2 - k n - (1/25) sum_l slp i l s_l,  al = (5 k - 8)/42, be = (k - 10)/42.
For each k it is 0 at the cells (t, n) = (0, 0), (-3, 1), (4, 2) of the level 0 and (-1/5, 0) of the level l + 2 = i; the second roots of the rows 1 and 2 are t = 3 - be/al and t = -4 - be/al. k = `kp` is the number for which the cap is 0 at the pin (x = u, X = u^2, z = v, Z = v^2 + D, s = s_j). By the choice R = 105 g^2 it is linear in D: k = 2 (R^2 + D - S/25 - 84 g^2 + 5 g)/(R + g), S = sum_l slp i l s_j l. `Par` has a larger ka.
Definitions only.

Notes on the statements. No cited theorem.

=== STATEMENTS
* kp, ycap, mcol, Par, ParEx, OneWin : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Definitions of a window whose caps and columns are regular over Q: the number `kp` of a cap, which is linear in the height of its pin, the caps `ycap`, the columns `mcol`, the window list, the numerical conditions `Par`, and the statements `ParEx` and `OneWin`. Nothing is proved.
-/

/-! # Facet family dim: win defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm.W

export PT4.Dm.W (Dat)

export PT4.Dm.W (Inc)

export PT4.Dm.W (Tab)

end PT4.Fdm.W

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

open PT4.Dim.Lay (slp lnk)

/-- the row that the caps start from -/
noncomputable def Rr (g : ℝ) : ℝ := 105 * g ^ 2

/-- the side from which the cap i comes -/
def sgn {r : ℕ} (i : Fin (r + 2)) : ℝ := if (i : ℕ) = 1 then -1 else 1

/-- the number of the conic -/
noncomputable def kp {r : ℕ} {J : Type} (d : Pd r J) (g D : ℝ) (j : J) (i : Fin (r + 2)) : ℝ :=
  2 * (Rr g ^ 2 + D - (∑ l, slp r i l * d.s j l) / 25 - 84 * g ^ 2 + 5 * g) / (Rr g + g)

noncomputable def al (k : ℝ) : ℝ := (5 * k - 8) / 42

noncomputable def be (k : ℝ) : ℝ := (k - 10) / 42

/-- the cap i of the pin j; D = height - v^2 -/
noncomputable def ycap {r : ℕ} {J : Type} (d : Pd r J) (ka g : ℝ) (D : ℝ) (j : J) (i : Fin (r + 2)) : FF r :=
  (![al (kp d g D j i) * ((ka / ((i : ℝ) + 1)) ^ 2 * (d.u j : ℝ) ^ 2 + 42 * g * (ka / ((i : ℝ) + 1)) * d.u j + 441 * g ^ 2) - be (kp d g D j i) * (ka / ((i : ℝ) + 1) * d.u j + 21 * g)
        + (d.v j : ℝ) ^ 2 - sgn i * (2 * Rr g - kp d g D j i) * d.v j + Rr g ^ 2 - kp d g D j i * Rr g,
      al (kp d g D j i) * (-2 * (ka / ((i : ℝ) + 1)) ^ 2 * d.u j - 42 * g * (ka / ((i : ℝ) + 1))) + be (kp d g D j i) * (ka / ((i : ℝ) + 1)),
      al (kp d g D j i) * (ka / ((i : ℝ) + 1)) ^ 2, -2 * (d.v j : ℝ) + sgn i * (2 * Rr g - kp d g D j i), 1], fun l => -(slp r i l) / 25)

/-- the quotient be/al; the maximum keeps it continuous for all k -/
noncomputable def rr (κ : ℝ) : ℝ := (κ - 10) / max (5 * κ - 8) 1

/-- the places t of the six rim cells: k = 0, 1, 2, 5 are fixed, k = 3, 4 move with the height -/
noncomputable def of6 (κ : ℝ) (k : Fin 6) : ℝ := if (k : ℕ) = 0 then 0 else if (k : ℕ) = 1 then -3 else if (k : ℕ) = 2 then 4 else if (k : ℕ) = 3 then 3 - rr κ else if (k : ℕ) = 4 then -4 - rr κ else -(1 / 5)

/-- THE COLUMNS of the pin j -/
noncomputable def mcol {r : ℕ} {J : Type} (d : Pd r J) (ka g : ℝ) (D : ℝ) (j : J) (i : Fin (r + 2)) (k : Fin 6) : ℝ :=
  d.u j + ((i : ℝ) + 1) * (21 * g + of6 (kp d g D j i) k) / ka

section

variable {r nb : ℕ} {J C : Type}

/-- all columns of the window; D j = height of the pin j minus v^2 -/
noncomputable def cval (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) : Fin (2 * A.hh + 1) ⊕ (J × Fin (r + 2) × Fin 6) → ℝ
  | .inl i => (i : ℝ) - A.hh
  | .inr x => mcol d A.ka A.ρ (D x.1) x.1 x.2.1 x.2.2

/-- the columns in increasing order -/
noncomputable def fw (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (t : ℕ) : ℝ := if h : t < nb then cval d A D (A.e ⟨t, h⟩) else 0

/-- the caps and the vectors of the facet -/
noncomputable def wL (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (g : C → FF r) : Kp r J ⊕ C → FF r :=
  Sum.elim (Sum.elim (fun p => ycap d A.ka A.ρ (D p.1) p.1 p.2) fun p => lnk (A.M p) p.1) g

noncomputable def wv (d : Pd r J) (A : Dat r J nb) (D : J → ℝ) (g : C → FF r) : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C) → FF r :=
  (gbase nb (2 * A.hh + 1) (fw d A D) (gw A) (fun e : Empty => e.elim) fun _ _ => True).vec (wL d A D g)

/-- the window list of the vectors g: the heights are those of g -/
noncomputable def wl (d : Pd r J) (q : J → C) (A : Dat r J nb) (g : C → FF r) : Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ C) → FF r := wv d A (dg d q g) g

end

/-- the numbers of the caps are large, each against those before it: Δ, W, B; then ρ; then ka; then the places of the linking caps; then the box -/
structure Par {r nb : ℕ} {J : Type} (d : Pd r J) (A : Dat r J nb) (W Δ B : ℕ) : Prop where
  W1 : 1 ≤ W
  bu : ∀ j, |d.u j| ≤ B
  bv : ∀ j, |d.v j| ≤ B
  hρ : 2000 * (r + 3) ^ 2 * (Δ + W + B + 1) ≤ A.ρ
  hka : 2000000 * (r + 3) ^ 4 * A.ρ ^ 4 ≤ A.ka
  hM : ∀ p, (A.ka : ℤ) ≤ A.M p
  sepM : ∀ p p', p ≠ p' → 5 ≤ |A.M p - A.M p'|
  hh1 : 10 * A.ka ≤ A.hh
  hh2 : ∀ p, A.M p + 10 ≤ A.hh
  mono : ∀ D : J → ℝ, Hts Δ D → StrictMono fun t : Fin nb => cval d A D (A.e t)

/-- the numbers of the caps exist -/
def ParEx (r : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (d : Pd r J), (∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) → (∀ j i, 0 < d.s j i ∧ d.s j i < 1) → ∀ W Δ : ℕ, 1 ≤ W → ∃ (nb B : ℕ) (A : Dat r J nb), Par d A W Δ B

/-- an open dense set of thin stars, near each of which ALL stars have one window lattice -/
def OneWin (r : ℕ) : Prop :=
  ∀ (I V J : Type) [Fintype I] [Fintype V] [Fintype J] (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 : EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (W Δ B nb : ℕ) (A : Dat r J nb),
    Pins d q → Par d A W Δ B → InnP W (-pf θ h0) → ∀ inc : V → I → Prop, Inc inc →
    ∀ w : (I → EV (r + 5)) → V → EV (r + 5), (∀ (P : I → EV (r + 5)) (δ : I → ℝ), w (fun e => P e + δ e • h0) = w P) → Continuous w →
    ∀ (c : (I → EV (r + 5)) → I → ℝ) (P0 : I → EV (r + 5)), (∀ᶠ P in 𝓝 P0, ContinuousAt c P) → (∀ᶠ P in 𝓝 (thn h0 c P0), Star h0 P ∧ Verts h0 P (w P) inc) →
    ∀ G0 : I → EV (r + 5), OC θ h0 d q W Δ (w (thn h0 c P0)) (thn h0 c P0) G0 → ∀ N : Set (I → EV (r + 5)), IsOpen N → P0 ∈ N →
      ∃ P1 ∈ N, ∃ G : I → EV (r + 5), (∀ e a, ∃ t : ℚ, G e a = t) ∧ ∀ᶠ P' in 𝓝 P1, ∀ᶠ P in 𝓝 (thn h0 c P'),
        (Star h0 P ∧ Verts h0 P (w P) inc) ∧ OC θ h0 d q W Δ (w P) P G ∧ SameL (wl d q A (cf θ (w P) P G)) (wl d q A (cf θ (w (thn h0 c P')) (thn h0 c P') G))

end PT4.Fdm.W

/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockLayout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_integers_host. Part 1 (`plane`, `pres_ex`): the vectors of the sides span a space V of dimension 5 that contains the vectors of the caps, V is the space of the sums of an affine function on one plane and one on a second plane, and F_{σ,∅} is, up to a positive factor, the evaluation at the vertex pair σ of A' × B'. Part 2 (`st_integers`): each frame cap gives a sum f + g, not the zero function, that is zero at the integer zeros of its table. The caps D, X give one number ρ with e_{i-1} + e_{i+1} = ρ e_i, e_i = a_{i+1} - a_i; D', X' give ρ' for B'. The caps L₁, L₂ in the same rows give ρ² = ρ + 2 with ρ ≠ -1, so ρ = 2; L₃ gives ρ' = 2. So a_k = a_0 + k e_0 + (k(k-1)/2)(e_1 - e_0) with a_0, a_1, a_2 not on a line, and the affine bijection that takes these three points to pt(0), pt(1), pt(2) takes a_k to pt(k) for all k. The same holds for b_k.

st_arith. A chord cap 𝖧[ξ₁, ξ₂ | ξ₃, ξ₄] says that the lines q₁q₂ and q₃q₄ through the vertices with these names are parallel. The three home caps of x_i put the vertices with the names P + x_i and P + 4 + x_i at pt(P + ξ) and pt(P + 4 + ξ), and the cyclic order gives 0 < ξ < 1; put x'_i = ξ. The two copy caps of a copy p + x_i put its vertex on two lines through pt(p + x'_i), so it is there. A sum cap gives x'_a + x'_b = x'_c + g. A square cap gives (2 + ς')² + (-2 + ϱ')² = (14 + χ')(ς' + ϱ'). So x' solves Σ, and x' = x(y') for a point y' of S. All columns that are not integers are home columns or copies. In Lean: `add_core` (rigidity of the pattern with the columns of the window: `dw_solve` for the home columns and the equations, `dw_add` for the columns k₀ + m_a + θ_a) and `rgW` (only the outer cells are used: a zero of a cap is an outer cell, and each row has three outer cells).

st_lock. Part 1: two convex polygons A', B' present the forms F_{σ,∅} at the outer cells (`pres_ex`). Part 2: an affine change puts the integer vertices at pt(k) (`st_integers`). Part 3: A' is the polygon of the columns of a point y' (`rgW`). So there is a linear bijection Ψ: 𝓕 → V with F_{σ,∅} ∘ Ψ = (positive) ev_σ at the outer cells for y'. Part 4: each vector of 𝒢 is Ψ(e) + Σ b_i s_i* in one way. For the vector of 1 - s_j write Ψ(h_j) + Σ a_{ji} s_i*. The forms F_{σ,{j}} give a_{jj} < 0. The first linking cap l_{m,j} is zero at (m ± 2, b₀), (m, b₀ ± 2) at the levels without j and at (m ± 1, b₀), (m, b₀ ± 1) at the levels with j; so h_j is in the span of 1 and f = (x - m)² + (z - b₀)² - 4, and the second one gives the same for m' ≠ m. So h_j is a positive constant, and with the level {i,j} a_{ji} = 0 for i ≠ j. `c2_of` gives its condition from (C2)).

Definitions. `PB`: THE BASE HOST of the paper for the point y of S. `nP`: The number of the columns. `capN`: The names of the caps of the base host. `FV`: The forms F_{σ,∅} on the space V of the sides.

=== STATEMENTS
* host_tab : The vectors of the sides and the caps are in V, and dim V = 5
* st_integers_host : STEP "INTEGER POINTS" (label st:integers) for the list of the paper. Note: `Pres B G a b Φ` says: a and b are the vertices of convex polygons in their cyclic order (`Poly`), Φ writes the vectors of V as sums of two affine functions, and G t c is a positive multiple of the value at (a t, b c) for each outer cell. The first part of the statement gives such polygons; the second part is the step for each such pair. "the vertex a_k with the name of the integer column k" is a t with `col .. t = k`; ℓ₀ = N₁ + 100, and all rows c = 0, .., M₁ + 100 are integers. No cited theorem, no table, one proof for all types and all numbers.
* st_arith : STEP "THE POINT y'" (label st:arith). Note: The hypothesis `ha`, `hb` is the normalization a_k = pt(k), b_k = pt(k) of the paper, for a pair A', B' as in `st_integers_host`. "name by name": `col .. t` is the column with the number t in the order of the columns, and the order of the names does not depend on y. No cited theorem, no table, one proof for all types.
* st_lock : THE LOCK (label st:lock). Note: `c1` is (C1), `c2` is (C2) with the linking caps (x - m)² + (z - b₀)² - 4 + 3 s_i for two integers m ≠ m' and the valid pairs of the paper (`C2W`). (2) `hv`, `hz` are the assumption of the paper that the valid pairs and the zeros of 𝒰 do not depend on y; for the sides, the caps, s_i and 1 - s_i this is proved. the sides `.v`, `.u`, the caps `.cap` of 𝒞(y'), s_j (`.p`) and 1 - s_j (`.q`). (4) `(PB .. y').A t c` is the evaluation at the cell with the names (t,c) for y'. (5) The list 𝒰 can also be infinite here. No cited theorem, no table, one proof for all types and all numbers.
-/

/-! # Marked facet steps: lock steps

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PaperM

open PT4.Dim (Base F5 FF Ix TL)

open PT4.Dim.K (Mx plane ok_valid)

open PT4.Red (Poly T)

open PT4.Arith (mm col pt Ell Ix0)

open PT4.Per (XF)

open PT4.Gf (ES)

section

variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn] {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}

/-- THE BASE HOST of the paper for the point y of S -/
noncomputable abbrev PB (E : ES I K R) (x : Y → I → ℝ) (vm : Wn → I) (mw : Wn → ℤ) (H N : ℕ) (y : Y) :=
  HB (Np I K R H N) (Mp I K R Wn H) (colP E x vm mw H N) (capP E x vm mw H N) (kz I K R H) (bz I K R Wn H) H y

/-- the number of the columns -/
noncomputable abbrev nP (E : ES I K R) (Wn : Type) [Fintype Wn] (H N : ℕ) : ℕ := Np I K R H N + Fintype.card (Nw (Dw Wn E H N) Wn) + 100 + 1

/-- the names of the caps of the base host -/
abbrev capN (E : ES I K R) (Wn : Type) [Fintype Wn] (H N : ℕ) : Type :=
  ((PT4.Gf.Qc' I K R ⊕ R) ⊕ Wn × Bool) ⊕ {d : Ix0 // d.Ok (Np I K R H N) (Mp I K R Wn H) (Fintype.card (Nw (Dw Wn E H N) Wn))}

variable {Λu : Type} {r : ℕ} {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G] {N : ℕ}
  {g : Ix (nP E Wn H N) (mm (Mp I K R Wn H)) (capN E Wn H N) r Λu → G} {F : ZMod (nP E Wn H N) → ZMod (mm (Mp I K R Wn H)) → Finset (Fin r) → Dual ℝ G}

/-- the forms F_{σ,∅} on the space V of the sides -/
noncomputable abbrev FV {n m : ℕ} {κ : Type} (g : Ix n m κ r Λu → G) (F : ZMod n → ZMod m → Finset (Fin r) → Dual ℝ G) (t : ZMod n) (c : ZMod m) : Dual ℝ (Mx g) := (F t c ∅).comp (Mx g).subtype

/-- the vectors of the sides and the caps are in V, and dim V = 5 -/
theorem host_tab (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F) :
    finrank ℝ (Mx g) = 5 ∧ ∃ v u w, Tab (PB E x vm mw H N y) v u w (FV g F) := by
  have Kc := host_core h N
  have gd := goodW (Kc.sys y) (Kc.nm.card y) (host_win h N y)
  have : NeZero (mm (Mp I K R Wn H)) := ⟨by simp only [mm]; omega⟩
  obtain ⟨hd, m1, m2, m3⟩ := plane gd c1 hS
  refine ⟨hd, fun i => ⟨g (.v i), m1 i⟩, fun i => ⟨g (.u i), m2 i⟩, fun k => ⟨g (.cap k), m3 k⟩, fun t c o i => ?_, fun t c o i => ?_, fun t c o i => ?_⟩
  · have := hS.sg t c ∅ (ok_valid gd c1 o ∅) (.v i); rwa [Base.vec, PT4.Dim.TL_base] at this
  · have := hS.sg t c ∅ (ok_valid gd c1 o ∅) (.u i); rwa [Base.vec, PT4.Dim.TL_base] at this
  · have := hS.sg t c ∅ (ok_valid gd c1 o ∅) (.cap i); rwa [Base.vec, PT4.Dim.TL_base] at this

/-- STEP "INTEGER POINTS" (label st:integers) for the list of the paper.
SOURCE. "There are affine bijections of the two planes that take a_k to pt(k) for 0 ≤ k ≤ ℓ₀ and b_k to pt(k) for 0 ≤ k ≤ M." Here A' and B' are the two convex polygons that part 1 of the lock gives for a host system.
HAND PROOF. Part 1 (`plane`, `pres_ex`): the vectors of the sides span a space V of dimension 5 that contains the vectors of the caps, V is the space of the sums of an affine function on one plane and one on a second plane, and F_{σ,∅} is, up to a positive factor, the evaluation at the vertex pair σ of A' × B'.
Part 2 (`st_integers`): each frame cap gives a sum f + g, not the zero function, that is zero at the integer zeros of its table. The caps D, X give one number ρ with e_{i-1} + e_{i+1} = ρ e_i, e_i = a_{i+1} - a_i; D', X' give ρ' for B'. The caps L₁, L₂ in the same rows give ρ² = ρ + 2 with ρ ≠ -1, so ρ = 2; L₃ gives ρ' = 2.
So a_k = a_0 + k e_0 + (k(k-1)/2)(e_1 - e_0) with a_0, a_1, a_2 not on a line, and the affine bijection that takes these three points to pt(0), pt(1), pt(2) takes a_k to pt(k) for all k. The same holds for b_k.
FIDELITY. `Pres B G a b Φ` says: a and b are the vertices of convex polygons in their cyclic order (`Poly`), Φ writes the vectors of V as sums of two affine functions, and G t c is a positive multiple of the value at (a t, b c) for each outer cell. The first part of the statement gives such polygons; the second part is the step for each such pair.
"the vertex a_k with the name of the integer column k" is a t with `col .. t = k`; ℓ₀ = N₁ + 100, and all rows c = 0, .., M₁ + 100 are integers. No cited theorem, no table, one proof for all types and all numbers. -/
theorem st_integers_host (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F) :
    (∃ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ) ∧
    ∀ a b Φ, Pres (PB E x vm mw H N y) (FV g F) a b Φ → ∃ α β : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ),
      (∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → α (a t) = ((k : ℝ), (k : ℝ) ^ 2)) ∧ ∀ c, β (b c) = ((c.val : ℝ), (c.val : ℝ) ^ 2) := by
  have Kc := host_core h N
  obtain ⟨hd, v, u, w, hT⟩ := host_tab h y c1 hS
  exact ⟨pres_ex (Kc.sys y) (Kc.nm.card y) (host_win h N y) hd hT, fun a b Φ P => st_integers (Kc.sys y) (Kc.nm.card y) (host_win h N y) hT P⟩

/-- STEP "THE POINT y'" (label st:arith).
SOURCE. "From now on a_k = pt(k) and b_k = pt(k). There is a point y' ∈ S such that A' is the polygon of the columns for y', name by name."
HAND PROOF. A chord cap 𝖧[ξ₁, ξ₂ | ξ₃, ξ₄] says that the lines q₁q₂ and q₃q₄ through the vertices with these names are parallel. The three home caps of x_i put the vertices with the names P + x_i and P + 4 + x_i at pt(P + ξ) and pt(P + 4 + ξ), and the cyclic order gives 0 < ξ < 1; put x'_i = ξ.
The two copy caps of a copy p + x_i put its vertex on two lines through pt(p + x'_i), so it is there. A sum cap gives x'_a + x'_b = x'_c + g. A square cap gives (2 + ς')² + (-2 + ϱ')² = (14 + χ')(ς' + ϱ'). So x' solves Σ, and x' = x(y') for a point y' of S. All columns that are not integers are home columns or copies.
In Lean: `add_core` (rigidity of the pattern with the columns of the window: `dw_solve` for the home columns and the equations, `dw_add` for the columns k₀ + m_a + θ_a) and `rgW` (only the outer cells are used: a zero of a cap is an outer cell, and each row has three outer cells).
FIDELITY. The hypothesis `ha`, `hb` is the normalization a_k = pt(k), b_k = pt(k) of the paper, for a pair A', B' as in `st_integers_host`. "name by name": `col .. t` is the column with the number t in the order of the columns, and the order of the names does not depend on y. No cited theorem, no table, one proof for all types. -/
theorem st_arith (h : HostInput E x vm mw H) (y : Y) {L : Λu → FF r} (c1 : (PB E x vm mw H N y).C1 L) (hS : (PB E x vm mw H N y).GSys L g F)
    {a : ZMod (nP E Wn H N) → ℝ × ℝ} {b : ZMod (mm (Mp I K R Wn H)) → ℝ × ℝ} {Φ : Mx g ≃ₗ[ℝ] (Fin 5 → ℝ)} (P : Pres (PB E x vm mw H N y) (FV g F) a b Φ)
    (ha : ∀ t, ∀ k : ℕ, col (Np I K R H N) (XF (colP E x vm mw H N y)) t.val = k → a t = pt (k : ℝ)) (hb : ∀ c, b c = pt (c.val : ℝ)) :
    ∃ y' : Y, ∀ t, a t = pt (col (Np I K R H N) (XF (colP E x vm mw H N y')) t.val) := by
  obtain ⟨-, v, u, w, hT⟩ := host_tab h y c1 hS
  exact arith_core (host_core h N) (host_win h N) y hT P ha hb

/-- THE LOCK (label st:lock).
SOURCE. "For each host system there are a point y' ∈ S and a linear bijection Ψ: 𝓕_r → 𝒢 such that Ψ(a) is a positive multiple of a* for each side a, each a ∈ 𝒞(y') and each a = s_i, 1 - s_i, and such that F_{σ,J} ∘ Ψ is a positive multiple of ev_{σ,J}, for the cells of y', for all valid (σ,J)."
HAND PROOF. Part 1: two convex polygons A', B' present the forms F_{σ,∅} at the outer cells (`pres_ex`). Part 2: an affine change puts the integer vertices at pt(k) (`st_integers`). Part 3: A' is the polygon of the columns of a point y' (`rgW`). So there is a linear bijection Ψ: 𝓕 → V with F_{σ,∅} ∘ Ψ = (positive) ev_σ at the outer cells for y'.
Part 4: each vector of 𝒢 is Ψ(e) + Σ b_i s_i* in one way. For the vector of 1 - s_j write Ψ(h_j) + Σ a_{ji} s_i*. The forms F_{σ,{j}} give a_{jj} < 0. The first linking cap l_{m,j} is zero at (m ± 2, b₀), (m, b₀ ± 2) at the levels without j and at (m ± 1, b₀), (m, b₀ ± 1) at the levels with j; so h_j is in the span of 1 and f = (x - m)² + (z - b₀)² - 4, and the second one gives the same for m' ≠ m.
So h_j is a positive constant, and with the level {i,j} a_{ji} = 0 for i ≠ j. `c2_of` gives its condition from (C2)).
FIDELITY. `c1` is (C1), `c2` is (C2) with the linking caps (x - m)² + (z - b₀)² - 4 + 3 s_i for two integers m ≠ m' and the valid pairs of the paper (`C2W`). (2) `hv`, `hz` are the assumption of the paper that the valid pairs and the zeros of 𝒰 do not depend on y; for the sides, the caps, s_i and 1 - s_i this is proved. the sides `.v`, `.u`, the caps `.cap` of 𝒞(y'), s_j (`.p`) and 1 - s_j (`.q`). (4) `(PB .. y').A t c` is the evaluation at the cell with the names (t,c) for y'. (5) The list 𝒰 can also be infinite here. No cited theorem, no table, one proof for all types and all numbers. -/
theorem st_lock (h : HostInput E x vm mw H) (L : Y → Λu → FF r) (c1 : ∀ y, (PB E x vm mw H N y).C1 (L y))
    (c2 : ∀ y, C2W (Np I K R H N) (Mp I K R Wn H) (colP E x vm mw H N) (capP E x vm mw H N) (kz I K R H) (bz I K R Wn H) H (L y) y)
    (hv : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → (PB E x vm mw H N y').valid (L y') t c S)
    (hz : ∀ y y' t c S, (PB E x vm mw H N y).valid (L y) t c S → ∀ i, TL ((PB E x vm mw H N y).A t c) S (L y i) = 0 → TL ((PB E x vm mw H N y').A t c) S (L y' i) = 0)
    (y : Y) (hS : (PB E x vm mw H N y).GSys (L y) g F) :
    ∃ (y' : Y) (Ψ : FF r ≃ₗ[ℝ] G), (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Ψ ((PB E x vm mw H N y').vec (L y') i) = k • g i) ∧
      ∀ t c S, (PB E x vm mw H N y).valid (L y) t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Ψ e) = k * TL ((PB E x vm mw H N y').A t c) S e :=
  lock_core (host_core h N) (host_win h N) (by unfold bz; omega) L c1 c2 hv hz y hS

end

end PaperM

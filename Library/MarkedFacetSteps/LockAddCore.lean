/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PerClass.Lay
public import Library.PerClass.Ext

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
add_core. The centre rows of two caps differ by at least 20, and a cap is ≤ 0 only in the rows c - 8, .., c + 8 around its centre row c. So two different caps are never ≤ 0 at equal or neighbouring rows: (S0), (S1), and `sep`. The sign of a chord cap at a column X depends only on the order of X and the four columns of the cap (`chord_sign`), so it is constant in y. The sign of a cap of D at a further column: add the place of this one column to D; the new pattern has the same caps, and its signs depend on codes only (`code_w`, from the `Dat.code`). The further columns are behind all square caps. Rigidity: planar data with the conditions of the caps restrict to planar data of D; the hypothesis `solve` gives a point y' for the columns of D, and the copy caps put the further columns at their places for y' (`Add.solve`).

Definitions. `Nw`: The names: the places of the pattern and the further names. `plw`: The place of a name. `xiw`: The numbers of the columns. `cdw`: The code of a column: twice an integer, or twice the place + 1. `upw`: An old name in the new system. `Add`: THE FURTHER COLUMNS: places behind all square caps and all other places, numbers in (0,1), pairwise different with a constant order; the further caps: chord caps on named columns, with their own centre rows 10 + 20 k. `Cw`: All caps. `Dat.plus`: The pattern with the place of one further column. `frp`: The numbers with the number of one further column.

=== STATEMENTS
* cdw_lt : The order of the codes is the order of the columns
* cdw_eq : Two names with the same code, one of them old, are equal
* code_w : THE SIGNS OF THE CAPS OF THE PATTERN at all columns depend on the codes only
-/

/-! # Marked facet steps: lock add core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Per

namespace PaperM

section

variable {Q R Y W J : Type} {D : Dat Q R} {fr : Y → ℤ → ℝ} {pw : W → ℕ} {th : Y → W → ℝ}

/-- the names: the places of the pattern and the further names -/
abbrev Nw (D : Dat Q R) (W : Type) := {p // p ∈ D.S} ⊕ W

/-- the place of a name -/
def plw (D : Dat Q R) (pw : W → ℕ) : Nw D W → ℕ := Sum.elim (fun p => (p : ℕ)) pw

/-- the numbers of the columns -/
def xiw (D : Dat Q R) (fr : Y → ℤ → ℝ) (pw : W → ℕ) (th : Y → W → ℝ) (y : Y) : Nw D W → ℝ := Sum.elim (fun p => ((p : ℕ) : ℝ) + fr y (p : ℕ)) fun a => (pw a : ℝ) + th y a

/-- the code of a column: twice an integer, or twice the place + 1 -/
def cdw (D : Dat Q R) (pw : W → ℕ) : ℕ ⊕ Nw D W → ℤ := Sum.elim (fun m => 2 * (m : ℤ)) fun a => 2 * (plw D pw a : ℤ) + 1

/-- an old name in the new system -/
def upw : ℕ ⊕ {p // p ∈ D.S} → ℕ ⊕ Nw D W := Sum.map id Sum.inl

/-- THE FURTHER COLUMNS: places behind all square caps and all other places, numbers in (0,1), pairwise different with a constant order; the further caps: chord caps on named columns, with their own centre rows 10 + 20 k -/
structure Add (D : Dat Q R) (fr : Y → ℤ → ℝ) (pw : W → ℕ) (th : Y → W → ℝ) (q : J → Fin 4 → ℕ ⊕ Nw D W) (ro : J → ℕ) : Prop where
  pl : ∀ a, 4 ≤ pw a ∧ pw a < D.N1
  od : ∀ a, pw a % 12 = 3 ∨ pw a % 12 = 7
  far : ∀ a, ∀ p ∈ D.S, p < pw a
  sq : ∀ a r, D.e r + 17 < pw a
  t01 : ∀ y a, 0 < th y a ∧ th y a < 1
  ord : ∀ y y' a b, (pw a : ℝ) + th y a < pw b + th y b → (pw a : ℝ) + th y' a < pw b + th y' b
  inx : ∀ y a b, (pw a : ℝ) + th y a = pw b + th y b → a = b
  low : ∀ j, ro j < D.B
  roi : Function.Injective ro
  ron : ∀ j κ, ro j ≠ D.row κ
  ch : ∀ y j, Ch (cv (xiw D fr pw th y) (q j 0)) (cv (xiw D fr pw th y) (q j 1)) (cv (xiw D fr pw th y) (q j 2)) (cv (xiw D fr pw th y) (q j 3))
  top : ∀ y j, cv (xiw D fr pw th y) (q j 1) ≤ D.N1 - 1
  solve : ∀ (y : Y) (B : ℕ ⊕ Nw D W → ℝ × ℝ), (∀ k : ℕ, k ≤ D.N1 + 100 → B (.inl k) = pt (k : ℝ)) → (∀ p, B (.inr (.inl p)) = pt (xiw D fr pw th y (.inl p))) →
    (∀ j, ((B (q j 1)).1 - (B (q j 0)).1) * ((B (q j 3)).2 - (B (q j 2)).2) - ((B (q j 1)).2 - (B (q j 0)).2) * ((B (q j 3)).1 - (B (q j 2)).1) = 0) → ∀ a, B (.inr (.inr a)) = pt (xiw D fr pw th y (.inr a))

/-- all caps -/
noncomputable def Cw (D : Dat Q R) (fr : Y → ℤ → ℝ) (pw : W → ℕ) (th : Y → W → ℝ) (q : J → Fin 4 → ℕ ⊕ Nw D W) (ro : J → ℕ) (y : Y) : (Q ⊕ R) ⊕ J → Ell :=
  Sum.elim (D.C (fr y)) fun j => chord (cv (xiw D fr pw th y) (q j 0)) (cv (xiw D fr pw th y) (q j 1)) (cv (xiw D fr pw th y) (q j 2)) ((10 + 20 * ro j : ℕ) : ℝ)

theorem cdw_up (τ : ℕ ⊕ {p // p ∈ D.S}) : cdw D pw (upw τ) = cdx τ := by rcases τ with m | a <;> rfl

theorem cv_upw (y : Y) (τ : ℕ ⊕ {p // p ∈ D.S}) : cv (xiw D fr pw th y) (upw τ) = cv (dxi D fr y) τ := by rcases τ with m | a <;> rfl

variable {q : J → Fin 4 → ℕ ⊕ Nw D W} {ro : J → ℕ}

/-- the order of the codes is the order of the columns -/
theorem cdw_lt (V : ∀ y, D.Val (fr y)) (A : Add D fr pw th q ro) (y : Y) {s t : ℕ ⊕ Nw D W} (h : cdw D pw s < cdw D pw t) : cv (xiw D fr pw th y) s < cv (xiw D fr pw th y) t := by
  have key : ∀ a : Nw D W, (plw D pw a : ℝ) < xiw D fr pw th y a ∧ xiw D fr pw th y a < plw D pw a + 1 := by
    rintro (p | a)
    · have := (V y).f (p : ℕ)
      show ((p : ℕ) : ℝ) < (p : ℕ) + fr y (p : ℕ) ∧ ((p : ℕ) : ℝ) + fr y (p : ℕ) < (p : ℕ) + 1
      constructor <;> linarith
    · have := A.t01 y a
      show (pw a : ℝ) < pw a + th y a ∧ (pw a : ℝ) + th y a < pw a + 1
      constructor <;> linarith
  rcases s with m | a <;> rcases t with m' | b
  · have h : 2 * (m : ℤ) < 2 * (m' : ℤ) := h
    show (m : ℝ) < m'; exact_mod_cast (by omega : m < m')
  · have h : 2 * (m : ℤ) < 2 * (plw D pw b : ℤ) + 1 := h
    have : (m : ℝ) ≤ plw D pw b := by exact_mod_cast (by omega : m ≤ plw D pw b)
    show (m : ℝ) < xiw D fr pw th y b; linarith [(key b).1]
  · have h : 2 * (plw D pw a : ℤ) + 1 < 2 * (m' : ℤ) := h
    have : (plw D pw a : ℝ) + 1 ≤ m' := by exact_mod_cast (by omega : plw D pw a + 1 ≤ m')
    show xiw D fr pw th y a < m'; linarith [(key a).2]
  · have h : 2 * (plw D pw a : ℤ) + 1 < 2 * (plw D pw b : ℤ) + 1 := h
    have : (plw D pw a : ℝ) + 1 ≤ plw D pw b := by exact_mod_cast (by omega : plw D pw a + 1 ≤ plw D pw b)
    show xiw D fr pw th y a < xiw D fr pw th y b; linarith [(key a).2, (key b).1]

/-- two names with the same code, one of them old, are equal -/
theorem cdw_eq (A : Add D fr pw th q ro) {τ : ℕ ⊕ {p // p ∈ D.S}} {t : ℕ ⊕ Nw D W} (h : cdw D pw t = cdw D pw (upw τ)) : t = upw τ := by
  rcases τ with m | p <;> rcases t with m' | p' | a
  · have h : 2 * (m' : ℤ) = 2 * (m : ℤ) := h
    have : m' = m := by omega
    rw [this]; rfl
  · have h : 2 * ((p' : ℕ) : ℤ) + 1 = 2 * (m : ℤ) := h
    omega
  · have h : 2 * (pw a : ℤ) + 1 = 2 * (m : ℤ) := h
    omega
  · have h : 2 * (m' : ℤ) = 2 * ((p : ℕ) : ℤ) + 1 := h
    omega
  · have h : 2 * ((p' : ℕ) : ℤ) + 1 = 2 * ((p : ℕ) : ℤ) + 1 := h
    have : p' = p := Subtype.ext (by omega)
    rw [this]; rfl
  · have h : 2 * (pw a : ℤ) + 1 = 2 * ((p : ℕ) : ℤ) + 1 := h
    have := A.far a p p.2
    omega

theorem names_w (V : ∀ y, D.Val (fr y)) (O : D.Ok) (h4 : ∀ p ∈ D.S, 4 ≤ p) (A : Add D fr pw th q ro) : Names D.N1 (plw D pw) (xiw D fr pw th) := by
  have od : ∀ a b : Nw D W, plw D pw a = plw D pw b → a = b ∨ ∃ a' b', a = .inr a' ∧ b = .inr b' := by
    rintro (p | a) (p' | b) h
    · exact .inl (congrArg _ (Subtype.ext h))
    · exact absurd h (A.far b p p.2).ne
    · exact absurd h.symm (A.far a p' p'.2).ne
    · exact .inr ⟨a, b, rfl, rfl⟩
  have lt : ∀ y (a b : Nw D W), plw D pw a < plw D pw b → xiw D fr pw th y a < xiw D fr pw th y b := fun y a b h => cdw_lt (s := .inr a) (t := .inr b) V A y (by show 2 * (_ : ℤ) + 1 < 2 * (_ : ℤ) + 1; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | a)
    · exact ⟨h4 _ p.2, O.slt _ p.2⟩
    · exact A.pl a
  · rintro (p | a)
    · exact O.sod _ p.2
    · exact A.od a
  · rintro y (p | a)
    · have := (V y).f (p : ℕ)
      show ((p : ℕ) : ℝ) < (p : ℕ) + fr y (p : ℕ) ∧ ((p : ℕ) : ℝ) + fr y (p : ℕ) < (p : ℕ) + 1
      constructor <;> linarith
    · have := A.t01 y a
      show (pw a : ℝ) < pw a + th y a ∧ (pw a : ℝ) + th y a < pw a + 1
      constructor <;> linarith
  · intro y y' a b k
    rcases lt_trichotomy (plw D pw a) (plw D pw b) with h | h | h
    · exact lt y' a b h
    · rcases od a b h with rfl | ⟨a', b', rfl, rfl⟩
      · exact absurd k (lt_irrefl _)
      · exact A.ord y y' a' b' k
    · exact absurd k (not_lt.2 (lt y b a h).le)
  · intro y a b k
    rcases lt_trichotomy (plw D pw a) (plw D pw b) with h | h | h
    · exact absurd k (lt y a b h).ne
    · rcases od a b h with rfl | ⟨a', b', rfl, rfl⟩
      · rfl
      · exact congrArg _ (A.inx y a' b' k)
    · exact absurd k (lt y b a h).ne'

/-- the pattern with the place of one further column -/
def Dat.plus (D : Dat Q R) (p : ℕ) : Dat Q R := { D with S := insert p D.S }

theorem plus_ok (O : D.Ok) (A : Add D fr pw th q ro) (a : W) : (Dat.plus D (pw a)).Ok := by
  have cb : ∀ {y}, Cb D.N1 D.S y → Cb D.N1 (insert (pw a) D.S) y := fun h => h.imp id fun ⟨p, h1, h2⟩ => ⟨p, Finset.mem_insert_of_mem h1, h2⟩
  refine ⟨O.inj, O.low, ?_, ?_, fun q => ?_, O.o2l, O.ord, O.e3, fun r d hd => ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact (A.pl a).2
    · exact O.slt p hp
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact A.od a
    · exact O.sod p hp
  · obtain ⟨c1, c2, c3, c4⟩ := O.cd q; exact ⟨cb c1, cb c2, cb c3, cb c4⟩
  · obtain ⟨p, h1, h2⟩ := O.pm r d hd; exact ⟨p, Finset.mem_insert_of_mem h1, h2⟩
  · intro r p hp h1 h2
    rcases Finset.mem_insert.1 hp with rfl | hp
    · have := A.sq a r; have h2 : (pw a : ℤ) ≤ D.e r + 17 := h2; omega
    · exact O.sep r p hp h1 h2

/-- the numbers with the number of one further column -/
noncomputable def frp (fr : Y → ℤ → ℝ) (pw : W → ℕ) (th : Y → W → ℝ) (y : Y) (a : W) : ℤ → ℝ := Function.update (fr y) (pw a : ℤ) (th y a)

theorem frp_ne {y : Y} {a : W} {z : ℤ} (h : z ≠ pw a) : frp fr pw th y a z = fr y z := Function.update_of_ne h ..

theorem frp_vl (A : Add D fr pw th q ro) (y : Y) (a : W) {o : ℤ} (h : Cb D.N1 D.S o) : vl (frp fr pw th y a) o = vl (fr y) o := by
  rcases h with ⟨m, -, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [vl_even, vl_even]
  · rw [vl_odd, vl_odd, frp_ne (by have := A.far a p hp; omega)]

theorem frp_e (O : D.Ok) (A : Add D fr pw th q ro) (y : Y) (a : W) (r : R) {d : ℤ} (hd : d = -2 ∨ d = 2 ∨ d = 14) : frp fr pw th y a (D.e r + d) = fr y (D.e r + d) := by
  obtain ⟨p, h1, h2⟩ := O.pm r d hd
  rw [← h2, frp_ne (by have := A.far a p h1; omega)]

theorem plus_val (O : D.Ok) (V : ∀ y, D.Val (fr y)) (A : Add D fr pw th q ro) (y : Y) (a : W) : (Dat.plus D (pw a)).Val (frp fr pw th y a) := by
  have e1 : ∀ r, frp fr pw th y a (D.e r + 2) = fr y (D.e r + 2) := fun r => frp_e O A y a r (by simp)
  have e2 : ∀ r, frp fr pw th y a (D.e r + 14) = fr y (D.e r + 14) := fun r => frp_e O A y a r (by simp)
  have e3 : ∀ r, frp fr pw th y a (D.e r - 2) = fr y (D.e r - 2) := fun r => frp_e O A y a r (d := -2) (by simp)
  have W := V y
  refine ⟨fun p => ?_, fun q => ?_, fun q => ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · by_cases h : p = pw a
    · subst h; unfold frp; rw [Function.update_self]; exact A.t01 y a
    · rw [frp_ne h]; exact W.f p
  · obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    show vl _ (D.o1 q) + vl _ (D.o2 q) = vl _ (D.o3 q) + vl _ (D.o4 q)
    rw [frp_vl A y a c1, frp_vl A y a c2, frp_vl A y a c3, frp_vl A y a c4]; exact W.sum q
  · obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    show 2 * (vl _ (D.o4 q) - vl _ (D.o3 q)) ≤ vl _ (D.o2 q) - vl _ (D.o1 q)
    rw [frp_vl A y a c1, frp_vl A y a c2, frp_vl A y a c3, frp_vl A y a c4]; exact W.wid q
  · show |frp fr pw th y a (D.e r + 2) - _| < _; rw [e1]; exact W.u r
  · show |frp fr pw th y a (D.e r + 14) - _| < _; rw [e2]; exact W.w r
  · show frp fr pw th y a (D.e r - 2) = _ - frp fr pw th y a (D.e r + 2); rw [e1, e3]; exact W.m r
  · show _ + frp fr pw th y a (D.e r + 14) = _ * ((_ + frp fr pw th y a (D.e r + 2)) ^ 2 + (_ + frp fr pw th y a (D.e r - 2)) ^ 2); rw [e1, e2, e3]; exact W.q r

theorem plus_C (O : D.Ok) (A : Add D fr pw th q ro) (y : Y) (a : W) (κ : Q ⊕ R) : (Dat.plus D (pw a)).C (frp fr pw th y a) κ = D.C (fr y) κ := by
  rcases κ with q | r
  · obtain ⟨c1, c2, c3, c4⟩ := O.cd q
    show chord (vl _ (D.o1 q)) (vl _ (D.o2 q)) (vl _ (D.o3 q)) _ = chord (vl _ (D.o1 q)) (vl _ (D.o2 q)) (vl _ (D.o3 q)) _
    rw [frp_vl A y a c1, frp_vl A y a c2, frp_vl A y a c3]; rfl
  · show sqc _ (frp fr pw th y a (D.e r + 2)) (frp fr pw th y a (D.e r + 14)) _ = sqc _ (fr y (D.e r + 2)) (fr y (D.e r + 14)) _
    rw [frp_e O A y a r (by simp), frp_e O A y a r (by simp)]; rfl

/-- THE SIGNS OF THE CAPS OF THE PATTERN at all columns depend on the codes only -/
theorem code_w (O : D.Ok) (V : ∀ y, D.Val (fr y)) (A : Add D fr pw th q ro) (y : Y) (κ : Q ⊕ R) {τ : ℕ ⊕ Nw D W} (h : In D.N1 τ) (z : ℕ) :
    ((D.C (fr y) κ).F (cv (xiw D fr pw th y) τ) z < 0 ↔ D.H κ (cdw D pw τ) z) ∧ ((D.C (fr y) κ).F (cv (xiw D fr pw th y) τ) z = 0 ↔ D.Rm κ (cdw D pw τ) z) := by
  have old : ∀ σ : ℕ ⊕ {p // p ∈ D.S}, In D.N1 σ → ((D.C (fr y) κ).F (cv (xiw D fr pw th y) (upw σ)) z < 0 ↔ D.H κ (cdw D pw (upw σ)) z) ∧ ((D.C (fr y) κ).F (cv (xiw D fr pw th y) (upw σ)) z = 0 ↔ D.Rm κ (cdw D pw (upw σ)) z) := fun σ hσ => by
    rw [cv_upw, cdw_up, cv_cdx]
    exact ⟨(Dat.code O (V y)).neg κ _ (cdx_Cd hσ) z, (Dat.code O (V y)).zero κ _ (cdx_Cd hσ) z⟩
  rcases τ with m | p | a
  · exact old (.inl m) h
  · exact old (.inr p) trivial
  · have O' := plus_ok O A a
    have co := Dat.code O' (plus_val O V A y a)
    have c : Cd D.N1 (insert (pw a) D.S) (2 * (pw a : ℤ) + 1) := Or.inr ⟨pw a, Finset.mem_insert_self _ _, rfl⟩
    have e : vl (frp fr pw th y a) (2 * (pw a : ℤ) + 1) = (pw a : ℝ) + th y a := by rw [vl_odd]; unfold frp; rw [Function.update_self]; simp
    have a1 := co.neg κ _ c z
    have a2 := co.zero κ _ c z
    rw [plus_C O A, e] at a1 a2
    exact ⟨a1, a2⟩

variable [Fintype W]

/--
SOURCE.
HAND PROOF. The centre rows of two caps differ by at least 20, and a cap is ≤ 0 only in the rows c - 8, .., c + 8 around its centre row c. So two different caps are never ≤ 0 at equal or neighbouring rows: (S0), (S1), and `sep`. The sign of a chord cap at a column X depends only on the order of X and the four columns of the cap (`chord_sign`), so it is constant in y.
The sign of a cap of D at a further column: add the place of this one column to D; the new pattern has the same caps, and its signs depend on codes only (`code_w`, from the `Dat.code`). The further columns are behind all square caps.
Rigidity: planar data with the conditions of the caps restrict to planar data of D; the hypothesis `solve` gives a point y' for the columns of D, and the copy caps put the further columns at their places for y' (`Add.solve`).
FIDELITY. names with constant order, the weak system, constant signs, the box, separation, different points, rigidity. All rows and columns are those of D, no cited theorem, no table. -/
theorem add_core (O : D.Ok) (h4 : ∀ p ∈ D.S, 4 ≤ p) (V : ∀ y, D.Val (fr y)) (inj : ∀ y y', (∀ p ∈ D.S, fr y p = fr y' p) → y = y')
    (solve : ∀ A, PC D A → ∃ y, ∀ p ∈ D.S, A (2 * (p : ℤ) + 1) = pt (p + fr y p)) (A : Add D fr pw th q ro) :
    Core D.N1 D.M1 (plw D pw) (xiw D fr pw th) (Cw D fr pw th q ro) := by
  have nm := names_w V O h4 A
  have S0 : ∀ y, Sys0 D.N1 D.M1 (XF (dxi D fr y)) (D.C (fr y)) := fun y => by rw [XF_dxi]; exact Dat.sys O (V y)
  have fa := Dat.far O
  have pos : ∀ y i (τ : ℕ ⊕ Nw D W), ¬ In D.N1 τ → ∀ z : ℝ, 0 < (D.C (fr y) i).F (cv (xiw D fr pw th y) τ) z := by
    intro y i τ h z
    rcases τ with m | a
    · refine (S0 y).I1 i _ z (Or.inl ?_)
      have : ¬ m ≤ D.N1 + 100 := h
      show (D.N1 : ℝ) ≤ m
      exact_mod_cast (by omega : D.N1 ≤ m)
    · exact absurd trivial h
  have hole : ∀ y i (τ : ℕ ⊕ Nw D W) (z : ℕ), (D.C (fr y) i).F (cv (xiw D fr pw th y) τ) z < 0 → D.H i (cdw D pw τ) z := by
    intro y i τ z hh
    by_cases h : In D.N1 τ
    · exact (code_w O V A y i h z).1.1 hh
    · exact absurd (pos y i τ h z) (not_lt.2 hh.le)
  have sg := fun y j (X : ℝ) (z : ℕ) => chord_sign (X := X) (A.ch y j) (10 + 20 * ro j) z
  -- the rows of a cap
  have rowO : ∀ y i (τ : ℕ ⊕ Nw D W) (z : ℕ), (D.C (fr y) i).F (cv (xiw D fr pw th y) τ) z ≤ 0 → D.T i - 8 ≤ z ∧ (z : ℤ) ≤ D.T i + 8 := by
    intro y i τ z hh
    by_cases h : In D.N1 τ
    · rcases lt_or_eq_of_le hh with k | k
      · exact Dat.rowH ((code_w O V A y i h z).1.1 k)
      · exact Dat.rowR ((code_w O V A y i h z).2.1 k)
    · exact absurd (pos y i τ h z) (not_lt.2 hh)
  have rowN : ∀ y j (X : ℝ) (z : ℕ), (chord (cv (xiw D fr pw th y) (q j 0)) (cv (xiw D fr pw th y) (q j 1)) (cv (xiw D fr pw th y) (q j 2)) ((10 + 20 * ro j : ℕ) : ℝ)).F X z ≤ 0 → 10 + 20 * ro j ≤ z + 1 ∧ z ≤ 10 + 20 * ro j + 1 := by
    intro y j X z k
    rcases lt_or_eq_of_le k with k | k
    · rcases (sg y j X z).1.1 k with k | k <;> omega
    · rcases (sg y j X z).2.1 k with k | k <;> omega
  have row : ∀ y i (τ : ℕ ⊕ Nw D W) (z : ℕ), (Cw D fr pw th q ro y i).F (cv (xiw D fr pw th y) τ) z ≤ 0 → 10 + 20 * ((Sum.elim D.row ro i : ℕ) : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ 10 + 20 * ((Sum.elim D.row ro i : ℕ) : ℤ) + 8 := by
    rintro y (i | j) τ z hh
    · exact rowO y i τ z hh
    · have := rowN y j _ z hh
      show 10 + 20 * (ro j : ℤ) - 8 ≤ z ∧ (z : ℤ) ≤ 10 + 20 * (ro j : ℤ) + 8
      omega
  have rinj : ∀ i i' : (Q ⊕ R) ⊕ J, Sum.elim D.row ro i = Sum.elim D.row ro i' → i = i' := by
    rintro (i | j) (i' | j') h
    · exact congrArg _ (O.inj h)
    · exact absurd h.symm (A.ron j' i)
    · exact absurd h (A.ron j i')
    · exact congrArg _ (A.roi h)
  have near : ∀ y i i' (τ τ' : ℕ ⊕ Nw D W) (z z' : ℕ), (Cw D fr pw th q ro y i).F (cv (xiw D fr pw th y) τ) z ≤ 0 → (Cw D fr pw th q ro y i').F (cv (xiw D fr pw th y) τ') z' ≤ 0 → z ≤ z' + 1 → z' ≤ z + 1 → i = i' := by
    intro y i i' τ τ' z z' h h' a b
    have r := row y i τ z h; have r' := row y i' τ' z' h'
    exact rinj i i' (by omega)
  have subcol : ∀ y x, x ∈ Cols D.N1 (XF (dxi D fr y)) → x ∈ Cols D.N1 (XF (xiw D fr pw th y)) := by
    rintro y x (hx | ⟨k, h1, rfl⟩)
    · obtain ⟨a, rfl⟩ := mem_XF.1 hx
      exact Or.inl (mem_XF.2 ⟨.inl a, rfl⟩)
    · exact Or.inr ⟨k, h1, rfl⟩
  have name : ∀ y x, x ∈ Cols D.N1 (XF (xiw D fr pw th y)) → ∃ τ, x = cv (xiw D fr pw th y) τ := by
    rintro y x (hx | ⟨k, h1, rfl⟩)
    · obtain ⟨a, rfl⟩ := mem_XF.1 hx; exact ⟨.inr a, rfl⟩
    · exact ⟨.inl k, rfl⟩
  have named : ∀ y (τ : ℕ ⊕ Nw D W), cv (xiw D fr pw th y) τ ≤ D.N1 - 1 → cv (xiw D fr pw th y) τ ∈ Cols D.N1 (XF (xiw D fr pw th y)) := by
    intro y τ k
    rcases τ with n | a
    · refine Or.inr ⟨n, ?_, rfl⟩
      have : (n : ℝ) ≤ D.N1 - 1 := k
      have : (n : ℝ) < D.N1 := by linarith
      exact (by exact_mod_cast this : n < D.N1).le
    · exact Or.inl (mem_XF.2 ⟨a, rfl⟩)
  have Mb : ∀ j, 10 + 20 * ro j + 10 ≤ D.M1 := fun j => by have := A.low j; simp only [Dat.M1]; omega
  constructor
  · exact nm
  · -- the weak system
    intro y
    have S := S0 y
    refine ⟨nm.good y, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact S.ell i
      · have D := (A.ch y j).D
        have c := A.ch y j
        refine ⟨by show 0 < 1 / _; positivity, one_pos, ?_⟩
        show 0 < (_ - _) ^ 2 / 4 / _
        have : 0 < cv (xiw _ fr pw th y) (q j 1) - cv (xiw _ fr pw th y) (q j 0) := by linarith [c.a, c.b, c.c]
        positivity
    · rintro (i | j) x z hx
      · exact S.I1 i x z hx
      · rcases hx with hx | hx
        · exact ch_right (A.ch y j) (by have := A.top y j; linarith)
        · refine ch_far (A.ch y j) ?_
          have : ((10 + 20 * ro j : ℕ) : ℝ) + 2 ≤ (D.M1 : ℝ) := by exact_mod_cast (by have := Mb j; omega : 10 + 20 * ro j + 2 ≤ D.M1)
          nlinarith
    · rintro (i | j)
      · obtain ⟨x, h1, z, h2, h3⟩ := S.I2hole i
        exact ⟨x, subcol y x h1, z, h2, h3⟩
      · have c := A.ch y j
        refine ⟨cv (xiw D fr pw th y) (q j 2), named y _ (by have := A.top y j; linarith [c.b, c.c]), 10 + 20 * ro j, by have := Mb j; omega, ?_⟩
        exact (sg y j _ _).1.2 (Or.inl ⟨rfl, c.a, by linarith [c.b, c.c]⟩)
    · intro i j ne x hx z hz hh
      obtain ⟨τ, rfl⟩ := name y x hx
      exact not_le.1 fun k => ne (near y i j τ τ z z hh.le k (by omega) (by omega))
    · rintro (i | j) e he
      · exact S.I3 i e fun x hx z hz k => he x (subcol y x hx) z hz k
      · have c := A.ch y j
        have t := A.top y j
        have b := Mb j
        have c1 := c.a; have c2 := c.b; have c3 := c.c
        refine ch_I3 c e ?_ ?_ ?_ ?_
        · exact he _ (named y _ (by linarith)) (10 + 20 * ro j) (by omega) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
        · exact he _ (named y _ (by linarith)) (10 + 20 * ro j) (by omega) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
        · have := he _ (named y (q j 2) (by linarith)) (10 + 20 * ro j + 1) (by omega) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
          rw [Nat.cast_add (10 + 20 * ro j) 1, Nat.cast_one] at this; exact this
        · obtain ⟨w, hw⟩ : ∃ w, 10 + 20 * ro j = w + 1 := ⟨10 + 20 * ro j - 1, by omega⟩
          have := he _ (named y (q j 2) (by linarith)) w (by omega) ((sg y j _ _).2.2 (Or.inr ⟨Or.inr hw, Or.inl rfl⟩))
          have e1 : ((10 + 20 * ro j : ℕ) : ℝ) - 1 = w := by rw [hw]; push_cast; ring
          rw [e1]; exact this
  · -- constant signs
    intro y y' i τ z
    rcases i with i | j
    · by_cases h : In D.N1 τ
      · exact ⟨(code_w O V A y i h z).1.trans (code_w O V A y' i h z).1.symm, (code_w O V A y i h z).2.trans (code_w O V A y' i h z).2.symm⟩
      · have p := pos y i τ h z
        have p' := pos y' i τ h z
        exact ⟨⟨fun k => absurd k (not_lt.2 p.le), fun k => absurd k (not_lt.2 p'.le)⟩, ⟨fun k => absurd k p.ne', fun k => absurd k p'.ne'⟩⟩
    · show ((chord _ _ _ _).F _ z < 0 ↔ (chord _ _ _ _).F _ z < 0) ∧ ((chord _ _ _ _).F _ z = 0 ↔ (chord _ _ _ _).F _ z = 0)
      have O := nm.ordt_iff y y'
      have E := nm.eqt_iff y y'
      rw [(sg y j _ z).1, (sg y' j _ z).1, (sg y j _ z).2, (sg y' j _ z).2, O (q j 0) τ, O τ (q j 1), O (q j 2) τ, O τ (q j 3), E τ (q j 0), E τ (q j 1), E τ (q j 2), E τ (q j 3)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · -- the box
    intro y i τ z hh
    have Mz : 1 ≤ z ∧ z + 1 ≤ D.M1 := by
      have r := row y i τ z hh.le
      have l : Sum.elim D.row ro i < D.B := by
        rcases i with i | j
        · exact O.low i
        · exact A.low j
      simp only [Dat.M1]; omega
    refine ⟨?_, ?_, Mz⟩ <;> rcases i with i | j
    · obtain ⟨b1, -⟩ := fa.box i _ _ (hole y i τ z hh)
      have := cdw_lt (s := .inl 0) (t := τ) V A y (by show 2 * ((0 : ℕ) : ℤ) < _; omega)
      have this : ((0 : ℕ) : ℝ) < _ := this
      simpa using this
    · have c := A.ch y j
      have p := cv_nonneg (y := y) nm (q j 0)
      have c1 := c.a
      rcases (sg y j _ z).1.1 hh with ⟨-, k1, k2⟩ | ⟨-, k1, k2⟩ <;> linarith
    · obtain ⟨-, b2, -⟩ := fa.box i _ _ (hole y i τ z hh)
      have n1 : 1 ≤ D.N1 := by have := fa.box i _ _ (hole y i τ z hh); omega
      by_contra k
      push Not at k
      have e : cv (xiw D fr pw th y) (.inl (D.N1 - 1)) = (D.N1 : ℝ) - 1 := by show ((D.N1 - 1 : ℕ) : ℝ) = _; rw [Nat.cast_sub n1]; simp
      have c0 : cdw D pw (.inl (D.N1 - 1)) = 2 * ((D.N1 : ℤ) - 1) := by show 2 * ((D.N1 - 1 : ℕ) : ℤ) = _; omega
      rcases lt_or_eq_of_le b2 with b | b
      · have := cdw_lt (s := τ) (t := .inl (D.N1 - 1)) V A y (by rw [c0]; omega)
        rw [e] at this; linarith
      · have := cdw_eq A (τ := .inl (D.N1 - 1)) (t := τ) (by have c0' : cdw D pw (upw (.inl (D.N1 - 1) : ℕ ⊕ {p // p ∈ D.S})) = 2 * ((D.N1 : ℤ) - 1) := c0; omega)
        rw [this] at k
        have k : (D.N1 : ℝ) - 1 < cv (xiw D fr pw th y) (.inl (D.N1 - 1)) := k
        rw [e] at k; exact lt_irrefl _ k
    · have c := A.ch y j
      have t := A.top y j
      have c3 := c.c
      rcases (sg y j _ z).1.1 hh with ⟨-, k1, k2⟩ | ⟨-, k1, k2⟩ <;> linarith
  · intro y i j τ τ' z z' hh hh' a b
    exact near y i j τ τ' z z' hh.le hh'.le a b
  · intro y y' e
    refine inj y y' fun p hp => ?_
    have := e (.inl ⟨p, hp⟩)
    have this' : ((p : ℕ) : ℝ) + fr y p = (p : ℝ) + fr y' p := this
    linarith
  · -- rigidity
    intro y B hB hcv hcap
    let B0 : ℕ ⊕ {p // p ∈ D.S} → ℝ × ℝ := fun σ => B (upw σ)
    have InU : ∀ {σ : ℕ ⊕ {p // p ∈ D.S}}, In D.N1 σ → In D.N1 (upw σ : ℕ ⊕ Nw D W) := by rintro (k | a) hk <;> exact hk
    have ev : ∀ m : ℕ, byc D.S B0 (2 * (m : ℤ)) = B (.inl m) := fun m => byc_cdx B0 (.inl m)
    have od : ∀ (p : ℕ) (hp : p ∈ D.S), byc D.S B0 (2 * (p : ℤ) + 1) = B (.inr (.inl ⟨p, hp⟩)) := fun p hp => byc_cdx B0 (.inr ⟨p, hp⟩)
    have V0 : ∀ (i : Q ⊕ R) (f g : Fin 3 → ℝ), (∀ (τ : ℕ ⊕ Nw D W), ∀ z : ℕ, (D.C (fr y) i).F (cv (xiw D fr pw th y) τ) z = 0 → PT4.Arith.aff f (B τ) + PT4.Arith.aff g (pt (z : ℝ)) = 0) →
        ∀ c, Cd D.N1 D.S c → ∀ z : ℕ, D.Rm i c z → PT4.Arith.aff f (byc D.S B0 c) + PT4.Arith.aff g (pt (z : ℝ)) = 0 := by
      intro i f g h c hc z hR
      obtain ⟨τ, i1, rfl⟩ := Cd_cdx hc
      rw [byc_cdx]
      exact h (upw τ) z ((code_w O V A y i (InU i1) z).2.2 (by rw [cdw_up]; exact hR))
    -- neighbours by codes
    have nx : ∀ c, Cd D.N1 D.S c → Cd D.N1 D.S (c + 1) → ∃ u v w : ℝ, u + v * (byc D.S B0 c).1 + w * (byc D.S B0 c).2 = 0 ∧ u + v * (byc D.S B0 (c + 1)).1 + w * (byc D.S B0 (c + 1)).2 = 0 ∧
        ∀ d, Cd D.N1 D.S d → d ≠ c → d ≠ c + 1 → 0 < u + v * (byc D.S B0 d).1 + w * (byc D.S B0 d).2 := by
      intro c hc hc'
      obtain ⟨s, i1, rfl⟩ := Cd_cdx hc
      obtain ⟨t, i2, e2⟩ := Cd_cdx hc'
      have es := cdw_up (pw := pw) s; have et := cdw_up (pw := pw) t
      obtain ⟨u, v, w, h1, h2, h3⟩ := hcv (upw s) (upw t) ⟨InU i1, InU i2, cdw_lt V A y (by rw [es, et]; omega), by
        rintro r hr ⟨r1, r2⟩
        rcases lt_trichotomy (cdw D pw r) (cdw D pw (upw s)) with k | k | k
        · exact absurd r1 (not_lt.2 (cdw_lt V A y k).le)
        · rw [cdw_eq A k] at r1; exact lt_irrefl _ r1
        · rcases lt_or_eq_of_le (show cdw D pw (upw t) ≤ cdw D pw r by rw [es] at k; rw [et]; omega) with k' | k'
          · exact absurd r2 (not_lt.2 (cdw_lt V A y k').le)
          · rw [cdw_eq A k'.symm] at r2; exact lt_irrefl _ r2⟩
      refine ⟨u, v, w, by rw [byc_cdx]; exact h1, by rw [← e2, byc_cdx]; exact h2, fun d hd n1 n2 => ?_⟩
      obtain ⟨r, i3, rfl⟩ := Cd_cdx hd
      rw [byc_cdx]
      exact h3 (upw r) (InU i3) (fun e => n1 (by rw [← cdw_up (pw := pw) r, e, es])) (fun e => n2 (by rw [← cdw_up (pw := pw) r, e, et, e2]))
    have P : PC D (byc D.S B0) := by
      refine ⟨fun m hm => by rw [ev, hB m hm], ?_, ?_, ?_⟩
      · intro q
        obtain ⟨f, g, h1, h2⟩ := hcap (.inl (.inl q))
        have V0' := V0 (.inl q) f g h1
        have l := O.low (.inl q)
        obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inl q) := ⟨(D.T (.inl q)).toNat, by unfold Dat.T; omega⟩
        have hT' : T ≤ D.M1 := by unfold Dat.T at hT; simp only [Dat.M1]; omega
        have R0 : ∀ y : ℤ, y = D.o1 q ∨ y = D.o2 q → D.Rm (.inl q) y (T : ℕ) := by
          intro y h; show CR _ _ _ _ _ _ _; unfold CR; omega
        have R1 : ∀ y : ℤ, y = D.o3 q ∨ y = D.o4 q → D.Rm (.inl q) y (T + 1 : ℕ) := by
          intro y h; show CR _ _ _ _ _ _ _; unfold CR; push_cast; omega
        obtain ⟨c1, c2, c3, c4⟩ := O.cd q
        obtain ⟨p0, h0⟩ := h2 T hT'
        exact cross (V0' _ c1.cd T (R0 _ (Or.inl rfl))) (V0' _ c2.cd T (R0 _ (Or.inr rfl))) (V0' _ c3.cd (T + 1) (R1 _ (Or.inl rfl))) (V0' _ c4.cd (T + 1) (R1 _ (Or.inr rfl))) h0
      · intro r u m w hu hm hw hq
        obtain ⟨f, g, h1, h2⟩ := hcap (.inl (.inr r))
        have V0' := V0 (.inr r) f g h1
        have l := O.low (.inr r)
        have e3 := O.e3 r
        obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
        obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inr r) := ⟨(D.T (.inr r)).toNat, by unfold Dat.T; omega⟩
        have hT' : 5 ≤ T ∧ T + 7 ≤ D.M1 := by unfold Dat.T at hT; simp only [Dat.M1]; omega
        have h5 : ((T - 5 : ℕ) : ℝ) = (T : ℝ) - 5 := by rw [Nat.cast_sub hT'.1]; norm_num
        have hE : byc D.S B0 (2 * D.e r) = pt (D.e r) := by
          obtain ⟨n, hn⟩ : ∃ n : ℕ, D.e r = n := ⟨(D.e r).toNat, by omega⟩
          rw [hn, ev, hB n (by omega)]; simp
        have Rs : ∀ y z : ℤ, D.Rm (.inr r) y z ↔ QR (y - 2 * D.e r) (z - D.T (.inr r)) := fun y z => Iff.rfl
        have r1 := V0' _ c0.cd (T + 5) ((Rs _ _).2 (by unfold QR; omega))
        have r2 := V0' _ c0.cd (T - 5) ((Rs _ _).2 (by unfold QR; omega))
        have r3 := V0' _ c3.cd (T + 5) ((Rs _ _).2 (by unfold QR; omega))
        have r4 := V0' _ c1.cd (T + 7) ((Rs _ _).2 (by unfold QR; omega))
        have r5 := V0' _ c2.cd (T + 1) ((Rs _ _).2 (by unfold QR; omega))
        obtain ⟨p0, h0⟩ := h2 (T + 7) (by omega)
        rw [hE] at r1 r2
        rw [hw] at r3; rw [hu] at r4; rw [hm] at r5
        rw [h5] at r2
        push_cast at r1 r3 r4 r5 h0
        exact sq_alg hq r1 r2 r3 r4 r5 h0
      · intro p hp hp1
        have pl := O.slt p hp
        have c0 : Cd D.N1 D.S (2 * (p : ℤ)) := Or.inl ⟨p, by omega, rfl⟩
        have c1 : Cd D.N1 D.S (2 * (p : ℤ) + 1) := Or.inr ⟨p, hp, rfl⟩
        have c2 : Cd D.N1 D.S (2 * (p : ℤ) + 2) := Or.inl ⟨p + 1, by omega, by push_cast; ring⟩
        have c3 : Cd D.N1 D.S (2 * (p : ℤ) - 2) := Or.inl ⟨p - 1, by omega, by omega⟩
        have c4 : Cd D.N1 D.S (2 * (p : ℤ) + 4) := Or.inl ⟨p + 2, by omega, by push_cast; ring⟩
        constructor
        · obtain ⟨u, v, w, h1, h2, h3⟩ := nx _ c0 c1
          exact ⟨u, v, w, h1, h2, h3 _ c3 (by omega) (by omega), h3 _ c2 (by omega) (by omega)⟩
        · have e : 2 * (p : ℤ) + 1 + 1 = 2 * (p : ℤ) + 2 := by ring
          obtain ⟨u, v, w, h1, h2, h3⟩ := nx _ c1 (by rw [e]; exact c2)
          rw [e] at h2 h3
          exact ⟨u, v, w, h1, h2, h3 _ c0 (by omega) (by omega), h3 _ c4 (by omega) (by omega)⟩
    obtain ⟨y', hy'⟩ := solve _ P
    have old : ∀ p, B (.inr (.inl p)) = pt (xiw D fr pw th y' (.inl p)) := by
      rintro ⟨p, hp⟩
      rw [← od p hp]; exact hy' p hp
    refine ⟨y', ?_⟩
    have new := A.solve y' B hB old ?_
    · rintro (p | a)
      · exact old p
      · exact new a
    · intro j
      obtain ⟨f, g, h1, h2⟩ := hcap (.inr j)
      have b := Mb j
      obtain ⟨p0, h0⟩ := h2 (10 + 20 * ro j) (by omega)
      have z1 := h1 (q j 0) (10 + 20 * ro j) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
      have z2 := h1 (q j 1) (10 + 20 * ro j) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
      have z3 := h1 (q j 2) (10 + 20 * ro j + 1) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
      have z4 := h1 (q j 3) (10 + 20 * ro j + 1) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
      exact cross z1 z2 z3 z4 h0

end

end PaperM

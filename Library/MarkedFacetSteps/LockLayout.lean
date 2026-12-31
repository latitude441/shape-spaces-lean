/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockAddCore
public import Library.MarkedFacetSteps.LockCore
public import Library.FacetFamilyNameless.Wide

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
host_core. All places are ≤ 12 n̄ + 24 m̄ + 19, and the largest column of a cap is less than twice this number, so it is < N₁ = 2 (k₀ + H) + 10 + N (`dw_ok`). A planar solution of the pattern is a solution of Σ (`dw_solve`), so it belongs to a point of S. The columns k₀ + m_a + θ_a have places ≡ 3 mod 12 in [k₀ - H + 2, k₀ + H - 2], behind all others, and their copy caps are 𝖧[P + x, π + Δ | π, p + x] with π = P + ⌊Δ/3⌋ + 2, 3 (`dw_add`); the lines through pt(π) and pt(π + 1) meet at pt(p + x). Then `add_core`; more rows change nothing (`PT4.Fw.rows`).

Definitions. `HostInput`: THE INPUT of the base host: the system Σ (`E`: sum equations x_a + x_b = x_c + g, g ∈ {0,1}, and square equations) with a bijection y ↦ x(y) of S onto its solutions in (0,1)^n, near the given points; for each name a ∈ 𝓘 the unknown `vm a` with θ_a(y) = x(y)(vm a) and the integer `mw a` = m_a, divisible by 12, |m_a| + 1 < H; the numbers m_a + θ_a(y) are pairwise different and their order does not depend on y. `cbar`: The number c̄ of the caps of the arithmetic. `kz`: k₀ = 12 (n̄ + 2 m̄ + 2 H) + 3. `Np`: N₁ = 2 (k₀ + H) + 10 + N. `bz`: b₀ = M₀ + H, M₀ = 20 c̄ + 20. `Mp`: M₁ = b₀ + H + 2. `Dw`: The home columns, the columns of the equations, and their caps, with the numbers N₁ and c̄ of the paper. `pw`: The place k₀ + m_a of a column of the window. `piw`: The inner integer π = P + ⌊Δ/3⌋ + 2 or 3 of a copy cap, Δ = p - P. `qw`: The four columns of the copy cap 𝖧[P + x, π + Δ | π, p + x]. `colP`: The columns of the host: all numbers P + x_i, P + 4 + x_i, the columns of the equations, and k₀ + m_a + θ_a. `capP`: The caps of the arithmetic of the host.

=== STATEMENTS
* dw_solve : Each planar solution of the pattern is a solution of Σ
* pw_bd : The numbers of the places of the window
* dw_add : The columns and copy caps of the window
* host_core : THE LIST OF THE BASE HOST IS A FAMILY WITH THE PROPERTIES `Core`: constant names and signs, (S0), (S1), different points, and rigidity. Note: The numbers N₁, k₀, c̄, b₀, M₁, the columns, the places, the caps and the centre rows 10 + 20 k are those of the paper. The names are the places of the home columns and of the columns of the equations, and the names a of the window. `sl_iff` shows that Σ is the system of the paper. No cited theorem, no table.
* host_win : The caps of the arithmetic are positive in the window
-/

/-! # Marked facet steps: lock layout

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Per

namespace PaperM

section

variable {I K R Wn Y : Type} [Fintype I] [Fintype K] [Fintype R] [Fintype Wn]

/-- THE INPUT of the base host: the system Σ (`E`: sum equations x_a + x_b = x_c + g, g ∈ {0,1}, and square equations) with a bijection y ↦ x(y) of S onto its solutions in (0,1)^n, near the given points; for each name a ∈ 𝓘 the unknown `vm a`
with θ_a(y) = x(y)(vm a) and the integer `mw a` = m_a, divisible by 12, |m_a| + 1 < H; the numbers m_a + θ_a(y) are pairwise different and their order does not depend on y -/
structure HostInput (E : ES I K R) (x : Y → I → ℝ) (vm : Wn → I) (mw : Wn → ℤ) (H : ℕ) : Prop where
  ok : E.Ok
  sl : ∀ y, E.Sl (x y)
  nr : ∀ y, E.Nr (x y)
  inj : Function.Injective x
  all : ∀ v, E.Sl v → ∃ y, x y = v
  hH : 0 < H
  dvd : ∀ a, 12 ∣ mw a
  bd : ∀ a, |mw a| + 1 < H
  ne : ∀ y a b, (mw a : ℝ) + x y (vm a) = mw b + x y (vm b) → a = b
  ord : ∀ y y' a b, (mw a : ℝ) + x y (vm a) < mw b + x y (vm b) → (mw a : ℝ) + x y' (vm a) < mw b + x y' (vm b)

variable (I K R Wn) in
/-- the number c̄ of the caps of the arithmetic -/
def cbar : ℕ := Fintype.card (Qc' I K R ⊕ R) + 2 * Fintype.card Wn

variable (I K R) in
/-- k₀ = 12 (n̄ + 2 m̄ + 2 H) + 3 -/
def kz (H : ℕ) : ℕ := 12 * (Fintype.card I + 2 * Fintype.card (K ⊕ R) + 2 * H) + 3

variable (I K R) in
/-- N₁ = 2 (k₀ + H) + 10 + N -/
def Np (H N : ℕ) : ℕ := 2 * (kz I K R H + H) + 10 + N

variable (I K R Wn) in
/-- b₀ = M₀ + H, M₀ = 20 c̄ + 20 -/
def bz (H : ℕ) : ℕ := 20 * cbar I K R Wn + 20 + H

variable (I K R Wn) in
/-- M₁ = b₀ + H + 2 -/
def Mp (H : ℕ) : ℕ := bz I K R Wn H + H + 2

variable (Wn) in
/-- the home columns, the columns of the equations, and their caps, with the numbers N₁ and c̄ of the paper -/
noncomputable def Dw (E : ES I K R) (H N : ℕ) : Dat (Qc' I K R) R := { lay E 0 with N1 := Np I K R H N, B := cbar I K R Wn }

/-- the place k₀ + m_a of a column of the window -/
def pw (I K R : Type) [Fintype I] [Fintype K] [Fintype R] (mw : Wn → ℤ) (H : ℕ) (a : Wn) : ℕ := ((kz I K R H : ℤ) + mw a).toNat

/-- the inner integer π = P + ⌊Δ/3⌋ + 2 or 3 of a copy cap, Δ = p - P -/
noncomputable def piw (K R : Type) [Fintype K] [Fintype R] (vm : Wn → I) (mw : Wn → ℤ) (H : ℕ) (j : Wn × Bool) : ℕ := hp (vm j.1) + (pw I K R mw H j.1 - hp (vm j.1)) / 3 + 2 + (if j.2 then 1 else 0)

/-- the four columns of the copy cap 𝖧[P + x, π + Δ | π, p + x] -/
noncomputable def qw (E : ES I K R) (vm : Wn → I) (mw : Wn → ℤ) (H N : ℕ) (j : Wn × Bool) : Fin 4 → ℕ ⊕ Nw (Dw Wn E H N) Wn :=
  ![.inr (.inl ⟨hp (vm j.1), pl_mem E 0 (.inl (vm j.1, false))⟩), .inl (piw K R vm mw H j + (pw I K R mw H j.1 - hp (vm j.1))), .inl (piw K R vm mw H j), .inr (.inr j.1)]

/-- the numbers of the centre rows of the copy caps of the window; the row is 10 + 20 · this number -/
noncomputable def row' (I K R : Type) [Fintype I] [Fintype K] [Fintype R] (j : Wn × Bool) : ℕ := Fintype.card (Qc' I K R ⊕ R) + 2 * ix j.1 + (if j.2 then 1 else 0)

/-- the columns of the host: all numbers P + x_i, P + 4 + x_i, the columns of the equations, and k₀ + m_a + θ_a -/
noncomputable def colP (E : ES I K R) (x : Y → I → ℝ) (vm : Wn → I) (mw : Wn → ℤ) (H N : ℕ) : Y → Nw (Dw Wn E H N) Wn → ℝ := xiw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a))

/-- the caps of the arithmetic of the host -/
noncomputable def capP (E : ES I K R) (x : Y → I → ℝ) (vm : Wn → I) (mw : Wn → ℤ) (H N : ℕ) : Y → (Qc' I K R ⊕ R) ⊕ Wn × Bool → Ell := Cw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) (qw E vm mw H N) (row' I K R)

variable {E : ES I K R} {x : Y → I → ℝ} {vm : Wn → I} {mw : Wn → ℤ} {H : ℕ}

theorem Np_ge (hH : 0 < H) (N : ℕ) : 2 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 18 ≤ Np I K R H N := by unfold Np kz; omega

theorem dw_ok (h : E.Ok) (hH : 0 < H) (N : ℕ) : (Dw Wn E H N).Ok := by
  have O := lay_ok E 0 h
  have en : 2 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 18 ≤ (Dw Wn E H N).N1 := Np_ge hH N
  have cbE : ∀ {m : ℤ}, 0 ≤ m → m ≤ (Dw Wn E H N).N1 → Cb (Dw Wn E H N).N1 (Dw Wn E H N).S (2 * m) := fun {m} h h' => Or.inl ⟨m.toNat, by omega, by omega⟩
  have cbO : ∀ j : Jc I K R, Cb (Dw Wn E H N).N1 (Dw Wn E H N).S (2 * (pl j : ℤ) + 1) := fun j => Or.inr ⟨pl j, pl_mem E 0 j, rfl⟩
  have cH : ∀ i : I, Cb (Dw Wn E H N).N1 (Dw Wn E H N).S (2 * (hp i : ℤ) + 1) := fun i => cbO (.inl (i, false))
  have cH4 : ∀ i : I, Cb (Dw Wn E H N).N1 (Dw Wn E H N).S (2 * ((hp i : ℤ) + 4) + 1) := fun i => by have := cbO (.inl (i, true)); simp only [pl] at this; push_cast at this; exact this
  have cS : ∀ (t : K ⊕ R) (s : Th), Cb (Dw Wn E H N).N1 (Dw Wn E H N).S (2 * (sl I t s : ℤ) + 1) := fun t s => cbO (.inr (t, s))
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  refine ⟨O.inj, fun κ => (O.low κ).trans_le (Nat.le_add_right _ _), ?_, O.sod, ?_, ?_, O.ord, ?_, O.pm, O.sep⟩
  · intro p hp; obtain ⟨j, rfl⟩ := mem_pl E 0 hp
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · have := hp_lt' i
      cases b <;> simp only [pl] <;> omega
    · have := sl_lt (I := I) t s
      simp only [pl]; omega
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i; have a' := h15 i
      cases s <;> refine ⟨?_, cH4 i, ?_, ?_⟩ <;> first | exact cH i | exact cbE (by omega) (by omega)
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      exact ⟨cH _, cbE (by omega) (by omega), cbE (by omega) (by omega), cS t s⟩
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      exact ⟨cS _ _, cbE (by omega) (by simp only [sl, PT4.Gf.off] at a; omega), cS _ _, cS _ _⟩
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i
      show 2 * ((hp i : ℤ) + 4) + 1 < _; omega
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      show 2 * (cm E t s b + (sl I t s - hp (E.nt t s))) < _; omega
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      show 2 * ((bk I (Sum.inl k : K ⊕ R) : ℤ) + 31 + E.g k) < _
      simp only [sl, PT4.Gf.off] at a; omega
  · intro r
    have a := sl_lt (I := I) (Sum.inr r : K ⊕ R) .x
    show 3 ≤ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 ∧ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 20 ≤ _
    simp only [sl, PT4.Gf.off] at a; omega

theorem dw_val (h : E.Ok) {v : I → ℝ} (hv : E.Sl v) (hn : E.Nr v) (N : ℕ) : (Dw Wn E H N).Val (fv E v) := by
  have V := lay_val E 0 h hv hn
  exact ⟨V.f, V.sum, V.wid, V.u, V.w, V.m, V.q⟩

/-- each planar solution of the pattern is a solution of Σ -/
theorem dw_solve (h : E.Ok) (hH : 0 < H) (N : ℕ) {A : ℤ → ℝ × ℝ} (P : PC (Dw Wn E H N) A) : ∃ v : I → ℝ, E.Sl v ∧ ∀ p ∈ (Dw Wn E H N).S, A (2 * (p : ℤ) + 1) = pt (p + fv E v p) := by
  have O := dw_ok (Wn := Wn) h hH N
  classical
  let A' : ℤ → ℝ × ℝ := fun c => if c % 2 = 0 then pt ((c / 2 : ℤ) : ℝ) else A c
  have ev : ∀ m : ℤ, A' (2 * m) = pt m := fun m => by simp only [A']; rw [if_pos (by omega), show 2 * m / 2 = m by omega]
  have od : ∀ c : ℤ, c % 2 = 1 → A' c = A c := fun c hc => by simp only [A']; rw [if_neg (by omega)]
  have eq : ∀ m : ℤ, 0 ≤ m → m ≤ (Dw Wn E H N).N1 + 100 → A' (2 * m) = A (2 * m) := fun m h1 h2 => by rw [ev, P.evz m h1 h2]
  have cb : ∀ {c}, Cb (Dw Wn E H N).N1 (Dw Wn E H N).S c → A' c = A c := by
    rintro c (⟨m, h1, rfl⟩ | ⟨p, -, rfl⟩)
    · exact eq _ (by omega) (by omega)
    · exact od _ (by omega)
  have P' : PC (lay E 0) A' := by
    refine ⟨fun m _ => by rw [ev]; simp, fun q => ?_, fun r u m w h1 h2 h3 h0 => ?_, fun p hp h1 => ?_⟩
    · obtain ⟨c1, c2, c3, c4⟩ := O.cd q
      have := P.crs q
      rw [← cb c1, ← cb c2, ← cb c3, ← cb c4] at this; exact this
    · rw [od _ (by omega)] at h1 h2 h3
      exact P.sq r u m w h1 h2 h3 h0
    · have pl := O.slt p hp
      have e0 := eq p (by omega) (by omega)
      have e1 := eq (p - 1) (by omega) (by omega)
      have e2 := eq (p + 1) (by omega) (by omega)
      have e3 := eq (p + 2) (by omega) (by omega)
      rw [show 2 * ((p : ℤ) - 1) = 2 * p - 2 by ring] at e1
      rw [show 2 * ((p : ℤ) + 1) = 2 * p + 2 by ring] at e2
      rw [show 2 * ((p : ℤ) + 2) = 2 * p + 4 by ring] at e3
      rw [e0, e1, e2, e3, od (2 * (p : ℤ) + 1) (by omega)]
      exact P.ord p hp h1
  obtain ⟨v, h1, h2⟩ := lay_solve E 0 h P'
  exact ⟨v, h1, fun p hp => by rw [← od _ (by omega)]; exact h2 p hp⟩

/-- the numbers of the places of the window -/
theorem pw_bd (h : HostInput E x vm mw H) (a : Wn) : (pw I K R mw H a : ℤ) = kz I K R H + mw a ∧ kz I K R H + 2 ≤ pw I K R mw H a + H ∧ pw I K R mw H a + 2 ≤ kz I K R H + H := by
  have b := h.bd a
  have := abs_lt.1 (show |mw a| < H - 1 by omega)
  unfold pw kz; omega

/-- the columns and copy caps of the window -/
theorem dw_add (h : HostInput E x vm mw H) (N : ℕ) : Add (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) (qw E vm mw H N) (row' I K R) := by
  have hH := h.hH
  have B := pw_bd h
  have H15 : ∀ i : I, 15 ≤ hp i ∧ hp i + 4 < 12 * Fintype.card I + 24 := fun i => ⟨by unfold hp; omega, hp_lt' i⟩
  have eN : (Dw Wn E H N).N1 = 2 * (kz I K R H + H) + 10 + N := rfl
  have ek : kz I K R H = 12 * Fintype.card I + 24 * Fintype.card (K ⊕ R) + 24 * H + 3 := by unfold kz; ring
  have cast : ∀ (a : Wn) (t : ℝ), (pw I K R mw H a : ℝ) + t = (kz I K R H : ℝ) + (mw a + t) := fun a t => by
    have : ((pw I K R mw H a : ℤ) : ℝ) = ((kz I K R H + mw a : ℤ) : ℝ) := by rw [(B a).1]
    push_cast at this; rw [this]; ring
  -- the distance of a copy from its home
  have del : ∀ a : Wn, hp (vm a) + 24 ≤ pw I K R mw H a := fun a => by have := B a; have := H15 (vm a); omega
  -- the values of the four columns
  have c0 : ∀ y j, cv (xiw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) y) (qw E vm mw H N j 0) = hp (vm j.1) + x y (vm j.1) := fun y j => by
    show ((hp (vm j.1) : ℕ) : ℝ) + fv E (x y) ((hp (vm j.1) : ℕ) : ℤ) = _; rw [fv_h]
  have c1 : ∀ y j, cv (xiw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) y) (qw E vm mw H N j 1) = piw K R vm mw H j + ((pw I K R mw H j.1 : ℝ) - hp (vm j.1)) := fun y j => by
    show ((piw K R vm mw H j + (pw I K R mw H j.1 - hp (vm j.1)) : ℕ) : ℝ) = _
    rw [Nat.cast_add, Nat.cast_sub (by have := del j.1; omega)]
  have c2 : ∀ y j, cv (xiw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) y) (qw E vm mw H N j 2) = piw K R vm mw H j := fun y j => rfl
  have c3 : ∀ y j, cv (xiw (Dw Wn E H N) (fun y => fv E (x y)) (pw I K R mw H) (fun y a => x y (vm a)) y) (qw E vm mw H N j 3) = pw I K R mw H j.1 + x y (vm j.1) := fun y j => rfl
  have pb : ∀ j : Wn × Bool, hp (vm j.1) + 2 ≤ piw K R vm mw H j ∧ piw K R vm mw H j + 1 ≤ pw I K R mw H j.1 ∧ pw I K R mw H j.1 - hp (vm j.1) + 3 ≤ 3 * (piw K R vm mw H j - hp (vm j.1)) ∧
      3 * piw K R vm mw H j ≤ 2 * hp (vm j.1) + pw I K R mw H j.1 + 9 := fun j => by
    have := del j.1
    unfold piw; split_ifs <;> omega
  refine ⟨fun a => ?_, fun a => ?_, fun a p hp => ?_, fun a r => ?_, fun y a => (h.sl y).bd _, fun y y' a b k => ?_, fun y a b k => ?_, fun j => ?_, fun j j' e => ?_, fun j κ => ?_, fun y j => ?_, fun y j => ?_, ?_⟩
  · have := B a; have := H15 (vm a); have := del a; omega
  · have := (B a).1; obtain ⟨d, hd⟩ := h.dvd a; left
    have : (pw I K R mw H a : ℤ) = 12 * (Fintype.card I + 2 * Fintype.card (K ⊕ R) + 2 * H + d) + 3 := by rw [this, hd, ek]; push_cast; ring
    omega
  · obtain ⟨j, rfl⟩ := mem_pl E 0 hp
    have := B a
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · have := hp_lt' i
      cases b <;> simp only [pl] <;> omega
    · have := sl_lt (I := I) t s
      simp only [pl]; omega
  · have := B a
    have a' := sl_lt (I := I) (Sum.inr r : K ⊕ R) .x
    show (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 17 < _
    simp only [sl, PT4.Gf.off] at a'; omega
  · rw [cast, cast] at k ⊢; linarith [h.ord y y' a b (by linarith)]
  · rw [cast, cast] at k; exact h.ne y a b (by linarith)
  · have := ix_lt j.1
    show Fintype.card (Qc' I K R ⊕ R) + 2 * ix j.1 + (if j.2 then 1 else 0) < Fintype.card (Qc' I K R ⊕ R) + 2 * Fintype.card Wn
    split_ifs <;> omega
  · obtain ⟨a, b⟩ := j; obtain ⟨a', b'⟩ := j'
    have e : Fintype.card (Qc' I K R ⊕ R) + 2 * ix a + (if b then 1 else 0) = Fintype.card (Qc' I K R ⊕ R) + 2 * ix a' + (if b' then 1 else 0) := e
    have e1 : ix a = ix a' := by split_ifs at e <;> omega
    have := ix_inj e1; subst this
    cases b <;> cases b' <;> simp at e ⊢
  · have : ix κ < Fintype.card (Qc' I K R ⊕ R) := ix_lt κ
    show row' I K R j ≠ ix κ
    unfold row'; omega
  · have t := (h.sl y).bd (vm j.1)
    obtain ⟨b1, b2, b3, b4⟩ := pb j
    have d := del j.1
    have b1' : (hp (vm j.1) : ℝ) + 2 ≤ piw K R vm mw H j := by exact_mod_cast b1
    have b2' : (piw K R vm mw H j : ℝ) + 1 ≤ pw I K R mw H j.1 := by exact_mod_cast b2
    have b3' : (pw I K R mw H j.1 : ℝ) - hp (vm j.1) + 3 ≤ 3 * (piw K R vm mw H j - hp (vm j.1)) := by exact_mod_cast (by omega : (pw I K R mw H j.1 : ℤ) - hp (vm j.1) + 3 ≤ 3 * (piw K R vm mw H j - hp (vm j.1)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [c0, c1, c2, c3] <;> linarith
  · rw [c1]
    obtain ⟨b1, b2, b3, b4⟩ := pb j
    have d := del j.1; have q := B j.1
    have : ((piw K R vm mw H j + pw I K R mw H j.1 + 1 : ℕ) : ℝ) ≤ ((Dw Wn E H N).N1 + hp (vm j.1) : ℕ) := by
      have : piw K R vm mw H j + pw I K R mw H j.1 + 1 ≤ (Dw Wn E H N).N1 + hp (vm j.1) := by omega
      exact_mod_cast this
    push_cast at this; linarith
  · -- the two copy caps put the column at its place
    intro y A hA hold hc a
    have t := (h.sl y).bd (vm a)
    have one : ∀ b : Bool, (A (.inr (.inr a))).2 = (piw K R vm mw H (a, b) : ℝ) * ((A (.inr (.inr a))).1 - (pw I K R mw H a + x y (vm a))) + (pw I K R mw H a + x y (vm a)) * (A (.inr (.inr a))).1 := by
      intro b
      obtain ⟨b1, b2, b3, b4⟩ := pb (a, b)
      dsimp only at b1 b2 b3 b4
      have d := del a; have q := B a
      have k := hc (a, b)
      have u1 : piw K R vm mw H (a, b) + (pw I K R mw H a - hp (vm a)) ≤ (Dw Wn E H N).N1 + 100 := by omega
      have u2 : piw K R vm mw H (a, b) ≤ (Dw Wn E H N).N1 + 100 := by omega
      have e0 : A (qw E vm mw H N (a, b) 0) = pt (hp (vm a) + x y (vm a)) := (hold _).trans (congrArg pt (c0 y (a, b)))
      have e1 : A (qw E vm mw H N (a, b) 1) = pt (piw K R vm mw H (a, b) + ((pw I K R mw H a : ℝ) - hp (vm a))) := (hA _ u1).trans (congrArg pt (c1 y (a, b)))
      have e2 : A (qw E vm mw H N (a, b) 2) = pt (piw K R vm mw H (a, b))   := hA _ u2
      rw [e0, e1, e2, show qw E vm mw H N (a, b) 3 = .inr (.inr a) from rfl] at k
      simp only [pt] at k
      have b1' : (hp (vm a) : ℝ) + 2 ≤ piw K R vm mw H (a, b) := by exact_mod_cast b1
      have d' : (hp (vm a) : ℝ) + 24 ≤ pw I K R mw H a := by exact_mod_cast d
      set π : ℝ := (piw K R vm mw H (a, b) : ℝ)
      set P : ℝ := (hp (vm a) : ℝ)
      set p : ℝ := (pw I K R mw H a : ℝ)
      set s := x y (vm a)
      have nz : π + (p - P) - (P + s) ≠ 0 := by have : 0 < π + (p - P) - (P + s) := by linarith [t.2]
                                                exact this.ne'
      have : (π + (p - P) - (P + s)) * ((A (.inr (.inr a))).2 - (π * ((A (.inr (.inr a))).1 - (p + s)) + (p + s) * (A (.inr (.inr a))).1)) = 0 := by linear_combination k
      linarith [(mul_eq_zero.1 this).resolve_left nz]
    have h1 := one false
    have h2 := one true
    have e : (piw K R vm mw H (a, true) : ℝ) = piw K R vm mw H (a, false) + 1 := by
      have : piw K R vm mw H (a, true) = piw K R vm mw H (a, false) + 1 := by simp [piw]
      rw [this]; push_cast; ring
    rw [e] at h2
    have h3 : (A (.inr (.inr a))).1 = pw I K R mw H a + x y (vm a) := by linear_combination h1 - h2
    refine Prod.ext h3 ?_
    show (A (.inr (.inr a))).2 = (pw I K R mw H a + x y (vm a)) ^ 2
    rw [h1, h3]; ring

theorem cb_eq (E : ES I K R) (H N : ℕ) : Mp I K R Wn H = (Dw Wn E H N).M1 + (2 * H + 2) := by
  show 20 * cbar I K R Wn + 20 + H + H + 2 = 20 * cbar I K R Wn + 20 + (2 * H + 2); ring

/-- THE LIST OF THE BASE HOST IS A FAMILY WITH THE PROPERTIES `Core`: constant names and signs, (S0), (S1), different points, and rigidity.
SOURCE.
HAND PROOF. all places are ≤ 12 n̄ + 24 m̄ + 19, and the largest column of a cap is less than twice this number, so it is < N₁ = 2 (k₀ + H) + 10 + N (`dw_ok`).
A planar solution of the pattern is a solution of Σ (`dw_solve`), so it belongs to a point of S. The columns k₀ + m_a + θ_a have places ≡ 3 mod 12 in [k₀ - H + 2, k₀ + H - 2], behind all others, and their copy caps are 𝖧[P + x, π + Δ | π, p + x] with π = P + ⌊Δ/3⌋ + 2, 3 (`dw_add`); the lines through pt(π) and pt(π + 1) meet at pt(p + x). Then `add_core`; more rows change nothing (`PT4.Fw.rows`).
FIDELITY. The numbers N₁, k₀, c̄, b₀, M₁, the columns, the places, the caps and the centre rows 10 + 20 k are those of the paper. The names are the places of the home columns and of the columns of the equations, and the names a of the window. `sl_iff` shows that Σ is the system of the paper. No cited theorem, no table. -/
theorem host_core (h : HostInput E x vm mw H) (N : ℕ) : Core (Np I K R H N) (Mp I K R Wn H) (plw (Dw Wn E H N) (pw I K R mw H)) (colP E x vm mw H N) (capP E x vm mw H N) := by
  have Kc := add_core (dw_ok (Wn := Wn) h.ok h.hH N) (fun p hp => by obtain ⟨j, rfl⟩ := mem_pl E 0 hp; exact (pl_od E 0 j).1) (fun y => dw_val h.ok (h.sl y) (h.nr y) N)
    (fun y y' e => h.inj (funext fun i => by have := e (hp i) (pl_mem E 0 (.inl (i, false))); simpa only [fv_h] using this))
    (fun A P => by
      obtain ⟨v, h1, h2⟩ := dw_solve h.ok h.hH N P
      obtain ⟨y, rfl⟩ := h.all v h1
      exact ⟨y, h2⟩) (dw_add h N)
  rw [cb_eq E H N]
  exact PT4.Fw.rows Kc _

/-- the caps of the arithmetic are positive in the window -/
theorem host_win (h : HostInput E x vm mw H) (N : ℕ) (y : Y) : WinOk (Np I K R H N) (Mp I K R Wn H) (Fintype.card (Nw (Dw Wn E H N) Wn)) (XF (colP E x vm mw H N y)) (capP E x vm mw H N y) (kz I K R H) (bz I K R Wn H) H := by
  have Kc := add_core (dw_ok (Wn := Wn) h.ok h.hH N) (fun p hp => by obtain ⟨j, rfl⟩ := mem_pl E 0 hp; exact (pl_od E 0 j).1) (fun y => dw_val h.ok (h.sl y) (h.nr y) N)
    (fun y y' e => h.inj (funext fun i => by have := e (hp i) (pl_mem E 0 (.inl (i, false))); simpa only [fv_h] using this))
    (fun A P => by
      obtain ⟨v, h1, h2⟩ := dw_solve h.ok h.hH N P
      obtain ⟨y, rfl⟩ := h.all v h1
      exact ⟨y, h2⟩) (dw_add h N)
  refine ⟨by unfold Np; omega, by unfold Mp; omega, fun i t r w => (Kc.sys y).I1 i _ _ (Or.inr ?_)⟩
  have w2 := (abs_le.1 w.2).1
  have : ((Dw Wn E H N).M1 : ℝ) = (bz I K R Wn H : ℝ) - H := by
    have : bz I K R Wn H = (Dw Wn E H N).M1 + H := rfl
    rw [this]; push_cast; ring
  rw [this]; linarith

end

end PaperM

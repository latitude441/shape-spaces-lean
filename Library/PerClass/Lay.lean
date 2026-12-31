/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PerClass.Core
public import Library.Universal.Bridge

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Each layout pattern `PT4.Gf.Dat` with its solutions (chord caps and square caps, one further column in a unit interval) gives a core with the names p in S.
The codes 2m and 2p + 1 are the names m and p. Signs: `Dat.code`; box and rows: `Dat.far`; for m > N1 + 100 all caps are > 0 by (I1). Rigidity: points by names give points by codes; the conditions of a core give the structure `PC` (integer columns, relation of each chord cap, square rule, order), and `lay_solve` gives a solution.

Notes on the statements. For all A with A.Ok, also with infinitely many solutions.

=== STATEMENTS
* dat_core : For each good elementary system A and each number N there is a core with N <= N1 whose points are the solutions v of A; the name j of A has a column with the value (an integer) + v_j; and all further columns of v are in a subfield L of R exactly if all v_j are in L.
-/

/-! # Per class: lay

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Per

export PT4.Gf (Dat)

end PT4.Per

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf

namespace PT4.Per

section dat

variable {Q R Y : Type} {D : Dat Q R} {fr : Y → ℤ → ℝ}

/-- the code of a name -/
def cdx {S : Finset ℕ} : ℕ ⊕ {p // p ∈ S} → ℤ := Sum.elim (fun m => 2 * (m : ℤ)) fun a => 2 * ((a : ℕ) : ℤ) + 1

/-- the columns of the pattern -/
def dxi (D : Dat Q R) (fr : Y → ℤ → ℝ) (y : Y) (a : {p // p ∈ D.S}) : ℝ := ((a : ℕ) : ℝ) + fr y (a : ℕ)

theorem cv_cdx (y : Y) (τ : ℕ ⊕ {p // p ∈ D.S}) : cv (dxi D fr y) τ = vl (fr y) (cdx τ) := by
  rcases τ with m | a
  · show (m : ℝ) = vl _ (2 * (m : ℤ)); rw [vl_even]; simp
  · show ((a : ℕ) : ℝ) + fr y (a : ℕ) = vl _ (2 * ((a : ℕ) : ℤ) + 1); rw [vl_odd]; simp

theorem cdx_Cd {τ : ℕ ⊕ {p // p ∈ D.S}} (h : In D.N1 τ) : Cd D.N1 D.S (cdx τ) := by
  rcases τ with m | a
  · exact Or.inl ⟨m, h, rfl⟩
  · exact Or.inr ⟨a, a.2, rfl⟩

theorem Cd_cdx {z : ℤ} (h : Cd D.N1 D.S z) : ∃ τ : ℕ ⊕ {p // p ∈ D.S}, In D.N1 τ ∧ cdx τ = z := by
  rcases h with ⟨m, h, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨.inl m, h, rfl⟩
  · exact ⟨.inr ⟨p, hp⟩, trivial, rfl⟩

theorem XF_dxi (y : Y) : XF (dxi D fr y) = XS D.S (fr y) := by
  ext x
  rw [mem_XF, mem_XS]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [vl_odd]; simp [dxi]⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, by rw [vl_odd]; simp [dxi]⟩

/-- the points by codes -/
noncomputable def byc (S : Finset ℕ) (B : ℕ ⊕ {p // p ∈ S} → ℝ × ℝ) (z : ℤ) : ℝ × ℝ := by
  classical exact if h : ∃ τ : ℕ ⊕ {p // p ∈ S}, cdx τ = z then B h.choose else 0

theorem cdx_inj {S : Finset ℕ} {τ τ' : ℕ ⊕ {p // p ∈ S}} (h : cdx τ = cdx τ') : τ = τ' := by
  rcases τ with m | a <;> rcases τ' with m' | a' <;> simp only [cdx, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (by omega)
  · omega
  · omega
  · exact congrArg _ (Subtype.ext (by omega))

theorem byc_cdx {S : Finset ℕ} (B : ℕ ⊕ {p // p ∈ S} → ℝ × ℝ) (τ : ℕ ⊕ {p // p ∈ S}) : byc S B (cdx τ) = B τ := by
  unfold byc
  have h : ∃ τ' : ℕ ⊕ {p // p ∈ S}, cdx τ' = cdx τ := ⟨τ, rfl⟩
  rw [dif_pos h]
  exact congrArg B (cdx_inj h.choose_spec)

theorem dat_core (O : D.Ok) (h4 : ∀ p ∈ D.S, 4 ≤ p) (V : ∀ y, D.Val (fr y)) (inj : ∀ y y', (∀ p ∈ D.S, fr y p = fr y' p) → y = y')
    (solve : ∀ A, PC D A → ∃ y, ∀ p ∈ D.S, A (2 * (p : ℤ) + 1) = pt (p + fr y p)) :
    Core D.N1 D.M1 (fun a : {p // p ∈ D.S} => (a : ℕ)) (dxi D fr) (fun y => D.C (fr y)) := by
  have S0 : ∀ y, Sys0 D.N1 D.M1 (XF (dxi D fr y)) (D.C (fr y)) := fun y => by rw [XF_dxi]; exact Dat.sys O (V y)
  have co := fun y => Dat.code O (V y)
  have pos : ∀ y i (τ : ℕ ⊕ {p // p ∈ D.S}), ¬ In D.N1 τ → ∀ z : ℝ, 0 < (D.C (fr y) i).F (cv (dxi D fr y) τ) z := by
    intro y i τ h z
    rcases τ with m | a
    · refine (S0 y).I1 i _ z (Or.inl ?_)
      have : ¬ m ≤ D.N1 + 100 := h
      show (D.N1 : ℝ) ≤ m
      exact_mod_cast (by omega : D.N1 ≤ m)
    · exact absurd trivial h
  have hole : ∀ y i (τ : ℕ ⊕ {p // p ∈ D.S}) (z : ℕ), (D.C (fr y) i).F (cv (dxi D fr y) τ) z < 0 → D.H i (cdx τ) z := by
    intro y i τ z hh
    by_cases h : In D.N1 τ
    · rw [cv_cdx] at hh; exact ((co y).neg i _ (cdx_Cd h) z).1 hh
    · exact absurd (pos y i τ h z) (not_lt.2 hh.le)
  constructor
  · refine ⟨fun a => ⟨h4 _ a.2, O.slt _ a.2⟩, fun a => O.sod _ a.2, ?_, ?_, ?_⟩
    · intro y a
      have f := (V y).f (a : ℕ)
      show ((a : ℕ) : ℝ) < ((a : ℕ) : ℝ) + fr y (a : ℕ) ∧ ((a : ℕ) : ℝ) + fr y (a : ℕ) < ((a : ℕ) : ℝ) + 1
      constructor <;> linarith
    · intro y y' a b k
      have k' : cv (dxi D fr y) (.inr a) < cv (dxi D fr y) (.inr b) := k
      rw [cv_cdx, cv_cdx] at k'
      show cv (dxi D fr y') (.inr a) < cv (dxi D fr y') (.inr b)
      rw [cv_cdx, cv_cdx]
      exact vl_mono (V y').f ((vl_mono (V y).f).lt_iff_lt.1 k')
    · intro y a b k
      have k' : cv (dxi D fr y) (.inr a) = cv (dxi D fr y) (.inr b) := k
      rw [cv_cdx, cv_cdx] at k'
      exact Sum.inr_injective (cdx_inj ((vl_mono (V y).f).injective k'))
  · exact S0
  · intro y y' i τ z
    by_cases h : In D.N1 τ
    · rw [cv_cdx, cv_cdx]
      exact ⟨((co y).neg i _ (cdx_Cd h) z).trans ((co y').neg i _ (cdx_Cd h) z).symm, ((co y).zero i _ (cdx_Cd h) z).trans ((co y').zero i _ (cdx_Cd h) z).symm⟩
    · have p := pos y i τ h z
      have p' := pos y' i τ h z
      exact ⟨⟨fun k => absurd k (not_lt.2 p.le), fun k => absurd k (not_lt.2 p'.le)⟩, ⟨fun k => absurd k p.ne', fun k => absurd k p'.ne'⟩⟩
  · intro y i τ z hh
    obtain ⟨b1, b2, b3, b4⟩ := (Dat.far O).box i _ _ (hole y i τ z hh)
    have m := vl_mono (V y).f
    rw [cv_cdx]
    refine ⟨?_, ?_, by omega, by omega⟩
    · have := m (show (0 : ℤ) < cdx τ by omega)
      have e := vl_even (fr y) 0
      rw [mul_zero] at e; rw [e] at this; simpa using this
    · have := m.monotone (show cdx τ ≤ 2 * ((D.N1 : ℤ) - 1) by omega)
      rw [vl_even] at this; push_cast at this; exact this
  · intro y i j τ τ' z z' h h' a b
    exact (Dat.far O).sep i j _ _ _ _ (hole y i τ z h) (hole y j τ' z' h') (by omega) (by omega)
  · intro y y' e
    refine inj y y' fun p hp => ?_
    have := e ⟨p, hp⟩
    have this' : ((p : ℕ) : ℝ) + fr y p = (p : ℝ) + fr y' p := this
    linarith
  · -- rigidity
    intro y B hB hcv hcap
    have ev : ∀ m : ℕ, byc D.S B (2 * (m : ℤ)) = B (.inl m) := fun m => byc_cdx B (.inl m)
    have od : ∀ (p : ℕ) (hp : p ∈ D.S), byc D.S B (2 * (p : ℤ) + 1) = B (.inr ⟨p, hp⟩) := fun p hp => byc_cdx B (.inr ⟨p, hp⟩)
    have V0 : ∀ (i : Q ⊕ R) (f g : Fin 3 → ℝ), (∀ (τ : ℕ ⊕ {p // p ∈ D.S}), ∀ z : ℕ, (D.C (fr y) i).F (cv (dxi D fr y) τ) z = 0 → PT4.Arith.aff f (B τ) + PT4.Arith.aff g (pt (z : ℝ)) = 0) →
        ∀ c, Cd D.N1 D.S c → ∀ z : ℕ, D.Rm i c z → PT4.Arith.aff f (byc D.S B c) + PT4.Arith.aff g (pt (z : ℝ)) = 0 := by
      intro i f g h c hc z hR
      obtain ⟨τ, i1, rfl⟩ := Cd_cdx hc
      rw [byc_cdx]
      exact h τ z (by rw [cv_cdx]; exact ((co y).zero i _ hc z).2 hR)
    -- neighbours by codes
    have nx : ∀ c, Cd D.N1 D.S c → Cd D.N1 D.S (c + 1) → ∃ u v w : ℝ, u + v * (byc D.S B c).1 + w * (byc D.S B c).2 = 0 ∧ u + v * (byc D.S B (c + 1)).1 + w * (byc D.S B (c + 1)).2 = 0 ∧
        ∀ d, Cd D.N1 D.S d → d ≠ c → d ≠ c + 1 → 0 < u + v * (byc D.S B d).1 + w * (byc D.S B d).2 := by
      intro c hc hc'
      obtain ⟨s, i1, rfl⟩ := Cd_cdx hc
      obtain ⟨t, i2, e2⟩ := Cd_cdx hc'
      have m := vl_mono (V y).f
      obtain ⟨u, v, w, h1, h2, h3⟩ := hcv s t ⟨i1, i2, by rw [cv_cdx, cv_cdx]; exact m (by omega), by
        intro r hr; rw [cv_cdx, cv_cdx, cv_cdx, m.lt_iff_lt, m.lt_iff_lt]; omega⟩
      refine ⟨u, v, w, by rw [byc_cdx]; exact h1, by rw [← e2, byc_cdx]; exact h2, fun d hd n1 n2 => ?_⟩
      obtain ⟨r, i3, rfl⟩ := Cd_cdx hd
      rw [byc_cdx]
      exact h3 r i3 (fun e => n1 (by rw [e])) (fun e => n2 (by rw [e, e2]))
    have P : PC D (byc D.S B) := by
      refine ⟨fun m hm => by rw [ev, hB m hm], ?_, ?_, ?_⟩
      · intro q
        obtain ⟨f, g, h1, h2⟩ := hcap (.inl q)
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
        obtain ⟨f, g, h1, h2⟩ := hcap (.inr r)
        have V0' := V0 (.inr r) f g h1
        have l := O.low (.inr r)
        have e3 := O.e3 r
        obtain ⟨c0, c1, c2, c3⟩ := Dat.cbe O r
        obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = D.T (.inr r) := ⟨(D.T (.inr r)).toNat, by unfold Dat.T; omega⟩
        have hT' : 5 ≤ T ∧ T + 7 ≤ D.M1 := by unfold Dat.T at hT; simp only [Dat.M1]; omega
        have h5 : ((T - 5 : ℕ) : ℝ) = (T : ℝ) - 5 := by rw [Nat.cast_sub hT'.1]; norm_num
        have hE : byc D.S B (2 * D.e r) = pt (D.e r) := by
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
    refine ⟨y', ?_⟩
    rintro ⟨p, hp⟩
    rw [← od p hp]; exact hy' p hp

end dat

end PT4.Per

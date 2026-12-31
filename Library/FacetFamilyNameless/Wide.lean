/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyNameless.Rigid
public import Library.FacetFamilyEveryType.Regcore
public import Library.RestrictNoNames.Wide

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE HOST FAMILY OF THE HOST LEMMA, WIDE AGAINST ITS ROWS, ITS CAPS AND B FURTHER VERTICES. `family_hostRb`: `PT4.Fm.family_hostR` and, for a given number B: there is a name, there are at least 86 rows, all further columns are in the left half, and 3 (9 (M1 + 101) + (caps + B) + 5 (4 |names| + 2) + 3) + 1000 <= N1.
`sys_coreR` gives a core with N0, M0. Then M0 + 86 rows and N0 + u columns, with u the wanted number for the LAST host: its rows (M1 + 8n + 4 + 1 + mb), its caps (2n more) and its names (n more) are known before u is chosen, as none depends on the number of columns. The copy of the n names of the window doubles the width: the copies are at the place cpl, the new width is 2 cpl, so all names are < cpl + 1, in the left half.

Notes on the statements. No hypothesis, no cited theorem.

=== STATEMENTS
* rows, family_hostRb : The host family can be made, for each number B, with at least 86 rows, with all further columns in the left half, and with a number of columns that is larger than a fixed linear bound in the rows, the caps, the names and B (`family_hostRb`). A core stays a core with u more rows (`rows`).
-/

/-! # Facet family nameless: wide

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (gvec gv VV EE Inc1 PG sv)

open PT4.Fp (WCore Reg graph)

namespace PT4.Fw

open PT4.Topo (Alg EP fv_P ext_P Dat_P)

section

variable {Λ Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

/-- more rows -/
theorem rows (h : Core N1 M1 pl ξ C) (u : ℕ) : Core N1 (M1 + u) pl ξ C := by
  have mono : ∀ z : ℝ, ((M1 + u : ℕ) : ℝ) ≤ z → (M1 : ℝ) ≤ z := fun z hz => by push_cast at hz; linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  refine ⟨h.nm, fun y => ?_, h.same, fun y i τ z hz => ?_, h.sep, h.inj, fun y B h1 h2 h3 => h.rigid y B h1 h2 fun i => ?_⟩
  · have S := h.sys y
    refine ⟨S.hX, S.ell, fun i x z k => S.I1 i x z (k.imp id (mono z)), fun i => ?_, fun i j ne x hx z _ hh => ?_, fun i e he => S.I3 i e fun x hx z hz => he x hx z (by omega)⟩
    · obtain ⟨x, hx, z, hz, q⟩ := S.I2hole i
      exact ⟨x, hx, z, by omega, q⟩
    · refine S.I2 i j ne x hx z ?_ hh
      by_contra k
      exact absurd hh (not_lt.2 (S.I1 i x z (Or.inr (by exact_mod_cast (not_le.1 k).le))).le)
  · obtain ⟨a, b, c, d⟩ := h.box y i τ z hz
    exact ⟨a, b, c, by omega⟩
  · obtain ⟨f, g, k1, k2⟩ := h3 i
    exact ⟨f, g, k1, fun z hz => k2 z (by omega)⟩

end

section

open PT4.Fm

open PT4.Fv (E5 Pol)

open PT4Fin (Eh)

open PT4.Pa PT4.Fk PT4.Fb PT4.Pb

/-- `family_hostR` with a host that is wide against its rows and caps and B further vertices -/
theorem family_hostRb {s : Type} [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (hne : (Basic E H).Nonempty) {n mb : ℕ} {β O J : Type} [Finite β] [Finite O] [Finite J] (a b : ℚ) (x : Basic E H → Fin n → ℝ) (hr : ∀ j, Reg E H fun y => x y j) (hm : ∀ y, StrictMono (x y))
    (hab : ∀ y j, a < x y j ∧ x y j < b) (z0 : ℝ) (hz0 : IsRat z0) {D : Basic E H → β → Ell} {W : Basic E H → O → Ell} {P Q : Basic E H → J → ℝ × ℝ} {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}
    (hW : Win (n + 2) mb (fun y => bx a b (x y)) (fun r => z0 + r) D W P Q zD zO zA) (N Bd : ℕ) :
    ∃ (S' : Type) (g : S' → Basic E H) (Λ ι : Type) (_ : Fintype Λ) (_ : Finite ι) (N1 M1 t0 r0 : ℕ) (pl : Λ → ℕ) (ξ : S' → Λ → ℝ) (C : S' → ι → Ell) (α d δ : ℝ), Function.Bijective g ∧ 0 < α ∧ (IsRat α ∧ IsRat d ∧ IsRat δ) ∧ (∀ v (L : Subfield ℝ), (∀ a, ξ v a ∈ L) ↔ ∀ i, (g v).1 i ∈ L) ∧
      (∀ h : Basic E H → S', (∀ y, g (h y) = y) → (∀ a, Reg E H fun y => ξ (h y) a) ∧ ∀ i j, Reg E H fun y => (C (h y) i).vec j) ∧ N ≤ N1 ∧ (0 < Fintype.card Λ ∧ 86 ≤ M1 ∧ (∀ v, ∀ a ∈ XF (ξ v), 2 * a < (N1 : ℝ) + 100) ∧ 3 * (9 * (M1 + 101) + (Nat.card ι + Bd) + 5 * (4 * Fintype.card Λ + 2) + 3) + 1000 ≤ N1) ∧ (∀ r : ℕ, z0 + r + δ = ((r0 + r : ℕ) : ℝ)) ∧
      Host N1 M1 pl ξ C (n + 2) mb t0 r0 (fun v t => α * bx a b (x (g v)) t + d) (fun v k => Etr α d δ (D (g v) k)) (fun v o => Etr α d δ (W (g v) o)) (fun v j => mv α d (P (g v) j)) (fun v j => mv 1 δ (Q (g v) j)) zD zO zA := by
  classical
  obtain ⟨y0, hy0⟩ := hne
  have n0 : 0 < n := by have := hW.hn; omega
  have ab : (a : ℝ) < b := (hab ⟨y0, hy0⟩ ⟨0, n0⟩).1.trans (hab ⟨y0, hy0⟩ ⟨0, n0⟩).2
  have ab' : (0 : ℝ) < b - a := by linarith
  have abq : (0 : ℝ) < ((b - a : ℚ) : ℝ) := by push_cast; exact ab'
  -- scaled columns
  let f : Fin n → Basic E H → ℝ := fun j y => (x y j - (a : ℝ)) / ((b - a : ℚ) : ℝ)
  have hf : ∀ j, Reg E H (f j) := fun j => ((hr j).sub (Reg.const a)).div (Reg.const (b - a)) fun _ => abq.ne'
  obtain ⟨E', H', Γ, hΓ⟩ := graph f hf
  have hv : ∀ y j, (Γ y).1 (.inr j) = f j y := fun y j => by rw [hΓ]; rfl
  have f01 : ∀ y j, 0 < f j y ∧ f j y < 1 := fun y j => ⟨div_pos (by linarith [(hab y j).1]) abq, (div_lt_one abq).2 (by push_cast; linarith [(hab y j).2])⟩
  have fm : ∀ y, StrictMono fun j => f j y := fun y i j ij => div_lt_div_of_pos_right (by have := hm y ij; linarith) abq
  obtain ⟨A, ok, Φ, Pp, ee, -, -, -, c, fp, -, -, hc, hF1⟩ := basic_sys E' H' (Finset.univ.image Sum.inr) (fun i hi Y hY => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨y, hy⟩ := Γ.surjective ⟨Y, hY⟩
    have e1 : Y (.inr j) = f j y := by rw [← hv, hy]
    rw [e1]; exact f01 y j)
  have qv : ∀ y j, (Φ (Γ y)).1 (c (.inr j)) = f j y := fun y j => by
    rw [← hc (Φ (Γ y)) (.inr j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)), Φ.symm_apply_apply, hv]
  obtain ⟨Λ, ι, fΛ, fι, N0, M0, pl, ξ, C, p, hN0, K0, hP, hF2, hR⟩ := sys_coreR ok N
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = M0 + 86 := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1, N1 = N0 + (3 * (9 * (M1 + 4 * (2 * n) + 4 + 1 + mb + 101) + (Nat.card ι + 2 * n + Bd) + 5 * (4 * (Fintype.card Λ + n) + 2) + 3) + 1000) := ⟨_, rfl⟩
  have hN : N ≤ N1 := by omega
  have K : Core N1 M1 pl ξ C := by rw [hN1, hM1]; exact PT4.Ng.wide (rows K0 86) _
  have fr : ∀ v j, frc pl ξ v (p j) = v.1 j := fun v j => by unfold frc; rw [hP]; ring
  have sur : ∀ v : A.Sol, ∃ y, Φ (Γ y) = v := fun v => by
    obtain ⟨u, rfl⟩ := Φ.surjective v; obtain ⟨y, rfl⟩ := Γ.surjective u; exact ⟨y, rfl⟩
  have hj : ∀ v, StrictMono fun j : Fin n => frc pl ξ v (p (c (.inr j))) := fun v => by
    obtain ⟨y, rfl⟩ := sur v
    have : (fun j : Fin n => frc pl ξ (Φ (Γ y)) (p (c (.inr j)))) = fun j => f j y := funext fun j => by rw [fr, qv]
    rw [this]; exact fm y
  have K' := K.copy (n := n) (fun j => p (c (.inr j))) hj
  have val : ∀ y j, exi ξ (cxi N1 pl ξ fun j => p (c (.inr j))) (Φ (Γ y)) (.inr j) = (cpl N1 : ℝ) + f j y := fun y j => by
    show (cpl N1 : ℝ) + frc pl ξ (Φ (Γ y)) (p (c (.inr j))) = _
    rw [fr, qv]
  have cb : 12 * N1 + 111 = cpl N1 := by unfold cpl; ring
  -- the classes by their points in S
  choose g hg using sur
  have g1 : Function.Injective fun y => Φ (Γ y) := Φ.injective.comp Γ.injective
  have gg : ∀ y, g (Φ (Γ y)) = y := fun y => g1 (hg _)
  set M := M1 + 4 * (2 * n) + 4 with hM
  set α : ℝ := 1 / ((b - a : ℚ) : ℝ) with hα
  have α0 : 0 < α := by positivity
  set d : ℝ := cpl N1 - α * a with hd
  set δ : ℝ := ((M + 1 : ℕ) : ℝ) - z0 with hδ
  have ef : ∀ v : A.Sol, (fun t => α * bx a b (x (g v)) t + d) = bx (cpl N1) (cpl N1 + 1) fun j => exi ξ (cxi N1 pl ξ fun j => p (c (.inr j))) v (.inr j) := by
    intro v
    rw [bx_aff]
    have e1 : α * a + d = cpl N1 := by rw [hd]; ring
    have e2 : α * b + d = cpl N1 + 1 := by
      have : α * (b - a) = 1 := by rw [hα]; push_cast; field_simp
      rw [hd]; linear_combination this
    rw [e1, e2]
    congr 1
    funext j
    conv_rhs => rw [← hg v]
    rw [val, hd]
    show _ = _ + (_ - _) / _
    rw [hα]; ring
  have eg : (fun r : ℕ => z0 + r + δ) = fun r : ℕ => ((M + 1 + r : ℕ) : ℝ) := by funext r; rw [hδ]; push_cast; ring
  have W1 := (hW.comap g).tr α0 d δ
  beta_reduce at W1
  rw [show (fun v t => α * bx a b (x (g v)) t + d) = _ from funext ef, eg] at W1
  have rat3 : IsRat α ∧ IsRat d ∧ IsRat δ := by
    obtain ⟨z, rfl⟩ := hz0
    exact ⟨⟨1 / (b - a), by rw [hα]; push_cast; rfl⟩, ⟨cpl N1 - 1 / (b - a) * a, by rw [hd, hα]; push_cast; rfl⟩, ⟨((M + 1 : ℕ) : ℚ) - z, by rw [hδ]; push_cast; rfl⟩⟩
  have fld : ∀ v (L : Subfield ℝ), (∀ a, exi ξ (cxi N1 pl ξ fun j => p (c (.inr j))) v a ∈ L) ↔ ∀ i, (g v).1 i ∈ L := fun v L => by
    constructor
    · intro k i
      have k1 : ∀ j, v.1 j ∈ L := (hF2 v L).1 fun a => k (.inl a)
      have k2 := (hF1 L (Γ (g v))).2 (by rw [hg]; exact k1) (.inl i)
      rw [hΓ] at k2; exact k2
    · intro k
      have k1 : ∀ j, v.1 j ∈ L := by
        have := (hF1 L (Γ (g v))).1 (by
          rw [hΓ]
          rintro (i | j)
          · exact k i
          · exact (hf j).mem L (g v) k)
        rwa [hg] at this
      have k2 := (hF2 v L).2 k1
      rintro (a | j)
      · exact k2 a
      · show (cpl N1 : ℝ) + frc pl ξ v (p (c (.inr j))) ∈ L
        rw [fr]; exact add_mem (natCast_mem L _) (k1 _)
  have nm : ∀ j, Reg E H fun y => (Φ (Γ y)).1 j := fun j => by
    have hA := alg_fp E H
    have co : ∀ i, Reg E H fun y => (Γ y).1 i := by
      rintro (i | j)
      · simp only [hΓ, Sum.elim_inl]; exact Reg.coord i
      · simp only [hΓ, Sum.elim_inr]; exact hf j
    have e1 : (fun y => (Φ (Γ y)).1 j) = fun y => MvPolynomial.aeval (Γ y).1 (Pp j) / Nr (Finset.univ.image Sum.inr) (Γ y).1 ^ ee j := funext fun y => fp (Γ y) j
    have e2 : Reg E H fun y => Nr (Finset.univ.image Sum.inr) (Γ y).1 := by
      unfold Nr; exact hA.add hA.one (hA.sum _ fun i _ => hA.pow (co i) 2)
    rw [e1]
    exact hA.div (hA.poly co (Pp j)) (hA.pow e2 _) fun y => (pow_pos (Nr_pos _ (Γ y).1) _).ne'
  obtain ⟨rX, rC⟩ := hR (alg_fp E H) (fun y => Φ (Γ y)) nm
  have regx : ∀ h : Basic E H → A.Sol, (∀ y, g (h y) = y) → h = fun y => Φ (Γ y) := fun h hh => funext fun y => by rw [← hg (h y), hh]
  have regX : ∀ a, Reg E H fun y => exi ξ (cxi N1 pl ξ fun j => p (c (.inr j))) (Φ (Γ y)) a := by
    rintro (a | j)
    · exact rX a
    · simp only [val]; exact ((alg_fp E H).nat _).add (hf j)
  obtain ⟨t0, h⟩ := core_host K' (c := cpl N1) (by omega) (by omega) (fun j => .inr j) (fun _ => rfl) (by
    rintro (a | j) h
    · have h' : pl a = cpl N1 := h
      have := (K.nm.pl4 a).2; omega
    · exact ⟨j, rfl⟩) (fun v i j ij => by
      obtain ⟨y, rfl⟩ : ∃ y, Φ (Γ y) = v := ⟨g v, hg v⟩
      show exi ξ _ _ _ < exi ξ _ _ _
      rw [val, val]; have : f i y < f j y := fm y ij; linarith) (Φ (Γ ⟨y0, hy0⟩)) W1
  rw [← (funext ef : (fun v t => α * bx a b (x (g v)) t + d) = _)] at h
  refine ⟨A.Sol, g, _, _, inferInstance, inferInstance, _, _, t0, M + 1, _, _, _, α, d, δ, ⟨fun v v' k => by rw [← hg v, ← hg v', k], fun y => ⟨Φ (Γ y), gg y⟩⟩, α0, rat3, fld, fun h hh => ⟨fun a => by rw [regx h hh]; exact regX a, fun i j => by
    rw [regx h hh]
    rcases i with i | i
    · rcases i with i | k
      · exact EP.vec (alg_fp E H) (rC i) j
      · have cc := fun y => (copy_ext K.nm (fun j => p (c (.inr j))) hj).ch (Φ (Γ y)) k
        have rc : ∀ τ, Reg E H fun y => cv (exi ξ (cxi N1 pl ξ fun j => p (c (.inr j))) (Φ (Γ y))) τ := by
          rintro (m | a)
          · exact (alg_fp E H).nat m
          · exact regX a
        exact EP.vec (alg_fp E H) (PT4.Topo.chord_P (alg_fp E H) (Tr M1 k) (rc _) (rc _) (rc _) (fun y => (cc y).a) fun y => (cc y).b.trans (cc y).c) j
    · exact i.elim⟩, by omega, ⟨by rw [Fintype.card_sum, Fintype.card_fin]; omega, by omega, fun v a ha => ?_, ?_⟩, fun r => congrFun eg r, h⟩
  · obtain ⟨c, rfl⟩ := mem_XF.1 ha
    have q := (K'.nm.bd v c).2
    have q' : Sum.elim pl (fun _ : Fin n => cpl N1) c ≤ cpl N1 := by
      rcases c with c | c
      · have := (K.nm.pl4 c).2
        show pl c ≤ _; omega
      · exact le_rfl
    have q2 : ((Sum.elim pl (fun _ : Fin n => cpl N1) c : ℕ) : ℝ) ≤ cpl N1 := by exact_mod_cast q'
    push_cast
    linarith
  · simp only [Nat.card_sum, Nat.card_eq_fintype_card (α := Empty), Fintype.card_empty, Fintype.card_sum, Nat.card_fin, Fintype.card_fin, Nat.card_eq_fintype_card (α := Fin (2 * n)), hM]
    omega

end

end PT4.Fw

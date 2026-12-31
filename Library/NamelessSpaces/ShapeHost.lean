/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.HostFacts
public import Library.NamelessSpaces.HostRecall

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: shape host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Ari

open scoped Classical

namespace PL.N2.Ex

open PT4.Arith (Ell cap0 Ix0 col PR PC)

open PT4.Red (T)

open PT4.Dim (FF Ix pp qq)

open PT4.Dm PT4.Dm.W

open PT4.Fdm PT4.Fdm.W PT4.Fdm.W.Big

/-! ### 1. Functions on the plane pairs -/
/-- the cap with the equation `w` as an affine function of `(x, X, z, Z)` -/
noncomputable def elA (w : Ell) : Pl →ᵃ[ℝ] ℝ := af w.la (-2 * w.la * w.c) w.mu (-2 * w.mu * w.d) (w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho)

theorem elA_T (w : Ell) (p : Pl) : elA w p = T p.1 p.2 w.vec := by
  unfold elA; rw [af_apply]; simp [T, Ell.vec]; ring

theorem elA_cl (w : Ell) (u : ℝ) (z : ℕ) : elA w (cl u z) = w.F u z := by
  rw [elA_T]; exact PT4.Arith.T_vec w u z

/-- a vector of the list as an affine function of `(x, X, z, Z; s)` -/
noncomputable def pnA {r : ℕ} (w : FF r) : Pt r →ᵃ[ℝ] ℝ :=
  (af (w.1 2) (w.1 1) (w.1 4) (w.1 3) (w.1 0)).comp (LinearMap.fst ℝ Pl (Fin r → ℝ)).toAffineMap + ((∑ j, w.2 j • (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ)).comp (LinearMap.snd ℝ Pl (Fin r → ℝ))).toAffineMap

theorem pnA_ap {r : ℕ} (w : FF r) (q : Pt r) : pnA w q = pnt q.1.1 q.1.2 q.2 w := by
  rw [pnt_all]
  show af _ _ _ _ _ q.1 + (∑ j, w.2 j • (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ)) q.2 = _
  rw [af_apply, LinearMap.sum_apply]
  have : ∑ j, (w.2 j • (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ)) q.2 = ∑ j, q.2 j * w.2 j := Finset.sum_congr rfl fun j _ => by
    rw [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, mul_comm]
  rw [this]; ring

/-- the polygon lies over the parabola -/
theorem pg_par {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ Pg x) : p.1 ^ 2 ≤ p.2 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin n, l + 1 = 0 := ⟨-1, neg_add_cancel 1⟩
  have lv := last_val hl hn
  have s : ∀ i : Fin n, i + 1 ≠ 0 → 0 ≤ p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1) := fun i h => by have := hp i; unfold sd at this; rwa [if_neg h, one_mul] at this
  have sl : 0 ≤ -(p.2 - (x l + x 0) * p.1 + x l * x 0) := by have := hp l; unfold sd at this; rwa [if_pos hl, hl, neg_one_mul] at this
  have z0 : (0 : Fin n).val = 0 := rfl
  have n0 : (0 : Fin n) + 1 ≠ 0 := by rw [zero_add]; exact one_ne hn
  have a1 : x 0 ≤ p.1 := by
    have h := s 0 n0
    have m : x (0 + 1) < x l := hx (Fin.lt_def.2 (by rw [succ_val n0 hn, z0, lv]; omega))
    by_contra k; push Not at k
    nlinarith [mul_pos (sub_pos.2 m) (sub_pos.2 k)]
  have a2 : p.1 ≤ x l := by
    let i : Fin n := ⟨n - 2, by omega⟩
    have hi : i + 1 ≠ 0 := fun h => by have := last_val h hn; simp only [i] at this; omega
    have e : i + 1 = l := Fin.ext (by rw [succ_val hi hn, lv]; simp only [i]; omega)
    have h := s i hi
    rw [e] at h
    have m : x 0 < x i := hx (Fin.lt_def.2 (by rw [z0]; simp only [i]; omega))
    by_contra k; push Not at k
    nlinarith [mul_pos (sub_pos.2 m) (sub_pos.2 k)]
  by_contra k; push Not at k
  have up : ∀ j : ℕ, ∀ h : j < n, x ⟨j, h⟩ < p.1 ∨ j = 0 ∧ x ⟨j, h⟩ ≤ p.1 := by
    intro j; induction j with
    | zero => intro h; exact Or.inr ⟨rfl, a1⟩
    | succ j ih =>
      intro h
      have hi : (⟨j, by omega⟩ : Fin n) + 1 ≠ 0 := fun h' => by have := last_val h' hn; simp only at this; omega
      have e : (⟨j, by omega⟩ : Fin n) + 1 = ⟨j + 1, h⟩ := Fin.ext (by rw [succ_val hi hn])
      have q := s _ hi
      rw [e] at q
      have b : x ⟨j, by omega⟩ ≤ p.1 := by rcases ih (by omega) with h | h; exacts [h.le, h.2]
      left; by_contra c; push Not at c
      nlinarith [mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 c)]
  have := up l.val l.2
  rcases this with h | ⟨h, -⟩
  · exact absurd a2 (not_le.2 h)
  · rw [lv] at h; omega

section

variable {r : ℕ} {S KU : Type} [Finite KU] (D : Shape r S KU) (O : D.Ok) (y : S)

include O

/-- the columns of the shape that are not integers -/
noncomputable def colSh : Cols where
  f := Fintype.card D.Λ
  f1 := Fintype.card_pos_iff.2 O.ne
  w i := D.ξ y ((Fintype.equivFin D.Λ).symm i)
  wi i j h := (Fintype.equivFin D.Λ).symm.injective ((O.core _ _ le_rfl le_rfl).nm.inx y _ _ h)
  L := D.L
  wp i := by
    have nm := (O.core _ _ le_rfl le_rfl).nm
    exact ⟨_, (nm.bd y _).1, (nm.bd y _).2, (nm.pl4 _).2, nm.od _⟩

theorem isColSh {u : ℝ} (h : (colSh D O y).IsCol u) : ∃ τ : ℕ ⊕ D.Λ, u = PT4.Per.cv (D.ξ y) τ := by
  rcases h with ⟨k, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨.inl k, rfl⟩
  · exact ⟨.inr _, rfl⟩

/-- THE DATA OF THE LARGE HOSTS from the shape of a strong good star, at one point `y`.
SOURCE.
HAND PROOF.
FIDELITY. The columns that are not integers are the values `ξ_λ(y)`; no field is a hypothesis. `L` is the number `L` of the shape, so the data do not depend on `N_*`. -/
noncomputable def srcSh : Src r where
  toCols := colSh D O y
  H' := D.H'
  k0 := D.k0
  b0 := D.b0
  hk := O.hk
  hb := O.hb
  hL := by have := O.hL; unfold Shape.H at this; show _ ≤ D.L ∧ _ ≤ D.L; omega
  KA := D.ι
  fKA := Fintype.ofFinite _
  capA k := elA (D.C y k)
  A1 k u z hu hc := by
    obtain ⟨τ, rfl⟩ := isColSh D O y hu
    rw [elA_cl] at hc
    obtain ⟨a, b, c, d⟩ := O.arith_cells y k τ z hc
    exact ⟨a, b.le, c, d.le⟩
  A2 k u z hu _ hz := by rw [elA_cl]; exact O.arith_window y k u z hz
  A3 k k' u z hu ne hc := by
    obtain ⟨τ, rfl⟩ := isColSh D O y hu
    rw [elA_cl] at hc ⊢
    exact O.S0 y ne τ z hc
  A4 k k' u u' z hu hu' _ _ ne hc hc' := by
    obtain ⟨τ, rfl⟩ := isColSh D O y hu
    obtain ⟨τ', rfl⟩ := isColSh D O y hu'
    rw [elA_cl] at hc hc'
    have := O.S1 y ne τ τ' z z hc hc'; omega
  A5 k k' u z hu ne hc hc' := by
    obtain ⟨τ, rfl⟩ := isColSh D O y hu
    rw [elA_cl] at hc hc'
    have := O.S1 y ne τ τ z (z + 1) hc hc'; omega
  KU := {u : KU // ∀ p, u ≠ D.lk p}
  fKU := Fintype.ofFinite _
  capU k := pnA (D.U y k.1)
  U1 N hN k q hA hB ht hc := by
    rw [pnA_ap] at hc
    have := O.up y k.1 k.2 q.1.1 q.1.2 q.2 (pg_par ((colSh D O y).mono N) (by omega) hA) (pg_par (fun i j h => Nat.cast_lt.2 (Fin.lt_def.1 h)) (by omega) hB) ht hc
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  jj := jn
  jinj := jn_inj
  j1 := jn_bd

end

namespace Src

variable {r : ℕ} (S : Src r) {N : ℕ}

theorem cod_last (hN : S.L + 10 ≤ N) : S.C N (N + 100 + S.f) = 2 * ((N : ℤ) + 100) := by
  have c := S.cod N (N + 100 + S.f)
  have e := S.xe_val N ⟨N + 100 + S.f, by omega⟩
  simp only at e
  have lo : ((N + 100 : ℤ) : ℝ) ≤ S.xe N (N + 100 + S.f) := by
    obtain ⟨s, hs⟩ := (S.rng N ((N + 100 : ℕ) : ℝ)).2 (Or.inl ⟨N + 100, le_rfl, rfl⟩)
    rw [e]
    have : S.xs N s ≤ S.xs N ⟨N + 100 + S.f, by omega⟩ := (S.mono N).monotone (Fin.le_def.2 (by have := s.2; show s.val ≤ N + 100 + S.f; omega))
    rw [hs] at this; push_cast at this ⊢; exact this
  have hi : S.xe N (N + 100 + S.f) ≤ ((N + 100 : ℤ) : ℝ) := by
    rw [e]
    rcases (S.rng N _).1 ⟨⟨N + 100 + S.f, by omega⟩, rfl⟩ with ⟨k, hk, h⟩ | ⟨i, h⟩
    · rw [h]; push_cast; exact_mod_cast hk
    · obtain ⟨p, p1, p2, p3, p4⟩ := S.wp i
      rw [h]; have : (p : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : p + 1 ≤ N)
      push_cast; linarith
  have h1 := (c.ge _).1 hi
  have h2 := (c.le _).1 lo
  omega

theorem code_low (hN : S.L + 10 ≤ N) (j : ℕ) (hj : j ≤ N + 100 + S.f) : 2 * ((N : ℤ) + 100 - j) ≤ S.C N (N + 100 + S.f - j) := by
  have K := S.ok N hN
  induction j with
  | zero => rw [Nat.sub_zero, S.cod_last hN]; push_cast; omega
  | succ j ih =>
    have h := ih (by omega)
    have := (K.2 (N + 100 + S.f - (j + 1)) (by omega)).2.1
    rw [show N + 100 + S.f - (j + 1) + 1 = N + 100 + S.f - j by omega] at this
    push_cast; omega

theorem code_up (hN : S.L + 10 ≤ N) (j : ℕ) (hj : j ≤ N + 100 + S.f) (h : 2 * (N : ℤ) - 12 ≤ S.C N (N + 100 + S.f - j)) : S.C N (N + 100 + S.f - j) = 2 * ((N : ℤ) + 100 - j) := by
  have K := S.ok N hN
  induction j with
  | zero => rw [Nat.sub_zero, S.cod_last hN]; push_cast; omega
  | succ j ih =>
    have k := K.2 (N + 100 + S.f - (j + 1)) (by omega)
    have v := K.1 (N + 100 + S.f - (j + 1)) (by omega)
    have v' := K.1 (N + 100 + S.f - j) (by omega)
    rw [show N + 100 + S.f - (j + 1) + 1 = N + 100 + S.f - j by omega] at k
    have h' := ih (by omega) (by have := k.1; omega)
    have a := k.2.1
    have b := k.2.2 (by omega)
    push_cast; omega

/-- the row number `m(x)` of the two notations: by the value of the column (the paper) and by its number (the caps) -/
theorem mm_PC (hN : S.L + 10 ≤ N) {t : ℕ} (ht : t < N + 101 + S.f) : mm N (S.C N t) = (PC (N + S.f) N t : ℤ) := by
  have e : t = N + 100 + S.f - (N + 100 + S.f - t) := by omega
  have lo := S.code_low hN (N + 100 + S.f - t) (by omega)
  have up := S.code_up hN (N + 100 + S.f - t) (by omega)
  rw [← e] at lo up
  unfold mm PC
  by_cases h : N + S.f ≤ t + 3 ∧ t ≤ N + S.f + 37
  · rw [if_pos h, if_pos (by have := up (by omega); omega)]; push_cast; rfl
  · rw [if_neg h, if_neg (fun k => h (by have := up (by omega); omega))]

theorem mm_PC' {i : ℕ} : mm N (2 * (i : ℤ)) = (PC N N i : ℤ) := by
  unfold mm PC; split_ifs with h h' h' <;> push_cast <;> omega

theorem nn_PR {z : ℕ} : nn N (z : ℤ) = (PR N N z : ℤ) := by
  unfold nn PR; split_ifs with h h' h' <;> push_cast <;> omega

end Src

/-! ### 4. The frame caps -/
/-- the names of the frame caps in the two notations -/
def frE {N f : ℕ} : Fr N f → {d : Ix0 // d.Ok N N f}
  | .a z s => ⟨.rdom (z + 1) s, by have := z.2; show _ ∧ _; omega⟩
  | .b z => ⟨.rD (z + 1), by have := z.2; show _ ∧ _; omega⟩
  | .c z => ⟨.rX (z + 2), by have := z.2; show _ ∧ _; omega⟩
  | .d t s => ⟨.cdom (t + 1) s, by have := t.2; show _ ∧ _; omega⟩
  | .e i => ⟨.cD (i + 1), by have := i.2; show _ ∧ _; omega⟩
  | .g i => ⟨.cX (i + 2), by have := i.2; show _ ∧ _; omega⟩
  | .l 0 => ⟨.L1, trivial⟩
  | .l 1 => ⟨.L2, trivial⟩
  | .l 2 => ⟨.L3, trivial⟩

theorem frE_bij {N f : ℕ} : Function.Bijective (frE : Fr N f → _) := by
  constructor
  · intro a b h
    have h := congrArg Subtype.val h
    rcases a with ⟨z, s⟩ | z | z | ⟨t, s⟩ | i | i | q <;> rcases b with ⟨z', s'⟩ | z' | z' | ⟨t', s'⟩ | i' | i' | q' <;> try fin_cases q
    all_goals try fin_cases q'
    all_goals simp [frE] at h ⊢
    all_goals first | (exact ⟨Fin.ext h.1, h.2⟩) | exact Fin.ext h
  · rintro ⟨d, h⟩
    rcases d with ⟨z, s⟩ | z | z | ⟨t, s⟩ | i | i | _ | _ | _
    · have h : _ ∧ _ := h; exact ⟨.a ⟨z - 1, by omega⟩ s, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · have h : _ ∧ _ := h; exact ⟨.b ⟨z - 1, by omega⟩, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · have h : _ ∧ _ := h; exact ⟨.c ⟨z - 2, by omega⟩, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · have h : _ ∧ _ := h; exact ⟨.d ⟨t - 1, by omega⟩ s, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · have h : _ ∧ _ := h; exact ⟨.e ⟨i - 1, by omega⟩, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · have h : _ ∧ _ := h; exact ⟨.g ⟨i - 2, by omega⟩, Subtype.ext (by simp only [frE]; congr 1; omega)⟩
    · exact ⟨.l 0, rfl⟩
    · exact ⟨.l 1, rfl⟩
    · exact ⟨.l 2, rfl⟩

theorem qd_T (α p q β p' q' c : ℝ) (w : Ell) (h1 : w.la = α) (h2 : w.mu = β) (h3 : 2 * w.la * w.c = α * (p + q)) (h4 : 2 * w.mu * w.d = β * (p' + q')) (h5 : w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho = α * (p * q) + β * (p' * q') + c) (P : Pl) :
    qd α p q β p' q' c P = T P.1 P.2 w.vec := by
  rw [← elA_T]; unfold qd elA; rw [af_apply, af_apply, h5, ← h1, ← h2]
  rw [← h1] at h3; rw [← h2] at h4
  linear_combination P.1.1 * h3 + P.2.1 * h4

/-- THE TWO LISTS OF THE FRAME CAPS AGREE:
SOURCE.
HAND PROOF. Both are `1 - (quadratic function)` with the same factors, the same centre and the same constant: comparison of the five numbers in each of the seven types.
FIDELITY. `N = N₁ = M₁`; `X` is the set of the columns that are not integers, `|X| = f`. `frE` is a bijection (`frE_bij`), so the two lists have the same caps. -/
theorem fcap_cap0 {r : ℕ} (S : Src r) {N : ℕ} (hN : S.L + 10 ≤ N) {X : Finset ℝ} (hX : X.card = S.f) (hc : ∀ t, t < N + 101 + S.f → S.xe N t = col N X t) (k : Fr N S.f) (P : Pl) :
    fcap (S.xe N) (S.C N) k P = T P.1 P.2 (cap0 N N X (frE k).1).vec := by
  have pr : ∀ z : ℕ, ((nn N (z : ℤ) : ℤ) : ℝ) = (PR N N z : ℝ) := fun z => by rw [Src.nn_PR]; push_cast; rfl
  have pc : ∀ i : ℕ, ((mm N (2 * (i : ℤ)) : ℤ) : ℝ) = (PC N N i : ℝ) := fun i => by rw [Src.mm_PC']; push_cast; rfl
  have md : ∀ z q : ℕ, (((z : ℤ) % (q : ℤ) : ℤ) : ℝ) = ((z % q : ℕ) : ℝ) := fun z q => by rw [← Int.natCast_mod]; push_cast; rfl
  rcases k with ⟨z, s⟩ | z | z | ⟨t, s⟩ | i | i | q
  · have a := pr (z + 1); have b := md (z + 1) 2
    push_cast at a b
    show cD _ _ P = T P.1 P.2 (PT4.Arith.eD _ _).vec
    unfold cD; apply qd_T <;> simp only [PT4.Arith.eD] <;> push_cast <;> (try rw [a, b]) <;> ring
  · have a := pr (z + 1); have b := md (z + 1) 3
    push_cast at a b
    show cD' _ _ P = T P.1 P.2 (PT4.Arith.eD' _ _).vec
    unfold cD'; apply qd_T <;> simp only [PT4.Arith.eD'] <;> push_cast <;> (try rw [a, b]) <;> ring
  · have a := pr (z + 2); have b := md (z + 2) 4
    push_cast at a b
    show cX' _ _ P = T P.1 P.2 (PT4.Arith.eX' _ _).vec
    unfold cX'; apply qd_T <;> simp only [PT4.Arith.eX'] <;> push_cast <;> (try rw [a, b]) <;> ring
  · have ht := t.2
    have a : ((mm N (S.C N (t + 1)) : ℤ) : ℝ) = (PC (N + X.card) N (t + 1) : ℝ) := by rw [hX, S.mm_PC hN (by omega)]; push_cast; rfl
    have b := md (t + 1) 2
    push_cast at b
    have e0 := hc t (by omega); have e1 := hc (t + 1) (by omega); have e2 := hc (t + 2) (by omega)
    show cE _ _ _ _ P = T P.1 P.2 (PT4.Arith.eC (col N X t) (col N X (t + 1)) (col N X (t + 2)) _).vec
    rw [e0, e1, e2]
    unfold cE; apply qd_T <;> simp only [PT4.Arith.eC, div_mul_eq_div_div] <;> push_cast <;> (try rw [a, b]) <;> ring
  · have a := pc (i + 1); have b := md (i + 1) 3
    push_cast at a b
    show cD _ _ P = T P.1 P.2 (PT4.Arith.eD _ _).vec
    unfold cD; apply qd_T <;> simp only [PT4.Arith.eD] <;> push_cast <;> (try rw [a, b]) <;> ring
  · have a := pc (i + 2); have b := md (i + 2) 4
    push_cast at a b
    show cX _ _ P = T P.1 P.2 (PT4.Arith.eX _ _).vec
    unfold cX; apply qd_T <;> simp only [PT4.Arith.eX] <;> push_cast <;> (try rw [a, b]) <;> ring
  · fin_cases q
    · show cL1 _ _ P = T P.1 P.2 (⟨15, 1, 64, N + 40, N + 45⟩ : Ell).vec
      unfold cL1; apply qd_T <;> push_cast <;> ring
    · show cL2 _ _ P = T P.1 P.2 (⟨15, 4, 256, N + 48, N + 45⟩ : Ell).vec
      unfold cL2; apply qd_T <;> push_cast <;> ring
    · show cL3 _ _ P = T P.1 P.2 (⟨1, 15, 64, N + 47, N + 56⟩ : Ell).vec
      unfold cL3; apply qd_T <;> push_cast <;> ring

section

variable {r : ℕ} {S KU : Type} [Finite KU] (D : Shape r S KU) (O : D.Ok) (y : S) {N : ℕ}

/-- the columns are the same -/
theorem xe_col (t : ℕ) : (srcSh D O y).xe N t = col N (PT4.Per.XF (D.ξ y)) t := by
  have e : PT4.Arith.colSet N (PT4.Per.XF (D.ξ y)) = Cols.ints N ∪ (srcSh D O y).nons := by
    unfold PT4.Arith.colSet Cols.ints Cols.nons
    rw [Finset.union_comm]; congr 1
    ext x; simp only [PT4.Per.mem_XF, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨Fintype.equivFin D.Λ a, by show D.ξ y _ = _; rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  unfold Cols.xe col
  rw [e]
  have c := (srcSh D O y).card N
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by rw [Finset.length_sort, c]; exact h)]; rfl
  · rw [List.getD_eq_default _ _ (by rw [Finset.length_sort, c]; omega)]

theorem sd_sv {n : ℕ} [NeZero n] (hn : 3 ≤ n) {x : Fin n → ℝ} {f : ℕ → ℝ} (hf : ∀ i, x i = f i.val) (i : Fin n) (p : ℝ × ℝ) : sd x i p = PT4.Cls.sv n f i.val p := by
  unfold sd
  by_cases h : i + 1 = 0
  · have v := last_val h hn
    rw [if_pos h, h, PT4.Cls.sv_cl (by omega), hf, hf]
    show -1 * (p.2 - (f i.val + f 0) * p.1 + f i.val * f 0) = _
    ring
  · have v := succ_val h hn
    rw [if_neg h, PT4.Cls.sv_reg (by have := (i + 1).2; omega), hf, hf, v]; ring

/-- the names of the vertices of the host in the two notations -/
noncomputable def nmE (hN : (srcSh D O y).L + 10 ≤ N) : ((srcSh D O y).host N hN).U → Ix (D.n N) (PT4.Arith.mm N) (D.Cp N N) r KU
  | .a i => .v ((i.val : ℕ) : ZMod (D.n N))
  | .b j => .u ((j.val : ℕ) : ZMod (PT4.Arith.mm N))
  | .c i true => .p i
  | .c i false => .q i
  | .k (.inl k) => .cap (.inl k)
  | .k (.inr k) => .cap (.inr (frE k))
  | .u (.inl k) => .l k.1
  | .u (.inr c) => .l (D.lk c)

/-- THE VERTICES OF THE HOSTS AGREE: the value of the vertex `u` of the host of this paper at a point is the value there of the vector with the name `nmE u` in the list of the shape.
SOURCE. "the vertices of R are the sides of A and of B, the caps and the cube forms", from [MF, Section A.7].
HAND PROOF. Sort by sort: a side is the chord of two consecutive columns or rows (the last one has the sign -1); the frame caps by `fcap_cap0`; the linking caps by the printed formula.
FIDELITY. `nmE` is a bijection of the names (`nmE_bij`), so the two lists of vertices are the same list. -/
theorem fn_lst (hN : (srcSh D O y).L + 10 ≤ N) (u : ((srcSh D O y).host N hN).U) (q : Pt r) : ((srcSh D O y).host N hN).fn u q = pnt q.1.1 q.1.2 q.2 (D.lst N N y (nmE D O y hN u)) := by
  have hc := (O.core _ _ le_rfl le_rfl).nm.card y
  have hf : (srcSh D O y).f = Fintype.card D.Λ := rfl
  unfold Shape.lst; rw [PT4.Dm.pnt_vec]
  rcases u with i | j | ⟨i, _ | _⟩ | k | k
  · have : (((i.val : ℕ) : ZMod (D.n N))).val = i.val := ZMod.val_cast_of_lt (by have := i.2; show i.val < N + Fintype.card D.Λ + 100 + 1; change i.val < N + 101 + (srcSh D O y).f at this; omega)
    show sd ((srcSh D O y).xs N) i q.1.1 = PT4.Cls.sv (D.n N) (D.cl N y) (((i.val : ℕ) : ZMod (D.n N))).val q.1.1
    rw [this, show D.n N = N + 101 + (srcSh D O y).f by unfold Shape.n; rw [hf]; omega]
    exact sd_sv (by omega) (fun i => ((srcSh D O y).xe_val N i).symm.trans (xe_col D O y i.val)) i _
  · have : (((j.val : ℕ) : ZMod (PT4.Arith.mm N))).val = j.val := ZMod.val_cast_of_lt (by have := j.2; exact this)
    show sd _ j q.1.2 = PT4.Cls.sv (PT4.Arith.mm N) (fun c => (c : ℝ)) (((j.val : ℕ) : ZMod (PT4.Arith.mm N))).val q.1.2
    rw [this]
    exact sd_sv (n := N + 101) (by omega) (fun i => rfl) j _
  · rfl
  · rfl
  · rcases k with k | k
    · exact elA_T _ _
    · exact fcap_cap0 _ hN (hc.trans hf.symm) (fun t _ => xe_col D O y t) k _
  · rcases k with k | c
    · exact pnA_ap _ _
    · show lk _ _ _ _ = pnt _ _ _ _
      rw [O.link, lk_apply, Shape.lk_val]; rfl

theorem nmE_bij (hN : (srcSh D O y).L + 10 ≤ N) : Function.Bijective (nmE D O y hN) := by
  have hn : D.n N = N + 101 + (srcSh D O y).f := by unfold Shape.n; show N + Fintype.card D.Λ + 100 + 1 = N + 101 + Fintype.card D.Λ; omega
  have va : ∀ i : Fin ((srcSh D O y).host N hN).nA, (((i.val : ℕ) : ZMod (D.n N))).val = i.val := fun i => ZMod.val_cast_of_lt (by rw [hn]; exact i.2)
  have vb : ∀ j : Fin ((srcSh D O y).host N hN).nB, (((j.val : ℕ) : ZMod (PT4.Arith.mm N))).val = j.val := fun j => ZMod.val_cast_of_lt j.2
  have : NeZero (D.n N) := ⟨by omega⟩
  have : NeZero (PT4.Arith.mm N) := ⟨by unfold PT4.Arith.mm; omega⟩
  constructor
  · intro u u' h
    rcases u with i | j | ⟨i, _ | _⟩ | (k | k) | (k | k) <;> rcases u' with i' | j' | ⟨i', _ | _⟩ | (k' | k') | (k' | k') <;> simp only [nmE, Ix.v.injEq, Ix.u.injEq, Ix.p.injEq, Ix.q.injEq, Ix.cap.injEq, Ix.l.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · have := congrArg ZMod.val h; rw [va, va] at this; exact congrArg _ (Fin.ext this)
    · have := congrArg ZMod.val h; rw [vb, vb] at this; exact congrArg _ (Fin.ext this)
    · rw [h]
    · rw [h]
    · exact congrArg _ (congrArg Sum.inl (Sum.inl.inj h))
    · exact congrArg _ (congrArg Sum.inr (frE_bij.1 h))
    · exact congrArg _ (congrArg Sum.inl (Subtype.ext h))
    · exact absurd h (k.2 _)
    · exact absurd h.symm (k'.2 _)
    · exact congrArg _ (congrArg Sum.inr (O.lki h))
  · rintro (i | j | k | i | i | k)
    · exact ⟨.a ⟨i.val, lt_of_lt_of_eq i.val_lt hn⟩, congrArg Ix.v (ZMod.natCast_zmod_val i)⟩
    · exact ⟨.b ⟨j.val, j.val_lt⟩, congrArg Ix.u (ZMod.natCast_zmod_val j)⟩
    · rcases k with k | k
      · exact ⟨.k (.inl k), rfl⟩
      · obtain ⟨k, rfl⟩ := frE_bij.2 k; exact ⟨.k (.inr k), rfl⟩
    · exact ⟨.c i true, rfl⟩
    · exact ⟨.c i false, rfl⟩
    · by_cases h : ∀ p, k ≠ D.lk p
      · exact ⟨.u (.inl ⟨k, h⟩), rfl⟩
      · push Not at h; obtain ⟨c, rfl⟩ := h; exact ⟨.u (.inr c), rfl⟩

end

end PL.N2.Ex

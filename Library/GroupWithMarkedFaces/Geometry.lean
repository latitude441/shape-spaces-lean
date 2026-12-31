/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Hosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proofs of Lemmas 3.6 and 3.7. Written from the Lean proof.

frameE is frameG for an edge in either direction; for the other direction use the inverse of the element.
geoG. The properties for one point come from the cut cone and from the first polytope. In the second case of the frame lemma the map is a multiple of the map of g, and this takes the vertex u of the host at v to the vertex u of the host at gv. This is the second case that the glueing allows. For one point y the second case does not occur: g would fix y, and no element that turns an edge fixes a point of S.
hostsA. First take hosts for all q, with n_q vertices. Then take the hosts at q0 again, rigid against the number of all other vertices. Move the hosts at (1, q) for the image of y under the inverse of g by the isometry g. The forms at (g, q) for y are the moved forms. The rigidity and the table are kept by a linear bijection. The coordinates are sums of regular functions of the moved point with constant factors, and G acts by regular maps.

=== STATEMENTS
* geoG : The cut cone with its caps has all properties that the glueing theorem needs: for each point of S the double description, and at each edge the frame lemma with two cases.
* hostsA : The hosts at the corners (1, q), moved by the isometries, are hosts at all corners (g, q); they are rigid, their coordinates are regular up to positive factors, and the hosts of one chosen orbit are rigid against the number of all other vertices.
-/

/-! # Group with marked faces: geometry

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp

open PT4.Fdm (TabR gl_core)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low RQ rq_rat reg_rq)

variable {D : ℕ} {G Q N L B ν st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype ν] [Fintype st] [MulAction G N] [MulAction G L] [MulAction G B]
  {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2} (S : GNam C)
  {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)]
  {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {H : Basic E0 H0 → N → EV (D + 2)} {s : EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)} (E : GEq T H s u f)
  (R : ∀ y, RlzJ C (H y) s (u y) (f y)) {ze : Basic E0 H0 → ν → ℝ} (zi : Function.Injective ze) (nf : ∀ (g : G) l, sh g (C.e0 l) = C.e1 l → ∀ y : Basic E0 H0, g • y ≠ y)
  {δ : ℝ} {e c : Basic E0 H0 → ℝ} {Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (P : Par S H s u f ze δ e c Tb)

include E R zi nf P in
/-- the frame at an edge -/
theorem frameE (hD : 0 < D) (v v' : G × Q) (hv : adjJ C v v') (j j' : Basic E0 H0) (Θ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2))
    (hΘ : ∀ i i', rrJ (μ := Mu ν) C v i = rrJ C v' i' → ∃ c' : ℝ, 0 < c' ∧ ∀ y, FG C Tb H s u ze e c j' (rrJ C v i) ⬝ᵥ Θ y = c' * (FG C Tb H s u ze e c j (rrJ C v i) ⬝ᵥ y)) :
    (j = j' ∧ ∃ a : ℝ, 0 < a ∧ ∀ y, Θ y = a • y) ∨ ∃ g : G, sh g v = v' ∧ j' = g • j ∧ ∃ a : ℝ, 0 < a ∧ ∀ z, Θ z = a • T g z := by
  obtain ⟨l, hl⟩ := hv
  have com : ∀ p, (∃ i, rrJ C (C.e0 l) i = p) → (∃ i, rrJ C (C.e1 l) i = p) → ∃ d : ℝ, 0 < d ∧ ∀ y, FG C Tb H s u ze e c j' p ⬝ᵥ Θ y = d * (FG C Tb H s u ze e c j p ⬝ᵥ y) := by
    rintro p ⟨i, h1⟩ ⟨i', h2⟩
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hΘ i i' (h1.trans h2.symm); rwa [h1] at this
    · have := hΘ i' i (h2.trans h1.symm); rwa [h2] at this
  obtain ⟨a, ha⟩ := C.at0 l
  obtain ⟨a', ha'⟩ := C.at1 l
  have m1 := fun i => com (.inl (C.tri l i)) ⟨.inl (C.q (C.e0 l) a i), by simp only [rrJ, C.qt, ha]⟩ ⟨.inl (C.q (C.e1 l) a' i), by simp only [rrJ, C.qt, ha']⟩
  have m2 := fun r => com (.inr (l, r)) ⟨.inr (a, r), by simp only [rrJ, ha]⟩ ⟨.inr (a', r), by simp only [rrJ, ha']⟩
  rcases frameG (T := T) zi hD (P.tp l) (v := C.e0 l) (w := C.e1 l) (fun g h => nf g l h) (h := fun y k => H y (C.tri l k)) (s := s) (t := fun y => tauF C (H y) (u y) l) (e := e) (c := c) (fun y => (P.sm y).e0) P.c0
      (fun y z h1 h2 h3 => tau_ker (R y) l h1 h2 h3) (fun g h y k z => by
        have := E.hH g y (C.tri l k) z; rwa [(turn S h).2.2] at this) E.hs (fun g h y z => by
        rcases tauF_sh S E g y l z with ⟨k1, -, -⟩ | ⟨-, -, k3⟩
        · rw [(turn S h).1, h] at k1; exact absurd k1 (C.ne l)
        · rwa [(turn S h).1] at k3) P.ei P.ci j j' Θ m1 m2 with h | ⟨g, h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨g, ?_, h2, h3⟩
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1
    · exact (turn S h1).2.1

variable {U : Q → Type} {x : ∀ v : G × Q, Basic E0 H0 → U v.2 → EV (D + 2)} (xe : ∀ (g : G) (v : G × Q) y (w : U v.2), x (sh g v) (g • y) w = T g (x v y w))

include E R zi nf P xe in
theorem geoG [Nonempty L] [∀ q, Nonempty (U q)] (hD : 0 < D) : GeoG (FG C Tb H s u ze e c) (fun y v => capJ C (H y) s (e y) v) f (rrJ C) (zfJ C) (adjJ C) x where
  ln j := ⟨s, fun y y0 hy => (R j).s_pos (fun n => hy (.inl n)) y0⟩
  k1 j y h1 h2 := k1G P.tr (R j) (P.pg j) (P.sm j) y h1 h2
  far j v y y0 h1 h2 := farG P.tr (R j) (P.pg j) (P.sm j) v y y0 h1 h2
  fn j p b := fzG P.tr (R j) (P.pg j) (P.sm j) p b
  fh j v b := (P.sm j).fh (R j) v b
  f0 b := by obtain ⟨l⟩ := ‹Nonempty L›; obtain ⟨a, -⟩ := C.at0 l; exact ⟨C.e0 l, .inr (a, .inl 0), id⟩
  fk j b y hy := (R j).fk b y fun n hn => by rintro ⟨v, m, rfl⟩; exact hy v (.inl m) hn
  fi b b' h := C.fi b b' fun n hn => h (.inl n) hn
  k0 := by
    rintro j (n | ⟨l, r⟩) hp y hy
    · exact (R j).k0 n (fun v m k => hp v (.inl m) (by rw [← k]; rfl)) y hy
    · obtain ⟨a, ha⟩ := C.at0 l; exact absurd (by simp only [rrJ, ha]) (hp (C.e0 l) (.inr (a, r)))
  jn := by
    have cv : ∀ l r, ¬ ∀ v i, rrJ (μ := Mu ν) C v i ≠ .inr (l, r) := fun l r hp => by obtain ⟨a, ha⟩ := C.at0 l; exact absurd (by simp only [rrJ, ha]) (hp (C.e0 l) (.inr (a, r)))
    rintro j (n | ⟨l, r⟩) (n' | ⟨l', r'⟩) c h1 h2 h
    · exact congrArg _ ((R j).jn n n' c h)
    · exact absurd h2 (cv _ _)
    · exact absurd h1 (cv _ _)
    · exact absurd h1 (cv _ _)
  frame v v' hv j j' Θ hΘ := by
    rcases frameE S E R zi nf P hD v v' hv j j' Θ hΘ with h | ⟨g, rfl, rfl, a, -, h⟩
    · exact .inl h
    · let w : U v.2 := Classical.arbitrary _
      exact .inr ⟨w, w, a, by rw [h, ← xe]⟩
  frd v v' hv j Θ hΘ := by
    rcases frameE S E R zi nf P hD v v' hv j j Θ hΘ with h | ⟨g, h1, h2, -⟩
    · exact h.2
    · obtain ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hv
      · exact absurd h2.symm (nf g l h1 j)
      · refine absurd ?_ (nf g⁻¹ l (sh_inj g (by rw [sh_inv, h1])) j)
        rw [inv_smul_eq_iff]; exact h2
  con := C.con
  edge := by obtain ⟨l⟩ := ‹Nonempty L›; exact ⟨C.e0 l, C.e1 l, l, .inl ⟨rfl, rfl⟩⟩
  irr := by rintro v v' ⟨l, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [C.ne l, (C.ne l).symm]

variable (hT : ∀ g g' z, T (g * g') z = T g (T g' z)) (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)

include E P hT ar Tr in
set_option maxHeartbeats 1000000 in
/-- the hosts at all corners -/
theorem hostsA (N0 : ℕ) (q0 : Q) (base : ∀ (q : Q) (N0 B' k' : ℕ), FServedG True B' k' E0 H0 N0 (fun y => capJ C (H y) s (e y) ((1 : G), q)) fun y i => FG C Tb H s u ze e c y (rrJ C ((1 : G), q) i)) :
    ∃ (U Sf : Q → Type) (_ : ∀ q, Fintype (U q)) (_ : ∀ q, Fintype (Sf q)) (x : ∀ v : G × Q, Basic E0 H0 → U v.2 → EV (D + 2)) (t : ∀ v : G × Q, Basic E0 H0 → Sf v.2 → EV (D + 2))
      (Z : ∀ v : G × Q, Option (Fin (D + 1) ⊕ J v.2 × (Fin 3 ⊕ Mu ν)) ⊕ Sf v.2 → U v.2 → Prop),
      (∀ q, N0 ≤ Fintype.card (U q)) ∧ HstJ (FG C Tb H s u ze e c) (fun y v => capJ C (H y) s (e y) v) (rrJ C) x t Z ∧ LkG (I := fun v : G × Q => Fin (D + 1) ⊕ J v.2 × (Fin 3 ⊕ Mu ν)) (S := fun v : G × Q => Sf v.2) Z x ∧
      (∀ (g : G) (v : G × Q) y (w : U v.2), x (sh g v) (g • y) w = T g (x v y w)) ∧ (∀ v w, ∃ κ : Basic E0 H0 → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, (Reg E0 H0 fun y => κ y * x v y w a)) ∧
      ∃ (x0 : Basic E0 H0 → U q0 → EV (D + 2)) (f0 : Basic E0 H0 → Sf q0 → EV (D + 2)) (n : Q → ℕ), RigC x0 f0 (Fintype.card B + ∑ v : G × Q, n v.2) (Fintype.card G) ∧ (∀ q, q ≠ q0 → Fintype.card (U q) = n q) ∧
        (∀ (a : G) y w, x (a, q0) y w = T a (x0 (a⁻¹ • y) w)) ∧ ∀ (a : G) y σ, ∃ c : ℝ, 0 < c ∧ ∀ z, t (a, q0) y σ ⬝ᵥ z = c * (f0 (a⁻¹ • y) σ ⬝ᵥ (T a).symm z) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : Q → ℕ, ∀ q, FServedE E0 H0 N0 (fun y => capJ C (H y) s (e y) ((1 : G), q)) (fun y i => FG C Tb H s u ze e c y (rrJ C ((1 : G), q) i)) fun U _ _ _ _ => Nat.card U = n q := by
    choose U S fU fS x f Z hN g1 g2 g3 g4 g5 g6 using fun q => base q N0 0 0
    exact ⟨fun q => Nat.card (U q), fun q => ⟨U q, S q, fU q, fS q, x q, f q, Z q, hN q, g1 q, g2 q, g3 q, g4 q, g5 q, (g6 q).1, rfl⟩⟩
  have base2 : ∀ q, FServedE E0 H0 N0 (fun y => capJ C (H y) s (e y) ((1 : G), q)) (fun y i => FG C Tb H s u ze e c y (rrJ C ((1 : G), q) i)) fun U _ _ x f => (q ≠ q0 → Nat.card U = n q) ∧ (q = q0 → RigC x f (Fintype.card B + ∑ v : G × Q, n v.2) (Fintype.card G)) := fun q => by
    by_cases e : q = q0
    · obtain ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, a7⟩ := base q N0 (Fintype.card B + ∑ v : G × Q, n v.2) (Fintype.card G)
      exact ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, fun h => absurd e h, fun _ => a7 trivial⟩
    · obtain ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, a7⟩ := hn q
      exact ⟨U, S, fU, fS, x, f, Z, a0, a1, a2, a3, a4, a5, a6, fun _ => a7, fun h => absurd h e⟩
  choose U Sf fU fS x f' Z hN g1 g2 g3 g4 g5 g6 g7 g8 using base2
  -- the images
  have key := fun v : G × Q => gl_core (K := Basic E0 H0) (h := fun y => capJ C (H y) s (e y) v) (h' := fun y => capJ C (H (v.1⁻¹ • y)) s (e (v.1⁻¹ • y)) ((1 : G), v.2)) (p := fun y i => FG C Tb H s u ze e c y (rrJ C v i))
    (p' := fun y i => FG C Tb H s u ze e c (v.1⁻¹ • y) (rrJ C ((1 : G), v.2) i)) (x := fun y => x v.2 (v.1⁻¹ • y)) (s := fun y => f' v.2 (v.1⁻¹ • y)) (Z := Z v.2) (fun y => g1 v.2 _) (fun y => g2 v.2 _) (fun y => g3 v.2 _)
    (fun _ => (T v.1).symm) (fun _ => 1) (fun _ _ => 1) (fun _ => one_pos) (fun _ _ => one_pos) (fun y z => by
      have := capJ_sh S E P.ei v.1 (v.1⁻¹ • y) ((1 : G), v.2) ((T v.1).symm z)
      rw [LinearEquiv.apply_symm_apply, sh_base, smul_inv_smul] at this
      rw [one_mul]; exact this) fun y i z => by
      have k : ∀ b : G, v.1 * 1 = b → FG C Tb H s u ze e c (v.1 • v.1⁻¹ • y) (rrJ C (b, v.2) i) ⬝ᵥ T v.1 ((T v.1).symm z) = FG C Tb H s u ze e c (v.1⁻¹ • y) (rrJ C ((1 : G), v.2) i) ⬝ᵥ (T v.1).symm z := by
        rintro _ rfl; exact cutG_sh S E (ze := ze) P.tg P.ei P.ci v.1 (v.1⁻¹ • y) ((1 : G), v.2) i ((T v.1).symm z)
      have := k v.1 (mul_one _)
      rw [LinearEquiv.apply_symm_apply, smul_inv_smul] at this
      rw [one_mul]; exact this
  choose t k1 k2 k3 using key
  refine ⟨U, Sf, fU, fS, fun v y w => T v.1 (x v.2 (v.1⁻¹ • y) w), t, fun v => Z v.2, hN, ⟨k1, k2, fun v y => k3 v y, fun v => g4 v.2⟩, fun v w t' ht => ?_, fun g v y w => ?_, fun v w => ?_, x q0, f' q0, n, g8 q0 rfl, fun q hq => by rw [← Nat.card_eq_fintype_card]; exact g7 q hq, fun _ _ _ => rfl, fun a y σ => ?_⟩
  · obtain ⟨y, Ψ, c, hc, -⟩ := g6 v.2 w t' ht
    refine ⟨v.1 • y, (T v.1).symm.trans Ψ, c, fun w' => ⟨(hc w').1, ?_⟩⟩
    show _ = c w' • Ψ ((T v.1).symm (T v.1 (x v.2 (v.1⁻¹ • v.1 • y) w')))
    rw [LinearEquiv.symm_apply_apply, inv_smul_smul]; exact (hc w').2
  · show T (g * v.1) (x v.2 ((g * v.1)⁻¹ • g • y) w) = T g (T v.1 (x v.2 (v.1⁻¹ • y) w))
    rw [hT, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
  · obtain ⟨κ, κ0, hκ⟩ := g5 v.2 w
    refine ⟨fun y => κ (v.1⁻¹ • y), fun y => κ0 _, fun a => ?_⟩
    have e1 : ∀ z : EV (D + 2), T v.1 z a = ∑ i, z i * T v.1 (Pi.single i 1) a := fun z => by
      conv_lhs => rw [show z = ∑ i, z i • (Pi.single i 1 : EV (D + 2)) from by ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, Finset.sum_apply]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    have e2 : (fun y : Basic E0 H0 => κ (v.1⁻¹ • y) * T v.1 (x v.2 (v.1⁻¹ • y) w) a) = fun y => ∑ i, κ (v.1⁻¹ • y) * x v.2 (v.1⁻¹ • y) w i * T v.1 (Pi.single i 1) a := funext fun y => by
      rw [e1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    show Reg E0 H0 fun y => κ (v.1⁻¹ • y) * T v.1 (x v.2 (v.1⁻¹ • y) w) a
    rw [e2]
    exact Reg.sum _ fun i => (reg_comp (hκ i) (ar v.1⁻¹)).mul (Tr v.1 i a)
  · exact hid_mul ((T a).symm) (g1 q0 (a⁻¹ • y)) (k1 (a, q0) y) (fun g u => (k2 (a, q0) y g u).trans (g2 q0 (a⁻¹ • y) g u).symm) (.inr σ)

end PT4.Gf

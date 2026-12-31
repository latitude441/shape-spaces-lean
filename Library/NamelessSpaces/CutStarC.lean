/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutStarB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.4, for all y in S. Written from the Lean proof.

At a corner v use the D + 1 facet forms divided by the depth e, and the form 1, as coordinates (cut_frame). In these coordinates the cap form is a fixed form, and the forms that belong to v are e times the forms of a limit star plus kappa w(l,r) times a form with coefficients of absolute value at most 1 (bdd2, pF_near). The limit star depends only on the vectors a^r_l. The theorem on good tables gives rational vectors a^r_l near a given table for which the limit star at each corner is good in the sense of the companion paper. So there is a tolerance such that each regular family of stars nearer than this to the limit star has hosts for each N. Choose a rational kappa below this tolerance and below the bounds of the cut cone. Then for each regular positive depth below a regular bound eps_1 the condition LcK holds for all y, and the families of stars at all corners are near their limit stars. pol_K gives (a) for each y with one table, and the property of the good stars gives (b); a linear change of coordinates and positive factors do not change that a family of stars has hosts (star_sc).

=== STATEMENTS
* star : For D >= 3 and a non-empty basic set S let the facet forms H_F, the vertices, the forms th(l) with the values -1 and 1 at the ends of l, and the slopes w(l,r) with absolute value at most 1 be regular on S, and let an element of G that takes an edge at a corner to an edge at this corner keep it. Then there are positive rational vectors a^r_l, one list for each orbit of edges, such that for given pairs (r, r') of names of cuts different from the first one the numbers a^0_l - 2 a^r_l + a^(r')_l are not 0 in any coordinate, a rational kappa in (0,1) and a positive regular function eps_1, such that for each positive regular function eps <= eps_1 the conclusion of Lemma 3.4 holds: K_y is a polytope with one table for all y, the P_v are simple polytopes with exactly the forms of I_v as facets, on the region U_v all other forms are positive, and each family of stars has hosts for each N.
-/

/-! # Nameless spaces: cut star c

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.St

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp PT4.Gf

open PT4.Fdm (TabR tab_open)

open PT4.Dm.Ct (hz hz_c hz_l hz_dot dns)

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply eqm_symm box_nhds)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low RQ rq_rat reg_rq)

/-- a star stays a star under a linear bijection and a positive factor -/
theorem star_sc {m : ℕ} {I : Type} [Fintype I] {h h' : EV m} {p p' : I → EV m} (S : Star h' p') (Φ : EV m ≃ₗ[ℝ] EV m) {a : ℝ} (a0 : 0 < a)
    (hh : ∀ y, h ⬝ᵥ y = a * (h' ⬝ᵥ Φ y)) (hp : ∀ e y, p e ⬝ᵥ y = a * (p' e ⬝ᵥ Φ y)) : Star h p := by
  have z : ∀ {x : ℝ}, a * x = 0 → x = 0 := fun h => (mul_eq_zero.1 h).resolve_left a0.ne'
  refine ⟨fun y h1 h2 => ?_, fun y y0 h1 h2 r c hc e => ?_, fun e => ?_, ?_⟩
  · have := S.pt (Φ y) (z (by rw [← hh]; exact h1)) fun e => z (by rw [← hp]; exact h2 e)
    exact (LinearEquiv.map_eq_zero_iff Φ).1 this
  · refine S.ind (Φ y) (fun k => y0 ((LinearEquiv.map_eq_zero_iff Φ).1 k)) (z (by rw [← hh]; exact h1)) (fun e => ?_) r c (fun e he => hc e ?_) ?_
    · have := h2 e; rw [hp] at this; exact nonneg_of_mul_nonneg_right this a0
    · rw [hp]; exact mul_ne_zero a0.ne' he
    · have key : ∀ y, (r • h' + ∑ e, c e • p' e) ⬝ᵥ Φ y = 0 := fun y => z (by
        have := congrArg (· ⬝ᵥ y) e
        simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, hh, hp] at this ⊢
        rw [← this, mul_add, Finset.mul_sum]
        congr 1; · ring
        · exact Finset.sum_congr rfl fun e _ => by ring)
      have := key (Φ.symm (r • h' + ∑ e, c e • p' e))
      rw [LinearEquiv.apply_symm_apply] at this
      exact dotProduct_self_eq_zero.1 this
  · obtain ⟨y, h1, h2, h3⟩ := S.fac e
    refine ⟨Φ.symm y, by rw [hh, LinearEquiv.apply_symm_apply, h1, mul_zero], by rw [hp, LinearEquiv.apply_symm_apply, h2, mul_zero], fun e' he => ?_⟩
    rw [hp, LinearEquiv.apply_symm_apply]; exact mul_pos a0 (h3 e' he)
  · obtain ⟨y, h1, h2⟩ := S.up
    refine ⟨Φ.symm y, ?_, fun e => ?_⟩
    · rw [hh, LinearEquiv.apply_symm_apply]; exact mul_neg_of_pos_of_neg a0 h1
    · rw [hp, LinearEquiv.apply_symm_apply]; exact mul_pos a0 (h2 e)

section

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

/-- the coordinates of a form in the frame `H/e`, `1` of a corner: the constant is the value at the vertex, the others are of the order e -/
theorem bdd2 (R : RlzJ C H s u f) (v : G) (t : EV (D + 2)) {e : ℝ} (e0 : 0 < e) (he : e * Kb C H s v t ≤ 1) (tv : |t ⬝ᵥ u v| ≤ 1) (i : Fin (D + 2)) :
    |(t ᵥ* iv (Md C H s v e)) i| ≤ 1 := by
  have dt := R.Md_det v e0.ne'
  have key : ∀ z : EV (D + 2), (t ᵥ* iv (Md C H s v e)) ⬝ᵥ z = dc C H s v t (Fin.last (D + 1)) * z (Fin.last (D + 1)) + ∑ m : Fin (D + 1), dc C H s v t m.castSucc * (e * z m.castSucc) := fun z => by
    have hz : Md C H s v e *ᵥ (iv (Md C H s v e) *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, mul_iv dt, Matrix.one_mulVec]
    rw [← Matrix.dotProduct_mulVec, dc_dot R v t]
    have a4 := Md_4 (C := C) (H := H) (s := s) v e (iv (Md C H s v e) *ᵥ z)
    have ac := Md_c (C := C) (H := H) (s := s) v e (iv (Md C H s v e) *ᵥ z)
    rw [hz] at a4 ac
    rw [← a4]; congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [ac, ← mul_assoc e, mul_inv_cancel₀ e0.ne', one_mul]
  have := key (Pi.single i 1)
  rw [dotProduct_single, mul_one] at this
  rw [this]
  refine Fin.lastCases ?_ (fun m => ?_) i
  · have : ∀ m : Fin (D + 1), (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) m.castSucc = 0 := fun m => Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne 1
    simp only [this, mul_zero, Finset.sum_const_zero, add_zero]
    rw [show (Pi.single (Fin.last (D + 1)) 1 : EV (D + 2)) (Fin.last (D + 1)) = 1 from Pi.single_eq_same _ _, mul_one, dc_4 R]; exact tv
  · have k4 : (Pi.single m.castSucc 1 : EV (D + 2)) (Fin.last (D + 1)) = 0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last m).ne' 1
    have km : ∀ m' : Fin (D + 1), (Pi.single m.castSucc 1 : EV (D + 2)) m'.castSucc = if m' = m then 1 else 0 := fun m' => by rw [Pi.single_apply]; simp
    simp only [k4, km, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have ds := dc_sum (C := C) (H := H) (s := s) v t
    have b1 := Finset.single_le_sum (f := fun m : Fin (D + 1) => |dc C H s v t m.castSucc|) (fun m _ => abs_nonneg _) (Finset.mem_univ m)
    have := abs_nonneg (dc C H s v t (Fin.last (D + 1)))
    rw [abs_mul, abs_of_pos e0]
    have : e * |dc C H s v t m.castSucc| ≤ e * Kb C H s v t := mul_le_mul_of_nonneg_left (by linarith) e0.le
    linarith

variable {ν : L → Type} [∀ l, Fintype (ν l)]

/-- the forms at a corner in the frame `H/e`, `1` -/
noncomputable def pF (C : CombJ D G N L B J) (v : G) (Tb : (l : L) → (Fin 3 ⊕ ν l) → Fin D → ℝ) (c : (l : L) → (Fin 3 ⊕ ν l) → ℝ) (ϑ : L → EV (D + 2)) :
    Fin (D + 1) ⊕ (Σ a : J v, Fin 3 ⊕ ν (C.ed v a)) → EV (D + 2)
  | .inl m => LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inl m)
  | .inr ⟨a, r⟩ => LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a, r⟩) - c (C.ed v a) r • ϑ (C.ed v a)

theorem cut_frame {v : G} {Tb : (l : L) → (Fin 3 ⊕ ν l) → Fin D → ℝ} {c : (l : L) → (Fin 3 ⊕ ν l) → ℝ} {ϑ th : L → EV (D + 2)} {e : ℝ} (e0 : 0 < e)
    (hϑ : ∀ l y, ϑ l ⬝ᵥ (Md C H s v e *ᵥ y) = th l ⬝ᵥ y) (i y) :
    cutD C Tb H s e (fun l r => c l r • th l) (rrD C v i) ⬝ᵥ y = e * (pF C v Tb c ϑ i ⬝ᵥ (Md C H s v e *ᵥ y)) := by
  rcases i with m | ⟨a, r⟩
  · show H (C.Hv v m) ⬝ᵥ y = e * (LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inl m) ⬝ᵥ _)
    rw [LSD_inl, Md_c, ← mul_assoc, mul_inv_cancel₀ e0.ne', one_mul]
  · show cutD C Tb H s e (fun l r => c l r • th l) (.inr ⟨C.ed v a, r⟩) ⬝ᵥ y = e * ((LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a, r⟩) - c (C.ed v a) r • ϑ (C.ed v a)) ⬝ᵥ _)
    rw [sub_dotProduct, smul_dotProduct, hϑ, LSD_inr, Md_4, cutD_dot, smul_eq_mul, smul_dotProduct, smul_eq_mul]
    have qt : ∀ i, C.Hv v (C.q v a i) = C.tri (C.ed v a) i := fun i => C.qt v a i
    simp only [Md_c, qt]
    have : ∑ i, Tb (C.ed v a) r i * (H (C.tri (C.ed v a) i) ⬝ᵥ y) = e * ∑ i, Tb (C.ed v a) r i * (e⁻¹ * (H (C.tri (C.ed v a) i) ⬝ᵥ y)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have := e0.ne'
      field_simp
    rw [this]; ring

theorem pF_near {v : G} {Tb : (l : L) → (Fin 3 ⊕ ν l) → Fin D → ℝ} {w : (l : L) → (Fin 3 ⊕ ν l) → ℝ} {ϑ : L → EV (D + 2)} {κ : ℝ} (κ0 : 0 < κ) (w1 : ∀ l r, |w l r| ≤ 1)
    (b : ∀ a i, |ϑ (C.ed v a) i| ≤ 1) (e a) : |pF C v Tb (fun l r => κ * w l r) ϑ e a - LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) e a| ≤ κ := by
  rcases e with m | ⟨a', r⟩
  · show |LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inl m) a - LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inl m) a| ≤ _
    rw [sub_self, abs_zero]; exact κ0.le
  · show |(LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a', r⟩) a - (κ * w (C.ed v a') r) * ϑ (C.ed v a') a) - LSD (ρ := fun a => ν (C.ed v a)) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a', r⟩) a| ≤ _
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, abs_of_pos κ0]
    have b3 : |w (C.ed v a') r| * |ϑ (C.ed v a') a| ≤ 1 * 1 := mul_le_mul (w1 _ r) (b a' a) (abs_nonneg _) zero_le_one
    rw [mul_assoc]; have := mul_le_mul_of_nonneg_left b3 κ0.le; linarith

end

/-- the conditions on a table for a smaller delta -/
theorem tab_mono {D : ℕ} {μ : Type} [Fintype μ] {δ δ' : ℝ} {α : (Fin 3 ⊕ μ) → Fin D → ℝ} (h : TabR δ' α) (d0 : 0 < δ) (d : δ ≤ δ') : TabR δ α :=
  ⟨d0, d.trans h.d1, h.lo, fun z b h1 h2 => h.four z b h1 fun r => (h2 r).trans d, h.gp, h.fac, h.dt⟩

/-- the orbit of an edge -/
def orbO (G : Type) {L : Type} [Group G] [MulAction G L] (l : L) : MulAction.orbitRel.Quotient G L := Quotient.mk (MulAction.orbitRel G L) l

variable {D : ℕ} {G Q N L B st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [Fintype st]
  [MulAction G L] {μ : MulAction.orbitRel.Quotient G L → Type} [∀ o, Fintype (μ o)] {K : MulAction.orbitRel.Quotient G L → Type} [∀ o, Finite (K o)] {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2}
  {E0 H0 : Finset (MvPolynomial st ℚ)}
  {H : Basic E0 H0 → N → EV (D + 2)} {s : EV (D + 2)} {u : Basic E0 H0 → G × Q → EV (D + 2)} {f : Basic E0 H0 → B → EV (D + 2)}
  {th : Basic E0 H0 → L → EV (D + 2)} {w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ}

/-- the cuts `E^r_l[y] = sum a^r_{l,H} H[y] - eps(y) (1 + kappa eta_r(y) tau_l[y])` together with the facet forms -/
noncomputable def cutS (C : CombJ D (G × Q) N L B fun v => J v.2) (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (H : Basic E0 H0 → N → EV (D + 2)) (s : EV (D + 2))
    (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (κ : ℝ) (ε : Basic E0 H0 → ℝ) (y : Basic E0 H0) : N ⊕ (Σ l : L, Fin 3 ⊕ μ (orbO G l)) → EV (D + 2) :=
  cutD C (fun l => Tb (orbO G l)) (H y) s (ε y) fun l r => (κ * w y l r) • th y l

/-- THE CONCLUSION OF THE LEMMA for one choice of the vectors, of kappa and of the function eps.
(a) There are finite sets `V v` and vectors `x y v a` such that for each y the vectors `f y b` (the vertices of `X_y` outside `V_0`) and `x y v a`
are the vertices, and the facet forms of `X_y`, the cuts and the `h_v` are the facet forms, of the cone over one polytope `K_y` (`Pol`: the cone
is generated by the vertices, each vertex and each facet is determined by its incidences, no two are proportional). The table of zeros is `ZK`; it
does not contain y. By `ZK` only facets of `X_y` contain a vertex outside `V_0`, and `x y v a` lies on `h_v`, on forms of `I_v` and on no other form.
`Star h_v I_v`: `P_v = {h_v = 0, I_v >= 0}` is a simple (d-1)-polytope, its facets are given by exactly the forms of `I_v`, and `U_v` has an inner
point. On `U_v = {h_v <= 0, I_v >= 0}` the form 1 is positive, and all facet forms and cuts that are not in `I_v` and all other `h_v'` are positive.
(b) `FServedG True`: the family `(h_v; I_v)` has hosts with at least M vertices, for each M. -/
def Concl (C : CombJ D (G × Q) N L B fun v => J v.2) (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (H : Basic E0 H0 → N → EV (D + 2)) (s : EV (D + 2)) (f : Basic E0 H0 → B → EV (D + 2))
    (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (κ : ℝ) (ε : Basic E0 H0 → ℝ) : Prop :=
  -- (a)
  (∃ (V : G × Q → Type) (_ : ∀ v, Fintype (V v)) (x : Basic E0 H0 → ∀ v, V v → EV (D + 2)) (inc : ∀ v, V v → Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → Prop),
    ∀ y, Pol (xK (f y) (x y)) (Sum.elim (cutS C Tb H s th w κ ε y) (capJ C (H y) s (ε y))) ∧
      (∀ p z, Sum.elim (cutS C Tb H s th w κ ε y) (capJ C (H y) s (ε y)) p ⬝ᵥ xK (f y) (x y) z = 0 ↔ ZK C inc p z)) ∧
  (∀ y v, Star (capJ C (H y) s (ε y) v) (fun i => cutS C Tb H s th w κ ε y (rrD C v i)) ∧
    ∀ z, z ≠ 0 → capJ C (H y) s (ε y) v ⬝ᵥ z ≤ 0 → (∀ i, 0 ≤ cutS C Tb H s th w κ ε y (rrD C v i) ⬝ᵥ z) →
      0 < s ⬝ᵥ z ∧ (∀ p, (∀ i, rrD C v i ≠ p) → 0 < cutS C Tb H s th w κ ε y p ⬝ᵥ z) ∧ ∀ v', v' ≠ v → 0 < capJ C (H y) s (ε y) v' ⬝ᵥ z) ∧
  -- (b)
  ∀ (v : G × Q) (M B' k' : ℕ), FServedG True B' k' E0 H0 M (fun y => capJ C (H y) s (ε y) v) fun y i => cutS C Tb H s th w κ ε y (rrD C v i)

theorem star (hD : 3 ≤ D) [Nonempty L] (hne : (Basic E0 H0).Nonempty)
    (orb : ∀ (g : G) (v : G × Q) (a b : J v.2), g • C.ed v a = C.ed v b → a = b)
    (Hr : ∀ n a, Reg E0 H0 fun y => H y n a) (sr : ∀ a, Reg E0 H0 fun _ => s a) (ur : ∀ v a, Reg E0 H0 fun y => u y v a) (fr : ∀ b a, Reg E0 H0 fun y => f y b a)
    (R : ∀ y, RlzJ C (H y) s (u y) (f y))
    (Tr : ∀ l a, Reg E0 H0 fun y => th y l a) (t0 : ∀ y l, th y l ⬝ᵥ u y (C.e0 l) = -1) (t1 : ∀ y l, th y l ⬝ᵥ u y (C.e1 l) = 1)
    (wr : ∀ l r, Reg E0 H0 fun y => w y l r) (w1 : ∀ y l r, |w y l r| ≤ 1)
    (tr : ∀ o, K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)) (tn : ∀ o k, (tr o k).1 ≠ .inl 0 ∧ (tr o k).2 ≠ .inl 0) :
    ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (κ : ℚ) (ε1 : Basic E0 H0 → ℝ),
      -- the vectors a^r_l
      ((∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) ∧ (∀ o k i, Tb o (.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧ ∃ δ, ∀ o, TabR δ (Tb o)) ∧
      -- the number kappa and the bound for eps
      (0 < κ ∧ κ < 1) ∧ (Reg E0 H0 ε1 ∧ ∀ y, 0 < ε1 y) ∧
      ∀ ε : Basic E0 H0 → ℝ, Reg E0 H0 ε → (∀ y, 0 < ε y ∧ ε y ≤ ε1 y) →
        Concl C Tb H s f th w κ ε := by
  classical
  have hD2 : 2 ≤ D := by omega
  have FH : FamHostG True (D + 2) := (by obtain ⟨r, rfl⟩ : ∃ r, D = r + 3 := ⟨D - 3, by omega⟩; exact PT4.Fdm.W.Sy.famHostW r)
  -- for each orbit of edges a table near which all is well
  have tabs : ∀ o : MulAction.orbitRel.Quotient G L, ∃ (δ : ℝ) (W' : Set ((Fin 3 ⊕ μ o) → Fin D → ℝ)) (α0 : (Fin 3 ⊕ μ o) → Fin D → ℝ), IsOpen W' ∧ α0 ∈ W' ∧
      ∀ α ∈ W', TabR δ α ∧ ∀ k i, α (.inl 0) i - 2 * α (tr o k).1 i + α (tr o k).2 i ≠ 0 := fun o => by
    obtain ⟨δ, W, oW, nW, hW⟩ := tab_open (μ o) hD2
    have o3 : ∀ x : K o × Fin D, IsOpen {α : (Fin 3 ⊕ μ o) → Fin D → ℝ | α (.inl 0) x.2 - 2 * α (tr o x.1).1 x.2 + α (tr o x.1).2 x.2 ≠ 0} := fun s => isOpen_ne_fun (by fun_prop) continuous_const
    have d3 := dense_iInter_of_isOpen o3 fun x : K o × Fin D => trip_dense (tn o x.1).1 (tn o x.1).2 x.2
    obtain ⟨α0, w0, t0'⟩ := d3.inter_open_nonempty W oW nW
    exact ⟨δ, _, α0, oW.inter (isOpen_iInter_of_finite o3), ⟨w0, t0'⟩, fun α h => ⟨hW α h.1, fun k i => Set.mem_iInter.1 h.2 (k, i)⟩⟩
  choose δo W' α0 oW' mW' hW' using tabs
  have : Finite (MulAction.orbitRel.Quotient G L) := Quotient.finite _
  -- one delta for all orbits
  obtain ⟨δ, δ0, δl⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ o, δ ≤ δo o := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ o, δ < δo o := eventually_all.2 fun o => gt_mem_nhds (hW' o _ (mW' o)).1.d0
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨r / 2, half_pos r0, fun o => (hr (y := r / 2) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos r0)]; linarith) o).le⟩
  have hW : ∀ o, ∀ α ∈ W' o, TabR δ α := fun o α h => tab_mono (hW' o α h).1 δ0 (δl o)
  have near : ∀ᶠ T : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ in 𝓝 α0, ∀ o, T o ∈ W' o := by
    rw [eventually_all]; intro o
    exact (continuous_apply o).continuousAt (x := α0) ((oW' o).mem_nhds (mW' o))
  obtain ⟨T0, hT0, Ta, -, TG⟩ := goodTablesD hD2 FH μ (fun v : G × Q => J v.2) C.ax C.q (fun v a => orbO G (C.ed v a)) C.qp (fun v a b h => by
      have h : orbO G (C.ed v a) = orbO G (C.ed v b) := h
      obtain ⟨g, hg⟩ : C.ed v b ∈ MulAction.orbit G (C.ed v a) := Quotient.exact h.symm
      exact orb g v a b hg) δ α0 (near.mono fun T h o => hW _ _ (h o)) _ near
  choose S0 εg εg0 HG using TG
  let Tb : (l : L) → (Fin 3 ⊕ μ (orbO G l)) → Fin D → ℝ := fun l => T0 (orbO G l)
  have hT : ∀ l, TabR δ (Tb l) := fun l => hW _ _ (hT0 _)
  -- the simple polytopes near the limit stars
  choose V fV inc wv shift cont alg ac simp1 fc ev using fun v => starVert hD2 _ (hz D) (LSD (C.q v) fun a => Tb (C.ed v a)) (S0 v)
  have ev' : ∀ v, ∃ ε : ℝ, 0 < ε ∧ ∀ p : Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → EV (D + 2), (∀ e a, |p e a - LSD (C.q v) (fun a => Tb (C.ed v a)) e a| < ε) →
      Star (hz D) p ∧ (∀ f, wv v p f ≠ 0 ∧ hz D ⬝ᵥ wv v p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ wv v p f ∧ (p e ⬝ᵥ wv v p f = 0 ↔ inc v f e)) ∧
        ∀ y, hz D ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∃ c : V v → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • wv v p f := fun v => by
    obtain ⟨ε, ε0, h⟩ := Metric.eventually_nhds_iff.1 (ev v)
    exact ⟨ε, ε0, fun p hp => h ((dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun a => hp e a)⟩
  choose εv εv0 HV using ev'
  -- the number kappa
  obtain ⟨κ, κ0, κ1, κ2, κ3⟩ : ∃ κ : ℚ, 0 < (κ : ℝ) ∧ (κ : ℝ) ≤ 1 / 2000 ∧ 2 * (κ : ℝ) ≤ δ ∧ ∀ v, (κ : ℝ) < εg v ∧ (κ : ℝ) < εv v := by
    obtain ⟨l⟩ := ‹Nonempty L›
    have h : ∀ᶠ κ : ℝ in 𝓝 0, κ < 1 / 2000 ∧ κ < δ / 2 ∧ ∀ v, κ < εg v ∧ κ < εv v :=
      (gt_mem_nhds (by norm_num)).and ((gt_mem_nhds (half_pos (hT l).d0)).and (eventually_all.2 fun v => (gt_mem_nhds (εg0 v)).and (gt_mem_nhds (εv0 v))))
    obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨κ, a, b⟩ := exists_rat_btwn r0
    obtain ⟨h1, h2, h3⟩ := hr (y := (κ : ℝ)) (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos a]; exact b)
    exact ⟨κ, a, h1.le, by linarith, h3⟩
  -- the bound for eps
  obtain ⟨e1, er1, he1⟩ := depth_e (C := C) (s := fun _ => s) Hr sr ur fr R
  have Kp : ∀ y v l, 0 < Kb C (H y) s v (th y l) := fun y v l => (abs_nonneg _).trans_lt (bddE (R y) v (th y l) one_pos le_rfl 0)
  obtain ⟨ε1, εr1, hε1⟩ := fam_low (E0 := E0) (H0 := H0) (ι := Option (L ⊕ ((G × Q) × L)))
    (fun i y => match i with
      | none => e1 y
      | some (.inl l) => e1 y * (Bf (u y) (f y) (th y l))⁻¹
      | some (.inr p) => (Kb C (H y) s p.1 (th y p.2))⁻¹) (by
      rintro (_ | l | ⟨v, l⟩)
      · exact er1
      · exact er1.mul (Reg.inv (Bf_reg Hr ur fr R (Tr l)) fun y => (Bf_pos _).ne')
      · exact Reg.inv (Kb_reg (s := fun _ => s) Hr sr R v (Tr l)) fun y => (Kp y v l).ne') (by
      rintro (_ | l | ⟨v, l⟩) y
      · exact (he1 y).1
      · exact mul_pos (he1 y).1 (inv_pos.2 (Bf_pos _))
      · exact inv_pos.2 (Kp y v l))
  refine ⟨T0, κ, ε1, ⟨fun o r i => ⟨by have := (hW _ _ (hT0 o)).lo r i; linarith, ?_⟩, fun o k i => (hW' o _ (hT0 o)).2 k i, δ, fun o => hW _ _ (hT0 o)⟩,
    ⟨by exact_mod_cast κ0, by have : (κ : ℝ) < 1 := by linarith
                              exact_mod_cast this⟩, ⟨εr1, fun y => (hε1 y).1⟩, fun ε εr hε => ?_⟩
  · obtain ⟨x, hx⟩ := Ta o r i; exact ⟨x, hx.symm⟩
  have e0 := fun y => (hε y).1
  have a1 : ∀ y, ε y ≤ e1 y := fun y => (hε y).2.trans ((hε1 y).2.2 none).le
  have a2 : ∀ y l, ε y * Bf (u y) (f y) (th y l) ≤ e1 y := fun y l => by
    have : ε y ≤ e1 y * (Bf (u y) (f y) (th y l))⁻¹ := (hε y).2.trans ((hε1 y).2.2 (some (.inl l))).le
    rwa [← div_eq_mul_inv, le_div_iff₀ (Bf_pos _)] at this
  have a3 : ∀ y v l, ε y * Kb C (H y) s v (th y l) ≤ 1 := fun y v l => by
    have : ε y ≤ (Kb C (H y) s v (th y l))⁻¹ := (hε y).2.trans ((hε1 y).2.2 (some (.inr ⟨v, l⟩))).le
    rwa [inv_eq_one_div, le_div_iff₀ (Kp y v l)] at this
  have SS : ∀ y, SmJ C (H y) s (f y) (ε y) := fun y => smJ_mono (R y) (he1 y).2.2 (e0 y) (a1 y)
  have PP : ∀ y, LcK C δ (H y) s (ε y) fun l r => ((κ : ℝ) * w y l r) • th y l := fun y => by
    have b1 : ∀ l, 1 ≤ Bf (u y) (f y) (th y l) := fun l => by
      unfold Bf
      have := add_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => mul_self_nonneg (th y l ⬝ᵥ u y v)) (Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => mul_self_nonneg (th y l ⬝ᵥ f y b))
      linarith
    refine lcK_of (R y) (he1 y).2.2 (t0 y) (t1 y) (Mb := fun l => Bf (u y) (f y) (th y l)) b1 (fun l v => ?_) (fun l b => ?_) κ0 κ1 κ2 (w1 y) (e0 y) (a2 y)
    · have := Bf_bd (R y) (th y l) (y := u y v) fun n => ((R y).un n v).1
      rwa [(R y).us, mul_one] at this
    · have := Bf_bd (R y) (th y l) (y := f y b) fun n => ((R y).fn n b).1
      rwa [(R y).fs, mul_one] at this
  -- the frame of a corner
  have dt := fun y v => (R y).Md_det v (e0 y).ne'
  have Mr := fun v i j => Md_reg (C := C) (s := fun _ => s) Hr sr εr e0 v i j
  let ϑ : Basic E0 H0 → G × Q → L → EV (D + 2) := fun y v l => th y l ᵥ* iv (Md C (H y) s v (ε y))
  have hϑ : ∀ j v l y, ϑ j v l ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y) = th j l ⬝ᵥ y := fun j v l y => by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, iv_mul (dt j v), Matrix.one_mulVec]
  have ϑr : ∀ v l i, Reg E0 H0 fun y => ϑ y v l i := fun v l i => Reg.dot (Tr l) fun j => Reg.iv (Mr v) (fun y => dt y v) j i
  let p' : ∀ (v : G × Q), Basic E0 H0 → Fin (D + 1) ⊕ (Σ a : J v.2, Fin 3 ⊕ μ (orbO G (C.ed v a))) → EV (D + 2) := fun v j =>
    pF C v Tb (fun l r => (κ : ℝ) * w j l r) (ϑ j v)
  have clo : ∀ v j e a, |p' v j e a - LSD (ρ := fun a => μ (orbO G (C.ed v a))) (C.q v) (fun a => Tb (C.ed v a)) e a| ≤ κ := fun v j e a =>
    pF_near (C := C) (v := v) (ν := fun l => μ (orbO G l)) (Tb := Tb) (ϑ := ϑ j v) κ0 (w1 j) (fun a' i => by
      have tv : |th j (C.ed v a') ⬝ᵥ u j v| ≤ 1 := by
        rcases C.only (C.ed v a') v fun i => ⟨_, C.qt v a' i⟩ with h | h
        · have := t0 j (C.ed v a'); rw [← h] at this; rw [this]; simp
        · have := t1 j (C.ed v a'); rw [← h] at this; rw [this]; simp
      exact bdd2 (R j) v (th j (C.ed v a')) (e0 j) (a3 j v _) tv i) e a
  have capM : ∀ v j y, capJ C (H j) s (ε j) v ⬝ᵥ y = ε j * (hz D ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y)) := fun v j y => by
    rw [hz_dot, capJ_dot, Md_4]
    simp only [Md_c]
    rw [← Finset.mul_sum, mul_sub, ← mul_assoc, mul_inv_cancel₀ (e0 j).ne', one_mul]; ring
  have cutM : ∀ v j e y, cutS C T0 H s th w κ ε j (rrD C v e) ⬝ᵥ y = ε j * (p' v j e ⬝ᵥ (Md C (H j) s v (ε j) *ᵥ y)) := fun v j e y =>
    cut_frame (C := C) (v := v) (ν := fun l => μ (orbO G l)) (Tb := Tb) (c := fun l r => (κ : ℝ) * w j l r) (e0 j) (hϑ j v) e y
  have hv := fun v j => HV v (p' v j) fun e a => (clo v j e a).trans_lt (κ3 v).2
  have St : ∀ y v, Star (capJ C (H y) s (ε y) v) fun i => cutS C T0 H s th w κ ε y (rrD C v i) := fun y v =>
    star_sc (hv v y).1 (eqm (dt y v)) (e0 y) (capM v y) (cutM v y)
  refine ⟨⟨V, fV, fun y v a => (eqm (dt y v)).symm (wv v (p' v y) a), inc, fun y => ?_⟩, fun y v => ⟨St y v, fun z z0 h1 h2 => ⟨((SS y).nc v z z0 (fun m => h2 (.inl m)) h1).1, farL hT (R y) (PP y) (SS y) v z z0 h1 h2⟩⟩, fun v M B' k' => ?_⟩
  · have ap : ∀ v a, Md C (H y) s v (ε y) *ᵥ (eqm (dt y v)).symm (wv v (p' v y) a) = wv v (p' v y) a := fun v a => (eqm (dt y v)).apply_symm_apply _
    refine pol_K (by omega) hT (R y) (PP y) (SS y) (St y) (fun v a => ⟨?_, ?_, fun i => ?_⟩) (fun v z h1 h2 => ?_) ac
    · exact fun k => ((hv v y).2.1 a).1 ((LinearEquiv.map_eq_zero_iff _).1 k)
    · rw [capM, ap, ((hv v y).2.1 a).2.1, mul_zero]
    · have e := cutM v y i ((eqm (dt y v)).symm (wv v (p' v y) a))
      rw [ap] at e
      have e : cutD C Tb (H y) s (ε y) (fun l r => ((κ : ℝ) * w y l r) • th y l) (rrD C v i) ⬝ᵥ (eqm (dt y v)).symm (wv v (p' v y) a) = _ := e
      obtain ⟨b1, b2⟩ := ((hv v y).2.1 a).2.2 i
      rw [e]
      exact ⟨mul_nonneg (e0 y).le b1, by rw [mul_eq_zero, or_iff_right (e0 y).ne']; exact b2⟩
    · obtain ⟨c, c0, hc⟩ := (hv v y).2.2 (eqm (dt y v) z) ((mul_eq_zero.1 ((capM v y z).symm.trans h1)).resolve_left (e0 y).ne') fun i =>
        nonneg_of_mul_nonneg_right ((h2 i).trans_eq (cutM v y i z)) (e0 y)
      refine ⟨c, c0, ?_⟩
      apply (eqm (dt y v)).injective
      rw [hc, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, LinearEquiv.apply_symm_apply]
  · have sg : ∀ (i m : Fin (D + 2)), (Pi.single i 1 : EV (D + 2)) m ∈ RQ := fun i m => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    have := HG v st E0 H0 hne M B' k' (fun _ => (hz D)) (p' v) (fun a => reg_rq (by
        refine Fin.lastCases ?_ (fun m => ?_) a
        · rw [hz_l]; exact neg_mem (by exact_mod_cast rq_rat 40)
        · rw [hz_c]; exact one_mem _)) (by
      rintro (m | ⟨a, r⟩) i
      · exact reg_rq (sg _ _)
      · show Reg E0 H0 fun y => LSD (ρ := fun a => μ (orbO G (C.ed v a))) (C.q v) (fun a => Tb (C.ed v a)) (.inr ⟨a, r⟩) i - ((κ : ℝ) * w y (C.ed v a) r) * ϑ y v (C.ed v a) i
        refine Reg.sub (reg_rq ?_) (((Reg.const κ).mul (wr _ r)).mul (ϑr _ _ _))
        simp only [LSD, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_mem (sum_mem fun i _ => mul_mem (Ta _ _ _) (sg _ _)) (sg _ _)) (fun j a => by rw [sub_self, abs_zero]; exact εg0 v)
      fun j e a => (clo v j e a).trans_lt (κ3 v).1
    exact this.gl (M := fun y => Md C (H y) s v (ε y)) (fun y => dt y v) (Mr v) ε (fun y _ => ε y) e0 (fun y _ => e0 y) (fun j y => capM v j y) fun j e y => cutM v j e y

end PL.N2.St

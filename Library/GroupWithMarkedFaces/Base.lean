/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Corner
public import Library.GroupWithMarkedFaces.Depth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.2. Written from the Lean proof.

frm_ex. At the corner (1, q0) the D + 1 facet forms and the first coordinate are the rows of an invertible matrix M, because the corner is simple. Put W_g = T_g M^(-1), where T_g is the map of the isometry g. The map T_g keeps the first coordinate and takes facet forms to facet forms of the same colour. So the coordinates of W_g are the forms at the corner (g, q0) and the first coordinate, and W_(hg) = T_h W_g. The entries are algebraic constants, which are regular on S.
shear_ex. A shear moves a point z to z + n h(z) e. Each of the finitely many wanted numbers is then a + n b with b > 0, or a + n b + n^2 c with c > 0, where a, b and c are regular on S. There is a regular function n1 > 1 with a + n1 b > 0 for each number of the first kind and n1 c > (1 + a^2) + (1 + b^2) for each number of the second kind, and each n >= n1 has these properties. Put n(y) = the sum over h in G of n1(hy). It is regular and invariant and not less than n1.
scmb_pol. The polytope with coloured facets is a polytope in the sense of a list of vertices and a list of forms.

=== STATEMENTS
* frm_ex : For the constant polytope with coloured facets and corners G x Q there are matrices W_g, one at each corner (g, q0), whose coordinates are the D + 1 facet forms of the corner and the first coordinate, with W_(hg) = T_h W_g and with regular entries.
* shear_ex : There is a regular function n on S that G does not change such that after the shear by n(y) all forms of each block are positive at the other corners and on the other blocks, the facet forms of the polytope that are not at the corner of a block are positive on this block, and all first coordinates are positive.
* scmb_pol : The polytope with coloured facets is given by its list of vertices and its list of facet forms.
-/

/-! # Group with marked faces: base

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd PT4.Dma PT4.Syd

open PT4.Pa (iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

/-- copies of A, one for each element of G; h carries the copy g to the copy h g -/
def Orb (G A : Type) : Type := G × A

instance (G A : Type) [Fintype G] [Fintype A] : Fintype (Orb G A) := inferInstanceAs (Fintype (G × A))

instance (G A : Type) [Group G] : MulAction G (Orb G A) where
  smul h p := (h * p.1, p.2)
  one_smul p := Prod.ext (one_mul _) rfl
  mul_smul a b p := Prod.ext (mul_assoc _ _ _) rfl

section

variable {D : ℕ} {N C : Type} [Fintype N] [Fintype C] {X : SCmb D N C} {H : N → EV (D + 2)} {s : EV (D + 2)} {u : C → EV (D + 2)} (R : SRl X H s u)

theorem c_inj (X : SCmb D N C) (v) : Function.Injective (X.c v) := fun i j h => by rw [← X.lc v i, h, X.lc]

include R in
/-- the coloured polytope is a polytope -/
theorem scmb_pol : Pol u H := by
  have hz : ∀ v n, H n ⬝ᵥ u v = 0 ↔ ∃ m, X.c v m = n := fun v n => (R.un n v).2
  have hs : ∀ v, s ⬝ᵥ u v ≠ 0 := fun v => by rw [R.us]; exact one_ne_zero
  have nn : ∀ n v, 0 ≤ H n ⬝ᵥ u v := fun n v => (R.un n v).1
  refine ⟨nn, ⟨s, fun v => by rw [R.us]; exact one_pos⟩, fun n => ?_, fun v y h => R.uk v y fun i => h _ ((hz v _).2 ⟨i, rfl⟩), fun n y h => ?_, fun v w c h => ?_, fun n n' c h => ?_, R.comp⟩
  · obtain ⟨v, i, rfl⟩ := X.cov n
    refine ⟨X.fl v i, lt_of_le_of_ne (nn _ _) fun q => ?_⟩
    obtain ⟨m, hm⟩ := (hz _ _).1 q.symm
    have : m = i := by rw [← X.lc (X.fl v i) m, hm, X.lc]
    subst this; exact X.f2 v m hm
  · obtain ⟨v, i, rfl⟩ := X.cov n
    exact kf_simple (hv := X.c v) nn R.comp (c_inj X v) (hz v) (R.uk v) (hs v) i y h
  · have c1 : c = 1 := by have := congrArg (s ⬝ᵥ ·) h; simp only [dotProduct_smul, R.us, smul_eq_mul, mul_one] at this; exact this.symm
    rw [c1, one_smul] at h
    refine (X.inj v w fun i => ?_).symm
    obtain ⟨m, hm⟩ := (hz w (X.c v i)).1 (by rw [h]; exact (hz v _).2 ⟨i, rfl⟩)
    have : m = i := by rw [← X.lc w m, hm, X.lc]
    subst this; exact hm.symm
  · obtain ⟨v, i, rfl⟩ := X.cov n
    exact jf_simple (hv := X.c v) (c_inj X v) (hz v) (R.uk v) (hs v) h

end

section

variable {D : ℕ} {N G Q st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H (Pi.single 0 1) u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (h0 : ∀ g y, T g y 0 = y 0)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z)) {E0 H0 : Finset (MvPolynomial st ℚ)}
  (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a) (q0 : Q)

/-- THE FRAMES at the corners (g, q0): the coordinates are the forms of the corner and the first coordinate; they move with the group -/
structure Frm (X : SCmb D N (G × Q)) (H : N → EV (D + 2)) (u : G × Q → EV (D + 2)) (T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (q0 : Q) (W : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) : Prop where
  d : ∀ g, (W g).det ≠ 0
  w2 : ∀ g j z, H (X.c (g, q0) j) ⬝ᵥ (W g *ᵥ z) = eh D j ⬝ᵥ z
  w0 : ∀ g z, (W g *ᵥ z) 0 = z (Fin.last (D + 1))
  w3 : ∀ g, W g *ᵥ ez D = u (g, q0)
  w4 : ∀ h g z, W (h * g) *ᵥ z = T h (W g *ᵥ z)

include cc R hH h0 hT Hr Tr in
theorem frm_ex : ∃ W : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ, Frm X H u T q0 W ∧ ∀ g i j, Reg E0 H0 fun _ => W g i j := by
  let M := PT4.Dma.fm (fun m => H (X.c ((1 : G), q0) m)) (Pi.single 0 1)
  have dM : M.det ≠ 0 := PT4.Dma.fm_det (x := u ((1 : G), q0)) (by rw [R.us]; exact one_ne_zero) (R.uk _)
  let W : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun g => LinearMap.toMatrix' (T g).toLinearMap * iv M
  have hW : ∀ g z, W g *ᵥ z = T g (iv M *ᵥ z) := fun g z => by
    show (LinearMap.toMatrix' (T g).toLinearMap * iv M) *ᵥ z = _
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]; rfl
  have w2 : ∀ g j z, H (X.c (g, q0) j) ⬝ᵥ (W g *ᵥ z) = eh D j ⬝ᵥ z := fun g j z => by
    have e : X.c (g, q0) j = g • X.c ((1 : G), q0) j := by rw [← cc]; exact congrArg (fun a => X.c (a, q0) j) (mul_one g).symm
    rw [e, hW, hH, ← PT4.Dma.fm_c (fun m => H (X.c ((1 : G), q0) m)) (Pi.single 0 1), Matrix.mulVec_mulVec, mul_iv dM, Matrix.one_mulVec]; simp [eh]
  have w0 : ∀ g z, (W g *ᵥ z) 0 = z (Fin.last (D + 1)) := fun g z => by
    rw [hW, h0, ← s0_dot (iv M *ᵥ z), ← PT4.Dma.fm_l (fun m => H (X.c ((1 : G), q0) m)) (Pi.single 0 1), Matrix.mulVec_mulVec, mul_iv dM, Matrix.one_mulVec]
  refine ⟨W, ⟨fun g => ?_, w2, w0, fun g => ?_, fun h g z => by rw [hW, hW, hT]⟩, fun g i j => ?_⟩
  · show (LinearMap.toMatrix' (T g).toLinearMap * iv M).det ≠ 0
    rw [Matrix.det_mul, LinearMap.det_toMatrix']
    refine mul_ne_zero (LinearEquiv.isUnit_det' _).ne_zero fun h => ?_
    have := congrArg Matrix.det (iv_mul dM); rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  · obtain ⟨t, ht⟩ := R.uk (g, q0) (W g *ᵥ ez D) fun i => by rw [w2, eh_ez]
    have := w0 g (ez D)
    rw [ht, ← s0_dot (t • u (g, q0)), dotProduct_smul, R.us, smul_eq_mul, mul_one] at this
    rw [ht, this]; simp [ez]
  · show Reg E0 H0 fun _ => (LinearMap.toMatrix' (T g).toLinearMap * iv M) i j
    simp only [Matrix.mul_apply, LinearMap.toMatrix'_apply]
    refine Reg.sum _ fun k => Reg.mul ?_ (Reg.iv (A := fun _ => M) (PT4.Dma.fm_reg (h := fun _ m => H (X.c ((1 : G), q0) m)) (s := fun _ => Pi.single 0 1) (fun m a => Hr _ a) (reg_single 0)) (fun _ => dM) k j)
    exact Tr g k i

end

section

variable {D : ℕ} {N G Q K A G0 st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype K] [Fintype A] [Fintype G0]
  {X : SCmb D N (G × Q)} {H : N → EV (D + 2)} {u : G × Q → EV (D + 2)} {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {q0 : Q} {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)]
  {F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ}

/-- the block at the corner g in the state y: the block of the state g^-1 y in the frame of g -/
def bK (F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) (xc : Basic E0 H0 → Option (A ⊕ G0) → EV (D + 2)) (y : Basic E0 H0) (g : G) (o : Option (A ⊕ G0)) : EV (D + 2) := F g *ᵥ xc (g⁻¹ • y) o

/-- its forms -/
noncomputable def cK (F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) (lc : Basic E0 H0 → Fin (D + 1) ⊕ K → EV (D + 2)) (y : Basic E0 H0) (g : G) (f : Fin (D + 1) ⊕ K) : EV (D + 2) := lc (g⁻¹ • y) f ᵥ* iv (F g)

/-- the vertices of the coloured polytope, the orbit q0 first -/
def x0K (u : G × Q → EV (D + 2)) (q0 : Q) : G ⊕ G × {q // q ≠ q0} → EV (D + 2) := Sum.elim (fun g => u (g, q0)) fun p => u (p.1, p.2.1)

theorem iv_app (R : Frm X H u T q0 F) (g : G) (z : EV (D + 2)) : F g *ᵥ (iv (F g) *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, mul_iv (R.d g), Matrix.one_mulVec]

theorem app_iv (R : Frm X H u T q0 F) (g : G) (z : EV (D + 2)) : iv (F g) *ᵥ (F g *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, iv_mul (R.d g), Matrix.one_mulVec]

theorem hS_iv (R : Frm X H u T q0 F) (g : G) (z : EV (D + 2)) : hS D ⬝ᵥ (iv (F g) *ᵥ z) = ∑ j, H (X.c (g, q0) j) ⬝ᵥ z := by
  rw [hS, sum_dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [← R.w2 g j, iv_app R]

/-- ONE NUMBER for all inequalities: after the shear by n all blocks see each other and the rest from one side -/
theorem shear_ex (SR : SRl X H (Pi.single 0 1) u) (R : Frm X H u T q0 F) (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (ur : ∀ v a, Reg E0 H0 fun _ => u v a) (Fr : ∀ g i j, Reg E0 H0 fun _ => F g i j)
    {xc : Basic E0 H0 → Option (A ⊕ G0) → EV (D + 2)} {lc : Basic E0 H0 → Fin (D + 1) ⊕ K → EV (D + 2)} {W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop} (C : CF (-1) xc lc W) :
    ∃ n : Basic E0 H0 → ℝ, Reg E0 H0 n ∧ (∀ (g : G) y, n (g • y) = n y) ∧
      (∀ y g k v, v ≠ (g, q0) → 0 < cK F (fun y f => shF D (n y) (lc y f)) y g (.inr k) ⬝ᵥ u v) ∧
      (∀ y g g' k v, g' ≠ g → 0 < cK F (fun y f => shF D (n y) (lc y f)) y g (.inr k) ⬝ᵥ bK F (fun y o => shE D (n y) (xc y o)) y g' (some v)) ∧
      (∀ y g f v, (∀ j, X.c (g, q0) j ≠ f) → 0 < H f ⬝ᵥ bK F (fun y o => shE D (n y) (xc y o)) y g (some v)) ∧
      ∀ y g v, 0 < bK F (fun y o => shE D (n y) (xc y o)) y g (some v) 0 := by
  classical
  have ezr : ∀ a, Reg E0 H0 fun _ => ez D a := fun a => by simp only [ez, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have hSr : ∀ a, Reg E0 H0 fun _ => hS D a := fun a => by
    simp only [hS, Finset.sum_apply]; exact Reg.sum _ fun j => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have p2 : ∀ y k, 0 < -(lc y (.inr k) ⬝ᵥ ez D) := fun y k => by have := (C.cor y).k0 k; rwa [(C.cor y).v0, neg_smul, one_smul, dotProduct_neg] at this
  have sp : ∀ y v, 0 < hS D ⬝ᵥ xc y (some v) := fun y v => (C.cor y).sumpos v
  have xr : ∀ (g : G) v a, Reg E0 H0 fun y => xc (g⁻¹ • y) v a := fun g v a => reg_comp (C.xr v a) (ar g⁻¹)
  have lr : ∀ (g : G) f a, Reg E0 H0 fun y => lc (g⁻¹ • y) f a := fun g f a => reg_comp (C.lr f a) (ar g⁻¹)
  have Fi : ∀ g i j, Reg E0 H0 fun _ => iv (F g) i j := fun g i j => Reg.iv (A := fun _ => F g) (Fr g) (fun _ => R.d g) i j
  have mr : ∀ {M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ} {z : Basic E0 H0 → EV (D + 2)}, (∀ i j, Reg E0 H0 fun _ => M i j) → (∀ a, Reg E0 H0 fun y => z y a) → ∀ a, Reg E0 H0 fun y => (M *ᵥ z y) a := fun h1 h2 a => Reg.dot (fun j => h1 a j) h2
  -- the sum of the forms of a corner at another corner
  have su : ∀ g v, v ≠ (g, q0) → 0 < hS D ⬝ᵥ (iv (F g) *ᵥ u v) := fun g v hv => by
    rw [hS_iv R]
    have nn : ∀ j ∈ Finset.univ, 0 ≤ H (X.c (g, q0) j) ⬝ᵥ u v := fun j _ => (SR.un _ _).1
    refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun e => hv ?_
    refine (X.inj (g, q0) v fun i => ?_).symm
    obtain ⟨m, hm⟩ := (SR.un _ _).2.1 ((Finset.sum_eq_zero_iff_of_nonneg nn).1 e.symm i (Finset.mem_univ i))
    have : m = i := by rw [← X.lc v m, hm, X.lc]
    subst this; exact hm.symm
  let w1 : G → G → A ⊕ G0 → Basic E0 H0 → EV (D + 2) := fun g g' v y => iv (F g) *ᵥ (F g' *ᵥ xc (g'⁻¹ • y) (some v))
  let w2 : G → G → A ⊕ G0 → Basic E0 H0 → EV (D + 2) := fun g g' v y => (hS D ⬝ᵥ xc (g'⁻¹ • y) (some v)) • (iv (F g) *ᵥ u (g', q0))
  have w1r : ∀ g g' v a, Reg E0 H0 fun y => w1 g g' v y a := fun g g' v => mr (Fi g) (mr (Fr g') (xr g' _))
  have w2r : ∀ g g' v a, Reg E0 H0 fun y => w2 g g' v y a := fun g g' v a => (Reg.dot hSr (xr g' _)).mul (mr (Fi g) (ur _) a)
  let AA : (G × G) × K × (A ⊕ G0) → Basic E0 H0 → ℝ := fun p y => lc (p.1.1⁻¹ • y) (.inr p.2.1) ⬝ᵥ w1 p.1.1 p.1.2 p.2.2 y
  let BB : (G × G) × K × (A ⊕ G0) → Basic E0 H0 → ℝ := fun p y => lc (p.1.1⁻¹ • y) (.inr p.2.1) ⬝ᵥ w2 p.1.1 p.1.2 p.2.2 y + (-(lc (p.1.1⁻¹ • y) (.inr p.2.1) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w1 p.1.1 p.1.2 p.2.2 y)
  have Ar : ∀ p, Reg E0 H0 (AA p) := fun p => Reg.dot (lr _ _) (w1r _ _ _)
  have Br : ∀ p, Reg E0 H0 (BB p) := fun p => (Reg.dot (lr _ _) (w2r _ _ _)).add ((Reg.neg (Reg.dot (lr _ _) ezr)).mul (Reg.dot hSr (w1r _ _ _)))
  obtain ⟨n1, nr1, hn1⟩ := Dma.big (E := E0) (H := H0) (ι := (((G × K) × G × Q) ⊕ (G × G) × K × (A ⊕ G0)) ⊕ ((G × N) × (A ⊕ G0)) ⊕ (G × (A ⊕ G0)) ⊕ Unit)
    (a := Sum.elim (Sum.elim (fun p y => lc (p.1.1⁻¹ • y) (.inr p.1.2) ⬝ᵥ (iv (F p.1.1) *ᵥ u p.2)) fun p y => -(1 + AA p y * AA p y) - (1 + BB p y * BB p y))
      (Sum.elim (fun p y => H p.1.2 ⬝ᵥ (F p.1.1 *ᵥ xc (p.1.1⁻¹ • y) (some p.2))) (Sum.elim (fun p y => xc (p.1⁻¹ • y) (some p.2) (Fin.last (D + 1))) fun _ _ => -1)))
    (b := Sum.elim (Sum.elim (fun p y => if p.2 = (p.1.1, q0) then 1 else (-(lc (p.1.1⁻¹ • y) (.inr p.1.2) ⬝ᵥ ez D)) * (hS D ⬝ᵥ (iv (F p.1.1) *ᵥ u p.2)))
        fun p y => if p.1.2 = p.1.1 then 1 else (-(lc (p.1.1⁻¹ • y) (.inr p.2.1) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w2 p.1.1 p.1.2 p.2.2 y))
      (Sum.elim (fun p y => if H p.1.2 ⬝ᵥ u (p.1.1, q0) = 0 then 1 else (hS D ⬝ᵥ xc (p.1.1⁻¹ • y) (some p.2)) * (H p.1.2 ⬝ᵥ u (p.1.1, q0))) (Sum.elim (fun p y => hS D ⬝ᵥ xc (p.1⁻¹ • y) (some p.2)) fun _ _ => 1)))
    (by
      rintro ((p | p) | (p | (p | p)))
      · exact Reg.dot (lr _ _) (mr (Fi _) (ur _))
      · exact (Reg.neg (Reg.one.add ((Ar p).mul (Ar p)))).sub (Reg.one.add ((Br p).mul (Br p)))
      · exact Reg.dot (Hr _) (mr (Fr _) (xr _ _))
      · exact xr _ _ _
      · exact Reg.neg Reg.one)
    (by
      rintro ((p | p) | (p | (p | p)))
      · show Reg E0 H0 fun y => if p.2 = (p.1.1, q0) then (1 : ℝ) else _
        split_ifs
        · exact Reg.one
        · exact (Reg.neg (Reg.dot (lr _ _) ezr)).mul (Reg.dot hSr (mr (Fi _) (ur _)))
      · show Reg E0 H0 fun y => if p.1.2 = p.1.1 then (1 : ℝ) else _
        split_ifs
        · exact Reg.one
        · exact (Reg.neg (Reg.dot (lr _ _) ezr)).mul (Reg.dot hSr (w2r _ _ _))
      · show Reg E0 H0 fun y => if H p.1.2 ⬝ᵥ u (p.1.1, q0) = 0 then (1 : ℝ) else _
        split_ifs
        · exact Reg.one
        · exact (Reg.dot hSr (xr _ _)).mul (Reg.dot (Hr _) (ur _))
      · exact Reg.dot hSr (xr _ _)
      · exact Reg.one)
    (by
      rintro ((p | p) | (p | (p | p))) y
      · show (0 : ℝ) < if p.2 = (p.1.1, q0) then (1 : ℝ) else _
        split_ifs with h
        · exact one_pos
        · exact mul_pos (p2 _ _) (su _ _ h)
      · show (0 : ℝ) < if p.1.2 = p.1.1 then (1 : ℝ) else _
        split_ifs with h
        · exact one_pos
        · refine mul_pos (p2 _ _) ?_
          show 0 < hS D ⬝ᵥ (_ • _)
          rw [dotProduct_smul, smul_eq_mul]
          exact mul_pos (sp _ _) (su _ _ fun e => h (congrArg Prod.fst e))
      · show (0 : ℝ) < if H p.1.2 ⬝ᵥ u (p.1.1, q0) = 0 then (1 : ℝ) else _
        split_ifs with h
        · exact one_pos
        · exact mul_pos (sp _ _) (lt_of_le_of_ne (SR.un _ _).1 (Ne.symm h))
      · exact sp _ _
      · exact one_pos)
  -- the number that all states of an orbit share
  have n1p : ∀ y, 1 < n1 y := fun y => by have h : (0 : ℝ) < -1 + n1 y * 1 := hn1 (.inr (.inr (.inr ()))) y; linarith
  have nle : ∀ y, n1 y ≤ ∑ h : G, n1 (h • y) := fun y => by
    have := Finset.single_le_sum (f := fun h : G => n1 (h • y)) (fun h _ => (one_pos.trans (n1p _)).le) (Finset.mem_univ 1)
    simpa only [one_smul] using this
  obtain ⟨n, hn⟩ : ∃ n : Basic E0 H0 → ℝ, n = fun y => ∑ h : G, n1 (h • y) := ⟨_, rfl⟩
  have ng : ∀ (g : G) y, n (g • y) = n y := fun g y => by
    rw [hn]; exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by rw [Equiv.coe_mulRight, mul_smul]
  have nr : Reg E0 H0 n := by rw [hn]; exact Reg.sum _ fun h => reg_comp nr1 (ar h)
  have mono : ∀ {a b : ℝ} y, 0 < b → 0 < a + n1 y * b → 0 < a + n y * b := fun {a b} y hb h => by
    have : n1 y ≤ n y := by rw [hn]; exact nle y
    have := mul_le_mul_of_nonneg_right this hb.le; linarith
  have n1' : ∀ y, 1 < n y := fun y => (n1p y).trans_le (by rw [hn]; exact nle y)
  have shv : ∀ (y : Basic E0 H0) g l z, (shF D (n (g⁻¹ • y)) l ᵥ* iv (F g)) ⬝ᵥ z = l ⬝ᵥ (iv (F g) *ᵥ z) + n y * (-(l ⬝ᵥ ez D) * (hS D ⬝ᵥ (iv (F g) *ᵥ z))) := fun y g l z => by
    rw [← Matrix.dotProduct_mulVec, ng, shF, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have xsh : ∀ (y : Basic E0 H0) (g : G) v, bK F (fun y o => shE D (n y) (xc y o)) y g (some v) = F g *ᵥ xc (g⁻¹ • y) (some v) + (n y * (hS D ⬝ᵥ xc (g⁻¹ • y) (some v))) • u (g, q0) := fun y g v => by
    show F g *ᵥ shE D (n (g⁻¹ • y)) _ = _
    rw [shE_app, Matrix.mulVec_add, Matrix.mulVec_smul, R.w3, ng]
  refine ⟨n, nr, ng, fun y g k v hv => ?_, fun y g g' k v hg => ?_, fun y g f v hf => ?_, fun y g v => ?_⟩
  · have h : (0 : ℝ) < lc (g⁻¹ • y) (.inr k) ⬝ᵥ (iv (F g) *ᵥ u v) + n1 y * (if v = (g, q0) then 1 else (-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D)) * (hS D ⬝ᵥ (iv (F g) *ᵥ u v))) := hn1 (.inl (.inl ((g, k), v))) y
    rw [ite_eq_right hv] at h
    show 0 < (shF D (n (g⁻¹ • y)) _ ᵥ* iv (F g)) ⬝ᵥ _
    rw [shv]; exact mono y (mul_pos (p2 _ _) (su _ _ hv)) h
  · have h : (0 : ℝ) < (-(1 + AA ((g, g'), k, v) y * AA ((g, g'), k, v) y) - (1 + BB ((g, g'), k, v) y * BB ((g, g'), k, v) y)) + n1 y * (if g' = g then 1 else (-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w2 g g' v y)) := hn1 (.inl (.inr ((g, g'), k, v))) y
    rw [ite_eq_right hg] at h
    have cp : 0 < (-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w2 g g' v y) := by
      refine mul_pos (p2 _ _) ?_
      show 0 < hS D ⬝ᵥ (_ • _)
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_pos (sp _ _) (su _ _ fun e => hg (congrArg Prod.fst e))
    have h := mono y cp h
    have e : iv (F g) *ᵥ bK F (fun y o => shE D (n y) (xc y o)) y g' (some v) = w1 g g' v y + n y • w2 g g' v y := by
      rw [xsh, Matrix.mulVec_add, Matrix.mulVec_smul]; simp only [w1, w2, smul_smul]
    show 0 < (shF D (n (g⁻¹ • y)) _ ᵥ* iv (F g)) ⬝ᵥ _
    rw [shv, e]
    have ea : lc (g⁻¹ • y) (.inr k) ⬝ᵥ (w1 g g' v y + n y • w2 g g' v y) + n y * (-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D) * (hS D ⬝ᵥ (w1 g g' v y + n y • w2 g g' v y))) =
        AA ((g, g'), k, v) y + n y * BB ((g, g'), k, v) y + n y * (n y * ((-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w2 g g' v y))) := by
      simp only [AA, BB, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    rw [ea]
    set a := AA ((g, g'), k, v) y
    set b := BB ((g, g'), k, v) y
    set c := (-(lc (g⁻¹ • y) (.inr k) ⬝ᵥ ez D)) * (hS D ⬝ᵥ w2 g g' v y)
    have n0 := n1' y
    have h3 : n y * (2 + a * a + b * b) < n y * (n y * c) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h4 : 0 ≤ n y * (1 + b + b * b) := mul_nonneg (by linarith) (by nlinarith [sq_nonneg (b + 1), sq_nonneg b])
    have h5 : 1 + a * a ≤ n y * (1 + a * a) := by nlinarith [mul_self_nonneg a]
    nlinarith [sq_nonneg (a + 1), sq_nonneg a]
  · have hf' : H f ⬝ᵥ u (g, q0) ≠ 0 := fun h => by obtain ⟨j, hj⟩ := (SR.un _ _).2.1 h; exact hf j hj
    have h : (0 : ℝ) < H f ⬝ᵥ (F g *ᵥ xc (g⁻¹ • y) (some v)) + n1 y * (if H f ⬝ᵥ u (g, q0) = 0 then 1 else (hS D ⬝ᵥ xc (g⁻¹ • y) (some v)) * (H f ⬝ᵥ u (g, q0))) := hn1 (.inr (.inl ((g, f), v))) y
    rw [ite_eq_right hf'] at h
    have h := mono y (mul_pos (sp _ _) (lt_of_le_of_ne (SR.un _ _).1 (Ne.symm hf'))) h
    rw [xsh, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
  · have h : (0 : ℝ) < xc (g⁻¹ • y) (some v) (Fin.last (D + 1)) + n1 y * (hS D ⬝ᵥ xc (g⁻¹ • y) (some v)) := hn1 (.inr (.inr (.inl (g, v)))) y
    have h := mono y (sp _ _) h
    rw [xsh]
    have e1 : u (g, q0) 0 = 1 := by rw [← s0_dot (u (g, q0))]; exact SR.us _
    show 0 < (F g *ᵥ xc (g⁻¹ • y) (some v)) 0 + (n y * (hS D ⬝ᵥ xc (g⁻¹ • y) (some v))) * u (g, q0) 0
    rw [R.w0, e1, mul_one]; exact h

end

end PT4.Gf

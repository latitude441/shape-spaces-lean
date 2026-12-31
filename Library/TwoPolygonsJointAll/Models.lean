/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Finitely many explicit functions are regular on a closed model.

One step (`ext_step`). S basic, g continuous on S. Let finitely many polynomials A, B in (y, z) have this property: for y in S, all A are 0 and all B are > 0 at (y, z) if and only if z = g(y). Then S' = {(y, z) : y in S, A = 0, B > 0} is the graph of g, it is basic, the projection S' -> S is a homeomorphism with the inverse y -> (y, g(y)), and g is the coordinate z on S', so regular. Square root (`sqrt_step`). g = f^(1/2), f = p/q > 0 regular: A: z^2 q - p, B: z.
Constant (`con_step`). a a real algebraic number, P a polynomial over Q, not 0, P(a) = 0. P has finitely many roots, so there are rational r1 < a < r2 with no other root between them. A: P(z), B: z - r1, r2 - z. Induction (`expl_model`). For each explicit f and EACH model S0 of S there is a model S1 of S0 on which f is regular. Regular functions stay regular on a model (`pullM`). Sum and product: first a model for f, then one for f'. Inverse: a quotient of regular functions without zeros in the denominator is regular, no new coordinate. Constant, square root: one step. Finitely many functions: induction on k. Closed (`close_step`), at the end: h_1, .., h_r the strict inequalities; one more coordinate z with z h_1 .. h_r = 1, and the inequalities h_i > 0 stay. S' is closed: it is {equations, z h_1 .. h_r = 1, h_i >= 0}, because the product is not 0 there.

Notes on the statements. S may be empty, the number of functions may be 0. The new coordinates are `Option`: one more name for each step. The equation z^2 h = 1 alone would give two sheets (z and -z) and not a homeomorphism; so the strict inequalities stay in the list and z is one number. `wit_model` is one instance: the open interval (0,1) with the functions x^(1/2) and 1/x: there the set S is not closed, so the model is a different set.

=== STATEMENTS
* ext_step : **ONE STEP**: the graph of g is a model on which g is a coordinate
* sqrt_step : The square root of a positive regular function
* isolate : a root of a polynomial that is not 0 is alone between two rational numbers
* expl_model : **for each model there is a further model on which f is regular**
* close_step : **each basic set has a closed model**
* modelEx : **`ModelEx`**: finitely many explicit functions are regular on a closed model
-/

/-! # Two polygons joint all: models

An extract: this file holds only a part of the declarations of a larger file. -/

open Filter Topology PT4.Ari

namespace PT4.Jm

open PT4.Fp PT4.Jc

open MvPolynomial (X C rename)

variable {s s' s'' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)} {E'' H'' : Finset (MvPolynomial s'' ℚ)}

/-! ## 1. Models -/
theorem rcont {f : Basic E H → ℝ} (hf : Reg E H f) : Continuous f := by
  obtain ⟨p, q, h⟩ := hf
  rw [show f = fun y => ev y.1 p / ev y.1 q from funext fun y => (h y).2]
  exact ((ev_cont p).comp continuous_subtype_val).div ((ev_cont q).comp continuous_subtype_val) fun y => (h y).1

theorem pullM {θ : Basic E' H' ≃ₜ Basic E H} (hθ : IsModel E H E' H' θ) {f : Basic E H → ℝ} (hf : Reg E H f) : Reg E' H' fun y => f (θ y) := by
  have m : ∀ p : MvPolynomial s ℚ, Reg E' H' fun y => ev (θ y).1 p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => have := Reg.const (E := E') (H := H') a; simpa [ev, MvPolynomial.aeval_C] using this
    | add p q hp hq => have := Reg.add hp hq; simpa only [ev, map_add] using this
    | mul_X p i hp => have := Reg.mul hp (hθ i); simpa only [ev, map_mul, MvPolynomial.aeval_X] using this
  obtain ⟨p, q, h⟩ := hf
  have e : (fun y => f (θ y)) = fun y => ev (θ y).1 p / ev (θ y).1 q := funext fun y => (h (θ y)).2
  rw [e]; exact Reg.div (m p) (m q) fun y => (h (θ y)).1

theorem isM_refl : IsModel E H E H (Homeomorph.refl _) := fun i => Reg.coord i

theorem isM_trans {θ : Basic E' H' ≃ₜ Basic E H} {θ' : Basic E'' H'' ≃ₜ Basic E' H'} (h : IsModel E H E' H' θ) (h' : IsModel E' H' E'' H'' θ') : IsModel E H E'' H'' (θ'.trans θ) :=
  fun i => pullM h' (h i)

/-! ## 2. One step -/
/-- the point (y, z) -/
def ex (y : s → ℝ) (z : ℝ) : Option s → ℝ := fun o => o.elim z y

theorem ev_ren (w : Option s → ℝ) (f : MvPolynomial s ℚ) : ev w (rename some f) = ev (fun i => w (some i)) f := by
  simp only [ev]; exact MvPolynomial.aeval_rename _ _ _

theorem ex_eta (w : Option s → ℝ) : ex (fun i => w (some i)) (w none) = w := by funext o; cases o <;> rfl

/-- **ONE STEP**: the graph of g is a model on which g is a coordinate -/
theorem ext_step (E H : Finset (MvPolynomial s ℚ)) {g : Basic E H → ℝ} (cg : Continuous g) (A B : Finset (MvPolynomial (Option s) ℚ))
    (h : ∀ (y : Basic E H) (z : ℝ), ((∀ f ∈ A, ev (ex y.1 z) f = 0) ∧ ∀ f ∈ B, 0 < ev (ex y.1 z) f) ↔ z = g y) :
    ∃ (E' H' : Finset (MvPolynomial (Option s) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ (Reg E' H' fun y => g (θ y)) ∧
      ∀ w, w ∈ Basic E' H' ↔ (fun i => w (some i)) ∈ Basic E H ∧ (∀ f ∈ A, ev w f = 0) ∧ ∀ f ∈ B, 0 < ev w f := by
  classical
  have mem : ∀ w, w ∈ Basic (E.image (rename some) ∪ A) (H.image (rename some) ∪ B) ↔ (fun i => w (some i)) ∈ Basic E H ∧ (∀ f ∈ A, ev w f = 0) ∧ ∀ f ∈ B, 0 < ev w f := by
    intro w
    simp only [Basic, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and, Finset.forall_mem_image, ev_ren]
    tauto
  have val : ∀ w : Basic (E.image (rename some) ∪ A) (H.image (rename some) ∪ B), w.1 none = g ⟨_, ((mem w.1).1 w.2).1⟩ := fun w => by
    refine (h ⟨_, ((mem w.1).1 w.2).1⟩ _).1 ?_
    rw [ex_eta]; exact ((mem w.1).1 w.2).2
  let θ : Basic (E.image (rename some) ∪ A) (H.image (rename some) ∪ B) ≃ₜ Basic E H :=
    { toFun := fun w => ⟨_, ((mem w.1).1 w.2).1⟩
      invFun := fun y => ⟨ex y.1 (g y), (mem _).2 ⟨y.2, (h y _).2 rfl⟩⟩
      left_inv := fun w => Subtype.ext (by
        show ex (fun i => w.1 (some i)) (g ⟨_, ((mem w.1).1 w.2).1⟩) = w.1
        rw [← val w, ex_eta])
      right_inv := fun y => Subtype.ext rfl
      continuous_toFun := by
        refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
        exact (continuous_apply (some i)).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun o => by
        cases o with
        | none => exact cg
        | some i => exact (continuous_apply i).comp continuous_subtype_val) _ }
  refine ⟨_, _, θ, fun i => Reg.coord (some i), ?_, mem⟩
  have := Reg.coord (E := E.image (rename some) ∪ A) (H := H.image (rename some) ∪ B) none
  rwa [show (fun y : Basic (E.image (rename some) ∪ A) (H.image (rename some) ∪ B) => y.1 none) = fun y => g (θ y) from funext val] at this

/-- the square root of a positive regular function -/
theorem sqrt_step (E H : Finset (MvPolynomial s ℚ)) {f : Basic E H → ℝ} (hf : Reg E H f) (f0 : ∀ y, 0 < f y) :
    ∃ (E' H' : Finset (MvPolynomial (Option s) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ Reg E' H' fun y => Real.sqrt (f (θ y)) := by
  classical
  have cf := rcont hf
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨E', H', θ, a, b, -⟩ := ext_step E H (g := fun y => Real.sqrt (f y)) (Real.continuous_sqrt.comp cf) {X none ^ 2 * rename some q - rename some p} {X none} (fun y z => by
    have e1 : ev (ex y.1 z) (X none ^ 2 * rename some q - rename some p) = z ^ 2 * ev y.1 q - ev y.1 p := by
      have a := ev_ren (ex y.1 z) q; have b := ev_ren (ex y.1 z) p
      simp only [ev, map_sub, map_mul, map_pow, MvPolynomial.aeval_X] at a b ⊢
      rw [a, b]; rfl
    have e2 : ev (ex y.1 z) (X none) = z := by simp [ev, ex]
    simp only [Finset.mem_singleton, forall_eq, e1, e2]
    obtain ⟨q0, e⟩ := h y
    have fy := f0 y
    have key : z ^ 2 * ev y.1 q - ev y.1 p = 0 ↔ z ^ 2 = f y := by rw [e, eq_div_iff q0, sub_eq_zero]
    rw [key]
    constructor
    · rintro ⟨a, b⟩; rw [← a, Real.sqrt_sq b.le]
    · rintro rfl; exact ⟨Real.sq_sqrt fy.le, Real.sqrt_pos.2 fy⟩)
  exact ⟨E', H', θ, a, b⟩

/-- a root of a polynomial that is not 0 is alone between two rational numbers -/
theorem isolate {a : ℝ} (ha : IsAlgebraic ℚ a) : ∃ (P : Polynomial ℚ) (r1 r2 : ℚ), ∀ z : ℝ, (Polynomial.aeval z P = 0 ∧ (r1 : ℝ) < z ∧ z < r2) ↔ z = a := by
  obtain ⟨P, P0, hP⟩ := ha
  have fin : (P.rootSet ℝ \ {a}).Finite := (P.rootSet_finite ℝ).subset Set.sdiff_subset
  have nb : (P.rootSet ℝ \ {a})ᶜ ∈ 𝓝 a := fin.isClosed.isOpen_compl.mem_nhds fun c => c.2 rfl
  obtain ⟨l, u, ⟨l1, u1⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.1 nb
  obtain ⟨r1, a1, a2⟩ := exists_rat_btwn l1
  obtain ⟨r2, b1, b2⟩ := exists_rat_btwn u1
  refine ⟨P, r1, r2, fun z => ⟨fun ⟨h, h1, h2⟩ => ?_, ?_⟩⟩
  · by_contra c
    exact sub ⟨a1.trans h1, h2.trans b2⟩ ⟨(Polynomial.mem_rootSet_of_ne P0).2 h, c⟩
  · rintro rfl; exact ⟨hP, a2, b1⟩

/-- a real algebraic constant -/
theorem con_step (E H : Finset (MvPolynomial s ℚ)) {a : ℝ} (ha : IsAlgebraic ℚ a) :
    ∃ (E' H' : Finset (MvPolynomial (Option s) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ Reg E' H' fun _ => a := by
  classical
  obtain ⟨P, r1, r2, hP⟩ := isolate ha
  obtain ⟨E', H', θ, b, c, -⟩ := ext_step E H (g := fun _ => a) continuous_const {Polynomial.aeval (X none) P} {X none - C r1, C r2 - X none} (fun y z => by
    have e1 : ev (ex y.1 z) (Polynomial.aeval (X none) P) = Polynomial.aeval z P := by
      simp only [ev]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; rfl
    have e2 : ev (ex y.1 z) (X none - C r1) = z - r1 := by simp [ev, ex]
    have e3 : ev (ex y.1 z) (C r2 - X none) = r2 - z := by simp [ev, ex]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, e1, e2, e3, sub_pos]
    exact hP z)
  exact ⟨E', H', θ, b, c⟩

/-! ## 3. Explicit functions -/
/-- **for each model there is a further model on which f is regular** -/
theorem expl_model {f : Basic E H → ℝ} (hf : Expl E H f) : ∀ (t : Type) [Fintype t] (E0 H0 : Finset (MvPolynomial t ℚ)) (θ0 : Basic E0 H0 ≃ₜ Basic E H), IsModel E H E0 H0 θ0 →
    ∃ (t' : Type) (_ : Fintype t') (E1 H1 : Finset (MvPolynomial t' ℚ)) (θ : Basic E1 H1 ≃ₜ Basic E0 H0), IsModel E0 H0 E1 H1 θ ∧ Reg E1 H1 fun y => f (θ0 (θ y)) := by
  induction hf with
  | reg h => exact fun t _ E0 H0 θ0 m0 => ⟨t, inferInstance, E0, H0, Homeomorph.refl _, isM_refl, pullM m0 h⟩
  | con h =>
    intro t _ E0 H0 θ0 m0
    obtain ⟨E1, H1, θ, a, b⟩ := con_step E0 H0 h
    exact ⟨Option t, inferInstance, E1, H1, θ, a, b⟩
  | add _ _ ih ih' =>
    intro t _ E0 H0 θ0 m0
    obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := ih t E0 H0 θ0 m0
    obtain ⟨t2, _, E2, H2, θ2, m2, r2⟩ := ih' t1 E1 H1 (θ1.trans θ0) (isM_trans m0 m1)
    exact ⟨t2, inferInstance, E2, H2, θ2.trans θ1, isM_trans m1 m2, Reg.add (pullM m2 r1) r2⟩
  | mul _ _ ih ih' =>
    intro t _ E0 H0 θ0 m0
    obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := ih t E0 H0 θ0 m0
    obtain ⟨t2, _, E2, H2, θ2, m2, r2⟩ := ih' t1 E1 H1 (θ1.trans θ0) (isM_trans m0 m1)
    exact ⟨t2, inferInstance, E2, H2, θ2.trans θ1, isM_trans m1 m2, Reg.mul (pullM m2 r1) r2⟩
  | inv _ h0 ih =>
    intro t _ E0 H0 θ0 m0
    obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := ih t E0 H0 θ0 m0
    refine ⟨t1, inferInstance, E1, H1, θ1, m1, ?_⟩
    have := Reg.div (Reg.const (E := E1) (H := H1) 1) r1 fun y => h0 _
    simpa only [Rat.cast_one, one_div] using this
  | sqrt _ h0 ih =>
    intro t _ E0 H0 θ0 m0
    obtain ⟨t1, _, E1, H1, θ1, m1, r1⟩ := ih t E0 H0 θ0 m0
    obtain ⟨E2, H2, θ2, m2, r2⟩ := sqrt_step E1 H1 r1 fun y => h0 _
    exact ⟨Option t1, inferInstance, E2, H2, θ2.trans θ1, isM_trans m1 m2, r2⟩

/-- finitely many functions -/
theorem fin_model [Fintype s] (E H : Finset (MvPolynomial s ℚ)) : ∀ (k : ℕ) (f : Fin k → Basic E H → ℝ), (∀ i, Expl E H (f i)) →
    ∃ (s' : Type) (_ : Fintype s') (E' H' : Finset (MvPolynomial s' ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsModel E H E' H' θ ∧ ∀ i, Reg E' H' fun y => f i (θ y)
  | 0, _, _ => ⟨s, inferInstance, E, H, Homeomorph.refl _, isM_refl, fun i => i.elim0⟩
  | k + 1, f, hf => by
    obtain ⟨t, _, E0, H0, θ0, m0, r0⟩ := fin_model E H k (fun i => f i.castSucc) fun i => hf _
    obtain ⟨t', _, E1, H1, θ1, m1, r1⟩ := expl_model (hf (Fin.last k)) t E0 H0 θ0 m0
    exact ⟨t', inferInstance, E1, H1, θ1.trans θ0, isM_trans m0 m1, fun i => Fin.lastCases (motive := fun i => Reg E1 H1 fun y => f i ((θ1.trans θ0) y)) r1 (fun i => pullM m1 (r0 i)) i⟩

/-! ## 4. The closed model -/
/-- **each basic set has a closed model** -/
theorem close_step (E H : Finset (MvPolynomial s ℚ)) :
    ∃ (E' H' : Finset (MvPolynomial (Option s) ℚ)) (θ : Basic E' H' ≃ₜ Basic E H), IsClosed (Basic E' H') ∧ IsModel E H E' H' θ := by
  classical
  have evp : ∀ y : s → ℝ, ev y (∏ h ∈ H, h) = ∏ h ∈ H, ev y h := fun y => by simp only [ev, map_prod]
  have pos : ∀ y : Basic E H, 0 < ev y.1 (∏ h ∈ H, h) := fun y => by rw [evp]; exact Finset.prod_pos fun h hh => y.2.2 h hh
  have e1 : ∀ w : Option s → ℝ, ev w (X none * rename some (∏ h ∈ H, h) - 1) = w none * ev (fun i => w (some i)) (∏ h ∈ H, h) - 1 := fun w => by
    have a := ev_ren w (∏ h ∈ H, h)
    simp only [ev] at a ⊢
    rw [map_sub, map_mul, a, MvPolynomial.aeval_X, map_one]
  obtain ⟨E', H', θ, a, -, mem⟩ := ext_step E H (g := fun y => (ev y.1 (∏ h ∈ H, h))⁻¹) (((ev_cont _).comp continuous_subtype_val).inv₀ fun y => (pos y).ne') {X none * rename some (∏ h ∈ H, h) - 1} ∅ (fun y z => by
    simp only [Finset.mem_singleton, forall_eq, e1, Finset.notMem_empty, false_imp_iff, implies_true, and_true]
    show z * ev y.1 _ - 1 = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨eq_inv_of_mul_eq_one_left, fun h => by rw [h, inv_mul_cancel₀ (pos y).ne']⟩)
  refine ⟨E', H', θ, ?_, a⟩
  have eq : Basic E' H' = {w | (∀ f ∈ E, ev (fun i => w (some i)) f = 0) ∧ (∀ f ∈ H, 0 ≤ ev (fun i => w (some i)) f) ∧ w none * ev (fun i => w (some i)) (∏ h ∈ H, h) - 1 = 0} := by
    ext w
    rw [mem w]
    simp only [Finset.mem_singleton, forall_eq, e1, Finset.notMem_empty, false_imp_iff, implies_true, and_true, Set.mem_ofPred_eq, Basic]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun f hf => (b f hf).le, c⟩
    · rintro ⟨a, b, c⟩
      refine ⟨⟨a, fun f hf => lt_of_le_of_ne (b f hf) fun z => ?_⟩, c⟩
      rw [evp, Finset.prod_eq_zero hf z.symm] at c
      norm_num at c
  rw [eq]
  have cp : ∀ f : MvPolynomial s ℚ, Continuous fun w : Option s → ℝ => ev (fun i => w (some i)) f := fun f => (ev_cont f).comp (continuous_pi fun i => continuous_apply (some i))
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (cp f) continuous_const).inter
    ((isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le continuous_const (cp f)).inter
      (isClosed_eq (((continuous_apply none).mul (cp _)).sub continuous_const) continuous_const))

/-- **`ModelEx`**: finitely many explicit functions are regular on a closed model -/
theorem modelEx : ModelEx := by
  intro s _ E H k f hf
  obtain ⟨t, _, E0, H0, θ0, m0, r0⟩ := fin_model E H k f hf
  obtain ⟨E1, H1, θ1, cl, m1⟩ := close_step E0 H0
  exact ⟨Option t, inferInstance, E1, H1, θ1.trans θ0, cl, isM_trans m0 m1, fun i => pullM m1 (r0 i)⟩

end PT4.Jm

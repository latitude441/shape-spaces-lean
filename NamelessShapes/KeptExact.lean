/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.KeptNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

One polygon that the whole group preserves, in dimension four: the condition is sufficient, and for a compact space it is exact (Theorem 8.16)

=== HAND PROOF
The proof stands in the comments of `kept_if` and `kept_iff`. The steps are: `cs_field` (all numbers `cos 2πk/n`, `sin 2πk/n` lie in one field `ℚ(κ)`), `NF_reg` (the normal form is regular), `kept_closed` (the case of a closed basic set on which `G` permutes the coordinates and `κ` is a coordinate), `kept_model` (reduction to this case by Lemma 2.2), `kept_if`, `kept_iff`.

=== FIDELITY
See the comments of `PreservedPolygon`, `Condition`, `kept_if` and `kept_iff`. The words polytope, realization, class, shape space with names, marked face, basic set and basic map are those of `Challenge.lean`.
Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the word SAME is the result.
* `kept_if` SAME (the clause "(b) implies (a)").
* `kept_iff` SAME (the clauses for compact S).
-/

open Module Matrix MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NamelessShapes.KeptExact
open PT4.Dm (EV)
open PT4.Ari (Basic)
open PT4.Fp (Reg)
open PL.N2 (Carrier NoFix nsq HostSys Glued Nm FM FQ IN Fc sg sg_comb vec actV)
open NamelessShapes.KeptPolygon (dact dact_r dact_sr two_ne one_ne third_name IsPolygon kept_polygon)
open NamelessShapes.Challenge (Realization ShapeSpace cls IsRenamed IsMarkedFace Aut ActsByBasicMaps IsBasicMap IsBasic)

/-! ## 1. The field of the regular polygon -/

section
variable {n : ℕ} [NeZero n]

theorem cs_alg (k : ZMod n) : IsAlgebraic ℚ (cu k) ∧ IsAlgebraic ℚ (su k) := by
  have n0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : ∀ k : ZMod n, IsAlgebraic ℚ (ZMod.toCircle k : ℂ) := fun k => by
    refine IsAlgebraic.of_pow n0 ?_
    have : (ZMod.toCircle k : ℂ) ^ n = 1 := by
      rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, Circle.coe_one]
    rw [this]; exact isAlgebraic_one
  have z : ∀ k : ZMod n, (ZMod.toCircle k : ℂ) = cu k + su k * Complex.I := fun k => (Complex.re_add_im _).symm
  have c : IsAlgebraic ℚ (cu k) := by
    rw [← isAlgebraic_algebraMap_iff (R := ℚ) (A := ℂ) (algebraMap ℝ ℂ).injective]
    have e : (algebraMap ℝ ℂ (cu k)) = ((ZMod.toCircle k : ℂ) + (ZMod.toCircle (-k) : ℂ)) * algebraMap ℚ ℂ (2⁻¹) := by
      rw [z, z, cu_neg, su_neg]; push_cast; simp; ring
    rw [e]; exact ((h1 k).add (h1 (-k))).mul (isAlgebraic_algebraMap _)
  refine ⟨c, IsAlgebraic.of_pow two_pos ?_⟩
  have e : su k ^ 2 = 1 - cu k * cu k := by have := cs_sq k; linear_combination this
  rw [e]; exact isAlgebraic_one.sub (c.mul c)

variable (n) in
theorem cs_field : ∃ κ : ℝ, IsAlgebraic ℚ κ ∧ ∀ k : ZMod n, cu k ∈ IntermediateField.adjoin ℚ {κ} ∧ su k ∈ IntermediateField.adjoin ℚ {κ} := by
  obtain ⟨K, fd, hK⟩ := PL.N1.number_field (fun q : ZMod n × Bool => if q.2 then cu q.1 else su q.1) (fun q => by
    rcases q with ⟨k, b | b⟩
    exacts [(cs_alg k).2, (cs_alg k).1])
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have le : ∀ x ∈ K, x ∈ IntermediateField.adjoin ℚ {(α : ℝ)} := fun x hx => by
    have t : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin ℚ {α} := by rw [hα]; trivial
    have l : IntermediateField.adjoin ℚ {α} ≤ (IntermediateField.adjoin ℚ {(α : ℝ)}).comap K.val := IntermediateField.adjoin_le_iff.2 (by
      intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact IntermediateField.mem_adjoin_simple_self ℚ (α : ℝ))
    exact l t
  exact ⟨α, (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).algHom K.val, fun k => ⟨le _ (hK (k, true)), le _ (hK (k, false))⟩⟩

theorem tt_mem {K : IntermediateField ℚ ℝ} (h : ∀ k : ZMod n, cu k ∈ K ∧ su k ∈ K) (w : DihedralGroup n × ℤˣ) (i j) : tt w i j ∈ K := by
  have s : ∀ e, sa e ∈ K ∧ sb e ∈ K := fun e => by
    rcases units_two e with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> rw [a, b]
    exacts [⟨one_mem K, zero_mem K⟩, ⟨zero_mem K, one_mem K⟩]
  have B : ∀ {a b c d p q : ℝ}, a ∈ K → b ∈ K → c ∈ K → d ∈ K → p ∈ K → q ∈ K → ∀ i j, BM a b c d p q i j ∈ K := by
    intro a b c d p q ha hb hc hd hp hq i j
    fin_cases i <;> fin_cases j <;> first | exact zero_mem K | exact ha | exact hb | exact hc | exact hd | exact hp | exact hq
  obtain ⟨d, e⟩ := w
  rcases d with i' | i'
  · exact B (h i').1 (neg_mem (h i').2) (h i').2 (h i').1 (s e).1 (s e).2 i j
  · exact B (h i').1 (neg_mem (h i').2) (neg_mem (h i').2) (neg_mem (h i').1) (s e).1 (s e).2 i j
end

/-! ## 2. Regular polygons -/

section
variable {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)}

theorem cr_reg {a b : Basic E0 H0 → EV 3} (ha : ∀ i, Reg E0 H0 fun y => a y i) (hb : ∀ i, Reg E0 H0 fun y => b y i) (i : Fin 3) : Reg E0 H0 fun y => cr (a y) (b y) i := by
  fin_cases i
  exacts [((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1)), ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2)), ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))]

theorem d3_reg {a b c : Basic E0 H0 → EV 3} (ha : ∀ i, Reg E0 H0 fun y => a y i) (hb : ∀ i, Reg E0 H0 fun y => b y i) (hc : ∀ i, Reg E0 H0 fun y => c y i) : Reg E0 H0 fun y => d3 (a y) (b y) (c y) :=
  PT4.Fa.Reg.dot (cr_reg ha hb) hc

variable {n : ℕ} [NeZero n]

theorem fh_reg {p : Basic E0 H0 → ZMod n → Fin 2 → ℝ} (pr : ∀ k i, Reg E0 H0 fun y => p y k i) (k i) : Reg E0 H0 fun y => fh (p y) k i := by
  fin_cases i
  exacts [PT4.Fa.Reg.one, pr k 0, pr k 1]

theorem vsum_reg {w : Basic E0 H0 → ZMod n → EV 3} (hw : ∀ k i, Reg E0 H0 fun y => w y k i) (i) : Reg E0 H0 fun y => (∑ j, w y j) i := by
  simp only [Finset.sum_apply]; exact PT4.Fp.Reg.sum _ fun j => hw j i

theorem sv_reg {w : Basic E0 H0 → ZMod n → EV 3} (hw : ∀ k i, Reg E0 H0 fun y => w y k i) (i) : Reg E0 H0 fun y => sv (w y) i := by
  unfold sv; simp only [Finset.sum_apply]
  exact PT4.Fp.Reg.sum _ fun k => (d3_reg (hw k) (hw _) (vsum_reg hw)).mul (cr_reg (hw k) (hw _) i)

theorem FF_reg {p : Basic E0 H0 → ZMod n → Fin 2 → ℝ} {c : Basic E0 H0 → ZMod n → ℝ} (pr : ∀ k i, Reg E0 H0 fun y => p y k i) (cR : ∀ k, Reg E0 H0 fun y => c y k) (hn : 3 ≤ n) (h : ∀ y, Edg (fh (p y))) (c0 : ∀ y k, 0 < c y k) (k i) :
    Reg E0 H0 fun y => FF (p y) (c y) k i := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have b : Reg E0 H0 fun y => bc (p y) i := (PT4.Fp.Reg.sum _ fun j => pr j i).div (by simpa using PT4.Fp.Reg.const (E := E0) (H := H0) (n : ℚ)) fun _ => nn
  have S : ∀ i, Reg E0 H0 fun y => Sg (p y) (c y) i := fun i => sv_reg (w := fun y k => c y k • fh (p y) k) (fun k i => (cR k).mul (fh_reg pr k i)) i
  exact ((pr k i).sub b).div (PT4.Fa.Reg.dot S (fh_reg pr k)) fun y => (Sg_pos hn (h y) (c0 y) k).ne'

theorem bv_reg {F : Basic E0 H0 → ZMod n → Fin 2 → ℝ} (Fr : ∀ k i, Reg E0 H0 fun y => F y k i) (cs : ∀ k : ZMod n, (Reg E0 H0 fun _ => cu k) ∧ Reg E0 H0 fun _ => su k) (a i : Fin 3) : Reg E0 H0 fun y => bv (fh (F y)) a i := by
  have u : ∀ k : ZMod n, Reg E0 H0 fun _ => uh k a := fun k => by
    fin_cases a
    exacts [PT4.Fa.Reg.one, (cs k).1, (cs k).2]
  have nr : Reg E0 H0 fun _ => (n : ℝ)⁻¹ := by simpa using PT4.Fp.Reg.const (E := E0) (H := H0) ((n : ℚ)⁻¹)
  have e : (fun y => bv (fh (F y)) a i) = fun y => (n : ℝ)⁻¹ * ∑ k, uh k a * fh (F y) k i := by
    funext y; unfold bv; rw [Pi.smul_apply, Finset.sum_apply]; rfl
  rw [e]; exact nr.mul (PT4.Fp.Reg.sum _ fun k => (u k).mul (fh_reg Fr k i))

/-- the normal form is regular if the numbers `cos 2πk/n`, `sin 2πk/n` are regular constants -/
theorem NF_reg (hn : 3 ≤ n) {F : Basic E0 H0 → ZMod n → Fin 2 → ℝ} (FE : ∀ y, Edg (fh (F y))) (Fr : ∀ k i, Reg E0 H0 fun y => F y k i) (cs : ∀ k : ZMod n, (Reg E0 H0 fun _ => cu k) ∧ Reg E0 H0 fun _ => su k) (k i) :
    Reg E0 H0 fun y => NF (F y) k i := by
  have b := fun a i => bv_reg Fr cs a i
  have D := PT4.Fa.Reg.inv (d3_reg (b 0) (b 1) (b 2)) fun y => bv_ne hn (FE y)
  fin_cases i
  exacts [(d3_reg (b 0) (fh_reg Fr k) (b 2)).mul D, (d3_reg (b 0) (b 1) (fh_reg Fr k)).mul D]
end

/-! ## 3. The statements -/

/-- **Condition (a) for one number `N`.** There is a 4-polytope `P` with more than `N` vertices, an isomorphism `s` from `G` to `Aut(P)`, a homeomorphism `Θ` from the shape space with names of `P` to `S` with `Θ(s(g) c) = g Θ(c)`, and a list `e_k` (`k` in `ℤ/n`) of `n` different vertices of `P`
with `s(g) e_k = e_(θ(g) k)`, such that in each realization `w` of `P` the points `w(e_k)` are the vertices of one face, and this face is projectively equivalent to `p(Θ[w])` with the names. -/
def PreservedPolygon {G : Type} [Group G] (S : Type) [TopologicalSpace S] [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n) (p : S → ZMod n → Fin 2 → ℝ) (N : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (e : ZMod n → V),
    N < Fintype.card V ∧ NamelessShapes.Challenge.IsPolytope v ∧ (∀ (g : G) (w w' : Realization v), IsRenamed (s g : Equiv.Perm V) w w' → Θ (cls w') = g • Θ (cls w)) ∧
      (∀ g k, (s g : Equiv.Perm V) (e k) = e (dact n (th g) k)) ∧ ∀ w : Realization v, IsMarkedFace (p (Θ (cls w))) w.1 e

/-- **Condition (b).** There is a homomorphism `χ : G → {1, -1}` such that `(θ, χ)` is injective and each `g ≠ 1` that fixes a point of `S` has `θ(g) ≠ 1`, and `χ(g) = -1` if `θ(g)` is a reflection of the `n`-gon. -/
def Condition {G : Type} [Group G] (S : Type) [MulAction G S] {n : ℕ} (th : G →* DihedralGroup n) : Prop :=
  ∃ χ : G →* ℤˣ, Function.Injective (fun g => (th g, χ g)) ∧ ∀ g, g ≠ 1 → ∀ y : S, g • y = y → th g ≠ 1 ∧ ∀ i, th g = .sr i → χ g = -1

theorem Condition.move {G S Y : Type} [Group G] [MulAction G S] [MulAction G Y] {n : ℕ} {th : G →* DihedralGroup n} (Ψ : S ≃ Y) (he : ∀ (g : G) y, Ψ (g • y) = g • Ψ y) (h : Condition (G := G) S th) : Condition (G := G) Y th := by
  obtain ⟨ch, h1, h2⟩ := h
  exact ⟨ch, h1, fun g g1 y hy => h2 g g1 (Ψ.symm y) (Ψ.injective (by rw [he, Ψ.apply_symm_apply, hy]))⟩

theorem PreservedPolygon.back {G S Y : Type} [Group G] [TopologicalSpace S] [TopologicalSpace Y] [MulAction G S] [MulAction G Y] {n : ℕ} {th : G →* DihedralGroup n} {p : S → ZMod n → Fin 2 → ℝ} {p' : Y → ZMod n → Fin 2 → ℝ} (Ψ : S ≃ₜ Y)
    (he : ∀ (g : G) y, Ψ (g • y) = g • Ψ y) (sh : ∀ y, ∃ (L : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 2 → ℝ))) (κ : ZMod n → ℝ), ∀ k, 0 < κ k ∧ L (1, p y k) = κ k • (1, p' (Ψ y) k)) {N : ℕ} (K : PreservedPolygon (G := G) Y th p' N) : PreservedPolygon (G := G) S th p N := by
  obtain ⟨V, fV, v, s, Θ, e, h1, h2, h3, h4, h5⟩ := K
  refine ⟨V, fV, v, s, Θ.trans Ψ.symm, e, h1, h2, fun g w w' h => ?_, h4, fun w => ?_⟩
  · show Ψ.symm (Θ (cls w')) = g • Ψ.symm (Θ (cls w))
    rw [h3 g w w' h, Homeomorph.symm_apply_eq, he, Ψ.apply_symm_apply]
  · obtain ⟨a1, a2, φ, c, a3, a4⟩ := h5 w
    obtain ⟨L, κ, hL⟩ := sh (Ψ.symm (Θ (cls w)))
    refine ⟨a1, a2, φ ∘ₗ L.toLinearMap, fun k => κ k * c k, a3.comp L.injective, fun k => ⟨mul_pos (hL k).1 (a4 k).1, ?_⟩⟩
    show φ (L (1, p (Ψ.symm (Θ (cls w))) k)) = _
    rw [(hL k).2, Ψ.apply_symm_apply, map_smul, (a4 k).2, smul_smul]

/-! ## 4. A closed basic set with permutations of the coordinates -/

section
variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin m → ℝ)} [MulAction G S] {d : ℕ}
variable {X : S → V → Fin (d + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ} {D : PL.N2.CutData G X V0} {ω N : ℕ}

theorem sg_hom (C : Carrier ρ X V0) (H : HostSys ρ D ω N) : sg C H 1 = 1 ∧ ∀ g h, sg C H (g * h) = sg C H g * sg C H h := by
  constructor
  · refine Equiv.ext fun i => ?_
    rcases i with a | ⟨h, q⟩
    · exact congrArg Sum.inl (Subtype.ext (one_smul G a.1))
    · show (Sum.inr (1 * h, q) : Nm H) = _; rw [one_mul]; rfl
  · refine fun g g' => Equiv.ext fun i => ?_
    rcases i with a | ⟨h, q⟩
    · exact congrArg Sum.inl (Subtype.ext (mul_smul g g' a.1))
    · show (Sum.inr (g * g' * h, q) : Nm H) = Sum.inr (g * (g' * h), q); rw [mul_assoc]
end

theorem kept_closed {G : Type} [Group G] [Fintype G] {m n : ℕ} [NeZero n] (hn : 3 ≤ n) {E0 H0 : Finset (MvPolynomial (Fin m) ℚ)} [MulAction G (Basic E0 H0)] (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty)
    (th : G →* DihedralGroup n) (cd : Condition (G := G) (Basic E0 H0) th) (hs : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
    {κ : ℝ} {j : Fin m} (hj : ∀ y ∈ Basic E0 H0, y j = κ) (csK : ∀ k : ZMod n, cu k ∈ IntermediateField.adjoin ℚ {κ} ∧ su k ∈ IntermediateField.adjoin ℚ {κ})
    {F : Basic E0 H0 → ZMod n → Fin 2 → ℝ} (FE : ∀ y, Edg (fh (F y))) (Fr : ∀ k i, Reg E0 H0 fun y => F y k i)
    (hF : ∀ (g : G) y, ∃ A : EV 3 ≃ₗ[ℝ] EV 3, ∀ k, A (fh (F y) k) = fh (F (g • y)) (dact n (th g) k)) (N : ℕ) : PreservedPolygon (G := G) (Basic E0 H0) th F N := by
  classical
  obtain ⟨ch, inj, fx⟩ := cd
  have QE : ∀ y, Edg (fh (NF (F y))) := fun y => NF_edg hn (FE y)
  have Qr : ∀ k i, Reg E0 H0 fun y => NF (F y) k i := NF_reg hn FE Fr fun k => ⟨PL.N1.reg_K hj (csK k).1, PL.N1.reg_K hj (csK k).2⟩
  have Qt : ∀ (g : G) y k, fh (NF (F (g • y))) (dact n (th g) k) = T3 (th g) (fh (NF (F y)) k) := fun g y k => by
    obtain ⟨A, hA⟩ := hF g y; exact NF_tr hn (FE y) (FE (g • y)) A hA k
  obtain ⟨W, fW, pm, X, V0, a, A, B, C, ai, aV, aX, ap, fAB, aAB, AB, ⟨uA, uA0, uA1⟩, ⟨uB, uB0, uB1⟩⟩ := kept_carrier (S := Basic E0 H0) hn th ch inj (F := fun y => NF (F y)) (fun y => (QE y).pd hn) Qr Qt
  let _ := actV pm
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  have C' : Carrier (rho.comp (th.prod ch)) X V0 := PL.N2.carrier_conv y0 C
  have nf : NoFix (rho.comp (th.prod ch)) (Basic E0 H0) := kept_nofix th ch fx
  obtain ⟨D, N0, h⟩ := PL.N2.Ex.exact_ex (r := 0) cl' hne C' nf hs ga fun g i k => PL.N1.reg_K hj (tt_mem csK (th g, ch g) i k)
  obtain ⟨H, h1, ⟨P⟩, h2⟩ := h (max N N0) (le_max_right _ _)
  obtain ⟨Θ, t1, t2⟩ := PL.N2.realization_space_homeo C' nf hs P y0
  obtain ⟨real, aut⟩ := h2 P
  obtain ⟨sg1, sgm⟩ := sg_hom C' H
  let s0 : G →* Aut (P.P y0) :=
    { toFun := fun g => ⟨sg C' H g, sg_comb C' P hs g y0⟩
      map_one' := Subtype.ext sg1
      map_mul' := fun g g' => Subtype.ext (sgm g g') }
  have s0b : Function.Bijective s0 := ⟨fun g g' q => PL.N2.Ex.sg_inj C' y0 H (congrArg Subtype.val q), fun α => by
    obtain ⟨g, hg⟩ := (aut y0 α.1).1 α.2; exact ⟨g, Subtype.ext hg.symm⟩⟩
  let e : ZMod n → Nm H := fun k => .inl ⟨a k, aV k⟩
  have Pe : ∀ y k, P.P y (e k) = X y (a k) := fun y k => by
    obtain ⟨c, -, hc⟩ := P.P_vec y (e k)
    have hc : ((1, X y (a k)) : ℝ × (Fin (0 + 3 + 1) → ℝ)) = c • (1, P.P y (e k)) := hc
    have c1 : (1 : ℝ) = c * 1 := congrArg Prod.fst hc
    rw [mul_one] at c1; subst c1
    rw [one_smul] at hc; exact (congrArg Prod.snd hc).symm
  -- the marked face
  have mark : ∀ y, PT4.G.FaceAs (F y) (P.P y) e := fun y => by
    refine ⟨fun k k' q => ai (congrArg Subtype.val (Sum.inl.inj q)), ?_, ?_⟩
    · have fA := ((P.facets y (FM H (.inl A) y)).2 (.inr (.inl ⟨uA, uA0, .inl A, ⟨fun y => (fAB y).1, uA1⟩, rfl⟩))).1
      have fB := ((P.facets y (FM H (.inl B) y)).2 (.inr (.inl ⟨uB, uB0, .inl B, ⟨fun y => (fAB y).2, uB1⟩, rfl⟩))).1
      have R : Set.range e = FM H (.inl A) y ∩ FM H (.inl B) y := by
        ext i
        rcases i with b | q
        · constructor
          · rintro ⟨k, hk⟩
            obtain rfl : (⟨a k, aV k⟩ : {a : W // a ∉ V0}) = b := Sum.inl.inj hk
            exact ⟨⟨A, rfl, (aAB k).1⟩, ⟨B, rfl, (aAB k).2⟩⟩
          · rintro ⟨⟨Z, q, z⟩, ⟨Z', q', z'⟩⟩
            obtain rfl : A = Z := Sum.inl.inj q
            obtain rfl : B = Z' := Sum.inl.inj q'
            obtain ⟨k, hk⟩ := AB b.1 z z'
            exact ⟨k, congrArg Sum.inl (Subtype.ext hk.symm)⟩
        · constructor
          · rintro ⟨k, hk⟩; cases hk
          · rintro ⟨⟨⟨-, z⟩, -⟩, ⟨⟨-, z'⟩, -⟩⟩
            obtain ⟨k, hk⟩ := AB _ z z'
            exact absurd (hk ▸ C'.inv0 q.1 _ (H.base_mem q.2.1)) (aV k)
      rw [R]
      exact (PT4.GConv.isFace_vf _ _).2 (PT4.Mk.inter_face ((PT4.GConv.isFace_vf _ _).1 fA) ((PT4.GConv.isFace_vf _ _).1 fB))
    · let J : EV 3 →ₗ[ℝ] ℝ × (Fin 4 → ℝ) :=
        { toFun := fun z => (z 0, ![z 1, z 2, 0, 0])
          map_add' := fun z z' => Prod.ext rfl (by funext i; fin_cases i <;> simp)
          map_smul' := fun t z => Prod.ext rfl (by funext i; fin_cases i <;> simp) }
      have Ji : Function.Injective J := fun z z' q => by
        have q0 : z 0 = z' 0 := congrArg Prod.fst q
        have q1 : z 1 = z' 1 := congrFun (congrArg Prod.snd q) 0
        have q2 : z 2 = z' 2 := congrFun (congrArg Prod.snd q) 1
        funext i; fin_cases i
        exacts [q0, q1, q2]
      refine ⟨(J ∘ₗ (BB hn (FE y)).symm.toLinearMap) ∘ₗ I3.toLinearMap, fun _ => 1, (Ji.comp (BB hn (FE y)).symm.injective).comp I3.injective, fun k => ⟨one_pos, ?_⟩⟩
      show J ((BB hn (FE y)).symm (fh (F y) k)) = _
      rw [one_smul, Pe, aX, ← NF_fh hn (FE y) k, LinearEquiv.symm_apply_apply]; rfl
  refine ⟨Nm H, inferInstance, P.P y0, MulEquiv.ofBijective s0 s0b, Θ, e, ?_, P.poly y0, fun g w w' q => ?_, fun g k => ?_, fun w => ?_⟩
  · rw [← Nat.card_eq_fintype_card]; exact lt_of_le_of_lt (le_max_left _ _) h1
  · have : PT4.W10.ren (PT4.G.comb_symm (sg_comb C' P hs g y0)) w = w' := Subtype.ext (funext fun i => by
      have := q ((sg C' H g).symm i)
      show w.1 ((sg C' H g).symm i) = w'.1 i
      rw [← this]; exact congrArg w'.1 ((sg C' H g).apply_symm_apply i))
    rw [← this]; exact t2 g (PT4.G.cl w)
  · exact congrArg Sum.inl (Subtype.ext (ap g k))
  · obtain ⟨y, hy, -⟩ := real y0 w
    have q : Θ (cls w) = y := t1 w y hy
    have key : IsMarkedFace (F y) w.1 e := (mark y).move hy
    exact (congrArg (fun z => IsMarkedFace (F z) w.1 e) q).mpr key

/-! ## 5. Regular families, by Lemma 2.2 -/

theorem kept_model {G st : Type} [Group G] [Fintype G] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)] (hne : Nonempty (Basic E0 H0)) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (th : G →* DihedralGroup n) (cd : Condition (G := G) (Basic E0 H0) th) {p : Basic E0 H0 → ZMod n → Fin 2 → ℝ} {c : Basic E0 H0 → ZMod n → ℝ}
    (pr : ∀ k i, Reg E0 H0 fun y => p y k i) (cR : ∀ k, Reg E0 H0 fun y => c y k) (hE : ∀ y, Edg (fh (p y))) (c0 : ∀ y k, 0 < c y k)
    (hW : ∀ (g : G) y, ∃ (M : EV 3 ≃ₗ[ℝ] EV 3) (a : ZMod n → ℝ) (la : ℝ), 0 < la ∧ (∀ k, M (fh (p y) k) = a k • fh (p (g • y)) (dact n (th g) k)) ∧ ∀ k, c y k * a k = la * c (g • y) (dact n (th g) k)) (N : ℕ) :
    PreservedPolygon (G := G) (Basic E0 H0) th p N := by
  classical
  obtain ⟨κ, hκ, csK⟩ := cs_field n
  have bm : ∀ g : G, PT4.Equi.BasicMap (S := Basic E0 H0) fun y => ((g • y : Basic E0 H0) : st → ℝ) := fun g => NamelessShapes.Remarks.regular_isBasicMap ⟨E0, H0, rfl⟩ (ar g)
  obtain ⟨m, T, π, ι, ⟨E1, H1, T1⟩, T2, -, T4, T5, j, T6⟩ := PL.N1.lem_model bm κ hκ
  have T1 : T = Basic E1 H1 := T1
  subst T1
  let act : MulAction G (Basic E1 H1) :=
    { smul := fun g x => ι (g • ι.symm x)
      one_smul := fun x => by show ι ((1 : G) • ι.symm x) = x; rw [one_smul, ι.apply_symm_apply]
      mul_smul := fun g h x => by show ι ((g * h) • ι.symm x) = ι (g • ι.symm (ι (h • ι.symm x))); rw [ι.symm_apply_apply, mul_smul] }
  have he : ∀ (g : G) y, ι (g • y) = g • ι y := fun g y => by show _ = ι (g • ι.symm (ι y)); rw [ι.symm_apply_apply]
  have hs : ∀ (g : G) x, ι.symm (g • x) = g • ι.symm x := fun g x => ι.symm_apply_apply _
  have sm : ∀ (g : G) (x : Basic E1 H1) i, (g • x).1 i = x.1 ((π g).symm i) := fun g x i => by
    have := T4 g (ι.symm x) i; rw [ι.apply_symm_apply] at this; exact this
  have co : ∀ {f : Basic E0 H0 → ℝ}, Reg E0 H0 f → Reg E1 H1 fun x => f (ι.symm x) := fun {f} hf =>
    PT4.G.Reg.comp' (co := (Subtype.val : Basic E1 H1 → Fin m → ℝ)) (co' := (Subtype.val : Basic E0 H0 → st → ℝ)) (m := fun x => ι.symm x) T5 hf
  let F : Basic E1 H1 → ZMod n → Fin 2 → ℝ := fun x => FF (p (ι.symm x)) (c (ι.symm x))
  have K : PreservedPolygon (G := G) (Basic E1 H1) th F N := kept_closed hn T2 (by obtain ⟨y⟩ := hne; exact ⟨_, (ι y).2⟩) th (cd.move ι.toEquiv he)
    (fun g x => by unfold nsq; simp only [sm]; exact Equiv.sum_comp (π g).symm fun i => x.1 i ^ 2)
    (fun g i => by simp only [sm]; exact PT4.Fp.Reg.coord _) T6 csK (F := F) (fun x => FF_edg hn (hE _) (c0 _))
    (FF_reg (p := fun x => p (ι.symm x)) (c := fun x => c (ι.symm x)) (fun k i => co (pr k i)) (fun k => co (cR k)) hn (fun x => hE _) fun x => c0 _)
    (fun g x => by
      obtain ⟨M, a, la, l0, hM, ha⟩ := hW g (ι.symm x)
      simp only [F, hs]
      exact FF_tr hn (hE _) (c0 _) (hE _) (c0 _) M l0 hM ha) N
  refine K.back ι he fun y => ?_
  refine ⟨(I3.trans (LL hn (hE y) (c0 y))).trans I3.symm, fun k => Sg (p y) (c y) ⬝ᵥ fh (p y) k, fun k => ⟨Sg_pos hn (hE y) (c0 y) k, ?_⟩⟩
  show I3.symm (LL hn (hE y) (c0 y) (fh (p y) k)) = _
  rw [LL_p, map_smul]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  show fh (FF (p y) (c y)) k = fh (F (ι y)) k
  simp only [F]; rw [ι.symm_apply_apply]

/-! ## 6. The theorems -/

/-- **Words.** Let a finite group `G` act by basic maps on a non-empty basic set `S`. Let `n ≥ 3`, let `θ` be a homomorphism from `G` to the group `Dih(n)` of the symmetries of a regular `n`-gon, which acts on the names `ℤ/n` of its vertices, and let `p(y)`, `y` in `S`, be a basic family of convex `n`-gons such that for all `g` and `y` the polygon `p(y)` is projectively equivalent to `p(gy)` by `k ↦ θ(g) k`.
Suppose that there is a homomorphism `χ : G → {1, -1}` such that `(θ, χ)` is injective and each `g ≠ 1` that fixes a point of `S` has `θ(g) ≠ 1`, and `χ(g) = -1` if `θ(g)` is a reflection. Then for each `N` there is a 4-polytope with more than `N` vertices, with the group `G` of automorphisms and the shape space with names `S`, equivariantly, and with a 2-face that `G` preserves by `θ` and that has the shape `p(Θ[w])` in each realization `w`.

**Hand proof.** (1) Weights. For `n ≥ 4` let `c_k(y) > 0` be the root of order `2n(n-2)(n-3)` of the product `ψ_k` of the quotients of squares of determinants of three vertices. Under a projective map with names all `ψ_k` change by the factors of the vertices and one common factor. So the vectors `c_k (1, p_k)` go to common multiples of each other. For `n = 3` all triangles are equivalent, and we take one triangle.
(2) By Lemma 2.2 we can suppose that `S` is closed, that `G` permutes the coordinates, that `p` and `c` are regular and that a number `κ` with `cos 2πk/n, sin 2πk/n ∈ ℚ(κ)` is a coordinate. Scale with the weights: then each `g` acts on the vectors `(1, F_k(y))` by a linear map.
(3) Normal form (`KeptNormal`): the polygons `q(y) = NF (F(y))` are projectively equivalent to `p(y)`, regular in `y`, and `q(gy)_(θ(g) k) = t(θ(g)) q(y)_k` with the fixed orthogonal maps `t(d)`.
(4) Carrier (`KeptHub`, `KeptTable`, `KeptCarrier`): cut the convex hull of `q(y) × {0}` and `q(y) × {two points}` in `ℝ^4` near its vertices outside the polygon. The result is a carrier for `S` and the orthogonal group of the elements `(θ(g), χ(g))`. Its vertices outside `V₀` are the vertices of the polygon, and the polygon is the intersection of two facets. By the condition no reflection of the group fixes a point of `S`.
(5) The construction of Sections 3.4 to 3.6 and the exactness of Section 4 give the polytopes for all large `N`. The vertices of the polygon are vertices of the glued polytope, and the polygon is the intersection of the two facets that belong to the two facets of the carrier; no vertex of a host lies in both.

**Fidelity.** The implication from (b) to (a) of Theorem 8.16. `S` need not be compact. `IsBasicMap` of `y ↦ (p(y)_k)_k` says that the family is basic. `IsPolygon n (p y)` says that the points are the vertices of a convex polygon and that each set `{k, k+1}` is an edge. `dact` is the action of the dihedral group of Mathlib on `ℤ/n`: `r i` is `k ↦ k + i`, and `sr i`, the reflections, are `k ↦ -k - i`.
The hypothesis `hS` is printed; the Lean proof does not use it. The result is for each `N`; the print has the same. No published theorem is a hypothesis. The carrier with its explicit cuts is in the proof and not in the statement; it is `kept_carrier`. -/
theorem kept_if {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hS : IsBasic S) (ne : S.Nonempty) (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (q : ZMod n × Fin 2) => p y q.1 q.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g)))
    (cd : Condition (G := G) S th) (N : ℕ) : PreservedPolygon (G := G) S th p N := by
  classical
  have : NeZero n := ⟨by omega⟩
  have : Fintype G := Fintype.ofFinite G
  have hE : ∀ y, Edg (fh (p y)) := fun y => gon_edg (hF y)
  have neS : Nonempty S := ne.to_subtype
  by_cases n3 : n = 3
  · -- triangles
    subst n3
    obtain ⟨st, fst, E0, H0, act, Ψ, he, ar, -⟩ := state_exP hG hp
    have neY : Nonempty (Basic E0 H0) := neS.map Ψ
    have D : ∀ {p : ZMod 3 → Fin 2 → ℝ}, Edg (fh p) → ∀ σ : Equiv.Perm (ZMod 3), d3 (fh p (σ 0)) (fh p (σ 1)) (fh p (σ 2)) ≠ 0 := fun h σ =>
      h.ne hn (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    have map0 : ∀ y, ∃ L : EV 3 ≃ₗ[ℝ] EV 3, ∀ k : ZMod 3, L (fh (p y) k) = fh tri0 k := fun y => tri_map (w := fh (p y)) (w' := fh tri0) (D (hE y) 1) tri0_d
    have E0' : Edg (fh tri0) := by
      obtain ⟨y⟩ := neS
      obtain ⟨L, hL⟩ := map0 y
      exact (hE y).map L (fun _ => one_pos) fun k => by rw [hL, one_smul]
    have K := kept_model (N := N) neY hn ar th (cd.move Ψ.toEquiv he) (p := fun _ => tri0) (c := fun _ _ => 1) (fun k i => by
        have r0 : Reg E0 H0 fun _ => (0 : ℝ) := PT4.Fa.Reg.zero
        have r1 : Reg E0 H0 fun _ => (1 : ℝ) := PT4.Fa.Reg.one
        have : ∀ k : Fin 3, Reg E0 H0 fun _ => tri0 k i := fun k => by fin_cases k <;> fin_cases i <;> first | exact r0 | exact r1
        exact this k) (fun _ => PT4.Fa.Reg.one) (fun _ => E0') (fun _ _ => one_pos) fun g y => by
      obtain ⟨M, hM⟩ := tri_map (w := fh tri0) (w' := fun k => fh tri0 (dact 3 (th g) k)) tri0_d (D E0' (dact 3 (th g)))
      exact ⟨M, fun _ => 1, 1, one_pos, fun k => by rw [one_smul]; exact hM k, fun _ => rfl⟩
    refine K.back Ψ he fun y => ?_
    obtain ⟨L, hL⟩ := map0 y
    exact ⟨(I3.trans L).trans I3.symm, fun _ => 1, fun k => ⟨one_pos, by
      show I3.symm (L (fh (p y) k)) = _
      rw [hL, one_smul, LinearEquiv.symm_apply_eq]; rfl⟩⟩
  · -- n >= 4
    have m0 : (n - 2) * (n - 3) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    let r : ℕ := 2 * (n * ((n - 2) * (n - 3)))
    have r0 : r ≠ 0 := Nat.mul_ne_zero two_ne_zero (Nat.mul_ne_zero (NeZero.ne n) m0)
    let c : S → ZMod n → ℝ := fun y k => psi (p y) k ^ ((r : ℝ)⁻¹)
    have c0 : ∀ y k, 0 < c y k := fun y k => Real.rpow_pos_of_pos (psi_pos hn (hE y) k) _
    have hc : ∀ y k, c y k ^ r = psi (p y) k := fun y k => Real.rpow_inv_natCast_pow (psi_pos hn (hE y) k).le r0
    have pc : Continuous fun y => fun q : ZMod n × Fin 2 => p y q.1 q.2 := hp.1
    have cc : Continuous c := continuous_pi fun k => (PT4.G.Reg.continuous pc (psi_reg hn hE k)).rpow_const fun y => Or.inl (psi_pos hn (hE y) k).ne'
    obtain ⟨st, fst, E0, H0, act, Ψ, he, ar, Pr⟩ := state_exP hG (root_basic hp (psi_reg hn hE) r0 cc c0 hc)
    have neY : Nonempty (Basic E0 H0) := neS.map Ψ
    have hs : ∀ (g : G) y, Ψ.symm (g • y) = g • Ψ.symm y := fun g y => by rw [Homeomorph.symm_apply_eq, he, Ψ.apply_symm_apply]
    have K := kept_model (N := N) neY hn ar th (cd.move Ψ.toEquiv he) (p := fun y => p (Ψ.symm y)) (c := fun y => c (Ψ.symm y)) (fun k i => Pr (.inl (k, i))) (fun k => Pr (.inr k)) (fun y => hE _) (fun y => c0 _) fun g y => by
      obtain ⟨M, a, ha⟩ := eqv g (Ψ.symm y)
      have a0 := fun k => (ha k).1
      have hM : ∀ k, ((I3.symm.trans M).trans I3) (fh (p (Ψ.symm y)) k) = a k • fh (p (g • Ψ.symm y)) (dact n (th g) k) := fun k => by
        show I3 (M (I3.symm (I3 (1, p (Ψ.symm y) k)))) = _
        rw [LinearEquiv.symm_apply_apply, (ha k).2, map_smul]; rfl
      have q0 : 0 < ∏ l, a l := Finset.prod_pos fun l _ => a0 l
      have la0 : 0 < (∏ l, a l) ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos q0 _
      refine ⟨(I3.symm.trans M).trans I3, a, (∏ l, a l) ^ ((n : ℝ)⁻¹), la0, fun k => by simp only [hs]; exact hM k, fun k => ?_⟩
      simp only [hs]
      refine (pow_left_inj₀ (mul_pos (c0 _ _) (a0 k)).le (mul_pos la0 (c0 _ _)).le r0).1 ?_
      have t := psi_tr hn (hE (Ψ.symm y)) (g := th g) ((I3.symm.trans M).trans I3) a0 hM k
      have e1 : ((∏ l, a l) ^ ((n : ℝ)⁻¹)) ^ r = ((∏ l, a l) ^ 2) ^ ((n - 2) * (n - 3)) := by
        rw [show r = n * (2 * ((n - 2) * (n - 3))) by simp only [r]; ring, pow_mul, Real.rpow_inv_natCast_pow q0.le (NeZero.ne n), pow_mul]
      rw [mul_pow, mul_pow, hc, hc, e1, ← t, mul_comm]
    exact K.back Ψ he fun y => ⟨LinearEquiv.refl ℝ _, fun _ => 1, fun k => ⟨one_pos, by rw [one_smul, Ψ.symm_apply_apply]; rfl⟩⟩

/-- **Words.** In the situation of `kept_if` let `S` be compact. Then these are equivalent: the condition (b); the polytopes of (a) exist for each `N`; a polytope of (a) exists for one `N ≥ 9`.

**Hand proof.** (b) gives (a) for each `N` by `kept_if`. From each `N` go to `N = 9`. A polytope for one `N ≥ 9` has more than nine vertices, and `kept_polygon` gives the condition.

**Fidelity.** Theorem 8.16 for compact `S`, with the sentence that one `N ≥ 9` is enough. For `S` that is not compact only `kept_if` is claimed. -/
theorem kept_iff {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hS : IsBasic S) (ne : S.Nonempty) (cS : IsCompact S) (hG : ActsByBasicMaps G S) {n : ℕ} (hn : 3 ≤ n) (th : G →* DihedralGroup n)
    (p : S → ZMod n → Fin 2 → ℝ) (hp : IsBasicMap fun (y : S) (q : ZMod n × Fin 2) => p y q.1 q.2) (hF : ∀ y, IsPolygon n (p y)) (eqv : ∀ (g : G) y, NamelessShapes.Challenge.IsProjIso (p y) (p (g • y)) (dact n (th g))) :
    ((∀ N, PreservedPolygon (G := G) S th p N) ↔ Condition (G := G) S th) ∧ ((∃ N, 9 ≤ N ∧ PreservedPolygon (G := G) S th p N) ↔ Condition (G := G) S th) := by
  have cpS : CompactSpace S := isCompact_iff_compactSpace.1 cS
  have fwd : ∀ N, 9 ≤ N → PreservedPolygon (G := G) S th p N → Condition (G := G) S th := by
    rintro N hN ⟨V, fV, v, s, Θ, e, h1, h2, h3, h4, h5⟩
    obtain ⟨χ, -, a, b⟩ := kept_polygon hn th p hF v h2 (lt_of_le_of_lt hN h1) s Θ h3 e h4 h5
    exact ⟨χ, a, b⟩
  have bwd := kept_if hS ne hG hn th p hp hF eqv
  exact ⟨⟨fun h => fwd 9 le_rfl (h 9), bwd⟩, ⟨fun ⟨N, hN, h⟩ => fwd N hN h, fun h => ⟨9, le_rfl, bwd h 9⟩⟩⟩

end NamelessShapes.KeptExact

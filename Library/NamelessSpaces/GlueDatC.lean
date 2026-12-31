/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatB

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the choices for the cuts in Section 3.2, (3.6). Written from the Lean proof.

slo_abs and slo_reg. The coordinates of y enter through y_i/(1 + |y|^2) and similar quotients of absolute value at most 1. So all slopes have absolute value at most 1 and are regular.
idx_ex. The set of the names of the slopes of an edge has at least three members. Give three of them the names 0, 1, 2, with the slope 0 as the first one. If all numbers a^0 - 2 a^p + a^q with p and q different from the first name are not 0, then in particular those that condition (3.5) asks for are not 0.
cut_ex. Choose in each orbit of edges one edge with an order of its ends, and for each edge l an element that takes the chosen edge to l. The cuts of the chosen edge are given by the first formula, and those of l by the second one. If the chosen element takes the first end to the second end of l, the form tau changes its sign, and the slopes change their signs as well. So the forms of the star lemma, written with the ends of l, are the cuts of the paper.

=== STATEMENTS
* cut_ex : For a carrier over S, on which G keeps the norm of y, with names of the edges and of the facets at each edge and with vectors a^r_l, kappa and eps as in the star lemma, there are choices for the cuts as in Section 3.2 whose forms are the forms of the star lemma for a suitable numbering of the slopes.
* idx_ex : The names of the slopes of an edge can be written as three first names and a finite set, with the slope 0 as the first name, such that the vectors a^r satisfy (3.5) if all differences a^0 - 2 a^p + a^q with p, q different from the first name are not 0.
* slo_abs : Each slope has absolute value at most 1.
* slo_reg : Each slope is a regular function on S.
-/

/-! # Nameless spaces: glue dat c

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol)

open PT4.Fp (Reg)

open PL.N2.St (orbO)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

section

variable {n : ℕ} {G : Type} [Group G] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

theorem bb_abs (y : Fin n → ℝ) (i) : |bb y i| ≤ 1 := by
  have h := nsq_nonneg y
  have h1 : (0 : ℝ) < 1 + nsq y := by linarith
  rcases i with _ | i
  · show |1 / (1 + nsq y)| ≤ 1
    rw [abs_of_nonneg (div_nonneg zero_le_one h1.le), div_le_one h1]; linarith
  · show |y i / (1 + nsq y)| ≤ 1
    have h2 : y i ^ 2 ≤ nsq y := Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [abs_div, abs_of_pos h1, div_le_one h1, abs_le]
    constructor <;> nlinarith [sq_nonneg (y i - 1), sq_nonneg (y i + 1)]

theorem slo_abs (t : Option G) (r : Idx n t) (y : Basic E0 H0) : |slo t r y| ≤ 1 := by
  have o1 : ∀ (s : G) i, |oo s i y| ≤ 1 := fun s i => by
    have a := abs_le.1 (bb_abs y.1 i); have b := abs_le.1 (bb_abs (s • y).1 i)
    rw [abs_le]; unfold oo; constructor <;> linarith [a.1, a.2, b.1, b.2]
  have e1 : ∀ (s : G) i, |ee s i y| ≤ 1 := fun s i => by
    have a := abs_le.1 (bb_abs y.1 i); have b := abs_le.1 (bb_abs (s • y).1 i)
    rw [abs_le]; unfold ee; constructor <;> linarith [a.1, a.2, b.1, b.2]
  rcases t with _ | s
  · rcases r with _ | _ | _ | i
    · show |(0 : ℝ)| ≤ 1; simp
    · show |(1 / 4 : ℝ)| ≤ 1; rw [abs_le]; norm_num
    · show |(1 / 2 : ℝ)| ≤ 1; rw [abs_le]; norm_num
    · have a := abs_le.1 (bb_abs y.1 i)
      show |(6 + bb y.1 i) / 8| ≤ 1
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
  · rcases r with _ | i | i | i | ⟨i, j⟩
    · show |(0 : ℝ)| ≤ 1; simp
    · have a := abs_le.1 (o1 s (some i))
      show |oo s (some i) y / 2| ≤ 1
      rw [abs_le]; constructor <;> linarith [a.1, a.2]
    · exact o1 s _
    · show |oo s (some i) y ^ 3| ≤ 1
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (o1 s _)
    · show |oo s (some i) y * ee s j y| ≤ 1
      rw [abs_mul]; exact mul_le_one₀ (o1 s _) (abs_nonneg _) (e1 s _)

theorem reg_ev (p : MvPolynomial (Fin n) ℚ) {f : Basic E0 H0 → Fin n → ℝ} (hf : ∀ i, Reg E0 H0 fun y => f y i) : Reg E0 H0 fun y => MvPolynomial.aeval (f y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using Reg.const (E := E0) (H := H0) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf i)

/-- regular functions composed with an element of the group -/
theorem reg_g (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (g : G) {f : Basic E0 H0 → ℝ} (hf : Reg E0 H0 f) : Reg E0 H0 fun y => f (g • y) := by
  obtain ⟨p, q, h⟩ := hf
  have := (reg_ev p (ga g)).div (reg_ev q (ga g)) fun y => (h (g • y)).1
  convert this using 2 with y
  exact (h (g • y)).2

theorem bb_reg (i) : Reg E0 H0 fun y => bb y.1 i := by
  have h1 : Reg E0 H0 fun y => 1 + nsq y.1 := r1.add (Reg.sum _ fun i => by simpa only [sq] using (Reg.coord i).mul (Reg.coord i))
  have h0 : ∀ y : Basic E0 H0, 1 + nsq y.1 ≠ 0 := fun y => by have := nsq_nonneg y.1; positivity
  rcases i with _ | i
  · exact r1.div h1 h0
  · exact (Reg.coord i).div h1 h0

theorem slo_reg (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (t : Option G) (r : Idx n t) : Reg E0 H0 fun y : Basic E0 H0 => slo t r y := by
  have q : ∀ c : ℚ, Reg E0 H0 fun _ => (c : ℝ) := Reg.const
  have half : ∀ {f : Basic E0 H0 → ℝ}, Reg E0 H0 f → Reg E0 H0 fun y => f y / 2 := fun h => by
    have := h.mul (q (1 / 2)); convert this using 2 with y; push_cast; ring
  have o1 : ∀ (s : G) i, Reg E0 H0 fun y => oo s i y := fun s i => half ((bb_reg i).sub (reg_g ga s (bb_reg i)))
  have e1 : ∀ (s : G) i, Reg E0 H0 fun y => ee s i y := fun s i => half ((bb_reg i).add (reg_g ga s (bb_reg i)))
  rcases t with _ | s
  · rcases r with _ | _ | _ | i
    · exact r0
    · have := q (1 / 4); convert this using 2; show (1 / 4 : ℝ) = _; push_cast; ring
    · have := q (1 / 2); convert this using 2; show (1 / 2 : ℝ) = _; push_cast; ring
    · have := ((q 6).add (bb_reg i)).mul (q (1 / 8)); convert this using 2 with y; show (6 + bb y.1 i) / 8 = _; push_cast; ring
  · rcases r with _ | i | i | i | ⟨i, j⟩
    · exact r0
    · exact half (o1 s _)
    · exact o1 s _
    · have := ((o1 s (some i)).mul (o1 s (some i))).mul (o1 s (some i)); convert this using 2 with y; show oo s (some i) y ^ 3 = _; ring
    · exact (o1 s _).mul (e1 s _)

/-- three first names -/
theorem split3 {I : Type} [Finite I] (c : Fin 3 → I) (ci : Function.Injective c) : ∃ (μ : Type) (_ : Fintype μ) (E : Fin 3 ⊕ μ ≃ I), ∀ k, E (.inl k) = c k := by
  refine ⟨{x : I // x ∉ Set.range c}, Fintype.ofFinite _, Equiv.ofBijective (Sum.elim c Subtype.val) ⟨?_, fun x => ?_⟩, fun k => rfl⟩
  · rintro (a | a) (b | b) h
    · exact congrArg _ (ci h)
    · exact absurd ⟨a, h⟩ b.2
    · exact absurd ⟨b, h.symm⟩ a.2
    · exact congrArg _ (Subtype.ext h)
  · by_cases h : x ∈ Set.range c
    · obtain ⟨k, hk⟩ := h; exact ⟨.inl k, hk⟩
    · exact ⟨.inr ⟨x, h⟩, rfl⟩

/-- the names of the slopes as `Fin 3 ⊕ μ`; the first name is the slope 0, and the second differences with it at the first place give (eq:B) -/
theorem idx_ex (t : Option G) (h : t ≠ none → Nonempty (Fin n)) : ∃ (μ : Type) (_ : Fintype μ) (E : Fin 3 ⊕ μ ≃ Idx n t),
    ∀ a : Idx n t → ℝ, (∀ p q : Fin 3 ⊕ μ, p ≠ .inl 0 → q ≠ .inl 0 → a (E (.inl 0)) - 2 * a (E p) + a (E q) ≠ 0) → NonDeg t a := by
  rcases t with _ | s
  · have : Finite (FI n) := Finite.of_injective (β := Fin 3 ⊕ Option (Fin n)) (fun x => match x with | .c0 => .inl 0 | .c1 => .inl 1 | .c2 => .inl 2 | .co i => .inr i) (by
      rintro (_ | _ | _ | i) (_ | _ | _ | j) h <;> simp_all)
    obtain ⟨μ, iμ, E, hE⟩ := split3 (I := FI n) ![.c0, .c1, .c2] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    refine ⟨μ, iμ, E, fun a ha => ?_⟩
    have := ha (.inl 1) (.inl 2) (by simp) (by simp)
    erw [hE, hE, hE] at this; exact this
  · obtain ⟨i0⟩ := h (by simp)
    have : Finite (MI n) := Finite.of_injective (β := Unit ⊕ (Fin 3 × Fin n) ⊕ (Fin n × Option (Fin n)))
      (fun x => match x with | .zero => .inl () | .half i => .inr (.inl (0, i)) | .one i => .inr (.inl (1, i)) | .cube i => .inr (.inl (2, i)) | .mix i j => .inr (.inr (i, j))) (by
      rintro (_ | i | i | i | ⟨i, j⟩) (_ | i' | i' | i' | ⟨i', j'⟩) h <;> simp_all)
    obtain ⟨μ, iμ, E, hE⟩ := split3 (I := MI n) ![.zero, .half i0, .one i0] (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
    have E0 : E (.inl 0) = .zero := hE 0
    refine ⟨μ, iμ, E, fun a ha i => ?_⟩
    have ne : ∀ x : MI n, x ≠ .zero → E.symm x ≠ .inl 0 := fun x hx k => hx (by rw [← E0, ← k, Equiv.apply_symm_apply])
    have := ha (E.symm (.half i)) (E.symm (.one i)) (ne _ (by simp)) (ne _ (by simp))
    erw [E.apply_symm_apply, E.apply_symm_apply, E0] at this; exact this

end

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

variable {L : Type} [Fintype L] [MulAction G L] {e0 e1 : L → V}

/-- the chosen edge of an orbit, with an order of its ends -/
noncomputable def Ro (e0 e1 : L → V) (o : MulAction.orbitRel.Quotient G L) : V × V := (e0 o.out, e1 o.out)

theorem out_ex (l : L) : ∃ g : G, g • (orbO G l).out = l := by
  have h : (MulAction.orbitRel G L) l (orbO G l).out := Quotient.exact (Quotient.out_eq (orbO G l)).symm
  exact MulAction.orbitRel_apply.1 h

theorem orbO_out (o : MulAction.orbitRel.Quotient G L) : orbO G o.out = o := Quotient.out_eq o

theorem orbO_smul (g : G) (l : L) : orbO G (g • l) = orbO G l := Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

theorem Eo_cast (D : CutData G X V0) {p p' : V × V} (h : p = p') (r : Idx n (turn G p)) : D.Eo p' (cast (congrArg (fun p => Idx n (turn G p)) h) r) = D.Eo p r := by subst h; rfl

theorem cut_ex (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1)
    (h1 : ∀ l, Eg X V0 (e0 l) (e1 l)) (h2 : ∀ v w, Eg X V0 v w → ∃ l, s(v, w) = s(e0 l, e1 l)) (h3 : ∀ (g : G) l, s(e0 (g • l), e1 (g • l)) = s(g • e0 l, g • e1 l))
    (h4 : ∀ l l', s(e0 l, e1 l) = s(e0 l', e1 l') → l = l')
    {tri : L → Fin m → Fa X} (t1 : ∀ l (F : Fa X), (e0 l ∈ F.1 ∧ e1 l ∈ F.1) ↔ ∃ i, tri l i = F) (t2 : ∀ l, Function.Injective (tri l)) (t3 : ∀ (g : G) l i, (tri (g • l) i).1 = (g • ·) '' (tri l i).1)
    {μ : MulAction.orbitRel.Quotient G L → Type} [∀ o, Fintype (μ o)] (E : ∀ o, Fin 3 ⊕ μ o ≃ Idx n (turn G (Ro e0 e1 o)))
    (hE : ∀ o, ∀ a : Idx n (turn G (Ro e0 e1 o)) → ℝ, (∀ p q : Fin 3 ⊕ μ o, p ≠ .inl 0 → q ≠ .inl 0 → a (E o (.inl 0)) - 2 * a (E o p) + a (E o q) ≠ 0) → NonDeg _ a)
    (gl : L → G) (hg : ∀ l, gl l • (orbO G l).out = l) (σ : L → ℝ)
    (hσ : ∀ l, (gl l • e0 (orbO G l).out = e0 l ∧ gl l • e1 (orbO G l).out = e1 l ∧ σ l = 1) ∨ (gl l • e0 (orbO G l).out = e1 l ∧ gl l • e1 (orbO G l).out = e0 l ∧ σ l = -1))
    (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin m → ℝ) (hT : ∀ o p q i, p ≠ .inl 0 → q ≠ .inl 0 → Tb o (.inl 0) i - 2 * Tb o p i + Tb o q i ≠ 0)
    (κ : ℝ) (κ0 : 0 < κ) (κ1 : κ < 1) (c k : ℕ) (c0 : 0 < c) :
    ∃ (D : CutData G X V0) (γ : ∀ l, Fin 3 ⊕ μ (orbO G l) ≃ Idx n (turn G (D.rep s(e0 l, e1 l)))), (∀ y, D.ep y = ((c : ℝ) * (1 + nsq y.1) ^ k)⁻¹) ∧
      ∀ l r y z, D.Ec ρ s(e0 l, e1 l) (γ l r) y z = ∑ i, Tb (orbO G l) r i * HF (X y) (tri l i).1 z - D.ep y * (z.1 + κ * (σ l * slo _ (E (orbO G l) r) ((gl l)⁻¹ • y)) * ta (X y (e0 l)) (X y (e1 l)) z) := by
  let o0 : V × V := ⟨C.G4.choose, C.G4.choose⟩
  let lk : Sym2 V → Option L := fun e => if h : ∃ l, s(e0 l, e1 l) = e then some h.choose else none
  have lk1 : ∀ l, lk s(e0 l, e1 l) = some l := fun l => by
    have h : ∃ l', s(e0 l', e1 l') = s(e0 l, e1 l) := ⟨l, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h, h4 _ _ h.choose_spec]
  let R := Ro (G := G) e0 e1
  have Ri : ∀ o o', R o = R o' → o = o' := fun o o' h => by
    have := h4 o.out o'.out (by rw [show e0 o.out = e0 o'.out from congrArg Prod.fst h, show e1 o.out = e1 o'.out from congrArg Prod.snd h])
    rw [← orbO_out o, ← orbO_out o', this]
  let rep : Sym2 V → V × V := fun e => (lk e).elim o0 fun l => R (orbO G l)
  let mv : Sym2 V → G := fun e => (lk e).elim 1 gl
  have rep1 : ∀ l, rep s(e0 l, e1 l) = R (orbO G l) := fun l => by show (lk _).elim _ _ = _; rw [lk1]; rfl
  have mv1 : ∀ l, mv s(e0 l, e1 l) = gl l := fun l => by show (lk _).elim _ _ = _; rw [lk1]; rfl
  let aa : (p : V × V) → Idx n (turn G p) → Set V → ℝ := fun p r Z => if h : ∃ o, R o = p then
    ∑ i, if (tri h.choose.out i).1 = Z then Tb h.choose ((E h.choose).symm (cast (congrArg (fun p => Idx n (turn G p)) h.choose_spec.symm) r)) i else 0 else 0
  have aR : ∀ o r Z, aa (R o) r Z = ∑ i, if (tri o.out i).1 = Z then Tb o ((E o).symm r) i else 0 := fun o r Z => by
    have h : ∃ o', R o' = R o := ⟨o, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h]
    have key : ∀ o' (e : R o' = R o), (∑ i, if (tri o'.out i).1 = Z then Tb o' ((E o').symm (cast (congrArg (fun p => Idx n (turn G p)) e.symm) r)) i else 0) = ∑ i, if (tri o.out i).1 = Z then Tb o ((E o).symm r) i else 0 := fun o' e => by
      obtain rfl := Ri _ _ e; rfl
    exact key _ h.choose_spec
  let D : CutData G X V0 :=
    { rep := rep, mv := mv, a := aa, κ := κ, κ0 := κ0, κ1 := κ1, C := c, C0 := c0, k := k
      edge := fun v w e => by obtain ⟨l, hl⟩ := h2 v w e; rw [hl, rep1]; exact h1 _
      mv_rep := fun v w e => by
        obtain ⟨l, hl⟩ := h2 v w e; rw [hl, rep1, mv1]
        show s(gl l • e0 _, gl l • e1 _) = _
        rw [← h3, hg]
      orbit := fun v w e g => by
        obtain ⟨l, hl⟩ := h2 v w e
        have : s(g • v, g • w) = s(e0 (g • l), e1 (g • l)) := by rw [h3]; have := congrArg (Sym2.map (g • ·)) hl; simpa using this
        rw [this, hl, rep1, rep1, orbO_smul]
      eqB := fun v w e Z hZ => by
        obtain ⟨l, hl⟩ := h2 v w e
        rw [hl]
        have key : ∀ p, p = R (orbO G l) → p.1 ∈ Z → p.2 ∈ Z → NonDeg (turn G p) fun r => aa p r Z := by
          rintro _ rfl a b
          obtain ⟨i, hi⟩ := (t1 _ ⟨Z, hZ⟩).1 ⟨a, b⟩
          refine hE _ _ fun p q hp hq => ?_
          have v : ∀ x, aa (R (orbO G l)) (E (orbO G l) x) Z = Tb (orbO G l) x i := fun x => by
            rw [aR, Finset.sum_eq_single i, Equiv.symm_apply_apply, ite_eq_left (congrArg Subtype.val hi)]
            · intro j _ hj; exact ite_eq_right fun k => hj (t2 _ (Subtype.ext (k.trans (congrArg Subtype.val hi).symm)))
            · exact fun k => absurd (Finset.mem_univ i) k
          rw [v, v, v]; exact hT _ p q i hp hq
        exact key _ (rep1 l) }
  have e1' : ∀ l, R (orbO G l) = D.rep s(e0 l, e1 l) := fun l => (rep1 l).symm
  refine ⟨D, fun l => (E (orbO G l)).trans (Equiv.cast (congrArg (fun p => Idx n (turn G p)) (e1' l))), fun y => rfl, fun l r y z => ?_⟩
  have gm : D.mv s(e0 l, e1 l) = gl l := mv1 l
  unfold CutData.Ec
  rw [LinearMap.comp_apply, gm]
  obtain ⟨y', rfl⟩ : ∃ y', gl l • y' = y := ⟨(gl l)⁻¹ • y, smul_inv_smul _ _⟩
  obtain ⟨z', rfl⟩ : ∃ z', ac (ρ (gl l)).1 z' = z := ⟨ac (ρ (gl l)⁻¹).1 z, by rw [ac_mul, mul_inv_cancel, ac_one]⟩
  rw [inv_smul_smul, ac_mul, inv_mul_cancel, ac_one, ep_smul hn]
  show D.Eo (D.rep s(e0 l, e1 l)) (cast _ (E (orbO G l) r)) y' z' = _
  rw [Eo_cast D (e1' l)]
  unfold CutData.Eo
  rw [Ct_apply]
  have z1 : (ac (ρ (gl l)).1 z').1 = z'.1 := rfl
  rw [z1]
  have hf : ∀ i, HF (X (gl l • y')) (tri l i).1 (ac (ρ (gl l)).1 z') = HF (X y') (tri (orbO G l).out i).1 z' := fun i => by
    have := t3 (gl l) (orbO G l).out i
    rw [hg] at this
    rw [this]; exact HF_smul C _ _ _ _
  have ht : ta (X y' (R (orbO G l)).1) (X y' (R (orbO G l)).2) z' = σ l * ta (X (gl l • y') (e0 l)) (X (gl l • y') (e1 l)) (ac (ρ (gl l)).1 z') := by
    show ta (X y' (e0 (orbO G l).out)) (X y' (e1 (orbO G l).out)) z' = _
    rcases hσ l with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [← a, ← b, C.equi, C.equi, ta_iso, c, one_mul]
    · rw [← a, ← b, C.equi, C.equi, ta_iso, c, ta_swap (X y' (e0 (orbO G l).out)), neg_one_mul, neg_neg]
  rw [ht]
  simp only [hf]
  congr 1
  · have : ∀ Z : Set V, (if Z ∈ {Z | Fc X Z ∧ (R (orbO G l)).1 ∈ Z ∧ (R (orbO G l)).2 ∈ Z} then D.a (R (orbO G l)) (E (orbO G l) r) Z * HF (X y') Z z' else 0) =
        ∑ i, if (tri (orbO G l).out i).1 = Z then Tb (orbO G l) r i * HF (X y') Z z' else 0 := fun Z => by
      show (if _ then aa _ _ _ * _ else 0) = _
      rw [aR, Equiv.symm_apply_apply]
      split_ifs with q
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      · refine (Finset.sum_eq_zero fun i _ => ite_eq_right fun k => q ?_).symm
        have := (t1 (orbO G l).out (tri (orbO G l).out i)).2 ⟨i, rfl⟩
        rw [← k]; exact ⟨(tri (orbO G l).out i).2, this⟩
    refine (Finset.sum_congr rfl fun Z _ => (by convert this Z : _ = ∑ i, if (tri (orbO G l).out i).1 = Z then Tb (orbO G l) r i * HF (X y') Z z' else 0)).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · show _ * (z'.1 + κ * _ * _) = _
    ring

end

end PL.N2.Gl

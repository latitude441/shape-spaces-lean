/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Host
public import Library.Universal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The host family with regular vertices.
`sys_coreR`: `PT4.Per.sys_core` and: in each class of functions closed under +, *, 1/f, with the rational constants, that has the names of the system, are the columns and the cap coefficients of the core. `gv_R`: the vectors of the core (sides and caps) are in the class if the columns and the vectors of the further caps are. `family_hostR`: `family_hostF` and: the columns and the caps of the core are regular over Q as functions of the point y of S.
The names of the step system of a basic set are polynomials over Q in y divided by a power of 1 + (a sum of squares), so they are regular. The numbers of the layout are polynomials of degree 1 in the names; a chord cap is a quotient in three columns x1 < x3 < x2 with the denominator (x3 - x1)(x2 - x3); a square cap is a polynomial in two names. The column number t has the same name for all y (`Names.col_tau`), so it is an integer or one of the regular numbers. A side has polynomials in two columns.

Notes on the statements. No hypothesis, no cited theorem.

=== STATEMENTS
* sys_coreR, gv_R, family_hostR : The columns and the cap coefficients of the host family are in each class of functions that is closed under +, *, 1/f, has the rational constants and has the names of the polynomial system (`sys_coreR`); so they are regular functions of the point of S (`family_hostR`).
* alg_fp : The regular functions are a class
* col_R : The columns are in the class
* EE_R : The caps of the core with the filler caps
-/

/-! # Facet family every type: regcore

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (gvec gv VV EE Inc1 PG sv)

open PT4.Fp (WCore Reg graph)

namespace PT4.Fm

open PT4.Topo (Alg EP fv_P ext_P Dat_P)

section

open PT4.Gf PT4.Cls

/-- the step system A as a pattern; the names of the core -/
theorem sys_coreR {A : PT4.Ari.Sys} (h : A.Ok) (N : ℕ) : ∃ (Λ ι : Type) (_ : Fintype Λ) (_ : Finite ι) (N1 M1 : ℕ) (pl : Λ → ℕ) (ξ : A.Sol → Λ → ℝ) (C : A.Sol → ι → Ell) (P : Fin A.n → Λ), N ≤ N1 ∧
    Core N1 M1 pl ξ C ∧ (∀ v j, ξ v (P j) = pl (P j) + v.1 j) ∧ (∀ v (L : Subfield ℝ), (∀ a, ξ v a ∈ L) ↔ ∀ j, v.1 j ∈ L) ∧
    ∀ {Z : Type} {P : (Z → ℝ) → Prop}, Alg P → ∀ v : Z → A.Sol, (∀ j, P fun z => (v z).1 j) → (∀ a, P fun z => ξ (v z) a) ∧ ∀ i, EP P fun z => C (v z) i := by
  have O := lay_ok (big A) N (big_ok h)
  have hv := fun v : A.Sol => (ext_sl h v.2).1
  have hn := fun v : A.Sol => (ext_sl h v.2).2
  have K : Core (lay (big A) N).N1 (lay (big A) N).M1 (fun a : {p // p ∈ (lay (big A) N).S} => (a : ℕ)) (dxi (lay (big A) N) fun v : A.Sol => fv (big A) (ext A v.1)) _ :=
    dat_core O (fun p hp => by obtain ⟨j, rfl⟩ := mem_pl (big A) N hp; exact (pl_od (big A) N j).1) (fun v => lay_val (big A) N (big_ok h) (hv v) (hn v)) (fun v v' q => by
      apply Subtype.ext; funext i
      have := q _ (pl_mem (big A) N (.inl (.inl i, false)))
      simp only [fv_pl] at this; exact this) (fun B PB => by
      obtain ⟨x, sx, k⟩ := lay_solve (big A) N (big_ok h) PB
      obtain ⟨v, h1, h2⟩ := sl_ext sx
      exact ⟨⟨v, h1⟩, by rw [h2]; exact k⟩)
  refine ⟨_, _, inferInstance, inferInstance, _, _, _, _, _, fun j => ⟨pl (.inl (.inl j, false) : Jc (PT4.Gf.In A) (Kn A) (Fin A.sq.length)), pl_mem (big A) N _⟩, by show N ≤ N + _ + 100; omega, K, fun v j => ?_, fun v L => ?_, fun {Z P} hP v h => ?_⟩
  · show _ + fv (big A) (ext A v.1) _ = _
    rw [fv_pl]; rfl
  · rw [← ext_in, ← lay_field (big A) N, ← XF_dxi (D := lay (big A) N) (fr := fun v : A.Sol => fv (big A) (ext A v.1)) v]
    exact ⟨fun q x hx => by obtain ⟨a, rfl⟩ := mem_XF.1 hx; exact q a, fun q a => q _ (mem_XF.2 ⟨a, rfl⟩)⟩
  · have hfr := fv_P hP (big A) (v := fun z => ext A (v z).1) (ext_P hP h)
    exact ⟨fun a => hP.add (hP.nat _) (hfr _), Dat_P hP O (fun z => fv_fr (big A) (hv (v z)).bd) hfr⟩

end

/-- the regular functions are a class -/
theorem alg_fp {s : Type} (E H : Finset (MvPolynomial s ℚ)) : Alg fun f : Basic E H → ℝ => Reg E H f :=
  ⟨Reg.const, fun h h' => h.add h', fun h h' => h.mul h', fun h0 h => PT4.Fa.Reg.inv h h0⟩

/-- the columns are in the class -/
theorem col_R {Λ Y Z : Type} [Fintype Λ] {N1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} (h : Names N1 pl ξ) (v : Z → Y) {P : (Z → ℝ) → Prop} (hP : Alg P) (hx : ∀ a, P fun z => ξ (v z) a) {t : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) :
    P fun z => col N1 (XF (ξ (v z))) t := by
  rcases isEmpty_or_nonempty Z with _ | ⟨⟨z0⟩⟩
  · have := hP.zero
    convert this using 1
  obtain ⟨τ, i1, e1⟩ := h.col_name (v z0) ht
  have e : (fun z => col N1 (XF (ξ (v z))) t) = fun z => cv (ξ (v z)) τ := funext fun z => by
    obtain ⟨τ', -, e2, e3⟩ := h.col_tau (v z0) (v z) ht
    rw [e3]
    have q : cv (ξ (v z0)) τ = cv (ξ (v z0)) τ' := e1.symm.trans e2
    by_contra k
    rcases lt_or_gt_of_ne k with k | k
    · exact (h.ordt (v z) (v z0) _ _ k).ne q.symm
    · exact (h.ordt (v z) (v z0) _ _ k).ne q
  rw [e]
  rcases τ with m | a
  · exact hP.nat m
  · exact hx a

section

open PT4.Cls PT4.Topo

variable {Y ι : Type} {N1 M1 c : ℕ} {X : Y → Finset ℝ} {C : Y → ι → Ell}

/-- the caps of the core with the filler caps -/
theorem EE_R (hG : ∀ y, PT4.Arith.Good N1 (X y)) (hC1 : ∀ y, (X y).card = c) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i j, P fun y => (C y i).vec j) :
    ∀ κ j, P fun y => (EE N1 M1 c (X y) (C y) κ).vec j := by
  have lt : ∀ y a b, a < b → b < N1 + c + 100 + 1 → col N1 (X y) a < col N1 (X y) b := fun y a b hab hb =>
    col_mono (hG y) hab (by simp only [nn, hC1 y]; exact hb)
  have ct : ∀ r : ℝ, r ∈ (algebraMap ℚ ℝ).fieldRange → P fun _ => r := fun r hr => hP.const hr
  rintro (i | ⟨d, hd⟩) jj
  · exact hC i jj
  · refine EP.vec hP ?_ jj
    show EP P fun y => cap0 N1 M1 (X y) d
    rcases d with ⟨z, s⟩ | j | j | ⟨t, s⟩ | i | i | _ | _ | _
    case cdom =>
      obtain ⟨h1, h2⟩ : 1 ≤ t ∧ t ≤ N1 + c + 99 := hd
      have p0 := hc (t - 1) (by omega)
      have p1 := hc t (by omega)
      have p2 := hc (t + 1) (by omega)
      have k : ∀ y, (col N1 (X y) t - col N1 (X y) (t - 1)) * (col N1 (X y) (t + 1) - col N1 (X y) t) ≠ 0 := fun y =>
        (mul_pos (sub_pos.2 (lt y _ _ (by omega) (by omega))) (sub_pos.2 (lt y _ _ (by omega) (by omega)))).ne'
      have pk := hP.mul (hP.sub p1 p0) (hP.sub p2 p1)
      have four : P fun _ => (4 : ℝ) := by simpa using hP.nat 4
      have two : P fun _ => (2 : ℝ) := by simpa using hP.nat 2
      simp only [cap0, hC1]
      refine ⟨hP.div hP.one pk k, ct _ ?_, hP.add (hP.div (hP.pow (hP.sub p2 p0) 2) (hP.mul four pk) fun y => mul_ne_zero (by norm_num) (k y)) (ct _ ?_), hP.div (hP.add p0 p2) two fun _ => by norm_num, ct _ ?_⟩ <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem
    all_goals
      constructor <;> refine ct _ ?_ <;> (try dsimp only [cap0, eD, eD', eX, eX']) <;>
      repeat' first | apply natCast_mem | apply ofNat_mem | apply one_mem | apply div_mem | apply add_mem

/-- the vectors of the core are in the class -/
theorem gv_R (hG : ∀ y, PT4.Arith.Good N1 (X y)) (hC1 : ∀ y, (X y).card = c) {P : (Y → ℝ) → Prop} (hP : Alg P) (hc : ∀ t, t < N1 + c + 100 + 1 → P fun y => col N1 (X y) t) (hC : ∀ i j, P fun y => (C y i).vec j) (v : VV ι N1 M1 c) (j : Fin 5) :
    P fun y => gv N1 M1 c (X y) (C y) v j := by
  have sd : ∀ (n : ℕ) (f : Y → ℕ → ℝ), (∀ t, t < n → P fun y => f y t) → ∀ t, t < n → ∀ k : Fin 3, P fun y => side n (f y) t k := by
    intro n f hf t ht k
    unfold side
    by_cases q : t + 1 < n
    · simp only [q, ite_true]
      fin_cases k
      · exact hP.mul (hf _ ht) (hf _ q)
      · exact hP.neg (hP.add (hf _ ht) (hf _ q))
      · exact hP.one
    · simp only [q, ite_false]
      fin_cases k
      · exact hP.neg (hP.mul (hf _ ht) (hf 0 (by omega)))
      · exact hP.add (hf _ ht) (hf 0 (by omega))
      · exact hP.neg hP.one
  rcases v with t | r | κ
  · have s := sd _ (fun y => col N1 (X y)) hc t.val (ZMod.val_lt t)
    fin_cases j
    exacts [s 0, s 1, s 2, hP.zero, hP.zero]
  · have s := sd (mm M1) (fun _ k => (k : ℝ)) (fun t _ => hP.nat t) r.val (ZMod.val_lt r)
    fin_cases j
    exacts [s 0, hP.zero, hP.zero, s 1, s 2]
  · exact EE_R hG hC1 hP hc hC κ j

end

section

open PT4.Fv (E5 Pol)

open PT4Fin (Eh)

open PT4.Pa PT4.Fk PT4.Fb PT4.Pb

/-- `family_hostF` and: the columns and the caps of the core are regular over Q in y -/
theorem family_hostR {s : Type} [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (hne : (Basic E H).Nonempty) {n mb : ℕ} {β O J : Type} [Finite β] [Finite O] [Finite J] (a b : ℚ) (x : Basic E H → Fin n → ℝ) (hr : ∀ j, Reg E H fun y => x y j) (hm : ∀ y, StrictMono (x y))
    (hab : ∀ y j, a < x y j ∧ x y j < b) (z0 : ℝ) (hz0 : IsRat z0) {D : Basic E H → β → Ell} {W : Basic E H → O → Ell} {P Q : Basic E H → J → ℝ × ℝ} {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}
    (hW : Win (n + 2) mb (fun y => bx a b (x y)) (fun r => z0 + r) D W P Q zD zO zA) (N : ℕ) :
    ∃ (S' : Type) (g : S' → Basic E H) (Λ ι : Type) (_ : Fintype Λ) (_ : Finite ι) (N1 M1 t0 r0 : ℕ) (pl : Λ → ℕ) (ξ : S' → Λ → ℝ) (C : S' → ι → Ell) (α d δ : ℝ), Function.Bijective g ∧ 0 < α ∧ (IsRat α ∧ IsRat d ∧ IsRat δ) ∧ (∀ v (L : Subfield ℝ), (∀ a, ξ v a ∈ L) ↔ ∀ i, (g v).1 i ∈ L) ∧
      (∀ h : Basic E H → S', (∀ y, g (h y) = y) → (∀ a, Reg E H fun y => ξ (h y) a) ∧ ∀ i j, Reg E H fun y => (C (h y) i).vec j) ∧ N ≤ N1 ∧ (∀ r : ℕ, z0 + r + δ = ((r0 + r : ℕ) : ℝ)) ∧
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
  obtain ⟨Λ, ι, fΛ, fι, N1, M1, pl, ξ, C, p, hN, K, hP, hF2, hR⟩ := sys_coreR ok N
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
  exact ⟨A.Sol, g, _, _, inferInstance, inferInstance, _, _, t0, M + 1, _, _, _, α, d, δ, ⟨fun v v' k => by rw [← hg v, ← hg v', k], fun y => ⟨Φ (Γ y), gg y⟩⟩, α0, rat3, fld, fun h hh => ⟨fun a => by rw [regx h hh]; exact regX a, fun i j => by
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
    · exact i.elim⟩, by omega, fun r => congrFun eg r, h⟩

end

end PT4.Fm

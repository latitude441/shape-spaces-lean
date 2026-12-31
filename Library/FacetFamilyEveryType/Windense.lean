/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Host
public import Library.FacetFamilyEveryType.Frameex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

`PT4.Fm.WinDenseF` AND `PT4.Fa.FamHost`. In the window frame the stars that are good for FAMILIES are dense in the thin family P + c(P) tau, with a full neighbourhood at the points of an open dense set. With `frameRedF`, `inWinOpenR`, `frameExR`: THE HOST LEMMA FOR FAMILIES, `famHost : PT4.Fa.FamHost`, with no hypothesis.
(`starVertF`) The vertices of a star are +- vectors of 5x5 determinants in the forms, so they are polynomials over Q in the forms; for a regular family they are regular. As: near P1 = P1' + c(P1') tau the lattice of the window vectors x(P, G) is constant, G rational and fixed; let e be the size of this neighbourhood. For ANY basic set S, any N and any regular family P : S -> box(P1, e) all members y have one lattice, the numbers nor(w) and geo(P, G) are regular (their denominators, the last coordinate of a vertex and P e 0, are > 0 in the box), so `host_servedF` serves the family. e was chosen before S, N and the family. `li_const` gives such points P1' arbitrarily near P0, with a full neighbourhood of them.

Notes on the statements. No hypothesis, no cited theorem, no table.

=== STATEMENTS
* starVertF : All stars near a given star have vertices with one table that are regular functions along a regular family (`starVertF`). In the window frame the stars that are good for families are dense in the thin family. So `FamHost` holds (`famHost`).
* star_dataF : The vertices, table and stars near P0, from `starVert`
-/

/-! # Facet family every type: windense

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

open PT4.Fp (Reg)

namespace PT4.Fm

open PT4.Fv (E5)

open PT4.Pa PT4.Pc

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fa (RR reg_rq Reg.one Reg.zero)

open PT4.Pb hiding Pn4

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)}

theorem det_reg {n : Type} [Fintype n] [DecidableEq n] {A : Basic E H → Matrix n n ℝ} (h : ∀ i j, Reg E H fun y => A y i j) : Reg E H fun y => (A y).det := by
  let A' : Matrix n n (RR E H) := fun i j => ⟨fun y => A y i j, h i j⟩
  let ψ : Basic E H → RR E H →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp (RR E H).subtype
  have e : ∀ y, (ψ y).mapMatrix A' = A y := fun y => rfl
  have : (fun y => (A y).det) = (A'.det : Basic E H → ℝ) := by
    funext y; rw [← e, ← RingHom.map_det]; rfl
  rw [this]; exact A'.det.2

theorem cr_reg {h a b c : Basic E H → E5} (hh : ∀ i, Reg E H fun y => h y i) (ha : ∀ i, Reg E H fun y => a y i) (hb : ∀ i, Reg E H fun y => b y i) (hc : ∀ i, Reg E H fun y => c y i) (i : Fin 5) :
    Reg E H fun y => cr (h y) (a y) (b y) (c y) i := by
  simp only [cr_apply]
  refine det_reg fun k l => ?_
  fin_cases k
  · exact hh l
  · exact ha l
  · exact hb l
  · exact hc l
  · show Reg E H fun _ => (Pi.single i 1 : E5) l
    by_cases k : l = i
    · subst k; simp only [Pi.single_eq_same]; exact Reg.one
    · simp only [Pi.single_eq_of_ne k]; exact Reg.zero

theorem reg_nor {x : Basic E H → E5} (h : ∀ a, Reg E H fun y => x y a) (h4 : ∀ y, x y 4 ≠ 0) (i : Fin 4) : Reg E H fun y => nor (x y) i := by
  fin_cases i
  · exact (h 1).div (h 4) h4
  · exact ((h 2).div (h 4) h4).sub Reg.one
  · exact (h 3).div (h 4) h4
  · exact Reg.zero

theorem reg_geo {r : Basic E H → E5} {G : Fin 3 → ℝ} (h : ∀ a, Reg E H fun y => r y a) (hG : ∀ a, IsRat (G a)) (h0 : ∀ y, r y 0 ≠ 0) (i : Fin 4) : Reg E H fun y => geo (r y) G i := by
  have g := fun a => reg_rat (E := E) (H := H) (hG a)
  fin_cases i
  · exact g 0
  · exact g 1
  · exact g 2
  · have n19 : Reg E H fun _ => (-19 : ℝ) := reg_rat ⟨-19, by norm_num⟩
    exact ((((((h 0).mul (n19.sub (g 1))).add ((h 1).mul (g 0))).add ((h 2).mul (Reg.one.add (g 1)))).add ((h 3).mul (g 2))).add (h 4)).neg.div (h 0) h0

end

set_option maxHeartbeats 800000 in
/-- `PT4.Pb.starVert` with vertices that are regular over Q for a regular family of stars (h rational) -/
theorem starVertF (I : Type) [Fintype I] (h : E5) (p0 : I → E5) (S : Star h p0) :
    ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (w : (I → E5) → V → E5),
      (∀ (p : I → E5) (d : I → ℝ) f, w (fun e => p e + d e • h) f = w p f) ∧ (∀ f, Continuous fun p => w p f) ∧
      (∀ (σ : Type) (E H : Finset (MvPolynomial σ ℚ)) (p : Basic E H → I → E5), (∀ a, IsRat (h a)) → (∀ e a, Reg E H fun y => p y e a) → ∀ f a, Reg E H fun y => w (p y) f a) ∧
      (∀ f f', (∀ e, inc f e → inc f' e) → f = f') ∧ (∀ f, ∃ e e', e ≠ e' ∧ inc f e ∧ inc f e') ∧ (∀ e, ∃ f, inc f e) ∧
      ∀ᶠ p in 𝓝 p0, Star h p ∧ (∀ f, w p f ≠ 0 ∧ h ⬝ᵥ w p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ w p f ∧ (p e ⬝ᵥ w p f = 0 ↔ inc f e)) ∧
        ∀ y, h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • w p f := by
  classical
  let V := {A : Set I // ∃ y, Extr (xl h p0) y ∧ A = {e | p0 e ⬝ᵥ y = 0}}
  let _ : Fintype V := Fintype.ofFinite V
  have key : ∀ f : V, ∃ (a b c : I) (s : ℝ), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ e, e ∈ f.1 ↔ e = a ∨ e = b ∨ e = c) ∧ IsRat s ∧
      s • cr h (p0 a) (p0 b) (p0 c) ≠ 0 ∧ ∀ e, 0 ≤ p0 e ⬝ᵥ (s • cr h (p0 a) (p0 b) (p0 c)) ∧ (p0 e ⬝ᵥ (s • cr h (p0 a) (p0 b) (p0 c)) = 0 ↔ e ∈ f.1) := by
    rintro ⟨_, y, E, rfl⟩
    obtain ⟨a, b, c, ab, ac, bc, hz⟩ := three S E
    obtain ⟨yh, yp⟩ := xl_nn.1 E.2.1
    have ya := (hz a).2 (Or.inl rfl)
    have yb := (hz b).2 (Or.inr (Or.inl rfl))
    have yc := (hz c).2 (Or.inr (Or.inr rfl))
    have li : ∀ r s t u : ℝ, r • h + s • p0 a + t • p0 b + u • p0 c = 0 → r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
      intro r s t u e
      let g : I → ℝ := fun e => if e = a then s else if e = b then t else if e = c then u else 0
      have ga : g a = s := ite_eq_left rfl
      have gb : g b = t := by simp [g, ab.symm]
      have gc : g c = u := by simp [g, ac.symm, bc.symm]
      have g0 : ∀ e, ¬ (e = a ∨ e = b ∨ e = c) → g e = 0 := fun e he => by
        push Not at he; simp [g, he.1, he.2.1, he.2.2]
      obtain ⟨r0, hg⟩ := S.ind y E.1 yh yp r g (fun e he => g0 e fun q => he ((hz e).2 q)) (by
        rw [sum3 ab ac bc g p0 g0, ga, gb, gc, ← add_assoc, ← add_assoc]; exact e)
      exact ⟨r0, ga ▸ hg a, gb ▸ hg b, gc ▸ hg c⟩
    have d0 := det_ne li E.1 yh ya yb yc
    rw [← cr_dot] at d0
    have n : cr h (p0 a) (p0 b) (p0 c) ≠ 0 := fun k => d0 (by rw [k, zero_dotProduct])
    obtain ⟨k, hk⟩ := cr_line n yh ya yb yc
    have k0 : k ≠ 0 := by rintro rfl; exact E.1 (by rw [hk, zero_smul])
    -- the sign
    obtain ⟨s, sa, t, t0, ht⟩ : ∃ s : ℝ, IsRat s ∧ ∃ t : ℝ, 0 < t ∧ s • cr h (p0 a) (p0 b) (p0 c) = t • y := by
      rcases lt_or_gt_of_ne k0 with q | q
      · exact ⟨-1, ⟨-1, by norm_num⟩, -k⁻¹, neg_pos.2 (inv_lt_zero.2 q), by rw [hk, smul_smul, neg_mul, inv_mul_cancel₀ k0]⟩
      · exact ⟨1, ⟨1, by norm_num⟩, k⁻¹, inv_pos.2 q, by rw [hk, smul_smul, inv_mul_cancel₀ k0]⟩
    refine ⟨a, b, c, s, ab, ac, bc, hz, sa, ?_, fun e => ?_⟩
    · rw [ht]; exact smul_ne_zero t0.ne' E.1
    · rw [ht, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right t0.ne']
      exact ⟨mul_nonneg t0.le (yp e), Iff.rfl⟩
  choose a b c s ab ac bc hi sa wn wt using key
  let w : (I → E5) → V → E5 := fun p f => s f • cr h (p (a f)) (p (b f)) (p (c f))
  have wc : ∀ f, Continuous fun p => w p f := fun f => (cr_cont h (continuous_apply (a f)) (continuous_apply (b f)) (continuous_apply (c f))).const_smul (s f)
  have wh : ∀ p f, h ⬝ᵥ w p f = 0 := fun p f => by
    show h ⬝ᵥ (s f • _) = 0
    rw [dotProduct_smul, cr_h, smul_zero]
  have wz : ∀ p f e, e ∈ f.1 → p e ⬝ᵥ w p f = 0 := fun p f e he => by
    show p e ⬝ᵥ (s f • _) = 0
    rw [dotProduct_smul]
    rcases (hi f e).1 he with rfl | rfl | rfl
    · rw [cr_a, smul_zero]
    · rw [cr_b, smul_zero]
    · rw [cr_c, smul_zero]
  have gen0 := gen_of S.pt (w p0) fun y E => by
    obtain ⟨k, k0, hk⟩ := ext_w S.pt E (wn ⟨_, y, E, rfl⟩) (wh p0 _) (fun e => (wt ⟨_, y, E, rfl⟩ e).1) fun e he => (wt ⟨_, y, E, rfl⟩ e).2.2 he
    exact ⟨⟨_, y, E, rfl⟩, k, k0, hk⟩
  have some_f : ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p0 e ⬝ᵥ y) → ∃ f : V, ∀ e, p0 e ⬝ᵥ y = 0 → e ∈ f.1 := fun y y0 yh yp => by
    obtain ⟨k, k0, hk⟩ := gen0 y yh yp
    obtain ⟨f, hf⟩ := gen_use (hk ▸ y0)
    exact ⟨f, fun e he => (wt f e).2.1 (gen_zero k0 (fun f => (wt f e).1) (hk ▸ he) hf)⟩
  obtain ⟨f0, -⟩ : ∃ f : V, True := by
    obtain ⟨y, y0, yh, yp⟩ := star_ne S
    obtain ⟨f, -⟩ := some_f y y0 yh yp
    exact ⟨f, trivial⟩
  have sep : ∀ e e', e' ≠ e → ∃ f : V, e ∈ f.1 ∧ e' ∉ f.1 := fun e e' he => by
    obtain ⟨y, yh, ye, yp⟩ := S.fac e
    have yn : ∀ g, 0 ≤ p0 g ⬝ᵥ y := fun g => by
      by_cases q : g = e
      · rw [q, ye]
      · exact (yp g q).le
    obtain ⟨k, k0, hk⟩ := gen0 y yh yn
    have pos := yp e' he
    rw [hk, dotProduct_sum] at pos
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos.ne'
    rw [dotProduct_smul, smul_eq_mul] at hf
    exact ⟨f, (wt f e).2.1 (gen_zero k0 (fun f => (wt f e).1) (hk ▸ ye) (left_ne_zero_of_mul hf)), fun q => right_ne_zero_of_mul hf ((wt f e').2.2 q)⟩
  -- the open conditions
  have N1 : ∀ᶠ p in 𝓝 p0, ∀ f, w p f ≠ 0 := eventually_all.2 fun f => ((wc f).tendsto p0).eventually (isOpen_ne.mem_nhds (wn f))
  have N2 : ∀ᶠ p in 𝓝 p0, ∀ f e, e ∉ f.1 → 0 < p e ⬝ᵥ w p f := eventually_all.2 fun f => eventually_all.2 fun e => by
    by_cases q : e ∈ f.1
    · exact Eventually.of_forall fun _ k => absurd q k
    · have ct : Continuous fun p : I → E5 => p e ⬝ᵥ w p f := (continuous_apply e).dotProduct (wc f)
      exact ((ct.tendsto p0).eventually (lt_mem_nhds (lt_of_le_of_ne (wt f e).1 fun k => q ((wt f e).2.1 k.symm)))).mono fun _ k _ => k
  obtain ⟨u, uh, up⟩ := S.up
  have N3 : ∀ᶠ p in 𝓝 p0, ∀ e, 0 < p e ⬝ᵥ u := eventually_all.2 fun e => by
    have ct : Continuous fun p : I → E5 => p e ⬝ᵥ u := (continuous_apply e).dotProduct continuous_const
    exact (ct.tendsto p0).eventually (lt_mem_nhds (up e))
  have xc : Continuous fun p : I → E5 => xl h p := continuous_pi fun v => by
    rcases v with e | e
    · exact continuous_apply e
    · exact continuous_const
  have N4 := (xc.tendsto p0).eventually (lc (xl h p0) (xl_span S.pt))
  refine ⟨V, inferInstance, fun f e => e ∈ f.1, w, fun p d f => ?_, wc, fun _ E H p ah ap f i => ?_, fun f f' H => ?_, fun f => ⟨a f, b f, ab f, (hi f _).2 (Or.inl rfl), (hi f _).2 (Or.inr (Or.inl rfl))⟩, fun e => ?_, ?_⟩
  · show s f • cr h (p (a f) + d (a f) • h) (p (b f) + d (b f) • h) (p (c f) + d (c f) • h) = _
    rw [cr_shift]
  · have e1 : Reg E H fun y => cr h (p y (a f)) (p y (b f)) (p y (c f)) i := cr_reg (h := fun _ => h) (a := fun y => p y (a f)) (b := fun y => p y (b f)) (c := fun y => p y (c f)) (fun i => reg_rat (ah i)) (ap (a f)) (ap (b f)) (ap (c f)) i
    have e2 := (reg_rat (E := E) (H := H) (sa f)).mul e1
    have e3 : (fun y => w (p y) f i) = fun y => s f * cr h (p y (a f)) (p y (b f)) (p y (c f)) i := funext fun y => by
      show (s f • cr h (p y (a f)) (p y (b f)) (p y (c f))) i = _
      rw [Pi.smul_apply, smul_eq_mul]
    rw [e3]; exact e2
  · refine Subtype.ext (Set.Subset.antisymm H ?_)
    have e1 : ∀ f : V, f.1 = ↑({a f, b f, c f} : Finset I) := fun f => by
      ext e; rw [hi]; simp
    have e2 : ∀ f : V, ({a f, b f, c f} : Finset I).card = 3 := fun f => Finset.card_eq_three.2 ⟨_, _, _, ab f, ac f, bc f, rfl⟩
    have H' : ({a f, b f, c f} : Finset I) ⊆ {a f', b f', c f'} := by
      rw [← Finset.coe_subset, ← e1, ← e1]; exact H
    rw [e1 f, e1 f', Finset.eq_of_subset_of_card_le H' (by rw [e2, e2])]
  · by_cases q : a f0 = e
    · obtain ⟨f, hf, -⟩ := sep e (b f0) fun k => ab f0 (q.trans k.symm)
      exact ⟨f, hf⟩
    · obtain ⟨f, hf, -⟩ := sep e (a f0) q
      exact ⟨f, hf⟩
  filter_upwards [N1, N2, N3, N4] with p n1 n2 n3 n4
  have tab : ∀ f, w p f ≠ 0 ∧ h ⬝ᵥ w p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ w p f ∧ (p e ⬝ᵥ w p f = 0 ↔ e ∈ f.1) := fun f => ⟨n1 f, wh p f, fun e => by
    by_cases q : e ∈ f.1
    · exact ⟨(wz p f e q).ge, fun _ => q, fun _ => wz p f e q⟩
    · exact ⟨(n2 f e q).le, fun k => absurd k (n2 f e q).ne', fun k => absurd k q⟩⟩
  have pt : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → y = 0 := fun y yh yp => by
    have n : cr h (p (a f0)) (p (b f0)) (p (c f0)) ≠ 0 := fun k => n1 f0 (by show s f0 • _ = _; rw [k, smul_zero])
    obtain ⟨k, hk⟩ := cr_line n yh (yp _) (yp _) (yp _)
    have : ∃ e, e ∉ f0.1 := by
      by_contra q; push Not at q
      exact wn f0 (S.pt _ (wh p0 f0) fun e => (wt f0 e).2.2 (q e))
    obtain ⟨e, he⟩ := this
    have h1 := yp e
    have h2 := n2 f0 e he
    have h2 : 0 < p e ⬝ᵥ (s f0 • cr h (p (a f0)) (p (b f0)) (p (c f0))) := h2
    rw [dotProduct_smul, smul_eq_mul] at h2
    rw [hk, dotProduct_smul, smul_eq_mul] at h1
    rw [hk, (mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul h2.ne'), zero_smul]
  have gen := gen_of pt (w p) fun y E => by
    have hyp : ∀ z0, Extr (xl h p0) z0 → ∃ z : E5, z ≠ 0 ∧ ∀ u, z0 ⬝ᵥ xl h p0 u = 0 → z ⬝ᵥ xl h p u = 0 := fun z0 E0 => by
      refine ⟨w p ⟨_, z0, E0, rfl⟩, n1 _, fun v hv => ?_⟩
      rcases v with e | e | e
      · show w p _ ⬝ᵥ p e = 0
        rw [dotProduct_comm]; exact wz p _ e (show p0 e ⬝ᵥ z0 = 0 by rw [dotProduct_comm]; exact hv)
      · show w p _ ⬝ᵥ (-h) = 0
        rw [dotProduct_neg, dotProduct_comm, wh, neg_zero]
      · show w p _ ⬝ᵥ h = 0
        rw [dotProduct_comm, wh]
    obtain ⟨y', hy'⟩ := (n4 hyp).2 y E.2.1
    obtain ⟨yh', yp'⟩ := xl_nn.1 fun u => (hy' u).1
    have y0' : y' ≠ 0 := by
      rintro rfl
      exact E.1 (xl_span pt y fun u => (hy' u).2.1 (zero_dotProduct _))
    obtain ⟨f, hf⟩ := some_f y' y0' yh' yp'
    refine ⟨f, ext_w pt E (n1 f) (wh p f) (fun e => ((tab f).2.2 e).1) fun e he => wz p f e (hf e ?_)⟩
    rw [dotProduct_comm]
    exact (hy' (.inl e)).2.2 (by show y ⬝ᵥ p e = 0; rw [dotProduct_comm]; exact he)
  exact ⟨star_near (fun f e => e ∈ f.1) (w p) a b c s ab ac bc hi (fun _ => rfl) pt tab gen sep ⟨u, uh, n3⟩, tab, gen⟩

/-- the vertices, table and stars near P0, from `starVert` -/
theorem star_dataF {I : Type} [Fintype I] {P0 : I → E5} (S : Star (-tauv) P0) : ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (w : (I → E5) → V → E5),
    (∀ (p : I → E5) (d : I → ℝ), w (fun e => p e + d e • tauv) = w p) ∧ Continuous w ∧ (∀ (σ : Type) (E H : Finset (MvPolynomial σ ℚ)) (p : Basic E H → I → E5), (∀ e a, Reg E H fun y => p y e a) → ∀ f a, Reg E H fun y => w (p y) f a) ∧
    ∀ᶠ P in 𝓝 P0, Star (-tauv) P ∧ Verts P (w P) inc := by
  obtain ⟨V, iV, inc, w, a1, a2, a3, a4, a5, a6, a7⟩ := starVertF I (-tauv) P0 S
  refine ⟨V, iV, inc, w, fun p d => ?_, continuous_pi a2, fun σ E H p hp => a3 σ E H p (fun a => ?_) hp, a7.mono fun P h => ⟨h.1, ?_⟩⟩
  · funext f
    rw [← a1 p (fun e => -d e) f]
    simp only [neg_smul, smul_neg, neg_neg]
  · obtain ⟨r, hr⟩ := rat_tau a; exact ⟨-r, by rw [Pi.neg_apply, hr]; push_cast; rfl⟩
  · have t : ∀ y : E5, -tauv ⬝ᵥ y = 0 ↔ tauv ⬝ᵥ y = 0 := fun y => by rw [neg_dotProduct, neg_eq_zero]
    exact ⟨fun f => (h.2.1 f).1, fun f => (t _).1 (h.2.1 f).2.1, fun e f => (h.2.1 f).2.2 e, fun y hy => h.2.2 y ((t _).2 hy), a4, a5, a6⟩

section

variable {I V : Type} [Fintype I] [Fintype V] {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} {y : V → E5} {P : I → E5} {G : I → Fin 3 → ℝ} {inc : V → I → Prop}

theorem OC.g3 (h : OC K u z q y P G) (e : I) : 0 < geo (P e) (G e) 3 := by
  rw [geo_3]; exact div_pos (neg_pos.2 (h.s1 e)) (h.pos e)

theorem OC.gn (h : OC K u z q y P G) (e e' : I) (k : e' ≠ e) : 0 < P e ⬝ᵥ Wv4 (geo (P e') (G e')) := by
  rw [geo_hat]; exact add_pos (h.s2 e e' k) (mul_pos (h.pos e) (h.g3 e'))

theorem OC.wW (h : OC K u z q y P G) (A : Verts P y inc) (f : V) : Wv4 (nor (y f)) = (y f 4)⁻¹ • y f := nor_W (h.y4 f).ne' (A.tau f)

theorem OC.tab (h : OC K u z q y P G) (A : Verts P y inc) (e : I) (f : V) : 0 ≤ P e ⬝ᵥ Wv4 (nor (y f)) ∧ (P e ⬝ᵥ Wv4 (nor (y f)) = 0 ↔ inc f e) := by
  have i := inv_pos.2 (h.y4 f)
  rw [h.wW A, dotProduct_smul, smul_eq_mul]
  exact ⟨mul_nonneg i.le (A.tab e f).1, by rw [mul_eq_zero, or_iff_right i.ne']; exact (A.tab e f).2⟩

theorem OC.gen (h : OC K u z q y P G) (A : Verts P y inc) (v : E5) (h1 : tauv ⬝ᵥ v = 0) (h2 : ∀ e, 0 ≤ P e ⬝ᵥ v) : ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ v = ∑ f, c f • Wv4 (nor (y f)) := by
  obtain ⟨c, c0, hc⟩ := A.gen v h1 h2
  refine ⟨fun f => c f * y f 4, fun f => mul_nonneg (c0 f) (h.y4 f).le, hc.trans (Finset.sum_congr rfl fun f _ => ?_)⟩
  rw [h.wW A, smul_smul, mul_assoc, mul_inv_cancel₀ (h.y4 f).ne', mul_one]

theorem apart [NeZero (7 * m + 2)] (Pn : Pn4 K γ u z q) (h : OC K u z q y P G) (A : Verts P y inc) (n : E5) (n0 : n ≠ 0) (hn : ∀ v, 0 ≤ n ⬝ᵥ x4 K u z q (cfg (fun f => nor (y f)) P G) v)
    (e e' : I) (h1 : n ⬝ᵥ Wv4 (geo (P e) (G e)) = 0) (h2 : n ⬝ᵥ Wv4 (geo (P e') (G e')) = 0) : e = e' := by
  by_contra k
  obtain ⟨t, p, r, t0, -, -, ev⟩ := x4_ne Pn h.good n0 hn
  have nn : 0 < n 0 := by
    have := ev (Pi.single 0 1)
    rw [dotProduct_single, mul_one] at this
    rw [this]; simpa [PT4.Red.T] using t0
  have a := h.s1 e; have d := h.s1 e'; have b := h.s2 e e' (Ne.symm k); have c := h.s2 e' e k; have ad := h.s3 e e' (Ne.symm k)
  set s := -(P e ⬝ᵥ Wv4 (hat (G e))) / (P e ⬝ᵥ Wv4 (hat (G e'))) with hs
  have s0 : 0 < s := div_pos (neg_pos.2 a) b
  have sb : s * (P e ⬝ᵥ Wv4 (hat (G e'))) = -(P e ⬝ᵥ Wv4 (hat (G e))) := div_mul_cancel₀ _ b.ne'
  obtain ⟨l, l0, hl⟩ := h.gen A (Wv4 (hat (G e)) + s • Wv4 (hat (G e'))) (by rw [dotProduct_add, dotProduct_smul, tau_hat, tau_hat]; simp) fun e'' => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases k1 : e'' = e
    · subst k1; rw [sb]; simp
    by_cases k2 : e'' = e'
    · subst k2
      have : 0 < (P e ⬝ᵥ Wv4 (hat (G e''))) * (P e'' ⬝ᵥ Wv4 (hat (G e)) + s * (P e'' ⬝ᵥ Wv4 (hat (G e'')))) := by
        have : (P e ⬝ᵥ Wv4 (hat (G e''))) * (P e'' ⬝ᵥ Wv4 (hat (G e)) + s * (P e'' ⬝ᵥ Wv4 (hat (G e'')))) = (P e ⬝ᵥ Wv4 (hat (G e''))) * (P e'' ⬝ᵥ Wv4 (hat (G e))) + (s * (P e ⬝ᵥ Wv4 (hat (G e'')))) * (P e'' ⬝ᵥ Wv4 (hat (G e''))) := by ring
        rw [this, sb]; linarith
      exact (pos_of_mul_pos_right this b.le).le
    · exact (add_pos (h.s2 e'' e (Ne.symm k1)) (mul_pos s0 (h.s2 e'' e' (Ne.symm k2)))).le
  have w : 0 ≤ n ⬝ᵥ (Wv4 (hat (G e)) + s • Wv4 (hat (G e'))) := by
    rw [hl, dotProduct_sum]
    exact Finset.sum_nonneg fun f _ => by rw [dotProduct_smul]; exact mul_nonneg (l0 f) (hn (.inr (.inr (.inr (.inl f)))))
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at w
  rw [geo_hat] at h1 h2
  have g1 := mul_pos nn (h.g3 e)
  have g2 := mul_pos s0 (mul_pos nn (h.g3 e'))
  have : s * (n ⬝ᵥ Wv4 (hat (G e'))) = -(s * (n 0 * geo (P e') (G e') 3)) := by rw [← mul_neg]; congr 1; linarith
  linarith

end

end PT4.Fm

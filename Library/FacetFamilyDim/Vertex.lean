/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Star
public import Library.FacetFamilyDim.Base
public import Library.FacetFamilyDim.Forms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`starVertR`: the vertices of the facet h = 0 of a star, regular over Q for a regular family of stars with h rational.
w p f = +- the vector of a determinant with the rows h and p a_1, .., p a_n; so its entries are polynomials in p over Q(h) = Q.

Notes on the statements. `StarVertR` = `StarVert` with the clause (algebraic h, p give algebraic w) replaced by (rational h and a regular family p give a regular family w). No cited theorem.

=== STATEMENTS
* starVertR : For a star (h; p0) with rational h there are finitely many names and one table such that all stars (h; p) with p near p0 have this table, and the vertices are regular over Q for each regular family p (`starVertR`).
-/

/-! # Facet family dim: vertex

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm

open PT4.Dm PT4.Cls

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

/-- PART 2 AS A STATEMENT, in R^(n+2) -/
def StarVertR (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (h : EV (n + 2)) (p0 : I → EV (n + 2)), Star h p0 →
    ∃ (V : Type) (_ : Fintype V) (inc : V → I → Prop) (w : (I → EV (n + 2)) → V → EV (n + 2)),
      (∀ (p : I → EV (n + 2)) (d : I → ℝ) f, w (fun e => p e + d e • h) f = w p f) ∧ (∀ f, Continuous fun p => w p f) ∧
      ((∀ a, IsRat (h a)) → ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (p : Basic E H → I → EV (n + 2)), (∀ e a, Reg E H fun y => p y e a) → ∀ f a, Reg E H fun y => w (p y) f a) ∧
      (∀ f f', (∀ e, inc f e → inc f' e) → f = f') ∧ (∀ f, ∃ a : Fin n → I, Function.Injective a ∧ ∀ e, inc f e ↔ ∃ k, a k = e) ∧ (∀ e, ∃ f, inc f e) ∧
      ∀ᶠ p in 𝓝 p0, Star h p ∧ (∀ f, w p f ≠ 0 ∧ h ⬝ᵥ w p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ w p f ∧ (p e ⬝ᵥ w p f = 0 ↔ inc f e)) ∧
        ∀ y, h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • w p f

theorem _root_.PT4.Fp.Reg.congr' {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f g : Basic E H → ℝ} (h : Reg E H f) (e : ∀ y, f y = g y) : Reg E H g := funext e ▸ h

/-- a determinant vector is regular -/
theorem cr_reg {n : ℕ} {s : Type} [Fintype s] {E H : Finset (MvPolynomial s ℚ)} {h : EV (n + 2)} {P : Basic E H → Fin n → EV (n + 2)} (hh : ∀ i, IsRat (h i)) (hP : ∀ k i, Reg E H fun y => P y k i) (i : Fin (n + 2)) :
    Reg E H fun y => cr h (P y) i := by
  simp only [cr_apply]
  refine Reg.det fun k j => ?_
  revert k
  refine rows ?_ ?_ fun k => ?_
  · show Reg E H fun _ => (Pi.single i 1 : EV (n + 2)) j
    by_cases e : j = i
    · subst e; simp only [Pi.single_eq_same]; exact Reg.one
    · simp only [Pi.single_eq_of_ne e]; exact Reg.zero
  · exact PT4.Fm.reg_rat (hh j)
  · exact hP k j

theorem starVertR {n : ℕ} (n2 : 2 ≤ n) : StarVertR n := by
  classical
  intro I _ h p0 S
  let V := {A : Set I // ∃ y, Extr (xl h p0) y ∧ A = {e | p0 e ⬝ᵥ y = 0}}
  let _ : Fintype V := Fintype.ofFinite V
  have key : ∀ f : V, ∃ (a : Fin n → I) (s : ℝ), Function.Injective a ∧ (∀ e, e ∈ f.1 ↔ ∃ k, a k = e) ∧ (s = 1 ∨ s = -1) ∧
      s • cr h (fun k => p0 (a k)) ≠ 0 ∧ ∀ e, 0 ≤ p0 e ⬝ᵥ (s • cr h (fun k => p0 (a k))) ∧ (p0 e ⬝ᵥ (s • cr h (fun k => p0 (a k))) = 0 ↔ e ∈ f.1) := by
    rintro ⟨_, y, E, rfl⟩
    obtain ⟨a, ai, hz⟩ := exact_n S E
    obtain ⟨yh, yp⟩ := xl_nn.1 E.2.1
    have ya : ∀ k, p0 (a k) ⬝ᵥ y = 0 := fun k => (hz _).2 ⟨k, rfl⟩
    have li : ∀ (r : ℝ) (g : Fin n → ℝ), r • h + ∑ k, g k • p0 (a k) = 0 → r = 0 ∧ ∀ k, g k = 0 := by
      intro r g e
      let G : I → ℝ := Function.extend a g fun _ => 0
      have Ga : ∀ k, G (a k) = g k := fun k => ai.extend_apply g _ k
      have G0 : ∀ e, ¬ (∃ k, a k = e) → G e = 0 := fun e he => Function.extend_apply' g _ e he
      obtain ⟨r0, hg⟩ := S.ind y E.1 yh yp r G (fun e he => G0 e fun q => he ((hz e).2 q)) (by
        rw [sumr ai G p0 G0]; simpa only [Ga] using e)
      exact ⟨r0, fun k => (Ga k).symm.trans (hg _)⟩
    have d0 := det_ne li E.1 yh ya
    rw [← cr_dot] at d0
    have q : cr h (fun k => p0 (a k)) ≠ 0 := fun k => d0 (by rw [k, zero_dotProduct])
    obtain ⟨k, hk⟩ := cr_line q yh ya
    have k0 : k ≠ 0 := by rintro rfl; exact E.1 (by rw [hk, zero_smul])
    -- the sign
    obtain ⟨s, sa, t, t0, ht⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ t : ℝ, 0 < t ∧ s • cr h (fun k => p0 (a k)) = t • y := by
      rcases lt_or_gt_of_ne k0 with q | q
      · exact ⟨-1, Or.inr rfl, -k⁻¹, neg_pos.2 (inv_lt_zero.2 q), by rw [hk, smul_smul, neg_mul, inv_mul_cancel₀ k0]⟩
      · exact ⟨1, Or.inl rfl, k⁻¹, inv_pos.2 q, by rw [hk, smul_smul, inv_mul_cancel₀ k0]⟩
    refine ⟨a, s, ai, hz, sa, ?_, fun e => ?_⟩
    · rw [ht]; exact smul_ne_zero t0.ne' E.1
    · rw [ht, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right t0.ne']
      exact ⟨mul_nonneg t0.le (yp e), Iff.rfl⟩
  choose a s ai hi sa wn wt using key
  let w : (I → EV (n + 2)) → V → EV (n + 2) := fun p f => s f • cr h (fun k => p (a f k))
  have wc : ∀ f, Continuous fun p => w p f := fun f => (cr_cont h fun k => continuous_apply (a f k)).const_smul (s f)
  have wh : ∀ p f, h ⬝ᵥ w p f = 0 := fun p f => by
    show h ⬝ᵥ (s f • _) = 0
    rw [dotProduct_smul, cr_h, smul_zero]
  have wz : ∀ p f e, e ∈ f.1 → p e ⬝ᵥ w p f = 0 := fun p f e he => by
    show p e ⬝ᵥ (s f • _) = 0
    rw [dotProduct_smul]
    obtain ⟨k, rfl⟩ := (hi f e).1 he
    rw [cr_p h (fun k => p (a f k)) k, smul_zero]
  have gen0 := gen_of S.pt (w p0) fun y E => by
    obtain ⟨k, k0, hk⟩ := ext_w S.pt E (wn ⟨_, y, E, rfl⟩) (wh p0 _) (fun e => (wt ⟨_, y, E, rfl⟩ e).1) fun e he => (wt ⟨_, y, E, rfl⟩ e).2.2 he
    exact ⟨⟨_, y, E, rfl⟩, k, k0, hk⟩
  have some_f : ∀ y, y ≠ 0 → h ⬝ᵥ y = 0 → (∀ e, 0 ≤ p0 e ⬝ᵥ y) → ∃ f : V, ∀ e, p0 e ⬝ᵥ y = 0 → e ∈ f.1 := fun y y0 yh yp => by
    obtain ⟨k, k0, hk⟩ := gen0 y yh yp
    obtain ⟨f, hf⟩ := gen_use (hk ▸ y0)
    exact ⟨f, fun e he => (wt f e).2.1 (gen_zero k0 (fun f => (wt f e).1) (hk ▸ he) hf)⟩
  obtain ⟨f0, -⟩ : ∃ f : V, True := by
    obtain ⟨y, y0, yh, yp⟩ := star_ne (by omega) S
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
    · have ct : Continuous fun p : I → EV (n + 2) => p e ⬝ᵥ w p f := (continuous_apply e).dotProduct (wc f)
      exact ((ct.tendsto p0).eventually (lt_mem_nhds (lt_of_le_of_ne (wt f e).1 fun k => q ((wt f e).2.1 k.symm)))).mono fun _ k _ => k
  obtain ⟨u, uh, up⟩ := S.up
  have N3 : ∀ᶠ p in 𝓝 p0, ∀ e, 0 < p e ⬝ᵥ u := eventually_all.2 fun e => by
    have ct : Continuous fun p : I → EV (n + 2) => p e ⬝ᵥ u := (continuous_apply e).dotProduct continuous_const
    exact (ct.tendsto p0).eventually (lt_mem_nhds (up e))
  have xc : Continuous fun p : I → EV (n + 2) => xl h p := continuous_pi fun v => by
    rcases v with e | e
    · exact continuous_apply e
    · exact continuous_const
  have N4 := (xc.tendsto p0).eventually (lc (xl h p0) (xl_span S.pt))
  refine ⟨V, inferInstance, fun f e => e ∈ f.1, w, fun p d f => ?_, wc, fun rh s0 _ E H p rp f i => ?_, fun f f' H => ?_, fun f => ⟨a f, ai f, hi f⟩, fun e => ?_, ?_⟩
  · show s f • cr h (fun k => p (a f k) + d (a f k) • h) = _
    rw [cr_shift h (fun k => p (a f k)) fun k => d (a f k)]
  · have h1 := cr_reg rh (P := fun y k => p y (a f k)) (fun k j => rp _ _) i
    show Reg E H fun y => s f * cr h (fun k => p y (a f k)) i
    rcases sa f with e | e <;> rw [e]
    · simpa using h1
    · exact ((Reg.const (-1)).mul h1).congr' fun y => by push_cast; rfl
  · refine Subtype.ext (Set.Subset.antisymm H ?_)
    have e1 : ∀ f : V, f.1 = ↑(Finset.univ.image (a f)) := fun f => by
      ext e; rw [hi]; simp
    have e2 : ∀ f : V, (Finset.univ.image (a f)).card = n := fun f => by rw [Finset.card_image_of_injective _ (ai f), Finset.card_univ, Fintype.card_fin]
    have H' : Finset.univ.image (a f) ⊆ Finset.univ.image (a f') := by
      rw [← Finset.coe_subset, ← e1, ← e1]; exact H
    rw [e1 f, e1 f', Finset.eq_of_subset_of_card_le H' (by rw [e2, e2])]
  · have i01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    by_cases q : a f0 ⟨0, by omega⟩ = e
    · obtain ⟨f, hf, -⟩ := sep e (a f0 ⟨1, by omega⟩) fun k => i01 (ai f0 (q.trans k.symm))
      exact ⟨f, hf⟩
    · obtain ⟨f, hf, -⟩ := sep e (a f0 ⟨0, by omega⟩) q
      exact ⟨f, hf⟩
  filter_upwards [N1, N2, N3, N4] with p n1 n2 n3 n4
  have tab : ∀ f, w p f ≠ 0 ∧ h ⬝ᵥ w p f = 0 ∧ ∀ e, 0 ≤ p e ⬝ᵥ w p f ∧ (p e ⬝ᵥ w p f = 0 ↔ e ∈ f.1) := fun f => ⟨n1 f, wh p f, fun e => by
    by_cases q : e ∈ f.1
    · exact ⟨(wz p f e q).ge, fun _ => q, fun _ => wz p f e q⟩
    · exact ⟨(n2 f e q).le, fun k => absurd k (n2 f e q).ne', fun k => absurd k q⟩⟩
  have pt : ∀ y, h ⬝ᵥ y = 0 → (∀ e, p e ⬝ᵥ y = 0) → y = 0 := fun y yh yp => by
    have q : cr h (fun k => p (a f0 k)) ≠ 0 := fun k => n1 f0 (by show s f0 • _ = _; rw [k, smul_zero])
    obtain ⟨k, hk⟩ := cr_line q yh fun k => yp _
    have : ∃ e, e ∉ f0.1 := by
      by_contra q; push Not at q
      exact wn f0 (S.pt _ (wh p0 f0) fun e => (wt f0 e).2.2 (q e))
    obtain ⟨e, he⟩ := this
    have h1 := yp e
    have h2 := n2 f0 e he
    have h2 : 0 < p e ⬝ᵥ (s f0 • cr h (fun k => p (a f0 k))) := h2
    rw [dotProduct_smul, smul_eq_mul] at h2
    rw [hk, dotProduct_smul, smul_eq_mul] at h1
    rw [hk, (mul_eq_zero.1 h1).resolve_right (right_ne_zero_of_mul h2.ne'), zero_smul]
  have gen := gen_of pt (w p) fun y E => by
    have hyp : ∀ z0, Extr (xl h p0) z0 → ∃ z : EV (n + 2), z ≠ 0 ∧ ∀ u, z0 ⬝ᵥ xl h p0 u = 0 → z ⬝ᵥ xl h p u = 0 := fun z0 E0 => by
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
  exact ⟨star_near (fun f e => e ∈ f.1) (w p) a s ai hi (fun _ => rfl) pt tab gen sep ⟨u, uh, n3⟩, tab, gen⟩

end PT4.Fdm

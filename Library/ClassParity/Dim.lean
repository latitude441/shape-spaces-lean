/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ClassParity.Alg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

struct_prime. Apply struct to the map from R[X] to the field of fractions of R[X]/I. The classes of the t_s are a transcendence basis, so R[X]/I is algebraic over the polynomials in the t_s, and the hypotheses of struct hold.
impl. Let G(0, eta_0) = 0 with dG/dy > 0 there. For small e the numbers G(u, eta_0 - e) < 0 < G(u, eta_0 + e) keep their signs for small u, and G(u, .) is increasing between eta_0 - e and eta_0 + e. So there is exactly one zero y(u) between them. The set of the zeros over a closed box is compact, and its projection to the box is a continuous bijection, so y is continuous. The map rho(u) = (delta/2)(arctan u_1, arctan u_2) takes the whole plane into the box.
plane_in. Take two different members of the transcendence basis and a zero of I in N at which b, from struct_prime, is not 0; it exists by the condition on N. Move these two parameters and keep the others: the root eta of F_tau is simple, so impl gives a continuous root eta(u), and the points with the coordinates a_j(tau(u), eta(u)) are zeros of I. They are in N for small parameters. The two parameters are values of polynomials at the point, so different u give different points.

=== STATEMENTS
* struct_prime : The statement of struct holds for each prime ideal I of the real polynomials in finitely many variables and each family of polynomials t_s whose classes modulo I are a transcendence basis of the quotient over R; the common real zeros of I take the place of the zeros of the kernel.
* plane_in : Let I be a prime ideal of the real polynomials in finitely many variables, let two different members of a family of polynomials be given whose classes are a transcendence basis of the quotient, and let N be an open set such that each polynomial outside I is not 0 at some common real zero of I in N. Then there is a continuous injective map from R^2 to the set of the common real zeros of I in N.
* impl : A zero (0, eta_0) of a function G(u, y), u in R^2, y in R, with G and its derivative in y continuous on an open set O and with positive derivative at the zero, extends to a continuous function y(u) on R^2 such that (rho(u), y(u)) is in O and is a zero of G, where rho(u) = (delta/2)(arctan u_1, arctan u_2) for some delta > 0.
-/

/-! # Class parity: dim

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Spc

open Set Topology

/-- the real zeros of an ideal -/
def Zer {ν : Type} (I : Ideal (MvPolynomial ν ℝ)) : Set (ν → ℝ) := {x | ∀ p ∈ I, MvPolynomial.eval x p = 0}

/-- `struct` for a prime ideal and a transcendence basis -/
theorem struct_prime {σ ν : Type} [Finite ν] (I : Ideal (MvPolynomial ν ℝ)) [I.IsPrime] (t : σ → MvPolynomial ν ℝ) (ht : IsTranscendenceBasis ℝ fun s => Ideal.Quotient.mk I (t s)) :
    ∃ (b : MvPolynomial σ ℝ) (m : ℕ) (F : (σ → ℝ) → Polynomial ℝ) (a : ν → (σ → ℝ) → Polynomial ℝ) (g : MvPolynomial ν ℝ), b ≠ 0 ∧
      (∀ τ, MvPolynomial.eval τ b ≠ 0 → (F τ).Monic ∧ (F τ).natDegree = m ∧ ∀ η, (F τ).eval η = 0 → (F τ).derivative.eval η ≠ 0) ∧
      (∀ x ∈ Zer I, MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) b ≠ 0 →
        (F fun s => MvPolynomial.eval x (t s)).eval (MvPolynomial.eval x g) = 0 ∧ ∀ j, (a j fun s => MvPolynomial.eval x (t s)).eval (MvPolynomial.eval x g) = x j) ∧
      (∀ τ η, MvPolynomial.eval τ b ≠ 0 → (F τ).eval η = 0 → (fun j => (a j τ).eval η) ∈ Zer I ∧
        (∀ s, MvPolynomial.eval (fun j => (a j τ).eval η) (t s) = τ s) ∧ MvPolynomial.eval (fun j => (a j τ).eval η) g = η) ∧
      ContinuousOn (fun q : (σ → ℝ) × ℝ => (F q.1).eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} ∧
      ContinuousOn (fun q : (σ → ℝ) × ℝ => (F q.1).derivative.eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} ∧
      ∀ j, ContinuousOn (fun q : (σ → ℝ) × ℝ => (a j q.1).eval q.2) {q | MvPolynomial.eval q.1 b ≠ 0} := by
  let B := MvPolynomial ν ℝ ⧸ I
  let L := FractionRing B
  let K := FractionRing (MvPolynomial σ ℝ)
  let tb : σ → B := fun s => Ideal.Quotient.mk I (t s)
  have injB : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  let θ : MvPolynomial σ ℝ →+* L := (algebraMap B L).comp (MvPolynomial.aeval tb : MvPolynomial σ ℝ →ₐ[ℝ] B).toRingHom
  have θi : Function.Injective θ := injB.comp ht.1
  let κ : K →+* L := IsFractionRing.lift θi
  have κe : ∀ p, κ (algebraMap _ K p) = θ p := fun p => IsFractionRing.lift_algebraMap θi p
  letI alg : Algebra K L := κ.toAlgebra
  let φ : MvPolynomial ν ℝ →+* L := (algebraMap B L).comp (Ideal.Quotient.mk I)
  have φ0 : ∀ p, φ p = 0 ↔ p ∈ I := fun p => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => injB (by rw [map_zero]; exact h), fun h => by show algebraMap B L (Ideal.Quotient.mk I p) = 0; rw [h, map_zero]⟩
  have tbe : ∀ p, MvPolynomial.aeval tb p = Ideal.Quotient.mk I (MvPolynomial.aeval t p) := fun p =>
    (MvPolynomial.comp_aeval_apply (f := t) (Ideal.Quotient.mkₐ ℝ I) p).symm
  have hc : ∀ p : MvPolynomial σ ℝ, algebraMap K L (algebraMap _ K p) = φ (MvPolynomial.aeval t p) := fun p => by
    show κ _ = _; rw [κe]; show algebraMap B L (MvPolynomial.aeval tb p) = _; rw [tbe]; rfl
  have hint : ∀ z : B, IsIntegral K (algebraMap B L z) := fun z => by
    have ha := ht.isAlgebraic
    obtain ⟨p, p0, hp⟩ := ha.isAlgebraic z
    let e := ht.1.aevalEquiv
    have he : ∀ w : Algebra.adjoin ℝ (range fun s => Ideal.Quotient.mk I (t s)), algebraMap B L (w : B) = θ (e.symm w) := fun w => by
      have : (e (e.symm w) : B) = MvPolynomial.aeval tb (e.symm w) := ht.1.algebraMap_aevalEquiv _
      rw [e.apply_symm_apply] at this
      show _ = algebraMap B L (MvPolynomial.aeval tb (e.symm w))
      rw [← this]
    refine IsAlgebraic.isIntegral ⟨(p.map e.symm.toAlgHom.toRingHom).map (algebraMap _ K), ?_, ?_⟩
    · rw [Ne, Polynomial.map_eq_zero_iff (IsFractionRing.injective _ K), Polynomial.map_eq_zero_iff e.symm.injective]; exact p0
    · have := congrArg (algebraMap B L) hp
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at this
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map, ← this]
      congr 1
      refine RingHom.ext fun w => ?_
      show κ (algebraMap _ K (e.symm w)) = algebraMap B L (w : B)
      rw [κe, he]
  have hgen : Algebra.adjoin K (range fun j => φ (MvPolynomial.X j)) = ⊤ := by
    let S := Algebra.adjoin K (range fun j => φ (MvPolynomial.X j))
    have inS : ∀ q, φ q ∈ S := fun q => by
      induction q using MvPolynomial.induction_on with
      | C r =>
        have := hc (MvPolynomial.C r)
        rw [MvPolynomial.aeval_C] at this
        have h2 : φ (MvPolynomial.C r) = algebraMap K L (algebraMap _ K (MvPolynomial.C r)) := this.symm
        rw [h2]; exact S.algebraMap_mem _
      | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
      | mul_X p j hp => rw [map_mul]; exact S.mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    rw [eq_top_iff]
    rintro l -
    obtain ⟨m, n, -, rfl⟩ := IsFractionRing.div_surjective B l
    obtain ⟨m, rfl⟩ := Ideal.Quotient.mk_surjective m
    obtain ⟨n', rfl⟩ := Ideal.Quotient.mk_surjective n
    rw [div_eq_mul_inv]
    refine S.mul_mem (inS m) ?_
    exact S.inv_mem_of_algebraic (x := ⟨φ n', inS n'⟩) (hint _).isAlgebraic
  obtain ⟨b, m, F, a, g, h0, h1, h2, h3, h4⟩ := struct (K := K) (L := L) φ t hc (fun j => hint _) hgen
  exact ⟨b, m, F, a, g, h0, h1, fun x hx => h2 x fun p hp => hx p ((φ0 p).1 hp), fun τ η u v => ⟨fun p hp => (h3 τ η u v).1 p ((φ0 p).2 hp), (h3 τ η u v).2⟩, h4⟩

/-- a small closed box is an injective continuous image of the plane -/
noncomputable def rho (δ : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (δ / 2 * Real.arctan u.1, δ / 2 * Real.arctan u.2)

theorem rho_cont (δ : ℝ) : Continuous (rho δ) := by unfold rho; fun_prop

theorem rho_inj {δ : ℝ} (h : 0 < δ) : Function.Injective (rho δ) := fun u v e => by
  have h' : δ / 2 ≠ 0 := (half_pos h).ne'
  exact Prod.ext (Real.arctan_injective (mul_left_cancel₀ h' (congrArg Prod.fst e))) (Real.arctan_injective (mul_left_cancel₀ h' (congrArg Prod.snd e)))

theorem rho_mem {δ : ℝ} (h : 0 < δ) (u : ℝ × ℝ) : rho δ u ∈ Metric.closedBall (0 : ℝ × ℝ) δ := by
  have k : ∀ s : ℝ, |δ / 2 * Real.arctan s| ≤ δ := fun s => by
    have h1 := Real.arctan_lt_pi_div_two s
    have h2 := Real.neg_pi_div_two_lt_arctan s
    have h3 := Real.pi_lt_four
    rw [abs_mul, abs_of_pos (half_pos h)]
    have : |Real.arctan s| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (k _) (k _)

/-- IMPLICIT FUNCTION near a simple zero, with two parameters -/
theorem impl {G G' : (ℝ × ℝ) × ℝ → ℝ} {O : Set ((ℝ × ℝ) × ℝ)} (hO : IsOpen O) (hG : ContinuousOn G O) (hG' : ContinuousOn G' O) (hd : ∀ q ∈ O, HasDerivAt (fun y => G (q.1, y)) (G' q) q.2) {η0 : ℝ}
    (h0 : ((0, 0), η0) ∈ O) (hz : G ((0, 0), η0) = 0) (hp : 0 < G' ((0, 0), η0)) :
    ∃ (y : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ Continuous y ∧ ∀ u, (rho δ u, y u) ∈ O ∧ G (rho δ u, y u) = 0 := by
  have oP : IsOpen (O ∩ G' ⁻¹' Ioi 0) := hG'.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨ε0, e0, hB⟩ := Metric.isOpen_iff.1 oP _ ⟨h0, hp⟩
  have box : ∀ (u : ℝ × ℝ) (y : ℝ), ‖u‖ < ε0 → |y - η0| < ε0 → (u, y) ∈ O ∧ 0 < G' (u, y) := fun u y hu hy => hB (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]; exact hu) (by rw [Real.dist_eq]; exact hy))
  let ε := ε0 / 2
  have e1 : 0 < ε := half_pos e0
  have e2 : ε < ε0 := half_lt_self e0
  have ivl : ∀ y ∈ Icc (η0 - ε) (η0 + ε), |y - η0| < ε0 := fun y hy => lt_of_le_of_lt (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) e2
  have mono : ∀ u : ℝ × ℝ, ‖u‖ < ε0 → StrictMonoOn (fun y => G (u, y)) (Icc (η0 - ε) (η0 + ε)) := fun u hu =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => ((hd _ (box u y hu (ivl y hy)).1).continuousAt).continuousWithinAt) fun y hy => by
      have b := box u y hu (ivl y (interior_subset hy))
      rw [(hd _ b.1).deriv]; exact b.2
  have z0 : ‖((0 : ℝ), (0 : ℝ))‖ < ε0 := by rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, norm_zero]; exact e0
  have m0 : η0 ∈ Icc (η0 - ε) (η0 + ε) := ⟨by linarith, by linarith⟩
  have ml : η0 - ε ∈ Icc (η0 - ε) (η0 + ε) := ⟨le_rfl, by linarith⟩
  have mr : η0 + ε ∈ Icc (η0 - ε) (η0 + ε) := ⟨by linarith, le_rfl⟩
  have sl : G ((0, 0), η0 - ε) < 0 := lt_of_lt_of_eq (mono _ z0 ml m0 (by linarith)) hz
  have sr : 0 < G ((0, 0), η0 + ε) := lt_of_eq_of_lt hz.symm (mono _ z0 m0 mr (by linarith))
  have nl : ∀ᶠ u in 𝓝 ((0 : ℝ), (0 : ℝ)), G (u, η0 - ε) < 0 := by
    have c : ContinuousAt (fun u : ℝ × ℝ => G (u, η0 - ε)) (0, 0) := ContinuousAt.comp (f := fun u : ℝ × ℝ => (u, η0 - ε)) (hG.continuousAt (hO.mem_nhds (box _ _ z0 (ivl _ ml)).1)) (by fun_prop)
    exact c.eventually (gt_mem_nhds sl)
  have nr : ∀ᶠ u in 𝓝 ((0 : ℝ), (0 : ℝ)), 0 < G (u, η0 + ε) := by
    have c : ContinuousAt (fun u : ℝ × ℝ => G (u, η0 + ε)) (0, 0) := ContinuousAt.comp (f := fun u : ℝ × ℝ => (u, η0 + ε)) (hG.continuousAt (hO.mem_nhds (box _ _ z0 (ivl _ mr)).1)) (by fun_prop)
    exact c.eventually (lt_mem_nhds sr)
  obtain ⟨δ0, d0, hδ⟩ := Metric.eventually_nhds_iff.1 (nl.and nr)
  let δ := min δ0 ε0 / 2
  have dm : 0 < min δ0 ε0 := lt_min d0 e0
  have d1 : 0 < δ := half_pos dm
  have dlt : δ < min δ0 ε0 := half_lt_self dm
  have small : ∀ u ∈ Metric.closedBall (0 : ℝ × ℝ) δ, ‖u‖ < ε0 ∧ G (u, η0 - ε) < 0 ∧ 0 < G (u, η0 + ε) := fun u hu => by
    have hu' : ‖u‖ ≤ δ := mem_closedBall_zero_iff.1 hu
    refine ⟨lt_of_le_of_lt hu' (dlt.trans_le (min_le_right _ _)), hδ ?_⟩
    rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
    exact lt_of_le_of_lt hu' (dlt.trans_le (min_le_left _ _))
  let D : Set ((ℝ × ℝ) × ℝ) := Metric.closedBall (0 : ℝ × ℝ) δ ×ˢ Icc (η0 - ε) (η0 + ε)
  have DO : D ⊆ O := fun q hq => (box q.1 q.2 (small _ hq.1).1 (ivl _ hq.2)).1
  have Dc : IsCompact D := (isCompact_closedBall _ _).prod isCompact_Icc
  let C : Set ((ℝ × ℝ) × ℝ) := D ∩ G ⁻¹' {0}
  have Cc : IsCompact C := Dc.of_isClosed_subset ((hG.mono DO).preimage_isClosed_of_isClosed Dc.isClosed isClosed_singleton) inter_subset_left
  have : CompactSpace C := isCompact_iff_compactSpace.1 Cc
  let f : C → Metric.closedBall (0 : ℝ × ℝ) δ := fun q => ⟨q.1.1, q.2.1.1⟩
  have fc : Continuous f := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have fb : Function.Bijective f := by
    constructor
    · rintro ⟨⟨u, y⟩, ⟨h1, h2⟩, h3⟩ ⟨⟨u', y'⟩, ⟨h1', h2'⟩, h3'⟩ h
      have e : u = u' := congrArg Subtype.val h
      subst e
      have := (mono u (small u h1).1).injOn h2 h2' ((show G (u, y) = 0 from h3).trans (show G (u, y') = 0 from h3').symm)
      subst this; rfl
    · rintro ⟨u, hu⟩
      obtain ⟨a, b, c⟩ := small u hu
      have cont : ContinuousOn (fun y => G (u, y)) (Icc (η0 - ε) (η0 + ε)) := fun y hy => ((hd _ (box u y a (ivl y hy)).1).continuousAt).continuousWithinAt
      obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by linarith) cont (show (0 : ℝ) ∈ Icc _ _ from ⟨b.le, c.le⟩)
      exact ⟨⟨(u, y), ⟨hu, hy⟩, e⟩, rfl⟩
  let H : C ≃ₜ Metric.closedBall (0 : ℝ × ℝ) δ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f fb) fc
  let w : ℝ × ℝ → C := fun u => H.symm ⟨rho δ u, rho_mem d1 u⟩
  have wc : Continuous w := H.symm.continuous.comp (Continuous.subtype_mk (rho_cont δ) _)
  have w1 : ∀ u, (w u).1.1 = rho δ u := fun u => congrArg Subtype.val (H.apply_symm_apply ⟨rho δ u, rho_mem d1 u⟩)
  refine ⟨fun u => (w u).1.2, δ, d1, continuous_snd.comp (continuous_subtype_val.comp wc), fun u => ?_⟩
  have e : (rho δ u, (w u).1.2) = (w u).1 := Prod.ext (w1 u).symm rfl
  rw [e]
  exact ⟨DO (w u).2.1, (w u).2.2⟩

/-- DIMENSION ≥ 2 GIVES A PLANE -/
theorem plane_in {σ ν : Type} [Finite ν] (I : Ideal (MvPolynomial ν ℝ)) [I.IsPrime] (t : σ → MvPolynomial ν ℝ) (ht : IsTranscendenceBasis ℝ fun s => Ideal.Quotient.mk I (t s)) {s1 s2 : σ} (hs : s1 ≠ s2)
    {N : Set (ν → ℝ)} (hN : IsOpen N) (dense : ∀ q, q ∉ I → ∃ x ∈ N, x ∈ Zer I ∧ MvPolynomial.eval x q ≠ 0) :
    ∃ γ : ℝ × ℝ → ν → ℝ, Continuous γ ∧ Function.Injective γ ∧ ∀ u, γ u ∈ Zer I ∧ γ u ∈ N := by
  classical
  obtain ⟨b, m, F, a, g, hb, h1, h2, h3, cF, cF', ca⟩ := struct_prime I t ht
  have tx : ∀ (x : ν → ℝ) (p : MvPolynomial σ ℝ), MvPolynomial.eval x (MvPolynomial.aeval t p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) p := fun x p => by
    have : (MvPolynomial.eval x).comp (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom = MvPolynomial.eval fun s => MvPolynomial.eval x (t s) :=
      MvPolynomial.ringHom_ext (fun r => by simp) fun s => by simp
    exact congrArg (fun F : MvPolynomial σ ℝ →+* ℝ => F p) this
  obtain ⟨x0, hx0, hZ, hbx⟩ := dense (MvPolynomial.aeval t b) fun h => hb (ht.1 (by
    rw [map_zero, ← Ideal.Quotient.eq_zero_iff_mem.2 h]
    exact (MvPolynomial.comp_aeval_apply (f := t) (Ideal.Quotient.mkₐ ℝ I) b).symm))
  rw [tx] at hbx
  let τ0 : σ → ℝ := fun s => MvPolynomial.eval x0 (t s)
  obtain ⟨r0, r1⟩ := h2 x0 hZ hbx
  let T : ℝ × ℝ → σ → ℝ := fun u s => τ0 s + (if s = s1 then u.1 else 0) + if s = s2 then u.2 else 0
  have Tc : Continuous T := continuous_pi fun s => by
    refine (continuous_const.add ?_).add ?_
    · split_ifs; exacts [continuous_fst, continuous_const]
    · split_ifs; exacts [continuous_snd, continuous_const]
  have T0 : T (0, 0) = τ0 := funext fun s => by simp [T]
  have T1 : ∀ u, T u s1 = τ0 s1 + u.1 := fun u => by simp [T, hs]
  have T2 : ∀ u, T u s2 = τ0 s2 + u.2 := fun u => by simp [T, hs.symm]
  let pr : (ℝ × ℝ) × ℝ → (σ → ℝ) × ℝ := fun q => (T q.1, q.2)
  have prc : Continuous pr := (Tc.comp continuous_fst).prodMk continuous_snd
  let U : Set ((σ → ℝ) × ℝ) := {q | MvPolynomial.eval q.1 b ≠ 0}
  have Uo : IsOpen U := isOpen_ne_fun ((MvPolynomial.continuous_eval b).comp continuous_fst) continuous_const
  let Xx : (σ → ℝ) × ℝ → ν → ℝ := fun q j => (a j q.1).eval q.2
  have Xc : ContinuousOn Xx U := continuousOn_pi.2 fun j => ca j
  let O : Set ((ℝ × ℝ) × ℝ) := pr ⁻¹' (U ∩ Xx ⁻¹' N)
  have Oo : IsOpen O := (Xc.isOpen_inter_preimage Uo hN).preimage prc
  have mt : MapsTo pr O U := fun q hq => hq.1
  have st : ((0, 0), MvPolynomial.eval x0 g) ∈ O := by
    show (T (0, 0), MvPolynomial.eval x0 g) ∈ U ∩ Xx ⁻¹' N
    rw [T0]
    refine ⟨hbx, ?_⟩
    have : Xx (τ0, MvPolynomial.eval x0 g) = x0 := funext r1
    show Xx _ ∈ N; rw [this]; exact hx0
  have key : ∃ (y : ℝ × ℝ → ℝ) (δ : ℝ), 0 < δ ∧ Continuous y ∧ ∀ u, (rho δ u, y u) ∈ O ∧ (F (T (rho δ u))).eval (y u) = 0 := by
    have z0 : (F (T (0, 0))).eval (MvPolynomial.eval x0 g) = 0 := by rw [T0]; exact r0
    have n0 : (F (T (0, 0))).derivative.eval (MvPolynomial.eval x0 g) ≠ 0 := by rw [T0]; exact (h1 τ0 hbx).2.2 _ r0
    rcases lt_or_gt_of_ne n0 with n | n
    · obtain ⟨y, δ, d, c, h⟩ := impl (G := fun q => -(F (T q.1)).eval q.2) (G' := fun q => -(F (T q.1)).derivative.eval q.2) Oo (cF.comp prc.continuousOn mt).neg (cF'.comp prc.continuousOn mt).neg
        (fun q _ => ((F (T q.1)).hasDerivAt q.2).neg) st (by simpa using z0) (by simpa using n)
      exact ⟨y, δ, d, c, fun u => ⟨(h u).1, by simpa using (h u).2⟩⟩
    · exact impl (G := fun q => (F (T q.1)).eval q.2) (G' := fun q => (F (T q.1)).derivative.eval q.2) Oo (cF.comp prc.continuousOn mt) (cF'.comp prc.continuousOn mt) (fun q _ => (F (T q.1)).hasDerivAt q.2) st z0 n
  obtain ⟨y, δ, d, c, h⟩ := key
  refine ⟨fun u => Xx (T (rho δ u), y u), ?_, fun u v e => ?_, fun u => ⟨(h3 _ _ (h u).1.1 (h u).2).1, (h u).1.2⟩⟩
  · exact Xc.comp_continuous ((Tc.comp (rho_cont δ)).prodMk c) fun u => (h u).1.1
  · have k : ∀ s, T (rho δ u) s = T (rho δ v) s := fun s => by
      exact ((h3 _ _ (h u).1.1 (h u).2).2.1 s).symm.trans ((congrArg (fun x => MvPolynomial.eval x (t s)) e).trans ((h3 _ _ (h v).1.1 (h v).2).2.1 s))
    have k1 := k s1
    have k2 := k s2
    rw [T1, T1] at k1
    rw [T2, T2] at k2
    exact rho_inj d (Prod.ext (by linarith) (by linarith))

end PT4.Spc

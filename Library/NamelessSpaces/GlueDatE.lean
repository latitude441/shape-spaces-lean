/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatD
public import Library.CutLemma.ConstantTables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the choice of the hosts before (3.7). Written from the Lean proof.

cone_of and pol_of. A double description by vectors and forms in coordinates and the cone over a polytope, given by its vertices and facet forms, are the same thing; a linear bijection and other names of the facets do not change it.
host_ex. The choices contain hosts for each family of stars and each N, in coordinates. Write them in R x R^d. The first coordinate of each vertex vector is positive, because the form 1 is positive on the region U_v that contains the host. So the vectors can be divided by it, with a regular factor, and (H1), (H2) and (H3) hold in the form of the paper.
hostSys_ex. Take one member of V_0 in each orbit, that is one element of Q, and apply host_ex to each.

=== STATEMENTS
* hostSys_ex : For all choices of the cuts as above and each N there are one vertex of V_0 in each orbit and a family of hosts at each of these vertices with at least N vertices.
* host_ex : For all choices of the cuts as above, each vertex v in V_0 and each N there are hosts with at least N vertices for the family of stars at v.
* pol_of : A cone over a polytope that is moved by a linear bijection, with other names of the facets, is a double description.
-/

/-! # Nameless spaces: glue dat e

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol fct)

open PT4.Fp (Reg)

open PT4.Syd (sh)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

section

variable {k : ℕ} {U Φ Φ' : Type} [Fintype U] [Fintype Φ] [Fintype Φ']

theorem cone_of {x : U → EV (k + 1)} {h : Φ → EV (k + 1)} (P : Pol x h) {g : Φ → Dual ℝ (Eh k)} (hg : ∀ φ z, g φ z = h φ ⬝ᵥ chM k z) : ConeOver (fun a => (chM k).symm (x a)) g := by
  have v : ∀ φ a, g φ ((chM k).symm (x a)) = h φ ⬝ᵥ x a := fun φ a => by rw [hg, LinearEquiv.apply_symm_apply]
  have fv : ∀ t a, fo t ((chM k).symm (x a)) = t ⬝ᵥ x a := fun t a => by rw [fo_ap, LinearEquiv.apply_symm_apply]
  refine ⟨fun φ a => by rw [v]; exact P.nn φ a, ?_, ?_, fun z hz => ?_, fun a => ?_, fun φ => ⟨fun q => ?_, fun l hl => ?_⟩, fun φ ψ ne c q => ne ?_⟩
  · obtain ⟨l, hl⟩ := P.pos; exact ⟨fo l, fun a => by rw [fv]; exact hl a⟩
  · have : Set.range (fun a => (chM k).symm (x a)) = (chM k).symm.toLinearMap '' Set.range x := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, PT4.Ca.pol_span P, Submodule.map_top, LinearEquiv.range]
  · obtain ⟨c, c0, hc⟩ := P.comp (chM k z) fun φ => by rw [← hg]; exact hz φ
    refine ⟨c, c0, ?_⟩
    have := congrArg (chM k).symm hc
    rw [LinearEquiv.symm_apply_apply, map_sum] at this
    simpa only [map_smul] using this
  · refine ⟨fo (∑ φ, if h φ ⬝ᵥ x a = 0 then h φ else 0), ?_, fun b hb => ?_⟩
    · rw [fv, sum_dotProduct]
      exact Finset.sum_eq_zero fun φ _ => by split_ifs with q; exacts [q, zero_dotProduct _]
    · rw [fv, sum_dotProduct]
      obtain ⟨φ, q1, q2⟩ : ∃ φ, h φ ⬝ᵥ x a = 0 ∧ h φ ⬝ᵥ x b ≠ 0 := by
        by_contra q; push Not at q
        obtain ⟨c, hc⟩ := P.kv a (x b) q
        exact hb (P.iv _ _ c hc)
      refine Finset.sum_pos' (fun φ _ => by split_ifs; exacts [P.nn _ _, (zero_dotProduct _).ge]) ⟨φ, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left q1]; exact lt_of_le_of_ne (P.nn _ _) q2.symm
  · obtain ⟨a, ha⟩ := P.nz φ
    rw [← v, q] at ha; exact lt_irrefl _ ha
  · obtain ⟨c, hc⟩ := P.kf φ (ve l) fun a ha => by rw [ve_dot']; exact hl a (by rw [v]; exact ha)
    refine ⟨c, LinearMap.ext fun z => ?_⟩
    rw [LinearMap.smul_apply, hg, ← ve_dot, hc, smul_dotProduct]
  · refine (P.jf φ ψ c (dot_inj fun z => ?_)).symm
    rw [← hg, q, LinearMap.smul_apply, hg, smul_dotProduct]

/-- a cone over a polytope, moved by a linear bijection and with other names of the facets, as a double description -/
theorem pol_of {x : U → Eh k} {f : Φ → Dual ℝ (Eh k)} (P : ConeOver x f) (T : Eh k ≃ₗ[ℝ] EV (k + 1)) (e : Φ' ≃ Φ) {h : Φ' → EV (k + 1)} (hf : ∀ φ z, h φ ⬝ᵥ T z = f (e φ) z) : Pol (fun a => T (x a)) h := by
  have inj : ∀ {t t' : EV (k + 1)}, (∀ z, t ⬝ᵥ T z = t' ⬝ᵥ T z) → t = t' := fun {t t'} q => by
    funext i
    have := q (T.symm (Pi.single i 1))
    rwa [LinearEquiv.apply_symm_apply, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  refine ⟨fun φ a => by rw [hf]; exact P.nonneg _ a, ?_, fun φ => ?_, fun i y hy => ?_, fun φ y hy => ?_, fun i j c q => ?_, fun φ ψ c q => ?_, fun y hy => ?_⟩
  · obtain ⟨l, hl⟩ := P.pointed
    obtain ⟨t, ht⟩ := PT4.Du.rep' T l
    exact ⟨t, fun a => by rw [← ht]; exact hl a⟩
  · by_contra q; push Not at q
    refine (P.facet (e φ)).1 (LinearMap.ext_on_range P.span fun a => ?_)
    exact le_antisymm (by rw [← hf]; exact q a) (P.nonneg _ _)
  · -- the line of a vertex
    obtain ⟨z, rfl⟩ := T.surjective y
    obtain ⟨l, l0, l1⟩ := P.vertex i
    have hz : ∀ φ, f φ (x i) = 0 → f φ z = 0 := fun φ h0 => by
      have := hy (e.symm φ) (by rw [hf, Equiv.apply_symm_apply]; exact h0)
      rwa [hf, Equiv.apply_symm_apply] at this
    obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ ∀ φ, t * |f φ z| ≤ f φ (x i) := by
      have : ∀ φ, ∃ t : ℝ, 0 < t ∧ t * |f φ z| ≤ f φ (x i) := fun φ => by
        by_cases q : f φ (x i) = 0
        · exact ⟨1, one_pos, by rw [hz φ q, q]; simp⟩
        · have p : 0 < f φ (x i) := lt_of_le_of_ne (P.nonneg _ _) (Ne.symm q)
          refine ⟨f φ (x i) / (1 + |f φ z|), by positivity, ?_⟩
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (f φ z)]
      choose t t0 ht using this
      rcases isEmpty_or_nonempty Φ with hE | hE
      · exact ⟨1, one_pos, fun φ => (hE.false φ).elim⟩
      · obtain ⟨φ0, h0⟩ := Finite.exists_min t
        exact ⟨t φ0, t0 _, fun φ => (mul_le_mul_of_nonneg_right (h0 φ) (abs_nonneg _)).trans (ht φ)⟩
    have pm : ∀ s : ℝ, |s| = t → 0 ≤ s * l z ∧ (s * l z = 0 → ∃ c : ℝ, x i + s • z = c • x i) := fun s hs => by
      obtain ⟨c, c0, hc⟩ := P.cone (x i + s • z) fun φ => by
        rw [map_add, map_smul, smul_eq_mul]
        have h1 := ht φ
        have h2 := neg_abs_le (s * f φ z)
        rw [abs_mul, hs] at h2; linarith
      have e1 : s * l z = ∑ a, c a * l (x a) := by
        have := congrArg l hc
        rw [map_add, l0, zero_add, map_smul, map_sum, smul_eq_mul] at this
        rw [this]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
      have nn : ∀ a ∈ (Finset.univ : Finset U), 0 ≤ c a * l (x a) := fun a _ => mul_nonneg (c0 a) (by by_cases q : a = i; exacts [by rw [q, l0], (l1 a q).le])
      refine ⟨by rw [e1]; exact Finset.sum_nonneg nn, fun h0 => ⟨c i, ?_⟩⟩
      rw [e1, Finset.sum_eq_zero_iff_of_nonneg nn] at h0
      rw [hc, Finset.sum_eq_single i]
      · intro a _ ha
        rw [(mul_eq_zero.1 (h0 a (Finset.mem_univ a))).resolve_right (l1 a ha).ne', zero_smul]
      · exact fun q => absurd (Finset.mem_univ i) q
    have p1 := pm t (abs_of_pos t0)
    have p2 := pm (-t) (by rw [abs_neg, abs_of_pos t0])
    obtain ⟨c, hc⟩ := p1.2 (le_antisymm (by have := p2.1; linarith) p1.1)
    refine ⟨t⁻¹ * (c - 1), ?_⟩
    have : z = (t⁻¹ * (c - 1)) • x i := by
      have h2 : t • z = (c - 1) • x i := by rw [sub_smul, one_smul, ← hc]; abel
      rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ t0.ne', one_smul]
    exact (congrArg T this).trans (map_smul T _ _)
  · obtain ⟨c, hc⟩ := (P.facet (e φ)).2 (PT4.Du.fr y ∘ₗ T.toLinearMap) fun a ha => hy a (by rw [hf]; exact ha)
    refine ⟨c, inj fun z => ?_⟩
    rw [smul_dotProduct, hf]; exact congrArg (fun l : Dual ℝ (Eh k) => l z) hc
  · obtain ⟨l, l0, l1⟩ := P.vertex i
    by_contra ne
    have h1 : x j = c • x i := T.injective (by rw [map_smul]; exact q)
    have := l1 j ne
    rw [h1, map_smul, l0, smul_zero] at this; exact lt_irrefl _ this
  · by_contra ne
    refine P.distinct (e φ) (e ψ) (fun h => ne (e.injective h).symm) c (LinearMap.ext fun z => ?_)
    rw [LinearMap.smul_apply, ← hf, ← hf, q, smul_dotProduct]
  · obtain ⟨z, rfl⟩ := T.surjective y
    obtain ⟨c, c0, hc⟩ := P.cone z fun φ => by have := hy (e.symm φ); rwa [hf, Equiv.apply_symm_apply] at this
    exact ⟨c, c0, by conv_lhs => rw [hc]
                     rw [map_sum]; simp only [map_smul]⟩

end

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

attribute [instance] Dat.fQ Dat.fP Dat.fI Dat.fW

theorem host_ex (T : Dat ρ X V0) (v : G × T.Q) (N : ℕ) : Nonempty (Hosts (Basic E0 H0) (hv T.D 40 (T.φ v)) (fun (p : IN T.D (T.φ v)) y => fm ρ T.D p.1 y) N) := by
  obtain ⟨U, K, fU, fK, x, f, Z, hN, P, tab, h2q, h2v, reg, h3, -⟩ := T.srv v N
  let J : T.I v → IN T.D (T.φ v) := fun i => ⟨T.ν (T.r v i), (T.hI v _).2 ⟨i, rfl⟩⟩
  have Jb : Function.Bijective J := ⟨fun i j h => T.ri v (T.νi (congrArg Subtype.val h)), fun p => by obtain ⟨i, hi⟩ := (T.hI v p.1).1 p.2; exact ⟨i, Subtype.ext hi⟩⟩
  let j := Equiv.ofBijective J Jb
  let _ : Fintype (IN T.D (T.φ v)) := Fintype.ofEquiv _ j
  let e : Option (IN T.D (T.φ v)) ⊕ K ≃ Option (T.I v) ⊕ K := Equiv.sumCongr (Equiv.optionCongr j.symm) (Equiv.refl K)
  have fj : ∀ (p : IN T.D (T.φ v)) y z, fm ρ T.D p.1 y z = T.A y (T.r v (j.symm p)) ⬝ᵥ chM (m + 1) z := fun p y z => by
    obtain ⟨i, rfl⟩ := j.surjective p
    rw [Equiv.symm_apply_apply]; exact T.hA _ _ _
  have hg : ∀ y (φ : Option (IN T.D (T.φ v)) ⊕ K) z, (Sum.elim (fun o : Option (IN T.D (T.φ v)) => o.elim (-hv T.D 40 (T.φ v) y) fun p => fm ρ T.D p.1 y) (fun k => fo (f y k)) φ : Dual ℝ (Eh (m + 1))) z =
      fct (T.B y v) (fun i => T.A y (T.r v i)) (f y) (e φ) ⬝ᵥ chM (m + 1) z := fun y φ z => by
    rcases φ with (_ | p) | k
    · show -(hv T.D 40 (T.φ v) y z) = (-(T.B y v)) ⬝ᵥ _
      rw [neg_dotProduct, T.hB]
    · exact fj p y z
    · rfl
  have xv : ∀ y a, chM (m + 1) ((chM (m + 1)).symm (x y a)) = x y a := fun y a => LinearEquiv.apply_symm_apply _ _
  exact ⟨{
    U := U, K := K, R := fun y a => (chM (m + 1)).symm (x y a), q := fun y k => fo (f y k), inc := fun φ a => Z (e φ) a
    many := hN
    cone := fun y => cone_of (PT4.Dma.pol_rn (P y) (Equiv.refl U) e) (hg y)
    table := fun y φ a => by rw [hg, xv]; exact tab y (e φ) a
    reg := by
      choose κ κ0 hκ using reg
      exact ⟨fun y a => κ a y, fun y a => κ0 a y, fun a => ⟨hκ a 0, fun k => hκ a k.succ⟩⟩
    H2q := fun y k z h1 h2 => h2q y (chM (m + 1) z) (by show T.B y v ⬝ᵥ _ = 0; rw [← T.hB]; exact h1) (fun i => by have := h2 (j i); rw [fj, Equiv.symm_apply_apply] at this; exact this) k
    H2v := fun y a a' h1 h2 => by
      refine h2v a a' ((tab y (.inl none) a).1 ?_) fun i hi => (tab y (.inl (some i)) a').1 ?_
      · show (-(T.B y v)) ⬝ᵥ _ = 0
        rw [T.hB, xv] at h1; rw [neg_dotProduct, h1, neg_zero]
      · have h := h2 (j i)
        rw [fj, fj, Equiv.symm_apply_apply, xv, xv] at h
        exact h ((tab y (.inl (some i)) a).2 hi)
    H3 := fun w t ht => by
      obtain ⟨y, Ψ, c, hc, -⟩ := h3 (fun a => chM (m + 1) (w a)) (fun k => ve (t k)) fun k a => by rw [ve_dot]; exact ht k a
      refine ⟨y, ((chM (m + 1)).trans Ψ).trans (chM (m + 1)).symm, fun a => ⟨(c a)⁻¹, inv_pos.2 (hc a).1, ?_⟩⟩
      show (chM (m + 1)).symm (Ψ (chM (m + 1) ((chM (m + 1)).symm (x y a)))) = _
      rw [xv, LinearEquiv.symm_apply_eq, map_smul, (hc a).2, smul_smul, inv_mul_cancel₀ (hc a).1.ne', one_smul] }⟩

/-- hosts at one vertex of each orbit, with at least `N` vertices each -/
theorem hostSys_ex (T : Dat ρ X V0) (N : ℕ) : Nonempty (HostSys ρ T.D 40 N) := by
  have e : ∀ g (q : T.Q), g • T.φ (1, q) = T.φ (g, q) := fun g q => by rw [← T.φg]; congr 1; exact Prod.ext (mul_one g) rfl
  refine ⟨{ O := T.Q, base := fun q => T.φ (1, q), base_mem := fun q => (T.φr _).2 ⟨_, rfl⟩, orb := fun u hu => ?_, orb_uniq := fun g q q' h => ?_, host := fun q => (host_ex T (1, q) N).some }⟩
  · obtain ⟨⟨g, q⟩, rfl⟩ := (T.φr u).1 hu; exact ⟨g, q, e g q⟩
  · rw [e] at h; exact congrArg Prod.snd (T.φi h)

end

end PL.N2.Gl

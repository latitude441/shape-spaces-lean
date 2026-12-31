/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ClassParity.Dim
public import Library.ClassParity.Top

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the parity argument in the proof of Theorem B (i). Written from the Lean proof. The result for algebraic sets is a special case of the theorem of Sullivan that the link of a point has an even Euler characteristic; here is a direct proof, and Sullivan's theorem is not used.

root_parity. The roots of a real polynomial that are not real come in pairs of conjugates. If no real root is multiple, the number of the real roots has the parity of the degree.
comp_even. Let I be a prime ideal, r a polynomial with r >= 0 everywhere, and let no plane embed into the set of the zeros of I with r < d. By plane_in the transcendence degree of R[X]/I is at most 1. If r is algebraic modulo I, then r is a root of a fixed non-zero polynomial on the zeros of I, so only finitely many values of r occur. If not, r is a transcendence basis, and for all c except finitely many the zeros of I with r = c correspond to the real roots of a monic polynomial F_c with simple roots and with a degree m that does not depend on c. The number has the parity of m. For c < 0 there is no such zero, so m is even.
even_sections. The zero set of finitely many equations, cut with r < d, is contained in the union of the zero sets of the finitely many minimal primes of its ideal, and each polynomial outside such a prime is not 0 at some zero in this set. Two different components meet in r = c for finitely many c only. So the number of the points with r = c is a sum of even numbers for all c < d except finitely many.
star_even. Let p be the image of the centre of the star, V the zero set of the equations, r(x) = |x - p|^2. The strict inequalities hold near p, so for small d the points x of V with r(x) < d are in the image of the star. No plane embeds into a star (star_thin). By even_sections the number of points of V with r = c is even for almost all c < d. On each of the k legs r goes from 0 to a value >= d. So for all c in (0, d) except countably many, r takes the value c an odd number of times on each leg (cross_odd). A sum of k odd numbers is even, so k is even.

=== STATEMENTS
* star_even : Let S be the set of the points of R^n at which finitely many real polynomials are 0 and finitely many real polynomials are > 0. If there is an open embedding of the star with k half-open legs into S, then k is even.
* even_sections : Let V be the common zero set of a set of real polynomials in finitely many variables, r a real polynomial with r >= 0 at each point, and d a real number such that no continuous injective map from R^2 has all its values in the set of the x in V with r(x) < d. Then for all c < d except finitely many the number of the points x of V with r(x) = c is finite and even.
* root_parity : The number of the real roots of a non-zero real polynomial without a multiple real root has the parity of its degree.
-/

/-! # Class parity: even

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Spc

open Set Topology

/-! ## 1. Real roots and sums -/
/-- a real polynomial with simple real roots: the number of the real roots has the parity of the degree -/
theorem root_parity {p : Polynomial ℝ} (hp : p ≠ 0) (hs : ∀ η, p.eval η = 0 → p.derivative.eval η ≠ 0) : {η | p.eval η = 0}.Finite ∧ (Even {η | p.eval η = 0}.ncard ↔ Even p.natDegree) := by
  classical
  have e : {η | p.eval η = 0} = (p.roots.toFinset : Set ℝ) := by ext η; simp [hp, Polynomial.IsRoot]
  have nd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun η => by
    rw [Polynomial.count_roots]
    by_contra q
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).1 (not_le.1 q)
    exact hs η this.1 this.2
  rw [e]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup nd]
  obtain ⟨q, h1, h2, h3⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul p
  have : Even q.natDegree := by
    by_contra k
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (Nat.not_even_iff_odd.1 k)
    have q0 : q ≠ 0 := fun h => hp (by rw [← h1, h, mul_zero])
    have := (Polynomial.mem_roots q0).2 hx
    rw [h3] at this; simp at this
  rw [← h2, Nat.even_add]
  simp [this]

theorem ncard_union_sum {ι α : Type} (S : ι → Set α) (s : Finset ι) (hf : ∀ i ∈ s, (S i).Finite) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    (⋃ i ∈ s, S i).Finite ∧ (⋃ i ∈ s, S i).ncard = ∑ i ∈ s, (S i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have fa := hf a (Finset.mem_insert_self _ _)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine ⟨fa.union h1, ?_⟩
    rw [Set.ncard_union_eq _ fa h1, h2]
    refine Set.disjoint_iUnion₂_right.2 fun i hi => hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) fun e => ha (e ▸ hi)

/-! ## 2. One component -/
/-- a non-zero polynomial has finitely many zeros on the line of constant points -/
theorem const_zero {σ : Type} [Subsingleton σ] [Nonempty σ] {b : MvPolynomial σ ℝ} (hb : b ≠ 0) : {c : ℝ | MvPolynomial.eval (fun _ => c) b = 0}.Finite := by
  let P : Polynomial ℝ := MvPolynomial.aeval (fun _ => Polynomial.X) b
  have hP : ∀ c, P.eval c = MvPolynomial.eval (fun _ => c) b := fun c => by
    have : (Polynomial.evalRingHom c).comp (MvPolynomial.aeval (fun _ : σ => (Polynomial.X : Polynomial ℝ)) : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom = MvPolynomial.eval fun _ => c :=
      MvPolynomial.ringHom_ext (fun r => by simp) fun s => by simp
    exact congrArg (fun F : MvPolynomial σ ℝ →+* ℝ => F b) this
  have P0 : P ≠ 0 := fun h => hb (MvPolynomial.funext fun τ => by
    have e : τ = fun _ => τ (Classical.arbitrary σ) := funext fun s => congrArg τ (Subsingleton.elim _ _)
    rw [e, ← hP, h]; simp)
  refine P.roots.toFinset.finite_toSet.subset fun c hc => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots P0, Polynomial.IsRoot, hP]; exact hc

theorem eval_sub' {σ ν : Type} (t : σ → MvPolynomial ν ℝ) (x : ν → ℝ) (p : MvPolynomial σ ℝ) : MvPolynomial.eval x (MvPolynomial.aeval t p) = MvPolynomial.eval (fun s => MvPolynomial.eval x (t s)) p := by
  have : (MvPolynomial.eval x).comp (MvPolynomial.aeval t : MvPolynomial σ ℝ →ₐ[ℝ] _).toRingHom = MvPolynomial.eval fun s => MvPolynomial.eval x (t s) :=
    MvPolynomial.ringHom_ext (fun r => by simp) fun s => by simp
  exact congrArg (fun F : MvPolynomial σ ℝ →+* ℝ => F p) this

/-- ONE COMPONENT. The zeros of the prime ideal I in the open set N are dense for polynomials and N ∩ Zer I contains no plane; r ≥ 0. For all c except finitely many the number of zeros of I with r = c is finite and even, and a polynomial outside I has no
zero among them. -/
theorem comp_even {ν : Type} [Finite ν] (I : Ideal (MvPolynomial ν ℝ)) [I.IsPrime] {N : Set (ν → ℝ)} (hN : IsOpen N) (dense : ∀ q, q ∉ I → ∃ x ∈ N, x ∈ Zer I ∧ MvPolynomial.eval x q ≠ 0)
    (thin : ∀ γ : ℝ × ℝ → ν → ℝ, Continuous γ → Function.Injective γ → ¬ ∀ u, γ u ∈ Zer I ∧ γ u ∈ N) (r : MvPolynomial ν ℝ) (hr : ∀ x, 0 ≤ MvPolynomial.eval x r) :
    {c : ℝ | ¬ ({x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.Finite ∧ Even {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.ncard)}.Finite ∧
      ∀ q, q ∉ I → {c : ℝ | ∃ x ∈ Zer I, MvPolynomial.eval x r = c ∧ MvPolynomial.eval x q = 0}.Finite := by
  let B := MvPolynomial ν ℝ ⧸ I
  let rb : B := Ideal.Quotient.mk I r
  by_cases halg : IsAlgebraic ℝ rb
  · obtain ⟨p, p0, hp⟩ := halg
    have key : ∀ x ∈ Zer I, p.eval (MvPolynomial.eval x r) = 0 := fun x hx => by
      have h1 : Polynomial.aeval r p ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℝ I) r p).symm.trans hp
      have h2 := hx _ h1
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h2
      have e : (MvPolynomial.eval x).comp (algebraMap ℝ (MvPolynomial ν ℝ)) = RingHom.id ℝ := RingHom.ext fun c => by simp
      rwa [e] at h2
    have fin : {c : ℝ | p.eval c = 0}.Finite := p.roots.toFinset.finite_toSet.subset fun c hc => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots p0]; exact hc
    refine ⟨fin.subset fun c hc => ?_, fun q _ => fin.subset ?_⟩
    · by_contra k
      refine hc ?_
      have : {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩; exact k (by have := key x h1; rwa [h2] at this)
      rw [this]; simp
    · rintro c ⟨x, h1, h2, -⟩
      have := key x h1; rwa [h2] at this
  · have tr : AlgebraicIndepOn ℝ id ({rb} : Set B) := by
      refine (algebraicIndependent_singleton_iff (⟨rb, rfl⟩ : ({rb} : Set B))).2 ?_
      exact halg
    obtain ⟨T, hT, hb⟩ := exists_isTranscendenceBasis_superset tr
    have rT : rb ∈ T := hT rfl
    have uniq : ∀ s ∈ T, s = rb := fun s hs => by
      by_contra q
      choose t ht using fun s : T => Ideal.Quotient.mk_surjective (I := I) s.1
      have e : (fun s : T => Ideal.Quotient.mk I (t s)) = Subtype.val := funext ht
      obtain ⟨γ, h1, h2, h3⟩ := plane_in I t (by rw [e]; exact hb) (s1 := ⟨s, hs⟩) (s2 := ⟨rb, rT⟩) (fun h => q (congrArg Subtype.val h)) hN dense
      exact thin γ h1 h2 h3
    have : Subsingleton T := ⟨fun a b => Subtype.ext ((uniq _ a.2).trans (uniq _ b.2).symm)⟩
    have : Nonempty T := ⟨⟨rb, rT⟩⟩
    have e : (fun _ : T => Ideal.Quotient.mk I r) = Subtype.val := funext fun s => (uniq _ s.2).symm
    have ht : IsTranscendenceBasis ℝ fun _ : T => Ideal.Quotient.mk I r := by rw [e]; exact hb
    obtain ⟨b, m, F, a, g, b0, h1, h2, h3, -⟩ := struct_prime I (fun _ : T => r) ht
    have good : ∀ c : ℝ, MvPolynomial.eval (fun _ => c) b ≠ 0 → {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.Finite ∧ (Even {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.ncard ↔ Even m) := fun c hc => by
      obtain ⟨k1, k2, k3⟩ := h1 _ hc
      obtain ⟨f1, f2⟩ := root_parity k1.ne_zero k3
      have im : {η | (F fun _ => c).eval η = 0} = (fun x => MvPolynomial.eval x g) '' {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} := by
        ext η
        constructor
        · intro hη
          obtain ⟨u1, u2, u3⟩ := h3 _ η hc hη
          exact ⟨_, ⟨u1, u2 (Classical.arbitrary T)⟩, u3⟩
        · rintro ⟨x, ⟨x1, x2⟩, rfl⟩
          have := (h2 x x1 (by rw [x2]; exact hc)).1
          rw [x2] at this; exact this
      have inj : InjOn (fun x => MvPolynomial.eval x g) {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} := by
        rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ h
        have a1 := (h2 x x1 (by rw [x2]; exact hc)).2
        have a2 := (h2 y y1 (by rw [y2]; exact hc)).2
        rw [x2] at a1
        rw [y2] at a2
        have h' : MvPolynomial.eval x g = MvPolynomial.eval y g := h
        exact funext fun j => by rw [← a1 j, ← a2 j, h']
      rw [im] at f1 f2
      rw [inj.ncard_image, k2] at f2
      exact ⟨f1.of_finite_image inj, f2⟩
    have fb := const_zero b0
    have ev : Even m := by
      obtain ⟨c, c0, hc⟩ := ((Set.Iio_infinite (0 : ℝ)).sdiff fb).nonempty
      have := (good c hc).2
      rw [show {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} = ∅ by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨-, h⟩; have h7 := hr x; rw [h] at h7; exact absurd h7 (not_le.2 c0)] at this
      exact this.1 (by simp)
    refine ⟨fb.subset fun c hc => ?_, fun q hq => ?_⟩
    · by_contra k
      exact hc ⟨(good c k).1, (good c k).2.2 ev⟩
    · have q0 : (Ideal.Quotient.mk I q) ≠ 0 := fun h => hq (Ideal.Quotient.eq_zero_iff_mem.1 h)
      obtain ⟨w, w0, z, hz⟩ := (ht.isAlgebraic.isAlgebraic (Ideal.Quotient.mk I q)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero q0)
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      let p : MvPolynomial T ℝ := ht.1.aevalEquiv.symm w
      have p0 : p ≠ 0 := fun h => w0 (by rw [← ht.1.aevalEquiv.apply_symm_apply w]; show ht.1.aevalEquiv p = 0; rw [h, map_zero])
      have hp : MvPolynomial.aeval (fun _ : T => r) p - q * z ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hz, sub_eq_zero]
        have h5 : (ht.1.aevalEquiv p : B) = MvPolynomial.aeval (fun _ : T => Ideal.Quotient.mk I r) p := ht.1.algebraMap_aevalEquiv _
        have h6 : MvPolynomial.aeval (fun _ : T => Ideal.Quotient.mk I r) p = Ideal.Quotient.mk I (MvPolynomial.aeval (fun _ : T => r) p) := (MvPolynomial.comp_aeval_apply (f := fun _ : T => r) (Ideal.Quotient.mkₐ ℝ I) p).symm
        rw [← h6, ← h5, ht.1.aevalEquiv.apply_symm_apply]; rfl
      refine (const_zero p0).subset ?_
      rintro c ⟨x, x1, x2, x3⟩
      have := x1 _ hp
      rw [map_sub, map_mul, x3, zero_mul, sub_zero, eval_sub', x2] at this
      exact this

/-! ## 3. All components -/
/-- the ideal of a set of points -/
def van {ν : Type} (W : Set (ν → ℝ)) : Ideal (MvPolynomial ν ℝ) where
  carrier := {p | ∀ x ∈ W, MvPolynomial.eval x p = 0}
  add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ => map_zero _
  smul_mem' := fun c p hp x hx => by rw [smul_eq_mul, map_mul, hp x hx, mul_zero]

/-- EVEN SECTIONS. V = the common zeros of the real polynomials in E, r ≥ 0, and {x ∈ V : r(x) < d} contains no plane. For all c < d except finitely many, the number of points of V with r = c is finite and even. -/
theorem even_sections {ν : Type} [Finite ν] (E : Set (MvPolynomial ν ℝ)) (r : MvPolynomial ν ℝ) (hr : ∀ x, 0 ≤ MvPolynomial.eval x r) (d : ℝ)
    (thin : ∀ γ : ℝ × ℝ → ν → ℝ, Continuous γ → Function.Injective γ → ¬ ∀ u, (∀ f ∈ E, MvPolynomial.eval (γ u) f = 0) ∧ MvPolynomial.eval (γ u) r < d) :
    {c : ℝ | c < d ∧ ¬ ({x | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.Finite ∧ Even {x | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.ncard)}.Finite := by
  classical
  let W : Set (ν → ℝ) := {x | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r < d}
  let J := van W
  have Jr : J.radical = J := Ideal.IsRadical.radical (I := J) (by
    rintro p ⟨n, hn⟩ x hx
    have := hn x hx
    rw [map_pow] at this
    exact (pow_eq_zero_iff fun h => by rw [h, pow_zero] at this; exact one_ne_zero this).1 this)
  let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J).toFinset
  have mM : ∀ I, I ∈ M ↔ I ∈ J.minimalPrimes := fun I => by simp [M]
  have inJ : ∀ p, (∀ I ∈ M, p ∈ I) → p ∈ J := fun p h => by
    rw [← Jr, ← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
    exact fun I hI => h I ((mM I).2 hI)
  have hpr : ∀ I ∈ M, I.IsPrime := fun I hI => ((mM I).1 hI).1.1
  have hJ : ∀ I ∈ M, J ≤ I := fun I hI => ((mM I).1 hI).1.2
  have hmin : ∀ I ∈ M, ∀ I' ∈ M, I' ≤ I → I' = I := fun I hI I' hI' h => le_antisymm h (((mM I).1 hI).2 ((mM I').1 hI').1 h)
  have EJ : ∀ f ∈ E, f ∈ J := fun f hf x hx => hx.1 f hf
  have ZV : ∀ I ∈ M, ∀ x ∈ Zer I, ∀ f ∈ E, MvPolynomial.eval x f = 0 := fun I hI x hx f hf => hx f (hJ I hI (EJ f hf))
  -- a point of W is a zero of one of the components
  have cov : ∀ x ∈ W, ∃ I ∈ M, x ∈ Zer I := fun x hx => by
    by_contra q
    push Not at q
    have : ∀ I ∈ M, ∃ p ∈ I, MvPolynomial.eval x p ≠ 0 := fun I hI => by
      have := q I hI
      simp only [Zer, mem_ofPred_eq, not_forall] at this
      obtain ⟨p, hp, h⟩ := this; exact ⟨p, hp, h⟩
    choose! p hp hp' using this
    have h1 := inJ (∏ I ∈ M, p I) (fun I hI => I.mem_of_dvd (Finset.dvd_prod_of_mem p hI) (hp I hI)) x hx
    rw [map_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨I, hI, h⟩ := h1
    exact hp' I hI h
  let N : Set (ν → ℝ) := {x | MvPolynomial.eval x r < d}
  have No : IsOpen N := isOpen_lt (MvPolynomial.continuous_eval r) continuous_const
  have dens : ∀ I ∈ M, ∀ q, q ∉ I → ∃ x ∈ N, x ∈ Zer I ∧ MvPolynomial.eval x q ≠ 0 := fun I hI q hq => by
    have := hpr I hI
    obtain ⟨g, hg, hgI⟩ : ∃ g, (∀ I' ∈ M.erase I, g ∈ I') ∧ g ∉ I := by
      by_contra k
      push Not at k
      have : (M.erase I).inf id ≤ I := fun g hg => k g fun I' hI' => (Finset.inf_le hI' : (M.erase I).inf id ≤ I') hg
      obtain ⟨I', hI', h⟩ := (Ideal.IsPrime.inf_le' (hpr I hI)).1 this
      exact (Finset.mem_erase.1 hI').1 (hmin I hI I' (Finset.mem_erase.1 hI').2 h)
    have h1 : q * g ∉ J := fun h => ((hpr I hI).mem_or_mem (hJ I hI h)).elim hq hgI
    obtain ⟨x, hx, h2⟩ : ∃ x ∈ W, MvPolynomial.eval x (q * g) ≠ 0 := by
      by_contra k; push Not at k; exact h1 k
    rw [map_mul] at h2
    refine ⟨x, hx.2, fun p hp => ?_, left_ne_zero_of_mul h2⟩
    have := inJ (p * g) (fun I' hI' => by
      by_cases e : I' = I
      · rw [e]; exact I.mul_mem_right _ hp
      · exact I'.mul_mem_left _ (hg I' (Finset.mem_erase.2 ⟨e, hI'⟩))) x hx
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (right_ne_zero_of_mul h2)
  have comp : ∀ I ∈ M, _ := fun I hI => @comp_even ν _ I (hpr I hI) N No (dens I hI) (fun γ h1 h2 h3 => thin γ h1 h2 fun u => ⟨ZV I hI _ (h3 u).1, (h3 u).2⟩) r hr
  let bad1 : Set ℝ := ⋃ I ∈ M, {c : ℝ | ¬ ({x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.Finite ∧ Even {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.ncard)}
  let bad2 : Set ℝ := ⋃ I ∈ M, ⋃ I' ∈ M.erase I, {c : ℝ | ∃ x, x ∈ Zer I ∧ x ∈ Zer I' ∧ MvPolynomial.eval x r = c}
  have f1 : bad1.Finite := M.finite_toSet.biUnion fun I hI => (comp I hI).1
  have f2 : bad2.Finite := M.finite_toSet.biUnion fun I hI => (M.erase I).finite_toSet.biUnion fun I' hI' => by
    have hI'' := Finset.mem_erase.1 hI'
    obtain ⟨q, q1, q2⟩ := Set.not_subset.1 (show ¬ (I' : Set (MvPolynomial ν ℝ)) ⊆ I from fun h => hI''.1 (hmin I hI I' hI''.2 h))
    refine ((comp I hI).2 q q2).subset ?_
    rintro c ⟨x, x1, x2, x3⟩
    exact ⟨x, x1, x3, x2 q q1⟩
  refine (f1.union f2).subset fun c hc => ?_
  by_contra k
  rw [mem_union, not_or] at k
  have g1 : ∀ I ∈ M, {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.Finite ∧ Even {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}.ncard := fun I hI => by
    by_contra q; exact k.1 (mem_biUnion hI q)
  have g2 : ∀ I ∈ M, ∀ I' ∈ M, I ≠ I' → Disjoint {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} {x | x ∈ Zer I' ∧ MvPolynomial.eval x r = c} := fun I hI I' hI' ne => by
    rw [Set.disjoint_left]
    rintro x ⟨x1, x2⟩ ⟨x3, -⟩
    exact k.2 (mem_biUnion hI (mem_biUnion (Finset.mem_erase.2 ⟨ne.symm, hI'⟩) ⟨x, x1, x3, x2⟩))
  have un : {x | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c} = ⋃ I ∈ M, {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨I, hI, h⟩ := cov x ⟨h1, by rw [h2]; exact hc.1⟩
      exact ⟨I, hI, h, h2⟩
    · rintro ⟨I, hI, h, h2⟩
      exact ⟨ZV I hI x h, h2⟩
  obtain ⟨u1, u2⟩ := ncard_union_sum (fun I => {x | x ∈ Zer I ∧ MvPolynomial.eval x r = c}) M (fun I hI => (g1 I hI).1) g2
  refine hc.2 ?_
  rw [un]
  exact ⟨u1, by rw [u2]; exact Finset.even_sum _ fun I hI => (g1 I hI).2⟩

/-! ## 4. The parity theorem -/
/-- THE NUMBER OF HALF-BRANCHES IS EVEN -/
theorem star_even {ν : Type} [Finite ν] (E P : Finset (MvPolynomial ν ℝ)) {S : Set (ν → ℝ)} (hS : S = {x | (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ ∀ f ∈ P, 0 < MvPolynomial.eval x f}) {k : ℕ}
    (e : Star k → S) (he : IsOpenEmbedding e) : Even k := by
  classical
  have := Fintype.ofFinite ν
  have z0 : (0 : Fin k → ℝ) ∈ Star k := ⟨fun i => ⟨le_rfl, zero_lt_one⟩, fun i j _ => mul_zero _⟩
  have Sm : ∀ x ∈ S, (∀ f ∈ E, MvPolynomial.eval x f = 0) ∧ ∀ f ∈ P, 0 < MvPolynomial.eval x f := fun x hx => by rw [hS] at hx; exact hx
  let p : ν → ℝ := (e ⟨0, z0⟩).1
  let r : MvPolynomial ν ℝ := ∑ j, (MvPolynomial.X j - MvPolynomial.C (p j)) ^ 2
  have re : ∀ x, MvPolynomial.eval x r = ∑ j, (x j - p j) ^ 2 := fun x => by simp [r]
  have r0 : ∀ x, 0 ≤ MvPolynomial.eval x r := fun x => by rw [re]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have rp : MvPolynomial.eval p r = 0 := by rw [re]; simp
  -- a small ball lies in the inner half of the star
  let H : Set (Star k) := {z | ∀ i, z.1 i < 1 / 2}
  have Ho : IsOpen H := by
    have : H = ⋂ i, {z : Star k | z.1 i < 1 / 2} := by ext z; simp [H]
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨O, Oo, hO⟩ := isOpen_induced_iff.1 (he.isOpenMap H Ho)
  let U : Set (ν → ℝ) := {x | ∀ f ∈ P, 0 < MvPolynomial.eval x f}
  have Uo : IsOpen U := by
    have : U = ⋂ f ∈ P, {x | 0 < MvPolynomial.eval x f} := by ext x; simp [U]
    rw [this]; exact isOpen_biInter_finset fun f _ => isOpen_lt continuous_const (MvPolynomial.continuous_eval f)
  have pS : p ∈ S := (e ⟨0, z0⟩).2
  have pO : p ∈ O := by
    have : e ⟨0, z0⟩ ∈ Subtype.val ⁻¹' O := by rw [hO]; exact ⟨_, fun i => by show (0 : ℝ) < 1 / 2; norm_num, rfl⟩
    exact this
  have pU : p ∈ U := (Sm p pS).2
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (Oo.inter Uo) p ⟨pO, pU⟩
  let d := ε ^ 2
  have d0 : 0 < d := pow_pos ε0 2
  have near : ∀ x, (∀ f ∈ E, MvPolynomial.eval x f = 0) → MvPolynomial.eval x r < d → ∃ z ∈ H, (e z).1 = x := fun x hx hd => by
    have : x ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff ε0]
      intro j
      rw [re] at hd
      have h1 : (x j - p j) ^ 2 < ε ^ 2 := lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (x j - p j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)) hd
      rw [Real.dist_eq]; exact abs_lt_of_sq_lt_sq h1 ε0.le
    obtain ⟨xO, xU⟩ := hε this
    have xS : x ∈ S := by rw [hS]; exact ⟨hx, xU⟩
    have : (⟨x, xS⟩ : S) ∈ e '' H := by rw [← hO]; exact xO
    obtain ⟨z, hz, h⟩ := this
    exact ⟨z, hz, congrArg Subtype.val h⟩
  -- no plane
  have thin : ∀ γ : ℝ × ℝ → ν → ℝ, Continuous γ → Function.Injective γ → ¬ ∀ u, (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval (γ u) f = 0) ∧ MvPolynomial.eval (γ u) r < d := fun γ c i h => by
    choose z hz hz' using fun u => near (γ u) (h u).1 (h u).2
    have hz2 : Subtype.val ∘ (e ∘ z) = γ := funext hz'
    have zc : Continuous z := by
      rw [he.isInducing.continuous_iff, continuous_induced_rng, hz2]; exact c
    exact star_thin z zc fun u v h => i (by rw [← hz' u, ← hz' v, h])
  have bad := even_sections (E : Set (MvPolynomial ν ℝ)) r r0 d thin
  -- the legs
  let cl : ℝ → ℝ := fun s => max 0 (min s (1 / 2))
  have cl0 : ∀ s, 0 ≤ cl s := fun s => le_max_left _ _
  have cl1 : ∀ s, cl s < 1 := fun s => max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have cle : ∀ s ∈ Icc (0 : ℝ) (1 / 2), cl s = s := fun s hs => by show max 0 (min s (1 / 2)) = s; rw [min_eq_left hs.2, max_eq_right hs.1]
  let lg : Fin k → ℝ → Star k := fun i s => ⟨Pi.single i (cl s), single_mem i (cl0 s) (cl1 s)⟩
  have clc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have lgc : ∀ i, Continuous (lg i) := fun i => Continuous.subtype_mk (continuous_pi fun j => by
    by_cases q : j = i
    · subst q; simpa only [Pi.single_eq_same] using clc
    · simpa only [Pi.single_eq_of_ne q] using continuous_const) _
  let h : Fin k → ℝ → ℝ := fun i s => MvPolynomial.eval (e (lg i s)).1 r
  have hc : ∀ i, Continuous (h i) := fun i => (MvPolynomial.continuous_eval r).comp (continuous_subtype_val.comp (he.continuous.comp (lgc i)))
  have h0 : ∀ i, h i 0 = 0 := fun i => by
    have : lg i 0 = ⟨0, z0⟩ := Subtype.ext (by show (Pi.single i (cl 0) : Fin k → ℝ) = 0; rw [cle 0 ⟨le_rfl, by norm_num⟩, Pi.single_zero])
    show MvPolynomial.eval (e (lg i 0)).1 r = 0; rw [this]; exact rp
  have eV : ∀ z : Star k, ∀ f ∈ E, MvPolynomial.eval (e z).1 f = 0 := fun z => (Sm _ (e z).2).1
  have h1 : ∀ i, d ≤ h i (1 / 2) := fun i => by
    by_contra q
    obtain ⟨z, hz, hz'⟩ := near _ (eV (lg i (1 / 2))) (not_le.1 q)
    have : z = lg i (1 / 2) := he.injective (Subtype.ext hz')
    have k1 := hz i
    rw [this] at k1
    have k2 : (lg i (1 / 2)).1 i = 1 / 2 := by show (Pi.single i (cl (1 / 2)) : Fin k → ℝ) i = _; rw [Pi.single_eq_same, cle _ ⟨by norm_num, le_rfl⟩]
    rw [k2] at k1; exact lt_irrefl _ k1
  -- a generic level
  have cnt : (⋃ i, ({v | ∃ x, h i x = v ∧ IsLocalMax (h i) x} ∪ {v | ∃ x, h i x = v ∧ IsLocalMin (h i) x})).Countable := Set.countable_iUnion fun i => (locMax_countable _).union (locMin_countable _)
  obtain ⟨c, ⟨c0, cd⟩, hcn⟩ : ∃ c ∈ Ioo (0 : ℝ) d, c ∉ ({c : ℝ | c < d ∧ ¬ ({x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.Finite ∧
      Even {x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.ncard)} ∪
      ⋃ i, ({v | ∃ x, h i x = v ∧ IsLocalMax (h i) x} ∪ {v | ∃ x, h i x = v ∧ IsLocalMin (h i) x})) := by
    by_contra q
    have h2 := Cardinal.Real.Ioo_countable_iff.1 ((bad.countable.union cnt).mono fun c hc => by_contra fun h => q ⟨c, hc, h⟩)
    exact absurd d0 (not_lt.2 h2)
  rw [mem_union, not_or] at hcn
  obtain ⟨sf, sev⟩ : {x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.Finite ∧ Even {x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c}.ncard := by
    by_contra q; exact hcn.1 ⟨cd, q⟩
  let Z : Fin k → Set ℝ := fun i => {s | s ∈ Icc (0 : ℝ) (1 / 2) ∧ h i s = c}
  let L : Fin k → ℝ → ν → ℝ := fun i s => (e (lg i s)).1
  have Linj : ∀ i j, ∀ s ∈ Z i, ∀ s' ∈ Z j, L i s = L j s' → i = j ∧ s = s' := fun i j s hs s' hs' q => by
    have q1 : (Pi.single i (cl s) : Fin k → ℝ) = Pi.single j (cl s') := congrArg Subtype.val (he.injective (Subtype.ext q))
    rw [cle s hs.1, cle s' hs'.1] at q1
    have sn : s ≠ 0 := fun h3 => by have := hs.2; rw [h3, h0] at this; exact c0.ne this
    have ij : i = j := by
      by_contra ne
      have := congrFun q1 i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
      exact sn this
    subst ij
    exact ⟨rfl, by have := congrFun q1 i; rwa [Pi.single_eq_same, Pi.single_eq_same] at this⟩
  have Lin : ∀ i, InjOn (L i) (Z i) := fun i s hs s' hs' q => (Linj i i s hs s' hs' q).2
  have LZ : ∀ i, L i '' Z i ⊆ {x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c} := by
    rintro i _ ⟨s, hs, rfl⟩; exact ⟨eV _, hs.2⟩
  have Zf : ∀ i, (Z i).Finite := fun i => (sf.subset (LZ i)).of_finite_image (Lin i)
  have Zo : ∀ i, Odd (L i '' Z i).ncard := fun i => by
    rw [(Lin i).ncard_image]
    refine cross_odd (hc i) (by norm_num) (by rw [h0]; exact c0) (lt_of_lt_of_le cd (h1 i)) (fun x hx q => ?_) (fun x hx q => ?_) (Zf i)
    · exact hcn.2 (mem_iUnion.2 ⟨i, .inl ⟨x, hx, q⟩⟩)
    · exact hcn.2 (mem_iUnion.2 ⟨i, .inr ⟨x, hx, q⟩⟩)
  have un : {x | (∀ f ∈ (E : Set (MvPolynomial ν ℝ)), MvPolynomial.eval x f = 0) ∧ MvPolynomial.eval x r = c} = ⋃ i ∈ (Finset.univ : Finset (Fin k)), L i '' Z i := by
    refine Set.Subset.antisymm ?_ (iUnion₂_subset fun i _ => LZ i)
    rintro x ⟨x1, x2⟩
    obtain ⟨z, hz, hz'⟩ := near x x1 (by rw [x2]; exact cd)
    have zn : ∃ i, z.1 i ≠ 0 := by
      by_contra q
      push Not at q
      have : z = ⟨0, z0⟩ := Subtype.ext (funext q)
      rw [this] at hz'
      rw [← hz'] at x2
      exact c0.ne (rp.symm.trans x2)
    obtain ⟨i, hi⟩ := zn
    have zi : z.1 i ∈ Icc (0 : ℝ) (1 / 2) := ⟨(z.2.1 i).1, (hz i).le⟩
    have lz : lg i (z.1 i) = z := Subtype.ext (by show (Pi.single i (cl (z.1 i)) : Fin k → ℝ) = z.1; rw [cle _ zi]; exact (star_leg z.2 hi).symm)
    refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ i)) ⟨z.1 i, ⟨zi, ?_⟩, ?_⟩
    · show MvPolynomial.eval (e (lg i (z.1 i))).1 r = c; rw [lz, hz']; exact x2
    · show (e (lg i (z.1 i))).1 = x; rw [lz, hz']
  have dis : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)), i ≠ j → Disjoint (L i '' Z i) (L j '' Z j) := fun i _ j _ ne => by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', q⟩
    exact ne (Linj j i s' hs' s hs q).1.symm
  have sum := (ncard_union_sum (fun i => L i '' Z i) Finset.univ (fun i _ => (Zf i).image _) dis).2
  rw [un, sum, Finset.even_sum_iff_even_card_odd, Finset.filter_true_of_mem fun i _ => Zo i, Finset.card_univ, Fintype.card_fin] at sev
  exact sev

end PT4.Spc

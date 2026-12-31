/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Main
public import Library.NamelessSpaces.GroupBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: group marks

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.G

open PU6 (IsPolytope IsFace IsCombIso)

set_option linter.unusedSectionVars false

namespace PL.N1

open PT4.Dm PT4.Syd PT4.Gf

open PT4Fin (Eh hom IsFacet)

open PT4.Jc (Edg edge_facets TopFam)

open PT4.Dma (CF MarkC Mark list_top shE shF)

/-- where a corner of the glued polytope lies, and the action -/
theorem cor_sh {G Q A G0 : Type} [Group G] (q0 : Q) (g : G) (v : G × Qn Q q0 G0) : cor q0 (.inr (sh g v) : Orb G A ⊕ (G × Qn Q q0 G0)) = sh g (cor q0 (.inr v : Orb G A ⊕ (G × Qn Q q0 G0))) := by
  obtain ⟨h, q | a⟩ := v <;> rfl

set_option maxHeartbeats 2000000 in
/--
SOURCE. there is a G-carrier X_y over S with pairwise disjoint lists e_j, j in J, of vertices outside V_0 such that e_hj = h e_j, vertex by vertex, and such that e_j is the list of the vertices of a facet of X_y that is projectively equivalent to F_j(y). (Setting: the data of Theorem thm:A after the reductions of Section ss:red: matrices over K = Q(κ₁), κ₁ a constant coordinate, S closed, G permutes the coordinates, all Φ_j of dimension d-1.)

HAND PROOF. Choose representatives of the orbits of G on J; each j is h j' for exactly one h and one representative j'. Take the base polytope X of `base_data` and one orbit G·v of its vertices. Replace the vertex v of X by this family without the corner u: a linear map takes the facets at u to the facets at v, and after a shear with an invariant regular factor all other forms are positive at the other parts (`shear_ex`). At the vertex gv put g times the piece for the state g⁻¹y. The copy at gv of the facet for j' has at y the shape F_j'(g⁻¹y) = F_gj'(y): this is the facet e_j for j = gj'. An edge that g ≠ 1 turns is not in a piece, since g moves the pieces freely; so it comes from an edge of X, and g is a reflection and an involution there. A facet through both ends of such an edge comes from a facet of X through both ends, and g keeps it. `carrier_of` gives the carrier.
DIFFERENCE TO THE PROOF IN THE TEXT. The text puts the marked facets of different orbits at different vertices v_1, .., v_M of X. The Lean proof joins all of them in one piece and puts it at one orbit of vertices. So the Lean proof does not use the vertices v_i of Lemma lem:base. The statement is the same.

FIDELITY. The dimension is d = D + 1 ≥ 4 and the Φ_j are lists of points of R^D. `GCarrier` is the definition of the text (see `lem_base`). `Basic S`, S non-empty. The hypothesis `hG` asks that the coordinates of gy are regular in y; the text has permutations of coordinates, which is a special case. S closed is not needed and not assumed. `noref` is the condition on reflections of Theorem thm:A, part of the data. Φ_hj = Φ_j is written with the equality `eI` of the lists of names and F_hj(hy) = F_j(y) with a cast. The last clause: the set of e_j is a facet of X_y, and `FaceAs` says that an injective linear map takes the homogeneous coordinates of the vertices of F_j(y) to positive multiples of those of the vertices of e_j, vertex by vertex, and e_j is injective. Points of R^d are lists `Fin d → ℝ`; an isometry acts on them through `pE` (the same list as a point of the Euclidean space). `Real v` is Real(P) for the polytope P with the vertex list v, `Cls v` is M(P), `Cls0 v` is M_0(P), both with the quotient topology, `cl` and `cl0` give the class. O(d) is the group of the linear isometries of R^d. A finite subgroup G of O(d) is an abstract finite group G with an injective homomorphism ρ into this group. -/
theorem lem_marks {D : ℕ} (hd : 4 ≤ D + 1) {G : Type} [Group G] [Finite G] (ρ : G →* (Ed (D + 1) ≃ₗᵢ[ℝ] Ed (D + 1))) (ρi : Function.Injective ρ) {ν : Type} [Finite ν] (S : Set (ν → ℝ)) [MulAction G S]
    (hS : Basic S) (hn : S.Nonempty) (hG : ∀ (g : G) i, Reg (Subtype.val : S → ν → ℝ) fun y => (g • y : S).1 i) (noref : ∀ g, IsMirror (ρ g) → ∀ y : S, g • y ≠ y)
    (κ : ℝ) (j0 : ν) (hj : ∀ x ∈ S, x j0 = κ) (hK : ∀ g (i k : Fin (D + 1)), (ρ g (EuclideanSpace.single k 1)) i ∈ IntermediateField.adjoin ℚ {κ})
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1) (I : J → Type) [∀ j, Finite (I j)] (φ : ∀ j, I j → Fin D → ℝ)
    (F : ∀ j, S → PT4.G.Real (φ j)) (hF : ∀ j i a, Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) a) :
    ∃ (V : Type) (_ : Fintype V) (pm : G →* Equiv.Perm V) (X : S → V → Fin (D + 1) → ℝ) (V0 : Set V) (e : ∀ j, I j → V), GCarrier ρ S pm X V0 ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧ (∀ j i, e j i ∉ V0) ∧
      (∀ h j i, e (h • j) i = pm h (e j (cast (eI h j) i))) ∧ ∀ y j, IsFacet (X y) (Set.range (e j)) ∧ FaceAs (F j y).1 (X y) (e j) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite ν
  obtain ⟨E0, H0, hS⟩ := hS
  have hS : S = PT4.Ari.Basic E0 H0 := hS
  subst hS
  set K := IntermediateField.adjoin ℚ {κ}
  have hK' : ∀ g x, KC K x → KC K (ρ g x) := kc_of ρ K hK
  -- the orbits of the marked faces
  let J0 : Type := Quotient (MulAction.orbitRel G J)
  let mk : J → J0 := Quotient.mk (MulAction.orbitRel G J)
  have mk_s : ∀ (h : G) j, mk (h • j) = mk j := fun h j => Quotient.sound (MulAction.orbitRel_apply.2 ⟨h, rfl⟩)
  have ex : ∀ j, ∃ h : G, h • (mk j).out = j := fun j => by
    have h1 : (MulAction.orbitRel G J) (mk j).out j := Quotient.exact (Quotient.out_eq (mk j))
    obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.1 h1
    exact ⟨h⁻¹, by rw [← hh]; exact inv_smul_smul h j⟩
  choose hh hhj using ex
  have frr : ∀ (a b : G) (j : J), a • j = b • j → a = b := fun a b j h => by
    have : b⁻¹ * a = 1 := free _ j (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 this).symm
  have hhm : ∀ (h : G) j, hh (h • j) = h * hh j := fun h j => by
    refine frr _ _ (mk j).out ?_
    rw [mul_smul, hhj j]
    have := hhj (h • j); rwa [mk_s] at this
  have qI : ∀ j, I j = I (mk j).out := fun j => (congrArg I (hhj j)).symm.trans (eI _ _)
  -- the base polytope of Lemma 3.1
  obtain ⟨N, Q, _, _, _, _, X, H, u, R, cc, hH, Ha, uK, uT, mir, -⟩ := base_data (by omega) ρ ρi K hK' 0
  have Hr : ∀ n a, PT4.Fp.Reg E0 H0 fun _ => H n a := fun n a => reg_K hj (Ha n a)
  have ur : ∀ v a, PT4.Fp.Reg E0 H0 fun _ => u v a := fun v a => reg_K hj (uK v a)
  have Tr : ∀ g i a, PT4.Fp.Reg E0 H0 fun _ => TA (Al ρ) g (Pi.single i 1) a := fun g i a => reg_K hj (by
    have sg : ∀ k, (Pi.single i 1 : EV (D + 2)) k ∈ K := fun k => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    refine Fin.cases (sg 0) (fun k => ?_) a
    exact hK' g (pE (Fin.tail (Pi.single i 1 : EV (D + 2)))) (fun k => sg k.succ) k)
  have ar : ∀ (g : G) i, PT4.Fp.Reg E0 H0 fun y => (g • y).1 i := hG
  -- the prisms and the gluing
  have sf := fun j : J0 => PT4.Hd.same (F j.out)
  obtain ⟨Am, Gm, Φm, _, _, _, x0, l0, Z0, em, T0, Q4, mks, ap⟩ := list_top (D := D) (by omega) hn J0 (fun j => I j.out) (fun j y => (F j.out y).1) (fun j y => (F j.out y).2.1) (fun j => (sf j).2) fun j i a => hF j.out i a
  obtain ⟨G0, K0, _, _, xc, lc, W, C, br, mC⟩ := good_corner (by omega) hn T0 Q4
  obtain ⟨q1, q0, hq⟩ := exists_pair_ne Q
  obtain ⟨Fm, FR, Fr⟩ := frm_ex cc R hH (TA_0 (Al ρ)) (TA_mul (Al ρ)) Hr Tr q0
  obtain ⟨n, nr, ng, k1, k2, l1, b0⟩ := shear_ex R FR ar Hr ur Fr C
  have TF := base_top (by omega) R FR (C.shear nr) br cc hH uT ar Hr ur Fr (fun g v i h => noref g (mir g v i h)) k1 k2 l1 b0
  have : Nontrivial (Qn Q q0 G0) := by obtain ⟨γ, -⟩ := br 0; exact ⟨.inl ⟨q1, hq⟩, .inr γ, Sum.inl_ne_inr⟩
  obtain ⟨y0, hy0⟩ := hn
  set x := tX (A := Empty ⊕ Am) u q0 Fm (fun (y : PT4.Ari.Basic E0 H0) o => shE D (n y) (xc y o)) with hx
  have P := TF.top.pol
  have tb := TF.top.tab
  have p0 := TF.p0
  have CR := carrier_of ρ (Al ρ) (Al_ap ρ) P tb (fun v a => PT4.GConv.reg_mul (PT4.GConv.reg_inv (TF.top.xr v 0) fun y => (p0 y v).ne') (TF.top.xr v a.succ)) TF.top.P1 TF.top.P2.1 TF.top.P3 TF.act TF.xg p0 fun g v e => ?_
  · let eJ : G → ∀ i : J0, I i.out → Orb G (Empty ⊕ Am) ⊕ (G × Qn Q q0 G0) := fun g i a => .inl (g, .inr (em i a))
    have Ec : ∀ (g : G) (i i' : J0) (_ : i = i') (A : Type) (p1 : A = I i.out) (p2 : A = I i'.out) (a : A), eJ g i (cast p1 a) = eJ g i' (cast p2 a) := by rintro g i _ rfl A p1 p2 a; rfl
    have fE : ∀ k y, IsFacet (pt (x y)) {a | tZ X q0 W k a} := fun k y => (facet_iff (P y) (p0 y) (tb y) _).2 ⟨k, rfl⟩
    have ml := fun j => (mC _ _ _ (mks j)).shear n
    have mf : ∀ g i y, FaceAs (F i.out (g⁻¹ • y)).1 (pt (x y)) (eJ g i) := fun g i y =>
      mark_face FR (ml i) (fun y => pt (x y)) (eV := Sum.inl) Sum.inl_injective (fun y b => p0 y (.inl b)) (fun y b => pt_ch (p0 y) (.inl b)) (fun k hk y => by
        have h1 := (fE k y).1
        have h2 : {a | tZ X q0 W k a} = Sum.inl '' {a | tZ X q0 W k (.inl a)} := by
          ext a; constructor
          · intro h; rcases a with a | v; exacts [⟨a, h, rfl⟩, absurd h (hk v)]
          · rintro ⟨a, h, rfl⟩; exact h
        rwa [h2] at h1) g y
    have ff : ∀ g i y, IsFacet (pt (x y)) (Set.range (eJ g i)) := fun g i y => by
      obtain ⟨k, hk⟩ := (ml i).fac
      have h1 := fE (.inr (g, k)) y
      have h2 : {a | tZ X q0 W (.inr (g, k)) a} = Set.range (eJ g i) := by
        ext a; constructor
        · intro h
          rcases a with ⟨g', a⟩ | ⟨g', q | a⟩
          · obtain ⟨o, ho⟩ := (hk _).1 h.2
            have h3 : g' = g := h.1
            exact ⟨o, by rw [h3, show a = _ from Sum.inl.inj ho]; rfl⟩
          · exact h.elim
          · obtain ⟨o, ho⟩ := (hk _).1 h.2; exact (Sum.inr_ne_inl ho).elim
        · rintro ⟨o, rfl⟩; exact ⟨rfl, (hk _).2 ⟨o, rfl⟩⟩
      rwa [h2] at h1
    refine ⟨_, inferInstance, avH, fun y => pt (x y), Set.range Sum.inr, fun j a => eJ (hh j) (mk j) (cast (qI j) a), CR, fun j j' ne => ?_, fun j i => ?_, fun h j a => ?_, fun y j => ⟨?_, ?_⟩⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨a, rfl⟩ ⟨a', h⟩
      have h1 := Sum.inl.inj h
      have h2 : hh j' = hh j := congrArg Prod.fst h1
      have h3 : em (mk j') (cast (qI j') a') = em (mk j) (cast (qI j) a) := Sum.inr.inj (congrArg Prod.snd h1)
      have h4 : mk j' = mk j := by
        by_contra q
        exact Set.disjoint_left.1 (ap _ _ q) ⟨_, rfl⟩ ⟨_, h3.symm⟩
      exact ne (by rw [← hhj j, ← hhj j', h2, h4])
    · rintro ⟨v, h⟩; exact Sum.inr_ne_inl h
    · show eJ (hh (h • j)) (mk (h • j)) (cast _ a) = _
      rw [hhm, Ec _ _ _ (mk_s h j) _ _ ((eI h j).trans (qI j)) a]
      show eJ (h * hh j) (mk j) (cast _ a) = av h (eJ (hh j) (mk j) (cast _ (cast _ a)))
      rw [cast_cast]; rfl
    · have h1 := ff (hh j) (mk j) y
      have h2 : Set.range (fun a => eJ (hh j) (mk j) (cast (qI j) a)) = Set.range (eJ (hh j) (mk j)) := by
        ext b; constructor
        · rintro ⟨a, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨a, rfl⟩; exact ⟨cast (qI j).symm a, by show eJ (hh j) (mk j) (cast _ (cast _ a)) = _; rw [cast_cast]; rfl⟩
      rwa [← h2] at h1
    · have key : ∀ (h : G) (i j : J) (q : h • i = j) (y) (p : I j = I i) (E : I i → _), FaceAs (F i (h⁻¹ • y)).1 (pt (x y)) E → FaceAs (F j y).1 (pt (x y)) fun a => E (cast p a) := by
        rintro h i _ rfl y p E H
        exact faceAs_cast p rfl (fun a b => by have := eF h i (h⁻¹ • y) a b; rwa [smul_inv_smul] at this) H
      exact key _ _ _ (hhj j) _ _ _ (mf _ _ _)
  · have ef := edge_facets (P ⟨y0, hy0⟩) (g := .inr v) (g' := .inr (sh g v)) (by simp only [tb]; exact TF.top.P1 v) (fun k => e.1 (Sum.inr.inj k)) (by simp only [tb]; exact e.2)
    simp only [tb, ne_eq] at ef
    obtain ⟨v', i, q⟩ := nf_edge (by omega) (C.shear nr) ⟨y0, hy0⟩ cc e ef
    refine ⟨mir g v' i q, turn_two cc q, fun f h1 h2 => ?_⟩
    rcases f with m | p
    · obtain ⟨a, h3⟩ := tz_cor X q0 W h1
      obtain ⟨b, h4⟩ := tz_cor X q0 W h2
      rw [cor_sh] at h4
      have h5 := h3.trans h4.symm
      rw [cc] at h4
      obtain rfl : a = b := X.lj h5
      show (.inl (g • m) : N ⊕ Orb G K0) = .inl m
      rw [← h3, h4, h3]
    · obtain ⟨g', c | c⟩ := v
      · exact h1.elim
      · have h3 : g' = p.1 := h1.1
        have h4 : g * g' = p.1 := h2.1
        have g1 : g = 1 := mul_eq_right.1 (h4.trans h3.symm)
        have h5 : (g', (Sum.inr c : Qn Q q0 G0)) = sh g (g', .inr c) := Prod.ext (by show g' = g * g'; rw [g1, one_mul]) rfl
        exact absurd h5 e.1

end PL.N1

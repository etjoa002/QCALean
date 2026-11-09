/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Qudit.Unitary
import LocalAlgebrasLean.Qudit.Site

/-!
# Matrix product operators on a ring, and Theorem A

Milestone U2 of the qudit programme (Part II). A matrix product operator on the ring `ZMod N`
consists of finite bond sets `Bond x`, the bond of the edge from `x - 1` to `x`, and of tensors
`tensor x i j`, matrices from `Bond x` to `Bond (x + 1)`; its operator has the entries
`Σ_b ∏_x tensor x (s x) (s' x) (b x) (b (x + 1))` (U2, Definition 3). With the same tensor at
every site it is the uniform matrix product operator of that tensor (U3.3, Definition 3).
Relabelling the letters and the bond of a uniform matrix product operator by bijections transports
its operator by the induced bijection of configurations (`toMatrix_uniformRingMPO_relabel`);
MPUQCALean uses this to pass to TNLean's `Fin`-indexed tensors.

On a ring of at least three sites, for operators `F x i` local to the three sites
`{x - 1, x, x + 1}`, the entries `(s, a) ↦ (F 0 (a 0) ⋯ F (N - 1) (a (N - 1))) s s₀` form a matrix
product operator with bond at most `|σ x|² |σ (x + 1)|²` on the edge from `x` to `x + 1`
(U2, Theorem 4): each `F x i` is expanded
in the matrix units of `x - 1` and `x + 1` (LocalAlgebrasLean L9, Lemma 4), the product is
multiplied out, and the entry of each term is a product over the sites (L9, Proposition 3). The
same holds for the product taken in the order of any enumeration of the sites (U3.3, Lemma 7),
and U2's Theorem 4 is the case of the enumeration `0, 1, …, N - 1`.
Here `T_U(b) = U* b U` is `unitaryAut U` (Heisenberg picture), so `T_U⁻¹(b) = U b U*`.
Theorem A follows: a unitary whose automorphism is locality preserving with neighbourhood
`O ↦ O + {-1, 0, 1}` is a matrix product operator with these bonds, since `U s a` is proportional
to the entry at `(s, s₀)` of `∏ₓ T_U⁻¹ (E^x_{a_x, a₀_x})` (U2, Lemma 5 and Theorem 6), and for a
uniform alphabet of `d` letters the bond is at most `d ^ 4` for every ring of at least three
sites (U2, Corollary 7).

Theorem A is the one-dimensional, range-one case of the implication "quantum cellular automaton
⇒ tensor network unitary" of Piroli and Cirac (Phys. Rev. Lett. 125 (2020) 190402,
arXiv:2007.15371, Theorem 1, i ⇒ iii), here by a direct route without their Choi state. U2's Lemma
5 (the direct identity) is `list_prod_unitaryAut_symm_siteUnit_apply`, for the product in the
order of any enumeration of the sites.

In the lecture notes (`docs/lecture-notes/qudit-mpo.tex`), U2's Lemma 5 is identity (4.1), U2's
Definition 3 is Definition 4.10, U2's Theorem 4 is Theorem 4.11, U2's Theorem 6 is Theorem 4.12
and U2's Corollary 7 is Corollary 4.13.

## Main definitions and results

* `QCALean.Qudit.RingMPO`, `RingMPO.toMatrix`, `RingMPO.toMatrix_apply`, `RingMPO.bondDim`
  (U2, Definition 3)
* `QCALean.Qudit.uniformRingMPO` (U3.3, Definition 3), `toMatrix_uniformRingMPO_relabel`
* `QCALean.Qudit.exists_ringMPO_of_prod_list` (U3.3, Lemma 7), with the explicit construction
  `prodMPOOf` and `prodMPOOf_toMatrix_apply`
* `QCALean.Qudit.exists_ringMPO_of_prod` (U2, Theorem 4)
* `QCALean.Qudit.list_prod_unitaryAut_symm_siteUnit_apply` (U2, Lemma 5)
* `QCALean.Qudit.exists_ringMPO_of_isLocal` (U2, Theorem 6, Theorem A)
* `QCALean.Qudit.exists_ringMPO_of_isLocal_uniform` (U2, Corollary 7)
* The construction of U2's Theorem 4: `prodMPO`, the case of `prodMPOOf` for the enumeration
  `0, 1, …, N - 1`, with its bonds `ProdBond` and the contributors' choices `ProdChoice`,
  `prodBondEquiv`, `card_prodBond_le`, `prodMPO_bondDim_le`; the remaining `prod…` declarations,
  `ringSiteEquiv`, `triple_ne` and `exists_expansion_triple` are steps of its proof, with no
  promise of stability. `singleton_add_neg_triple` computes the neighbourhood of Theorem A's
  inverse.
-/

noncomputable section

namespace QCALean.Qudit

open LocalAlgebrasLean LocalAlgebrasLean.Qudit QCALean.Net
open scoped Pointwise Matrix.Norms.L2Operator

universe u v

section MPO

variable {N : ℕ} [NeZero N]

/-- U2, Definition 3: a matrix product operator on the ring `ZMod N` with site-dependent tensors:
at the site `x`, for letters `i j`, a matrix from the bond `Bond x` (the edge `x - 1 → x`) to
`Bond (x + 1)` (the edge `x → x + 1`). -/
structure RingMPO (σ : ZMod N → Type u) where
  /-- The bond of the edge from `x - 1` to `x`. -/
  Bond : ZMod N → Type u
  [fintype : ∀ x, Fintype (Bond x)]
  [decEq : ∀ x, DecidableEq (Bond x)]
  /-- The tensor at the site `x`: for letters `i j`, a matrix from `Bond x` to `Bond (x + 1)`. -/
  tensor : (x : ZMod N) → σ x → σ x → Matrix (Bond x) (Bond (x + 1)) ℂ

attribute [instance] RingMPO.fintype RingMPO.decEq

variable {σ : ZMod N → Type u} [∀ x, Fintype (σ x)] [∀ x, DecidableEq (σ x)]

/-- U2, Definition 3: the operator of a matrix product operator, the sum over bond assignments of
the products of tensor entries around the ring,
`O_A(s, s') = Σ_b ∏_x A_x(s_x, s'_x)(b_x, b_{x+1})`. On paper this is the trace of the product
of the matrices around the ring; that form is not stated here, since `Bond N` and `Bond 0` agree
only up to the equation `(N - 1) + 1 = 0`. -/
def RingMPO.toMatrix (A : RingMPO σ) : QuditAlgebra σ :=
  Matrix.of fun s s' =>
    ∑ b : (x : ZMod N) → A.Bond x, ∏ x, A.tensor x (s x) (s' x) (b x) (b (x + 1))

omit [∀ x, Fintype (σ x)] [∀ x, DecidableEq (σ x)] in
/-- The entry of `A.toMatrix` at `(s, s')` is the sum over bond assignments `b` of
`∏_x A.tensor x (s x) (s' x) (b x) (b (x + 1))`. -/
theorem RingMPO.toMatrix_apply (A : RingMPO σ) (s s' : Config σ) :
    A.toMatrix s s' =
      ∑ b : (x : ZMod N) → A.Bond x, ∏ x, A.tensor x (s x) (s' x) (b x) (b (x + 1)) := rfl

/-- U2, Definition 3: the bond dimension of the edge from `x` to `x + 1`. -/
def RingMPO.bondDim (A : RingMPO σ) (x : ZMod N) : ℕ := Fintype.card (A.Bond (x + 1))

/-! ### Uniform matrix product operators -/

/-- U3.3, Definition 3: the uniform matrix product operator on `ZMod M` with the tensor `B` at
every site. MPUQCALean's `MPOTensor.toRingMPO` is defined as this, and shows that it agrees with
TNLean's periodic operator. -/
def uniformRingMPO {β : Type u} {D : Type u} [Fintype D] [DecidableEq D] (M : ℕ) [NeZero M]
    (B : β → β → Matrix D D ℂ) : RingMPO (fun _ : ZMod M => β) where
  Bond _ := D
  tensor _ i j := B i j

/-- Relabelling the letters by `ep` and the bond by `eb` transports the operator of a uniform
matrix product operator by the induced bijection of configurations. -/
theorem toMatrix_uniformRingMPO_relabel {β D : Type u} {β' D' : Type v}
    [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']
    (M : ℕ) [NeZero M] (ep : β ≃ β') (eb : D ≃ D') (B : β → β → Matrix D D ℂ) :
    (uniformRingMPO M fun i j => Matrix.reindex eb eb (B (ep.symm i) (ep.symm j))).toMatrix =
      Matrix.reindex (Equiv.piCongrRight fun _ => ep) (Equiv.piCongrRight fun _ => ep)
        (uniformRingMPO M B).toMatrix := by
  ext s s'
  simp only [RingMPO.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => eb.symm) _ _ fun b => ?_
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [uniformRingMPO, Equiv.piCongrRight]

/-! ### The product lemma -/

/-- The bond of the construction at the edge from `z - 1` to `z`: the label of the matrix unit of
`z` contributed by `z - 1`, and the label of the matrix unit of `z - 1` contributed by `z`. This is
the swap of U3.3's pair `(α', β')`, where `α'` labels the unit of `z - 1` contributed by `z` and
`β'` the unit of `z` contributed by `z - 1`. -/
abbrev ProdBond (σ : ZMod N → Type u) (z : ZMod N) : Type u :=
  (σ z × σ z) × (σ (z - 1) × σ (z - 1))

/-- The labels chosen by the contributor `y`: of its matrix units at `y - 1` and at `y + 1`. -/
abbrev ProdChoice (σ : ZMod N → Type u) (y : ZMod N) : Type u :=
  (σ (y - 1) × σ (y - 1)) × (σ (y + 1) × σ (y + 1))

/-- The choices of the contributors from the bond labels, `y ↦ ((b y).2, (b (y + 1)).1)`. -/
def prodBondEquiv : ((z : ZMod N) → ProdBond σ z) ≃ ((y : ZMod N) → ProdChoice σ y) where
  toFun b y := ((b y).2, (b (y + 1)).1)
  invFun c z := (Equiv.piCongrLeft (fun w => σ w × σ w) (Equiv.addRight (1 : ZMod N))
    (fun y => (c y).2) z, (c z).1)
  left_inv b := by
    funext z
    refine Prod.ext ?_ rfl
    have h : (fun y => (b (y + 1)).1) =
        (Equiv.piCongrLeft (fun w => σ w × σ w) (Equiv.addRight (1 : ZMod N))).symm
          (fun w => (b w).1) := by
      funext y
      rw [Equiv.piCongrLeft_symm_apply]
      rfl
    change (Equiv.piCongrLeft (fun w => σ w × σ w) (Equiv.addRight (1 : ZMod N))
      (fun y => (b (y + 1)).1)) z = (b z).1
    rw [h, Equiv.apply_symm_apply]
  right_inv c := by
    funext y
    refine Prod.ext rfl ?_
    exact Equiv.piCongrLeft_apply_apply (fun w => σ w × σ w) (Equiv.addRight (1 : ZMod N))
      (fun y => (c y).2) y

/-- The sites `0, 1, …, N - 1` of the ring in the order of their representatives. -/
def ringSiteEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N :=
  Equiv.ofBijective (fun k => (k.val : ZMod N))
    ⟨fun k k' h => Fin.ext (by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt k.isLt, ZMod.val_natCast_of_lt k'.isLt] at this),
      fun y => ⟨⟨y.val, ZMod.val_lt y⟩, ZMod.natCast_zmod_val y⟩⟩

/-- The site of the representative `k`. -/
theorem ringSiteEquiv_apply (k : Fin N) : ringSiteEquiv N k = (k.val : ZMod N) := rfl

/-- The enumeration `0, 1, …, N - 1` has no repetitions. -/
theorem nodup_ofFn_ringSiteEquiv (N : ℕ) [NeZero N] : (List.ofFn (ringSiteEquiv N)).Nodup :=
  List.nodup_ofFn.mpr (ringSiteEquiv N).injective

/-- The enumeration `0, 1, …, N - 1` contains every site. -/
theorem mem_ofFn_ringSiteEquiv (y : ZMod N) : y ∈ List.ofFn (ringSiteEquiv N) :=
  (List.mem_ofFn' _ _).mpr ⟨(ringSiteEquiv N).symm y, Equiv.apply_symm_apply _ _⟩

/-- A list over the representatives `0, 1, …, N - 1` is a list over the enumeration
`ringSiteEquiv`. -/
theorem map_range_eq_map_ofFn_ringSiteEquiv {β : Type*} (g : ZMod N → β) :
    ((List.range N).map fun k : ℕ => g (k : ZMod N)) = (List.ofFn (ringSiteEquiv N)).map g := by
  rw [map_range_eq_ofFn, List.map_ofFn]
  rfl

/-- The three factors contributed by the site `y`: the matrix unit at `y - 1` (`inl`), the matrix
unit at `y + 1` (`inr ∘ inl`) and the coefficient at `y` (`inr ∘ inr`); this is the site of each.
`prodFactor` gives the factors of a term of the expansion, `prodLocalFactor` the same factors read
off from the two bonds at a site; `map_prodLocalFactor_of` identifies them. -/
def prodFactorSite : ZMod N ⊕ ZMod N ⊕ ZMod N → ZMod N
  | .inl y => y - 1
  | .inr (.inl y) => y + 1
  | .inr (.inr y) => y

/-- The factors of the term of the bond assignment `b`. -/
def prodFactor (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ) (a : Config σ)
    (b : (z : ZMod N) → ProdBond σ z) : ZMod N ⊕ ZMod N ⊕ ZMod N → QuditAlgebra σ
  | .inl y => siteUnit (y - 1) (b y).2.1 (b y).2.2
  | .inr (.inl y) => siteUnit (y + 1) (b (y + 1)).1.1 (b (y + 1)).1.2
  | .inr (.inr y) => C y (a y) ((b y).2, (b (y + 1)).1)

/-- The factors at the site `z`, read off from the bonds `β` of the edge into `z` and `β'` of the
edge out of `z`, and the letter `j` of `z`. -/
def prodLocalFactor (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ) (z : ZMod N)
    (β : ProdBond σ z) (β' : ProdBond σ (z + 1)) (j : σ z) :
    ZMod N ⊕ ZMod N ⊕ ZMod N → QuditAlgebra σ
  | .inl _ => siteUnit (z + 1 - 1) β'.2.1 β'.2.2
  | .inr (.inl _) => siteUnit z β.1.1 β.1.2
  | .inr (.inr _) => C z j (β.2, β'.1)

/-- The `3 N` factors of the expansion in the order of the contributors listed in `l`. -/
def prodFactorListOf (l : List (ZMod N)) : List (ZMod N ⊕ ZMod N ⊕ ZMod N) :=
  (l.map fun y => [.inl y, .inr (.inl y), .inr (.inr y)]).flatten

/-- The tensors of the construction of U3.3, Lemma 7 for the enumeration `l`: at the site `z`, the
entry at `(i, s₀ z)` of the product of the site parts of the factors at `z`, in the order of `l`.
The bond `ProdBond σ z` is (the unit of `z` from `z - 1`, the unit of `z - 1` from `z`), the swap
of U3.3's pair `(α', β')`. -/
def prodMPOOf (l : List (ZMod N)) (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ)
    (s₀ : Config σ) : RingMPO σ where
  Bond := ProdBond σ
  tensor z i j := Matrix.of fun β β' =>
    (((prodFactorListOf l).filter fun p => prodFactorSite p = z).map fun p =>
      sitePart s₀ z (prodLocalFactor C z β β' j p)).prod i (s₀ z)

/-- The tensors of the construction of U2, Theorem 4: the specialisation of `prodMPOOf` to the
order `0, 1, …, N - 1`. -/
def prodMPO (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ) (s₀ : Config σ) :
    RingMPO σ :=
  prodMPOOf (List.ofFn (ringSiteEquiv N)) C s₀

omit [NeZero N] [∀ x, DecidableEq (σ x)] in
/-- The bond `ProdBond σ (x + 1)` has at most `|σ x|² |σ (x + 1)|²` labels (the proof shows
equality). -/
theorem card_prodBond_le (x : ZMod N) :
    Fintype.card (ProdBond σ (x + 1)) ≤
      Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 := by
  have h : Fintype.card (σ (x + 1 - 1)) = Fintype.card (σ x) :=
    congrArg (fun w => Fintype.card (σ w)) (add_sub_cancel_right x 1)
  change Fintype.card ((σ (x + 1) × σ (x + 1)) × (σ (x + 1 - 1) × σ (x + 1 - 1))) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, h]
  exact le_of_eq (by ring)

omit [NeZero N] in
/-- The bond dimension of the construction is at most `|σ x|² |σ (x+1)|²`. -/
theorem prodMPOOf_bondDim_le (l : List (ZMod N))
    (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ) (s₀ : Config σ) (x : ZMod N) :
    (prodMPOOf l C s₀).bondDim x ≤ Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 :=
  card_prodBond_le x

/-- The bond dimension of the construction is at most `|σ x|² |σ (x+1)|²`. -/
theorem prodMPO_bondDim_le (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ)
    (s₀ : Config σ) (x : ZMod N) :
    (prodMPO C s₀).bondDim x ≤ Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 :=
  prodMPOOf_bondDim_le _ C s₀ x

omit [NeZero N] [∀ x, Fintype (σ x)] in
/-- The factors at the site `z` read off from the bonds are those of the term. -/
theorem map_prodLocalFactor_of (l : List (ZMod N))
    (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ)
    (s₀ a : Config σ) (b : (z : ZMod N) → ProdBond σ z) (z : ZMod N) :
    (((prodFactorListOf l).filter fun p => prodFactorSite p = z).map fun p =>
      sitePart s₀ z (prodLocalFactor C z (b z) (b (z + 1)) (a z) p)) =
    (((prodFactorListOf l).filter fun p => prodFactorSite p = z).map fun p =>
      sitePart s₀ z (prodFactor C a b p)) := by
  refine List.map_congr_left fun p hp => ?_
  have hz : prodFactorSite p = z := of_decide_eq_true (List.mem_filter.mp hp).2
  rcases p with y | y | y
  · change y - 1 = z at hz
    subst hz
    exact congrArg (fun w => sitePart s₀ (y - 1) (siteUnit (w - 1) (b w).2.1 (b w).2.2))
      (sub_add_cancel y 1)
  · change y + 1 = z at hz
    subst hz
    rfl
  · change y = z at hz
    subst hz
    rfl

/-- The product of the three factors of each contributor is the product of the factor list. -/
theorem prod_prodFactorListOf (l : List (ZMod N))
    (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ)
    (a : Config σ) (b : (z : ZMod N) → ProdBond σ z) :
    (l.map fun y =>
      siteUnit (y - 1) (prodBondEquiv b y).1.1 (prodBondEquiv b y).1.2 *
        (siteUnit (y + 1) (prodBondEquiv b y).2.1 (prodBondEquiv b y).2.2 *
          C y (a y) (prodBondEquiv b y))).prod =
      ((prodFactorListOf l).map (prodFactor C a b)).prod := by
  rw [prodFactorListOf, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp [prodFactor, prodBondEquiv]

/-- U3.3, Lemma 7, the explicit form: for coefficients `C x i c` local to `x` and an enumeration
`l` of the sites, the operator of `prodMPOOf l C s₀` has the entries at `(s, a)` of the product,
in the order of `l`, of the expansions `∑_c E^{x-1}_{c.1} E^{x+1}_{c.2} C x (a x) c`. -/
theorem prodMPOOf_toMatrix_apply (l : List (ZMod N)) (hl : l.Nodup) (hall : ∀ y, y ∈ l)
    (C : (x : ZMod N) → σ x → ProdChoice σ x → QuditAlgebra σ)
    (hC : ∀ x i c, C x i c ∈ quditNet σ {x}) (s₀ s a : Config σ) :
    (prodMPOOf l C s₀).toMatrix s a =
      (l.map fun x => ∑ c : ProdChoice σ x, siteUnit (x - 1) c.1.1 c.1.2 *
          (siteUnit (x + 1) c.2.1 c.2.2 * C x (a x) c)).prod s s₀ := by
  set e : Fin l.length ≃ ZMod N := List.Nodup.getEquivOfForallMemList l hl hall with he
  -- the factors of every term are local to their sites
  have hloc : ∀ b, ∀ p ∈ prodFactorListOf l,
      prodFactor C a b p ∈ quditNet σ {prodFactorSite p} := by
    intro b p _
    rcases p with y | y | y
    · exact mem_localAlgebra.mpr (isLocal_siteUnit _ _ _)
    · exact mem_localAlgebra.mpr (isLocal_siteUnit _ _ _)
    · exact hC _ _ _
  -- the list as the list of its entries
  have hofFn : ∀ {β : Type u} (g : ZMod N → β), l.map g = List.ofFn fun k => g (e k) := by
    intro β g
    rw [← List.ofFn_getElem_eq_map]
    rfl
  rw [hofFn, list_prod_ofFn_sum (S := fun k => ProdChoice σ (e k)),
    ← ((prodBondEquiv (σ := σ)).trans
      (Equiv.piCongrLeft (ProdChoice σ) e).symm).sum_comp,
    Matrix.sum_apply, RingMPO.toMatrix_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : ∀ k, ((prodBondEquiv (σ := σ)).trans (Equiv.piCongrLeft (ProdChoice σ) e).symm) b k =
      prodBondEquiv b (e k) := fun k => rfl
  simp only [hb]
  rw [← hofFn (fun y => siteUnit (y - 1) (prodBondEquiv b y).1.1 (prodBondEquiv b y).1.2 *
        (siteUnit (y + 1) (prodBondEquiv b y).2.1 (prodBondEquiv b y).2.2 *
          C y (a y) (prodBondEquiv b y))), prod_prodFactorListOf l C a b,
    list_prod_apply_of_mem_site _ prodFactorSite _ (hloc b) s₀ s s₀]
  refine Finset.prod_congr rfl fun z _ => ?_
  change (((prodFactorListOf l).filter fun p => prodFactorSite p = z).map fun p =>
      sitePart s₀ z (prodLocalFactor C z (b z) (b (z + 1)) (a z) p)).prod (s z) (s₀ z) = _
  rw [map_prodLocalFactor_of l C s₀ a b z]

/-- The factors among the three of the contributor `y` that act at the site `z`. -/
def prodFactorsAt (z y : ZMod N) : List (ZMod N ⊕ ZMod N ⊕ ZMod N) :=
  (if y - 1 = z then [.inl y] else []) ++ (if y + 1 = z then [.inr (.inl y)] else []) ++
    (if y = z then [.inr (.inr y)] else [])

omit [NeZero N] [∀ x, Fintype (σ x)] [∀ x, DecidableEq (σ x)] in
/-- The factors at the site `z`, grouped by their contributors in the order of `l`. -/
theorem filter_prodFactorListOf (l : List (ZMod N)) (z : ZMod N) :
    ((prodFactorListOf l).filter fun p => prodFactorSite p = z) =
      (l.map (prodFactorsAt z)).flatten := by
  rw [prodFactorListOf, List.filter_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp_apply, List.filter_cons, List.filter_nil, prodFactorSite,
    prodFactorsAt]
  split_ifs <;> simp_all

omit [NeZero N] in
/-- On a ring of at least three sites the sites `x - 1, x, x + 1` are pairwise distinct, and
`x + 2` and `x - 2` differ from `x`. -/
theorem triple_ne (hN : 3 ≤ N) (x : ZMod N) :
    x - 1 ≠ x ∧ x + 1 ≠ x ∧ x + 1 ≠ x - 1 ∧ x + 1 + 1 ≠ x ∧ x - 1 - 1 ≠ x := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨by omega⟩
    exact one_ne_zero
  have h2 : (2 : ZMod N) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  exact ⟨fun h => h1 (by linear_combination -h), fun h => h1 (by linear_combination h),
    fun h => h2 (by linear_combination h), fun h => h2 (by linear_combination h),
    fun h => h2 (by linear_combination -h)⟩

/-- The expansion of an operator local to `{x - 1, x, x + 1}` in the matrix units of `x - 1` and
`x + 1`, with coefficients local to `x` (U2, Theorem 4, first step). -/
theorem exists_expansion_triple (hN : 3 ≤ N) {x : ZMod N} {X : QuditAlgebra σ}
    (hX : X ∈ quditNet σ {x - 1, x, x + 1}) :
    ∃ C : ProdChoice σ x → QuditAlgebra σ, (∀ c, C c ∈ quditNet σ {x}) ∧
      X = ∑ c : ProdChoice σ x, siteUnit (x - 1) c.1.1 c.1.2 *
        (siteUnit (x + 1) c.2.1 c.2.2 * C c) := by
  obtain ⟨hd1, hd2, hd3, -, -⟩ := triple_ne hN x
  have hx1 : x - 1 ∉ ({x, x + 1} : Set (ZMod N)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hd1, hd3.symm⟩
  have hx2 : x + 1 ∉ ({x} : Set (ZMod N)) := fun h => hd2 (Set.mem_singleton_iff.mp h)
  obtain ⟨G, hG, hFG⟩ := exists_expansion_siteUnit hx1 hX
  have hG' : ∀ k l, G k l ∈ quditNet σ (insert (x + 1) {x}) := fun k l => by
    rw [Set.pair_comm]; exact hG k l
  choose C hC hGC using fun k l => exists_expansion_siteUnit hx2 (hG' k l)
  refine ⟨fun c => C c.1.1 c.1.2 c.2.1 c.2.2, fun c => hC _ _ _ _, ?_⟩
  rw [hFG]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hGC k l]
  simp only [Finset.mul_sum]

/-- U3.3, Lemma 7: for `N ≥ 3`, operators `F x i` local to `{x - 1, x, x + 1}`, a configuration
`s₀` and a list `l` of the sites without repetition containing every site, there is a matrix
product operator `A` with `A.toMatrix s a = (∏_{x in the order of l} F x (a x)) s s₀` and bond at
most `|σ x|² |σ (x + 1)|²` on the edge `x → x + 1`. -/
theorem exists_ringMPO_of_prod_list (hN : 3 ≤ N) (F : (x : ZMod N) → σ x → QuditAlgebra σ)
    (hF : ∀ x i, F x i ∈ quditNet σ {x - 1, x, x + 1}) (s₀ : Config σ) (l : List (ZMod N))
    (hl : l.Nodup) (hall : ∀ y, y ∈ l) :
    ∃ A : RingMPO σ,
      (∀ s a, A.toMatrix s a = (l.map fun x => F x (a x)).prod s s₀) ∧
      ∀ x, A.bondDim x ≤ Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 := by
  choose C hC hFC using fun x i => exists_expansion_triple hN (hF x i)
  refine ⟨prodMPOOf l C s₀, fun s a => ?_, prodMPOOf_bondDim_le l C s₀⟩
  rw [prodMPOOf_toMatrix_apply l hl hall C hC s₀ s a]
  simp only [hFC]

/-- U2, Theorem 4 (products of three-site operators): for operators `F x i`, local to
`{x - 1, x, x + 1}` for every letter `i` of the site `x`, and a reference configuration `s₀`, the
entries `(s, a) ↦ (∏_x F x (a x)) s s₀`, the product taken in the order of `ZMod.val`, form a
matrix product operator with bond at most `|σ x|² |σ (x+1)|²` on the edge `x → x + 1`. -/
theorem exists_ringMPO_of_prod (hN : 3 ≤ N) (F : (x : ZMod N) → σ x → QuditAlgebra σ)
    (hF : ∀ x i, F x i ∈ quditNet σ {x - 1, x, x + 1}) (s₀ : Config σ) :
    ∃ A : RingMPO σ,
      (∀ s a,
        A.toMatrix s a = ((List.range N).map fun k : ℕ => F (k : ZMod N) (a k)).prod s s₀) ∧
      ∀ x, A.bondDim x ≤ Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 := by
  obtain ⟨A, hA, hdim⟩ := exists_ringMPO_of_prod_list hN F hF s₀ _ (nodup_ofFn_ringSiteEquiv N)
    mem_ofFn_ringSiteEquiv
  refine ⟨A, fun s a => ?_, hdim⟩
  rw [hA, map_range_eq_map_ofFn_ringSiteEquiv fun x => F x (a x)]

/-! ### Theorem A -/

omit [NeZero N] in
/-- The transposed neighbourhood of a site for `K = {-1, 0, 1}` is its two neighbours and itself. -/
theorem singleton_add_neg_triple (x : ZMod N) :
    ({x} : Set (ZMod N)) + -({-1, 0, 1} : Set (ZMod N)) = {x - 1, x, x + 1} := by
  ext y
  simp only [Set.singleton_add, Set.mem_image, Set.mem_neg, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with h | h | h
    · right; right; rw [neg_eq_iff_eq_neg.mp h, neg_neg]
    · right; left; rw [neg_eq_zero.mp h, add_zero]
    · left; rw [neg_eq_iff_eq_neg.mp h, sub_eq_add_neg]
  · rintro (h | h | h)
    · exact ⟨-1, Or.inr (Or.inr (neg_neg 1)), by rw [h, sub_eq_add_neg]⟩
    · exact ⟨0, Or.inr (Or.inl neg_zero), by rw [h, add_zero]⟩
    · exact ⟨1, Or.inl rfl, h.symm⟩

/-- U2, Lemma 5 (the direct identity), for the product in the order of any enumeration `l` of the
sites: `U(s, a) conj (U(s₀, a₀))` is the entry at `(s, s₀)` of the product of the
`U E^x_{a_x, a₀_x} U*`, since that product is `U |a⟩⟨a₀| U*`. -/
theorem list_prod_unitaryAut_symm_siteUnit_apply (U : unitary (QuditAlgebra σ))
    {l : List (ZMod N)} (hl : l.Nodup) (hall : ∀ y, y ∈ l) (s a s₀ a₀ : Config σ) :
    (l.map fun x => (unitaryAut U).symm (siteUnit x (a x) (a₀ x))).prod s s₀ =
      (U : QuditAlgebra σ) s a * star ((U : QuditAlgebra σ) s₀ a₀) := by
  have hl' : l.map (fun x => (unitaryAut U).symm (siteUnit x (a x) (a₀ x))) =
      (l.map fun y => siteUnit y (a y) (a₀ y)).map (unitaryAut U).symm := by
    rw [List.map_map]; rfl
  rw [hl', ← map_list_prod, list_prod_siteUnit hl hall, unitaryAut_symm_apply, Matrix.mul_apply,
    Finset.sum_eq_single a₀ (fun j _ hj => by rw [Matrix.mul_single_apply_of_ne (hbj := hj),
      zero_mul]) (by simp), Matrix.mul_single_apply_same, mul_one, Matrix.star_apply]

/-- U2, Theorem 6 (**Theorem A**): a unitary on a ring of at least three sites whose automorphism
is locality preserving with neighbourhood `O ↦ O + {-1, 0, 1}` is a matrix product operator with
bond at most `|σ x|² |σ (x+1)|²` on the edge `x → x + 1`. This is the one-dimensional, range-one
case of Piroli and Cirac's "quantum cellular automaton ⇒ tensor network unitary"
(arXiv:2007.15371, Theorem 1, i ⇒ iii). -/
theorem exists_ringMPO_of_isLocal (hN : 3 ≤ N) (U : unitary (QuditAlgebra σ))
    (hU : ∀ O, (quditNet σ O).map (unitaryAut U).toStarAlgHom ≤
      quditNet σ (O + ({-1, 0, 1} : Set (ZMod N)))) :
    ∃ A : RingMPO σ, A.toMatrix = (U : QuditAlgebra σ) ∧
      ∀ x, A.bondDim x ≤ Fintype.card (σ x) ^ 2 * Fintype.card (σ (x + 1)) ^ 2 := by
  -- with an empty alphabet there are no configurations and every matrix is zero
  rcases isEmpty_or_nonempty (Config σ) with hE | ⟨⟨s₁⟩⟩
  · refine ⟨⟨ProdBond σ, fun _ _ _ => 0⟩, ?_, card_prodBond_le⟩
    ext s; exact isEmptyElim s
  -- a nonzero entry `U s₀ a₀`
  obtain ⟨s₀, a₀, h0⟩ : ∃ s₀ a₀, (U : QuditAlgebra σ) s₀ a₀ ≠ 0 := by
    by_contra h
    have h' : ∀ s₀ a₀, (U : QuditAlgebra σ) s₀ a₀ = 0 := fun s₀ a₀ =>
      by_contra fun h'' => h ⟨s₀, a₀, h''⟩
    have h1 := Unitary.coe_star_mul_self U
    rw [show (U : QuditAlgebra σ) = 0 from Matrix.ext h', mul_zero] at h1
    have := congrFun (congrFun h1 s₁) s₁
    simp at this
  -- the inverse automorphism is locality preserving with the same neighbourhood (U1)
  let T : LocalityPreservingAut (quditNet σ) (fun O => O + ({-1, 0, 1} : Set (ZMod N))) :=
    ⟨unitaryAut U, hU⟩
  let F : (x : ZMod N) → σ x → QuditAlgebra σ := fun x i =>
    (unitaryAut U).symm (siteUnit x i (a₀ x))
  have hF : ∀ x i, F x i ∈ quditNet σ {x - 1, x, x + 1} := by
    intro x i
    have h : F x i ∈ quditNet σ (transposeNbhd (fun O => O + ({-1, 0, 1} : Set (ZMod N))) {x}) :=
      T.symmQudit.apply_mem (O := {x}) (mem_localAlgebra.mpr (isLocal_siteUnit x i (a₀ x)))
    rw [transposeNbhd_add] at h
    change F x i ∈ quditNet σ ({x} + -({-1, 0, 1} : Set (ZMod N))) at h
    rwa [singleton_add_neg_triple] at h
  obtain ⟨A', hA', hdim⟩ := exists_ringMPO_of_prod hN F hF s₀
  -- U2, Lemma 5 (the direct identity)
  have hdirect : ∀ s a, ((List.range N).map fun k : ℕ => F (k : ZMod N) (a k)).prod s s₀ =
      (U : QuditAlgebra σ) s a * star ((U : QuditAlgebra σ) s₀ a₀) := fun s a => by
    rw [map_range_eq_map_ofFn_ringSiteEquiv fun x => F x (a x)]
    exact list_prod_unitaryAut_symm_siteUnit_apply U (nodup_ofFn_ringSiteEquiv N)
      mem_ofFn_ringSiteEquiv s a s₀ a₀
  -- dividing the tensor at the site `0` by `c = conj (U s₀ a₀)`
  set c := star ((U : QuditAlgebra σ) s₀ a₀)
  have hc : c ≠ 0 := star_ne_zero.mpr h0
  refine ⟨⟨A'.Bond, fun x i j => (if x = 0 then c⁻¹ else 1) • A'.tensor x i j⟩, ?_,
    hdim⟩
  ext s a
  rw [RingMPO.toMatrix_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, ← RingMPO.toMatrix_apply, hA', hdirect, mul_comm _ c,
    inv_mul_cancel_left₀ hc]

/-- U2, Corollary 7 (uniform alphabet): for qudits of dimension `d` at every site, the bond is at
most `d ^ 4` on every edge, for every length `N ≥ 3` of the ring. -/
theorem exists_ringMPO_of_isLocal_uniform (hN : 3 ≤ N) (d : ℕ)
    (U : unitary (QuditAlgebra fun _ : ZMod N => Fin d))
    (hU : ∀ O, (quditNet (fun _ : ZMod N => Fin d) O).map (unitaryAut U).toStarAlgHom ≤
      quditNet (fun _ : ZMod N => Fin d) (O + ({-1, 0, 1} : Set (ZMod N)))) :
    ∃ A : RingMPO fun _ : ZMod N => Fin d, A.toMatrix = (U : QuditAlgebra _) ∧
      ∀ x, A.bondDim x ≤ d ^ 4 := by
  obtain ⟨A, hA, hdim⟩ := exists_ringMPO_of_isLocal hN U hU
  refine ⟨A, hA, fun x => (hdim x).trans_eq ?_⟩
  simp only [Fintype.card_fin]
  ring

end MPO

end QCALean.Qudit

end

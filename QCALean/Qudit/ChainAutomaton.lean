/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Qudit.Wrapping
import QCALean.Qudit.Inverse
import LocalAlgebrasLean.Qudit.QuasiLocalGenerators

/-!
# Local rules of automata on the chain, the converse of wrapping, and surjectivity

The definitions and statements are numbered as in the proposal U4.3 of QCALean's qudit programme.

An automaton of range `r` on the chain is determined by its local rule `G`, a family of matrices on
the window `W = {-r, …, r}`, and a family `G` is the local rule of an automaton exactly when it
satisfies the relations of matrix units and its placements `π^ℤ_x(G_{ij}) = α_x ι_W(G_{ij})` at
different sites commute (`IsChainRule`, Theorem 7). The same equations on a ring of `N` sites
(`IsRingRule`) follow from those on the chain for `N ≥ 2 r + 1` (U4.2), and imply them for
`N ≥ 4 r + 1` (Theorem 8), so that for such `N` the automata of range `r` on `ℤ` and the
translation-covariant automorphisms of range `r` of the ring are the same objects
(Corollary 10). The bound is sharp: for qubits and every `N` with `2 r + 1 ≤ N ≤ 4 r`, a
translation-covariant automorphism built from Pauli strings has range `r` on the ring and comes
from no automaton on the chain, because two of its strings anticommute at one site on `ℤ` and at
two sites, which cancel, on the ring (Proposition 9, `exists_ringAut_not_isChainRule`).

An automaton on the chain is bijective (Theorem 14). The ring automaton `T_N` is an automorphism
of a full matrix algebra, its inverse has range `r` by Haag duality on sites, and on a ring of
`4 r + 1` sites the computation that verifies the inverse takes place on `4 r + 1` consecutive
sites, where the homomorphism `φ : M_W → M_{W'}` that `T` induces on the windows
(`IsAutomatonOfRange.windowHom`) computes `T_N`. This gives the rule of the inverse on the chain
(`IsAutomatonOfRange.inverseRule`, Proposition 13), and the range of `T`, closed because `T` is
isometric, contains the matrix units of every site.

## Main definitions

* `QCALean.Qudit.IsUnitFamily`, `chainPlace` (Definition 1), `IsChainRule`, `IsRingRule`
  (Definition 2)
* `QCALean.Qudit.IsAutomatonOfRange.windowHom` (Lemma 12), `inverseRule` (Proposition 13),
  `toEquiv` (Theorem 14), `toReversibleQCA` (Theorem 17)
* `QCALean.Net.ReversibleQCA.symmChain` (Corollary 18), `ReversibleQCA.symmQuasiLocal` (the same
  with the neighbourhood `-N`, from Haag duality on sites for the quasi-local net)

## Main statements

* `IsAutomatonOfRange.isChainRule`, `eq_of_localRule_eq`, `IsChainRule.existsUnique_automaton`
  (Theorem 7)
* `IsChainRule.isRingRule`, `IsRingRule.isChainRule`, `isChainRule_iff_isRingRule` (Theorem 8)
* `exists_ringAut_not_isChainRule` (Proposition 9)
* `existsUnique_automaton_of_ring`, `IsAutomatonOfRange.eq_of_wrap_eq`, `exists_ringAut_ne_wrap`
  (Corollary 10)
* `IsAutomatonOfRange.map_quditNet_symm_wrap_le` (Lemma 11), `windowEmbed_windowHom` (Lemma 12),
  `windowEmbed_inverseRule` (Proposition 13), `isometry`, `bijective`, `symm`, `localRule_symm`
  (Theorem 14), `wrap_symm` (Corollary 15)
* `qlNet_isCovariantUnder_translateHom`, `IsAutomatonOfRange.map_qlNet_add_le` (Lemma 16),
  `ReversibleQCA.isAutomatonOfRange` (Theorem 17)
-/

noncomputable section

open scoped Pointwise Matrix.Norms.L2Operator

namespace QCALean.Qudit

open LocalAlgebrasLean LocalAlgebrasLean.Qudit QCALean.Net

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-! ### Local rules on the chain and on rings -/

section Rules

/-- U4.3, Definition 1: the relations of matrix units indexed by the alphabet. New definition: it
names the three hypotheses of `exists_starAlgHom_siteUnit` at one site. -/
structure IsUnitFamily {M : Type*} [Ring M] [Star M] (E : α → α → M) : Prop where
  mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0
  sum_self : ∑ i, E i i = 1
  star_eq : ∀ i j, star (E i j) = E j i

/-- U4.3, Definition 1: the placement `π^ℤ_x(m) = α_x(ι_W(m))` of a matrix on the letters of the
window at the site `x` of the chain, the counterpart of `windowEmbed` on a ring. New definition. -/
def chainPlace (a₀ : α) (r : ℕ) (x : ℤ) :
    Matrix (window r → α) (window r → α) ℂ →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀) :=
  (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x)).toStarAlgHom.comp
    (quasiLocalEmbed (chainRef a₀) (window r))

/-- U4.3, Definition 2 (local rule on the chain): a family of matrices on the letters of the
window that are matrix units and whose placements at different sites of `ℤ` commute. New
definition. -/
structure IsChainRule (a₀ : α) (r : ℕ) (G : α → α → Matrix (window r → α) (window r → α) ℂ) :
    Prop extends IsUnitFamily G where
  commute : ∀ e : ℤ, e ≠ 0 → ∀ i j k l,
    Commute (chainPlace a₀ r 0 (G i j)) (chainPlace a₀ r e (G k l))

/-- U4.3, Definition 2 (local rule on a ring): the same with the placements on `ZMod N`. New
definition. -/
structure IsRingRule (N : ℕ) [NeZero N] (r : ℕ)
    (G : α → α → Matrix (window r → α) (window r → α) ℂ) : Prop extends IsUnitFamily G where
  commute : ∀ x y : ZMod N, x ≠ y → ∀ i j k l,
    Commute (windowEmbed r x (G i j)) (windowEmbed r y (G k l))

end Rules

/-! ### Placements on the chain -/

section Place

variable {a₀ : α} {r : ℕ}

theorem chainPlace_apply (x : ℤ) (m : Matrix (window r → α) (window r → α) ℂ) :
    chainPlace a₀ r x m = qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x)
      (quasiLocalEmbed (chainRef a₀) (window r) m) :=
  rfl

theorem chainPlace_zero (m : Matrix (window r → α) (window r → α) ℂ) :
    chainPlace a₀ r 0 m = quasiLocalEmbed (chainRef a₀) (window r) m := by
  have h : qlAut (chainRef_smul a₀) (Multiplicative.ofAdd (0 : ℤ)) = 1 := map_one _
  exact DFunLike.congr_fun h (quasiLocalEmbed (chainRef a₀) (window r) m)

/-- The translations form a group: `α_{x + a} = α_a α_x`. -/
private theorem qlAut_ofAdd_add (a x : ℤ) :
    qlAut (chainRef_smul a₀) (Multiplicative.ofAdd (x + a)) =
      qlAut (chainRef_smul a₀) (Multiplicative.ofAdd a) *
        qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x) := by
  have e : Multiplicative.ofAdd (x + a) = Multiplicative.ofAdd a * Multiplicative.ofAdd x := by
    rw [add_comm]
    rfl
  exact (congrArg _ e).trans (map_mul _ _ _)

/-- `α_a π^ℤ_x = π^ℤ_{x + a}`. -/
theorem qlAut_chainPlace (a x : ℤ) (m : Matrix (window r → α) (window r → α) ℂ) :
    qlAut (chainRef_smul a₀) (Multiplicative.ofAdd a) (chainPlace a₀ r x m) =
      chainPlace a₀ r (x + a) m :=
  (DFunLike.congr_fun (qlAut_ofAdd_add a x) (quasiLocalEmbed (chainRef a₀) (window r) m)).symm

/-- Commutation survives equalities of the two elements. -/
private theorem commute_of_eq {A : Type*} [Mul A] {a a' b b' : A} (h : Commute a b) (ha : a = a')
    (hb : b = b') : Commute a' b' :=
  ha ▸ hb ▸ h

/-- A translation carries commuting placements to commuting placements. -/
private theorem commute_chainPlace_translate (a : ℤ) {x y x' y' : ℤ}
    {m n : Matrix (window r → α) (window r → α) ℂ} (hx : x + a = x') (hy : y + a = y')
    (h : Commute (chainPlace a₀ r x m) (chainPlace a₀ r y n)) :
    Commute (chainPlace a₀ r x' m) (chainPlace a₀ r y' n) := by
  subst hx hy
  exact commute_of_eq (h.map (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd a)))
    (qlAut_chainPlace a x m) (qlAut_chainPlace a y n)

/-- The placement on the chain, read in a finite region `R` containing `x + W`: it is `ι_R` of the
placement along `w ↦ x + w`. -/
theorem quasiLocalEmbed_placeEmbed {R : Set ℤ} [Fintype R] {x : ℤ} (f : window r → R)
    (hf : ∀ w, (f w : ℤ) = x + w) (m : Matrix (window r → α) (window r → α) ℂ) :
    quasiLocalEmbed (chainRef a₀) R (placeEmbed f m) = chainPlace a₀ r x m := by
  apply Subtype.ext
  rw [coe_quasiLocalEmbed_apply, chainPlace_apply, coe_qlAut_apply, coe_quasiLocalEmbed_apply]
  exact localEmbed_placeEmbed_smul (chainRef_smul a₀) (Multiplicative.ofAdd x) f
    (fun w => by rw [hf w, ofAdd_smul, vadd_eq_add]) m

/-- The placement at `x` is local to `x + W`. -/
theorem chainPlace_mem (x : ℤ) (m : Matrix (window r → α) (window r → α) ℂ) :
    chainPlace a₀ r x m ∈ qlNet (chainRef a₀) (Set.Icc (x - r) (x + r)) := by
  let f : window r → Set.Icc (x - r) (x + r) :=
    fun w => ⟨x + w, by linarith [w.2.1], by linarith [w.2.2]⟩
  rw [← quasiLocalEmbed_placeEmbed f (fun _ => rfl) m]
  exact mem_qlNet_iff_exists_quasiLocalEmbed.mpr ⟨_, rfl⟩

theorem quasiLocalUnit_zero (i j : α) :
    quasiLocalUnit (chainRef a₀) 0 i j = quasiLocalEmbed (chainRef a₀) {0} (originUnit i j) :=
  rfl

theorem quasiLocalUnit_mem_qlNet (x : ℤ) (i j : α) :
    quasiLocalUnit (chainRef a₀) x i j ∈ qlNet (chainRef a₀) {x} :=
  mem_qlNet_iff_exists_quasiLocalEmbed.mpr ⟨_, rfl⟩

omit [Fintype α] [DecidableEq α] in
private theorem mem_of_eq {A S : Type*} [Membership A S] {a b : A} {s : S} (h : a = b)
    (hb : b ∈ s) : a ∈ s :=
  h ▸ hb

omit [Fintype α] [DecidableEq α] in
/-- An algebra homomorphism of a full matrix algebra lands in a subalgebra as soon as the matrix
units do. -/
private theorem mem_of_single_mem {n A : Type*} [Fintype n] [DecidableEq n] [Ring A] [Algebra ℂ A]
    (ι : Matrix n n ℂ →ₐ[ℂ] A) (R : Subalgebra ℂ A)
    (h : ∀ ξ η, ι (Matrix.single ξ η 1) ∈ R) (m : Matrix n n ℂ) : ι m ∈ R := by
  rw [Matrix.matrix_eq_sum_single m]
  simp only [map_sum]
  refine sum_mem fun ξ _ => sum_mem fun η _ => ?_
  have hm : Matrix.single ξ η (m ξ η) = m ξ η • Matrix.single ξ η (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact R.smul_mem (h ξ η) _

private theorem commute_of_mem_qlNet {O O' : Set ℤ} (h : Disjoint O O')
    {a b : quasiLocalAlgebra (chainRef a₀)} (ha : a ∈ qlNet (chainRef a₀) O)
    (hb : b ∈ qlNet (chainRef a₀) O') : Commute a b :=
  qlNet_isLocallyCommutative (chainRef a₀) ((subsetIndex_orthogonal _ _).mpr h) a ha b hb

/-- A star-subalgebra of the quasi-local algebra that contains the matrix units of a site contains
the algebra of the site. -/
private theorem qlNet_singleton_le {R : StarSubalgebra ℂ (quasiLocalAlgebra (chainRef a₀))} {x : ℤ}
    (h : ∀ i j, quasiLocalUnit (chainRef a₀) x i j ∈ R) : qlNet (chainRef a₀) {x} ≤ R := by
  intro a ha
  obtain ⟨m, rfl⟩ := mem_qlNet_iff_exists_quasiLocalEmbed.mp ha
  have hc : ∀ ζ : ({x} : Set ℤ) → α, ζ = fun _ => ζ ⟨x, rfl⟩ := by
    intro ζ
    funext ⟨v, hv⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    rfl
  refine mem_of_single_mem (quasiLocalEmbed (chainRef a₀) {x}).toAlgHom R.toSubalgebra
    (fun ξ η => ?_) m
  have e : Matrix.single ξ η (1 : ℂ) =
      Matrix.single (fun _ => ξ ⟨x, rfl⟩) (fun _ => η ⟨x, rfl⟩) 1 :=
    congrArg₂ (fun a b => Matrix.single a b (1 : ℂ)) (hc ξ) (hc η)
  exact mem_of_eq (congrArg (quasiLocalEmbed (chainRef a₀) {x}) e)
    (h (ξ ⟨x, rfl⟩) (η ⟨x, rfl⟩))

/-- A star-homomorphism maps the algebra of a site into a star-subalgebra as soon as it maps the
matrix units of the site there. -/
private theorem map_qlNet_singleton_le
    {F : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}
    {S : StarSubalgebra ℂ (quasiLocalAlgebra (chainRef a₀))} {x : ℤ}
    (h : ∀ i j, F (quasiLocalUnit (chainRef a₀) x i j) ∈ S) :
    (qlNet (chainRef a₀) {x}).map F ≤ S :=
  StarSubalgebra.map_le_iff_le_comap.mpr (qlNet_singleton_le h)

/-- `ι_W` carries the matrix units of a site `w` of the window to those of the chain. -/
theorem quasiLocalEmbed_siteUnit_window (w : window r) (i j : α) :
    quasiLocalEmbed (chainRef a₀) (window r) (siteUnit (σ := fun _ : window r => α) w i j) =
      quasiLocalUnit (chainRef a₀) (w : ℤ) i j := by
  have key : ∀ (X : Set ℤ) [iX : Fintype X] (x : X),
      quasiLocalEmbed (chainRef a₀) X (siteUnit (σ := fun _ : X => α) x i j) =
        quasiLocalUnit (chainRef a₀) (x : ℤ) i j := by
    intro X iX x
    lift X to Finset ℤ using X.toFinite
    obtain rfl : iX = FinsetCoe.fintype X := Subsingleton.elim _ _
    exact quasiLocalEmbed_siteUnit (chainRef a₀) X x i j
  exact key _ w

end Place

/-! ### Placement of the matrix units of a site -/

section PlaceSite

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

omit [Fintype α] [DecidableEq ι] in
/-- Placement along an injective map carries the matrix units of a site to those of its image. -/
private theorem placeEmbed_siteUnit {f : ι → Λ} (hf : Function.Injective f) (w : ι) (i j : α) :
    placeEmbed f (siteUnit (σ := fun _ : ι => α) w i j) =
      siteUnit (σ := fun _ : Λ => α) (f w) i j := by
  ext s s'
  rw [placeEmbed_apply, siteUnit_apply, siteUnit_apply]
  by_cases h : ∀ y : Λ, (∀ k : ι, y ≠ f k) → s y = s' y
  · rw [ite_eq_left h]
    have hiff : AgreesOff {w} (fun k => s (f k)) (fun k => s' (f k)) ↔ AgreesOff {f w} s s' := by
      constructor
      · intro h' u hu
        by_cases hr : ∃ k, u = f k
        · obtain ⟨k, rfl⟩ := hr
          exact h' k fun e => hu (by rw [Set.mem_singleton_iff, Set.mem_singleton_iff.mp e])
        · exact h u fun k e => hr ⟨k, e⟩
      · intro h' k hk
        exact h' (f k) fun e => hk (Set.mem_singleton_iff.mpr (hf (Set.mem_singleton_iff.mp e)))
    by_cases h2 : s (f w) = i ∧ s' (f w) = j ∧ AgreesOff {f w} s s'
    · rw [ite_eq_left h2, ite_eq_left ⟨h2.1, h2.2.1, hiff.mpr h2.2.2⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 ⟨h3.1, h3.2.1, hiff.mp h3.2.2⟩]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, -, h'⟩
    exact h fun y hy => h' y fun e => hy w (Set.mem_singleton_iff.mp e)

end PlaceSite

/-! ### The converse of wrapping -/

section Converse

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}
  {G : α → α → Matrix (window r → α) (window r → α) ℂ}

/-- The translations move the matrix units of the sites, `α_a(E^x_{ij}) = E^{x+a}_{ij}`. -/
theorem qlAut_quasiLocalUnit (a x : ℤ) (i j : α) :
    qlAut (chainRef_smul a₀) (Multiplicative.ofAdd a) (quasiLocalUnit (chainRef a₀) x i j) =
      quasiLocalUnit (chainRef a₀) (x + a) i j := by
  let e : ({x} : Set ℤ) ≃ ({x + a} : Set ℤ) :=
    { toFun := fun _ => ⟨x + a, rfl⟩
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun u => Subtype.ext u.2.symm
      right_inv := fun u => Subtype.ext u.2.symm }
  apply Subtype.ext
  rw [coe_qlAut_apply, quasiLocalUnit, quasiLocalUnit, coe_quasiLocalEmbed_apply,
    coe_quasiLocalEmbed_apply,
    ← localEmbed_placeEmbed_smul (chainRef_smul a₀) (Multiplicative.ofAdd a) e
      (fun w => by
        have hw : (w : ℤ) = x := w.2
        simp [e, hw, add_comm])]
  exact congrArg _ (placeEmbed_equiv_single e _ _)

/-- An automaton acts on the matrix units of a site by the placed rule,
`T(E^x_{ij}) = π^ℤ_x(G_{ij})`. -/
theorem IsAutomatonOfRange.map_quasiLocalUnit (hT : IsAutomatonOfRange a₀ r T) (x : ℤ) (i j : α) :
    T (quasiLocalUnit (chainRef a₀) x i j) = chainPlace a₀ r x (hT.localRule i j) := by
  have h : qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x) (quasiLocalUnit (chainRef a₀) 0 i j) =
      quasiLocalUnit (chainRef a₀) x i j :=
    (qlAut_quasiLocalUnit x 0 i j).trans
      (congrArg (fun y => quasiLocalUnit (chainRef a₀) y i j) (zero_add x))
  calc T (quasiLocalUnit (chainRef a₀) x i j)
      = T (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x)
          (quasiLocalUnit (chainRef a₀) 0 i j)) := (congrArg T h).symm
    _ = qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x)
          (T (quasiLocalUnit (chainRef a₀) 0 i j)) := hT.map_qlAut _ _
    _ = chainPlace a₀ r x (hT.localRule i j) :=
        congrArg (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x))
          (hT.map_quasiLocalEmbed_originUnit i j)

/-- Placements with disjoint windows commute, so that the condition on `e` in `IsChainRule` is a
finite set of equations. -/
theorem commute_chainPlace_of_lt_abs {e : ℤ} (he : 2 * (r : ℤ) < |e|)
    (a b : Matrix (window r → α) (window r → α) ℂ) :
    Commute (chainPlace a₀ r 0 a) (chainPlace a₀ r e b) := by
  refine commute_of_mem_qlNet (Set.disjoint_left.mpr fun u hu hu' => ?_) (chainPlace_mem 0 a)
    (chainPlace_mem e b)
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨h3, h4⟩ := hu'
  rcases lt_abs.mp he with h | h <;> omega

/-- The finite form of `IsChainRule`: the commutation for `0 < e ≤ 2 r` suffices. -/
theorem IsChainRule.of_pos (hG : IsUnitFamily G)
    (h : ∀ e : ℤ, 0 < e → e ≤ 2 * r → ∀ i j k l,
      Commute (chainPlace a₀ r 0 (G i j)) (chainPlace a₀ r e (G k l))) :
    IsChainRule a₀ r G where
  toIsUnitFamily := hG
  commute e he i j k l := by
    by_cases hb : 2 * (r : ℤ) < |e|
    · exact commute_chainPlace_of_lt_abs hb _ _
    rw [not_lt] at hb
    obtain ⟨h1, h2⟩ := abs_le.mp hb
    rcases lt_or_gt_of_ne he with hneg | hpos
    · exact (commute_chainPlace_translate e (zero_add e) (neg_add_cancel e)
        (h (-e) (by omega) (by omega) k l i j)).symm
    · exact h e hpos h2 i j k l

/-- U4.3, Theorem 7, necessity (SW, Lemma 2(2)): the local rule of an automaton is a local rule on
the chain. -/
theorem IsAutomatonOfRange.isChainRule (hT : IsAutomatonOfRange a₀ r T) :
    IsChainRule a₀ r hT.localRule where
  mul := hT.localRule_mul
  sum_self := hT.sum_localRule_self
  star_eq := hT.star_localRule
  commute e he i j k l := by
    rw [← hT.map_quasiLocalUnit, ← hT.map_quasiLocalUnit]
    exact (commute_of_mem_qlNet (Set.disjoint_singleton.mpr he.symm)
      (quasiLocalUnit_mem_qlNet 0 i j) (quasiLocalUnit_mem_qlNet e k l)).map T

/-- U4.3, Theorem 7, uniqueness (SW, Lemma 2(1)): the local rule determines the automaton. -/
theorem IsAutomatonOfRange.eq_of_localRule_eq (hT : IsAutomatonOfRange a₀ r T)
    {T' : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}
    (hT' : IsAutomatonOfRange a₀ r T') (h : hT.localRule = hT'.localRule) : T = T' :=
  starAlgHom_ext_quasiLocalUnit fun x i j => by
    rw [hT.map_quasiLocalUnit, hT'.map_quasiLocalUnit, h]

/-- A star-homomorphism acting on the matrix units of the sites by placements commutes with the
translations. -/
private theorem map_qlAut_of_map_quasiLocalUnit
    (hT : ∀ (x : ℤ) (i j : α),
      T (quasiLocalUnit (chainRef a₀) x i j) = chainPlace a₀ r x (G i j))
    (g : Multiplicative ℤ) (b : quasiLocalAlgebra (chainRef a₀)) :
    T (qlAut (chainRef_smul a₀) g b) = qlAut (chainRef_smul a₀) g (T b) := by
  have h := starAlgHom_ext_quasiLocalUnit
    (Φ := T.comp (qlAut (chainRef_smul a₀) g).toStarAlgHom)
    (Ψ := (qlAut (chainRef_smul a₀) g).toStarAlgHom.comp T) fun x i j =>
      (congrArg T (qlAut_quasiLocalUnit (Multiplicative.toAdd g) x i j)).trans ((hT _ _ _).trans
        ((qlAut_chainPlace (Multiplicative.toAdd g) x (G i j)).symm.trans
          (congrArg (qlAut (chainRef_smul a₀) g) (hT x i j).symm)))
  exact DFunLike.congr_fun h b

/-- U4.3, Theorem 7, the converse of wrapping on the chain (SW, Lemma 2(2), sufficiency): a local
rule on the chain is the local rule of exactly one automaton of range `r`. -/
theorem IsChainRule.existsUnique_automaton (hG : IsChainRule a₀ r G) :
    ∃! T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀),
      ∃ hT : IsAutomatonOfRange a₀ r T, hT.localRule = G := by
  have hmul : ∀ (x : ℤ) (i j k l : α),
      chainPlace a₀ r x (G i j) * chainPlace a₀ r x (G k l) =
        if j = k then chainPlace a₀ r x (G i l) else 0 := by
    intro x i j k l
    rw [← map_mul, hG.mul]
    split_ifs <;> simp
  have hsum : ∀ x : ℤ, ∑ i, chainPlace a₀ r x (G i i) = 1 := by
    intro x
    rw [← map_sum, hG.sum_self, map_one]
  have hstar : ∀ (x : ℤ) (i j : α),
      star (chainPlace a₀ r x (G i j)) = chainPlace a₀ r x (G j i) := by
    intro x i j
    rw [← map_star, hG.star_eq]
  have hcomm : ∀ x y : ℤ, x ≠ y → ∀ i j k l : α,
      Commute (chainPlace a₀ r x (G i j)) (chainPlace a₀ r y (G k l)) := by
    intro x y hxy i j k l
    exact commute_chainPlace_translate x (zero_add x) (sub_add_cancel y x)
      (hG.commute (y - x) (sub_ne_zero.mpr hxy.symm) i j k l)
  obtain ⟨T, hT, -⟩ := existsUnique_quasiLocalHom_unit (chainRef a₀)
    (fun x i j => chainPlace a₀ r x (G i j)) hmul hsum hstar hcomm
  have hcov := map_qlAut_of_map_quasiLocalUnit hT
  have hloc : ∀ x : ℤ, (qlNet (chainRef a₀) {x}).map T ≤
      qlNet (chainRef a₀) (Set.Icc (x - r) (x + r)) := fun x =>
    map_qlNet_singleton_le fun i j => mem_of_eq (hT x i j) (chainPlace_mem x (G i j))
  have hA : IsAutomatonOfRange a₀ r T := ⟨hcov, hloc⟩
  have hrule : G = hA.localRule := hA.localRule_unique fun i j =>
    (hT 0 i j).trans (chainPlace_zero (G i j))
  refine ⟨T, ⟨hA, hrule.symm⟩, ?_⟩
  rintro T' ⟨hT', hG'⟩
  exact hT'.eq_of_localRule_eq hA (hG'.trans hrule)

variable {N : ℕ} [NeZero N]

/-- U4.3, Theorem 8, the direction of U4.2: a local rule on the chain is a local rule on every ring
of at least `2 r + 1` sites. -/
theorem IsChainRule.isRingRule (hG : IsChainRule a₀ r G) (hN : 2 * r + 1 ≤ N) :
    IsRingRule N r G := by
  obtain ⟨T, ⟨hT, rfl⟩, -⟩ := hG.existsUnique_automaton
  exact { toIsUnitFamily := hG.toIsUnitFamily
          commute := fun x y hxy i j k l => hT.commute_windowEmbed hN hxy i j k l }

/-- U4.3, Theorem 8, the converse direction: a local rule on one ring of at least `4 r + 1` sites
is a local rule on the chain, since two windows of the chain with `0 < |e| ≤ 2 r` lie in an interval
of at most `4 r + 1` sites, which embeds into the ring. -/
theorem IsRingRule.isChainRule (hG : IsRingRule N r G) (hN : 4 * r + 1 ≤ N) (a₀ : α) :
    IsChainRule a₀ r G := by
  refine IsChainRule.of_pos hG.toIsUnitFamily fun e he0 he i j k l => ?_
  have : Nonempty α := ⟨a₀⟩
  have hR : e + r - -(r : ℤ) < N := by omega
  let c : Set.Icc (-(r : ℤ)) (e + r) → ZMod N := fun u => ((u : ℤ) : ZMod N)
  have hc : Function.Injective c :=
    fun u v h => Subtype.ext (ZMod.intCast_injOn_Icc hR u.2 v.2 h)
  let f₀ : window r → Set.Icc (-(r : ℤ)) (e + r) := fun w => ⟨w, w.2.1, by linarith [w.2.2]⟩
  let f₁ : window r → Set.Icc (-(r : ℤ)) (e + r) :=
    fun w => ⟨e + w, by linarith [w.2.1], by linarith [w.2.2]⟩
  have e0 : ∀ m : Matrix (window r → α) (window r → α) ℂ,
      windowEmbed r (0 : ZMod N) m = placeHom c hc (placeEmbed f₀ m) := by
    intro m
    rw [placeHom_apply, ← placeEmbed_comp hc]
    exact congrArg (fun f => placeEmbed f m) (funext fun w => by simp [c, f₀])
  have e1 : ∀ m : Matrix (window r → α) (window r → α) ℂ,
      windowEmbed r ((e : ℤ) : ZMod N) m = placeHom c hc (placeEmbed f₁ m) := by
    intro m
    rw [placeHom_apply, ← placeEmbed_comp hc]
    exact congrArg (fun f => placeEmbed f m) (funext fun w => by simp [c, f₁])
  have hne : (0 : ZMod N) ≠ ((e : ℤ) : ZMod N) := by
    intro hz
    have h0 := ZMod.intCast_injOn_Icc (N := N) (a := 0) (b := e) (by omega)
      (⟨le_rfl, he0.le⟩ : (0 : ℤ) ∈ Set.Icc 0 e) (⟨he0.le, le_rfl⟩ : e ∈ Set.Icc 0 e)
      (by simpa using hz)
    omega
  have hcomm := hG.commute 0 ((e : ℤ) : ZMod N) hne i j k l
  rw [e0, e1] at hcomm
  have hinj : Function.Injective (placeHom (α := α) c hc) :=
    injective_of_unital (n := Set.Icc (-(r : ℤ)) (e + r) → α) _
  have h : Commute (placeEmbed f₀ (G i j)) (placeEmbed f₁ (G k l)) :=
    hinj (by rw [map_mul, map_mul]; exact hcomm.eq)
  exact commute_of_eq (h.map (quasiLocalEmbed (chainRef a₀) (Set.Icc (-(r : ℤ)) (e + r))))
    (quasiLocalEmbed_placeEmbed f₀ (x := 0) (fun w => by simp [f₀]) _)
    (quasiLocalEmbed_placeEmbed f₁ (x := e) (fun _ => rfl) _)

/-- U4.3, Theorem 8 (SW, Lemma 3, for `ℤ` and the neighbourhood `W`). -/
theorem isChainRule_iff_isRingRule (hN : 4 * r + 1 ≤ N) :
    IsChainRule a₀ r G ↔ IsRingRule N r G :=
  ⟨fun h => h.isRingRule (by omega), fun h => h.isChainRule hN a₀⟩

set_option linter.unusedFintypeInType false in
/-- For `2 r + 1 ≤ N` the placement of the window on the ring is injective. -/
theorem windowEmbed_injective [Nonempty α] (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    Function.Injective
      (windowEmbed r x : Matrix (window r → α) (window r → α) ℂ →
        QuditAlgebra (fun _ : ZMod N => α)) := by
  rw [windowEmbed_eq_placeHom hN]
  exact injective_of_unital (n := window r → α) _

/-- Every element local to `x + W` on a ring is a placement at `x`. -/
theorem exists_windowEmbed_eq [Nonempty α] (hN : 2 * r + 1 ≤ N) (x : ZMod N)
    {b : QuditAlgebra (fun _ : ZMod N => α)}
    (hb : b ∈ quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r)) :
    ∃ m : Matrix (window r → α) (window r → α) ℂ, windowEmbed r x m = b := by
  have hf := injective_add_window (N := N) hN x
  have hZ : ({x} + ringNbhd N r) = Set.range (fun w : window r => x + ((w : ℤ) : ZMod N)) := by
    ext y
    simp only [Set.singleton_add, Set.mem_image, ringNbhd, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, w.2, rfl⟩, rfl⟩
  rw [hZ, quditNet_apply] at hb
  obtain ⟨m, rfl⟩ := mem_localAlgebra_iff.mp hb
  have key : ∀ (E : (window r → α) ≃ (Set.range (fun w : window r => x + ((w : ℤ) : ZMod N)) → α))
      (n : Matrix (Set.range (fun w : window r => x + ((w : ℤ) : ZMod N)) → α)
        (Set.range (fun w : window r => x + ((w : ℤ) : ZMod N)) → α) ℂ),
      Matrix.reindex E E (Matrix.reindex E.symm E.symm n) = n := by
    intro E n
    ext s s'
    simp [Matrix.reindex_apply]
  let E := (Equiv.ofInjective _ hf).arrowCongr (Equiv.refl α)
  refine ⟨Matrix.reindex E.symm E.symm m, ?_⟩
  rw [windowEmbed_eq_placeEmbed, placeEmbed_eq_embed hf]
  exact congrArg (embed _) (key E m)

omit [Fintype α] in
/-- The adjoint of a matrix unit of a site. -/
private theorem star_siteUnit {Λ : Type*} (x : Λ) (i j : α) :
    star (siteUnit (σ := fun _ : Λ => α) x i j) = siteUnit (σ := fun _ : Λ => α) x j i := by
  classical
  ext s s'
  rw [Matrix.star_apply, siteUnit_apply, siteUnit_apply]
  have h : (s' x = i ∧ s x = j ∧ AgreesOff {x} s' s) ↔ (s x = j ∧ s' x = i ∧ AgreesOff {x} s s') :=
    ⟨fun ⟨a, b, c⟩ => ⟨b, a, fun u hu => (c u hu).symm⟩,
      fun ⟨a, b, c⟩ => ⟨b, a, fun u hu => (c u hu).symm⟩⟩
  by_cases h' : s x = j ∧ s' x = i ∧ AgreesOff {x} s s'
  · rw [ite_eq_left h', ite_eq_left (h.mpr h')]
    simp
  · rw [ite_eq_right h', ite_eq_right (h.not.mpr h')]
    simp

/-- A star-automorphism of a ring that commutes with the translations and has range `r` is given by
the placements of a local rule on the ring (U4.3, first part of the proof of Corollary 10). -/
theorem exists_isRingRule_of_ringAut [Nonempty α] (hN : 2 * r + 1 ≤ N)
    (φ : QuditAlgebra (fun _ : ZMod N => α) ≃⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => α))
    (hcomm : ∀ (a : ZMod N) (b : QuditAlgebra (fun _ : ZMod N => α)),
      φ (ringTranslation N α (Multiplicative.ofAdd a) b) =
        ringTranslation N α (Multiplicative.ofAdd a) (φ b))
    (hloc : ∀ x : ZMod N, (quditNet (fun _ : ZMod N => α) {x}).map φ.toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r)) :
    ∃ G : α → α → Matrix (window r → α) (window r → α) ℂ,
      (∀ (x : ZMod N) (i j : α),
        φ (siteUnit (σ := fun _ : ZMod N => α) x i j) = windowEmbed r x (G i j)) ∧
      IsRingRule N r G := by
  have h0 : ∀ i j : α, ∃ m : Matrix (window r → α) (window r → α) ℂ,
      windowEmbed r (0 : ZMod N) m = φ (siteUnit (σ := fun _ : ZMod N => α) 0 i j) := fun i j =>
    exists_windowEmbed_eq hN 0 (hloc 0 ⟨_, mem_localAlgebra.mpr (isLocal_siteUnit _ _ _), rfl⟩)
  choose G hG using h0
  have hx : ∀ (x : ZMod N) (i j : α),
      φ (siteUnit (σ := fun _ : ZMod N => α) x i j) = windowEmbed r x (G i j) := by
    intro x i j
    have h := ringTranslation_siteUnit (α := α) x 0 i j
    rw [zero_add] at h
    rw [← h, hcomm, ← hG, ringTranslation_windowEmbed, zero_add]
  have hπ := windowEmbed_eq_placeHom (α := α) hN (0 : ZMod N)
  have hmul0 : ∀ m n : Matrix (window r → α) (window r → α) ℂ,
      windowEmbed r (0 : ZMod N) (m * n) = windowEmbed r 0 m * windowEmbed r 0 n := by
    intro m n
    rw [hπ, map_mul]
  have hinj := windowEmbed_injective (α := α) hN (0 : ZMod N)
  refine ⟨G, hx, ⟨fun i j k l => hinj ?_, hinj ?_, fun i j => hinj ?_⟩, fun x y hxy i j k l => ?_⟩
  · rw [hmul0, ← hx, ← hx, ← map_mul, siteUnit_mul_siteUnit]
    split_ifs
    · rw [hx]
    · rw [map_zero, hπ, map_zero]
  · rw [hπ, map_sum]
    simp only [← hπ, ← hx]
    rw [← map_sum, sum_siteUnit_self (σ := fun _ : ZMod N => α) (0 : ZMod N), map_one, hπ, map_one]
  · rw [hπ, map_star, ← hπ, ← hx, ← map_star, star_siteUnit, hx]
  · rw [← hx, ← hx]
    exact (commute_of_disjoint (Set.disjoint_singleton.mpr hxy) (isLocal_siteUnit _ _ _)
      (isLocal_siteUnit _ _ _)).map φ

/-- U4.3, Corollary 10: for every `N ≥ 2 r + 1`, the map `T ↦ T_N` is injective. -/
theorem IsAutomatonOfRange.eq_of_wrap_eq (hT : IsAutomatonOfRange a₀ r T)
    {T' : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}
    (hT' : IsAutomatonOfRange a₀ r T') (hN : 2 * r + 1 ≤ N)
    (h : hT.wrap N hN = hT'.wrap N hN) : T = T' := by
  have : Nonempty α := ⟨a₀⟩
  refine hT.eq_of_localRule_eq hT' ?_
  funext i j
  apply windowEmbed_injective (N := N) hN 0
  rw [← hT.wrap_siteUnit hN, ← hT'.wrap_siteUnit hN, h]

/-- U4.3, Corollary 10: on a ring of at least `4 r + 1` sites, every translation-covariant
star-automorphism of range `r` is the wrapping of exactly one automaton of range `r` on the chain.
Together with `IsAutomatonOfRange.wrap`, the map `T ↦ T_N` is a bijection between the automata of
range `r` of the chain and those of the ring. -/
theorem existsUnique_automaton_of_ring (hN : 4 * r + 1 ≤ N) (a₀ : α)
    (φ : QuditAlgebra (fun _ : ZMod N => α) ≃⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => α))
    (hcomm : ∀ (a : ZMod N) (b : QuditAlgebra (fun _ : ZMod N => α)),
      φ (ringTranslation N α (Multiplicative.ofAdd a) b) =
        ringTranslation N α (Multiplicative.ofAdd a) (φ b))
    (hloc : ∀ x : ZMod N, (quditNet (fun _ : ZMod N => α) {x}).map φ.toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r)) :
    ∃! T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀),
      ∃ hT : IsAutomatonOfRange a₀ r T, hT.wrap N (by omega) = φ := by
  have : Nonempty α := ⟨a₀⟩
  have hN2 : 2 * r + 1 ≤ N := by omega
  obtain ⟨G, hx, hG⟩ := exists_isRingRule_of_ringAut hN2 φ hcomm hloc
  obtain ⟨T, ⟨hT, rfl⟩, -⟩ := (hG.isChainRule hN a₀).existsUnique_automaton
  have hw : hT.wrap N hN2 = φ := by
    have h := hT.eq_wrap hN2 φ.toStarAlgHom hx
    exact (StarAlgEquiv.ext fun b => DFunLike.congr_fun h b).symm
  exact ⟨T, ⟨hT, hw⟩, fun T' ⟨hT', hw'⟩ => hT'.eq_of_wrap_eq hT hN2 (hw'.trans hw.symm)⟩

end Converse

/-! ### Sharpness of the bound: Pauli strings of qubits (Proposition 9) -/

section Pauli

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The eigenvalue `(-1)^b` of `σ₃` on the letter `b`. -/
private def sgn (b : Fin 2) : ℂ := if b = 0 then 1 else -1

private theorem sgn_add_one (b : Fin 2) : sgn (b + 1) = -sgn b := by
  fin_cases b <;> simp [sgn]

private theorem sgn_mul_self (b : Fin 2) : sgn b * sgn b = 1 := by
  fin_cases b <;> simp [sgn]

private theorem star_sgn (b : Fin 2) : star (sgn b) = sgn b := by
  fin_cases b <;> simp [sgn]

/-- The configuration `s` with the letters flipped on `B`. -/
private def flipOn (B : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    Config (fun _ : Λ => Fin 2) :=
  fun t => if t ∈ B then s t + 1 else s t

omit [Fintype Λ] in
private theorem flipOn_flipOn_self (B : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    flipOn B (flipOn B s) = s := by
  funext t
  simp only [flipOn]
  split_ifs
  · generalize s t = b
    fin_cases b <;> rfl
  · rfl

omit [Fintype Λ] in
private theorem flipOn_comm (B B' : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    flipOn B (flipOn B' s) = flipOn B' (flipOn B s) := by
  funext t
  simp only [flipOn]
  split_ifs <;> rfl

/-- The eigenvalue `∏_{t ∈ A} (-1)^{s_t}` of the string of `σ₃` on `A`. -/
private def chi (A : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) : ℂ := ∏ t ∈ A, sgn (s t)

omit [Fintype Λ] [DecidableEq Λ] in
private theorem chi_mul_self (A : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    chi A s * chi A s = 1 := by
  rw [chi, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun t _ => sgn_mul_self _

omit [Fintype Λ] [DecidableEq Λ] in
private theorem star_chi (A : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    star (chi A s) = chi A s := by
  rw [chi, star_prod]
  exact Finset.prod_congr rfl fun t _ => star_sgn _

omit [Fintype Λ] in
private theorem chi_flipOn (A B : Finset Λ) (s : Config (fun _ : Λ => Fin 2)) :
    chi A (flipOn B s) = (-1 : ℂ) ^ (B ∩ A).card * chi A s := by
  have h : ∀ t ∈ A, sgn (flipOn B s t) = (if t ∈ B then -1 else 1) * sgn (s t) := by
    intro t _
    simp only [flipOn]
    split_ifs
    · rw [sgn_add_one]
      ring
    · ring
  rw [chi, Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.inter_comm]
  rfl

/-- The Pauli string `∏_{t ∈ B} σ₁ᵗ ∏_{t ∈ A} σ₃ᵗ` on the qubits of `Λ`. -/
private def pauli (B A : Finset Λ) : QuditAlgebra (fun _ : Λ => Fin 2) :=
  Matrix.of fun s s' => if s' = flipOn B s then chi A s' else 0

private theorem pauli_mul_apply (B A B' A' : Finset Λ) (s s'' : Config (fun _ : Λ => Fin 2)) :
    (pauli B A * pauli B' A') s s'' =
      chi A (flipOn B s) * if s'' = flipOn B' (flipOn B s) then chi A' s'' else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipOn B s)]
  · simp [pauli]
  · intro b _ hb
    simp [pauli, hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Two Pauli strings commute up to the sign of their symplectic form. -/
private theorem pauli_mul_comm (B A B' A' : Finset Λ) :
    pauli B A * pauli B' A' =
      ((-1 : ℂ) ^ (B ∩ A').card * (-1 : ℂ) ^ (B' ∩ A).card) • (pauli B' A' * pauli B A) := by
  ext s s''
  rw [Matrix.smul_apply, pauli_mul_apply, pauli_mul_apply, smul_eq_mul, flipOn_comm B B' s]
  by_cases h : s'' = flipOn B' (flipOn B s)
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, chi_flipOn A B, chi_flipOn A' B', chi_flipOn A' B',
      chi_flipOn A' B, chi_flipOn A B', chi_flipOn A B]
    have hd : (-1 : ℂ) ^ (B' ∩ A).card * (-1 : ℂ) ^ (B' ∩ A).card = 1 := by
      rw [← mul_pow]
      simp
    linear_combination (-((-1 : ℂ) ^ (B ∩ A).card * chi A s * (-1 : ℂ) ^ (B' ∩ A').card *
      (-1 : ℂ) ^ (B ∩ A').card * chi A' s)) * hd
  · rw [ite_eq_right h, ite_eq_right h]
    simp

private theorem pauli_mul_self (B A : Finset Λ) :
    pauli B A * pauli B A = (-1 : ℂ) ^ (B ∩ A).card • 1 := by
  ext s s''
  rw [pauli_mul_apply, flipOn_flipOn_self, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : s = s''
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, chi_flipOn, mul_assoc, chi_mul_self, mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp

private theorem star_pauli (B A : Finset Λ) :
    star (pauli B A) = (-1 : ℂ) ^ (B ∩ A).card • pauli B A := by
  ext s s'
  rw [Matrix.star_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [pauli, Matrix.of_apply]
  by_cases h : s' = flipOn B s
  · subst h
    rw [ite_eq_left (flipOn_flipOn_self B s).symm, ite_eq_left rfl, star_chi, chi_flipOn,
      ← mul_assoc, ← mul_pow]
    simp
  · rw [ite_eq_right h, ite_eq_right]
    · simp
    · intro h'
      exact h (by rw [h', flipOn_flipOn_self])

omit [Fintype Λ] in
/-- The sign of the symplectic form of a single site against a string. -/
private theorem neg_one_pow_card_singleton_inter (a : Λ) (A : Finset Λ) :
    (-1 : ℂ) ^ ({a} ∩ A).card = if a ∈ A then -1 else 1 := by
  split_ifs with h
  · rw [Finset.singleton_inter_of_mem h]
    simp
  · rw [Finset.singleton_inter_of_notMem h]
    simp

/-- Two Pauli strings with an even symplectic form commute. -/
private theorem commute_pauli {B A B' A' : Finset Λ}
    (h : (-1 : ℂ) ^ (B ∩ A').card * (-1 : ℂ) ^ (B' ∩ A).card = 1) :
    Commute (pauli B A) (pauli B' A') := by
  change _ * _ = _ * _
  rw [pauli_mul_comm, h, one_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Placement along an injective map carries a Pauli string to the string on the image. -/
private theorem placeEmbed_pauli {f : ι → Λ} (hf : Function.Injective f) (B A : Finset ι) :
    placeEmbed f (pauli B A) = pauli (B.image f) (A.image f) := by
  ext s s'
  rw [placeEmbed_apply]
  simp only [pauli, Matrix.of_apply]
  have hχ : chi (A.image f) s' = chi A (fun i => s' (f i)) := by
    rw [chi, Finset.prod_image hf.injOn]
    rfl
  have hiff : ((∀ y : Λ, (∀ i : ι, y ≠ f i) → s y = s' y) ∧
      (fun i => s' (f i)) = flipOn B (fun i => s (f i))) ↔ s' = flipOn (B.image f) s := by
    constructor
    · rintro ⟨h1, h2⟩
      funext y
      by_cases hy : ∃ i, y = f i
      · obtain ⟨i, rfl⟩ := hy
        have := congrFun h2 i
        simpa [flipOn, hf.mem_finset_image] using this
      · have hn : y ∉ B.image f := fun h => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
          exact hy ⟨i, rfl⟩
        simp only [flipOn, ite_eq_right hn]
        exact (h1 y fun i e => hy ⟨i, e⟩).symm
    · rintro rfl
      refine ⟨fun y hy => ?_, funext fun i => ?_⟩
      · have hn : y ∉ B.image f := fun h => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
          exact hy i rfl
        simp [flipOn, hn]
      · simp [flipOn, hf.mem_finset_image]
  by_cases h : s' = flipOn (B.image f) s
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h, hχ]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ y : Λ, (∀ i : ι, y ≠ f i) → s y = s' y
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

end Pauli

section PauliFamily

variable {M : Type*} [Ring M] [Algebra ℂ M]

/-- The matrix units of a pair `u`, `v` of anticommuting involutions, the images of `σ₁`, `σ₃`:
`e₀₀ = (1 + v) / 2`, `e₀₁ = e₀₀ u`, `e₁₀ = u e₀₀`, `e₁₁ = (1 - v) / 2`. -/
private def pauliFamily (u v : M) (i j : Fin 2) : M :=
  if i = 0 then
    (if j = 0 then (1 / 2 : ℂ) • (1 + v) else (1 / 2 : ℂ) • (1 + v) * u)
  else
    (if j = 0 then u * (1 / 2 : ℂ) • (1 + v) else (1 / 2 : ℂ) • (1 - v))

private theorem map_pauliFamily {B : Type*} [Ring B] [Algebra ℂ B] (f : M →ₐ[ℂ] B) (u v : M)
    (i j : Fin 2) : f (pauliFamily u v i j) = pauliFamily (f u) (f v) i j := by
  fin_cases i <;> fin_cases j <;> simp [pauliFamily]

private theorem pauliFamily_sub (u v : M) : pauliFamily u v 0 0 - pauliFamily u v 1 1 = v := by
  have h : (1 + v) - (1 - v) = (2 : ℂ) • v := by
    rw [two_smul]
    abel
  simp only [pauliFamily, ↓reduceIte, one_ne_zero]
  rw [← smul_sub, h, smul_smul]
  norm_num

private theorem commute_pauliFamily_of_commute {a u v : M} (h₁ : Commute a u) (h₂ : Commute a v)
    (i j : Fin 2) : Commute a (pauliFamily u v i j) := by
  have hp : Commute a ((1 / 2 : ℂ) • (1 + v)) :=
    ((Commute.one_right a).add_right h₂).smul_right _
  have hq : Commute a ((1 / 2 : ℂ) • (1 - v)) :=
    ((Commute.one_right a).sub_right h₂).smul_right _
  fin_cases i <;> fin_cases j
  · simpa [pauliFamily] using hp
  · simpa [pauliFamily] using hp.mul_right h₁
  · simpa [pauliFamily] using h₁.mul_right hp
  · simpa [pauliFamily] using hq

private theorem commute_pauliFamily {u v u' v' : M} (h₁ : Commute u u') (h₂ : Commute u v')
    (h₃ : Commute v u') (h₄ : Commute v v') (i j k l : Fin 2) :
    Commute (pauliFamily u v i j) (pauliFamily u' v' k l) := by
  exact commute_pauliFamily_of_commute (commute_pauliFamily_of_commute h₁.symm h₃.symm i j).symm
    (commute_pauliFamily_of_commute h₂.symm h₄.symm i j).symm k l

variable [StarRing M] [StarModule ℂ M]

private theorem isUnitFamily_pauliFamily {u v : M} (hu : u * u = 1) (hv : v * v = 1)
    (huv : u * v = -(v * u)) (su : star u = u) (sv : star v = v) :
    IsUnitFamily (α := Fin 2) (pauliFamily u v) := by
  set p : M := (1 / 2 : ℂ) • (1 + v) with hp
  set q : M := (1 / 2 : ℂ) • (1 - v) with hq
  have h1 : (1 + v) * (1 + v) = (2 : ℂ) • (1 + v) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hv, two_smul]
    abel
  have h2 : (1 - v) * (1 - v) = (2 : ℂ) • (1 - v) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hv, two_smul]
    abel
  have h3 : (1 + v) * (1 - v) = 0 := by
    simp only [mul_sub, add_mul, one_mul, mul_one, hv]
    abel
  have h4 : (1 - v) * (1 + v) = 0 := by
    simp only [mul_add, sub_mul, one_mul, mul_one, hv]
    abel
  have hpp : p * p = p := by
    rw [hp, smul_mul_smul_comm, h1, smul_smul]
    norm_num
  have hqq : q * q = q := by
    rw [hq, smul_mul_smul_comm, h2, smul_smul]
    norm_num
  have hpq : p * q = 0 := by
    rw [hp, hq, smul_mul_smul_comm, h3, smul_zero]
  have hqp : q * p = 0 := by
    rw [hp, hq, smul_mul_smul_comm, h4, smul_zero]
  have hsum : p + q = 1 := by
    rw [hp, hq, ← smul_add]
    have : 1 + v + (1 - v) = (2 : ℂ) • (1 : M) := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have hup : u * p = q * u := by
    rw [hp, hq, mul_smul_comm, smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul, huv,
      sub_eq_add_neg]
  have huq : u * q = p * u := by
    rw [hp, hq, mul_smul_comm, smul_mul_assoc, mul_sub, add_mul, mul_one, one_mul, huv,
      sub_neg_eq_add]
  have hup' : ∀ x, u * (p * x) = q * (u * x) := fun x => by
    rw [← mul_assoc, hup, mul_assoc]
  have huq' : ∀ x, u * (q * x) = p * (u * x) := fun x => by
    rw [← mul_assoc, huq, mul_assoc]
  have huu' : ∀ x, u * (u * x) = x := fun x => by
    rw [← mul_assoc, hu, one_mul]
  have hpp' : ∀ x, p * (p * x) = p * x := fun x => by
    rw [← mul_assoc, hpp]
  have hqq' : ∀ x, q * (q * x) = q * x := fun x => by
    rw [← mul_assoc, hqq]
  have hpq' : ∀ x, p * (q * x) = 0 := fun x => by
    rw [← mul_assoc, hpq, zero_mul]
  have hqp' : ∀ x, q * (p * x) = 0 := fun x => by
    rw [← mul_assoc, hqp, zero_mul]
  have hsp : star p = p := by
    rw [hp, star_smul, star_add, star_one, sv]
    norm_num
  have hsq : star q = q := by
    rw [hq, star_smul, star_sub, star_one, sv]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_two, pauliFamily, ← hp, ← hq]
    simp [mul_assoc, hu, hpp, hqq, hpq, hqp, hup, huq, hup', huq', hpp', hqq', hpq', hqp']
  · rw [Fin.sum_univ_two]
    simpa only [pauliFamily, ↓reduceIte, one_ne_zero, ← hp, ← hq] using hsum
  · simp only [Fin.forall_fin_two, pauliFamily, ← hp, ← hq]
    simp [star_mul, hsp, hsq, su]

end PauliFamily

section Sharp

variable {N : ℕ} [NeZero N] {r : ℕ}

/-- The left end `-r` of the window. -/
private def leftEnd (r : ℕ) : window r := ⟨-(r : ℤ), le_rfl, by omega⟩

/-- The positions `-r + s` and `-r + N - s` of the window, `s = ⌊N / 2⌋`: the set `-r + S` of the
proof of Proposition 9, since `S = {s}` for even `N` and `S = {s, s + 1}` for odd `N`. -/
private def stringSet (N r : ℕ) : Finset (window r) :=
  Finset.univ.filter fun w => (w : ℤ) + r = ((N / 2 : ℕ) : ℤ) ∨ (w : ℤ) + r = N - ((N / 2 : ℕ) : ℤ)

/-- The rule of Proposition 9 at the origin: `P ↦ Q_{-r}`, `Q ↦ P_{-r} ∏_{t ∈ S} Q_{-r+t}`. -/
private def sharpU (r : ℕ) : QuditAlgebra (fun _ : window r => Fin 2) := pauli ∅ {leftEnd r}

private def sharpV (N r : ℕ) : QuditAlgebra (fun _ : window r => Fin 2) :=
  pauli {leftEnd r} (stringSet N r)

private def sharpRule (N r : ℕ) (i j : Fin 2) : Matrix (window r → Fin 2) (window r → Fin 2) ℂ :=
  pauliFamily (sharpU r) (sharpV N r) i j

private theorem sharpRule_sub (N r : ℕ) : sharpRule N r 0 0 - sharpRule N r 1 1 = sharpV N r :=
  pauliFamily_sub _ _

omit [NeZero N] in
private theorem leftEnd_notMem (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) :
    leftEnd r ∉ stringSet N r := by
  intro h
  have h' := (Finset.mem_filter.mp h).2
  simp only [leftEnd] at h'
  omega

omit [NeZero N] in
private theorem isUnitFamily_sharpRule (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) :
    IsUnitFamily (sharpRule N r) := by
  have hn := leftEnd_notMem h₁ h₂
  refine isUnitFamily_pauliFamily ?_ ?_ ?_ ?_ ?_
  · rw [sharpU, pauli_mul_self]
    simp
  · rw [sharpV, pauli_mul_self, neg_one_pow_card_singleton_inter, ite_eq_right hn, one_smul]
  · rw [sharpU, sharpV, pauli_mul_comm, neg_one_pow_card_singleton_inter,
      ite_eq_left (Finset.mem_singleton_self _)]
    simp
  · rw [sharpU, star_pauli]
    simp
  · rw [sharpV, star_pauli, neg_one_pow_card_singleton_inter, ite_eq_right hn, one_smul]

/-- The site of the ring carrying the left end of the window at `x`. -/
private theorem windowEmbed_sharpU (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    windowEmbed r x (sharpU r) =
      pauli ∅ {x + (((leftEnd r : window r) : ℤ) : ZMod N)} := by
  rw [windowEmbed_eq_placeEmbed, sharpU, placeEmbed_pauli (injective_add_window hN x)]
  simp

private theorem windowEmbed_sharpV (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    windowEmbed r x (sharpV N r) =
      pauli {x + (((leftEnd r : window r) : ℤ) : ZMod N)}
        ((stringSet N r).image fun w : window r => x + ((w : ℤ) : ZMod N)) := by
  rw [windowEmbed_eq_placeEmbed, sharpV, placeEmbed_pauli (injective_add_window hN x)]
  simp

private theorem windowEmbed_pauliFamily (hN : 2 * r + 1 ≤ N) (x : ZMod N)
    (u v : QuditAlgebra (fun _ : window r => Fin 2)) (i j : Fin 2) :
    windowEmbed r x (pauliFamily u v i j) =
      pauliFamily (windowEmbed r x u) (windowEmbed r x v) i j := by
  rw [windowEmbed_eq_placeHom hN]
  exact map_pauliFamily (placeHom _ (injective_add_window hN x)).toAlgHom u v i j

omit [NeZero N] in
/-- The string of the window at `x` meets the left end of the window at `y` exactly when `y - x` is
`±s`. -/
private theorem mem_image_stringSet (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) (x y : ZMod N) :
    y + (((leftEnd r : window r) : ℤ) : ZMod N) ∈
        (stringSet N r).image (fun w : window r => x + ((w : ℤ) : ZMod N)) ↔
      y - x = ((N / 2 : ℕ) : ZMod N) ∨ y - x = -((N / 2 : ℕ) : ZMod N) := by
  have hle : ((leftEnd r : window r) : ℤ) = -(r : ℤ) := rfl
  have hmem : ∀ w : window r, w ∈ stringSet N r ↔
      ((w : ℤ) + r = ((N / 2 : ℕ) : ℤ) ∨ (w : ℤ) + r = N - ((N / 2 : ℕ) : ℤ)) := fun w => by
    rw [stringSet, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hb : 1 ≤ N / 2 ∧ N / 2 ≤ 2 * r ∧ N ≤ N / 2 + 2 * r := by omega
  generalize N / 2 = s at hmem hb ⊢
  obtain ⟨hb1, hb2, hb3⟩ := hb
  rw [hle]
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp h
    have e : y - x = (((w : ℤ) + r : ℤ) : ZMod N) := by
      push_cast at he ⊢
      linear_combination -he
    rcases (hmem w).mp hw with h1 | h2
    · left
      rw [e, h1]
      simp
    · right
      rw [e, h2]
      push_cast
      rw [ZMod.natCast_self]
      ring
  · rintro (h | h)
    · refine Finset.mem_image.mpr ⟨⟨-(r : ℤ) + (s : ℤ), by omega, by omega⟩,
        (hmem _).mpr (Or.inl (by simp)), ?_⟩
      push_cast
      linear_combination -h
    · refine Finset.mem_image.mpr ⟨⟨-(r : ℤ) + N - (s : ℤ), by omega, by omega⟩,
        (hmem _).mpr (Or.inr (by simp only []; ring)), ?_⟩
      push_cast
      rw [ZMod.natCast_self]
      linear_combination -h

/-- The placed rules at different sites of the ring commute: the images of `σ₃` at `x` and `y`
anticommute at the factor where `P_{x-r}` meets the string at `y` exactly when `P_{y-r}` meets the
string at `x`, since `S = -S` modulo `N`, so that the number of anticommuting factors is even. -/
private theorem commute_windowEmbed_sharpRule (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) {x y : ZMod N}
    (hxy : x ≠ y) (i j k l : Fin 2) :
    Commute (windowEmbed r x (sharpRule N r i j)) (windowEmbed r y (sharpRule N r k l)) := by
  rw [sharpRule, sharpRule, windowEmbed_pauliFamily h₁, windowEmbed_pauliFamily h₁,
    windowEmbed_sharpU h₁, windowEmbed_sharpU h₁, windowEmbed_sharpV h₁, windowEmbed_sharpV h₁]
  have hne : x + (((leftEnd r : window r) : ℤ) : ZMod N) ≠
      y + (((leftEnd r : window r) : ℤ) : ZMod N) := fun h => hxy (add_right_cancel h)
  refine commute_pauliFamily ?_ ?_ ?_ ?_ i j k l
  · exact commute_pauli (by simp)
  · refine commute_pauli ?_
    rw [Finset.empty_inter, neg_one_pow_card_singleton_inter,
      ite_eq_right (by simpa using hne.symm)]
    simp
  · refine commute_pauli ?_
    rw [Finset.empty_inter, neg_one_pow_card_singleton_inter, ite_eq_right (by simpa using hne)]
    simp
  · refine commute_pauli ?_
    rw [neg_one_pow_card_singleton_inter, neg_one_pow_card_singleton_inter]
    have hsym : ∀ a b : ZMod N, (a = ((N / 2 : ℕ) : ZMod N) ∨ a = -((N / 2 : ℕ) : ZMod N)) →
        b = -a → (b = ((N / 2 : ℕ) : ZMod N) ∨ b = -((N / 2 : ℕ) : ZMod N)) := by
      rintro a b (h | h) rfl
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, neg_neg])
    have hiff : (x + (((leftEnd r : window r) : ℤ) : ZMod N)) ∈
          (stringSet N r).image (fun w : window r => y + ((w : ℤ) : ZMod N)) ↔
        (y + (((leftEnd r : window r) : ℤ) : ZMod N)) ∈
          (stringSet N r).image (fun w : window r => x + ((w : ℤ) : ZMod N)) := by
      rw [mem_image_stringSet h₁ h₂ y x, mem_image_stringSet h₁ h₂ x y]
      exact ⟨fun h => hsym _ _ h (neg_sub x y).symm, fun h => hsym _ _ h (neg_sub y x).symm⟩
    by_cases hm : (x + (((leftEnd r : window r) : ℤ) : ZMod N)) ∈
        (stringSet N r).image (fun w : window r => y + ((w : ℤ) : ZMod N))
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
      norm_num
    · rw [ite_eq_right hm, ite_eq_right (hiff.not.mp hm)]
      norm_num

omit [Fintype α] [DecidableEq α] in
/-- Commutation in the target of an injective homomorphism pulls back. -/
private theorem commute_of_map {M M' F : Type*} [Mul M] [Mul M'] [FunLike F M M']
    [MulHomClass F M M'] (f : F) (hf : Function.Injective f) {a b : M} {a' b' : M'}
    (ha : f a = a') (hb : f b = b') (h : Commute a' b') : Commute a b := by
  subst ha hb
  exact hf (by rw [map_mul, map_mul]; exact h.eq)

omit [NeZero N] in
/-- On `ℤ` the strings of the rule of Proposition 9 at `0` and at `s` meet at the single site
`s - r`, where `P_{s-r}` meets `Q_{-r+s}`, so that they anticommute and, being invertible, do not
commute. -/
private theorem not_commute_placeEmbed_sharpV (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) {s : ℤ}
    (hs : s = ((N / 2 : ℕ) : ℤ)) (f₀ f₁ : window r → Set.Icc (-(r : ℤ)) (s + r))
    (hf₀' : ∀ w, (f₀ w : ℤ) = w) (hf₁' : ∀ w, (f₁ w : ℤ) = s + w) :
    ¬ Commute (placeEmbed f₀ (sharpV N r)) (placeEmbed f₁ (sharpV N r)) := by
  intro hXY
  have hs0 : 0 < s := by omega
  have hsr : s ≤ 2 * r := by omega
  have hf₀ : Function.Injective f₀ := fun u v h => Subtype.ext (by
    have := congrArg Subtype.val h
    rwa [hf₀', hf₀'] at this)
  have hf₁ : Function.Injective f₁ := fun u v h => Subtype.ext (by
    have := congrArg Subtype.val h
    rw [hf₁', hf₁'] at this
    omega)
  rw [sharpV, placeEmbed_pauli hf₀, placeEmbed_pauli hf₁] at hXY
  simp only [Finset.image_singleton] at hXY
  replace hXY := hXY.eq
  have hl : ((f₀ (leftEnd r)) : ℤ) = -(r : ℤ) := hf₀' _
  have hn0 : f₀ (leftEnd r) ∉ (stringSet N r).image f₁ := by
    intro h
    obtain ⟨w, -, he⟩ := Finset.mem_image.mp h
    have h1 := congrArg Subtype.val he
    have h2 := w.2.1
    rw [hf₁', hl] at h1
    omega
  have hm1 : f₁ (leftEnd r) ∈ (stringSet N r).image f₀ := by
    refine Finset.mem_image.mpr ⟨⟨s - r, by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by simp only []; omega)⟩,
      Subtype.ext ?_⟩
    rw [hf₀', hf₁']
    change s - r = s + -(r : ℤ)
    ring
  have hanti := pauli_mul_comm {f₀ (leftEnd r)} ((stringSet N r).image f₀) {f₁ (leftEnd r)}
    ((stringSet N r).image f₁)
  rw [neg_one_pow_card_singleton_inter, neg_one_pow_card_singleton_inter, ite_eq_right hn0,
    ite_eq_left hm1, one_mul, neg_smul, one_smul, hXY] at hanti
  set X := pauli {f₀ (leftEnd r)} ((stringSet N r).image f₀)
  set Y := pauli {f₁ (leftEnd r)} ((stringSet N r).image f₁)
  have hYX : Y * X = 0 := by
    have h2 : (2 : ℂ) • (Y * X) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hanti]
      simp
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hX := pauli_mul_self {f₀ (leftEnd r)} ((stringSet N r).image f₀)
  have hY := pauli_mul_self {f₁ (leftEnd r)} ((stringSet N r).image f₁)
  have hzero : Y * Y * (X * X) = 0 := by
    calc Y * Y * (X * X) = Y * (Y * X) * X := by simp only [mul_assoc]
      _ = 0 := by rw [hYX, mul_zero, zero_mul]
  rw [hX, hY, smul_mul_smul_comm, one_mul] at hzero
  exact one_ne_zero ((smul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))))

omit [NeZero N] in
/-- The rule of Proposition 9 is not a local rule on the chain: the placements of a local rule on
the chain commute, while the images of `σ₃` at `0` and at `s` do not. -/
private theorem not_isChainRule_sharpRule (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) (a₀ : Fin 2) :
    ¬ IsChainRule a₀ r (sharpRule N r) := by
  intro hc
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((N / 2 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by omega
  have h0 : Commute (chainPlace a₀ r 0 (sharpV N r)) (chainPlace a₀ r s (sharpV N r)) := by
    have e := sharpRule_sub N r
    have h := ((hc.commute s hs0.ne' 0 0 0 0).sub_right (hc.commute s hs0.ne' 0 0 1 1)).sub_left
      ((hc.commute s hs0.ne' 1 1 0 0).sub_right (hc.commute s hs0.ne' 1 1 1 1))
    simp only [← map_sub, e] at h
    exact h
  let f₀ : window r → Set.Icc (-(r : ℤ)) (s + r) := fun w => ⟨w, w.2.1, by linarith [w.2.2]⟩
  let f₁ : window r → Set.Icc (-(r : ℤ)) (s + r) :=
    fun w => ⟨s + w, by linarith [w.2.1], by linarith [w.2.2]⟩
  exact not_commute_placeEmbed_sharpV h₁ h₂ hs f₀ f₁ (fun _ => rfl) (fun _ => rfl)
    (commute_of_map (quasiLocalEmbed (chainRef a₀) (Set.Icc (-(r : ℤ)) (s + r)))
      (quasiLocalEmbed_injective _ _)
      (quasiLocalEmbed_placeEmbed f₀ (x := 0) (fun w => by simp [f₀]) (sharpV N r))
      (quasiLocalEmbed_placeEmbed f₁ (x := s) (fun _ => rfl) (sharpV N r)) h0)


/-- A star-subalgebra of the algebra of a ring that contains the matrix units of a site contains the
algebra of the site. -/
private theorem quditNet_singleton_le {R : StarSubalgebra ℂ (QuditAlgebra (fun _ : ZMod N => α))}
    {x : ZMod N} (h : ∀ i j, siteUnit (σ := fun _ : ZMod N => α) x i j ∈ R) (a : α) :
    quditNet (fun _ : ZMod N => α) {x} ≤ R := by
  intro M hM
  have hM' : M ∈ quditNet (fun _ : ZMod N => α) (insert x ∅) := by
    rwa [insert_empty_eq]
  obtain ⟨C, hC, rfl⟩ := exists_expansion_siteUnit (Set.notMem_empty x) hM'
  refine sum_mem fun i _ => sum_mem fun j _ => mul_mem (h i j) ?_
  rw [eq_smul_one_of_mem_quditNet_empty (hC i j) (fun _ => a)]
  exact R.smul_mem (one_mem _) _

/-- U4.3, Proposition 9 (sharpness of the bound): for qubits and `2 r + 1 ≤ N ≤ 4 r`, which forces
`r ≥ 1`, there is a star-automorphism `φ` of the algebra of the ring that commutes with the
translations, has range `r` and acts by the placements of a family `G`, so that `G` is a local rule
on the ring of `N` sites, while `G` is not a local rule on the chain. With `s = N / 2` for even `N`
and `s = (N - 1) / 2` for odd `N`, and `P_x`, `Q_x` the Pauli matrices `σ₁`, `σ₃` at `x`, it is the
automorphism `P_x ↦ u_x = Q_{x-r}`, `Q_x ↦ v_x = P_{x-r} ∏_{t ∈ S} Q_{x-r+t}`, where `S = {s}` or
`S = {s, s + 1}`. Formalizing it is decision 3 of the proposal. -/
theorem exists_ringAut_not_isChainRule {N : ℕ} [NeZero N] {r : ℕ}
    (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) (a₀ : Fin 2) :
    ∃ (φ : QuditAlgebra (fun _ : ZMod N => Fin 2) ≃⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => Fin 2))
      (G : Fin 2 → Fin 2 → Matrix (window r → Fin 2) (window r → Fin 2) ℂ),
      (∀ (a : ZMod N) (b : QuditAlgebra (fun _ : ZMod N => Fin 2)),
        φ (ringTranslation N (Fin 2) (Multiplicative.ofAdd a) b) =
          ringTranslation N (Fin 2) (Multiplicative.ofAdd a) (φ b)) ∧
      (∀ x : ZMod N, (quditNet (fun _ : ZMod N => Fin 2) {x}).map φ.toStarAlgHom ≤
        quditNet (fun _ : ZMod N => Fin 2) ({x} + ringNbhd N r)) ∧
      (∀ (x : ZMod N) (i j : Fin 2),
        φ (siteUnit (σ := fun _ : ZMod N => Fin 2) x i j) = windowEmbed r x (G i j)) ∧
      IsRingRule N r G ∧ ¬ IsChainRule a₀ r G := by
  have hfam := isUnitFamily_sharpRule (N := N) (r := r) h₁ h₂
  have hπ : ∀ x : ZMod N, (windowEmbed r x : Matrix (window r → Fin 2) (window r → Fin 2) ℂ → _) =
      placeHom _ (injective_add_window h₁ x) := fun x => windowEmbed_eq_placeHom h₁ x
  have hmul : ∀ (x : ZMod N) (i j k l : Fin 2),
      windowEmbed r x (sharpRule N r i j) * windowEmbed r x (sharpRule N r k l) =
        if j = k then windowEmbed r x (sharpRule N r i l) else 0 := by
    intro x i j k l
    rw [hπ, ← map_mul, hfam.mul]
    split_ifs <;> simp
  have hsum : ∀ x : ZMod N, ∑ i, windowEmbed r x (sharpRule N r i i) = 1 := by
    intro x
    rw [hπ, ← map_sum, hfam.sum_self, map_one]
  have hstar : ∀ (x : ZMod N) (i j : Fin 2),
      star (windowEmbed r x (sharpRule N r i j)) = windowEmbed r x (sharpRule N r j i) := by
    intro x i j
    rw [hπ, ← map_star, hfam.star_eq]
  have hcomm : ∀ x y : ZMod N, x ≠ y → ∀ i j k l : Fin 2,
      Commute (windowEmbed r x (sharpRule N r i j)) (windowEmbed r y (sharpRule N r k l)) :=
    fun _ _ hxy i j k l => commute_windowEmbed_sharpRule h₁ h₂ hxy i j k l
  obtain ⟨φ₀, hφ₀⟩ := exists_starAlgHom_siteUnit (Λ := ZMod N) (β := Fin 2)
    (fun x i j => windowEmbed r x (sharpRule N r i j)) hmul hsum hstar hcomm
  have hinj : Function.Injective φ₀ :=
    injective_of_unital (n := Config (fun _ : ZMod N => Fin 2)) _
  have hsurj : Function.Surjective φ₀ :=
    (LinearMap.injective_iff_surjective (f := φ₀.toAlgHom.toLinearMap)).mp hinj
  refine ⟨StarAlgEquiv.ofBijective φ₀ ⟨hinj, hsurj⟩, sharpRule N r, fun a b => ?_, fun x => ?_,
    hφ₀, ⟨hfam, hcomm⟩, not_isChainRule_sharpRule h₁ h₂ a₀⟩
  · have h := starAlgHom_ext_siteUnit
      (φ := φ₀.comp (ringTranslation N (Fin 2) (Multiplicative.ofAdd a)).toStarAlgHom)
      (ψ := (ringTranslation N (Fin 2) (Multiplicative.ofAdd a)).toStarAlgHom.comp φ₀)
      fun x i j => by
        change φ₀ (ringTranslation N (Fin 2) (Multiplicative.ofAdd a)
            (siteUnit (σ := fun _ : ZMod N => Fin 2) x i j)) =
          ringTranslation N (Fin 2) (Multiplicative.ofAdd a)
            (φ₀ (siteUnit (σ := fun _ : ZMod N => Fin 2) x i j))
        rw [ringTranslation_siteUnit, hφ₀, hφ₀, ringTranslation_windowEmbed]
    exact DFunLike.congr_fun h b
  · rw [StarSubalgebra.map_le_iff_le_comap]
    refine quditNet_singleton_le (fun i j => ?_) a₀
    change φ₀ _ ∈ quditNet (fun _ : ZMod N => Fin 2) ({x} + ringNbhd N r)
    rw [hφ₀]
    exact windowEmbed_mem r x _

/-- U4.3, Corollary 10: for qubits and `2 r + 1 ≤ N ≤ 4 r`, the map `T ↦ T_N` is not onto: the
automorphism of Proposition 9 is not the wrapping of an automaton on the chain. -/
theorem exists_ringAut_ne_wrap {N : ℕ} [NeZero N] {r : ℕ}
    (h₁ : 2 * r + 1 ≤ N) (h₂ : N ≤ 4 * r) (a₀ : Fin 2) :
    ∃ φ : QuditAlgebra (fun _ : ZMod N => Fin 2) ≃⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => Fin 2),
      (∀ (a : ZMod N) (b : QuditAlgebra (fun _ : ZMod N => Fin 2)),
        φ (ringTranslation N (Fin 2) (Multiplicative.ofAdd a) b) =
          ringTranslation N (Fin 2) (Multiplicative.ofAdd a) (φ b)) ∧
      (∀ x : ZMod N, (quditNet (fun _ : ZMod N => Fin 2) {x}).map φ.toStarAlgHom ≤
        quditNet (fun _ : ZMod N => Fin 2) ({x} + ringNbhd N r)) ∧
      ∀ (T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀))
        (hT : IsAutomatonOfRange a₀ r T), hT.wrap N (by omega) ≠ φ := by
  obtain ⟨φ, G, hcov, hloc, hG, -, hnot⟩ := exists_ringAut_not_isChainRule h₁ h₂ a₀
  refine ⟨φ, hcov, hloc, fun T hT hw => hnot ?_⟩
  have hrule : G = hT.localRule := by
    funext i j
    apply windowEmbed_injective (N := N) h₁ 0
    rw [← hG, ← hw, hT.wrap_siteUnit]
  rw [hrule]
  exact hT.isChainRule

end Sharp

/-! ### Locality on regions -/

section Region

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- U4.3, Lemma 16(b): locality on every region, `T(𝒜(O)) ⊆ 𝒜(O + W)`, from locality on sites, by
`qlNet_finset_le` on finite regions and the closure lemma `qlNet_subset_of_isClosed` on the
others. -/
theorem IsAutomatonOfRange.map_qlNet_add_le (hT : IsAutomatonOfRange a₀ r T) (O : Set ℤ) :
    (qlNet (chainRef a₀) O).map T ≤ qlNet (chainRef a₀) (O + window r) := by
  have hT1 : Continuous T := (isometry_starAlgHom T).continuous
  have hcl : IsClosed (T ⁻¹' (qlNet (chainRef a₀) (O + window r) :
      Set (quasiLocalAlgebra (chainRef a₀)))) :=
    ((qlNet (chainRef a₀)).isClosed _).preimage hT1
  have h := qlNet_subset_of_isClosed hcl fun X hX m => by
    have h1 : qlNet (chainRef a₀) (X : Set ℤ) ≤ (qlNet (chainRef a₀) (O + window r)).comap T :=
      qlNet_finset_le X fun x hx => by
        rw [← StarSubalgebra.map_le_iff_le_comap]
        refine (hT.map_qlNet_le x).trans ((qlNet (chainRef a₀)).toOrderHom.monotone ?_)
        rintro u ⟨hu1, hu2⟩
        exact Set.mem_add.mpr ⟨x, hX hx, u - x, ⟨by omega, by omega⟩, by omega⟩
    exact h1 (mem_qlNet_iff_exists_quasiLocalEmbed.mpr ⟨m, rfl⟩)
  rintro _ ⟨a, ha, rfl⟩
  exact h ha

end Region

/-! ### Surjectivity on the chain -/

section Surjective

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- The ring window is symmetric. -/
theorem neg_ringNbhd (N r : ℕ) : -ringNbhd N r = ringNbhd N r := by
  ext y
  simp only [ringNbhd, Set.mem_neg, Set.mem_image, window, Set.mem_Icc]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, hw⟩
    exact ⟨-w, ⟨by omega, by omega⟩, by rw [Int.cast_neg, hw, neg_neg]⟩
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨-w, ⟨by omega, by omega⟩, by rw [Int.cast_neg]⟩

/-- U4.3, Lemma 11: the inverse of `T_N` maps the algebra of a site into that of its window. This
is `symm_apply_mem_transposeNbhd` for the qudit net of the ring, with `transposeNbhd_add` and
`neg_ringNbhd`. -/
theorem IsAutomatonOfRange.map_quditNet_symm_wrap_le {N : ℕ} [NeZero N]
    (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    (quditNet (fun _ : ZMod N => α) {x}).map (hT.wrap N hN).symm.toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r) := by
  rintro _ ⟨a, ha, rfl⟩
  have h := symm_apply_mem_transposeNbhd (V := ZMod N) quditNet_isLocallyCommutative
    quditNet_isHaagDualOnSites (hT.wrap N hN) (fun O => O + ringNbhd N r)
    (fun y c hc => hT.map_quditNet_wrap_le hN {y} ⟨c, hc, rfl⟩) ha
  rw [transposeNbhd_add, neg_ringNbhd] at h
  exact h

private theorem IsAutomatonOfRange.map_quasiLocalEmbed_mem (hT : IsAutomatonOfRange a₀ r T)
    (m : Matrix (window r → α) (window r → α) ℂ) :
    ((quasiLocalAlgebra (chainRef a₀)).subtype.comp T)
      (quasiLocalEmbed (chainRef a₀) (window r) m) ∈
      quasiLocalNet (chainRef a₀) (window (2 * r)) := by
  have h : T (quasiLocalEmbed (chainRef a₀) (window r) m) ∈
      qlNet (chainRef a₀) (window r + window r) :=
    hT.map_qlNet_add_le _ ⟨_, mem_qlNet_iff_exists_quasiLocalEmbed.mpr ⟨m, rfl⟩, rfl⟩
  refine mem_qlNet.mp ((qlNet (chainRef a₀)).toOrderHom.monotone ?_ h)
  rintro _ ⟨u, ⟨h1, h2⟩, v, ⟨h3, h4⟩, rfl⟩
  change -((2 * r : ℕ) : ℤ) ≤ u + v ∧ u + v ≤ ((2 * r : ℕ) : ℤ)
  constructor <;> push_cast <;> omega

/-- U4.3, Lemma 12: on the chain, `T` maps the matrices on the window of `r` into those on the
window of `2 r`; the star-homomorphism `φ` with `T ι_W = ι_{W'} φ`, `W' = window (2 r)`. -/
def IsAutomatonOfRange.windowHom (hT : IsAutomatonOfRange a₀ r T) :
    Matrix (window r → α) (window r → α) ℂ →⋆ₐ[ℂ]
      Matrix (window (2 * r) → α) (window (2 * r) → α) ℂ :=
  (localEmbedEquiv (chainRef a₀) (window (2 * r))).symm.toStarAlgHom.comp
    (StarAlgHom.codRestrict
      (((quasiLocalAlgebra (chainRef a₀)).subtype.comp T).comp
        (quasiLocalEmbed (chainRef a₀) (window r))) _ hT.map_quasiLocalEmbed_mem)

omit [Fintype α] [DecidableEq α] in
/-- The inverse of an isomorphism onto a star-subalgebra, composed with a corestriction. -/
private theorem coe_apply_symm_comp_codRestrict {M M' B : Type*} [Ring M] [Ring M'] [Ring B]
    [Algebra ℂ M] [Algebra ℂ M'] [Algebra ℂ B] [StarRing M] [StarRing M'] [StarRing B]
    [StarModule ℂ B] (S : StarSubalgebra ℂ B) (e : M ≃⋆ₐ[ℂ] S) (Ψ : M' →⋆ₐ[ℂ] B)
    (hΨ : ∀ x, Ψ x ∈ S) (m : M') :
    (e ((e.symm.toStarAlgHom.comp (Ψ.codRestrict S hΨ)) m) : B) = Ψ m :=
  congrArg Subtype.val (e.apply_symm_apply _)

/-- U4.3, Lemma 12: `T ι_W = ι_{W'} φ`. -/
theorem IsAutomatonOfRange.map_quasiLocalEmbed_window (hT : IsAutomatonOfRange a₀ r T)
    (m : Matrix (window r → α) (window r → α) ℂ) :
    T (quasiLocalEmbed (chainRef a₀) (window r) m) =
      quasiLocalEmbed (chainRef a₀) (window (2 * r)) (hT.windowHom m) := by
  have h1 := coe_apply_symm_comp_codRestrict _ (localEmbedEquiv (chainRef a₀) (window (2 * r)))
    (((quasiLocalAlgebra (chainRef a₀)).subtype.comp T).comp
      (quasiLocalEmbed (chainRef a₀) (window r))) hT.map_quasiLocalEmbed_mem m
  have h2 : (localEmbedEquiv (chainRef a₀) (window (2 * r)) (hT.windowHom m) :
      ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) =
      (quasiLocalEmbed (chainRef a₀) (window (2 * r)) (hT.windowHom m) :
        ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) :=
    (coe_localEmbedEquiv_apply _ _ _).trans (coe_quasiLocalEmbed_apply _ _ _).symm
  exact Subtype.ext (h1.symm.trans h2)

/-- The homomorphism `φ` on the matrix units of a site `w` of the window: `G_{ij}` placed in the
window of `2 r` along `v ↦ w + v`. -/
private theorem IsAutomatonOfRange.windowHom_siteUnit (hT : IsAutomatonOfRange a₀ r T)
    (w : window r) (f : window r → window (2 * r)) (hf : ∀ v, (f v : ℤ) = w + v) (i j : α) :
    hT.windowHom (siteUnit (σ := fun _ : window r => α) w i j) =
      placeEmbed f (hT.localRule i j) := by
  apply quasiLocalEmbed_injective (chainRef a₀) (window (2 * r))
  rw [← hT.map_quasiLocalEmbed_window, quasiLocalEmbed_siteUnit_window, hT.map_quasiLocalUnit,
    quasiLocalEmbed_placeEmbed f hf]

/-- U4.3, Lemma 12: on a ring of at least `4 r + 1` sites, where `window (2 r)` is placed
injectively, the same homomorphism computes `T_N` on the window of the origin, `π'_0 φ = T_N π_0`.
Both sides are unital star-homomorphisms of `M_W` and agree on the matrix units of the sites of
`W`. -/
theorem IsAutomatonOfRange.windowEmbed_windowHom {N : ℕ} [NeZero N]
    (hT : IsAutomatonOfRange a₀ r T) (hN : 4 * r + 1 ≤ N)
    (m : Matrix (window r → α) (window r → α) ℂ) :
    windowEmbed (2 * r) (0 : ZMod N) (hT.windowHom m) =
      hT.wrap N (by omega) (windowEmbed r 0 m) := by
  have : Nonempty α := ⟨a₀⟩
  have hN2 : 2 * r + 1 ≤ N := by omega
  have hN' : 2 * (2 * r) + 1 ≤ N := by omega
  have hc₁ := injective_add_window (N := N) hN2 0
  have hc₂ := injective_add_window (N := N) hN' 0
  have key : (placeHom (α := α) _ hc₂).comp hT.windowHom =
      (hT.wrap N hN2).toStarAlgHom.comp (placeHom (α := α) _ hc₁) := by
    refine starAlgHom_ext_siteUnit (Λ := window r) fun w i j => ?_
    change placeHom (α := α) _ hc₂ (hT.windowHom (siteUnit (σ := fun _ : window r => α) w i j)) =
      hT.wrap N hN2 (placeHom (α := α) _ hc₁ (siteUnit (σ := fun _ : window r => α) w i j))
    let f : window r → window (2 * r) := fun v =>
      ⟨w + v, by
        have h1 := w.2.1
        have h2 := v.2.1
        push_cast
        omega, by
        have h1 := w.2.2
        have h2 := v.2.2
        push_cast
        omega⟩
    have hf : Function.Injective f := fun u v h => Subtype.ext (by
      have := congrArg Subtype.val h
      simpa [f] using this)
    rw [hT.windowHom_siteUnit w f (fun _ => rfl), placeHom_apply, placeHom_apply,
      placeEmbed_siteUnit hc₁, hT.wrap_siteUnit, ← placeEmbed_comp hc₂,
      windowEmbed_eq_placeEmbed]
    refine congrArg (fun F => placeEmbed F (hT.localRule i j)) (funext fun v => ?_)
    simp [f]
  have h := DFunLike.congr_fun key m
  change placeHom (α := α) _ hc₂ (hT.windowHom m) = hT.wrap N hN2 (placeHom (α := α) _ hc₁ m) at h
  rwa [placeHom_apply, placeHom_apply] at h

/-- On a ring of at least `4 r + 1` sites, `T_N⁻¹(E^0_{ij})` is the placement of a matrix `H` on the
window, and `T(ι_W(H)) = E^0_{ij}` on the chain (U4.3, proof of Proposition 13). -/
private theorem IsAutomatonOfRange.exists_rule_ring {N : ℕ} [NeZero N]
    (hT : IsAutomatonOfRange a₀ r T) (hN : 4 * r + 1 ≤ N) (i j : α) :
    ∃ H : Matrix (window r → α) (window r → α) ℂ,
      windowEmbed r (0 : ZMod N) H =
          (hT.wrap N (by omega)).symm (siteUnit (σ := fun _ : ZMod N => α) 0 i j) ∧
        T (quasiLocalEmbed (chainRef a₀) (window r) H) =
          quasiLocalEmbed (chainRef a₀) {0} (originUnit i j) := by
  have : Nonempty α := ⟨a₀⟩
  have hN2 : 2 * r + 1 ≤ N := by omega
  have hN' : 2 * (2 * r) + 1 ≤ N := by omega
  obtain ⟨H, hH⟩ := exists_windowEmbed_eq hN2 0 (hT.map_quditNet_symm_wrap_le hN2 0
    ⟨_, mem_localAlgebra.mpr (isLocal_siteUnit _ i j), rfl⟩)
  refine ⟨H, hH, ?_⟩
  have h1 : windowEmbed (2 * r) (0 : ZMod N) (hT.windowHom H) =
      siteUnit (σ := fun _ : ZMod N => α) 0 i j := by
    rw [hT.windowEmbed_windowHom hN, hH]
    exact StarAlgEquiv.apply_symm_apply _ _
  have ho : (0 : ℤ) ∈ window (2 * r) := by
    constructor <;> simp
  have h2 : windowEmbed (2 * r) (0 : ZMod N)
      (siteUnit (σ := fun _ : window (2 * r) => α) ⟨0, ho⟩ i j) =
      siteUnit (σ := fun _ : ZMod N => α) 0 i j := by
    rw [windowEmbed_eq_placeEmbed, placeEmbed_siteUnit (injective_add_window hN' 0)]
    simp
  have h3 := windowEmbed_injective (α := α) hN' (0 : ZMod N) (h1.trans h2.symm)
  rw [hT.map_quasiLocalEmbed_window, h3, quasiLocalEmbed_siteUnit_window]
  rfl

/-- U4.3, Proposition 13: the local rule of the inverse. There are matrices `H_{ij}` on the letters
of the window with `T(ι_W(H_{ij})) = E^0_{ij}`. -/
theorem IsAutomatonOfRange.exists_inverseRule (hT : IsAutomatonOfRange a₀ r T) :
    ∃ H : α → α → Matrix (window r → α) (window r → α) ℂ, ∀ i j,
      T (quasiLocalEmbed (chainRef a₀) (window r) (H i j)) =
        quasiLocalEmbed (chainRef a₀) {0} (originUnit i j) := by
  have : NeZero (4 * r + 1) := ⟨by omega⟩
  choose H hH using fun i j => hT.exists_rule_ring (N := 4 * r + 1) le_rfl i j
  exact ⟨H, fun i j => (hH i j).2⟩

/-- The family of `exists_inverseRule`. -/
def IsAutomatonOfRange.inverseRule (hT : IsAutomatonOfRange a₀ r T) :
    α → α → Matrix (window r → α) (window r → α) ℂ :=
  hT.exists_inverseRule.choose

theorem IsAutomatonOfRange.map_quasiLocalEmbed_inverseRule (hT : IsAutomatonOfRange a₀ r T)
    (i j : α) :
    T (quasiLocalEmbed (chainRef a₀) (window r) (hT.inverseRule i j)) =
      quasiLocalEmbed (chainRef a₀) {0} (originUnit i j) :=
  hT.exists_inverseRule.choose_spec i j

/-- U4.3, Theorem 14 (SW, Corollary 7, for every range): an automaton of range `r` on the chain is
isometric, hence injective, as every unital star-homomorphism of the quasi-local algebra is. -/
theorem IsAutomatonOfRange.isometry (_hT : IsAutomatonOfRange a₀ r T) : Isometry T :=
  isometry_starAlgHom T

/-- The rule of the inverse is unique; on every ring of at least `4 r + 1` sites it is the rule of
`T_N⁻¹`, which therefore does not depend on `N`. -/
theorem IsAutomatonOfRange.windowEmbed_inverseRule {N : ℕ} [NeZero N]
    (hT : IsAutomatonOfRange a₀ r T) (hN : 4 * r + 1 ≤ N) (i j : α) :
    windowEmbed r (0 : ZMod N) (hT.inverseRule i j) =
      (hT.wrap N (by omega)).symm (siteUnit (σ := fun _ : ZMod N => α) 0 i j) := by
  obtain ⟨H, hH1, hH2⟩ := hT.exists_rule_ring hN i j
  have h : hT.inverseRule i j = H := quasiLocalEmbed_injective (chainRef a₀) (window r)
    (hT.isometry.injective ((hT.map_quasiLocalEmbed_inverseRule i j).trans hH2.symm))
  rw [h, hH1]

/-- The placed rule of the inverse: `T(π^ℤ_x(H_{ij})) = E^x_{ij}` (U4.3, the display of the proof of
Theorem 14). -/
theorem IsAutomatonOfRange.map_chainPlace_inverseRule (hT : IsAutomatonOfRange a₀ r T) (x : ℤ)
    (i j : α) :
    T (chainPlace a₀ r x (hT.inverseRule i j)) = quasiLocalUnit (chainRef a₀) x i j := by
  exact (hT.map_qlAut _ _).trans ((congrArg (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd x))
    (hT.map_quasiLocalEmbed_inverseRule i j)).trans ((qlAut_quasiLocalUnit x 0 i j).trans
      (congrArg (fun y => quasiLocalUnit (chainRef a₀) y i j) (zero_add x))))

/-- U4.3, Theorem 14: an automaton of range `r` on the chain is onto. -/
theorem IsAutomatonOfRange.surjective (hT : IsAutomatonOfRange a₀ r T) :
    Function.Surjective T :=
  surjective_of_qlNet_singleton_le_range T fun _ =>
    qlNet_singleton_le fun i j => ⟨_, hT.map_chainPlace_inverseRule _ i j⟩

/-- U4.3, Theorem 14: an automaton of range `r` on the chain is bijective. -/
theorem IsAutomatonOfRange.bijective (hT : IsAutomatonOfRange a₀ r T) : Function.Bijective T :=
  ⟨hT.isometry.injective, hT.surjective⟩

/-- U4.3, Theorem 14: the star-automorphism of an automaton of range `r`. -/
def IsAutomatonOfRange.toEquiv (hT : IsAutomatonOfRange a₀ r T) :
    quasiLocalAlgebra (chainRef a₀) ≃⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀) :=
  StarAlgEquiv.ofBijective T hT.bijective

theorem IsAutomatonOfRange.toEquiv_apply (hT : IsAutomatonOfRange a₀ r T)
    (b : quasiLocalAlgebra (chainRef a₀)) : hT.toEquiv b = T b :=
  rfl

private theorem IsAutomatonOfRange.toEquiv_symm_quasiLocalUnit (hT : IsAutomatonOfRange a₀ r T)
    (x : ℤ) (i j : α) :
    hT.toEquiv.symm (quasiLocalUnit (chainRef a₀) x i j) =
      chainPlace a₀ r x (hT.inverseRule i j) :=
  (StarAlgEquiv.symm_apply_eq _).mpr (hT.map_chainPlace_inverseRule x i j).symm

/-- U4.3, Theorem 14: the inverse is an automaton of the same range `r`. -/
theorem IsAutomatonOfRange.symm (hT : IsAutomatonOfRange a₀ r T) :
    IsAutomatonOfRange a₀ r hT.toEquiv.symm.toStarAlgHom where
  map_qlAut g b := by
    change hT.toEquiv.symm (qlAut (chainRef_smul a₀) g b) =
      qlAut (chainRef_smul a₀) g (hT.toEquiv.symm b)
    refine (StarAlgEquiv.symm_apply_eq _).mpr ?_
    exact (congrArg (qlAut (chainRef_smul a₀) g) (hT.toEquiv.apply_symm_apply b).symm).trans
      (hT.map_qlAut g (hT.toEquiv.symm b)).symm
  map_qlNet_le x := map_qlNet_singleton_le fun i j =>
    mem_of_eq (hT.toEquiv_symm_quasiLocalUnit x i j) (chainPlace_mem x _)

/-- U4.3, Theorem 14: its local rule is the rule of Proposition 13. -/
theorem IsAutomatonOfRange.localRule_symm (hT : IsAutomatonOfRange a₀ r T) :
    hT.symm.localRule = hT.inverseRule := by
  refine (hT.symm.localRule_unique fun i j => ?_).symm
  exact (StarAlgEquiv.symm_apply_eq hT.toEquiv).mpr (hT.map_quasiLocalEmbed_inverseRule i j).symm

/-- U4.3, Corollary 15: on rings of at least `4 r + 1` sites, wrapping respects the inverse. For
`2 r + 1 ≤ N ≤ 4 r` this is not claimed; see the proposal. -/
theorem IsAutomatonOfRange.wrap_symm {N : ℕ} [NeZero N] (hT : IsAutomatonOfRange a₀ r T)
    (hN : 4 * r + 1 ≤ N) :
    hT.symm.wrap N (by omega) = (hT.wrap N (by omega)).symm := by
  have hN2 : 2 * r + 1 ≤ N := by omega
  have h : (hT.symm.wrap N hN2).toStarAlgHom = (hT.wrap N hN2).symm.toStarAlgHom :=
    starAlgHom_ext_siteUnit fun x i j => by
      change hT.symm.wrap N hN2 (siteUnit (σ := fun _ : ZMod N => α) x i j) =
        (hT.wrap N hN2).symm (siteUnit (σ := fun _ : ZMod N => α) x i j)
      rw [hT.symm.wrap_siteUnit, hT.localRule_symm, StarAlgEquiv.eq_symm_apply]
      have hx := ringTranslation_windowEmbed (α := α) (N := N) r x 0 (hT.inverseRule i j)
      rw [zero_add] at hx
      rw [← hx, hT.wrap_ringTranslation, hT.windowEmbed_inverseRule hN,
        StarAlgEquiv.apply_symm_apply, ringTranslation_siteUnit, zero_add]
  exact StarAlgEquiv.ext fun b => DFunLike.congr_fun h b

end Surjective

/-! ### Link with `ReversibleQCA` -/

section Reversible

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- U4.3, Lemma 16(a): the quasi-local net of the chain is covariant under the translations, in the
form of `ReversibleQCA`: `qlNet_isCovariantUnder` with `translateAut_toIso`. -/
theorem qlNet_isCovariantUnder_translateHom (a₀ : α) :
    LinearAQFT.Net.IsCovariantUnder (qlNet (chainRef a₀)) translateHom
      (qlAut (chainRef_smul a₀)) := by
  intro a O
  have hO : actionAut a O = translateOrderIso a.toAdd O := by
    ext x
    change a⁻¹ • x ∈ O ↔ x - a.toAdd ∈ O
    rw [show a⁻¹ • x = -a.toAdd + x from rfl, sub_eq_neg_add]
  exact (qlNet_isCovariantUnder (chainRef_smul a₀) a O).trans
    (congrArg (fun P => qlNet (chainRef a₀) P) hO)

private theorem IsAutomatonOfRange.map_qlNet_toEquiv_le (hT : IsAutomatonOfRange a₀ r T)
    (O : Set ℤ) :
    (qlNet (chainRef a₀) O).map hT.toEquiv.toStarAlgHom ≤
      qlNet (chainRef a₀) (O + ((Finset.Icc (-(r : ℤ)) r : Finset ℤ) : Set ℤ)) := by
  have hc : ((Finset.Icc (-(r : ℤ)) r : Finset ℤ) : Set ℤ) = window r := Finset.coe_Icc _ _
  rw [hc]
  exact hT.map_qlNet_add_le O

/-- U4.3, Theorem 17: an automaton of range `r` is a reversible QCA on the quasi-local net of the
chain, with the neighbourhood `{-r, …, r}`. -/
def IsAutomatonOfRange.toReversibleQCA (hT : IsAutomatonOfRange a₀ r T) :
    ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀)) where
  rule := hT.toEquiv
  nbhd := Finset.Icc (-(r : ℤ)) r
  covariant := qlNet_isCovariantUnder_translateHom a₀
  comm a := StarAlgEquiv.ext fun b => (hT.map_qlAut a b).symm
  isLocal := hT.map_qlNet_toEquiv_le

@[simp] theorem IsAutomatonOfRange.toReversibleQCA_rule (hT : IsAutomatonOfRange a₀ r T) :
    hT.toReversibleQCA.rule = hT.toEquiv := rfl

@[simp] theorem IsAutomatonOfRange.toReversibleQCA_nbhd (hT : IsAutomatonOfRange a₀ r T) :
    hT.toReversibleQCA.nbhd = Finset.Icc (-(r : ℤ)) r := rfl

end Reversible

end QCALean.Qudit

namespace QCALean.Net

open LocalAlgebrasLean LocalAlgebrasLean.Qudit QCALean.Qudit

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] {a₀ : α}

/-- U4.3, Theorem 17, converse: the rule of a reversible QCA on the quasi-local net of the chain is
an automaton of every range `r` whose window contains the neighbourhood. -/
theorem ReversibleQCA.isAutomatonOfRange
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) {r : ℕ}
    (hr : (Q.nbhd : Set ℤ) ⊆ window r) : IsAutomatonOfRange a₀ r Q.rule.toStarAlgHom where
  map_qlAut g b := (DFunLike.congr_fun (Q.comm g) b).symm
  map_qlNet_le x := (Q.isLocal {x}).trans ((qlNet (chainRef a₀)).toOrderHom.monotone (by
    rintro _ ⟨y, hy, n, hn, rfl⟩
    obtain ⟨h1, h2⟩ := hr hn
    have hy' : y = x := hy
    change x - r ≤ y + n ∧ y + n ≤ x + r
    constructor <;> omega))

/-- U4.3, Corollary 18: the inverse of a reversible QCA on the chain, with the symmetric
neighbourhood of a range `r` whose window contains the neighbourhood. On a finite group of sites
this is `ReversibleQCA.symmQudit`; on the chain the neighbourhood `-N` comes from Haag duality on
sites for the quasi-local net, `ReversibleQCA.symmQuasiLocal`. This form does not use it. -/
def ReversibleQCA.symmChain
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) {r : ℕ}
    (hr : (Q.nbhd : Set ℤ) ⊆ window r) :
    ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀)) :=
  (Q.isAutomatonOfRange hr).symm.toReversibleQCA

/-- U4.3, Corollary 18: its rule is the inverse rule. -/
theorem ReversibleQCA.symmChain_rule
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) {r : ℕ}
    (hr : (Q.nbhd : Set ℤ) ⊆ window r) : (Q.symmChain hr).rule = Q.rule.symm :=
  StarAlgEquiv.ext fun b => by
    rw [StarAlgEquiv.eq_symm_apply]
    exact (Q.isAutomatonOfRange hr).toEquiv.apply_symm_apply b

/-- U4.3, Corollary 18 with the neighbourhood `-N`: the quasi-local net of the chain is locally
commutative and has Haag duality on sites, so the inverse of a reversible QCA with neighbourhood `N`
is a reversible QCA with neighbourhood `-N`, as on a finite group of sites
(`ReversibleQCA.symmQudit`). -/
def ReversibleQCA.symmQuasiLocal
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) :
    ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀)) :=
  Q.symm (qlNet_isLocallyCommutative _) (qlNet_isHaagDualOnSites _)

@[simp] theorem ReversibleQCA.symmQuasiLocal_rule
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) :
    Q.symmQuasiLocal.rule = Q.rule.symm := rfl

@[simp] theorem ReversibleQCA.symmQuasiLocal_nbhd
    (Q : ReversibleQCA (G := ℤ) (qlNet (chainRef a₀)) (qlAut (chainRef_smul a₀))) :
    Q.symmQuasiLocal.nbhd = -Q.nbhd := rfl

end QCALean.Net

end

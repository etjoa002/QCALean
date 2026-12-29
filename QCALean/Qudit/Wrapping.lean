/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Qudit.Brickwork
import QCALean.Qudit.Unitary
import LocalAlgebrasLean.Qudit.QuasiLocalCov
import LocalAlgebrasLean.Qudit.QuasiLocalUniversal
import LocalAlgebrasLean.Qudit.Region
import LocalAlgebrasLean.Qudit.Presentation
import LocalAlgebrasLean.Qudit.Placement
import LocalAlgebrasLean.Matrix.StarAut

/-!
# Wrapping a translation-invariant automaton on the chain onto rings

The definitions and statements are numbered as in the proposal U4.2 of QCALean's qudit programme.
Two earlier proposals of that programme are cited: U2 (matrix product operators on a ring, with its
Theorem A, that a unitary of range one on a ring of at least three sites is a matrix product
operator) and U3.3 (the brickwork form of a translation-invariant automaton of range one: its
local rule at a letter and its block tensor).

An automaton of range `r` on the chain `ℤ` is a star-homomorphism `T` of the quasi-local algebra
that commutes with the translations and maps the algebra of a site `x` into that of
`x - r, …, x + r` (Definition 1); its local rule is the family of matrices `G_{ij}` on the window
`W = {-r, …, r}` with `T(E^0_{ij}) = ι_W(G_{ij})` (Definition 2). Placing the rule at every site of
a ring of `N ≥ 2 r + 1` sites defines a star-automorphism `T_N` of the ring algebra (Theorem 5),
which commutes with the translations of the ring and has range `r`; on the ring it is
`b ↦ U_N* b U_N` for a unitary `U_N` unique up to a phase (Corollary 6). For range one, `U_N*` has
the rule `G_{iτ}` at the letter `τ` in the sense of U3.3, so that one block tensor, built from the
rule and the letters `σ`, `τ` alone, gives every ring of `3 M` sites (Corollary 7).

The homomorphism `T_N` is built from a presentation of the qudit algebra of a finite site set by the
matrix units of its sites (`exists_starAlgHom_siteUnit`, `starAlgHom_ext_siteUnit`, in
LocalAlgebrasLean's `Qudit/Presentation.lean`): a family of elements that satisfies the
matrix-unit relations at every site and commutes between different sites defines a unique unital
star-homomorphism. The relations at one site hold because the placement `π_x` of the window is the
placement along `w ↦ x + w` (`placeEmbed`, a star-homomorphism `placeHom` for an injective map,
both in LocalAlgebrasLean's `Qudit/Placement.lean`, with the placement lemmas used below) and the
local rule satisfies them on `ℤ`. That placements at different sites commute is
`IsAutomatonOfRange.commute_windowEmbed`. By translation it reduces to the sites `0` and `e`; when
the windows of `0` and `e` (or of `0` and `e - N`) lie in a region of `ℤ` that the reduction
modulo `N` maps injectively into the ring, the commutation on the ring is the image of the
commutation on `ℤ` under a placement
(`localEmbed_placeEmbed_smul`, `IsAutomatonOfRange.commute_placeEmbed_localRule`,
`IsAutomatonOfRange.commute_windowEmbed_of_mem_Icc`).

In the remaining case, `2 r + 1 ≤ N ≤ 4 r`, the ring windows of `0` and `e` meet in two arcs `P`
and `Q` (`commute_windowEmbed_twoArcs`). The window of `0` is `Q ∪ M_a ∪ P`, with `M_a` the arc
between `Q` and `P`, and the window of `e` is `P ∪ M_b ∪ (Q + N)`, with `M_b` the arc between `P`
and `Q + N`; let `a` and `b` be the matrices placed at `0` and at `e`. The coefficient lemmas of
LocalAlgebrasLean (U4.2, Lemmas 3-4) are combined. Lemma 3 (`commute_regionCoeff`), applied on `ℤ`
to the windows of `0` and `e`, makes the coefficients of `a` along `Q ∪ M_a` and of `b` along
`M_b ∪ (Q + N)`, which are local to `P`, commute; applied to the windows of `0` and `e - N`, it
does the same for the coefficients of `a` along `M_a ∪ P` and of `b` along `P ∪ M_b`, which are
local to `Q`. Placement along an injective map carries coefficients along a region to
coefficients along its image (`placeEmbed_regionCoeff`), which brings these commutations to the
ring. Lemma 4 (`exists_sum_mul_mem_coeffSpan`) expands `a` along `Q`, `M_a`, `P` and `b` along
`P`, `M_b`, `Q + N`, and the product of the expansions commutes term by term.

## Main definitions

* `QCALean.Qudit.chainRef`, `window`, `IsAutomatonOfRange` (Definition 1), `originUnit`,
  `IsAutomatonOfRange.localRule` (Definition 2)
* `QCALean.Qudit.windowEmbed` (Definition 2, the placement on a ring), `ringNbhd`,
  `windowOneEquiv` (the placement along any map, `placeEmbed`, and its star-homomorphism
  `placeHom` are in LocalAlgebrasLean's `Qudit/Placement.lean`)
* `QCALean.Qudit.IsAutomatonOfRange.wrap` (Theorem 5), `IsAutomatonOfRange.ruleAt`

## Main statements

* `IsAutomatonOfRange.map_quasiLocalEmbed_originUnit`, `IsAutomatonOfRange.localRule_unique`
* `ringNbhd_one`, `windowEmbed_one`
* `IsAutomatonOfRange.existsUnique_wrap`, `bijective_wrap`, `wrap_siteUnit`, `eq_wrap`,
  `wrap_ringTranslation`, `map_quditNet_singleton_wrap_le` (Theorem 5); `map_quditNet_wrap_le`
  (added, not in the proposal: locality for every region of the ring)
* `IsAutomatonOfRange.exists_unitary_wrap` (Corollary 6)
* `IsAutomatonOfRange.hasLocalRule_star`, `uniformRingMPO_brickTensor_ruleAt` (Corollary 7)
* Tools, among others: `three_le_three_mul` (the ring-size hypothesis of Corollary 7)
-/

noncomputable section

open scoped Pointwise Matrix.Norms.L2Operator

namespace QCALean.Qudit

open LocalAlgebrasLean LocalAlgebrasLean.Qudit

universe u

/-! ### Commutation of placements -/

section Placement

variable {ι κ Λ Λ' : Type*} [Fintype ι] [Fintype Λ] [DecidableEq Λ] {α : Type u} [Fintype α]
  [DecidableEq α]

/-- Transport of a commutation between two placements: matrices `y` local to `S` and `β` local to
`T`, placed along `u₀`, `u₁` into one site set, commute; if a map `τ : T → S` identifies the two
placements of `T` with placements of `S` both there and along `κ₀`, `κ₁` into another site set,
then the placements along `κ₀`, `κ₁` commute too. -/
private theorem commute_placeEmbed_transfer [DecidableEq ι] [Nonempty α] {Λ₁ : Type*}
    [Fintype Λ₁] [DecidableEq Λ₁] {S T : Set ι} {u₀ u₁ : ι → Λ₁}
    (hu₀ : Function.Injective u₀) (hu₁ : Function.Injective u₁) {κ₀ κ₁ : ι → Λ}
    (hκ₀ : Function.Injective κ₀) (hκ₁ : Function.Injective κ₁) (τ : T → S)
    (hτ : ∀ w : T, u₁ w = u₀ (τ w)) (hτ' : ∀ w : T, κ₁ w = κ₀ (τ w))
    {y β : QuditAlgebra (fun _ : ι => α)} (hy : y ∈ quditNet (fun _ : ι => α) S)
    (hβ : β ∈ quditNet (fun _ : ι => α) T)
    (hc : Commute (placeEmbed u₀ y) (placeEmbed u₁ β)) :
    Commute (placeEmbed κ₀ y) (placeEmbed κ₁ β) := by
  classical
  rw [quditNet_apply] at hy hβ
  obtain ⟨my, rfl⟩ := mem_localAlgebra_iff.mp hy
  obtain ⟨mβ, rfl⟩ := mem_localAlgebra_iff.mp hβ
  rw [embed_eq_placeEmbed_val, embed_eq_placeEmbed_val, ← placeEmbed_comp hu₀,
    ← placeEmbed_comp hu₁] at hc
  rw [embed_eq_placeEmbed_val, embed_eq_placeEmbed_val, ← placeEmbed_comp hκ₀,
    ← placeEmbed_comp hκ₁]
  have e1 : u₁ ∘ (Subtype.val : T → ι) = (u₀ ∘ Subtype.val) ∘ τ := funext hτ
  have e2 : κ₁ ∘ (Subtype.val : T → ι) = (κ₀ ∘ Subtype.val) ∘ τ := funext hτ'
  have hu : Function.Injective (u₀ ∘ (Subtype.val : S → ι)) := hu₀.comp Subtype.val_injective
  have hκ : Function.Injective (κ₀ ∘ (Subtype.val : S → ι)) := hκ₀.comp Subtype.val_injective
  rw [e1, placeEmbed_comp hu] at hc
  rw [e2, placeEmbed_comp hκ]
  rw [← placeHom_apply _ hu, ← placeHom_apply _ hu] at hc
  rw [← placeHom_apply _ hκ, ← placeHom_apply _ hκ]
  have hinj : Function.Injective (placeHom (α := α) _ hu) :=
    injective_of_unital (n := S → α) _
  have h : Commute my (placeEmbed τ mβ) := hinj (by rw [map_mul, map_mul]; exact hc.eq)
  exact h.map _

/-- Commutation of the images of two spans under linear maps reduces to the generators. -/
private theorem commute_of_mem_span {M B : Type*} [Ring M] [Algebra ℂ M] [Ring B] [Algebra ℂ B]
    (φ ψ : M →ₗ[ℂ] B) {s t : Set M} (h : ∀ u ∈ s, ∀ v ∈ t, Commute (φ u) (ψ v)) {u v : M}
    (hu : u ∈ Submodule.span ℂ s) (hv : v ∈ Submodule.span ℂ t) : Commute (φ u) (ψ v) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    induction hv using Submodule.span_induction with
    | mem v hv => exact h u hu v hv
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
    | smul c x _ hx => rw [map_smul]; exact hx.smul_right c
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_left hy
  | smul c x _ hx => rw [map_smul]; exact hx.smul_left c

/-- Every matrix is local to a region containing every site. -/
private theorem mem_quditNet_of_forall_mem {Z : Set Λ} (hZ : ∀ w, w ∈ Z)
    (m : QuditAlgebra (fun _ : Λ => α)) : m ∈ quditNet (fun _ : Λ => α) Z := by
  rw [Set.eq_univ_of_forall hZ, quditNet_apply, localAlgebra_univ]
  exact StarSubalgebra.mem_top

end Placement

/-! ### Automata of range `r` on the chain and their local rules -/

variable {α : Type u} [Fintype α] [DecidableEq α]

section Chain

/-- The constant reference configuration `a₀` on the chain `ℤ`. -/
abbrev chainRef (a₀ : α) : Config (fun _ : ℤ => α) := fun _ => a₀

omit [Fintype α] [DecidableEq α] in
/-- The constant reference configuration is invariant under the translations of `ℤ`, the action
of the group `ℤ` on itself by addition (written multiplicatively in Lean, as the action of
`Multiplicative ℤ` with `g • u = g.toAdd + u`). This invariance is needed to define the
translations `qlAut` of the quasi-local algebra. -/
theorem chainRef_smul (a₀ : α) :
    ∀ (g : Multiplicative ℤ) (u : ℤ), chainRef a₀ (g • u) = chainRef a₀ u := fun _ _ => rfl

/-- The window `W = {-r, …, r}` of an automaton of range `r`. -/
abbrev window (r : ℕ) : Set ℤ := Set.Icc (-(r : ℤ)) r

/-- U4.2, Definition 1 (automaton of range `r` on `ℤ`): a unital star-homomorphism `T` of the
quasi-local algebra `𝔄` with `T α_g = α_g T` for every translation `α_g = qlAut g` and
`T(𝒜({x})) ⊆ 𝒜(x + W)` for every `x`. -/
structure IsAutomatonOfRange (a₀ : α) (r : ℕ)
    (T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)) : Prop where
  /-- `T α_g = α_g T` for every translation. -/
  map_qlAut : ∀ (g : Multiplicative ℤ) (b : quasiLocalAlgebra (chainRef a₀)),
    T (qlAut (chainRef_smul a₀) g b) = qlAut (chainRef_smul a₀) g (T b)
  /-- `T(𝒜({x})) ⊆ 𝒜(x + W)`. -/
  map_qlNet_le : ∀ x : ℤ,
    (qlNet (chainRef a₀) {x}).map T ≤ qlNet (chainRef a₀) (Set.Icc (x - r) (x + r))

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- The matrix unit `E_{ij}` on the letters of the region `{0}`. -/
abbrev originUnit (i j : α) : Matrix (({0} : Set ℤ) → α) (({0} : Set ℤ) → α) ℂ :=
  Matrix.single (fun _ => i) (fun _ => j) 1

/-- U4.2, Definition 2 (local rule): the matrix `G_{ij}` on the letters of the window `W` with
`T(ι_{0}(E_{ij})) = ι_W(G_{ij})`; it exists because `T(𝒜({0})) ⊆ 𝒜(W) = ι_W(M_{Σ^W})`
(`quasiLocalNet_finite`) and is unique because `ι_W` is injective (`localEmbedEquiv`). -/
def IsAutomatonOfRange.localRule (hT : IsAutomatonOfRange a₀ r T) (i j : α) :
    Matrix (window r → α) (window r → α) ℂ :=
  (localEmbedEquiv (chainRef a₀) (window r)).symm
    ⟨(T (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j)) :
      ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)), by
      have h := hT.map_qlNet_le 0 (StarSubalgebra.mem_map.mpr ⟨_,
        (mem_qlNet (a := quasiLocalEmbed (chainRef a₀) {0} (originUnit i j))).mpr
          (localEmbed_mem_quasiLocalNet (chainRef a₀) subset_rfl (originUnit i j)),
        rfl⟩)
      simpa [window] using mem_qlNet.mp h⟩

/-- U4.2, Definition 2: `T(ι_{0}(E_{ij})) = ι_W(G_{ij})`. -/
theorem IsAutomatonOfRange.map_quasiLocalEmbed_originUnit (hT : IsAutomatonOfRange a₀ r T)
    (i j : α) :
    T (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j)) =
      quasiLocalEmbed (chainRef a₀) (window r) (hT.localRule i j) := by
  apply Subtype.ext
  rw [coe_quasiLocalEmbed_apply, ← coe_localEmbedEquiv_apply, IsAutomatonOfRange.localRule,
    StarAlgEquiv.apply_symm_apply]

/-- U4.2, Definition 2: the local rule is the only family with `T(ι_{0}(E_{ij})) = ι_W(G_{ij})`. -/
theorem IsAutomatonOfRange.localRule_unique (hT : IsAutomatonOfRange a₀ r T)
    {G : α → α → Matrix (window r → α) (window r → α) ℂ}
    (hG : ∀ i j, T (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j)) =
      quasiLocalEmbed (chainRef a₀) (window r) (G i j)) :
    G = hT.localRule := by
  funext i j
  apply quasiLocalEmbed_injective (chainRef a₀) (window r)
  rw [← hG, hT.map_quasiLocalEmbed_originUnit]

private theorem originUnit_mul (i j k l : α) :
    originUnit i j * originUnit k l = if j = k then originUnit i l else 0 := by
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, one_mul]
  · exact Matrix.single_mul_single_of_ne (h := fun h' => h (congrFun h' ⟨0, rfl⟩)) ..

private theorem sum_originUnit : ∑ i : α, originUnit i i = 1 := by
  ext ξ η
  have hξ : ξ = fun _ => ξ ⟨0, rfl⟩ := by
    funext ⟨v, hv⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    rfl
  have hη : η = fun _ => η ⟨0, rfl⟩ := by
    funext ⟨v, hv⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    rfl
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single (ξ ⟨0, rfl⟩)]
  · by_cases h : ξ = η
    · subst h
      rw [ite_eq_left ⟨hξ.symm, hξ.symm⟩, ite_eq_left rfl]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h (h1.symm.trans h2)
  · intro i _ hi
    rw [ite_eq_right]
    rintro ⟨h1, -⟩
    exact hi (by rw [← h1])
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype α] in
private theorem star_originUnit (i j : α) : star (originUnit i j) = originUnit j i := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

/-- The local rule satisfies the relations of matrix units. -/
theorem IsAutomatonOfRange.localRule_mul (hT : IsAutomatonOfRange a₀ r T) (i j k l : α) :
    hT.localRule i j * hT.localRule k l = if j = k then hT.localRule i l else 0 := by
  apply quasiLocalEmbed_injective (chainRef a₀) (window r)
  rw [map_mul, ← hT.map_quasiLocalEmbed_originUnit, ← hT.map_quasiLocalEmbed_originUnit, ← map_mul,
    ← map_mul, originUnit_mul]
  split_ifs
  · rw [hT.map_quasiLocalEmbed_originUnit]
  · rw [map_zero, map_zero, map_zero]

/-- The diagonal entries of the local rule sum to the identity. -/
theorem IsAutomatonOfRange.sum_localRule_self (hT : IsAutomatonOfRange a₀ r T) :
    ∑ i, hT.localRule i i = 1 := by
  apply quasiLocalEmbed_injective (chainRef a₀) (window r)
  rw [map_sum, map_one]
  simp only [← hT.map_quasiLocalEmbed_originUnit]
  rw [← map_sum, ← map_sum, sum_originUnit, map_one, map_one]

/-- The local rule is compatible with the star, `G_{ij}* = G_{ji}`. -/
theorem IsAutomatonOfRange.star_localRule (hT : IsAutomatonOfRange a₀ r T) (i j : α) :
    star (hT.localRule i j) = hT.localRule j i := by
  apply quasiLocalEmbed_injective (chainRef a₀) (window r)
  rw [map_star, ← hT.map_quasiLocalEmbed_originUnit, ← hT.map_quasiLocalEmbed_originUnit,
    ← map_star, ← map_star, star_originUnit]

/-- Commutation on `ℤ` (U4.2, proof of Theorem 5): let `e ≠ 0` and let `R` be a finite region of
`ℤ` containing `W` and `e + W`. Then `G_{ij}` placed at `0` and `G_{kl}` placed at `e`, as matrices
on the letters of `R`, commute. Their local embeddings are `T(ι_{0}(E_{ij}))` and, since `T`
commutes with the translation `α_e`, `T(α_e(ι_{0}(E_{kl})))`; their commutation is the image under
`T` of the commutation of the matrix units at the sites `0` and `e`. -/
theorem IsAutomatonOfRange.commute_placeEmbed_localRule (hT : IsAutomatonOfRange a₀ r T) {e : ℤ}
    (he : e ≠ 0) {R : Set ℤ} [Fintype R] (f₀ f₁ : window r → R) (hf₀ : ∀ w, (f₀ w : ℤ) = w)
    (hf₁ : ∀ w, (f₁ w : ℤ) = e + w) (i j k l : α) :
    Commute (placeEmbed f₀ (hT.localRule i j)) (placeEmbed f₁ (hT.localRule k l)) := by
  have h0 : localEmbed (chainRef a₀) R (placeEmbed f₀ (hT.localRule i j)) =
      (T (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j)) :
        ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) := by
    have h0a := localEmbed_placeEmbed_smul (chainRef_smul a₀) 1 f₀
      (fun w => by rw [one_smul]; exact hf₀ w) (hT.localRule i j)
    have h0b : (T (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j)) :
        ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) =
        symAut (chainRef_smul a₀) 1 (localEmbed (chainRef a₀) (window r) (hT.localRule i j)) := by
      rw [map_one, StarAlgEquiv.one_apply, hT.map_quasiLocalEmbed_originUnit,
        coe_quasiLocalEmbed_apply]
    exact h0a.trans h0b.symm
  have h1 : localEmbed (chainRef a₀) R (placeEmbed f₁ (hT.localRule k l)) =
      (T (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd e)
        (quasiLocalEmbed (chainRef a₀) {0} (originUnit k l))) :
        ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) := by
    have h1a := localEmbed_placeEmbed_smul (chainRef_smul a₀) (Multiplicative.ofAdd e) f₁
      (fun w => by rw [hf₁ w, ofAdd_smul, vadd_eq_add]) (hT.localRule k l)
    have h1b : (T (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd e)
        (quasiLocalEmbed (chainRef a₀) {0} (originUnit k l))) :
        ConfigSpace (chainRef a₀) →L[ℂ] ConfigSpace (chainRef a₀)) =
        symAut (chainRef_smul a₀) (Multiplicative.ofAdd e)
          (localEmbed (chainRef a₀) (window r) (hT.localRule k l)) := by
      rw [hT.map_qlAut, coe_qlAut_apply, hT.map_quasiLocalEmbed_originUnit,
        coe_quasiLocalEmbed_apply]
    exact h1a.trans h1b.symm
  let _ : Fintype (actionAut (Multiplicative.ofAdd e) ({0} : Set ℤ) : Set ℤ) :=
    ((Set.finite_singleton (0 : ℤ)).preimage (f := fun x => (Multiplicative.ofAdd e)⁻¹ • x)
      (MulAction.injective _).injOn).fintype
  have hd : Disjoint ({0} : Set ℤ) (actionAut (Multiplicative.ofAdd e) ({0} : Set ℤ)) := by
    rw [Set.disjoint_singleton_left]
    simp only [actionAut_apply, Set.mem_preimage, Set.mem_singleton_iff, ← ofAdd_neg, ofAdd_smul,
      vadd_eq_add]
    omega
  have hc0 : Commute (localEmbed (chainRef a₀) {0} (originUnit i j))
      (symAut (chainRef_smul a₀) (Multiplicative.ofAdd e)
        (localEmbed (chainRef a₀) {0} (originUnit k l))) := by
    rw [symAut_localEmbed]
    exact commute_localEmbed_of_disjoint _ hd _ _
  have hc : Commute (quasiLocalEmbed (chainRef a₀) {0} (originUnit i j))
      (qlAut (chainRef_smul a₀) (Multiplicative.ofAdd e)
        (quasiLocalEmbed (chainRef a₀) {0} (originUnit k l))) := Subtype.ext hc0.eq
  have hc' := ((hc.map T).map (quasiLocalAlgebra (chainRef a₀)).subtype).eq
  apply localEmbed_injective (chainRef a₀) R
  rw [map_mul, map_mul, h0, h1]
  exact hc'

end Chain

/-! ### Placement on a ring -/

section Ring

variable {N : ℕ} [NeZero N]

/-- U4.2, Definition 2 (placement on a ring): `π_x(m)`, the matrix `m` on the letters of the
window `W` acting on the sites `x - r, …, x + r` of `ZMod N`, the letter of `w ∈ W` at the site
`x + w`, and as the identity elsewhere. The definition makes sense for every `N`, but it is a
placement of the window (the sites `x + w` distinct) only for `2 r + 1 ≤ N`; for `N < 2 r + 1`
the map `w ↦ x + w` is not injective and, as for `placeEmbed`, `π_x` is the compression onto the
letters of `W` that are constant on its fibres, unital and completely positive but not
multiplicative. -/
def windowEmbed (r : ℕ) (x : ZMod N) (m : Matrix (window r → α) (window r → α) ℂ) :
    QuditAlgebra (fun _ : ZMod N => α) :=
  Matrix.of fun s s' =>
    if ∀ y : ZMod N, (∀ w : window r, y ≠ x + ((w : ℤ) : ZMod N)) → s y = s' y then
      m (fun w => s (x + ((w : ℤ) : ZMod N))) (fun w => s' (x + ((w : ℤ) : ZMod N)))
    else 0

/-- The window `W` read in the ring, `{w mod N : w ∈ W}`; `x + W` is `{x} + ringNbhd N r`. -/
def ringNbhd (N r : ℕ) : Set (ZMod N) := (Int.cast : ℤ → ZMod N) '' window r

omit [NeZero N] in
/-- For range one the ring window is `{-1, 0, 1}`, the neighbourhood of U3.3. -/
theorem ringNbhd_one : ringNbhd N 1 = ({-1, 0, 1} : Set (ZMod N)) := by
  ext y
  simp only [ringNbhd, window, Set.mem_image, Set.mem_Icc, Nat.cast_one, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    obtain rfl | rfl | rfl : w = -1 ∨ w = 0 ∨ w = 1 := by omega
    all_goals simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, by norm_num, by simp⟩
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩

/-- The letters of the window `{-1, 0, 1}` as triples `(ξ(-1), ξ(0), ξ(1))`. -/
def windowOneEquiv : (window 1 → α) ≃ α × α × α where
  toFun ξ := (ξ ⟨-1, by simp⟩, ξ ⟨0, by simp⟩, ξ ⟨1, by simp⟩)
  invFun p w := if (w : ℤ) = -1 then p.1 else if (w : ℤ) = 0 then p.2.1 else p.2.2
  left_inv ξ := by
    funext ⟨w, hw⟩
    simp only [window, Set.mem_Icc, Nat.cast_one] at hw
    obtain rfl | rfl | rfl : w = -1 ∨ w = 0 ∨ w = 1 := by omega
    all_goals simp
  right_inv p := by simp

omit [Fintype α] in
/-- For range one the placement is U3.3's three-site embedding (Definition 1 there), up to the
identification `windowOneEquiv` of the letters of the window with triples. -/
theorem windowEmbed_one (x : ZMod N) (m : Matrix (window 1 → α) (window 1 → α) ℂ) :
    windowEmbed 1 x m = tripleEmbed x (Matrix.reindex windowOneEquiv windowOneEquiv m) := by
  have hw : ∀ w : window 1, (w : ℤ) = -1 ∨ (w : ℤ) = 0 ∨ (w : ℤ) = 1 := fun w => by
    have h := w.2
    simp only [window, Set.mem_Icc, Nat.cast_one] at h
    omega
  have key : ∀ t : Config (fun _ : ZMod N => α),
      windowOneEquiv.symm (t (x - 1), t x, t (x + 1)) =
        fun w : window 1 => t (x + ((w : ℤ) : ZMod N)) := by
    intro t
    have ht : ∀ a b : ZMod N, a = b → t a = t b := fun a b h => h ▸ rfl
    funext w
    change (if (w : ℤ) = -1 then _ else if (w : ℤ) = 0 then _ else _) = _
    rcases hw w with h | h | h
    · rw [ite_eq_left h]
      exact ht _ _ (by rw [h]; push_cast; ring)
    · rw [ite_eq_right (by omega), ite_eq_left h]
      exact ht _ _ (by rw [h]; push_cast; ring)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ht _ _ (by rw [h]; push_cast; ring)
  have hc : ∀ y : ZMod N, (∀ w : window 1, y ≠ x + ((w : ℤ) : ZMod N)) ↔
      (y ≠ x - 1 ∧ y ≠ x ∧ y ≠ x + 1) := by
    intro y
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [sub_eq_add_neg] using h ⟨-1, by simp⟩
      · simpa using h ⟨0, by simp⟩
      · simpa using h ⟨1, by simp⟩
    · rintro ⟨h1, h2, h3⟩ w
      rcases hw w with h | h | h
      · rw [h]; simpa [sub_eq_add_neg] using h1
      · rw [h]; simpa using h2
      · rw [h]; simpa using h3
  ext s s'
  simp only [windowEmbed, tripleEmbed, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, key]
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun y => ?_
  rw [hc y]
  exact ⟨fun h h1 h2 h3 => h ⟨h1, h2, h3⟩, fun h ⟨h1, h2, h3⟩ => h h1 h2 h3⟩

omit [Fintype α] in
/-- The placement on the ring is the placement along `w ↦ x + w`. -/
theorem windowEmbed_eq_placeEmbed (r : ℕ) (x : ZMod N)
    (m : Matrix (window r → α) (window r → α) ℂ) :
    windowEmbed r x m = placeEmbed (fun w : window r => x + ((w : ℤ) : ZMod N)) m := rfl

omit [NeZero N] in
/-- For `2 r + 1 ≤ N` the window is placed injectively: `w ↦ x + w` is injective on `W`. -/
theorem injective_add_window {r : ℕ} (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    Function.Injective (fun w : window r => x + ((w : ℤ) : ZMod N)) := by
  intro w w' h
  exact Subtype.ext (ZMod.intCast_injOn_Icc (N := N) (by omega) w.2 w'.2
    (add_left_cancel h))

/-- For `2 r + 1 ≤ N` the placement of the window is a unital star-homomorphism. -/
theorem windowEmbed_eq_placeHom [Nonempty α] {r : ℕ} (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    (windowEmbed r x : Matrix (window r → α) (window r → α) ℂ → _) =
      placeHom (α := α) _ (injective_add_window hN x) :=
  funext fun m => (placeHom_apply (α := α) _ _ m).symm

/-- The translation by `a` carries the placement at `x` to the placement at `x + a`. -/
theorem ringTranslation_windowEmbed (r : ℕ) (a x : ZMod N)
    (m : Matrix (window r → α) (window r → α) ℂ) :
    ringTranslation N α (Multiplicative.ofAdd a) (windowEmbed r x m) = windowEmbed r (x + a) m := by
  rw [ringTranslation_apply, windowEmbed_eq_placeEmbed, relabel_placeEmbed,
    windowEmbed_eq_placeEmbed]
  congr 1
  funext w
  simp only [Function.comp_apply, Equiv.coe_addRight]
  abel

/-- The placement at `x` is local to `x + W`. -/
theorem windowEmbed_mem (r : ℕ) (x : ZMod N) (m : Matrix (window r → α) (window r → α) ℂ) :
    windowEmbed r x m ∈ quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r) := by
  refine (quditNet (fun _ : ZMod N => α)).toOrderHom.monotone ?_ (placeEmbed_mem _ m)
  rintro _ ⟨w, rfl⟩
  exact Set.add_mem_add rfl ⟨w, w.2, rfl⟩

variable {a₀ : α} {r : ℕ}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- Commutation on the ring when the two windows lie in an interval `R = {lo, …, hi}` of at most
`N` consecutive integers, which the reduction modulo `N` maps injectively into the ring (U4.2,
proof of Theorem 5, the cases of at most one arc): the commutation on `ℤ` of the rule placed at
`0` and at `e` (`commute_placeEmbed_localRule`) is carried to the ring by the placement of
`R`. -/
theorem IsAutomatonOfRange.commute_windowEmbed_of_mem_Icc (hT : IsAutomatonOfRange a₀ r T) {e : ℤ}
    (he : e ≠ 0) {lo hi : ℤ} (hR : hi - lo < N) (hW : ∀ w ∈ window r, w ∈ Set.Icc lo hi)
    (heW : ∀ w ∈ window r, e + w ∈ Set.Icc lo hi) (i j k l : α) :
    Commute (windowEmbed r 0 (hT.localRule i j))
      (windowEmbed r ((e : ℤ) : ZMod N) (hT.localRule k l)) := by
  have : Nonempty α := ⟨a₀⟩
  let c : Set.Icc lo hi → ZMod N := fun u => ((u : ℤ) : ZMod N)
  have hc : Function.Injective c := fun u v h => Subtype.ext (ZMod.intCast_injOn_Icc hR u.2 v.2 h)
  let f₀ : window r → Set.Icc lo hi := fun w => ⟨w, hW w w.2⟩
  let f₁ : window r → Set.Icc lo hi := fun w => ⟨e + w, heW w w.2⟩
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
  rw [e0, e1]
  exact (hT.commute_placeEmbed_localRule he f₀ f₁ (fun _ => rfl) (fun _ => rfl) i j k l).map _

/-- The positions `lo, …, hi` of the window. -/
private abbrev windowPart (r : ℕ) (lo hi : ℤ) : Set (window r) :=
  {w | lo ≤ (w : ℤ) ∧ (w : ℤ) ≤ hi}

omit [Fintype α] [DecidableEq α] [NeZero N] in
/-- Images of window regions in a region of `ℤ` are disjoint if the positions never coincide. -/
private theorem disjoint_image_window {R : Set ℤ} (f g : window r → R) {F G : window r → ℤ}
    (hf : ∀ w, (f w : ℤ) = F w) (hg : ∀ w, (g w : ℤ) = G w) {Z₁ Z₂ : Set (window r)}
    (h : ∀ w ∈ Z₁, ∀ w' ∈ Z₂, F w ≠ G w') : Disjoint (f '' Z₁) (g '' Z₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  apply h w hw w' hw'
  have := congrArg Subtype.val he
  rw [hf, hg] at this
  exact this.symm

omit [Fintype α] [DecidableEq α] [NeZero N] in
/-- On the ring, the images of window regions placed at `0` and at `e` are disjoint if their
positions lie in an interval of at most `N` consecutive integers, those at `0` below those at
`e`. -/
private theorem disjoint_image_ring {e : ℤ} {Z₁ Z₂ : Set (window r)} (lo hi : ℤ)
    (hlh : hi - lo < N) (h : ∀ w ∈ Z₁, ∀ w' ∈ Z₂, lo ≤ (w : ℤ) ∧ (w : ℤ) < e + w' ∧ e + w' ≤ hi) :
    Disjoint ((fun w : window r => (0 : ZMod N) + ((w : ℤ) : ZMod N)) '' Z₁)
      ((fun w : window r => ((e : ℤ) : ZMod N) + ((w : ℤ) : ZMod N)) '' Z₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
  obtain ⟨h1, h2, h3⟩ := h w hw w' hw'
  have hc : ((e + (w' : ℤ) : ℤ) : ZMod N) = (((w : ℤ)) : ZMod N) := by
    push_cast
    simpa using he
  have := ZMod.intCast_injOn_Icc hlh (⟨by omega, h3⟩ : e + (w' : ℤ) ∈ Set.Icc lo hi)
    (⟨h1, by omega⟩ : (w : ℤ) ∈ Set.Icc lo hi) hc
  omega

/-- On the ring, the placements at `0` and at `e` of matrices local to window regions whose
images are separated as in `disjoint_image_ring` commute. -/
private theorem commute_placeHom_of_disjoint [Nonempty α] (hN : 2 * r + 1 ≤ N) {e : ℤ}
    {Z₁ Z₂ : Set (window r)} (lo hi : ℤ) (hlh : hi - lo < N)
    (h : ∀ w ∈ Z₁, ∀ w' ∈ Z₂, lo ≤ (w : ℤ) ∧ (w : ℤ) < e + w' ∧ e + w' ≤ hi)
    {u v : QuditAlgebra (fun _ : window r => α)} (hu : u ∈ quditNet (fun _ : window r => α) Z₁)
    (hv : v ∈ quditNet (fun _ : window r => α) Z₂) :
    Commute (placeHom _ (injective_add_window hN 0) u)
      (placeHom _ (injective_add_window hN ((e : ℤ) : ZMod N)) v) := by
  rw [placeHom_apply, placeHom_apply]
  exact commute_of_disjoint (disjoint_image_ring lo hi hlh h)
    (mem_localAlgebra.mp (placeEmbed_mem_image (injective_add_window hN 0) hu))
    (mem_localAlgebra.mp (placeEmbed_mem_image (injective_add_window hN _) hv))

/-- Lemma 3 on `ℤ` for the arc `P` of `commute_windowEmbed_twoArcs`: the coefficients of `a` on `P`
commute with those of `b` on `P`, carried to the ring through the placements of `P`. -/
private theorem commute_regionCoeff_arcP [Nonempty α] (hN : 2 * r + 1 ≤ N) {e : ℤ}
    (he0 : 0 < e) (he : e ≤ 2 * r)
    {a b : Matrix (window r → α) (window r → α) ℂ}
    (f₀ f₁ : window r → Set.Icc (-(r : ℤ)) (e + r)) (hf₀ : ∀ w, (f₀ w : ℤ) = w)
    (hf₁ : ∀ w, (f₁ w : ℤ) = e + w) (hP : Commute (placeEmbed f₀ a) (placeEmbed f₁ b)) :
    ∀ (ξ η : (windowPart r (-(r : ℤ)) (e + r - N) ∪
      windowPart r (e + r - N + 1) (e - r - 1) : Set (window r)) → α)
    (ζ θ : (windowPart r (r - e + 1) (N - r - e - 1) ∪
      windowPart r (N - r - e) r : Set (window r)) → α),
    Commute (placeEmbed (fun w : window r => (0 : ZMod N) + ((w : ℤ) : ZMod N))
        (regionCoeff (windowPart r (-(r : ℤ)) (e + r - N) ∪
          windowPart r (e + r - N + 1) (e - r - 1)) a ξ η))
      (placeEmbed (fun w : window r => ((e : ℤ) : ZMod N) + ((w : ℤ) : ZMod N))
        (regionCoeff (windowPart r (r - e + 1) (N - r - e - 1) ∪
          windowPart r (N - r - e) r) b ζ θ)) := by
  intro ξ η ζ θ
  have hwin : ∀ w : window r, -(r : ℤ) ≤ w ∧ (w : ℤ) ≤ r := fun w => w.2
  have hf₀i : Function.Injective f₀ := fun w w' h => Subtype.ext (by
    have := congrArg Subtype.val h
    rwa [hf₀, hf₀] at this)
  have hf₁i : Function.Injective f₁ := fun w w' h => Subtype.ext (by
    have := congrArg Subtype.val h
    rw [hf₁, hf₁] at this
    omega)
  have hc₀ := injective_add_window (N := N) hN 0
  have hce := injective_add_window (N := N) hN ((e : ℤ) : ZMod N)
  have hall : ∀ (Z : Set (window r)) (m : QuditAlgebra (fun _ : window r => α)),
      (∀ w : window r, w ∈ Z) → m ∈ quditNet (fun _ : window r => α) Z :=
    fun Z m hZ => mem_quditNet_of_forall_mem hZ m
  let τ : windowPart r (-(r : ℤ)) (r - e) → windowPart r (e - r) r := fun w =>
    ⟨⟨e + ((w : window r) : ℤ), by
        obtain ⟨h1, h2⟩ := hwin w.1
        obtain ⟨h3, h4⟩ := w.2
        constructor <;> omega⟩, by
      obtain ⟨h1, h2⟩ := hwin w.1
      obtain ⟨h3, h4⟩ := w.2
      change e - r ≤ e + ((w : window r) : ℤ) ∧ e + ((w : window r) : ℤ) ≤ r
      constructor <;> omega⟩
  have hXP : Disjoint (f₀ '' (windowPart r (-(r : ℤ)) (e + r - N) ∪
      windowPart r (e + r - N + 1) (e - r - 1))) (f₀ '' windowPart r (e - r) r) :=
    disjoint_image_window f₀ f₀ hf₀ hf₀ fun w hw w' hw' => by
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have hXY : Disjoint (f₀ '' (windowPart r (-(r : ℤ)) (e + r - N) ∪
      windowPart r (e + r - N + 1) (e - r - 1)))
      (f₁ '' (windowPart r (r - e + 1) (N - r - e - 1) ∪ windowPart r (N - r - e) r)) :=
    disjoint_image_window f₀ f₁ hf₀ hf₁ fun w hw w' hw' => by
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have hPY : Disjoint (f₀ '' windowPart r (e - r) r)
      (f₁ '' (windowPart r (r - e + 1) (N - r - e - 1) ∪ windowPart r (N - r - e) r)) :=
    disjoint_image_window f₀ f₁ hf₀ hf₁ fun w hw w' hw' => by
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have ha₁ : placeEmbed f₀ a ∈ quditNet (fun _ : Set.Icc (-(r : ℤ)) (e + r) => α)
      (f₀ '' (windowPart r (-(r : ℤ)) (e + r - N) ∪
        windowPart r (e + r - N + 1) (e - r - 1)) ∪ f₀ '' windowPart r (e - r) r) := by
    refine (quditNet _).toOrderHom.monotone ?_ (placeEmbed_mem f₀ a)
    rintro _ ⟨w, rfl⟩
    obtain ⟨h1, h2⟩ := hwin w
    by_cases hw : (w : ℤ) ≤ e - r - 1
    · exact Or.inl ⟨w, by simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega, rfl⟩
    · exact Or.inr ⟨w, by simp only [windowPart, Set.mem_ofPred_eq]; omega, rfl⟩
  have hb₁ : placeEmbed f₁ b ∈ quditNet (fun _ : Set.Icc (-(r : ℤ)) (e + r) => α)
      (f₀ '' windowPart r (e - r) r ∪
        f₁ '' (windowPart r (r - e + 1) (N - r - e - 1) ∪ windowPart r (N - r - e) r)) := by
    refine (quditNet _).toOrderHom.monotone ?_ (placeEmbed_mem f₁ b)
    rintro _ ⟨w, rfl⟩
    obtain ⟨h1, h2⟩ := hwin w
    by_cases hw : (w : ℤ) ≤ r - e
    · refine Or.inl ⟨⟨e + (w : ℤ), by constructor <;> omega⟩, ?_, ?_⟩
      · change e - r ≤ e + (w : ℤ) ∧ e + (w : ℤ) ≤ r
        constructor <;> omega
      · exact Subtype.ext (by rw [hf₀, hf₁])
    · exact Or.inr ⟨w, by simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega, rfl⟩
  refine commute_placeEmbed_transfer hf₀i hf₁i hc₀ hce τ
    (fun w => Subtype.ext (by rw [hf₁, hf₀])) (fun w => ?_)
    (regionCoeff_mem (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ a fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) ξ η)
    (regionCoeff_mem (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ b fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) ζ θ) ?_
  · change ((e : ℤ) : ZMod N) + ((((w : window r)) : ℤ) : ZMod N) =
      0 + (((e + ((w : window r) : ℤ) : ℤ)) : ZMod N)
    push_cast
    ring
  · rw [placeEmbed_regionCoeff hf₀i, placeEmbed_regionCoeff hf₁i]
    exact commute_regionCoeff hXP hXY hPY ha₁ hb₁ hP _ _ _ _

/-- Lemma 3 on `ℤ` for the arc `Q` of `commute_windowEmbed_twoArcs`: the coefficients of `a` on `Q`
commute with those of `b` placed at `e - N` on `Q`, carried to the ring through the placements
of `Q`. -/
private theorem commute_regionCoeff_arcQ [Nonempty α] (hN : 2 * r + 1 ≤ N) {e : ℤ}
    (he : e ≤ 2 * r) (heN : (N : ℤ) ≤ e + 2 * r)
    {a b : Matrix (window r → α) (window r → α) ℂ}
    (g₀ g₁ : window r → Set.Icc (e - N - r) (r : ℤ)) (hg₀ : ∀ w, (g₀ w : ℤ) = w)
    (hg₁ : ∀ w, (g₁ w : ℤ) = e - N + w) (hQ : Commute (placeEmbed g₀ a) (placeEmbed g₁ b)) :
    ∀ (ξ η : (windowPart r (e + r - N + 1) (e - r - 1) ∪
      windowPart r (e - r) r : Set (window r)) → α)
    (ζ θ : (windowPart r (-(r : ℤ)) (r - e) ∪
      windowPart r (r - e + 1) (N - r - e - 1) : Set (window r)) → α),
    Commute (placeEmbed (fun w : window r => (0 : ZMod N) + ((w : ℤ) : ZMod N))
        (regionCoeff (windowPart r (e + r - N + 1) (e - r - 1) ∪
          windowPart r (e - r) r) a ξ η))
      (placeEmbed (fun w : window r => ((e : ℤ) : ZMod N) + ((w : ℤ) : ZMod N))
        (regionCoeff (windowPart r (-(r : ℤ)) (r - e) ∪
          windowPart r (r - e + 1) (N - r - e - 1)) b ζ θ)) := by
  intro ξ η ζ θ
  have hwin : ∀ w : window r, -(r : ℤ) ≤ w ∧ (w : ℤ) ≤ r := fun w => w.2
  have hg₀i : Function.Injective g₀ := fun w w' h => Subtype.ext (by
    have := congrArg Subtype.val h
    rwa [hg₀, hg₀] at this)
  have hg₁i : Function.Injective g₁ := fun w w' h => Subtype.ext (by
    have := congrArg Subtype.val h
    rw [hg₁, hg₁] at this
    omega)
  have hc₀ := injective_add_window (N := N) hN 0
  have hce := injective_add_window (N := N) hN ((e : ℤ) : ZMod N)
  have hall : ∀ (Z : Set (window r)) (m : QuditAlgebra (fun _ : window r => α)),
      (∀ w : window r, w ∈ Z) → m ∈ quditNet (fun _ : window r => α) Z :=
    fun Z m hZ => mem_quditNet_of_forall_mem hZ m
  let τ : windowPart r (N - r - e) r → windowPart r (-(r : ℤ)) (e + r - N) := fun w =>
    ⟨⟨e - N + ((w : window r) : ℤ), by
        obtain ⟨h1, h2⟩ := hwin w.1
        obtain ⟨h3, h4⟩ := w.2
        constructor <;> omega⟩, by
      obtain ⟨h1, h2⟩ := hwin w.1
      obtain ⟨h3, h4⟩ := w.2
      change -(r : ℤ) ≤ e - N + ((w : window r) : ℤ) ∧ e - N + ((w : window r) : ℤ) ≤ e + r - N
      constructor <;> omega⟩
  have hXP : Disjoint (g₀ '' (windowPart r (e + r - N + 1) (e - r - 1) ∪
      windowPart r (e - r) r)) (g₀ '' windowPart r (-(r : ℤ)) (e + r - N)) :=
    disjoint_image_window g₀ g₀ hg₀ hg₀ fun w hw w' hw' => by
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have hXY : Disjoint (g₀ '' (windowPart r (e + r - N + 1) (e - r - 1) ∪
      windowPart r (e - r) r))
      (g₁ '' (windowPart r (-(r : ℤ)) (r - e) ∪ windowPart r (r - e + 1) (N - r - e - 1))) :=
    disjoint_image_window g₀ g₁ hg₀ hg₁ fun w hw w' hw' => by
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have hPY : Disjoint (g₀ '' windowPart r (-(r : ℤ)) (e + r - N))
      (g₁ '' (windowPart r (-(r : ℤ)) (r - e) ∪ windowPart r (r - e + 1) (N - r - e - 1))) :=
    disjoint_image_window g₀ g₁ hg₀ hg₁ fun w hw w' hw' => by
      obtain ⟨h1, h2⟩ := hwin w
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at hw hw' ⊢; omega
  have ha₂ : placeEmbed g₀ a ∈ quditNet (fun _ : Set.Icc (e - N - r) (r : ℤ) => α)
      (g₀ '' (windowPart r (e + r - N + 1) (e - r - 1) ∪ windowPart r (e - r) r) ∪
        g₀ '' windowPart r (-(r : ℤ)) (e + r - N)) := by
    refine (quditNet _).toOrderHom.monotone ?_ (placeEmbed_mem g₀ a)
    rintro _ ⟨w, rfl⟩
    obtain ⟨h1, h2⟩ := hwin w
    by_cases hw : e + r - N + 1 ≤ (w : ℤ)
    · exact Or.inl ⟨w, by simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega, rfl⟩
    · exact Or.inr ⟨w, by simp only [windowPart, Set.mem_ofPred_eq]; omega, rfl⟩
  have hb₂ : placeEmbed g₁ b ∈ quditNet (fun _ : Set.Icc (e - N - r) (r : ℤ) => α)
      (g₀ '' windowPart r (-(r : ℤ)) (e + r - N) ∪
        g₁ '' (windowPart r (-(r : ℤ)) (r - e) ∪
          windowPart r (r - e + 1) (N - r - e - 1))) := by
    refine (quditNet _).toOrderHom.monotone ?_ (placeEmbed_mem g₁ b)
    rintro _ ⟨w, rfl⟩
    obtain ⟨h1, h2⟩ := hwin w
    by_cases hw : N - r - e ≤ (w : ℤ)
    · refine Or.inl ⟨⟨e - N + (w : ℤ), by constructor <;> omega⟩, ?_, ?_⟩
      · change -(r : ℤ) ≤ e - N + (w : ℤ) ∧ e - N + (w : ℤ) ≤ e + r - N
        constructor <;> omega
      · exact Subtype.ext (by rw [hg₀, hg₁])
    · exact Or.inr ⟨w, by simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega, rfl⟩
  refine commute_placeEmbed_transfer hg₀i hg₁i hc₀ hce τ
    (fun w => Subtype.ext (by rw [hg₁, hg₀])) (fun w => ?_)
    (regionCoeff_mem (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ a fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) ξ η)
    (regionCoeff_mem (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ b fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) ζ θ) ?_
  · change ((e : ℤ) : ZMod N) + ((((w : window r)) : ℤ) : ZMod N) =
      0 + (((e - N + ((w : window r) : ℤ) : ℤ)) : ZMod N)
    push_cast
    rw [ZMod.natCast_self]
    ring
  · rw [placeEmbed_regionCoeff hg₀i, placeEmbed_regionCoeff hg₁i]
    exact commute_regionCoeff hXP hXY hPY ha₂ hb₂ hQ _ _ _ _

/-- `commute_of_mem_span` for star-homomorphisms: if `φ` and `ψ` have commuting values on `s` and
`t`, then also on their spans. -/
private theorem commute_of_mem_span_starAlgHom {M B : Type*} [Ring M] [Algebra ℂ M] [Star M]
    [Ring B] [Algebra ℂ B] [Star B] (φ ψ : M →⋆ₐ[ℂ] B) {s t : Set M}
    (h : ∀ u ∈ s, ∀ v ∈ t, Commute (φ u) (ψ v)) {u v : M} (hu : u ∈ Submodule.span ℂ s)
    (hv : v ∈ Submodule.span ℂ t) : Commute (φ u) (ψ v) :=
  commute_of_mem_span φ.toAlgHom.toLinearMap ψ.toAlgHom.toLinearMap h hu hv

/-- If the coefficients of `a` along `Z` and of `b` along `Z'`, placed at the sites `0` and `e` of
the ring, commute, then so do the elements of their spans. -/
private theorem commute_placeHom_of_mem_coeffSpan [Nonempty α] (hN : 2 * r + 1 ≤ N) {e : ℤ}
    {Z Z' : Set (window r)} [Fintype Z] [Fintype Z'] {a b : QuditAlgebra (fun _ : window r => α)}
    (hC : ∀ (ξ η : Z → α) (ζ θ : Z' → α),
      Commute (placeEmbed (fun w : window r => (0 : ZMod N) + ((w : ℤ) : ZMod N))
          (regionCoeff Z a ξ η))
        (placeEmbed (fun w : window r => ((e : ℤ) : ZMod N) + ((w : ℤ) : ZMod N))
          (regionCoeff Z' b ζ θ)))
    {u v : QuditAlgebra (fun _ : window r => α)} (hu : u ∈ coeffSpan Z a)
    (hv : v ∈ coeffSpan Z' b) :
    Commute (placeHom _ (injective_add_window hN 0) u)
      (placeHom _ (injective_add_window hN ((e : ℤ) : ZMod N)) v) :=
  commute_of_mem_span_starAlgHom _ _ (by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    rw [placeHom_apply, placeHom_apply]
    exact hC q.1 q.2 q'.1 q'.2) hu hv

/-- The last step of `commute_windowEmbed_twoArcs`: products `x p y` along `Q`, `M_a`, `P` and
`β γ δ` along `P`, `M_b`, `Q + N`, placed at the sites `0` and `e` of the ring, commute as soon as
the factors on the common arcs do (`hyβ` on `P`, `hxδ` on `Q`). -/
private theorem commute_placeHom_mul_arcs [Nonempty α] (hN : 2 * r + 1 ≤ N) {e : ℤ}
    (he0 : 0 < e) (he : e ≤ 2 * r) (heN : (N : ℤ) ≤ e + 2 * r)
    {x p y β γ δ : QuditAlgebra (fun _ : window r => α)}
    (hx : x ∈ quditNet (fun _ : window r => α) (windowPart r (-(r : ℤ)) (e + r - N)))
    (hp : p ∈ quditNet (fun _ : window r => α) (windowPart r (e + r - N + 1) (e - r - 1)))
    (hy : y ∈ quditNet (fun _ : window r => α) (windowPart r (e - r) r))
    (hβ : β ∈ quditNet (fun _ : window r => α) (windowPart r (-(r : ℤ)) (r - e)))
    (hγ : γ ∈ quditNet (fun _ : window r => α) (windowPart r (r - e + 1) (N - r - e - 1)))
    (hδ : δ ∈ quditNet (fun _ : window r => α) (windowPart r (N - r - e) r))
    (hxδ : Commute (placeHom _ (injective_add_window hN 0) x)
      (placeHom _ (injective_add_window hN ((e : ℤ) : ZMod N)) δ))
    (hyβ : Commute (placeHom _ (injective_add_window hN 0) y)
      (placeHom _ (injective_add_window hN ((e : ℤ) : ZMod N)) β)) :
    Commute (placeHom _ (injective_add_window hN 0) (x * p * y))
      (placeHom _ (injective_add_window hN ((e : ℤ) : ZMod N)) (β * γ * δ)) := by
  simp only [map_mul]
  refine Commute.mul_left (Commute.mul_left ?_ ?_) ?_ <;>
    refine Commute.mul_right (Commute.mul_right ?_ ?_) ?_
  · exact commute_placeHom_of_disjoint hN (-(r : ℤ)) r (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hx hβ
  · exact commute_placeHom_of_disjoint hN (-(r : ℤ)) (N - r - 1) (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hx hγ
  · exact hxδ
  · exact commute_placeHom_of_disjoint hN (-(r : ℤ)) r (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hp hβ
  · exact commute_placeHom_of_disjoint hN (-(r : ℤ)) (N - r - 1) (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hp hγ
  · exact commute_placeHom_of_disjoint hN (e + r - N + 1) (e + r) (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hp hδ
  · exact hyβ
  · exact commute_placeHom_of_disjoint hN (-(r : ℤ)) (N - r - 1) (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hy hγ
  · exact commute_placeHom_of_disjoint hN (e - r) (e + r) (by omega) (fun w hw w' hw' => by
      simp only [windowPart, Set.mem_ofPred_eq] at hw hw'; omega) hy hδ

/-- U4.2, proof of Theorem 5, the case of two arcs (`2 r + 1 ≤ N ≤ e + 2 r`, `0 < e ≤ 2 r`): the
ring windows of `0` and `e` meet in the two arcs `P = {e - r, …, r}` and `Q = {-r, …, e + r - N}`.
The window of `0` is `Q ∪ M_a ∪ P` with `M_a = {e + r - N + 1, …, e - r - 1}`, and that of `e` is
`P ∪ M_b ∪ (Q + N)` with `M_b = {r + 1, …, N - r - 1}` and `Q + N = {N - r, …, e + r}`.
If the placements of `a` at `0` and of `b` at `e` commute on the region `{-r, …, e + r}` of `ℤ`
(`hP`), and those of `a` at `0` and of `b` at `e - N` commute on `{e - N - r, …, r}` (`hQ`), then
the placements of `a` at `0` and of `b` at `e` commute on the ring.

The proof uses the coefficient lemmas of LocalAlgebrasLean (U4.2, Lemmas 3-4). Lemma 3
(`commute_regionCoeff`) turns `hP` into the commutation of the coefficients of `a` along
`Q ∪ M_a` and of `b` along `M_b ∪ (Q + N)`, which are local to `P`, and `hQ` into that of the
coefficients of `a` along `M_a ∪ P` and of `b` along `P ∪ M_b`, which are local to `Q`; both
are carried to the ring through the placements (`placeEmbed_regionCoeff`). Lemma 4
(`exists_sum_mul_mem_coeffSpan`) expands `a` along `Q`, `M_a`, `P` and `b` along `P`, `M_b`,
`Q + N`; the product of the expansions on the ring then commutes term by term, the factors on
different arcs by locality. -/
private theorem commute_windowEmbed_twoArcs (hN : 2 * r + 1 ≤ N) {e : ℤ} (he0 : 0 < e)
    (he : e ≤ 2 * r) (heN : (N : ℤ) ≤ e + 2 * r)
    {a b : Matrix (window r → α) (window r → α) ℂ}
    (f₀ f₁ : window r → Set.Icc (-(r : ℤ)) (e + r)) (hf₀ : ∀ w, (f₀ w : ℤ) = w)
    (hf₁ : ∀ w, (f₁ w : ℤ) = e + w) (hP : Commute (placeEmbed f₀ a) (placeEmbed f₁ b))
    (g₀ g₁ : window r → Set.Icc (e - N - r) (r : ℤ)) (hg₀ : ∀ w, (g₀ w : ℤ) = w)
    (hg₁ : ∀ w, (g₁ w : ℤ) = e - N + w) (hQ : Commute (placeEmbed g₀ a) (placeEmbed g₁ b)) :
    Commute (windowEmbed r 0 a) (windowEmbed r ((e : ℤ) : ZMod N) b) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · have : IsEmpty (Config (fun _ : ZMod N => α)) := isEmpty_fun.mpr ⟨⟨0⟩, hα⟩
    exact Subsingleton.elim (α := QuditAlgebra (fun _ : ZMod N => α)) _ _
  have hwin : ∀ w : window r, -(r : ℤ) ≤ w ∧ (w : ℤ) ≤ r := fun w => w.2
  have hc₀ := injective_add_window (N := N) hN 0
  have hce := injective_add_window (N := N) hN ((e : ℤ) : ZMod N)
  -- the arcs: `Q, M, P` in the window of `0`, and `P, M', Q + N` in the window of `e`
  -- (positions `w` of the window, the site of `w` being `w` and `e + w` respectively)
  -- Lemma 4: the expansions of `a` and `b` along their three arcs
  obtain ⟨n, x, p, y, hx, hp, hy, ha⟩ := exists_sum_mul_mem_coeffSpan (σ := fun _ : window r => α)
    (X := windowPart r (-(r : ℤ)) (e + r - N)) (P := windowPart r (e + r - N + 1) (e - r - 1))
    (Y := windowPart r (e - r) r)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (mem_quditNet_of_forall_mem (fun w => by
      obtain ⟨h1, h2⟩ := hwin w
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) a)
  obtain ⟨n', β, γ, δ, hβ, hγ, hδ, hb⟩ := exists_sum_mul_mem_coeffSpan
    (σ := fun _ : window r => α)
    (X := windowPart r (-(r : ℤ)) (r - e)) (P := windowPart r (r - e + 1) (N - r - e - 1))
    (Y := windowPart r (N - r - e) r)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [windowPart, Set.mem_ofPred_eq] at h1 h2; omega)
    (mem_quditNet_of_forall_mem (fun w => by
      obtain ⟨h1, h2⟩ := hwin w
      simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) b)
  -- the coefficients are local to the remaining arc
  have hall : ∀ (Z : Set (window r)) (m : QuditAlgebra (fun _ : window r => α)),
      (∀ w : window r, w ∈ Z) → m ∈ quditNet (fun _ : window r => α) Z :=
    fun Z m hZ => mem_quditNet_of_forall_mem hZ m
  have hxQ : ∀ l, x l ∈ quditNet (fun _ : window r => α) (windowPart r (-(r : ℤ)) (e + r - N)) :=
    fun l => mem_quditNet_of_mem_coeffSpan
      (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ a fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) (hx l)
  have hyP : ∀ l, y l ∈ quditNet (fun _ : window r => α) (windowPart r (e - r) r) :=
    fun l => mem_quditNet_of_mem_coeffSpan
      (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ a fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) (hy l)
  have hβP : ∀ t, β t ∈ quditNet (fun _ : window r => α) (windowPart r (-(r : ℤ)) (r - e)) :=
    fun t => mem_quditNet_of_mem_coeffSpan
      (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ b fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) (hβ t)
  have hδQ : ∀ t, δ t ∈ quditNet (fun _ : window r => α) (windowPart r (N - r - e) r) :=
    fun t => mem_quditNet_of_mem_coeffSpan
      (Set.disjoint_left.mpr fun w h1 h2 => by
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq] at h1 h2; omega)
      (hall _ b fun w => by
        obtain ⟨h1, h2⟩ := hwin w
        simp only [windowPart, Set.mem_union, Set.mem_ofPred_eq]; omega) (hδ t)
  -- Lemma 3 on `ℤ`, for the two arcs
  have hC1 := commute_regionCoeff_arcP hN he0 he f₀ f₁ hf₀ hf₁ hP
  have hC2 := commute_regionCoeff_arcQ hN he heN g₀ g₁ hg₀ hg₁ hQ
  -- the product of the expansions on the ring commutes term by term
  rw [windowEmbed_eq_placeEmbed, windowEmbed_eq_placeEmbed, ← placeHom_apply _ hc₀,
    ← placeHom_apply _ hce, ha, hb, map_sum, map_sum]
  exact Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun t _ =>
    commute_placeHom_mul_arcs hN he0 he heN (hxQ l) (hp l) (hyP l) (hβP t) (hγ t) (hδQ t)
      (commute_placeHom_of_mem_coeffSpan hN hC2 (hx l) (hδ t))
      (commute_placeHom_of_mem_coeffSpan hN hC1 (hy l) (hβ t))

/-- U4.2, proof of Theorem 5 (commutation): for `2 r + 1 ≤ N` the local rule placed at two
different sites of the ring commutes. By translation the sites are `0` and `e`, `0 < e < N`; if
`e + 2 r < N` the windows lie in `{-r, …, e + r}`, if `2 r < e` those of `0` and `e - N` lie in
`{e - N - r, …, r}`, both mapped injectively into the ring; otherwise the windows meet in two arcs
(`commute_windowEmbed_twoArcs`). -/
theorem IsAutomatonOfRange.commute_windowEmbed (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) {x y : ZMod N} (hxy : x ≠ y) (i j k l : α) :
    Commute (windowEmbed r x (hT.localRule i j)) (windowEmbed r y (hT.localRule k l)) := by
  suffices h : ∀ z : ZMod N, z ≠ 0 →
      Commute (windowEmbed r 0 (hT.localRule i j)) (windowEmbed r z (hT.localRule k l)) by
    have := (h (y - x) (sub_ne_zero.mpr hxy.symm)).map
      (ringTranslation N α (Multiplicative.ofAdd x))
    rwa [ringTranslation_windowEmbed, ringTranslation_windowEmbed, zero_add, sub_add_cancel]
      at this
  intro z hz
  obtain ⟨e, he0, heN, rfl⟩ : ∃ e : ℤ, 0 < e ∧ e < N ∧ ((e : ℤ) : ZMod N) = z := by
    refine ⟨(z.val : ℤ), ?_, ?_, by simp⟩
    · have := (ZMod.val_ne_zero z).mpr hz
      omega
    · exact_mod_cast ZMod.val_lt z
  by_cases h1 : e + 2 * r < N
  · exact hT.commute_windowEmbed_of_mem_Icc he0.ne' (lo := -(r : ℤ)) (hi := e + r) (by linarith)
      (fun w hw => ⟨hw.1, by linarith [hw.2]⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩) i j k l
  by_cases h2 : 2 * (r : ℤ) < e
  · have hcast : (((e - N : ℤ)) : ZMod N) = ((e : ℤ) : ZMod N) := by simp
    rw [← hcast]
    exact hT.commute_windowEmbed_of_mem_Icc (by omega) (lo := e - N - r) (hi := r) (by linarith)
      (fun w hw => ⟨by linarith [hw.1], hw.2⟩)
      (fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩) i j k l
  · have h1' : (N : ℤ) ≤ e + 2 * r := not_lt.mp h1
    have h2' : e ≤ 2 * r := not_lt.mp h2
    let f₀ : window r → Set.Icc (-(r : ℤ)) (e + r) := fun w => ⟨w, w.2.1, by linarith [w.2.2]⟩
    let f₁ : window r → Set.Icc (-(r : ℤ)) (e + r) :=
      fun w => ⟨e + w, by linarith [w.2.1], by linarith [w.2.2]⟩
    let g₀ : window r → Set.Icc (e - N - r) (r : ℤ) := fun w => ⟨w, by linarith [w.2.1], w.2.2⟩
    let g₁ : window r → Set.Icc (e - N - r) (r : ℤ) :=
      fun w => ⟨e - N + w, by linarith [w.2.1], by linarith [w.2.2]⟩
    exact commute_windowEmbed_twoArcs hN he0 h2' h1' f₀ f₁ (fun _ => rfl) (fun _ => rfl)
      (hT.commute_placeEmbed_localRule he0.ne' f₀ f₁ (fun _ => rfl) (fun _ => rfl) i j k l)
      g₀ g₁ (fun _ => rfl) (fun _ => rfl)
      (hT.commute_placeEmbed_localRule (by omega) g₀ g₁ (fun _ => rfl) (fun _ => rfl) i j k l)

/-! ### The automaton of the ring (Theorem 5) -/

private theorem windowEmbed_localRule_mul (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N)
    (x : ZMod N) (i j k l : α) :
    windowEmbed r x (hT.localRule i j) * windowEmbed r x (hT.localRule k l) =
      if j = k then windowEmbed r x (hT.localRule i l) else 0 := by
  have : Nonempty α := ⟨a₀⟩
  rw [windowEmbed_eq_placeHom hN, ← map_mul, hT.localRule_mul]
  split_ifs <;> simp

private theorem sum_windowEmbed_localRule (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N)
    (x : ZMod N) : ∑ i, windowEmbed r x (hT.localRule i i) = 1 := by
  have : Nonempty α := ⟨a₀⟩
  rw [windowEmbed_eq_placeHom hN, ← map_sum, hT.sum_localRule_self, map_one]

private theorem star_windowEmbed_localRule (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N)
    (x : ZMod N) (i j : α) :
    star (windowEmbed r x (hT.localRule i j)) = windowEmbed r x (hT.localRule j i) := by
  have : Nonempty α := ⟨a₀⟩
  rw [windowEmbed_eq_placeHom hN, ← map_star, hT.star_localRule]

/-- U4.2, Theorem 5 (wrapping), existence and uniqueness: for an automaton of range `r` on `ℤ`
with local rule `G` and `2 r + 1 ≤ N` there is a unique unital star-homomorphism `T_N` of the
algebra of the ring `ZMod N` with `T_N(E^x_{ij}) = π_x(G_{ij})` for every site `x` and all
letters `i`, `j`. -/
theorem IsAutomatonOfRange.existsUnique_wrap (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) :
    ∃! TN : QuditAlgebra (fun _ : ZMod N => α) →⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => α),
      ∀ (x : ZMod N) (i j : α),
        TN (siteUnit (σ := fun _ : ZMod N => α) x i j) = windowEmbed r x (hT.localRule i j) := by
  obtain ⟨φ, hφ⟩ := exists_starAlgHom_siteUnit (Λ := ZMod N) (β := α)
    (fun x i j => windowEmbed r x (hT.localRule i j))
    (fun x i j k l => windowEmbed_localRule_mul hT hN x i j k l)
    (fun x => sum_windowEmbed_localRule hT hN x)
    (fun x i j => star_windowEmbed_localRule hT hN x i j)
    (fun _ _ hxy i j k l => hT.commute_windowEmbed hN hxy i j k l)
  exact ⟨φ, hφ, fun ψ hψ => starAlgHom_ext_siteUnit fun x i j => (hψ x i j).trans (hφ x i j).symm⟩

/-- U4.2, Theorem 5: the homomorphism of `existsUnique_wrap` is bijective. -/
theorem IsAutomatonOfRange.bijective_wrap (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N) :
    Function.Bijective (hT.existsUnique_wrap hN).exists.choose := by
  have : Nonempty α := ⟨a₀⟩
  have hinj : Function.Injective (hT.existsUnique_wrap hN).exists.choose :=
    injective_of_unital (n := Config (fun _ : ZMod N => α)) _
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (hT.existsUnique_wrap hN).exists.choose.toAlgHom.toLinearMap)).mp hinj⟩

/-- U4.2, Theorem 5: the automaton `T_N` of the ring `ZMod N`, a star-automorphism. -/
def IsAutomatonOfRange.wrap (hT : IsAutomatonOfRange a₀ r T) (N : ℕ) [NeZero N]
    (hN : 2 * r + 1 ≤ N) :
    QuditAlgebra (fun _ : ZMod N => α) ≃⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => α) :=
  StarAlgEquiv.ofBijective _ (hT.bijective_wrap hN)

/-- U4.2, Theorem 5: `T_N(E^x_{ij}) = π_x(G_{ij})`. -/
theorem IsAutomatonOfRange.wrap_siteUnit (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N)
    (x : ZMod N) (i j : α) :
    hT.wrap N hN (siteUnit (σ := fun _ : ZMod N => α) x i j) =
      windowEmbed r x (hT.localRule i j) := by
  rw [IsAutomatonOfRange.wrap, StarAlgEquiv.ofBijective_apply]
  exact (hT.existsUnique_wrap hN).exists.choose_spec x i j

/-- U4.2, Theorem 5 (uniqueness): every unital star-homomorphism with `φ(E^x_{ij}) = π_x(G_{ij})`
is `T_N`. -/
theorem IsAutomatonOfRange.eq_wrap (hT : IsAutomatonOfRange a₀ r T) (hN : 2 * r + 1 ≤ N)
    (φ : QuditAlgebra (fun _ : ZMod N => α) →⋆ₐ[ℂ] QuditAlgebra (fun _ : ZMod N => α))
    (hφ : ∀ (x : ZMod N) (i j : α),
      φ (siteUnit (σ := fun _ : ZMod N => α) x i j) = windowEmbed r x (hT.localRule i j)) :
    φ = (hT.wrap N hN).toStarAlgHom :=
  starAlgHom_ext_siteUnit fun x i j => (hφ x i j).trans (hT.wrap_siteUnit hN x i j).symm

/-- U4.2, Theorem 5: `T_N` commutes with the translations of the ring. -/
theorem IsAutomatonOfRange.wrap_ringTranslation (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) (a : ZMod N) (b : QuditAlgebra (fun _ : ZMod N => α)) :
    hT.wrap N hN (ringTranslation N α (Multiplicative.ofAdd a) b) =
      ringTranslation N α (Multiplicative.ofAdd a) (hT.wrap N hN b) := by
  have h := starAlgHom_ext_siteUnit
    (φ := (hT.wrap N hN).toStarAlgHom.comp
      (ringTranslation N α (Multiplicative.ofAdd a)).toStarAlgHom)
    (ψ := (ringTranslation N α (Multiplicative.ofAdd a)).toStarAlgHom.comp
      (hT.wrap N hN).toStarAlgHom) fun x i j => by
    change hT.wrap N hN (ringTranslation N α (Multiplicative.ofAdd a)
        (siteUnit (σ := fun _ : ZMod N => α) x i j)) =
      ringTranslation N α (Multiplicative.ofAdd a)
        (hT.wrap N hN (siteUnit (σ := fun _ : ZMod N => α) x i j))
    rw [ringTranslation_siteUnit, hT.wrap_siteUnit, hT.wrap_siteUnit, ringTranslation_windowEmbed]
  exact DFunLike.congr_fun h b

/-- Locality in the form of the hypotheses of U2, Theorem A (a unitary on a ring of at least
three sites whose automorphism maps `𝒜_N(O)` into `𝒜_N(O + {-1, 0, 1})` for every region `O` is a
matrix product operator) and of U3.3, Proposition 2 (such a unitary that commutes with the
translations has a local rule at every letter): `T_N(𝒜_N(O)) ⊆ 𝒜_N(O + W)` for every region `O`.
It follows from the case of single sites, since `𝒜_N(O)` is generated by the `𝒜_N({x})`, `x ∈ O`,
and is not stated in the proposal. -/
theorem IsAutomatonOfRange.map_quditNet_wrap_le (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) (O : Set (ZMod N)) :
    (quditNet (fun _ : ZMod N => α) O).map (hT.wrap N hN).toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) (O + ringNbhd N r) := by
  have mono := (quditNet (fun _ : ZMod N => α)).toOrderHom.monotone
  have key : ∀ s : Finset (ZMod N), ∀ M ∈ quditNet (fun _ : ZMod N => α) (s : Set (ZMod N)),
      hT.wrap N hN M ∈ quditNet (fun _ : ZMod N => α) ((s : Set (ZMod N)) + ringNbhd N r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro M hM
      rw [Finset.coe_empty] at hM
      rw [eq_smul_one_of_mem_quditNet_empty hM (fun _ => a₀), map_smul, map_one]
      exact Subalgebra.smul_mem _ (one_mem _) _
    | insert y s hy ih =>
      intro M hM
      rw [Finset.coe_insert] at hM ⊢
      obtain ⟨C, hC, rfl⟩ := exists_expansion_siteUnit (by simpa using hy) hM
      simp only [map_sum, map_mul]
      refine sum_mem fun i _ => sum_mem fun j _ => mul_mem ?_ ?_
      · rw [hT.wrap_siteUnit]
        exact mono (Set.add_subset_add_right (Set.singleton_subset_iff.mpr
          (Set.mem_insert y _))) (windowEmbed_mem r y _)
      · exact mono (Set.add_subset_add_right (Set.subset_insert y _)) (ih _ (hC i j))
  rintro _ ⟨M, hM, rfl⟩
  have := key (Set.toFinite O).toFinset M (by rwa [Set.Finite.coe_toFinset])
  rwa [Set.Finite.coe_toFinset] at this

/-- U4.2, Theorem 5 (locality): `T_N(𝒜_N({x})) ⊆ 𝒜_N(x + W)`. -/
theorem IsAutomatonOfRange.map_quditNet_singleton_wrap_le (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) (x : ZMod N) :
    (quditNet (fun _ : ZMod N => α) {x}).map (hT.wrap N hN).toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) ({x} + ringNbhd N r) :=
  hT.map_quditNet_wrap_le hN {x}

/-- U4.2, Corollary 6 (the unitary of the ring): there is a unitary `U_N` with
`T_N(b) = U_N* b U_N` for all `b`, unique up to a phase: a unitary `V` has the same property if and
only if `V = c U_N` with `‖c‖ = 1` (LocalAlgebrasLean L12, Theorems 1-2). -/
theorem IsAutomatonOfRange.exists_unitary_wrap (hT : IsAutomatonOfRange a₀ r T)
    (hN : 2 * r + 1 ≤ N) :
    ∃ U : unitary (QuditAlgebra (fun _ : ZMod N => α)),
      (∀ b, hT.wrap N hN b = unitaryAut U b) ∧
        ∀ V : unitary (QuditAlgebra (fun _ : ZMod N => α)),
          (∀ b, hT.wrap N hN b = unitaryAut V b) ↔
            ∃ c : ℂ, ‖c‖ = 1 ∧
              (V : QuditAlgebra (fun _ : ZMod N => α)) =
                c • (U : QuditAlgebra (fun _ : ZMod N => α)) := by
  obtain ⟨U, hU, hUf⟩ :=
    LocalAlgebrasLean.Matrix.exists_unitary_eq_conj_of_starAlgEquiv (hT.wrap N hN).symm
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hconj : ∀ b, hT.wrap N hN b = star U * b * U := by
    intro b
    have h := hUf (hT.wrap N hN b)
    rw [StarAlgEquiv.symm_apply_apply] at h
    calc hT.wrap N hN b = (star U * U) * hT.wrap N hN b * (star U * U) := by
          rw [hU1, one_mul, mul_one]
      _ = star U * (U * hT.wrap N hN b * star U) * U := by simp only [mul_assoc]
      _ = star U * b * U := by rw [← h]
  refine ⟨⟨U, hU⟩, fun b => hconj b, fun V => ⟨fun hV => ?_, ?_⟩⟩
  · have hV2 : (V : QuditAlgebra (fun _ : ZMod N => α)) * star (V : QuditAlgebra _) = 1 :=
      Unitary.mul_star_self_of_mem V.2
    refine (LocalAlgebrasLean.Matrix.conj_eq_conj_iff_exists_phase hU V.2).mp fun M => ?_
    have h := (hconj (U * M * star U)).symm.trans (hV (U * M * star U))
    rw [unitaryAut_apply] at h
    have hM : star U * (U * M * star U) * U = M := by
      calc star U * (U * M * star U) * U = (star U * U) * M * (star U * U) := by
            simp only [mul_assoc]
        _ = M := by rw [hU1, one_mul, mul_one]
    rw [hM] at h
    calc U * M * star U = ((V : QuditAlgebra _) * star (V : QuditAlgebra _)) * (U * M * star U) *
          ((V : QuditAlgebra _) * star (V : QuditAlgebra _)) := by rw [hV2, one_mul, mul_one]
      _ = (V : QuditAlgebra _) * (star (V : QuditAlgebra _) * (U * M * star U) *
          (V : QuditAlgebra _)) * star (V : QuditAlgebra _) := by simp only [mul_assoc]
      _ = (V : QuditAlgebra _) * M * star (V : QuditAlgebra _) := by rw [← h]
  · rintro ⟨c, hc, hVc⟩ b
    have hcc : star c * c = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hc, Complex.ofReal_one, one_pow]
    have hcc' : c * star c = 1 := by rw [mul_comm]; exact hcc
    rw [unitaryAut_apply, hVc, hconj, star_smul]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hcc', one_smul]

end Ring

/-! ### Range one: the block tensor (Corollary 7) -/

section Brick

variable {a₀ : α}
  {T : quasiLocalAlgebra (chainRef a₀) →⋆ₐ[ℂ] quasiLocalAlgebra (chainRef a₀)}

/-- A ring of `3 M` sites, `M ≥ 1`, has at least `2 · 1 + 1` sites. -/
theorem three_le_three_mul (M : ℕ) [NeZero M] : 2 * 1 + 1 ≤ 3 * M := by
  have := NeZero.pos M
  omega

/-- The local rule at the letter `τ` in the sense of U3.3, `f(i) = G_{iτ}` on triples. -/
def IsAutomatonOfRange.ruleAt (hT : IsAutomatonOfRange a₀ 1 T) (τ : α) :
    α → Matrix (α × α × α) (α × α × α) ℂ :=
  fun i => Matrix.reindex windowOneEquiv windowOneEquiv (hT.localRule i τ)

/-- U4.2, Corollary 7, first part: for range one and every `M ≥ 1`, if `U` is a unitary of
Corollary 6 on the ring of `3 M` sites, then `V = U*` has the local rule `f(i) = G_{iτ}` at `τ` in
the sense of U3.3, `V E^x_{iτ} V* = ι_x(f(i))`, where `ι_x` is U3.3's three-site embedding
(`tripleEmbed`) of matrices on triples into the sites `x - 1, x, x + 1`. -/
theorem IsAutomatonOfRange.hasLocalRule_star (hT : IsAutomatonOfRange a₀ 1 T) (M : ℕ) [NeZero M]
    (U : unitary (QuditAlgebra (fun _ : ZMod (3 * M) => α)))
    (hU : ∀ b, hT.wrap (3 * M) (three_le_three_mul M) b = unitaryAut U b) (τ : α) :
    HasLocalRule (star U) (hT.ruleAt τ) τ := by
  intro x i
  rw [unitaryAut_symm_apply, Unitary.coe_star, star_star, ← unitaryAut_apply, ← hU,
    hT.wrap_siteUnit, windowEmbed_one]
  rfl

/-- U4.2, Corollary 7 (one block tensor for all rings, range one): with `V = U*` as in
`hasLocalRule_star`, U3.3's block tensor `B_{f,σ}` (`brickTensor`, the tensor of a block of three
sites built from the local rule `f` and the letter `σ`), which depends only on `G`, `σ` and `τ` and
not on `M`, satisfies `op_M(B_{f,σ}) = conj (V(σ^{3M}, τ^{3M})) Φ(V)` on the ring of `3 M` sites.
Here `op_M(B)` is the operator `(uniformRingMPO M B).toMatrix` of the uniform matrix product
operator of `B` on `M` blocks, `Φ = ringBlockEquiv 3 M` regroups the ring of `3 M` sites into `M`
blocks of three sites, and `V(σ^{3M}, τ^{3M})` is the entry of `V` at the constant configurations;
the identity is U3.3, Theorem 4 (`uniformRingMPO_brickTensor`), applied to `V`. -/
theorem IsAutomatonOfRange.uniformRingMPO_brickTensor_ruleAt (hT : IsAutomatonOfRange a₀ 1 T)
    (M : ℕ) [NeZero M] (U : unitary (QuditAlgebra (fun _ : ZMod (3 * M) => α)))
    (hU : ∀ b, hT.wrap (3 * M) (three_le_three_mul M) b = unitaryAut U b) (σ τ : α) :
    (uniformRingMPO M (brickTensor (hT.ruleAt τ) σ)).toMatrix =
      star ((star (U : QuditAlgebra (fun _ : ZMod (3 * M) => α))) (fun _ => σ) (fun _ => τ)) •
        ringBlockEquiv 3 M α (star (U : QuditAlgebra (fun _ : ZMod (3 * M) => α))) := by
  have h := uniformRingMPO_brickTensor M (hT.ruleAt τ) σ τ (star U)
    (hT.hasLocalRule_star M U hU τ)
  rwa [Unitary.coe_star] at h

end Brick

end QCALean.Qudit

end

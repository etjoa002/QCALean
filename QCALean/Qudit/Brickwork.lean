/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Qudit.MPO
import LocalAlgebrasLean.Qudit.Ring
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The brickwork form of a translation-invariant automaton of range one

Milestone U3.3 of the qudit programme. A unitary `U` on the ring `ZMod N` has the local rule `f`
at the letter `τ₀` if `U E^x_{i τ₀} U* = ι_x (f i)` for every site `x` and letter `i`, where
`ι_x (m)` is the matrix `m` on `α³` acting on the sites `x - 1, x, x + 1` (U3.3, Definition 1 and
equation (1)); a unitary of range one that commutes with the translations has a local rule at every
letter (U3.3, Proposition 2), and the identity has the local rule `f i = 1 ⊗ |i⟩⟨τ₀| ⊗ 1`.
Here `T_U(b) = U* b U` is `unitaryAut U`, so `HasLocalRule U f τ₀` says
`U E^x_{i τ₀} U* = ι_x (f i)`.

U2's product lemma holds for the product taken in the order of any enumeration of the sites
(U3.3, Lemma 7, in `QCALean.Qudit.MPO`): the tensor at a site is the product of the three site
parts contributed by its neighbours and itself, in the order in which the contributors occur. For
the brickwork enumeration,
first the sites `≡ 0`, then `≡ 1`, then `≡ 2` modulo `3`, on a ring of `3 M` sites, the three
orders that occur give the site tensors `A^(p)` of Definition 3, which do not depend on the site
beyond its class; contracting the two inner edges of every block of three sites gives the block
tensor `B_{f,σ₀}`, and its uniform matrix product operator on the `M` blocks is
`conj (U(σ₀^{3M}, τ₀^{3M}))` times the regrouped `U` (U3.3, Theorem 4). Rescaling by an `M`-th
root `μ` of that scalar gives Corollary 5: the uniform matrix product operator of `μ⁻¹ B_{f,σ₀}`
is the regrouped `U`.
Here `Φ` is `ringBlockEquiv 3 M` (the regrouping into `M` blocks of three sites), `op_M(B)` is
`(uniformRingMPO M B).toMatrix`, and `U(σ₀^{3M}, τ₀^{3M})` is the entry of `U` at the constant
configurations.

## Main definitions and results

* `QCALean.Qudit.tripleEmbed` (Definition 1), `HasLocalRule` (equation (1)),
  `tripleEmbed_eq_sum` (the expansion of `ι_x (m)` used in the proof of Theorem 4),
  `hasLocalRule_one` (the local rule of the identity)
* `QCALean.Qudit.exists_hasLocalRule` (Proposition 2)
* `QCALean.Qudit.BrickBond`, `ruleCoeff`, `brickSiteTensor`, `brickTensor` (Definition 3),
  `card_brickBond`; the uniform matrix product operator `uniformRingMPO` of Definition 3 is in
  `QCALean.Qudit.MPO`
* `QCALean.Qudit.uniformRingMPO_brickTensor` (Theorem 4)
* `QCALean.Qudit.uniformRingMPO_smul_brickTensor`, `exists_uniformRingMPO_of_isLocal`
  (Corollary 5)
-/

noncomputable section

open Matrix LocalAlgebrasLean LocalAlgebrasLean.Qudit QCALean.Net
open scoped Pointwise Matrix.Norms.L2Operator Kronecker

namespace QCALean.Qudit

universe u

/-- In a list without repetitions, a family of lists empty at every entry other than `w`
flattens to its list at `w`. -/
private theorem flatten_map_eq_of_mem {ι β : Type*} {l : List ι} (hl : l.Nodup) {w : ι}
    (hw : w ∈ l) (h : ι → List β) (h0 : ∀ y ∈ l, y ≠ w → h y = []) :
    (l.map h).flatten = h w := by
  induction l with
  | nil => simp at hw
  | cons y l ih =>
    rw [List.map_cons, List.flatten_cons]
    obtain ⟨hy, hl'⟩ := List.nodup_cons.mp hl
    by_cases hyw : y = w
    · subst hyw
      have : (l.map h).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro k hk
        obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hk
        exact h0 y' (List.mem_cons_of_mem _ hy') fun e => hy (e ▸ hy')
      rw [this, List.append_nil]
    · rw [h0 y List.mem_cons_self hyw, List.nil_append]
      exact ih hl' ((List.mem_cons.mp hw).resolve_left (Ne.symm hyw))
        fun y' hy' => h0 y' (List.mem_cons_of_mem _ hy')

/-- Contracting the two inner edges of every block of three sites: the sum over bond assignments
on `ZMod (3 M)` of the products of the matrices `T z` is the sum over bond assignments on the
blocks of the products of the block matrices `T (3q) T (3q+1) T (3q+2)` (LocalAlgebrasLean L12,
Proposition 4, for blocks of three sites). -/
private theorem sum_prod_block {D : Type*} [Fintype D] (M : ℕ) [NeZero M]
    (T : ZMod (3 * M) → Matrix D D ℂ) :
    ∑ b : ZMod (3 * M) → D, ∏ z, T z (b z) (b (z + 1)) =
      ∑ b : ZMod M → D, ∏ q, (T (ringBlockSite 3 M q 0) * T (ringBlockSite 3 M q 1) *
        T (ringBlockSite 3 M q 2)) (b q) (b (q + 1)) := by
  classical
  rw [sum_prod_ringBlock 3 M T]
  simp [List.ofFn_succ, mul_assoc]

section Brickwork

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- U3.3, Definition 1 (three-site embedding): `m` acting on the sites `x - 1, x, x + 1`, in this
order, and as the identity elsewhere. -/
def tripleEmbed {N : ℕ} [NeZero N] (x : ZMod N) (m : Matrix (α × α × α) (α × α × α) ℂ) :
    QuditAlgebra (fun _ : ZMod N => α) :=
  Matrix.of fun s s' =>
    if ∀ y, y ≠ x - 1 → y ≠ x → y ≠ x + 1 → s y = s' y then
      m (s (x - 1), s x, s (x + 1)) (s' (x - 1), s' x, s' (x + 1))
    else 0

/-- U3.3, equation (1): `U` has the local rule `f` at the letter `τ₀`,
`U E^x_{i τ₀} U* = ι_x (f i)` for every site `x` and letter `i`. -/
def HasLocalRule {N : ℕ} [NeZero N] (U : unitary (QuditAlgebra (fun _ : ZMod N => α)))
    (f : α → Matrix (α × α × α) (α × α × α) ℂ) (τ₀ : α) : Prop :=
  ∀ (x : ZMod N) (i : α),
    (unitaryAut U).symm (siteUnit (σ := fun _ : ZMod N => α) x i τ₀) = tripleEmbed x (f i)

/-- U3.3, Proposition 2: for `N ≥ 3`, a unitary of range one that commutes with the translations
has a local rule at every letter. Range one means `T_U(A(O)) ⊆ A(O + {-1, 0, 1})` for every
region `O`, and commuting with the translations means `α_a(U) = U`. -/
theorem exists_hasLocalRule {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (U : unitary (QuditAlgebra (fun _ : ZMod N => α)))
    (hU : ∀ O, (quditNet (fun _ : ZMod N => α) O).map (unitaryAut U).toStarAlgHom ≤
      quditNet (fun _ : ZMod N => α) (O + ({-1, 0, 1} : Set (ZMod N))))
    (hT : ∀ a : ZMod N, ringTranslation N α (Multiplicative.ofAdd a)
      (U : QuditAlgebra (fun _ : ZMod N => α)) = (U : QuditAlgebra (fun _ : ZMod N => α)))
    (τ₀ : α) :
    ∃ f, HasLocalRule U f τ₀ := by
  obtain ⟨hd1, hd2, hd3, -, -⟩ := triple_ne hN (0 : ZMod N)
  simp only [zero_sub, zero_add] at hd1 hd2 hd3
  -- the image of `E^0_{i τ₀}` is local to `{-1, 0, 1}`
  let X : α → QuditAlgebra (fun _ : ZMod N => α) := fun i =>
    (unitaryAut U).symm (siteUnit (σ := fun _ : ZMod N => α) 0 i τ₀)
  have hX : ∀ i, IsLocal ({-1, 0, 1} : Set (ZMod N)) (X i) := by
    intro i
    let T : LocalityPreservingAut (quditNet (fun _ : ZMod N => α))
        (fun O => O + ({-1, 0, 1} : Set (ZMod N))) := ⟨unitaryAut U, hU⟩
    have h : X i ∈ quditNet (fun _ : ZMod N => α)
        (transposeNbhd (fun O => O + ({-1, 0, 1} : Set (ZMod N))) {0}) :=
      T.symmQudit.apply_mem (O := {0})
        (mem_localAlgebra.mpr (isLocal_siteUnit (σ := fun _ : ZMod N => α) 0 i τ₀))
    rw [transposeNbhd_add] at h
    change X i ∈ quditNet _ ({0} + -({-1, 0, 1} : Set (ZMod N))) at h
    rw [singleton_add_neg_triple, zero_sub, zero_add] at h
    exact mem_localAlgebra.mp h
  -- the matrix of the local rule, read off at the reference configuration `τ₀`
  let cfg : α × α × α → Config (fun _ : ZMod N => α) := fun t y =>
    if y = -1 then t.1 else if y = 0 then t.2.1 else if y = 1 then t.2.2 else τ₀
  refine ⟨fun i => Matrix.of fun t t' => X i (cfg t) (cfg t'), fun x i => ?_⟩
  -- translating from the site `0` to the site `x`
  have hsu : siteUnit (σ := fun _ : ZMod N => α) x i τ₀ =
      ringTranslation N α (Multiplicative.ofAdd x)
        (siteUnit (σ := fun _ : ZMod N => α) 0 i τ₀) := by
    rw [ringTranslation_siteUnit, zero_add]
  have hcomm : ∀ b, (unitaryAut U).symm (ringTranslation N α (Multiplicative.ofAdd x) b) =
      ringTranslation N α (Multiplicative.ofAdd x) ((unitaryAut U).symm b) := by
    intro b
    rw [unitaryAut_symm_apply, unitaryAut_symm_apply, map_mul, map_mul, map_star, hT x]
  rw [hsu, hcomm]
  ext t t'
  rw [ringTranslation_apply, relabel_apply]
  simp only [tripleEmbed, Matrix.of_apply]
  split_ifs with hc
  · have hres : ∀ r : Config (fun _ : ZMod N => α),
        restrict ({-1, 0, 1} : Set (ZMod N)) (r ∘ ⇑(Equiv.addRight x)) =
          restrict ({-1, 0, 1} : Set (ZMod N)) (cfg (r (x - 1), r x, r (x + 1))) := by
      intro r
      funext ⟨u, hu⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simp only [restrict, Function.comp_apply, Equiv.coe_addRight, cfg, ite_eq_left rfl]
        congr 1
        ring
      · change r (0 + x) = cfg (r (x - 1), r x, r (x + 1)) 0
        rw [zero_add]
        simp only [cfg, ite_eq_right (Ne.symm hd1), ↓reduceIte]
      · change r (1 + x) = cfg (r (x - 1), r x, r (x + 1)) 1
        rw [add_comm]
        simp only [cfg, ite_eq_right hd3, ite_eq_right hd2, ↓reduceIte]
    refine (hX i).2 _ _ _ _ ?_ ?_ (hres t) (hres t')
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      exact hc (u + x) (fun h => hu.1 (by linear_combination h))
        (fun h => hu.2.1 (by linear_combination h)) (fun h => hu.2.2 (by linear_combination h))
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      simp only [cfg, ite_eq_right hu.1, ite_eq_right hu.2.1, ite_eq_right hu.2.2]
  · refine (hX i).1 _ _ fun hA => hc fun y h1 h2 h3 => ?_
    have := hA (y - x) (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => h1 (by linear_combination h), fun h => h2 (by linear_combination h),
        fun h => h3 (by linear_combination h)⟩)
    change t (y - x + x) = t' (y - x + x) at this
    rwa [sub_add_cancel] at this

/-- The identity has the local rule `f i = 1 ⊗ |i⟩⟨τ₀| ⊗ 1` at every letter `τ₀`, on a ring of at
least three sites. -/
theorem hasLocalRule_one {N : ℕ} [NeZero N] (hN : 3 ≤ N) (τ₀ : α) :
    HasLocalRule (1 : unitary (QuditAlgebra (fun _ : ZMod N => α)))
      (fun i => (1 : Matrix α α ℂ) ⊗ₖ (Matrix.single i τ₀ (1 : ℂ) ⊗ₖ (1 : Matrix α α ℂ))) τ₀ := by
  intro x i
  obtain ⟨hd1, hd2, -, -, -⟩ := triple_ne hN x
  rw [unitaryAut_symm_apply]
  change (1 : QuditAlgebra (fun _ : ZMod N => α)) * _ * star 1 = _
  rw [one_mul, star_one, mul_one]
  ext s s'
  have hag : AgreesOff {x} s s' ↔ s (x - 1) = s' (x - 1) ∧ s (x + 1) = s' (x + 1) ∧
      ∀ y, y ≠ x - 1 → y ≠ x → y ≠ x + 1 → s y = s' y := by
    constructor
    · intro h
      exact ⟨h _ fun h' => hd1 (Set.mem_singleton_iff.mp h'),
        h _ fun h' => hd2 (Set.mem_singleton_iff.mp h'), fun y _ h2 _ => h y h2⟩
    · rintro ⟨h1, h3, h⟩ y hy
      by_cases e1 : y = x - 1
      · rw [e1]; exact h1
      by_cases e3 : y = x + 1
      · rw [e3]; exact h3
      exact h y e1 (fun e => hy (Set.mem_singleton_iff.mpr e)) e3
  rw [siteUnit_apply]
  simp only [hag, tripleEmbed, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.single]
  split_ifs <;> simp_all

/-- U3.3, Definition 3: the bond of the block tensor, two labels of matrix units of a site. A label
is `(α', β')` on the edge into a site and `(α, β)` on the edge out of it; `α'` labels the unit of
the left neighbour contributed by the site, `β'` that of the site contributed by the left
neighbour. `ProdBond` has the two components in the opposite order. -/
abbrev BrickBond (α : Type u) : Type u := (α × α) × (α × α)

/-- U3.3, Definition 3: the coefficient `g_j(μ, ν)` of a local rule, a matrix on the middle
site; `μ` is the pair (row, column) at `x - 1` and `ν` the pair at `x + 1`. -/
def ruleCoeff (f : α → Matrix (α × α × α) (α × α × α) ℂ) (j : α) (μ ν : α × α) :
    Matrix α α ℂ :=
  Matrix.of fun m n => f j (μ.1, m, ν.1) (μ.2, n, ν.2)

/-- U3.3, Definition 3: the site tensors `A^(p)`, `p = 0, 1, 2`, at the letters `i, j`. -/
def brickSiteTensor (f : α → Matrix (α × α × α) (α × α × α) ℂ) (σ₀ : α) (p : Fin 3) (i j : α) :
    Matrix (BrickBond α) (BrickBond α) ℂ :=
  Matrix.of fun L R =>
    let g := ruleCoeff f j L.1 R.2
    let ea : Matrix α α ℂ := Matrix.single R.1.1 R.1.2 1
    let eb : Matrix α α ℂ := Matrix.single L.2.1 L.2.2 1
    (if p = 0 then g * ea * eb else if p = 1 then eb * g * ea else ea * eb * g) i σ₀

/-- U3.3, Definition 3: the block tensor `B_{f,σ₀}` on words of three letters. -/
def brickTensor (f : α → Matrix (α × α × α) (α × α × α) ℂ) (σ₀ : α) (w w' : Fin 3 → α) :
    Matrix (BrickBond α) (BrickBond α) ℂ :=
  brickSiteTensor f σ₀ 0 (w 0) (w' 0) * brickSiteTensor f σ₀ 1 (w 1) (w' 1) *
    brickSiteTensor f σ₀ 2 (w 2) (w' 2)

omit [DecidableEq α] in
/-- U3.3, Definition 3: the bond of the block tensor has `|α| ^ 4` labels. -/
theorem card_brickBond : Fintype.card (BrickBond α) = Fintype.card α ^ 4 := by
  simp only [BrickBond, Fintype.card_prod]
  ring

/-- The expansion of a three-site embedding in the matrix units of `x - 1` and `x + 1`: for
`3 ≤ N`, `ι_x (f i) = Σ_c E^{x-1}_{c.1} E^{x+1}_{c.2} · siteEmbed x (ruleCoeff f i c.1 c.2)`, the
sum over the labels `c` of the units at `x - 1` and `x + 1`. The coefficients are the embeddings at
`x` of the matrices `g_i(μ, ν)` (U3.3, proof of Theorem 4). -/
theorem tripleEmbed_eq_sum {N : ℕ} [NeZero N] (hN : 3 ≤ N) (x : ZMod N)
    (f : α → Matrix (α × α × α) (α × α × α) ℂ) (i : α) :
    tripleEmbed x (f i) = ∑ c : ProdChoice (fun _ : ZMod N => α) x,
      siteUnit (σ := fun _ : ZMod N => α) (x - 1) c.1.1 c.1.2 *
        (siteUnit (σ := fun _ : ZMod N => α) (x + 1) c.2.1 c.2.2 *
          siteEmbed (σ := fun _ : ZMod N => α) x (ruleCoeff f i c.1 c.2)) := by
  obtain ⟨hd1, hd2, hd3, -, -⟩ := triple_ne hN x
  ext s s'
  have hag : ∀ k k' : α,
      AgreesOff {x} (Function.update (Function.update s (x - 1) k) (x + 1) k') s' ↔
        k = s' (x - 1) ∧ k' = s' (x + 1) ∧
          ∀ y, y ≠ x - 1 → y ≠ x → y ≠ x + 1 → s y = s' y := by
    intro k k'
    constructor
    · intro h
      refine ⟨?_, ?_, fun y h1 h2 h3 => ?_⟩
      · have := h (x - 1) fun h' => hd1 (Set.mem_singleton_iff.mp h')
        rwa [Function.update_of_ne hd3.symm, Function.update_self] at this
      · have := h (x + 1) fun h' => hd2 (Set.mem_singleton_iff.mp h')
        rwa [Function.update_self] at this
      · have := h y fun h' => h2 (Set.mem_singleton_iff.mp h')
        rwa [Function.update_of_ne h3, Function.update_of_ne h1] at this
    · rintro ⟨rfl, rfl, h⟩ y hy
      have hy' : y ≠ x := fun h' => hy (Set.mem_singleton_iff.mpr h')
      by_cases h3 : y = x + 1
      · subst h3
        rw [Function.update_self]
      by_cases h1 : y = x - 1
      · subst h1
        rw [Function.update_of_ne h3, Function.update_self]
      rw [Function.update_of_ne h3, Function.update_of_ne h1]
      exact h y h1 hy' h3
  have hx : ∀ k k' : α, Function.update (Function.update s (x - 1) k) (x + 1) k' x = s x :=
    fun k k' => by rw [Function.update_of_ne hd2.symm, Function.update_of_ne hd1.symm]
  rw [Matrix.sum_apply, Finset.sum_eq_single ((s (x - 1), s' (x - 1)), (s (x + 1), s' (x + 1)))]
  · simp only [siteUnit_mul_apply, siteEmbed_apply, Function.update_of_ne hd3, ↓reduceIte]
    by_cases hc : ∀ y, y ≠ x - 1 → y ≠ x → y ≠ x + 1 → s y = s' y
    · rw [ite_eq_left ((hag _ _).mpr ⟨rfl, rfl, hc⟩), hx]
      simp only [tripleEmbed, Matrix.of_apply, ite_eq_left hc, ruleCoeff]
    · rw [ite_eq_right fun h => hc ((hag _ _).mp h).2.2]
      simp only [tripleEmbed, Matrix.of_apply, ite_eq_right hc]
  · intro c _ hc
    simp only [siteUnit_mul_apply, siteEmbed_apply, Function.update_of_ne hd3]
    split_ifs with h1 h2 h3
    · exfalso
      obtain ⟨e1, e2, -⟩ := (hag _ _).mp h3
      exact hc (Prod.ext (Prod.ext h1.symm e1) (Prod.ext h2.symm e2))
    all_goals rfl
  · exact fun h => absurd (Finset.mem_univ _) h

omit [Fintype α] in
/-- The site part of a matrix unit of a site written as `w = z`. -/
private theorem sitePart_siteUnit_of_eq {N : ℕ} [NeZero N] (r : Config (fun _ : ZMod N => α))
    {z w : ZMod N} (h : w = z) (a b : α) :
    sitePart r z (siteUnit (σ := fun _ : ZMod N => α) w a b) = Matrix.single a b 1 := by
  subst h
  exact sitePart_siteUnit r w a b

/-- U3.3, Theorem 4 (brickwork form): on the ring of `3 M` sites, a unitary with the local rule
`f` at `τ₀` satisfies `op_M(B_{f,σ₀}) = conj (U(σ₀^{3M}, τ₀^{3M})) • Φ(U)`. The block tensor does
not depend on `M`. -/
theorem uniformRingMPO_brickTensor (M : ℕ) [NeZero M] (f : α → Matrix (α × α × α) (α × α × α) ℂ)
    (σ₀ τ₀ : α) (U : unitary (QuditAlgebra (fun _ : ZMod (3 * M) => α)))
    (hU : HasLocalRule U f τ₀) :
    (uniformRingMPO M (brickTensor f σ₀)).toMatrix =
      star ((U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) (fun _ => σ₀) (fun _ => τ₀)) •
        ringBlockEquiv 3 M α (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) := by
  have hN : 3 ≤ 3 * M := by have := NeZero.pos M; omega
  let s₀ : Config (fun _ : ZMod (3 * M) => α) := fun _ => σ₀
  let t₀ : Config (fun _ : ZMod (3 * M) => α) := fun _ => τ₀
  -- the coefficients of the expansions of the `ι_x (f i)`
  let C : (x : ZMod (3 * M)) → α → ProdChoice (fun _ : ZMod (3 * M) => α) x →
      QuditAlgebra (fun _ : ZMod (3 * M) => α) :=
    fun x i c => siteEmbed (σ := fun _ : ZMod (3 * M) => α) x (ruleCoeff f i c.1 c.2)
  have hC : ∀ x i c, C x i c ∈ quditNet (fun _ : ZMod (3 * M) => α) {x} :=
    fun x i c => siteEmbed_mem _ _
  -- the brickwork enumeration: the sites `≡ 0`, then `≡ 1`, then `≡ 2` modulo `3`
  let lst : ℕ → List (ZMod (3 * M)) := fun j =>
    ((Finset.univ : Finset (ZMod (3 * M))).filter fun y => y.val % 3 = j).toList
  have hmem : ∀ j y, y ∈ lst j ↔ y.val % 3 = j := fun j y => by simp [lst]
  have hnd : ∀ j, (lst j).Nodup := fun j => Finset.nodup_toList _
  let l := lst 0 ++ lst 1 ++ lst 2
  have hl : l.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd 0, hnd 1, ?_⟩, hnd 2, ?_⟩
    · intro a ha b hb hab
      rw [hmem] at ha hb
      subst hab
      omega
    · intro a ha b hb hab
      rw [List.mem_append, hmem, hmem] at ha
      rw [hmem] at hb
      subst hab
      omega
  have hall : ∀ y, y ∈ l := by
    intro y
    simp only [l, List.mem_append, hmem]
    omega
  -- (a) the product side is `U(s, a) conj (U(σ₀^N, τ₀^N))`
  have hprod : ∀ s a : Config (fun _ : ZMod (3 * M) => α),
      (prodMPOOf l C s₀).toMatrix s a =
        (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) s a *
          star ((U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) s₀ t₀) := by
    intro s a
    rw [prodMPOOf_toMatrix_apply l hl hall C hC s₀ s a]
    have hF : ∀ x, ∑ c : ProdChoice (fun _ : ZMod (3 * M) => α) x,
        siteUnit (σ := fun _ : ZMod (3 * M) => α) (x - 1) c.1.1 c.1.2 *
          (siteUnit (σ := fun _ : ZMod (3 * M) => α) (x + 1) c.2.1 c.2.2 * C x (a x) c) =
        (unitaryAut U).symm (siteUnit (σ := fun _ : ZMod (3 * M) => α) x (a x) (t₀ x)) :=
      fun x => by rw [hU x (a x), tripleEmbed_eq_sum hN]
    rw [List.map_congr_left fun x _ => hF x]
    exact list_prod_unitaryAut_symm_siteUnit_apply U hl hall s a s₀ t₀
  -- (c) the tensor at `z` is `A^(p)` with `p = z mod 3`
  have hv1 : ∀ x : ZMod (3 * M), (x + 1).val % 3 = (x.val + 1) % 3 := by
    intro x
    have : Fact (1 < 3 * M) := ⟨by omega⟩
    rw [ZMod.val_add, ZMod.val_one, Nat.mod_mod_of_dvd _ ⟨M, rfl⟩]
  have hclass : ∀ z w j, w.val % 3 = j → (w = z + 1 ∨ w = z - 1 ∨ w = z) →
      ((lst j).map (prodFactorsAt z)).flatten = prodFactorsAt z w := by
    intro z w j hw hw'
    have hA := hv1 z
    have hB : z.val % 3 = ((z - 1).val + 1) % 3 := by rw [← hv1, sub_add_cancel]
    refine flatten_map_eq_of_mem (hnd j) ((hmem j w).mpr hw) _ fun y hy hyw => ?_
    rw [hmem] at hy
    have h1 : y - 1 ≠ z := by
      intro h
      obtain rfl : y = z + 1 := by rw [← h, sub_add_cancel]
      rcases hw' with rfl | rfl | rfl
      · exact hyw rfl
      · omega
      · omega
    have h2 : y + 1 ≠ z := by
      intro h
      obtain rfl : y = z - 1 := by rw [← h, add_sub_cancel_right]
      rcases hw' with rfl | rfl | rfl
      · omega
      · exact hyw rfl
      · omega
    have h3 : y ≠ z := by
      rintro rfl
      rcases hw' with rfl | rfl | rfl
      · omega
      · omega
      · exact hyw rfl
    simp only [prodFactorsAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, List.append_nil]
  have hf10 : (1 : Fin 3) ≠ 0 := by decide
  have hf20 : (2 : Fin 3) ≠ 0 := by decide
  have hf21 : (2 : Fin 3) ≠ 1 := by decide
  have htensor : ∀ z (i j : α) (β : ProdBond (fun _ : ZMod (3 * M) => α) z)
      (β' : ProdBond (fun _ : ZMod (3 * M) => α) (z + 1)),
      (prodMPOOf l C s₀).tensor z i j β β' =
        brickSiteTensor f σ₀ (ringBlockPos 3 M z) i j β.swap β'.swap := by
    intro z i j β β'
    obtain ⟨hd1, hd2, -, hd4, hd5⟩ := triple_ne hN z
    have hA := hv1 z
    have hB : z.val % 3 = ((z - 1).val + 1) % 3 := by rw [← hv1, sub_add_cancel]
    have hz : prodFactorsAt z z = [.inr (.inr z)] := by
      simp only [prodFactorsAt, ite_eq_right hd1, ite_eq_right hd2, ↓reduceIte,
        List.nil_append]
    have hz1 : prodFactorsAt z (z + 1) = [.inl (z + 1)] := by
      simp only [prodFactorsAt, add_sub_cancel_right, ite_eq_right hd4, ite_eq_right hd2,
        ↓reduceIte, List.append_nil]
    have hz2 : prodFactorsAt z (z - 1) = [.inr (.inl (z - 1))] := by
      simp only [prodFactorsAt, sub_add_cancel, ite_eq_right hd5, ite_eq_right hd1,
        ↓reduceIte, List.append_nil, List.nil_append]
    have hg : sitePart s₀ z (C z j (β.2, β'.1)) = ruleCoeff f j β.2 β'.1 :=
      sitePart_siteEmbed _ _ _
    have hea : sitePart s₀ z (siteUnit (σ := fun _ : ZMod (3 * M) => α) (z + 1 - 1) β'.2.1 β'.2.2) =
        Matrix.single β'.2.1 β'.2.2 1 :=
      sitePart_siteUnit_of_eq _ (add_sub_cancel_right z 1) _ _
    have heb : sitePart s₀ z (siteUnit (σ := fun _ : ZMod (3 * M) => α) z β.1.1 β.1.2) =
        Matrix.single β.1.1 β.1.2 1 :=
      sitePart_siteUnit _ _ _ _
    change (((prodFactorListOf l).filter fun p => prodFactorSite p = z).map fun p =>
      sitePart s₀ z (prodLocalFactor C z β β' j p)).prod i σ₀ = _
    rw [filter_prodFactorListOf, List.map_append, List.map_append, List.flatten_append,
      List.flatten_append]
    rcases (by omega : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2) with hp | hp | hp
    · rw [hclass z z 0 hp (Or.inr (Or.inr rfl)), hclass z (z + 1) 1 (by omega) (Or.inl rfl),
        hclass z (z - 1) 2 (by omega) (Or.inr (Or.inl rfl)), hz, hz1, hz2,
        show ringBlockPos 3 M z = 0 from Fin.ext hp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, prodLocalFactor, hg, hea, heb, brickSiteTensor, Matrix.of_apply,
        Prod.fst_swap, Prod.snd_swap, ↓reduceIte, mul_assoc]
    · rw [hclass z (z - 1) 0 (by omega) (Or.inr (Or.inl rfl)),
        hclass z z 1 hp (Or.inr (Or.inr rfl)), hclass z (z + 1) 2 (by omega) (Or.inl rfl), hz, hz1,
        hz2,
        show ringBlockPos 3 M z = 1 from Fin.ext hp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, prodLocalFactor, hg, hea, heb, brickSiteTensor, Matrix.of_apply,
        Prod.fst_swap, Prod.snd_swap, ite_eq_right hf10, ↓reduceIte, mul_assoc]
    · rw [hclass z (z + 1) 0 (by omega) (Or.inl rfl), hclass z (z - 1) 1 (by omega)
        (Or.inr (Or.inl rfl)), hclass z z 2 hp (Or.inr (Or.inr rfl)), hz, hz1, hz2,
        show ringBlockPos 3 M z = 2 from Fin.ext hp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, prodLocalFactor, hg, hea, heb, brickSiteTensor, Matrix.of_apply,
        Prod.fst_swap, Prod.snd_swap, ite_eq_right hf20, ite_eq_right hf21, mul_assoc]
  -- (d) contracting the inner edges of the blocks
  ext w w'
  set s := (ringBlockConfigEquiv 3 M α).symm w with hs
  set a := (ringBlockConfigEquiv 3 M α).symm w' with ha
  have hsw : ∀ q j, s (ringBlockSite 3 M q j) = w q j := fun q j =>
    congrFun (congrFun ((ringBlockConfigEquiv 3 M α).apply_symm_apply w) q) j
  have haw : ∀ q j, a (ringBlockSite 3 M q j) = w' q j := fun q j =>
    congrFun (congrFun ((ringBlockConfigEquiv 3 M α).apply_symm_apply w') q) j
  rw [Matrix.smul_apply, ringBlockEquiv_apply, smul_eq_mul, mul_comm, ← hprod s a,
    RingMPO.toMatrix_apply, RingMPO.toMatrix_apply]
  let T : ZMod (3 * M) → Matrix (BrickBond α) (BrickBond α) ℂ := fun z =>
    brickSiteTensor f σ₀ (ringBlockPos 3 M z) (s z) (a z)
  have hT0 : ∀ q (j : Fin 3),
      T (ringBlockSite 3 M q j) = brickSiteTensor f σ₀ j (w q j) (w' q j) := by
    intro q j
    simp only [T, ringBlockPos_ringBlockSite, hsw, haw]
  calc _ = ∑ b : ZMod M → BrickBond α, ∏ q, (T (ringBlockSite 3 M q 0) *
          T (ringBlockSite 3 M q 1) * T (ringBlockSite 3 M q 2)) (b q) (b (q + 1)) := by
        simp only [hT0]
        rfl
    _ = ∑ b : ZMod (3 * M) → BrickBond α, ∏ z, T z (b z) (b (z + 1)) := (sum_prod_block M T).symm
    _ = _ := Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.prodComm _ _) _ _ fun b => by
        simp only [htensor, Equiv.piCongrRight_apply]
        rfl

/-- U3.3, Corollary 5, the explicit form: if `U` has the local rule `f` at `τ₀` and
`c = U(σ₀^{3M}, τ₀^{3M})` is nonzero, then for every `μ` with `μ ^ M = conj c` the uniform matrix
product operator of `μ⁻¹ B_{f,σ₀}` is the regrouped `U`, `Φ(U) = op_M(μ⁻¹ B_{f,σ₀})`. -/
theorem uniformRingMPO_smul_brickTensor (M : ℕ) [NeZero M]
    (f : α → Matrix (α × α × α) (α × α × α) ℂ) (σ₀ τ₀ : α)
    (U : unitary (QuditAlgebra (fun _ : ZMod (3 * M) => α))) (hU : HasLocalRule U f τ₀) (μ : ℂ)
    (hμ : μ ^ M = star ((U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) (fun _ => σ₀) (fun _ => τ₀)))
    (hc : (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) (fun _ => σ₀) (fun _ => τ₀) ≠ 0) :
    (uniformRingMPO M fun w w' => μ⁻¹ • brickTensor f σ₀ w w').toMatrix =
      ringBlockEquiv 3 M α (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne M)] at hμ
    exact hc (star_eq_zero.mp hμ.symm)
  -- scaling the tensor of each of the `M` blocks by `μ⁻¹` scales the operator by `μ⁻ᴹ`
  have hscale : (uniformRingMPO M fun w w' => μ⁻¹ • brickTensor f σ₀ w w').toMatrix =
      μ⁻¹ ^ M • (uniformRingMPO M (brickTensor f σ₀)).toMatrix := by
    ext w w'
    simp only [RingMPO.toMatrix_apply, uniformRingMPO, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [hscale, uniformRingMPO_brickTensor M f σ₀ τ₀ U hU, smul_smul, ← hμ, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ hμ0), one_smul]

/-- U3.3, Corollary 5: a translation-invariant unitary of range one on `ZMod (3 M)` with a nonzero
entry `U(σ₀^{3M}, τ₀^{3M})` between constant configurations is, after regrouping three sites, a
uniform matrix product operator with a block tensor with bond `BrickBond α`, of `|α| ^ 4` labels
(`card_brickBond`). -/
theorem exists_uniformRingMPO_of_isLocal (M : ℕ) [NeZero M]
    (U : unitary (QuditAlgebra (fun _ : ZMod (3 * M) => α)))
    (hU : ∀ O, (quditNet (fun _ : ZMod (3 * M) => α) O).map (unitaryAut U).toStarAlgHom ≤
      quditNet (fun _ : ZMod (3 * M) => α) (O + ({-1, 0, 1} : Set (ZMod (3 * M)))))
    (hT : ∀ a : ZMod (3 * M),
      ringTranslation (3 * M) α (Multiplicative.ofAdd a)
        (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) =
          (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)))
    (σ₀ τ₀ : α)
    (hc : (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) (fun _ => σ₀) (fun _ => τ₀) ≠ 0) :
    ∃ B : (Fin 3 → α) → (Fin 3 → α) → Matrix (BrickBond α) (BrickBond α) ℂ,
      (uniformRingMPO M B).toMatrix =
        ringBlockEquiv 3 M α (U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) := by
  have hN : 3 ≤ 3 * M := by have := NeZero.pos M; omega
  obtain ⟨f, hf⟩ := exists_hasLocalRule hN U hU hT τ₀
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq
    (star ((U : QuditAlgebra (fun _ : ZMod (3 * M) => α)) (fun _ => σ₀) (fun _ => τ₀)))
    (NeZero.pos M)
  exact ⟨_, uniformRingMPO_smul_brickTensor M f σ₀ τ₀ U hf μ hμ hc⟩

end Brickwork

end QCALean.Qudit

end

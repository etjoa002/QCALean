/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Net.LocalityPreservingAut
import LocalAlgebrasLean.Net.Comap
import LocalAlgebrasLean.Lattice.Block

/-!
# Blocking locality-preserving automorphisms

Milestone U1 of the qudit programme. A locality-preserving automorphism of a net stays locality
preserving for every net `Q ↦ 𝒜 (f Q)` pulled back along a monotone map `f` whose neighbourhood
`Θ'` satisfies `Θ (f Q) ≤ f (Θ' Q)` (Proposition 10(a)). For blocks given by a map of sites `σ`,
the blocked neighbourhood is `Q ↦ σ (Θ (σ⁻¹ Q))` (Definition 9(c), Proposition 10(b)). The
pulled-back and blocked nets, and the fact that blocking preserves local commutativity and Haag
duality on single sites (Lemma 11), are in LocalAlgebrasLean (`Net.comap`, `Net.block`).

On `ℤ`, blocks of `k` consecutive sites are given by `x ↦ ⌊x / k⌋`. The blocked neighbourhood of
`O ↦ O + N` is `Q ↦ Q + N^B` with `N^B = {⌊(n + j)/k⌋ : n ∈ N, 0 ≤ j < k}`, the range `r`
becomes at most `⌈r/k⌉ = ⌊(r + k - 1)/k⌋`, and a reversible QCA is a reversible QCA of the
blocked net for the block translations `m ↦ α (k m)` (Proposition 12). The maps of regions,
`blockNbhdMap`, `blockMap`, `blockNbhd` and Proposition 12(a)-(d), are in LocalAlgebrasLean
(`LocalAlgebrasLean.Lattice.Block`; U1 amendment 2); this file keeps what involves an automorphism.

## Main definitions and results

* `QCALean.Net.LocalityPreservingAut.comap`, `QCALean.Net.LocalityPreservingAut.block`
* `QCALean.Net.blockHom`, `QCALean.Net.blockHom_apply`, `QCALean.Net.ReversibleQCA.block`
-/

open scoped Pointwise

namespace QCALean.Net

open LocalAlgebrasLean

section Comap

variable {R R' : Type*} [Preorder R] [Preorder R'] {A : Type*} [CStarAlgebra A]

/-- Milestone U1, Proposition 10(a): if `Θ (f Q) ≤ f (Θ' Q)` for every `Q`, a locality-preserving
automorphism with neighbourhood `Θ` for `𝒜` is one with neighbourhood `Θ'` for the net pulled
back along `f`. -/
def LocalityPreservingAut.comap {𝒜 : LocalAlgebrasLean.Net R A} {Θ : R → R}
    (T : LocalityPreservingAut 𝒜 Θ) (f : R' →o R) (Θ' : R' → R')
    (h : ∀ Q, Θ (f Q) ≤ f (Θ' Q)) : LocalityPreservingAut (𝒜.comap f) Θ' where
  rule := T.rule
  isLocal Q := (T.isLocal (f Q)).trans (𝒜.mono (h Q))

@[simp] theorem LocalityPreservingAut.comap_rule {𝒜 : LocalAlgebrasLean.Net R A} {Θ : R → R}
    (T : LocalityPreservingAut 𝒜 Θ) (f : R' →o R) (Θ' : R' → R')
    (h : ∀ Q, Θ (f Q) ≤ f (Θ' Q)) : (T.comap f Θ' h).rule = T.rule := rfl

variable {V W : Type*}

/-- Milestone U1, Proposition 10(b): a locality-preserving automorphism with neighbourhood `Θ`
is, for the blocked net, one with the blocked neighbourhood. -/
def LocalityPreservingAut.block {𝒜 : LocalAlgebrasLean.Net (Set V) A} {Θ : Set V → Set V}
    (T : LocalityPreservingAut 𝒜 Θ) (σ : V → W) :
    LocalityPreservingAut (𝒜.block σ) (blockNbhdMap σ Θ) :=
  T.comap _ _ (fun _ => Set.subset_preimage_image σ _)

@[simp] theorem LocalityPreservingAut.block_rule {𝒜 : LocalAlgebrasLean.Net (Set V) A}
    {Θ : Set V → Set V} (T : LocalityPreservingAut 𝒜 Θ) (σ : V → W) :
    (T.block σ).rule = T.rule := rfl

end Comap

section Int

/-- The block translations: translating by `m` blocks is translating by `k m` sites. -/
def blockHom (k : ℕ) : Multiplicative ℤ →* Multiplicative ℤ :=
  zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd (k : ℤ))

@[simp] theorem blockHom_apply (k : ℕ) (m : Multiplicative ℤ) :
    (blockHom k m).toAdd = (k : ℤ) * m.toAdd := by
  simp [blockHom, mul_comm]

variable {A : Type*} [CStarAlgebra A] {𝒜 : LinearAQFT.Net (Set ℤ) A}
  {α : Multiplicative ℤ →* (A ≃⋆ₐ[ℂ] A)}

/-- Milestone U1, Proposition 12(e): a reversible QCA on `ℤ` with neighbourhood `N` is a
reversible QCA of the net blocked by `k` sites, with neighbourhood `N^B` and the block
translations `m ↦ α (k m)`. -/
def ReversibleQCA.block (k : ℕ) (hk : 0 < k) (T : ReversibleQCA 𝒜 α) :
    ReversibleQCA (𝒜.block (blockMap k)) (α.comp (blockHom k)) where
  rule := T.rule
  nbhd := blockNbhd k T.nbhd
  covariant γ Q := by
    have h := T.covariant (blockHom k γ) (blockMap k ⁻¹' Q)
    change (𝒜 (blockMap k ⁻¹' Q)).map (α (blockHom k γ)).toStarAlgHom =
      𝒜 (blockMap k ⁻¹' ((fun q => q - γ.toAdd) ⁻¹' Q))
    rw [h]
    change 𝒜 ((fun x => x - (blockHom k γ).toAdd) ⁻¹' (blockMap k ⁻¹' Q)) = _
    rw [blockHom_apply, preimage_blockMap_translate k hk]
  comm γ := T.comm (blockHom k γ)
  isLocal Q := by
    have h := (T.toLocalityPreservingAut.block (blockMap k)).isLocal Q
    have e : blockNbhdMap (blockMap k) (fun O => O + (T.nbhd : Set ℤ)) Q =
        Q + (blockNbhd k T.nbhd : Set ℤ) := image_preimage_blockMap_add k hk T.nbhd Q
    rw [e] at h
    exact h

@[simp] theorem ReversibleQCA.block_rule (k : ℕ) (hk : 0 < k) (T : ReversibleQCA 𝒜 α) :
    (T.block k hk).rule = T.rule := rfl

@[simp] theorem ReversibleQCA.block_nbhd (k : ℕ) (hk : 0 < k) (T : ReversibleQCA 𝒜 α) :
    (T.block k hk).nbhd = blockNbhd k T.nbhd := rfl

end Int

end QCALean.Net

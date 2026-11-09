/-
Copyright (c) 2026 QCALean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QCALean contributors
-/
import QCALean.Net.Automaton
import QCALean.Qudit.Inverse
import LocalAlgebrasLean.Qudit.Ring
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Automorphisms of unitaries, and the shift on a ring

Milestone U2 of the qudit programme (Part II). A unitary `U` of the qudit algebra defines the
star-automorphism `T_U(b) = U* b U` (Heisenberg picture, as in U1), with inverse `b ↦ U b U*`
(U2, Definition 1). On the ring `ZMod N` with a uniform alphabet, the translation by `-1`, which
moves the state of every site one step to the right, is a reversible quantum cellular automaton
with neighbourhood `{-1}`, and its inverse, the translation by `1`, one with neighbourhood `{1}`
(U2, Proposition 2).

## Main definitions and results

* `QCALean.Qudit.unitaryAut`, `unitaryAut_apply`, `unitaryAut_symm_apply`
* `QCALean.Qudit.ringTranslation_isCovariantUnder`
* `QCALean.Qudit.ringShift`, `ringShift_rule`, `ringShift_nbhd`, `ringShift_symmQudit_rule`,
  `ringShift_symmQudit_nbhd`
-/

noncomputable section

namespace QCALean.Qudit

open LocalAlgebrasLean LocalAlgebrasLean.Qudit QCALean.Net
open scoped Pointwise Matrix.Norms.L2Operator

section Unitary

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {σ : Λ → Type*} [∀ x, Fintype (σ x)]
  [∀ x, DecidableEq (σ x)]

/-- U2, Definition 1: the automorphism `b ↦ U* b U` of a unitary `U` (Heisenberg picture, as in
U1), the inverse of Mathlib's conjugation `Unitary.conjStarAlgAut`. -/
def unitaryAut (U : unitary (QuditAlgebra σ)) : QuditAlgebra σ ≃⋆ₐ[ℂ] QuditAlgebra σ :=
  (Unitary.conjStarAlgAut ℂ (QuditAlgebra σ) U).symm

/-- `T_U(b) = U* b U`. -/
theorem unitaryAut_apply (U : unitary (QuditAlgebra σ)) (b : QuditAlgebra σ) :
    unitaryAut U b = star (U : QuditAlgebra σ) * b * U := rfl

/-- `T_U⁻¹(b) = U b U*`. -/
theorem unitaryAut_symm_apply (U : unitary (QuditAlgebra σ)) (b : QuditAlgebra σ) :
    (unitaryAut U).symm b = (U : QuditAlgebra σ) * b * star (U : QuditAlgebra σ) := rfl

end Unitary

section Shift

variable (N : ℕ) [NeZero N] (α : Type*) [Fintype α] [DecidableEq α]

/-- The qudit net of a ring is covariant under its translations: the translation by `a` carries
the local algebra of `O` onto that of `O + {a}` (LocalAlgebrasLean L9, Proposition 6). -/
theorem ringTranslation_isCovariantUnder :
    LinearAQFT.Net.IsCovariantUnder (quditNet fun _ : ZMod N => α) translateHom
      (ringTranslation N α) := by
  intro a O
  change (quditNet (fun _ : ZMod N => α) O).map
      (ringTranslation N α (Multiplicative.ofAdd a.toAdd)).toStarAlgHom =
    quditNet (fun _ : ZMod N => α) (translateOrderIso a.toAdd O)
  rw [ringTranslation_map, translateOrderIso_eq]

/-- U2, Proposition 2: for a uniform alphabet, the shift of the ring `ZMod N`, the translation by
`-1`, which moves the state of every site one step to the right, as a reversible QCA with
neighbourhood `{-1}`. -/
def ringShift : ReversibleQCA (G := ZMod N) (quditNet fun _ : ZMod N => α)
    (ringTranslation N α) where
  rule := ringTranslation N α (Multiplicative.ofAdd (-1))
  nbhd := {-1}
  covariant := ringTranslation_isCovariantUnder N α
  comm a := by
    change ringTranslation N α a * ringTranslation N α (Multiplicative.ofAdd (-1)) =
      ringTranslation N α (Multiplicative.ofAdd (-1)) * ringTranslation N α a
    rw [← map_mul, ← map_mul, mul_comm]
  isLocal O := by
    rw [ringTranslation_map, Finset.coe_singleton]

/-- The rule of the shift is the translation by `-1`. -/
theorem ringShift_rule : (ringShift N α).rule = ringTranslation N α (Multiplicative.ofAdd (-1)) :=
  rfl

/-- The neighbourhood of the shift is `{-1}`. -/
theorem ringShift_nbhd : (ringShift N α).nbhd = {-1} := rfl

/-- U2, Proposition 2: the inverse of the shift is the translation by `1`. -/
theorem ringShift_symmQudit_rule :
    (ringShift N α).symmQudit.rule = ringTranslation N α (Multiplicative.ofAdd 1) := by
  rw [ReversibleQCA.symmQudit_rule, ringShift_rule]
  change (ringTranslation N α (Multiplicative.ofAdd (-1)))⁻¹ = _
  rw [← map_inv, ← ofAdd_neg, neg_neg]

/-- U2, Proposition 2: the inverse of the shift has neighbourhood `{1}`. -/
theorem ringShift_symmQudit_nbhd : (ringShift N α).symmQudit.nbhd = {1} := by
  rw [ReversibleQCA.symmQudit_nbhd, ringShift_nbhd, Finset.neg_singleton, neg_neg]

end Shift

end QCALean.Qudit

end

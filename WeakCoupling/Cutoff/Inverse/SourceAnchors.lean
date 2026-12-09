module

public import WeakCoupling.Cutoff.Inverse.CommonSourceSolutions
public import WeakCoupling.Resolvent.Auxiliary.AuxiliaryFields

/-!
# Identification of the resolvent source vectors

The compressed energy inverse applied to the ground source agrees with the corresponding
weak resolvent solution. These identities identify the cutoff and singular common-space
source solutions with their physical auxiliary vectors.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

theorem auxiliaryCompressedEnergyInverse_load (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) :
    Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall (Analysis.Forms.loadRiesz F) =
      Resolvent.Auxiliary.dualSolution n e p hn he g hg hsmall F := by
  change Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
    (Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall
      ((Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint (Analysis.Forms.loadRiesz F))) = _
  rw [←auxiliaryLoad_pullback_riesz n e p hn he F]
  rfl

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def groundSourceSolution (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighEnergySpace (-p) 1 :=
  dualSolution 1 e p (by norm_num) he g hg hsmall Λ
    (sourceLoad g (-p) 1 Λ.val)

theorem groundSourceSolution_weak (Λ : Analysis.PositiveCutoff) (w : Hamiltonian.HighEnergySpace (-p) 1) :
    (Hamiltonian.form g (-p) (some Λ)).form (w : EnergySpace (-p))
      (groundSourceSolution e p he g hg hsmall Λ : EnergySpace (-p)) -
      (e : ℂ)*⟪Energy.embedding (-p) (w : EnergySpace (-p)),
        Energy.embedding (-p) (groundSourceSolution e p he g hg hsmall Λ : EnergySpace (-p))⟫_ℂ =
      sourceLoad g (-p) 1 Λ.val w := by
  have h := dualSolution_weak 1 e p (by norm_num) he g hg hsmall Λ
    (sourceLoad g (-p) 1 Λ.val) w
  simpa only [Nat.cast_one,sub_self,zero_sub,zero_add,Complex.ofReal_neg,neg_mul,
    sub_eq_add_neg,groundSourceSolution] using! h

theorem referenceGroundSource_eq (p0 : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    referenceSourceSolution 1 e p0 p (by norm_num) he g hg hsmall Λ =
      highEnergyCoordinateChange (-p0) (-p) 1 (groundSourceSolution e p he g hg hsmall Λ) :=
  referenceSourceSolution_eq 1 e p0 p (by norm_num) he g hg hsmall Λ

theorem singularReferenceGroundSource_eq (p0 : Fock.Momentum) :
    singularReferenceSourceSolution 1 e p0 p (by norm_num) he g hg hsmall =
      highEnergyCoordinateChange (-p0) (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall) := by
  rw [singularReferenceSourceSolution_eq,auxiliaryCompressedEnergyInverse_load]
  rfl

end WeakCoupling.Cutoff.Inverse

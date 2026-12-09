module

public import WeakCoupling.Feshbach.SchurInverse
public import WeakCoupling.Feshbach.VacuumHigh
public import WeakCoupling.GroundState.EnergyResolvent

/-!
# Block Solution

Bounded energy solution maps for the three-block elimination. These definitions use only
energy embeddings and dual adjoints.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Feshbach

def vacuumEnergyInclusion (P : Fock.Momentum) : ℂ →L[ℂ] EnergySpace P :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (Interaction.vacuumEnergyLift P)

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 < eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (hzero : ∀ f : Energy.OneParticleSpace P,
      0 ≤ (inner ℂ f (operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f)).re)

def reducedSource : EnergySpace P →L[ℂ] Energy.OneParticleSpace P :=
  (energyLift P).adjoint +
    (((vacuumDenominator e eps P)⁻¹ : ℝ) : ℂ) • ((sourceLinear g P).adjoint.comp (vacuumEnergyInclusion P).adjoint) -
    (coupling g P).adjoint.comp
      ((highInverse g e eps P hg heLower he heps.le hsmall).comp (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint)

def solveOne : EnergySpace P →L[ℂ] Energy.OneParticleSpace P :=
  (inverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero).comp
    (reducedSource g e eps P hg heLower he heps hsmall)

def solveVacuum : EnergySpace P →L[ℂ] ℂ :=
  (((vacuumDenominator e eps P)⁻¹ : ℝ) : ℂ) •
    ((sourceLinear g P).comp (solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) - (vacuumEnergyInclusion P).adjoint)

def solveHigh : EnergySpace P →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  (highInverse g e eps P hg heLower he heps.le hsmall).comp
    ((Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint - (coupling g P).comp
      (solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero))

def energyInverse : EnergySpace P →L[ℂ] EnergySpace P :=
  (vacuumEnergyInclusion P).comp (solveVacuum g e eps P hg heLower he heps hsmall hd hd0 hc hzero) +
    (energyLift P).comp (solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) +
      (Hamiltonian.HighEnergySpace P 2).subtypeL.comp (solveHigh g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

end WeakCoupling.Feshbach

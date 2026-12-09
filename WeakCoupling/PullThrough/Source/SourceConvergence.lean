module

public import WeakCoupling.PullThrough.Source.CutoffIdentity
public import WeakCoupling.Cutoff.Inverse.Annihilation
public import WeakCoupling.Cutoff.Inverse.SourceAnchors

/-!
# Convergence of form-source solutions

Cutoff solutions of the singular form-source equation converge in the energy norm and
the square-root-number norm. Their annihilation fields therefore converge in L² as well.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace WeakCoupling.PullThrough.Source

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def numberVector : Fock.NumberFormSpace :=
  Energy.numberCoordinates (-p) (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs : EnergySpace (-p))

theorem cutoffEnergy_tendsto :
    Tendsto (Cutoff.Inverse.groundSourceSolution e p he g hg hs) atTop
      (𝓝 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)) := by
  let B := Cutoff.Inverse.highEnergyCoordinateChange (-p) (-(0 : Fock.Momentum)) 1
  have h := (B.continuous.tendsto (Cutoff.Inverse.singularReferenceSourceSolution 1 e 0 p (by norm_num) he g hg hs)).comp
    (Cutoff.Inverse.referenceSourceSolution_tendsto 1 e 0 p (by norm_num) he g hg hs)
  have hcut (Λ : Analysis.PositiveCutoff) :
      B (Cutoff.Inverse.referenceSourceSolution 1 e 0 p (by norm_num) he g hg hs Λ) =
        Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ := by
    rw [Cutoff.Inverse.referenceGroundSource_eq]
    simpa only [B] using Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p) (-(0 : Fock.Momentum)) 1
      (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ)
  have hsing : B (Cutoff.Inverse.singularReferenceSourceSolution 1 e 0 p (by norm_num) he g hg hs) =
      Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs := by
    rw [Cutoff.Inverse.singularReferenceGroundSource_eq]
    simpa only [B] using Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p) (-(0 : Fock.Momentum)) 1
      (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)
  simpa only [Function.comp_def,hcut,hsing] using h

theorem cutoffNumberVector_tendsto :
    Tendsto (cutoffNumberVector e p he g hg hs) atTop
      (𝓝 (numberVector e p he g hg hs)) := by
  let N : Hamiltonian.HighEnergySpace (-p) 1 →L[ℂ] Fock.NumberFormSpace :=
    (Energy.numberCoordinates (-p)).comp (Hamiltonian.HighEnergySpace (-p) 1).subtypeL
  exact (N.continuous.tendsto (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)).comp
    (cutoffEnergy_tendsto e p he g hg hs)

theorem cutoffAnnihilation_tendsto :
    Tendsto (fun Λ => Fock.annihilationField (cutoffNumberVector e p he g hg hs Λ)) atTop
      (𝓝 (Fock.annihilationField (numberVector e p he g hg hs))) :=
  (Fock.annihilationField.continuous.tendsto (numberVector e p he g hg hs)).comp
    (cutoffNumberVector_tendsto e p he g hg hs)

theorem cutoffVector_tendsto :
    Tendsto (fun Λ => Energy.embedding (-p)
      (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p))) atTop
      (𝓝 (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)) := by
  let J : Hamiltonian.HighEnergySpace (-p) 1 →L[ℂ] Fock.Space :=
    (Energy.embedding (-p)).comp (Hamiltonian.HighEnergySpace (-p) 1).subtypeL
  exact (J.continuous.tendsto (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)).comp
    (cutoffEnergy_tendsto e p he g hg hs)

end WeakCoupling.PullThrough.Source

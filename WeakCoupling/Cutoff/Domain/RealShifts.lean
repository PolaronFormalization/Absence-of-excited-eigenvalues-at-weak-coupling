module

public import WeakCoupling.Cutoff.Domain.HighFreeDomainAction
public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Resolvent
public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic
public import WeakCoupling.Analysis.Forms.CrossBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Real shifts preserve the cutoff domains

Adding a real scalar shift leaves the uncompressed and compressed cutoff operator
domains unchanged. Their shifted actions retain the explicit free-plus-field formulas.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

theorem realShift_domain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (a : ℝ) :
    (LinearPMap.shift (Hamiltonian.cutoff g P Λ) a).domain=(Energy.freeOperator P).domain :=
  (LinearPMap.shift_domain _ _).trans (domain_eq_freeDomain g P Λ)

theorem highRealShift_domain (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (a : ℝ) :
    (LinearPMap.shift (Hamiltonian.compressed g P n (some Λ)) a).domain=HighFreePhysicalDomain P n :=
  (LinearPMap.shift_domain _ _).trans (highDomain_eq_freeDomain g P n Λ)

theorem realShift_action (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (a : ℝ) (u : (Energy.freeOperator P).domain) :
    LinearPMap.shift (Hamiltonian.cutoff g P Λ) a
      ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩=
      Energy.freeOperator P u+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
        (freeDomainEnergyCoordinate P u)-(a : ℂ) • (u : Fock.Space) := by
  change Hamiltonian.cutoff g P Λ
    ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩-(a : ℂ) • (u : Fock.Space)=_
  rw [freeDomain_action]

theorem highRealShift_action (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Λ : Analysis.PositiveCutoff)
    (a : ℝ) (u : HighFreePhysicalDomain P n) :
    LinearPMap.shift (Hamiltonian.compressed g P n (some Λ)) a
      ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩=
      highFreeAction P n u+Hamiltonian.highSectorProject n
        (Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
          (highFreeDomainEnergyCoordinate P n u : EnergySpace P))-(a : ℂ) • (u : Hamiltonian.HighSectorSpace n) := by
  change Hamiltonian.compressed g P n (some Λ)
    ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩-(a : ℂ) • (u : Hamiltonian.HighSectorSpace n)=_
  rw [highFreeDomain_action]

end WeakCoupling.Cutoff.Domain

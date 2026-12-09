module

public import WeakCoupling.Cutoff.Domain.RealShifts

/-!
# The cutoff operator-domain theorem

The cutoff-domain conclusions are collected in one statement: the cutoff fiber operator
and its high-sector compressions have the free operator domains and the stated free-
plus-field actions. The result includes real shifts of the operators.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

def DomainEquality (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) : Prop :=
  (Hamiltonian.cutoff g P Λ).domain=(Energy.freeOperator P).domain ∧
  (∀ u : (Energy.freeOperator P).domain,
    Hamiltonian.cutoff g P Λ ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩=
      Energy.freeOperator P u+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
        (freeDomainEnergyCoordinate P u)) ∧
  (∀ n : ℕ, (Hamiltonian.compressed g P n (some Λ)).domain=HighFreePhysicalDomain P n ∧
    ∀ u : HighFreePhysicalDomain P n,
      Hamiltonian.compressed g P n (some Λ)
        ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩=
        highFreeAction P n u+Hamiltonian.highSectorProject n
          (Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
            (highFreeDomainEnergyCoordinate P n u : EnergySpace P))) ∧
  (∀ a : ℝ, (LinearPMap.shift (Hamiltonian.cutoff g P Λ) a).domain=(Energy.freeOperator P).domain ∧
    ∀ u : (Energy.freeOperator P).domain,
      LinearPMap.shift (Hamiltonian.cutoff g P Λ) a
        ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩=
        Energy.freeOperator P u+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
          (freeDomainEnergyCoordinate P u)-(a : ℂ) • (u : Fock.Space)) ∧
  (∀ (n : ℕ) (a : ℝ),
    (LinearPMap.shift (Hamiltonian.compressed g P n (some Λ)) a).domain=HighFreePhysicalDomain P n ∧
    ∀ u : HighFreePhysicalDomain P n,
      LinearPMap.shift (Hamiltonian.compressed g P n (some Λ)) a
        ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩=
        highFreeAction P n u+Hamiltonian.highSectorProject n
          (Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
            (highFreeDomainEnergyCoordinate P n u : EnergySpace P))-(a : ℂ) • (u : Hamiltonian.HighSectorSpace n))

theorem characterization (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) : DomainEquality g P Λ := by
  refine ⟨domain_eq_freeDomain g P Λ,freeDomain_action g P Λ,?_,?_,?_⟩
  · intro n
    exact ⟨highDomain_eq_freeDomain g P n Λ,highFreeDomain_action g P n Λ⟩
  · intro a
    exact ⟨realShift_domain g P Λ a,realShift_action g P Λ a⟩
  · intro n a
    exact ⟨highRealShift_domain g P n Λ a,highRealShift_action g P n Λ a⟩

end WeakCoupling.Cutoff.Domain

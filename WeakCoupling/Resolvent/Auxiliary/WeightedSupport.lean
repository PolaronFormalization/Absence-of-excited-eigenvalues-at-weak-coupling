module

public import WeakCoupling.Resolvent.Auxiliary.WeightedSpace

/-!
# Support of the auxiliary energy space

Auxiliary energy vectors vanish below the particle threshold. Their weighted and physical coordinates satisfy the exact multiplier relation on the remaining sectors.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Auxiliary

theorem energyCoordinates_val (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) :
    (energyCoordinates n e p he u : Fock.Space) =
      weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he) := rfl

theorem energyEmbedding_val (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) :
    (energyEmbedding n e p he u : Fock.Space) =
      fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) := rfl

theorem coordinates_below (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) (hmn : m < n) :
    weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he) m = 0 := by
  have h := (Hamiltonian.highSector_mem_iff n (energyCoordinates n e p he u)).mp
    (energyCoordinates n e p he u).property
  rw [energyCoordinates_val] at h
  have hm := congrArg (fun v : Fock.Space => v m) h
  rw [Fock.highSectorProjection_apply,ite_eq_right (Nat.not_le.mpr hmn)] at hm
  exact hm.symm

theorem physical_below (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) (hmn : m < n) :
    fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) m = 0 := by
  have h := (Hamiltonian.highSector_mem_iff n (energyEmbedding n e p he u)).mp
    (energyEmbedding n e p he u).property
  rw [energyEmbedding_val] at h
  have hm := congrArg (fun v : Fock.Space => v m) h
  rw [Fock.highSectorProjection_apply,ite_eq_right (Nat.not_le.mpr hmn)] at hm
  exact hm.symm

theorem weightedCoordinates_physical (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) :
    (fun K => (weight n e p m K : ℂ) * Energy.physicalSector m
      (fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m (weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he) m) := by
  have h := Energy.Domains.coordinates_physical (weight n e p)
    (weight_measurable n e p) (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)
    (u : AuxiliaryFullEnergy n e p he) m
  have hi := Energy.Domains.inclusion_apply (weight n e p)
    (weight_measurable n e p) (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)
    (u : AuxiliaryFullEnergy n e p he)
  change fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) = _ at hi
  rw [hi]
  exact h

theorem sqrtWeight_physical (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) (hnm : n ≤ m) :
    (fun K => (Real.sqrt (Froehlich.Fiber.freeSymbol (-p) m K + 1 - (n : ℝ) - e) : ℂ) * Energy.physicalSector m
      (fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m (weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he) m) := by
  simpa only [weight_of_ge n m e p hnm] using
    weightedCoordinates_physical n m e p he u

/-- An arbitrary multiplier on a discarded sector acts as zero. Hence the
extension value one below n has no mathematical effect on this space. -/
theorem below_multiplier_zero (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) (hmn : m < n) (b : Fock.Configuration m → ℂ) :
    (fun K => b K * Energy.physicalSector m
      (fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) m) K) =ᵐ[Fock.sectorMeasure m]
      (fun _ => (0 : ℂ)) := by
  rw [physical_below n m e p he u hmn,map_zero]
  filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure m)] with K hK
  simp only [hK,Pi.zero_apply,mul_zero]

end WeakCoupling.Resolvent.Auxiliary

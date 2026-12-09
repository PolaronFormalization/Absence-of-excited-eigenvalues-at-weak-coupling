module

public import WeakCoupling.GroundSource.Projections
public import WeakCoupling.Kernel.Construction.KernelDefinitions

/-!
# Sector projections of the cutoff ground source

At zero total momentum, the cutoff ground source is decomposed into its one-particle and
higher-sector components. All components use the same fixed reference energy.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffEnergy (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighEnergySpace 0 1 :=
  Cutoff.Inverse.highEnergyCoordinateChange 0 (-(0 : Fock.Momentum)) 1 (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ)

def cutoffOneEnergy (Λ : Analysis.PositiveCutoff) : Energy.OneParticleSpace 0 :=
  Energy.oneParticleProjection 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)

def cutoffHighEnergy (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighEnergySpace 0 2 :=
  Hamiltonian.highEnergyProject 0 2 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)

theorem cutoffEnergy_val (Λ : Analysis.PositiveCutoff) :
    (cutoffEnergy e he g hg hs Λ : EnergySpace 0) =
      (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ : EnergySpace (-(0 : Fock.Momentum))) := by
  have h := congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical 0 (-(0 : Fock.Momentum)) 1 (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ))
  change Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0) =
    Energy.embedding (-(0 : Fock.Momentum))
      (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ : EnergySpace (-(0 : Fock.Momentum))) at h
  rw [neg_zero] at h
  exact Energy.embedding_injective 0 h

theorem cutoffEnergy_physical (Λ : Analysis.PositiveCutoff) :
    Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0) =
      Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0 := by
  exact congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical 0 (-(0 : Fock.Momentum)) 1 (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ))

theorem cutoffOneEnergy_physical (Λ : Analysis.PositiveCutoff) :
    Energy.oneParticleEmbedding 0 (cutoffOneEnergy e he g hg hs Λ) =
      Fock.oneParticleExtraction (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) := by
  rw [cutoffOneEnergy,Energy.oneParticleProjection_intertwines,cutoffEnergy_physical]

theorem cutoffHighEnergy_physical (Λ : Analysis.PositiveCutoff) :
    Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) =
      Fock.highSectorProjection 2 (Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) := by
  change Energy.embedding 0 (Energy.highProjection 0 2 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)) = _
  rw [Energy.highProjection_intertwines,cutoffEnergy_physical]

theorem cutoff_one_high_decomposition (Λ : Analysis.PositiveCutoff) :
    Feshbach.energyLift 0 (cutoffOneEnergy e he g hg hs Λ) +
      (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) =
      (cutoffEnergy e he g hg hs Λ : EnergySpace 0) := by
  have h := Feshbach.energy_vacuum_one_high_decomposition 0
    (cutoffEnergy e he g hg hs Λ : EnergySpace 0)
  rw [GroundState.vacuumCoefficient_highEnergy,zero_smul,zero_add] at h
  exact h

theorem cutoffEnergy_weak (Λ : Analysis.PositiveCutoff) (w : Hamiltonian.HighEnergySpace 0 1) :
    (Hamiltonian.form g 0 (some Λ)).form (w : EnergySpace 0) (cutoffEnergy e he g hg hs Λ : EnergySpace 0) -
      (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
        Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)⟫_ℂ =
      Cutoff.Inverse.sourceLoad g 0 1 Λ.val w := by
  have hw := congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical (-(0 : Fock.Momentum)) 0 1 w)
  change Energy.embedding (-(0 : Fock.Momentum))
    (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum))) =
      Energy.embedding 0 (w : EnergySpace 0) at hw
  rw [neg_zero] at hw
  have hwv := Energy.embedding_injective 0 hw
  have h := Cutoff.Inverse.groundSourceSolution_weak e 0 he g hg hs Λ
    (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w)
  change (Hamiltonian.form g (-(0 : Fock.Momentum)) (some Λ)).form
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum)))
      (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ : EnergySpace (-(0 : Fock.Momentum))) -
    (e : ℂ)*⟪Energy.embedding (-(0 : Fock.Momentum))
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum))),
      Energy.embedding (-(0 : Fock.Momentum))
        (Cutoff.Inverse.groundSourceSolution e 0 he g hg hs Λ : EnergySpace (-(0 : Fock.Momentum)))⟫_ℂ =
    Energy.cutoffSourceLoad g (-(0 : Fock.Momentum)) Λ.val
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum))) at h
  rw [neg_zero] at h
  rw [hwv,←cutoffEnergy_val] at h
  exact h

end WeakCoupling.GroundSource

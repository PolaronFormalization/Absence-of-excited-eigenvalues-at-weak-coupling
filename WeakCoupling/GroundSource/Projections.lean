module

public import WeakCoupling.PullThrough.Source.SourceField
public import WeakCoupling.Feshbach.OneParticleColumns
public import WeakCoupling.GroundState.EnergySplit

/-!
# Energy projections of the zero-momentum source

The zero-momentum source is projected onto its one-particle and high-sector energy
spaces. The canonical coordinate change identifies the representations at negative zero
and zero.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

private theorem zeroHighEnergyChange_val (n : ℕ) (u : Hamiltonian.HighEnergySpace 0 n) :
    (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 n u : EnergySpace (-(0 : Fock.Momentum))) =
      (u : EnergySpace 0) := by
  have h := congrArg (fun v : Hamiltonian.HighSectorSpace n => (v : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical (-(0 : Fock.Momentum)) 0 n u)
  change Energy.embedding (-(0 : Fock.Momentum))
    (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 n u : EnergySpace (-(0 : Fock.Momentum))) =
      Energy.embedding 0 (u : EnergySpace 0) at h
  rw [neg_zero] at h ⊢
  exact Energy.embedding_injective 0 h

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def energy : Hamiltonian.HighEnergySpace 0 1 :=
  Cutoff.Inverse.highEnergyCoordinateChange 0 (-(0 : Fock.Momentum)) 1 (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs)

def oneEnergy : Energy.OneParticleSpace 0 :=
  Energy.oneParticleProjection 0 (energy e he g hg hs : EnergySpace 0)

def highEnergy : Hamiltonian.HighEnergySpace 0 2 :=
  Hamiltonian.highEnergyProject 0 2 (energy e he g hg hs : EnergySpace 0)

theorem energy_val :
    (energy e he g hg hs : EnergySpace 0) =
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs : EnergySpace (-(0 : Fock.Momentum))) := by
  have h := congrArg (fun v : Hamiltonian.HighSectorSpace 1 => (v : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical 0 (-(0 : Fock.Momentum)) 1
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs))
  change Energy.embedding 0 (energy e he g hg hs : EnergySpace 0) =
    Energy.embedding (-(0 : Fock.Momentum))
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs : EnergySpace (-(0 : Fock.Momentum))) at h
  rw [neg_zero] at h
  exact Energy.embedding_injective 0 h

theorem energy_physical :
    Energy.embedding 0 (energy e he g hg hs : EnergySpace 0) =
      Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs := by
  have h := congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (Cutoff.Inverse.highEnergyCoordinateChange_physical 0 (-(0 : Fock.Momentum)) 1
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs))
  exact h

theorem oneEnergy_physical :
    Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) =
      Fock.oneParticleExtraction (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs) := by
  rw [oneEnergy,Energy.oneParticleProjection_intertwines,energy_physical]

theorem highEnergy_physical :
    Energy.embedding 0 (highEnergy e he g hg hs : EnergySpace 0) =
      Fock.highSectorProjection 2 (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs) := by
  change Energy.embedding 0 (Energy.highProjection 0 2 (energy e he g hg hs : EnergySpace 0)) = _
  rw [Energy.highProjection_intertwines,energy_physical]

theorem one_high_decomposition :
    Feshbach.energyLift 0 (oneEnergy e he g hg hs) +
      (highEnergy e he g hg hs : EnergySpace 0) =
      (energy e he g hg hs : EnergySpace 0) := by
  have h := Feshbach.energy_vacuum_one_high_decomposition 0
    (energy e he g hg hs : EnergySpace 0)
  rw [GroundState.vacuumCoefficient_highEnergy,zero_smul,zero_add] at h
  exact h

theorem energy_weak (w : Hamiltonian.HighEnergySpace 0 1) :
    (Hamiltonian.form g 0 none).form (w : EnergySpace 0) (energy e he g hg hs : EnergySpace 0) -
      (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
        Energy.embedding 0 (energy e he g hg hs : EnergySpace 0)⟫_ℂ =
      Symmetry.highFiberSourceLoad g 0 1 w := by
  have h := Resolvent.Auxiliary.groundSourceEnergy_weak e 0 he g hg hs
    (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w)
  change (Hamiltonian.form g (-(0 : Fock.Momentum)) none).form
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum)))
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs : EnergySpace (-(0 : Fock.Momentum))) -
    (e : ℂ)*⟪Energy.embedding (-(0 : Fock.Momentum))
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum))),
      Energy.embedding (-(0 : Fock.Momentum))
        (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs : EnergySpace (-(0 : Fock.Momentum)))⟫_ℂ =
    Energy.sourceLoad g (-(0 : Fock.Momentum))
      (Cutoff.Inverse.highEnergyCoordinateChange (-(0 : Fock.Momentum)) 0 1 w : EnergySpace (-(0 : Fock.Momentum))) at h
  rw [zeroHighEnergyChange_val,←energy_val,neg_zero] at h
  exact h

end WeakCoupling.GroundSource

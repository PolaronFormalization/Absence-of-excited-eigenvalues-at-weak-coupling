module

public import WeakCoupling.GroundSource.Equations
public import WeakCoupling.Fock.Coupling.NumberPairing

/-!
# Number-domain representatives of the cutoff source

The cutoff source and its high-sector component have representatives in the square-root-
number domain. Splitting their annihilation fields gives an equality in L².
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffHighNumber (Λ : Analysis.PositiveCutoff) : Fock.NumberFormSpace :=
  Energy.numberCoordinates 0 (GroundSource.cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)

theorem cutoffSourceNumber_physical (Λ : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) =
      Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0 :=
  Energy.numberCoordinates_intertwines (-(0 : Fock.Momentum)) _

theorem cutoffHighNumber_physical (Λ : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (cutoffHighNumber e he g hg hs Λ) =
      Energy.embedding 0 (GroundSource.cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) :=
  Energy.numberCoordinates_intertwines 0 _

theorem cutoffHighNumber_high (Λ : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (cutoffHighNumber e he g hg hs Λ) ∈ Hamiltonian.HighSectorSpace 2 := by
  rw [cutoffHighNumber_physical]
  exact (Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ)).property

theorem cutoffSourceNumber_decomposition (Λ : Analysis.PositiveCutoff) :
    PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ =
      Fock.numberOneParticleLift (Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ)) +
        cutoffHighNumber e he g hg hs Λ := by
  apply Fock.numberFormEmbedding_injective
  rw [map_add,Fock.numberFormEmbedding_oneParticleLift,cutoffHighNumber_physical,
    cutoffSourceNumber_physical]
  have h := congrArg (Energy.embedding 0) (GroundSource.cutoff_one_high_decomposition e he g hg hs Λ)
  rw [map_add,Feshbach.energyLift_physical,GroundSource.cutoffEnergy_physical] at h
  exact h.symm

theorem cutoffSource_annihilation_split (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, Fock.annihilationField (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) k =
      Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) k • Fock.vacuum +
        Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k := by
  have h := congrArg Fock.annihilationField (cutoffSourceNumber_decomposition e he g hg hs Λ)
  rw [map_add] at h
  filter_upwards [Lp.coeFn_add
    (Fock.annihilationField (Fock.numberOneParticleLift (Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ))))
    (Fock.annihilationField (cutoffHighNumber e he g hg hs Λ)),
    Fock.coreAnnihilationField_oneParticle (Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ))]
    with k hadd hone
  rw [h,hadd]
  simp only [Pi.add_apply]
  rw [hone]

theorem cutoffHigh_annihilation_high (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k ∈ Hamiltonian.HighSectorSpace 1 :=
  PullThrough.Operator.annihilationField_mem_high_of_number_high 1 (cutoffHighNumber e he g hg hs Λ)
    (cutoffHighNumber_high e he g hg hs Λ)

end WeakCoupling.GroundSource.Identity

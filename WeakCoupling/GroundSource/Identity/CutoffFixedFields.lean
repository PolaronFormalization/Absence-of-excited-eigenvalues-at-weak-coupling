module

public import WeakCoupling.GroundSource.Identity.CutoffNumber
public import WeakCoupling.PullThrough.Source.XField

/-!
# Fixed-source cutoff field identities

Two pull-through vector identities are obtained with fixed source and zero external
momentum. Their common almost-everywhere set supports the subsequent variable one-
particle tests.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffHighVector (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighSectorSpace 2 :=
  Cutoff.Inverse.resolvent 2 e (-(0 : Fock.Momentum)) he Λ g hg hs
    (Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ))

def cutoffXHighNumber (Λ : Analysis.PositiveCutoff) : Fock.NumberFormSpace :=
  PullThrough.Source.cutoffXNumber e he g hg hs Λ 0
    (Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ))

theorem cutoffXHighVector_physical (Λ : Analysis.PositiveCutoff) :
    (cutoffHighVector e he g hg hs Λ : Fock.Space) =
      Cutoff.Inverse.x e he Λ g hg hs 0
        (Energy.embedding 0 (GroundSource.cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)) :=
  (Cutoff.Inverse.extendedResolvent_on_high 2 e (-(0 : Fock.Momentum)) he Λ g hg hs
    (Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ))).symm

theorem cutoffXHighNumber_physical (Λ : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (cutoffXHighNumber e he g hg hs Λ) =
      (cutoffHighVector e he g hg hs Λ : Fock.Space) :=
  PullThrough.Operator.cutoffNumberVector_physical 2 e (-(0 : Fock.Momentum)) (by norm_num) he g hg hs
    (Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ)) Λ

theorem cutoff_source_vector_field (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, Fock.annihilationField (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) k =
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.z e k he Λ g hg hs
        (Fock.vacuum-Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) := by
  simpa only [zero_add,Kernel.Construction.cutoffThresholdSourceVector] using PullThrough.Source.cutoff_pull_through e 0 he g hg hs Λ

theorem cutoff_high_vector_field (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k =
      Cutoff.Inverse.y e k he Λ g hg hs
        (Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k -
          (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • (cutoffHighVector e he g hg hs Λ : Fock.Space)) := by
  have hR := cutoffHighNumber_high e he g hg hs Λ
  have h := PullThrough.Source.cutoffX_pull_through e he g hg hs Λ 0 (cutoffHighNumber e he g hg hs Λ) hR
  have hi : (⟨Fock.numberFormEmbedding (cutoffHighNumber e he g hg hs Λ),hR⟩ : Hamiltonian.HighSectorSpace 2) =
      Hamiltonian.highEnergyEmbedding 0 2 (GroundSource.cutoffHighEnergy e he g hg hs Λ) :=
    Subtype.ext (cutoffHighNumber_physical e he g hg hs Λ)
  rw [hi,cutoffHighNumber_physical,←cutoffXHighVector_physical] at h
  simpa only [cutoffXHighNumber,sub_zero] using h

theorem cutoff_adjoint_field (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume,
      Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ) k =
        ⟪Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property),
          Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k⟫_ℂ :=
  Fock.Coupling.highToOne_numberField_ae (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
    (cutoffXHighNumber e he g hg hs Λ) (cutoffHighVector e he g hg hs Λ)
    (cutoffXHighNumber_physical e he g hg hs Λ)

theorem cutoff_fixed_field_set (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume,
      Fock.annihilationField (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) k =
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.z e k he Λ g hg hs
          (Fock.vacuum-Kernel.Construction.cutoffThresholdSourceVector e he g hg hs Λ 0) ∧
      Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k =
        Cutoff.Inverse.y e k he Λ g hg hs
          (Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k -
            (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • (cutoffHighVector e he g hg hs Λ : Fock.Space)) ∧
      Fock.annihilationField (PullThrough.Source.cutoffNumberVector e 0 he g hg hs Λ) k =
        Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) k • Fock.vacuum +
          Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k ∧
      Fock.annihilationField (cutoffHighNumber e he g hg hs Λ) k ∈ Hamiltonian.HighSectorSpace 1 ∧
      Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ) k =
        ⟪Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property),
          Fock.annihilationField (cutoffXHighNumber e he g hg hs Λ) k⟫_ℂ := by
  filter_upwards [cutoff_source_vector_field e he g hg hs Λ,
    cutoff_high_vector_field e he g hg hs Λ,cutoffSource_annihilation_split e he g hg hs Λ,
    cutoffHigh_annihilation_high e he g hg hs Λ,cutoff_adjoint_field e he g hg hs Λ]
    with k hsource hhigh hsplit hsector hadjoint
  exact ⟨hsource,hhigh,hsplit,hsector,hadjoint⟩

end WeakCoupling.GroundSource.Identity

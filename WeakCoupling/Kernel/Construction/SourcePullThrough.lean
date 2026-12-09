module

public import WeakCoupling.Kernel.Construction.ScalarCreation
public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.PullThrough.Source.CutoffSource
public import WeakCoupling.PullThrough.Source.XField

/-!
# Pull-through for the creation source

The cutoff source vector agrees with the auxiliary source expression. The pull-through formula then computes the annihilation field of the resolvent applied to a two-particle creation vector.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Λ : Analysis.PositiveCutoff)

theorem cutoffThresholdSourceVector_eq_Y (q : Fock.Momentum) :
    Cutoff.Inverse.y e q he Λ g hg hs
      (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)) =
        cutoffThresholdSourceVector e he g hg hs Λ q := by
  calc
    _ = (Cutoff.Inverse.resolvent 1 e q he Λ g hg hs (PullThrough.Source.cutoffOneParticleSource g Λ) :
        Fock.Space) :=
      Cutoff.Inverse.extendedResolvent_on_high 1 e q he Λ g hg hs (PullThrough.Source.cutoffOneParticleSource g Λ)
    _ = _ := (congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
      (PullThrough.Source.cutoffEnergy_physical e q he g hg hs Λ)).symm

theorem cutoffOneToHighSolution_field (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    ∀ᵐ k ∂volume,
      Fock.annihilationField (PullThrough.Source.cutoffXNumber e he g hg hs Λ P
        (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f)) k =
      f k • cutoffThresholdSourceVector e he g hg hs Λ (k-P) +
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.y e (k-P) he Λ g hg hs
          (Fock.oneParticleInclusion f - Cutoff.Inverse.x e he Λ g hg hs P
            (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) f : Fock.Space)) := by
  let v := Interaction.cutoffFormFactorL2 g Λ.val Λ.property
  let z := oneToHighNumberMap v f
  have hz : Fock.numberFormEmbedding z ∈ Hamiltonian.HighSectorSpace 2 := oneToHighNumberMap_high v f
  have hi : (⟨Fock.numberFormEmbedding z,hz⟩ : Hamiltonian.HighSectorSpace 2) = Fock.Coupling.oneToHigh v f :=
    Subtype.ext (oneToHighNumberMap_physical v f)
  have hpt := PullThrough.Source.cutoffX_pull_through e he g hg hs Λ P z hz
  rw [hi] at hpt
  filter_upwards [hpt,annihilationField_oneToHighMap v f,Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property]
    with k hk ha hv
  change Fock.annihilationField z k = _ at ha
  change v k = (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) at hv
  rw [ha,oneToHighNumberMap_physical,hv] at hk
  have hrow : f k • Fock.oneParticleInclusion v + (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Fock.oneParticleInclusion f -
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.x e he Λ g hg hs P (Fock.Coupling.oneToHigh v f : Fock.Space) =
    f k • Fock.oneParticleInclusion v + (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
      (Fock.oneParticleInclusion f-Cutoff.Inverse.x e he Λ g hg hs P (Fock.Coupling.oneToHigh v f : Fock.Space)) := by
    rw [smul_sub,add_sub_assoc]
  rw [hrow,map_add,map_smul,map_smul,cutoffThresholdSourceVector_eq_Y] at hk
  simpa only [v,z] using hk

end WeakCoupling.Kernel.Construction

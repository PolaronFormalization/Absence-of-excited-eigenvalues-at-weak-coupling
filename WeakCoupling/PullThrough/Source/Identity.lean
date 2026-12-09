module

public import WeakCoupling.PullThrough.Source.SourceField
public import WeakCoupling.PullThrough.Source.ProjectionConvention
public import WeakCoupling.PullThrough.Operator.Identity

/-!
# Pull-through for the singular form source

The singular one-particle form-source solution satisfies a pull-through identity. Both
sides are obtained from cutoff approximations at the same fixed reference energy.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Source

def Identity (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  ∀ p : Fock.Momentum,
    Fock.numberFormEmbedding (numberVector e p he g hg hs) = Resolvent.Auxiliary.groundSourceVector e p he g hg hs ∧
    (∀ (K : Set Fock.Momentum) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
      (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R),
      LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (numberVector e p he g hg hs)) =
      (Hamiltonian.HighSectorSpace 0).subtypeL.compLp
        (PullThrough.Operator.localSingularInverseField 0 e p (by norm_num) he g hg hs K hK hKb
          (localField K (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
            (fun k => (Froehlich.Signed.formFactor g k : ℂ))
            (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR)))) ∧
    (∀ᵐ k ∂volume, Fock.annihilationField (numberVector e p he g hg hs) k =
      (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e (p+k) he g hg hs
        (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e p he g hg hs)) ∧
    (∀ Λ : Analysis.PositiveCutoff,
      Fock.numberFormEmbedding (cutoffNumberVector e p he g hg hs Λ) =
        Energy.embedding (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p)) ∧
      ∀ᵐ k ∂volume, Fock.annihilationField (cutoffNumberVector e p he g hg hs Λ) k =
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) • Cutoff.Inverse.z e (p+k) he Λ g hg hs
          (Fock.vacuum-Energy.embedding (-p)
            (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p))))

def HighSectorIdentity (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) : Prop :=
  (∀ (P : Fock.Momentum) (z : Fock.NumberFormSpace) (hz : Fock.numberFormEmbedding z ∈ Hamiltonian.HighSectorSpace 2),
    Fock.numberFormEmbedding (xNumber e he g hg hs P ⟨Fock.numberFormEmbedding z,hz⟩) =
      Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z) ∧
    (∀ᵐ k ∂volume, Fock.annihilationField (xNumber e he g hg hs P ⟨Fock.numberFormEmbedding z,hz⟩) k =
      Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField z k-(Froehlich.Signed.formFactor g k : ℂ) •
        Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z))) ∧
    (∀ Λ : Analysis.PositiveCutoff,
      Fock.numberFormEmbedding (cutoffXNumber e he g hg hs Λ P ⟨Fock.numberFormEmbedding z,hz⟩) =
        Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z) ∧
      ∀ᵐ k ∂volume, Fock.annihilationField (cutoffXNumber e he g hg hs Λ P ⟨Fock.numberFormEmbedding z,hz⟩) k =
        Cutoff.Inverse.y e (k-P) he Λ g hg hs (Fock.annihilationField z k-(Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
          Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z)))) ∧
  (∀ (P : Fock.Momentum) (z : Fock.NumberFormSpace), Fock.numberFormEmbedding z ∈ Hamiltonian.HighSectorSpace 1 →
    Fock.numberFormEmbedding (projectedXNumber e he g hg hs P z) =
      Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z) ∧
    (∀ᵐ k ∂volume, Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField (Fock.numberFormHighProjection 2 z) k) =
      Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField z k)) ∧
    (∀ᵐ k ∂volume, Fock.annihilationField (projectedXNumber e he g hg hs P z) k =
      Resolvent.Auxiliary.y e (k-P) he g hg hs (Fock.annihilationField z k-(Froehlich.Signed.formFactor g k : ℂ) •
        Resolvent.Auxiliary.x e he g hg hs P (Fock.numberFormEmbedding z))) ∧
    (∀ Λ : Analysis.PositiveCutoff,
      Fock.numberFormEmbedding (projectedCutoffXNumber e he g hg hs Λ P z) =
        Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z) ∧
      ∀ᵐ k ∂volume, Fock.annihilationField (projectedCutoffXNumber e he g hg hs Λ P z) k =
        Cutoff.Inverse.y e (k-P) he Λ g hg hs (Fock.annihilationField z k-(Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
          Cutoff.Inverse.x e he Λ g hg hs P (Fock.numberFormEmbedding z))))

theorem pull_through_uniform (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) :
    Identity e he g hg hs ∧ HighSectorIdentity e he g hg hs := by
  constructor
  · intro p
    refine ⟨numberVector_physical e p he g hg hs,?_,
      pullthrough_global e p he g hg hs,?_⟩
    · intro K hK hKb R hKR
      exact pullthrough_local e p he g hg hs K hK hKb R hKR
    · intro Λ
      exact ⟨Energy.numberCoordinates_intertwines (-p) _,cutoff_pull_through e p he g hg hs Λ⟩
  · constructor
    · intro P z hz
      refine ⟨xNumber_physical e he g hg hs P ⟨Fock.numberFormEmbedding z,hz⟩,
        x_pull_through e he g hg hs P z hz,?_⟩
      intro Λ
      exact ⟨cutoffXNumber_physical e he g hg hs Λ P ⟨Fock.numberFormEmbedding z,hz⟩,
        cutoffX_pull_through e he g hg hs Λ P z hz⟩
    · intro P z _hz
      refine ⟨projectedXNumber_physical e he g hg hs P z,
        auxiliaryY_annihilation_projection e he g hg hs P z,
        projectedX_pull_through e he g hg hs P z,?_⟩
      intro Λ
      exact ⟨projectedCutoffXNumber_physical e he g hg hs Λ P z,
        projectedCutoffX_pull_through e he g hg hs Λ P z⟩

theorem pull_through : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2,
      Identity (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs ∧
      HighSectorIdentity (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨s,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,hsmall,_⟩ := hGround g hgSmall
  exact ⟨he,hg,hsmall,pull_through_uniform _ he g hg hsmall⟩

end WeakCoupling.PullThrough.Source

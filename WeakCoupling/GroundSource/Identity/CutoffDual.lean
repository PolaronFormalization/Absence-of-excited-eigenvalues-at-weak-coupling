module

public import WeakCoupling.GroundSource.Identity.CutoffLambdaCancellation
public import WeakCoupling.Kernel.Construction.FormThreshold
public import Mathlib.Tactic.LinearCombination

/-!
# The cutoff identity in the energy dual

At finite cutoff the right-side source is an Hilbert-space vector. Its pairing
represents the coefficient involving the cutoff interaction and the scalar source
correction.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffRightVector (Λ : Analysis.PositiveCutoff) : Fock.OneParticleSpace :=
  Interaction.cutoffFormFactorL2 g Λ.val Λ.property -
    Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) +
      Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ)

theorem cutoffRightVector_ae (Λ : Analysis.PositiveCutoff) :
    cutoffRightVector e he g hg hs Λ =ᵐ[volume]
      (fun k => (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)) := by
  filter_upwards [Lp.coeFn_add
    (Interaction.cutoffFormFactorL2 g Λ.val Λ.property-Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ))
    (Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ)),
    Lp.coeFn_sub (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
      (Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ)),
    Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property,cutoff_lambda_cancellation e he g hg hs Λ]
    with k hadd hsub hv hlambda
  change ((Interaction.cutoffFormFactorL2 g Λ.val Λ.property-
    Energy.oneParticleEmbedding 0 (GroundSource.cutoffOneEnergy e he g hg hs Λ) +
    Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ)) k) = _
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hv]
  linear_combination hlambda

private theorem cutoff_coupling_pair (Λ : Analysis.PositiveCutoff)
    (w : Energy.OneParticleSpace 0) (r : Hamiltonian.HighEnergySpace 0 2) :
    ⟪w,(Cutoff.Inverse.coupling g 0 Λ).adjoint r⟫_ℂ =
      ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding 0 w) : Fock.Space),
        Energy.embedding 0 (r : EnergySpace 0)⟫_ℂ := by
  have h := (Cutoff.Inverse.coupling g 0 Λ).adjoint_inner_right w r
  rw [Kernel.Construction.cutoffTwoSectorCoupling_physicalLoad,(Hamiltonian.highEnergyEmbedding 0 2).adjoint_inner_left] at h
  exact h

private theorem cutoff_source_pair (Λ : Analysis.PositiveCutoff) (w : Energy.OneParticleSpace 0) :
    Energy.oneParticleCutoffSourceLoad g 0 Λ.val w =
      ⟪Energy.oneParticleEmbedding 0 w,Interaction.cutoffFormFactorL2 g Λ.val Λ.property⟫_ℂ := by
  rw [←GroundSource.cutoffSource_one g 0 Λ w,Interaction.cutoffFiberSourceLoad_eq_inner,
    Feshbach.energyLift_physical,Fock.oneParticleExtraction_inclusion]

theorem cutoff_adjoint_inverse_pair (Λ : Analysis.PositiveCutoff) (w : Energy.OneParticleSpace 0) :
    ⟪Energy.oneParticleEmbedding 0 w,
      Fock.Coupling.highToOne (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (cutoffHighVector e he g hg hs Λ)⟫_ℂ =
      -⟪w,(Cutoff.Inverse.coupling g 0 Λ).adjoint (GroundSource.cutoffHighEnergy e he g hg hs Λ)⟫_ℂ -
        ⟪w,Cutoff.Inverse.schurCorrection e 0 he g hg hs Λ (GroundSource.cutoffOneEnergy e he g hg hs Λ)⟫_ℂ := by
  have hx := (cutoffXHighVector_physical e he g hg hs Λ).trans
    (GroundSource.cutoff_high_inverse_physical e he g hg hs Λ)
  have h0 := cutoff_coupling_pair g Λ w (GroundSource.cutoffHighEnergy e he g hg hs Λ)
  have h1 := cutoff_coupling_pair g Λ w (GroundSource.cutoffResponseEnergy e he g hg hs Λ)
  rw [←Fock.Coupling.highToOne_pairing (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding 0 w)
    (cutoffHighVector e he g hg hs Λ)]
  change ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding 0 w) : Fock.Space),
    (cutoffHighVector e he g hg hs Λ : Fock.Space)⟫_ℂ = _
  rw [hx,inner_sub_right,inner_neg_right]
  calc
    _ = -⟪w,(Cutoff.Inverse.coupling g 0 Λ).adjoint (GroundSource.cutoffHighEnergy e he g hg hs Λ)⟫_ℂ -
        ⟪w,(Cutoff.Inverse.coupling g 0 Λ).adjoint (GroundSource.cutoffResponseEnergy e he g hg hs Λ)⟫_ℂ :=
      (congrArg₂ (fun a b : ℂ => -a-b) h0 h1).symm
    _ = _ := rfl

def cutoffLeftEnergy (Λ : Analysis.PositiveCutoff) : Energy.OneParticleSpace 0 :=
  (1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)-Cutoff.Inverse.schurCorrection e 0 he g hg hs Λ)
    (GroundSource.cutoffOneEnergy e he g hg hs Λ)

def cutoffRightLoad (Λ : Analysis.PositiveCutoff) : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) :=
  (innerSLFlip ℂ (cutoffRightVector e he g hg hs Λ)).comp (Energy.oneParticleEmbedding 0)

theorem cutoff_dual_pairing (Λ : Analysis.PositiveCutoff) (w : Energy.OneParticleSpace 0) :
    ⟪w,cutoffLeftEnergy e he g hg hs Λ⟫_ℂ = cutoffRightLoad e he g hg hs Λ w := by
  have hone := GroundSource.cutoff_one_equation e he g hg hs Λ w
  rw [cutoff_source_pair g Λ w] at hone
  have hadj := cutoff_adjoint_inverse_pair e he g hg hs Λ w
  change ⟪w,cutoffLeftEnergy e he g hg hs Λ⟫_ℂ =
    ⟪Energy.oneParticleEmbedding 0 w,cutoffRightVector e he g hg hs Λ⟫_ℂ
  simp only [cutoffLeftEnergy,sub_apply,one_apply_eq_self,smul_apply,
    inner_sub_right,inner_smul_right,Kernel.Construction.onePhononMassOperator_pairing]
  rw [cutoffRightVector,inner_add_right,inner_sub_right,hadj]
  push_cast
  linear_combination hone

theorem cutoff_dual_identity (Λ : Analysis.PositiveCutoff) :
    innerSLFlip ℂ (cutoffLeftEnergy e he g hg hs Λ) = cutoffRightLoad e he g hg hs Λ := by
  apply ContinuousLinearMap.ext
  intro w
  exact cutoff_dual_pairing e he g hg hs Λ w

theorem cutoff_rhs_integral (Λ : Analysis.PositiveCutoff) (w : Energy.OneParticleSpace 0) :
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)) volume ∧
    cutoffRightLoad e he g hg hs Λ w =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) := by
  have h := L2.integrable_inner (𝕜 := ℂ) (Energy.oneParticleEmbedding 0 w) (cutoffRightVector e he g hg hs Λ)
  have hp : (fun k => ⟪Energy.oneParticleEmbedding 0 w k,cutoffRightVector e he g hg hs Λ k⟫_ℂ) =ᵐ[volume]
      (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)) := by
    filter_upwards [cutoffRightVector_ae e he g hg hs Λ] with k hk
    rw [hk,RCLike.inner_apply']
    ring
  refine ⟨h.congr hp,?_⟩
  change ⟪Energy.oneParticleEmbedding 0 w,cutoffRightVector e he g hg hs Λ⟫_ℂ = _
  rw [L2.inner_def]
  exact integral_congr_ae hp

end WeakCoupling.GroundSource.Identity

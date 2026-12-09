module

public import WeakCoupling.GroundSource.Identity.CutoffDual
public import WeakCoupling.GroundSource.Identity.WeightedRightSource

/-!
# Identifying the cutoff dual load

The finite-cutoff Hilbert-space calculation and the weighted-dual construction define
the same functional. Its pairing formula is valid for all one-particle energy-space
tests.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem right_load_integral (w : Energy.OneParticleSpace 0) :
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))) volume ∧
    rightLoad e he g hg hs w =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ)) := by
  have hi := Energy.weightedSource_pairing_integrable (Energy.oneParticleWeight 0)
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0)
    (rightCoefficient e he g hg hs) (right_quotient_memLp e he g hg hs) w
  have hp : (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*rightCoefficient e he g hg hs k)
      =ᵐ[volume] (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.formFactor g k : ℂ)*(1-(GroundSource.lambda e he g hg hs k : ℂ))) :=
    Filter.Eventually.of_forall (fun k => by unfold rightCoefficient; ring)
  have heq := Energy.weightedSourceLoad_integral (Energy.oneParticleWeight 0)
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0)
    (rightCoefficient e he g hg hs) (right_quotient_memLp e he g hg hs) w
  exact ⟨hi.congr hp,heq.trans (integral_congr_ae hp)⟩

theorem cutoff_weighted_right_load_integral (Λ : Analysis.PositiveCutoff) (w : Energy.OneParticleSpace 0) :
    Integrable (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)) volume ∧
    cutoffWeightedRightLoad e he g hg hs Λ w =
      ∫ k, (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) := by
  have hi := Energy.weightedSource_pairing_integrable (Energy.oneParticleWeight 0)
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0)
    (cutoffRightCoefficient e he g hg hs Λ) (cutoff_right_quotient_memLp e he g hg hs Λ) w
  have hp : (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k))*cutoffRightCoefficient e he g hg hs Λ k)
      =ᵐ[volume] (fun k => (starRingEnd ℂ (Energy.oneParticleEmbedding 0 w k)) *
        (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)*(1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)) :=
    Filter.Eventually.of_forall (fun k => by unfold cutoffRightCoefficient; ring)
  have heq := Energy.weightedSourceLoad_integral (Energy.oneParticleWeight 0)
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0)
    (cutoffRightCoefficient e he g hg hs Λ) (cutoff_right_quotient_memLp e he g hg hs Λ) w
  exact ⟨hi.congr hp,heq.trans (integral_congr_ae hp)⟩

theorem cutoff_right_load_eq_weighted (Λ : Analysis.PositiveCutoff) :
    cutoffRightLoad e he g hg hs Λ = cutoffWeightedRightLoad e he g hg hs Λ := by
  apply ContinuousLinearMap.ext
  intro w
  exact (cutoff_rhs_integral e he g hg hs Λ w).2.trans
    (cutoff_weighted_right_load_integral e he g hg hs Λ w).2.symm

theorem cutoff_weighted_dual_identity (Λ : Analysis.PositiveCutoff) :
    innerSLFlip ℂ (cutoffLeftEnergy e he g hg hs Λ) = cutoffWeightedRightLoad e he g hg hs Λ :=
  (cutoff_dual_identity e he g hg hs Λ).trans (cutoff_right_load_eq_weighted e he g hg hs Λ)

end WeakCoupling.GroundSource.Identity

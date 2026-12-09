module

public import WeakCoupling.Kernel.Construction.FormCorrectionKinetic
public import WeakCoupling.Kernel.Construction.BoundsDiagonalContinuity

/-!
# The kinetic and self-energy diagonal

The sum of the kinetic term and the diagonal self-energy correction is absolutely integrable against one-particle energy-domain inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction
 theorem thresholdFullDiagonal_integrable_and_combine (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    Integrable (fun k : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
      ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding P h k) volume ∧
    (∫ k : Fock.Momentum, ((‖k-P‖^2-e : ℝ) : ℂ)*(starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
      Energy.oneParticleEmbedding P h k) -
    (∫ k : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
      (-(Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs : ℂ))*Energy.oneParticleEmbedding P h k) =
    ∫ k : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
      ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding P h k := by
  have hfree := (oneParticle_threshold_free_integral e P f h).1
  have hdiag := singularThresholdDiagonal_shift_integrable e he g hg hs P
    (Energy.oneParticleEmbedding P f) (Energy.oneParticleEmbedding P h)
  have hpoint : (fun k : Fock.Momentum =>
      ((‖k-P‖^2-e : ℝ) : ℂ)*(starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*Energy.oneParticleEmbedding P h k -
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*(-(Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs : ℂ))*
        Energy.oneParticleEmbedding P h k) =ᵐ[volume]
      (fun k => (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
        ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding P h k) :=
    Filter.Eventually.of_forall (fun k => by push_cast; ring)
  refine ⟨(hfree.sub hdiag).congr hpoint,?_⟩
  exact (integral_sub hfree hdiag).symm.trans (integral_congr_ae hpoint)

theorem translatedThresholdFullDiagonal_integrable (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (f h : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) volume := by
  simpa only [sub_zero] using (thresholdFullDiagonal_integrable_and_combine e he g hg hs 0 f h).1

end WeakCoupling.Kernel.Construction

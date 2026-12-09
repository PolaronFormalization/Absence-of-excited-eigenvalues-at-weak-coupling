module

public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.Energy.Translation

/-!
# Translating the diagonal term

The physical energy-translation map and translation invariance of volume give the exact change-of-variables identity for the kinetic and self-energy integral.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem energyInverseTranslation_physical_ae (P : Fock.Momentum) (f : Energy.OneParticleSpace 0) :
    (fun q => Energy.oneParticleEmbedding P ((Energy.translation P).symm f) (q+P)) =ᵐ[volume]
      (fun q => Energy.oneParticleEmbedding 0 f q) := by
  have h := Energy.momentumTranslation_ae P (Energy.oneParticleEmbedding P ((Energy.translation P).symm f))
  rw [←Energy.translation_intertwines,LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h] with q hq
  exact hq.symm

theorem thresholdScalar_translation_integral (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (f h : Energy.OneParticleSpace 0) :
    (∫ k : Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P ((Energy.translation P).symm f) k)*
        ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*
          Energy.oneParticleEmbedding P ((Energy.translation P).symm h) k) =
    ∫ q : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q := by
  let G := fun k : Fock.Momentum =>
    (starRingEnd ℂ) (Energy.oneParticleEmbedding P ((Energy.translation P).symm f) k)*
      ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*
        Energy.oneParticleEmbedding P ((Energy.translation P).symm h) k
  calc
    _ = ∫ q : Fock.Momentum, G (q+P) := (integral_add_right_eq_self G P).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [energyInverseTranslation_physical_ae P f,
        energyInverseTranslation_physical_ae P h] with q hf hh
      simp only [G,add_sub_cancel_right]
      rw [hf,hh]

end WeakCoupling.Kernel.Construction

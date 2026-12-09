module

public import WeakCoupling.Kernel.Construction.FormTranslated
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# The threshold kernel representation

A single small-coupling constant makes the threshold form equal to the kinetic and self-energy integral plus the absolutely convergent scalar kernel integral. The representation holds for all momenta in the prescribed ball and all vectors in the one-particle form domain.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

def KernelFormula (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) : Prop :=
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f h : Energy.OneParticleSpace 0),
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) volume ∧
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2) (volume.prod volume) ∧
    translatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      (∫ q : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) +
      ∫ x : Fock.Momentum × Fock.Momentum,
        (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
          thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
            Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume

theorem kernel_formula_uniform (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    KernelFormula e he g hg hs hquarter heLower hquadratic := by
  intro P hP f h
  exact translatedThresholdForm_kernel_formula e he g hg hs hquarter heLower hquadratic P hP f h

theorem kernel_formula : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
    ∃ hquarter : |g| ≤ 1/4,
    ∃ heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
    ∃ hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8,
      KernelFormula (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hquarter heLower hquadratic := by
  obtain ⟨s,hs,hSmall⟩ := ground_reference_smallness
  refine ⟨s,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,haux,hquarter,heLower,hquadratic⟩ := hSmall g hgSmall
  exact ⟨he,hg,haux,hquarter,heLower,hquadratic,
    kernel_formula_uniform _ he g hg haux hquarter heLower hquadratic⟩

end WeakCoupling.Kernel.Construction

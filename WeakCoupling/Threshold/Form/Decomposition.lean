module

public import WeakCoupling.Threshold.Form.DiagonalExpansion
public import WeakCoupling.Threshold.Operator.Bounds
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# Decomposition

Decomposition of the translated threshold form into bounded one-particle operators and
singular source pairings.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

def DiagonalDecomposition (CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) : Prop :=
  ‖radialMap‖ ≤ 1 ∧
  (∀ f : Energy.OneParticleSpace 0, radialMap f =ᵐ[volume]
    (fun q => (‖q‖ : ℂ)*Energy.oneParticleEmbedding 0 f q)) ∧
  (∀ (P : Fock.Momentum) (f : Energy.OneParticleSpace 0),
    Integrable (fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)*Energy.oneParticleEmbedding 0 f q) volume ∧
    Energy.translatedLinearSource g P f = ∫ q : Fock.Momentum,(Froehlich.Signed.formFactor g (q+P) : ℂ)*Energy.oneParticleEmbedding 0 f q) ∧
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f : Energy.OneParticleSpace 0),
    Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic P hP f f =
      ⟪radialMap f,Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap f)⟫_ℂ+
      ((Kernel.Regularity.constant e he g hg hs P*‖Energy.translatedLinearSource g P f‖^2 : ℝ) : ℂ)+
      ((2*((starRingEnd ℂ) (Energy.translatedLinearSource g P f)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap f⟫_ℂ).re : ℝ) : ℂ)) ∧
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f : Energy.OneParticleSpace 0),
    (Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic P hP f f).re =
      (⟪radialMap f,Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap f)⟫_ℂ).re+
      Kernel.Regularity.constant e he g hg hs P*‖Energy.translatedLinearSource g P f‖^2+
      2*((starRingEnd ℂ) (Energy.translatedLinearSource g P f)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap f⟫_ℂ).re) ∧
  ∀ (P : Fock.Momentum) (hP : P ≠ 0) (f : Energy.OneParticleSpace 0),
    Energy.translatedLinearSource g P f = ⟪translatedHilbertSource g P hP,radialMap f⟫_ℂ

theorem diagonal_decomposition_fixed_energy (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    DiagonalDecomposition CD e he g hg hs hCD hquad hquarter heLower hquadratic := by
  refine ⟨radialMap_norm_le,radialMap_ae,?_,?_,?_,?_⟩
  · intro P f
    exact ⟨Energy.translatedLinearSource_integrable g P f,Energy.translatedLinearSource_integral g P f⟩
  · intro P hP f
    exact diagonal_decomposition e he g hg hs CD hCD hquad hquarter heLower hquadratic P hP f
  · intro P hP f
    exact real_diagonal_decomposition e he g hg hs CD hCD hquad hquarter heLower hquadratic P hP f
  · exact translatedLinearSource_eq_hilbert_radial g

theorem diagonal_decomposition_uniform : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      ∃ hquarter : |g| ≤ 1/4,
      ∃ heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
      ∃ hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8,
      Threshold.Operator.Estimates C CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad ∧
      DiagonalDecomposition CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad hquarter heLower hquadratic := by
  obtain ⟨C,CD,sO,hC,hCD,hsO,hO⟩ := Threshold.Operator.bounds
  obtain ⟨sT,hsT,hT⟩ := Kernel.Construction.ground_reference_smallness
  let s := min sO sT
  refine ⟨C,CD,s,hC,hCD,lt_min hsO hsT,?_⟩
  intro g hgs
  have hgO : |g| < sO := hgs.trans_le (min_le_left _ _)
  have hgT : |g| < sT := hgs.trans_le (min_le_right _ _)
  obtain ⟨he,hg,haux,hCD0,hquad,hOP⟩ := hO g hgO
  obtain ⟨_he,_hg,_haux,hquarter,heLower,hquadratic⟩ := hT g hgT
  exact ⟨he,hg,haux,hCD0,hquad,hquarter,heLower,hquadratic,hOP,
    diagonal_decomposition_fixed_energy _ he g hg haux CD hCD0 hquad hquarter heLower hquadratic⟩

end WeakCoupling.Threshold.Form

module

public import WeakCoupling.Threshold.Form.PolarizedExpansion
public import WeakCoupling.Threshold.Form.Continuity
public import WeakCoupling.Threshold.Form.Decomposition

/-!
# Polarization

Polarization and continuity of the threshold form decomposition.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

def MixedDecomposition (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) : Prop :=
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f h : Energy.OneParticleSpace 0),
    Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      ⟪radialMap f,Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap h)⟫_ℂ+
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P f)*Energy.translatedLinearSource g P h+
      (starRingEnd ℂ) (Energy.translatedLinearSource g P f)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap h⟫_ℂ+
      ⟪radialMap f,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*Energy.translatedLinearSource g P h) ∧
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      ⟪radialMap fh.1,
        Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap fh.2)⟫_ℂ) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P fh.1)*
        Energy.translatedLinearSource g P fh.2) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (starRingEnd ℂ) (Energy.translatedLinearSource g P fh.1)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap fh.2⟫_ℂ) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      ⟪radialMap fh.1,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*
        Energy.translatedLinearSource g P fh.2)

theorem mixed_decomposition_fixed_energy (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    MixedDecomposition e he g hg hs CD hCD hquad hquarter heLower hquadratic := by
  constructor
  · intro P hP f h
    exact polarized_decomposition e he g hg hs CD hCD hquad hquarter heLower hquadratic P hP f h
  · intro P hP
    exact polarized_terms_continuous e he g hg hs CD hCD hquad P hP

theorem mixed_decomposition : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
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
      MixedDecomposition (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs CD hCD hquad hquarter heLower hquadratic := by
  obtain ⟨C,CD,s,hC,hCD,hs,h⟩ := diagonal_decomposition_uniform
  refine ⟨C,CD,s,hC,hCD,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hquarter,heLower,hquadratic,hOP,_⟩ := h g hgs
  exact ⟨he,hg,haux,hCD0,hquad,hquarter,heLower,hquadratic,hOP,
    mixed_decomposition_fixed_energy _ he g hg haux CD hCD0 hquad hquarter heLower hquadratic⟩

end WeakCoupling.Threshold.Form

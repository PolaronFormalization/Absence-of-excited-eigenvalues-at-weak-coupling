module

public import WeakCoupling.Threshold.Form.Decomposition
public import WeakCoupling.Analysis.Positivity.TwoVectors

/-!
# Application

Apply the proved two-vector criterion to the translated form at nonzero momentum.
Uniform positivity of the threshold form on the closed momentum ball at sufficiently
small coupling.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Positivity

/-- Apply the proved two-vector criterion to the translated form at nonzero momentum. -/
theorem form_nonnegative_of_criterion
    (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (hP0 : P ≠ 0)
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2) :
    let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
    let b := Threshold.Operator.sourceVector e he g hg hs P hP
    let t := Threshold.Form.translatedHilbertSource g P hP0
    1+⟪b,R t⟫_ℂ ≠ 0 →
    0 ≤ ‖1+⟪b,R t⟫_ℂ‖^2+(⟪t,R t⟫_ℂ).re*
      (Kernel.Regularity.constant e he g hg hs P-(⟪b,R b⟫_ℂ).re) →
    ∀ f : Energy.OneParticleSpace 0,
      0 ≤ (Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic P hP f f).re := by
  dsimp only
  intro hne hcriterion f
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
  let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
  let b := Threshold.Operator.sourceVector e he g hg hs P hP
  let t := Threshold.Form.translatedHilbertSource g P hP0
  have hB : B.adjoint = B := Threshold.Operator.hilbertOperator_isSelfAdjoint e he g hg hs CD hCD hquad P hP
  have hp (u : Fock.OneParticleSpace) : (1/2 : ℝ)*‖u‖^2 ≤ (⟪u,B u⟫_ℂ).re := by
    simpa only [div_eq_mul_inv,one_mul,mul_comm] using
      Threshold.Operator.hilbertOperator_quadratic_lower e he g hg hs CD hCD hquad P hP hN u
  have hR : R = Analysis.Forms.coerciveEnergyInverse B hB (by norm_num : (0 : ℝ) < 1/2) hp :=
    Analysis.Forms.coerciveEnergyInverse_unique B R hB (by norm_num) hp
      (Threshold.Operator.hilbertInverse_spec e he g hg hs CD hCD hquad P hP hN).1
  have hpos := Analysis.Positivity.twoVector_positivity B hB (1/2) (by norm_num) hp b t
    (Kernel.Regularity.constant e he g hg hs P)
  dsimp only at hpos
  rw [←hR] at hpos
  have hout := hpos hne hcriterion (Threshold.Form.radialMap f)
  rw [Analysis.Positivity.twoVectorForm_diagonal] at hout
  rw [Threshold.Form.real_diagonal_decomposition e he g hg hs CD hCD hquad hquarter heLower hquadratic P hP,
    Threshold.Form.translatedLinearSource_eq_hilbert_radial g P hP0]
  exact hout

end WeakCoupling.Threshold.Positivity

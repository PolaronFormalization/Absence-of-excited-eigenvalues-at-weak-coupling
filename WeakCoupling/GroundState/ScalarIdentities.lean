module

public import WeakCoupling.GroundState.Scalar

/-!
# Scalar Identities

Source evaluation and elementary scalar consequences for the vacuum Schur function.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem sourceSolution_sourceValue (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    Symmetry.highFiberSourceLoad g P 1 (sourceSolution g P lam hg lam.property) =
      (vacuumSelfEnergy g P hg lam : ℂ) := by
  rw [Analysis.Forms.loadRiesz_spec, sourceSolution_eq_sourceInverse]
  have hr := Analysis.Forms.sourceInverse_real (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam
    (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))
  have he := inner_conj_symm (𝕜 := ℂ) (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))
    (sourceInverse g P hg lam (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1)))
  apply Complex.ext
  · simpa only [Complex.conj_re,Complex.ofReal_re,vacuumSelfEnergy,Analysis.Forms.sourceScalar,sourceInverse] using congrArg Complex.re he
  · have hi := congrArg Complex.im he.symm
    simp only [Complex.conj_im] at hi
    change (⟪Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1),
      sourceInverse g P hg lam (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))⟫_ℂ).im = 0 at hr
    rw [hr] at hi
    simp only [Complex.ofReal_im]
    linarith

theorem schurFunction_upperEndpoint (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (hP : ‖P‖^2 < Interaction.Sectors.nonvacuumThreshold g) :
    schurFunction g P hg ⟨‖P‖^2,hP⟩ ≤ 0 := by
  have h := vacuumSelfEnergy_nonnegative g P hg ⟨‖P‖^2,hP⟩
  dsimp [schurFunction]
  linarith

theorem schurFunction_strictAnti (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4) :
    StrictAnti (schurFunction g P hg) := by
  intro a b hab
  have h := schurFunction_decrease g P hg a b hab
  have hab' : (a : ℝ) < (b : ℝ) := hab
  linarith

theorem schurFunction_root_unique (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (a b : Set.Iio (Interaction.Sectors.nonvacuumThreshold g))
    (ha : schurFunction g P hg a = 0) (hb : schurFunction g P hg b = 0) : a = b :=
  (schurFunction_strictAnti g P hg).injective (ha.trans hb.symm)

end WeakCoupling.GroundState

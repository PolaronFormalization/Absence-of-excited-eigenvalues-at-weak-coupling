module

public import WeakCoupling.GroundState.EnergySplit
public import WeakCoupling.GroundState.ScalarIdentities

/-!
# Block

The scalar/nonvacuum bounded blocks and their exact scalar Schur complement. The maps
act on the usual product norm used by Schur elimination.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

def vacuumBlock (P : Fock.Momentum) (lam : ℝ) : ℂ →L[ℂ] ℂ :=
  ((‖P‖^2-lam : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

def sourceInclusion (g : ℝ) (P : Fock.Momentum) : ℂ →L[ℂ] Hamiltonian.HighEnergySpace P 1 :=
  ContinuousLinearMap.toSpanSingleton ℂ (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))

def sourcePairing (g : ℝ) (P : Fock.Momentum) : Hamiltonian.HighEnergySpace P 1 →L[ℂ] ℂ :=
  innerSL ℂ (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))

def blockOperator (g : ℝ) (P : Fock.Momentum) (lam : ℝ) :
    (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ] (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  MathPhys.Block.operator (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
    (nonvacuumOperator g P lam)

theorem sourceInverse_quadratic (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    ⟪Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1),
      sourceInverse g P hg lam (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))⟫_ℂ =
      (vacuumSelfEnergy g P hg lam : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im,sourceInverse] using
      Analysis.Forms.sourceInverse_real (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
        (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam
        (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1))

theorem block_schurComplement (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (c : ℂ) :
    MathPhys.Block.schurComplement (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
      (sourceInverse g P hg lam) c = (schurFunction g P hg lam : ℂ)*c := by
  rw [MathPhys.Block.schurComplement_apply]
  simp only [vacuumBlock,sourceInclusion,sourcePairing,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.toSpanSingleton_apply,map_smul,
    innerSL_apply_apply,smul_eq_mul]
  rw [sourceInverse_quadratic]
  simp only [schurFunction,Complex.ofReal_sub,Complex.ofReal_pow]
  ring

theorem sourceInverse_left_apply (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (u : Hamiltonian.HighEnergySpace P 1) :
    sourceInverse g P hg lam (nonvacuumOperator g P lam u) = u := by
  exact congrArg (fun T : Hamiltonian.HighEnergySpace P 1 →L[ℂ] Hamiltonian.HighEnergySpace P 1 => T u)
    (Analysis.Forms.sourceInverse_left (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
      (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam)

theorem sourceInverse_right_apply (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (u : Hamiltonian.HighEnergySpace P 1) :
    nonvacuumOperator g P lam (sourceInverse g P hg lam u) = u := by
  exact congrArg (fun T : Hamiltonian.HighEnergySpace P 1 →L[ℂ] Hamiltonian.HighEnergySpace P 1 => T u)
    (Analysis.Forms.sourceInverse_right (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
      (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam)

end WeakCoupling.GroundState

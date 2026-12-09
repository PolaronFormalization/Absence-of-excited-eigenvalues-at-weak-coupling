module

public import WeakCoupling.GroundState.Inverse

/-!
# Scalar

The vacuum Schur scalar on the entire coercive interval. The fixed Riesz source and the
nonvacuum operator specialize the resolvent directly.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

def sourceCoercivity (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4) :
    Analysis.Forms.SourceCoercivity (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1)
      (Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) where
  lower lam := (nonvacuumCoercivity g P lam hg lam.property).lower
  positive lam := (nonvacuumCoercivity g P lam hg lam.property).positive
  bound lam := (nonvacuumCoercivity g P lam hg lam.property).bound

def sourceInverse (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : Hamiltonian.HighEnergySpace P 1 →L[ℂ] Hamiltonian.HighEnergySpace P 1 :=
  Analysis.Forms.sourceInverse (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam

theorem sourceSolution_eq_sourceInverse (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    sourceSolution g P lam hg lam.property =
      sourceInverse g P hg lam (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1)) := rfl

/-- The real self-energy; reality of the complex quadratic pairing is proved below. -/
def vacuumSelfEnergy (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : ℝ :=
  Analysis.Forms.sourceScalar (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg)
    (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1)) lam

def schurFunction (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : ℝ :=
  ‖P‖^2 - (lam : ℝ) - vacuumSelfEnergy g P hg lam

theorem vacuumSelfEnergy_nonnegative (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : 0 ≤ vacuumSelfEnergy g P hg lam :=
  Analysis.Forms.sourceInverse_nonnegative (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) lam _

theorem vacuumSelfEnergy_continuous (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4) :
    Continuous (vacuumSelfEnergy g P hg) :=
  Analysis.Forms.sourceScalar_continuous (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) _

theorem vacuumSelfEnergy_monotone (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4) :
    Monotone (vacuumSelfEnergy g P hg) :=
  Analysis.Forms.sourceInverse_monotone (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) _
    (nonvacuumBaseOperator_isSelfAdjoint g P) (sourceCoercivity g P hg) _

theorem schurFunction_continuous (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4) :
    Continuous (schurFunction g P hg) :=
  (continuous_const.sub continuous_subtype_val).sub (vacuumSelfEnergy_continuous g P hg)

theorem schurFunction_decrease (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (a b : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hab : a < b) :
    schurFunction g P hg b ≤ schurFunction g P hg a - ((b : ℝ)-(a : ℝ)) := by
  have hm := vacuumSelfEnergy_monotone g P hg hab.le
  dsimp [schurFunction]
  linarith

end WeakCoupling.GroundState

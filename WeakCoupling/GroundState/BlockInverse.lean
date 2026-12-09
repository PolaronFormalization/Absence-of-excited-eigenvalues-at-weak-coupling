module

public import WeakCoupling.GroundState.Block

/-!
# Block Inverse

Schur elimination gives a two-sided bounded inverse for every nonzero vacuum Schur
scalar.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.GroundState

def scalarInverse (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : ℂ →L[ℂ] ℂ :=
  (schurFunction g P hg lam : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ

def blockInverse (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    (ℂ × Hamiltonian.HighEnergySpace P 1) →L[ℂ] (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  MathPhys.Block.inverse (sourcePairing g P) (sourceInclusion g P) (sourceInverse g P hg lam)
    (scalarInverse g P hg lam)

theorem scalarInverse_left (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) (c : ℂ) :
    scalarInverse g P hg lam
      (MathPhys.Block.schurComplement (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
        (sourceInverse g P hg lam) c) = c := by
  rw [block_schurComplement]
  simp only [scalarInverse,smul_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hF),one_mul]

theorem scalarInverse_right (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) (c : ℂ) :
    MathPhys.Block.schurComplement (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
      (sourceInverse g P hg lam) (scalarInverse g P hg lam c) = c := by
  rw [block_schurComplement]
  simp only [scalarInverse,smul_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hF),one_mul]

theorem blockInverse_left (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    (blockInverse g P hg lam).comp (blockOperator g P lam) =
      ContinuousLinearMap.id ℂ (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  MathPhys.Block.inverse_comp (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
    (nonvacuumOperator g P lam) (sourceInverse g P hg lam)
    (scalarInverse g P hg lam)
    (sourceInverse_left_apply g P hg lam) (scalarInverse_left g P hg lam hF)

theorem blockInverse_right (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hF : schurFunction g P hg lam ≠ 0) :
    (blockOperator g P lam).comp (blockInverse g P hg lam) =
      ContinuousLinearMap.id ℂ (ℂ × Hamiltonian.HighEnergySpace P 1) :=
  MathPhys.Block.comp_inverse (vacuumBlock P lam) (sourcePairing g P) (sourceInclusion g P)
    (nonvacuumOperator g P lam) (sourceInverse g P hg lam)
    (scalarInverse g P hg lam)
    (sourceInverse_right_apply g P hg lam) (scalarInverse_right g P hg lam hF)

end WeakCoupling.GroundState

module

public import WeakCoupling.GroundState.EnergyResolvent

/-!
# Operator Symmetry

Self-adjointness of the full energy representative, and two-sided inversion from an
explicitly constructed right inverse.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem vacuumEnergyOperator_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) (lam : ℝ) :
    (GroundState.vacuumEnergyOperator g P lam).adjoint = GroundState.vacuumEnergyOperator g P lam := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro w u
  rw [← inner_conj_symm,GroundState.vacuumEnergyOperator_spec,(Hamiltonian.form g P none).hermitian u w]
  simpa only [Complex.star_def,map_sub,map_mul,Complex.conj_conj,Complex.conj_ofReal,
    inner_conj_symm] using (GroundState.vacuumEnergyOperator_spec g P lam w u).symm

theorem vacuumEnergyOperator_left_of_right (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (R : EnergySpace P →L[ℂ] EnergySpace P)
    (hTR : GroundState.vacuumEnergyOperator g P lam * R = 1) :
    R * GroundState.vacuumEnergyOperator g P lam = 1 := by
  let T := GroundState.vacuumEnergyOperator g P lam
  have hstar : R.adjoint * T = 1 := by
    have h := congrArg ContinuousLinearMap.adjoint hTR
    simpa only [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_one,vacuumEnergyOperator_isSelfAdjoint] using h
  have hR : R.adjoint = R := by
    calc
      R.adjoint = R.adjoint * (T * R) := by rw [hTR,mul_one]
      _ = (R.adjoint * T) * R := (mul_assoc _ _ _).symm
      _ = R := by rw [hstar,one_mul]
  simpa only [hR] using hstar

end WeakCoupling.Feshbach

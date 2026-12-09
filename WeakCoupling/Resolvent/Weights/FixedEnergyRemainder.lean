module

public import WeakCoupling.Resolvent.Weights.FixedEnergyCoordinates
public import WeakCoupling.Resolvent.Weights.PhysicalDerivative
public import WeakCoupling.Resolvent.Weights.WeightedScalarRemainder

/-!
# Operator remainders in fixed energy coordinates

The normalized multiplier symbols satisfy quadratic coordinate Taylor bounds uniformly over sectors. These pointwise bounds imply quadratic operator-norm remainders.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Weights

def auxiliaryFixedEnergyJetChartCoordinates (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0)
    (is : List (Fin 3)) (p : Fin 3 → ℝ) : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  auxiliaryFixedEnergyJetCoordinates is n e p0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he

theorem auxiliaryFixedEnergyJetChartCoordinates_ae (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (p : Fin 3 → ℝ) (f : Hamiltonian.HighSectorSpace n) :
    (fun K => ((Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJetChart is n e p m K : ℝ) : ℂ) •
      Energy.physicalSector m ((f : Fock.Space) m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((auxiliaryFixedEnergyJetChartCoordinates n e p0 he is p f : Fock.Space) m) :=
  auxiliaryFixedEnergyJetCoordinates_ae is n m e p0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he f

theorem auxiliaryFixedEnergyJetChartCoordinates_coordinate_remainder
    (is : List (Fin 3)) (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0)
    (p : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (ht : |t-p i| ≤ 1) :
    ‖auxiliaryFixedEnergyJetChartCoordinates n e p0 he is (Function.update p i t)-
      auxiliaryFixedEnergyJetChartCoordinates n e p0 he is p-
      (t-p i) • auxiliaryFixedEnergyJetChartCoordinates n e p0 he (i::is) p‖ ≤
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)*
        (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm)/2)*‖t-p i‖^2 := by
  let C := (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)*
    (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm)/2)*‖t-p i‖^2
  have hE : 0 ≤ euclideanChartInverseNorm := norm_nonneg _
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (div_nonneg (mul_nonneg
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (is.length+2)) (by positivity)) (by norm_num))
      (sq_nonneg _)
  let a : List (Fin 3) → (Fin 3 → ℝ) → ∀ m, Fock.Configuration m → ℝ :=
    fun js q m K => Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJetChart js n e q m K
  apply operator_norm_le_of_ae_multiplier_coordinates
    (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ _
    (fun m K => ((a is (Function.update p i t) m K-a is p m K-(t-p i)*a (i::is) p m K : ℝ) : ℂ)) C hC
  · intro m K
    have heq : a is (Function.update p i t) m K-a is p m K-(t-p i)*a (i::is) p m K =
        Resolvent.Auxiliary.weight n e p0 m K *
          (auxiliaryInverseWeightJetChart is n e (Function.update p i t) m K-
           auxiliaryInverseWeightJetChart is n e p m K-
           (t-p i)*auxiliaryInverseWeightJetChart (i::is) n e p m K) := by
      dsimp only [a]
      ring
    rw [heq,Complex.norm_real,Real.norm_eq_abs]
    simpa only [C,Real.norm_eq_abs] using
      auxiliaryInverseWeightJetChart_fixed_weight_remainder is n m e he p0 p K i t ht
  · intro f m
    exact highOperatorRemainder_ae n _ _ _ (t-p i) _ _ _
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryFixedEnergyJetChartCoordinates_ae is n m e p0 he (Function.update p i t) f)
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryFixedEnergyJetChartCoordinates_ae is n m e p0 he p f)
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryFixedEnergyJetChartCoordinates_ae (i::is) n m e p0 he p f) f m

end WeakCoupling.Resolvent.Weights

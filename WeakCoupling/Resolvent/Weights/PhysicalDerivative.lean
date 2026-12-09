module

public import WeakCoupling.Resolvent.Weights.PhysicalJets
public import WeakCoupling.Resolvent.Weights.ScalarRemainder
public import WeakCoupling.Analysis.Calculus.Inverse

/-!
# Differentiating physical weight operators

A sectorwise quadratic Taylor remainder gives an operator-norm derivative of the physical inverse-weight multiplier. The derivative is the next explicit weight symbol.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Weights

open scoped WeakCoupling.Analysis.BoundedEndReal

local instance physicalDerivativeHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)

local instance physicalDerivativeEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance physicalDerivativeEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace

local instance physicalDerivativeEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul

local instance physicalDerivativeEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem highOperatorRemainder_ae (n : ℕ)
    (A B D : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) (c : ℝ)
    (a b d : ∀ m, Fock.Configuration m → ℝ)
    (hA : ∀ (f : Hamiltonian.HighSectorSpace n) (m : ℕ), (fun K => (a m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m] Energy.physicalSector m ((A f : Fock.Space) m))
    (hB : ∀ (f : Hamiltonian.HighSectorSpace n) (m : ℕ), (fun K => (b m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m] Energy.physicalSector m ((B f : Fock.Space) m))
    (hD : ∀ (f : Hamiltonian.HighSectorSpace n) (m : ℕ), (fun K => (d m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m] Energy.physicalSector m ((D f : Fock.Space) m))
    (f : Hamiltonian.HighSectorSpace n) (m : ℕ) :
    (fun K => ((a m K-b m K-c*d m K : ℝ) : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m] Energy.physicalSector m (((A-B-c • D) f : Fock.Space) m) := by
  let u := Energy.physicalSector m ((A f : Fock.Space) m)
  let v := Energy.physicalSector m ((B f : Fock.Space) m)
  let w := Energy.physicalSector m ((D f : Fock.Space) m)
  have hlin : Energy.physicalSector m (((A-B-c • D) f : Fock.Space) m) = u-v-c • w := by
    change Energy.physicalSector m (((A f : Fock.Space) m)-((B f : Fock.Space) m)-
      c • ((D f : Fock.Space) m)) = _
    rw [map_sub,map_sub,LinearMapClass.map_smul_of_tower]
  rw [hlin]
  filter_upwards [hA f m,hB f m,hD f m,Lp.coeFn_sub (u-v) (c • w),
    Lp.coeFn_sub u v,Lp.coeFn_smul c w] with K hAK hBK hDK hsub hsub' hsmul
  rw [hsub]
  change _ = (u-v) K-(c • w) K
  rw [hsub',hsmul]
  change _ = u K-v K-c • w K
  rw [← hAK,← hBK,← hDK]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.real_smul,smul_eq_mul]
  ring

theorem auxiliaryPhysicalWeightJetChart_coordinate_remainder
    (is : List (Fin 3)) (n : ℕ) (e : ℝ) (he : e ≤ 0)
    (p : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    ‖auxiliaryPhysicalWeightJetChart n e he is (Function.update p i t) -
      auxiliaryPhysicalWeightJetChart n e he is p -
      (t-p i) • auxiliaryPhysicalWeightJetChart n e he (i::is) p‖ ≤
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)/2)*‖t-p i‖^2 := by
  let C := (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)/2)*‖t-p i‖^2
  have hC : 0 ≤ C := mul_nonneg (div_nonneg
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (is.length+2)) (by norm_num)) (sq_nonneg _)
  apply operator_norm_le_of_ae_multiplier_coordinates
    (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ _
    (fun m K => ((auxiliaryInverseWeightJetChart is n e (Function.update p i t) m K-
      auxiliaryInverseWeightJetChart is n e p m K-
      (t-p i)*auxiliaryInverseWeightJetChart (i::is) n e p m K : ℝ) : ℂ)) C hC
  · intro m K
    have h := auxiliaryInverseWeightJetChart_coordinate_remainder is n m e he p K i t
    simpa only [Complex.norm_real,Real.norm_eq_abs,C,div_mul_eq_mul_div] using h
  · intro f m
    exact highOperatorRemainder_ae n _ _ _ (t-p i) _ _ _
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryPhysicalWeightJetChart_ae is n m e he (Function.update p i t) f)
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryPhysicalWeightJetChart_ae is n m e he p f)
      (fun (f : Hamiltonian.HighSectorSpace n) m => auxiliaryPhysicalWeightJetChart_ae (i::is) n m e he p f) f m

theorem auxiliaryPhysicalWeightJetChart_hasDerivAt_update
    (is : List (Fin 3)) (n : ℕ) (e : ℝ) (he : e ≤ 0) (p : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => auxiliaryPhysicalWeightJetChart n e he is (Function.update p i t))
      (auxiliaryPhysicalWeightJetChart n e he (i::is) p) (p i) := by
  apply Analysis.Calculus.hasDerivAt_of_uniform_quadratic_remainder _ _ _
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)/2)
  intro t
  simpa only [Function.update_eq_self] using!
    auxiliaryPhysicalWeightJetChart_coordinate_remainder is n e he p i t

end WeakCoupling.Resolvent.Weights

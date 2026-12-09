module

public import WeakCoupling.Resolvent.Weights.AuxiliarySymbols

/-!
# Comparing weights at different momenta

The free-energy weights at two momenta differ by at most a factor controlled by their distance. The resulting global comparison has a uniform local bound near any reference momentum.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

theorem scalarWeightRoot_euclidean_triangle {d : ℕ} (b : ℝ) (hb : 1 ≤ b)
    (x0 x : EuclideanSpace ℝ (Fin d)) :
    Analysis.WeightCalculus.scalarWeightRoot b (fun i => x0 i) ≤ Analysis.WeightCalculus.scalarWeightRoot b (fun i => x i)+‖x0-x‖ := by
  let w0 := Analysis.WeightCalculus.scalarWeightRoot b (fun i => x0 i)
  let w := Analysis.WeightCalculus.scalarWeightRoot b (fun i => x i)
  have hw0 : 0 < w0 := Analysis.WeightCalculus.scalarWeightRoot_pos b hb _
  have hw : 0 < w := Analysis.WeightCalculus.scalarWeightRoot_pos b hb _
  have h0 : w0^2 = ‖x0‖^2+b := by
    rw [Analysis.WeightCalculus.scalarWeightRoot_sq b hb,Analysis.WeightCalculus.scalarWeightSquare_euclidean]
  have h : w^2 = ‖x‖^2+b := by
    rw [Analysis.WeightCalculus.scalarWeightRoot_sq b hb,Analysis.WeightCalculus.scalarWeightSquare_euclidean]
  have hx : ‖x‖ ≤ w := by nlinarith [norm_nonneg x]
  have htri : ‖x0‖ ≤ ‖x‖+‖x0-x‖ := norm_le_norm_add_norm_sub' x0 x
  have hsq := (sq_le_sq₀ (norm_nonneg x0) (add_nonneg (norm_nonneg x) (norm_nonneg (x0-x)))).mpr htri
  have hp := mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg (x0-x))
  change w0 ≤ w+‖x0-x‖
  apply (sq_le_sq₀ hw0.le (add_nonneg hw.le (norm_nonneg (x0-x)))).mp
  nlinarith

theorem scalarWeightRoot_euclidean_global_comparison {d : ℕ} (b : ℝ) (hb : 1 ≤ b)
    (x0 x : EuclideanSpace ℝ (Fin d)) :
    Analysis.WeightCalculus.scalarWeightRoot b (fun i => x0 i) ≤ (1+‖x0-x‖)*Analysis.WeightCalculus.scalarWeightRoot b (fun i => x i) := by
  have ht := scalarWeightRoot_euclidean_triangle b hb x0 x
  have hw := Analysis.WeightCalculus.scalarWeightRoot_ge_one b hb (fun i => x i)
  have hp := mul_nonneg (sub_nonneg.mpr hw) (norm_nonneg (x0-x))
  nlinarith

theorem auxiliaryWeight_global_comparison (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p0 p : Fock.Momentum) (K : Fock.Configuration m) :
    Resolvent.Auxiliary.weight n e p0 m K ≤ (1+‖p0-p‖)*Resolvent.Auxiliary.weight n e p m K := by
  by_cases hnm : n ≤ m
  · rw [auxiliaryWeight_eq_scalar_root n m e p0 hnm,auxiliaryWeight_eq_scalar_root n m e p hnm]
    have h := scalarWeightRoot_euclidean_global_comparison ((m : ℝ)+1-(n : ℝ)-e)
      (auxiliaryScalarParameter_ge_one n m e he hnm) (Fock.sectorMomentum m K+p0) (Fock.sectorMomentum m K+p)
    simpa only [add_sub_add_left_eq_sub] using h
  · simp only [Resolvent.Auxiliary.weight,ite_eq_right hnm,mul_one]
    linarith [norm_nonneg (p0-p)]

theorem auxiliaryWeight_ratio_bound (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p0 p : Fock.Momentum) (K : Fock.Configuration m) :
    Resolvent.Auxiliary.weight n e p0 m K / Resolvent.Auxiliary.weight n e p m K ≤ 1+‖p0-p‖ := by
  exact (div_le_iff₀ (zero_lt_one.trans_le (Resolvent.Auxiliary.weight_ge_one n m e p he K))).mpr
    (auxiliaryWeight_global_comparison n m e he p0 p K)

theorem auxiliaryWeight_local_comparison (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p0 p : Fock.Momentum) (hdist : ‖p0-p‖ ≤ 1) (K : Fock.Configuration m) :
    Resolvent.Auxiliary.weight n e p0 m K ≤ 2*Resolvent.Auxiliary.weight n e p m K := by
  have h := auxiliaryWeight_global_comparison n m e he p0 p K
  have hp := mul_nonneg (sub_nonneg.mpr hdist)
    (zero_le_one.trans (Resolvent.Auxiliary.weight_ge_one n m e p he K))
  nlinarith

theorem auxiliaryInverseWeightJet_fixed_weight_bound (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (he : e ≤ 0) (p0 p : Fock.Momentum) (K : Fock.Configuration m) :
    |Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K| ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(1+‖p0-p‖) := by
  have hW := zero_le_one.trans (Resolvent.Auxiliary.weight_ge_one n m e p0 he K)
  rw [abs_mul,abs_of_nonneg hW]
  calc
    _ ≤ Resolvent.Auxiliary.weight n e p0 m K *
        (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(Resolvent.Auxiliary.weight n e p m K)⁻¹) :=
      mul_le_mul_of_nonneg_left (auxiliaryInverseWeightJet_relative_bound is n m e p he K) hW
    _ = Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*
        (Resolvent.Auxiliary.weight n e p0 m K / Resolvent.Auxiliary.weight n e p m K) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (auxiliaryWeight_ratio_bound n m e he p0 p K)
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)

theorem auxiliaryInverseWeightJet_fixed_weight_local_bound (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (he : e ≤ 0) (p0 p : Fock.Momentum) (hdist : ‖p0-p‖ ≤ 1) (K : Fock.Configuration m) :
    |Resolvent.Auxiliary.weight n e p0 m K * auxiliaryInverseWeightJet is n e p m K| ≤
      2*Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := by
  have h := auxiliaryInverseWeightJet_fixed_weight_bound is n m e he p0 p K
  have hp := mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length) (sub_nonneg.mpr hdist)
  nlinarith

end WeakCoupling.Resolvent.Weights

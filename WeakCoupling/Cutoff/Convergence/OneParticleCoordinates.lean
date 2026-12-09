module

public import WeakCoupling.Cutoff.Inverse.Coupling

/-!
# Comparing one-particle energy coordinates

The one-particle energy spaces at different total momenta have bounded coordinate
changes that preserve the physical vector. These changes are inverse to one another and
satisfy explicit norm estimates.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Convergence

def oneParticleChange (P Q : Fock.Momentum) :
    Energy.OneParticleSpace Q →L[ℂ] Energy.OneParticleSpace P :=
  (Energy.oneParticleProjection P).comp ((Energy.coordinateChange P Q).comp (Feshbach.energyLift Q))

theorem oneParticleChange_physical (P Q : Fock.Momentum) (f : Energy.OneParticleSpace Q) :
    Energy.oneParticleEmbedding P (oneParticleChange P Q f) = Energy.oneParticleEmbedding Q f := by
  change Energy.oneParticleEmbedding P
    (Energy.oneParticleProjection P (Energy.coordinateChange P Q (Feshbach.energyLift Q f))) = _
  rw [Energy.oneParticleProjection_intertwines,Energy.coordinateChange_intertwines,
    Feshbach.energyLift_physical,Fock.oneParticleExtraction_inclusion]

theorem oneParticleChange_cancel (P Q : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    oneParticleChange P Q (oneParticleChange Q P f)=f := by
  apply Energy.oneParticleEmbedding_injective P
  rw [oneParticleChange_physical,oneParticleChange_physical]

theorem oneParticleChange_norm_le (P Q : Fock.Momentum) :
    ‖oneParticleChange P Q‖ ≤ Real.sqrt 2*Energy.momentumChangeConstant P Q := by
  have hC : 0 ≤ Energy.momentumChangeConstant P Q := Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hC)
  intro f
  change ‖Energy.oneParticleProjection P (Energy.coordinateChange P Q (Feshbach.energyLift Q f))‖ ≤ _
  calc
    _ ≤ ‖Energy.coordinateChange P Q (Feshbach.energyLift Q f)‖ := Energy.oneParticleProjection_norm_le P _
    _ ≤ ‖Energy.coordinateChange P Q‖*‖Feshbach.energyLift Q f‖ := (Energy.coordinateChange P Q).le_opNorm _
    _ ≤ Energy.momentumChangeConstant P Q*(Real.sqrt 2*‖f‖) := mul_le_mul
      (Energy.coordinateChange_norm_le P Q) (Feshbach.energyLift_norm_le Q f) (norm_nonneg _) hC
    _ = _ := by ring

theorem oneParticleChange_norm_sq (P P0 : Fock.Momentum) (R : ℝ)
    (hR : 0 ≤ R) (hdist : ‖P-P0‖ ≤ R) :
    ‖oneParticleChange P P0‖^2 ≤ 4*(1+R^2) := by
  have hC : 0 ≤ Energy.momentumChangeConstant P P0 := Real.sqrt_nonneg _
  have hsq := (sq_le_sq₀ (ContinuousLinearMap.opNorm_nonneg (oneParticleChange P P0))
    (mul_nonneg (Real.sqrt_nonneg 2) hC)).mpr (oneParticleChange_norm_le P P0)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)] at hsq
  unfold Energy.momentumChangeConstant at hsq
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hd := (sq_le_sq₀ (norm_nonneg (P-P0)) hR).mpr hdist
  linarith

end WeakCoupling.Cutoff.Convergence

module

public import WeakCoupling.Resolvent.Auxiliary.AuxiliaryFields

/-!
# The normalized singular source

Pulling the continuous source functional back through the energy-valued inverse weight gives a Riesz vector in the high-sector Hilbert space. Its norm has a uniform bound proportional to the coupling magnitude.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Regularity

def normalizedSource (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) : Hamiltonian.HighSectorSpace 1 :=
  Analysis.Forms.loadRiesz ((Energy.sourceLoad g (-p)).comp (Resolvent.Auxiliary.energyLift 1 e p he))

theorem normalizedSource_pairing (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : Hamiltonian.HighSectorSpace 1) :
    ⟪u,normalizedSource g e p he⟫_ℂ =
      Energy.sourceLoad g (-p) (Resolvent.Auxiliary.energyLift 1 e p he u) :=
  (Analysis.Forms.loadRiesz_spec ((Energy.sourceLoad g (-p)).comp (Resolvent.Auxiliary.energyLift 1 e p he)) u).symm

theorem normalizedSource_norm_le (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    ‖normalizedSource g e p he‖ ≤ Real.sqrt 3 * ‖Energy.sourceLoad g (-p)‖ := by
  have hL : ‖Resolvent.Auxiliary.energyLift 1 e p he‖ ≤ Real.sqrt 3 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    exact Resolvent.Auxiliary.energyLift_norm_le 1 e p he
  rw [normalizedSource,Analysis.Forms.loadRiesz_norm]
  exact ((Energy.sourceLoad g (-p)).opNorm_comp_le (Resolvent.Auxiliary.energyLift 1 e p he)).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hL (norm_nonneg (Energy.sourceLoad g (-p))))

theorem normalizedSources_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0),
      ‖normalizedSource g e p he‖^2 ≤ C*g^2 := by
  obtain ⟨Cv,hCv,hv⟩ := Energy.sourceLoads_uniform_bound
  refine ⟨3*Cv,by positivity,fun g e p he => ?_⟩
  have hn := normalizedSource_norm_le g e p he
  have hs := (sq_le_sq₀ (norm_nonneg (normalizedSource g e p he))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hn
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] at hs
  exact hs.trans (by
    have h := mul_le_mul_of_nonneg_left (hv g (-p)).2 (by norm_num : (0:ℝ)≤3)
    simpa only [mul_assoc] using h)

end WeakCoupling.Resolvent.Regularity

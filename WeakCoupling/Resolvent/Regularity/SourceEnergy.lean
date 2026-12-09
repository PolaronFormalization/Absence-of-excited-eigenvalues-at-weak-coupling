module

public import WeakCoupling.Resolvent.Regularity.NormalizedSource

/-!
# The source solution in the energy space

The normalized source formula identifies the energy-space solution and its physical Fock vector. The weighted representative satisfies a uniform quadratic bound in the coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Regularity

variable (g e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

theorem normalizedSource_pullback : normalizedSource g e p he.2 =
    Analysis.Forms.loadRiesz ((Symmetry.highFiberSourceLoad g (-p) 1).comp
      (Resolvent.Auxiliary.energyLiftEquivalence 1 e p (by norm_num) he).toContinuousLinearMap) := by
  apply Analysis.Forms.loadRiesz_unique
  intro u
  rw [normalizedSource_pairing]
  change Energy.sourceLoad g (-p)
    (Resolvent.Auxiliary.energyLiftEquivalence 1 e p (by norm_num) he u : EnergySpace (-p)) = _
  rw [Resolvent.Auxiliary.energyLiftEquivalence_val]

variable (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem groundSourceEnergy_formula : Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall =
    Resolvent.Auxiliary.energyLiftEquivalence 1 e p (by norm_num) he
      (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (normalizedSource g e p he.2)) := by
  change Resolvent.Auxiliary.energyLiftEquivalence 1 e p (by norm_num) he
    (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (Analysis.Forms.loadRiesz _)) = _
  rw [← normalizedSource_pullback]

theorem groundSourceVector_formula : Resolvent.Auxiliary.groundSourceVector e p he g hg hsmall =
    (Resolvent.Auxiliary.physicalFreeInverse 1 e p he.2
      (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (normalizedSource g e p he.2)) : Fock.Space) := by
  rw [Resolvent.Auxiliary.groundSourceVector,groundSourceEnergy_formula]
  exact congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (Resolvent.Auxiliary.energyLift_high_physical 1 e p (by norm_num) he _)

def groundSourceWeighted : Resolvent.Auxiliary.AuxiliaryEnergySpace 1 e p he.2 :=
  Resolvent.Auxiliary.freeInverseEnergy 1 e p he.2
    (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (normalizedSource g e p he.2))

theorem groundSourceWeighted_physical :
    (Resolvent.Auxiliary.energyEmbedding 1 e p he.2 (groundSourceWeighted g e p he hg hsmall) : Fock.Space) =
      Resolvent.Auxiliary.groundSourceVector e p he g hg hsmall := by
  rw [groundSourceVector_formula]
  rfl

theorem groundSourceWeighted_norm_le :
    ‖groundSourceWeighted g e p he hg hsmall‖ ≤ 2*‖normalizedSource g e p he.2‖ := by
  rw [groundSourceWeighted,LinearIsometryEquiv.norm_map]
  exact ((Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (Resolvent.Auxiliary.normalizedInverse_norm_le g 1 e p he.2 hg hsmall) (norm_nonneg _))

theorem groundSourceWeighted_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2),
      ‖groundSourceWeighted g e p he hg hsmall‖^2 ≤ C*g^2 := by
  obtain ⟨Cz,hCz,hz⟩ := normalizedSources_uniform_bound
  refine ⟨4*Cz,by positivity,fun g e p he hg hsmall => ?_⟩
  have h := groundSourceWeighted_norm_le g e p he hg hsmall
  have hsq := (sq_le_sq₀ (norm_nonneg (groundSourceWeighted g e p he hg hsmall))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (norm_nonneg _))).mpr h
  have hb := mul_le_mul_of_nonneg_left (hz g e p he.2) (by norm_num : (0:ℝ)≤4)
  nlinarith

end WeakCoupling.Resolvent.Regularity

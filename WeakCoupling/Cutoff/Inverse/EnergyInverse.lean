module

public import WeakCoupling.Cutoff.Inverse.NormalizedForm
public import WeakCoupling.Resolvent.Auxiliary.CompressedInverse

/-!
# The cutoff inverse in high-energy coordinates

The normalized inverse is transported to the high-energy space and solves the cutoff
form equation for every continuous source functional. An inverse-difference identity
gives the quantitative error against the singular energy-space inverse.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

theorem auxiliaryLoad_pullback_riesz (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) :
    Analysis.Forms.loadRiesz (F.comp (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap) =
      (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint (Analysis.Forms.loadRiesz F) := by
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro w
  change F (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he w) = _
  rw [Analysis.Forms.loadRiesz_spec]
  exact ((Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint_inner_right w (Analysis.Forms.loadRiesz F)).symm

theorem auxiliaryEnergyLiftEquivalence_opNorm_le :
    ‖(Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap‖ ≤ Real.sqrt 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  change ‖(Resolvent.Auxiliary.energyLiftEquivalence n e p hn he u : EnergySpace (-p))‖ ≤ _
  rw [Resolvent.Auxiliary.energyLiftEquivalence_val]
  exact Resolvent.Auxiliary.energyLift_norm_le n e p he.2 u

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def energyInverse (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.comp
    ((normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall).comp
      (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint)

theorem energyInverse_load (Λ : Analysis.PositiveCutoff)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) :
    energyInverse n e p hn he g hg hsmall Λ (Analysis.Forms.loadRiesz F) =
      dualSolution n e p hn he g hg hsmall Λ F := by
  change Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
    (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall
      ((Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint (Analysis.Forms.loadRiesz F))) = _
  rw [← auxiliaryLoad_pullback_riesz n e p hn he F]
  rfl

theorem energyInverse_weak (Λ : Analysis.PositiveCutoff)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) (w : Hamiltonian.HighEnergySpace (-p) n) :
    (Hamiltonian.form g (-p) (some Λ)).form (w : EnergySpace (-p))
      (energyInverse n e p hn he g hg hsmall Λ (Analysis.Forms.loadRiesz F) : EnergySpace (-p)) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (energyInverse n e p hn he g hg hsmall Λ (Analysis.Forms.loadRiesz F) : EnergySpace (-p))⟫_ℂ = F w := by
  rw [energyInverse_load]
  exact dualSolution_weak n e p hn he g hg hsmall Λ F w

theorem energyInverse_difference (Λ : Analysis.PositiveCutoff) :
    energyInverse n e p hn he g hg hsmall Λ - Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall =
      (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.comp
        (((normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall) -
          Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall).comp
            (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint) := by
  apply ContinuousLinearMap.ext
  intro u
  change Resolvent.Auxiliary.energyLiftEquivalence n e p hn he _ - Resolvent.Auxiliary.energyLiftEquivalence n e p hn he _ =
    Resolvent.Auxiliary.energyLiftEquivalence n e p hn he (_-_)
  exact ((Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).map_sub _ _).symm

theorem energyInverse_error (Λ : Analysis.PositiveCutoff) (hΛ : 1 ≤ Λ.val) :
    ‖energyInverse n e p hn he g hg hsmall Λ - Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall‖ ≤
      36*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val := by
  let L := (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap
  let D := normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall -
    Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall
  have hL : ‖L‖ ≤ Real.sqrt 3 := auxiliaryEnergyLiftEquivalence_opNorm_le n e p hn he
  have hLa : ‖L.adjoint‖ ≤ Real.sqrt 3 :=
    (ContinuousLinearMap.adjoint.norm_map L).trans_le hL
  have hpair : ‖L‖*‖L.adjoint‖ ≤ 3 := by
    have h := mul_le_mul hL hLa (norm_nonneg L.adjoint) (Real.sqrt_nonneg 3)
    simpa only [← pow_two,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using h
  have hD : ‖D‖ ≤ 12*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val :=
    normalizedInverse_error g Λ.val Λ.property n e p he.2 hg hsmall hΛ
  rw [energyInverse_difference]
  change ‖L.comp (D.comp L.adjoint)‖ ≤ _
  calc
    _ ≤ ‖L‖*‖D.comp L.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L‖*(‖D‖*‖L.adjoint‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg L)
    _ = (‖L‖*‖L.adjoint‖)*‖D‖ := by ring
    _ ≤ 3*‖D‖ := mul_le_mul_of_nonneg_right hpair (norm_nonneg D)
    _ ≤ 3*(12*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val) := mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = _ := by ring

end WeakCoupling.Cutoff.Inverse

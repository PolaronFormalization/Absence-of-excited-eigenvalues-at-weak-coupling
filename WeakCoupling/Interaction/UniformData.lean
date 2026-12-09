module

public import WeakCoupling.Interaction.LiebYamazaki.FormEstimate
public import WeakCoupling.Interaction.TailDifference
public import WeakCoupling.Energy.Domains.FreeForm

/-!
# Uniform Data

The cutoff forms satisfy the bounded-form approximation hypotheses. The Lieb–Yamazaki
remainder supplies uniform relative bounds for every real coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
namespace WeakCoupling.Interaction

def globalRemainder (g : ℝ) : ℝ := LiebYamazaki.remainderConstant * (2*g^2+8*g^4)

theorem globalRemainder_nonneg (g : ℝ) : 0 ≤ globalRemainder g := by
  unfold globalRemainder
  exact mul_nonneg LiebYamazaki.remainderConstant_pos.le (by positivity)

theorem freeEnergy_nonneg (P : Fock.Momentum) (u : Fock.Space) : 0 ≤ Energy.freeEnergy P u := by
  apply tsum_nonneg
  intro n
  exact integral_nonneg (fun K => mul_nonneg (Froehlich.Fiber.freeSymbol_nonneg P n K) (sq_nonneg _))

def fiberUniformData (g : ℝ) (P : Fock.Momentum) :
    Analysis.UniformFormData (EnergySpace P) Fock.Space where
  embedding := Energy.embedding P
  embedding_injective := Energy.embedding_injective P
  embedding_dense := Energy.embedding_dense P
  base := Energy.Domains.freeForm P
  base_hermitian := Energy.Domains.freeForm_hermitian P
  base_continuous := Energy.Domains.freeForm_continuous P
  base_nonnegative u := by
    rw [Energy.Domains.freeForm_physical_energy]
    exact freeEnergy_nonneg P _
  energy_identity u := (Energy.Domains.freeForm_shifted_norm P u).symm
  perturbation ℓ := MathPhys.BoundedForm.toForm (cutoffForm g ℓ.val ℓ.property P)
  perturbation_hermitian ℓ := cutoffForm_hermitian g ℓ.val ℓ.property P
  relative := 1/2
  relative_nonnegative := by norm_num
  relative_small := by norm_num
  remainder := globalRemainder g
  remainder_nonnegative := globalRemainder_nonneg g
  diagonal_bound ℓ u := by
    have h := LiebYamazaki.cutoff_bound g ℓ.val ℓ.property P u (1/2) (by norm_num)
    rw [← Energy.Domains.freeForm_physical_energy] at h
    have hr : LiebYamazaki.remainderConstant * (g^2/(1/2) + g^4/(1/2)^3) = globalRemainder g := by
      unfold globalRemainder
      ring
    rw [hr] at h
    exact h
  error := cutoffTailError g
  error_nonnegative R _ := cutoffTailError_nonneg g R
  error_tendsto := cutoffTailError_tendsto g
  difference_bound R hR ℓ μ hℓ hμ u :=
    cutoffForm_difference_diagonal g R ℓ.val μ.val hR ℓ.property μ.property hℓ hμ P u

end WeakCoupling.Interaction

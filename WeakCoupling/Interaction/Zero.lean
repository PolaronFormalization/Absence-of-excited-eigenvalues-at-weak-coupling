module

public import WeakCoupling.Interaction.Limit
public import WeakCoupling.Interaction.Bounds.Linearity

/-!
# Interaction — Zero

At zero coupling, both the cutoff interaction and its ultraviolet limit vanish.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Interaction

theorem cutoffFormFactorL2_zero_coupling (Λ : ℝ) (hΛ : 0 < Λ) : cutoffFormFactorL2 0 Λ hΛ = 0 := by
  apply norm_eq_zero.mp
  have h : ‖cutoffFormFactorL2 0 Λ hΛ‖^2 ≤ 0 := by
    simpa using cutoffFormFactorL2_norm_sq 0 Λ hΛ
  nlinarith [norm_nonneg (cutoffFormFactorL2 0 Λ hΛ)]

theorem cutoffForm_zero_coupling (Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) :
    cutoffForm 0 Λ hΛ P = 0 := by
  change smearedForm P (cutoffFormFactorL2 0 Λ hΛ) = 0
  rw [cutoffFormFactorL2_zero_coupling, Bounds.smearedForm_zero_factor]

theorem form_zero_coupling (P : Fock.Momentum) : form 0 P = 0 := by
  have hfun : (fun Λ : Analysis.PositiveCutoff => cutoffForm 0 Λ.val Λ.property P) =
      (fun _ : Analysis.PositiveCutoff => (0 : MathPhys.BoundedForm (EnergySpace P))) :=
    funext (fun Λ => cutoffForm_zero_coupling Λ.val Λ.property P)
  have ht : Tendsto (fun Λ : Analysis.PositiveCutoff => cutoffForm 0 Λ.val Λ.property P)
      atTop (𝓝 (0 : MathPhys.BoundedForm (EnergySpace P))) := by
    rw [hfun]
    exact tendsto_const_nhds
  exact (form_unique 0 P 0 ht).symm

end WeakCoupling.Interaction

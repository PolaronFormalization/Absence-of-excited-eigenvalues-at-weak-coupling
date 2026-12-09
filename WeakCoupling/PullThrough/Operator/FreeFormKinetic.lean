module

public import WeakCoupling.PullThrough.Operator.KineticTransport
public import WeakCoupling.Interaction.Bounds.EnergyIdentity
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Momentum and number pairings of the free form

On the full energy domain, the free form decomposes into momentum pairings and the
square-root-number pairing. These formulas identify the kinetic part of the residual.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

private def kineticNumberGram (P : Fock.Momentum) : EnergySpace P →L[ℂ] EnergySpace P :=
  (∑ a : Fin 3, (Interaction.Bounds.energyKineticComponent P a).adjoint.comp (Interaction.Bounds.energyKineticComponent P a)) +
    (Energy.numberCoordinates P).adjoint.comp (Energy.numberCoordinates P)

private theorem kineticNumber_norm_identity (P : Fock.Momentum) (x : EnergySpace P) :
    (∑ a : Fin 3, ‖Interaction.Bounds.energyKineticComponent P a x‖^2) + ‖Energy.numberCoordinates P x‖^2 = ‖x‖^2 := by
  have h := Interaction.Bounds.energyKineticNumber_identity P x
  have hn := Fock.numberForm_norm_identity (Energy.numberCoordinates P x)
  rw [Energy.numberCoordinates_intertwines] at hn
  have he := Energy.embedding_norm_identity P x
  linarith

private theorem kineticNumberGram_eq_id (P : Fock.Momentum) :
    kineticNumberGram P = ContinuousLinearMap.id ℂ (EnergySpace P) := by
  have h := (ext_inner_map (kineticNumberGram P).toLinearMap
    (ContinuousLinearMap.id ℂ (EnergySpace P)).toLinearMap).mp (fun x => by
      change ⟪kineticNumberGram P x,x⟫_ℂ = ⟪x,x⟫_ℂ
      simp only [kineticNumberGram,add_apply,sum_apply,
        ContinuousLinearMap.comp_apply,inner_add_left,sum_inner,
        ContinuousLinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K]
      exact_mod_cast kineticNumber_norm_identity P x)
  exact DFunLike.ext _ _ (fun x => congrArg (fun f : EnergySpace P →ₗ[ℂ] EnergySpace P => f x) h)

theorem freeFiberForm_kinetic_number (P : Fock.Momentum) (w u : EnergySpace P) :
    Energy.Domains.freeForm P w u =
      (∑ a : Fin 3, ⟪Interaction.Bounds.energyKineticComponent P a w,Interaction.Bounds.energyKineticComponent P a u⟫_ℂ) +
        ⟪Energy.numberCoordinates P w,Energy.numberCoordinates P u⟫_ℂ -
        ⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ := by
  have h : ⟪w,kineticNumberGram P u⟫_ℂ = ⟪w,u⟫_ℂ := by
    rw [kineticNumberGram_eq_id,ContinuousLinearMap.id_apply]
  simp only [kineticNumberGram,add_apply,sum_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,inner_sum,
    ContinuousLinearMap.adjoint_inner_right] at h
  rw [Energy.Domains.freeForm_apply,← h]

end WeakCoupling.PullThrough.Operator

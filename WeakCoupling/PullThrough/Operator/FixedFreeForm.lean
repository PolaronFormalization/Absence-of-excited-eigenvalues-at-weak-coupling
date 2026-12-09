module

public import WeakCoupling.PullThrough.Operator.FreeFormKinetic

/-!
# The free form on a fixed energy space

The free form is represented on a fixed energy graph. Its representing bounded operator
depends continuously on total momentum in operator norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

def fixedFreeFormOperator (Q P : Fock.Momentum) : EnergySpace Q →L[ℂ] EnergySpace Q :=
  (∑ a : Fin 3, (fixedEnergyKineticComponent Q a P).adjoint.comp
    (fixedEnergyKineticComponent Q a P)) +
    (Energy.numberCoordinates Q).adjoint.comp (Energy.numberCoordinates Q) -
    (Energy.embedding Q).adjoint.comp (Energy.embedding Q)

theorem fixedFreeFormOperator_spec (Q P : Fock.Momentum) (w u : EnergySpace Q) :
    ⟪w,fixedFreeFormOperator Q P u⟫_ℂ =
      Energy.Domains.freeForm P (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u) := by
  rw [freeFiberForm_kinetic_number]
  simp_rw [energyKineticComponent_change,Interaction.energyNumberCoordinates_change,
    Energy.coordinateChange_intertwines]
  simp only [fixedFreeFormOperator,sub_apply,add_apply,
    sum_apply,ContinuousLinearMap.comp_apply,inner_sub_right,inner_add_right,
    inner_sum,ContinuousLinearMap.adjoint_inner_right,fixedEnergyKineticComponent,
    sub_apply,smul_apply]

theorem fixedFreeFormOperator_continuous (Q : Fock.Momentum) : Continuous (fixedFreeFormOperator Q) := by
  have hc (a : Fin 3) : Continuous (fun P : Fock.Momentum =>
      (fixedEnergyKineticComponent Q a P).adjoint.comp (fixedEnergyKineticComponent Q a P)) := by
    have hk := fixedEnergyKineticComponent_continuous Q a
    have ha : Continuous (fun P : Fock.Momentum => (fixedEnergyKineticComponent Q a P).adjoint) :=
      ContinuousLinearMap.adjoint.continuous.comp hk
    exact (ContinuousLinearMap.compL ℂ (EnergySpace Q) Fock.Space (EnergySpace Q)).continuous₂.comp
      (ha.prodMk hk)
  exact ((continuous_finsetSum Finset.univ (fun a _ => hc a)).add continuous_const).sub continuous_const

end WeakCoupling.PullThrough.Operator

module

public import WeakCoupling.Interaction.Bounds.KineticAssembly
public import WeakCoupling.Interaction.Transport

/-!
# Transporting momentum actions

Momentum actions are transported to a single energy space. Their affine dependence on
total momentum gives the operator-norm continuity needed for the residual forms.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem energyKineticComponent_change (P Q : Fock.Momentum) (a : Fin 3) (x : EnergySpace Q) :
    Interaction.Bounds.energyKineticComponent P a (Energy.coordinateChange P Q x) =
      Interaction.Bounds.energyKineticComponent Q a x - ((P a-Q a : ℝ) : ℂ) • Energy.embedding Q x := by
  have h := Interaction.Bounds.fockRealMultiplier_shift_graph (Interaction.Bounds.energyKineticSymbol Q a) (P a-Q a)
    (Energy.embedding Q x) (Interaction.Bounds.energyKineticComponent Q a x) (Interaction.Bounds.energyKineticComponent_graph Q a x)
  have he : (fun n K => Interaction.Bounds.energyKineticSymbol Q a n K-(P a-Q a)) = Interaction.Bounds.energyKineticSymbol P a := by
    funext n K
    unfold Interaction.Bounds.energyKineticSymbol
    ring
  rw [he] at h
  have hp := Interaction.Bounds.energyKineticComponent_graph P a (Energy.coordinateChange P Q x)
  rw [Energy.coordinateChange_intertwines] at hp
  exact (Energy.Domains.multiplier (Interaction.Bounds.energyKineticSymbol P a)).mem_graph_snd_inj hp h rfl

def fixedEnergyKineticComponent (Q : Fock.Momentum) (a : Fin 3) (P : Fock.Momentum) :
    EnergySpace Q →L[ℂ] Fock.Space :=
  Interaction.Bounds.energyKineticComponent Q a - ((P a-Q a : ℝ) : ℂ) • Energy.embedding Q

theorem fixedEnergyKineticComponent_eq_transport (Q : Fock.Momentum) (a : Fin 3) (P : Fock.Momentum) :
    fixedEnergyKineticComponent Q a P =
      (Interaction.Bounds.energyKineticComponent P a).comp (Energy.coordinateChange P Q) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (energyKineticComponent_change P Q a x).symm

theorem fixedEnergyKineticComponent_continuous (Q : Fock.Momentum) (a : Fin 3) :
    Continuous (fixedEnergyKineticComponent Q a) := by
  have hc : Continuous (fun P : Fock.Momentum => ((P a-Q a : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a).sub continuous_const)
  exact continuous_const.sub (hc.smul continuous_const)

end WeakCoupling.PullThrough.Operator

module

public import WeakCoupling.PullThrough.Operator.FixedFreeForm
public import WeakCoupling.Cutoff.Convergence.FormRepresentatives
public import WeakCoupling.Analysis.Forms.Riesz

/-!
# Representing shifted cutoff forms

The compressed shifted cutoff form is represented by a bounded operator on a fixed high-
sector energy space. This common space allows form operators at different momenta to be
compared.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem cutoffCommonFormOperator_fixed_representative (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (Λ : Analysis.PositiveCutoff) :
    Cutoff.Convergence.formOperator n e p0 p hn he g Λ =
      (Hamiltonian.HighEnergySpace (-p0) n).subtypeL.adjoint.comp
        ((fixedFreeFormOperator (-p0) (-p) +
          Analysis.Forms.formRepresentative (Interaction.cutoffForm g Λ.val Λ.property (-p0))).comp
          (Hamiltonian.HighEnergySpace (-p0) n).subtypeL) -
      ((e-1+(n : ℝ) : ℝ) : ℂ) •
        ((Hamiltonian.highEnergyEmbedding (-p0) n).adjoint.comp (Hamiltonian.highEnergyEmbedding (-p0) n)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro w
  rw [Cutoff.Convergence.formOperator_spec]
  change (Hamiltonian.form g (-p) (some Λ)).form
    (Energy.coordinateChange (-p) (-p0) (w : EnergySpace (-p0)))
    (Energy.coordinateChange (-p) (-p0) (u : EnergySpace (-p0))) - _ = _
  rw [Hamiltonian.form_cutoff_apply,Interaction.cutoffForm_change]
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.comp_apply,add_apply,inner_sub_right,
    inner_smul_right,ContinuousLinearMap.adjoint_inner_right,inner_add_right,
    fixedFreeFormOperator_spec,← Analysis.Forms.formRepresentative_spec]
  rfl

end WeakCoupling.PullThrough.Operator

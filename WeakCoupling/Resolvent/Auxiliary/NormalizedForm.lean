module

public import WeakCoupling.Resolvent.Auxiliary.FreeForm
public import WeakCoupling.Resolvent.Auxiliary.Neumann
public import WeakCoupling.Hamiltonian.Basic

/-!
# The normalized interacting form

The energy-space equivalence identifies identity plus the normalized interaction with the shifted compressed Hamiltonian form. Applying its bounded inverse to a continuous source functional solves the weak equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

def energyLiftEquivalence : Hamiltonian.HighSectorSpace n ≃L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  (freeInverseEnergy n e p he.2).toContinuousLinearEquiv.trans
    (highEnergyEquivalence n e p hn he)

theorem energyLiftEquivalence_val (u : Hamiltonian.HighSectorSpace n) :
    (energyLiftEquivalence n e p hn he u : EnergySpace (-p)) =
      energyLift n e p he.2 u := rfl

include hn in
theorem normalizedOperator_form (g : ℝ) (w u : Hamiltonian.HighSectorSpace n) :
    ⟪w,normalizedOperator g n e p he.2 u⟫_ℂ =
      (Hamiltonian.form g (-p) none).form (energyLift n e p he.2 w) (energyLift n e p he.2 u) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (energyLift n e p he.2 w),
          Energy.embedding (-p) (energyLift n e p he.2 u)⟫_ℂ := by
  have hf := energyLift_freeForm n e p hn he w u
  have ht := (Analysis.Forms.formRepresentative_spec (interactionForm g n e p he.2) w u).symm
  rw [interactionForm_apply] at ht
  change ⟪w,interactionOperator g n e p he.2 u⟫_ℂ =
    Interaction.form g (-p) (energyLift n e p he.2 w) (energyLift n e p he.2 u) at ht
  simp only [normalizedOperator,add_apply,one_apply_eq_self,inner_add_right]
  rw [ht,Hamiltonian.form_singular_apply]
  linear_combination -hf

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2)

def dualSolution (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) : Hamiltonian.HighEnergySpace (-p) n :=
  energyLiftEquivalence n e p hn he
    (normalizedInverse g n e p he.2 hg hsmall
      (Analysis.Forms.loadRiesz (F.comp (energyLiftEquivalence n e p hn he).toContinuousLinearMap)))

theorem dualSolution_weak (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n))
    (w : Hamiltonian.HighEnergySpace (-p) n) :
    (Hamiltonian.form g (-p) none).form (w : EnergySpace (-p))
      (dualSolution n e p hn he g hg hsmall F : EnergySpace (-p)) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (dualSolution n e p hn he g hg hsmall F : EnergySpace (-p))⟫_ℂ = F w := by
  let L := energyLiftEquivalence n e p hn he
  let v := L.symm w
  let z := Analysis.Forms.loadRiesz (F.comp L.toContinuousLinearMap)
  let y := normalizedInverse g n e p he.2 hg hsmall z
  have hm : normalizedOperator g n e p he.2 y = z :=
    congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T z)
      (normalizedInverse_right g n e p he.2 hg hsmall)
  have hl : ⟪v,z⟫_ℂ = F w := by
    calc
      _ = (F.comp L.toContinuousLinearMap) v := (Analysis.Forms.loadRiesz_spec (F.comp L.toContinuousLinearMap) v).symm
      _ = F w := by
        change F (L (L.symm w)) = F w
        rw [L.apply_symm_apply]
  have hw : energyLift n e p he.2 v = (w : EnergySpace (-p)) := by
    rw [← energyLiftEquivalence_val n e p hn he,L.apply_symm_apply]
  have hy : energyLift n e p he.2 y =
      (dualSolution n e p hn he g hg hsmall F : EnergySpace (-p)) := rfl
  have h := normalizedOperator_form n e p hn he g v y
  rw [hm,hl,hw,hy] at h
  exact h.symm

end WeakCoupling.Resolvent.Auxiliary

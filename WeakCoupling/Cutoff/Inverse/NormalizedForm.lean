module

public import WeakCoupling.Cutoff.Inverse.Neumann
public import WeakCoupling.Resolvent.Auxiliary.NormalizedForm

/-!
# The normalized inverse solves the cutoff form equation

The normalized cutoff operator represents the pulled-back auxiliary form. Applying its
inverse to a dual source gives the corresponding weak solution.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

include hn in
theorem normalizedOperator_form (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (w u : Hamiltonian.HighSectorSpace n) :
    ⟪w,normalizedOperator g Λ.val Λ.property n e p he.2 u⟫_ℂ =
      (Hamiltonian.form g (-p) (some Λ)).form (Resolvent.Auxiliary.energyLift n e p he.2 w) (Resolvent.Auxiliary.energyLift n e p he.2 u) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (Resolvent.Auxiliary.energyLift n e p he.2 w),
          Energy.embedding (-p) (Resolvent.Auxiliary.energyLift n e p he.2 u)⟫_ℂ := by
  have hf := Resolvent.Auxiliary.energyLift_freeForm n e p hn he w u
  have ht := (Analysis.Forms.formRepresentative_spec (interactionForm g Λ.val Λ.property n e p he.2) w u).symm
  rw [interactionForm_apply] at ht
  change ⟪w,interactionOperator g Λ.val Λ.property n e p he.2 u⟫_ℂ =
    Interaction.cutoffForm g Λ.val Λ.property (-p)
      (Resolvent.Auxiliary.energyLift n e p he.2 w) (Resolvent.Auxiliary.energyLift n e p he.2 u) at ht
  simp only [normalizedOperator,add_apply,
    one_apply_eq_self,inner_add_right]
  rw [ht,Hamiltonian.form_cutoff_apply]
  linear_combination -hf

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def dualSolution (Λ : Analysis.PositiveCutoff)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) : Hamiltonian.HighEnergySpace (-p) n :=
  Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
    (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall
      (Analysis.Forms.loadRiesz (F.comp (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).toContinuousLinearMap)))

theorem dualSolution_weak (Λ : Analysis.PositiveCutoff)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n)) (w : Hamiltonian.HighEnergySpace (-p) n) :
    (Hamiltonian.form g (-p) (some Λ)).form (w : EnergySpace (-p))
      (dualSolution n e p hn he g hg hsmall Λ F : EnergySpace (-p)) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (dualSolution n e p hn he g hg hsmall Λ F : EnergySpace (-p))⟫_ℂ = F w := by
  let L := Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
  let v := L.symm w
  let z := Analysis.Forms.loadRiesz (F.comp L.toContinuousLinearMap)
  let y := normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall z
  have hm : normalizedOperator g Λ.val Λ.property n e p he.2 y = z :=
    congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T z)
      (normalizedInverse_right g Λ.val Λ.property n e p he.2 hg hsmall)
  have hl : ⟪v,z⟫_ℂ = F w := by
    calc
      _ = (F.comp L.toContinuousLinearMap) v := (Analysis.Forms.loadRiesz_spec (F.comp L.toContinuousLinearMap) v).symm
      _ = F w := by change F (L (L.symm w)) = F w; rw [L.apply_symm_apply]
  have hw : Resolvent.Auxiliary.energyLift n e p he.2 v = (w : EnergySpace (-p)) := by
    rw [← Resolvent.Auxiliary.energyLiftEquivalence_val n e p hn he,L.apply_symm_apply]
  have hy : Resolvent.Auxiliary.energyLift n e p he.2 y =
      (dualSolution n e p hn he g hg hsmall Λ F : EnergySpace (-p)) := rfl
  have h := normalizedOperator_form n e p hn he g Λ v y
  rw [hm,hl,hw,hy] at h
  exact h.symm

end WeakCoupling.Cutoff.Inverse

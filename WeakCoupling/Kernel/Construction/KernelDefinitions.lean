module

public import WeakCoupling.Resolvent.Auxiliary.AuxiliaryFields
public import WeakCoupling.Cutoff.Inverse.Fields

/-!
# The scalar threshold kernels

The functions J and C are defined from extended auxiliary resolvents and singular-source solutions. The cutoff analogues use the corresponding regularized objects, with a common bound for the vacuum denominator.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def thresholdKernelJ (P q r : Fock.Momentum) : ℂ :=
  ⟪Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e q he g hg hs,
    Resolvent.Auxiliary.z e (P+q+r) he g hg hs (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs)⟫_ℂ +
  ⟪Resolvent.Auxiliary.groundSourceVector e q he g hg hs,
    Resolvent.Auxiliary.x e he g hg hs P (Resolvent.Auxiliary.groundSourceVector e r he g hg hs)⟫_ℂ

def thresholdKernelC (P q r : Fock.Momentum) : ℂ :=
  (((1+e-‖P‖^2)⁻¹ : ℝ) : ℂ)-thresholdKernelJ e he g hg hs P q r

def cutoffThresholdSourceVector (Λ : Analysis.PositiveCutoff) (q : Fock.Momentum) : Fock.Space :=
  Energy.embedding (-q) (Cutoff.Inverse.groundSourceSolution e q he g hg hs Λ : EnergySpace (-q))

def cutoffThresholdKernelJ (Λ : Analysis.PositiveCutoff) (P q r : Fock.Momentum) : ℂ :=
  ⟪Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ q,
    Cutoff.Inverse.z e (P+q+r) he Λ g hg hs (Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Λ r)⟫_ℂ +
  ⟪cutoffThresholdSourceVector e he g hg hs Λ q,
    Cutoff.Inverse.x e he Λ g hg hs P (cutoffThresholdSourceVector e he g hg hs Λ r)⟫_ℂ

def cutoffThresholdKernelC (Λ : Analysis.PositiveCutoff) (P q r : Fock.Momentum) : ℂ :=
  (((1+e-‖P‖^2)⁻¹ : ℝ) : ℂ)-cutoffThresholdKernelJ e he g hg hs Λ P q r

include he in
theorem thresholdKernel_denominator_lower (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    (11/16 : ℝ) ≤ 1+e-‖P‖^2 := by
  have hsq : ‖P‖^2 ≤ (1/4 : ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg P) (by norm_num)).mpr hP
  have he0 := he.1
  nlinarith

include he in
theorem thresholdKernel_denominator_inv_bound (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    |(1+e-‖P‖^2)⁻¹| ≤ (16/11 : ℝ) := by
  have h := thresholdKernel_denominator_lower e he P hP
  have hd : 0 < 1+e-‖P‖^2 := (by norm_num : (0:ℝ)<11/16).trans_le h
  rw [abs_inv,abs_of_pos hd]
  have hi := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11/16) h)
  norm_num only [one_div,inv_div] at hi
  exact hi

end WeakCoupling.Kernel.Construction

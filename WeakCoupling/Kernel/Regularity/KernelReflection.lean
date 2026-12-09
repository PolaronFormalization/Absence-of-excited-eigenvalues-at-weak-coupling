module

public import WeakCoupling.Kernel.Regularity.ResolventReflection
public import WeakCoupling.Kernel.Regularity.KernelDefinitions

/-!
# Momentum reflection of the kernels

The threshold kernels are invariant under simultaneous reflection of their momentum arguments. This follows from the corresponding source and resolvent symmetries.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

theorem fockReflection_vacuum : Energy.Domains.reflection Fock.vacuum = Fock.vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    apply (Energy.physicalSector 0).injective
    apply Lp.ext
    filter_upwards [Energy.Domains.reflection_physical Fock.vacuum 0] with k hk
    rw [hk]
    exact congrArg (Energy.physicalSector 0 (Fock.vacuum 0)) (Subsingleton.elim _ _)
  | succ n =>
    change Energy.Domains.sectorReflection (n+1) (Fock.vacuum (n+1)) = Fock.vacuum (n+1)
    rw [Fock.vacuum_succ,map_zero]

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem j_reflection (P q r : Fock.Momentum) :
    Kernel.Construction.thresholdKernelJ e he g hg hs (-P) (-q) (-r) = Kernel.Construction.thresholdKernelJ e he g hg hs P q r := by
  have hh (t : Fock.Momentum) := auxiliaryGroundSourceVector_reflection e t he g hg hs
  have hv (t : Fock.Momentum) : Energy.Domains.reflection
      (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e t he g hg hs) =
      Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e (-t) he g hg hs := by
    rw [map_sub,fockReflection_vacuum,hh t]
  have hsum : (-P)+(-q)+(-r) = -(P+q+r) := by abel
  have hz := Energy.Domains.reflectionEquiv.inner_map_map
    (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e q he g hg hs)
    (Resolvent.Auxiliary.z e (P+q+r) he g hg hs (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs))
  change ⟪Energy.Domains.reflection _,Energy.Domains.reflection _⟫_ℂ = _ at hz
  change ⟪Energy.Domains.reflection _,Energy.Domains.reflection (Resolvent.Auxiliary.extendedResolvent 0 e (P+q+r) he g hg hs _)⟫_ℂ = _ at hz
  rw [hv q,auxiliaryExtendedResolvent_reflection 0 e (P+q+r) (by norm_num) he g hg hs,hv r] at hz
  have hx := Energy.Domains.reflectionEquiv.inner_map_map
    (Resolvent.Auxiliary.groundSourceVector e q he g hg hs)
    (Resolvent.Auxiliary.x e he g hg hs P (Resolvent.Auxiliary.groundSourceVector e r he g hg hs))
  change ⟪Energy.Domains.reflection _,Energy.Domains.reflection (Resolvent.Auxiliary.extendedResolvent 2 e (-P) he g hg hs _)⟫_ℂ = _ at hx
  rw [hh q,auxiliaryExtendedResolvent_reflection 2 e (-P) (by norm_num) he g hg hs,hh r] at hx
  unfold Kernel.Construction.thresholdKernelJ
  rw [hsum]
  exact congrArg₂ (fun a b : ℂ => a+b) hz hx

theorem c_reflection (P q r : Fock.Momentum) :
    Kernel.Construction.thresholdKernelC e he g hg hs (-P) (-q) (-r) = Kernel.Construction.thresholdKernelC e he g hg hs P q r := by
  unfold Kernel.Construction.thresholdKernelC
  rw [norm_neg,j_reflection]

theorem constant_even (P : Fock.Momentum) :
    constant e he g hg hs (-P) = constant e he g hg hs P := by
  unfold constant
  simpa only [neg_zero] using congrArg Complex.re (c_reflection e he g hg hs P 0 0)

theorem psi_reflection (P q : Fock.Momentum) :
    psi e he g hg hs (-P) (-q) = psi e he g hg hs P q := by
  unfold psi
  rw [constant_even]
  have h := congrArg Complex.re (c_reflection e he g hg hs P q 0)
  simpa only [neg_zero] using congrArg (fun x : ℝ => x-constant e he g hg hs P) h

end WeakCoupling.Kernel.Regularity

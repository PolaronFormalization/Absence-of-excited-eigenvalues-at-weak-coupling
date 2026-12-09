module

public import WeakCoupling.Kernel.Regularity.PhysicalDerivativeBounds
public import WeakCoupling.Kernel.Regularity.KernelSymmetry
public import WeakCoupling.Kernel.Regularity.KernelReflection
public import WeakCoupling.Resolvent.Auxiliary.Construction

/-!
# Kernel — Regularity — Bounds

The threshold kernels are real, symmetric, and invariant under simultaneous momentum
reflection. Their required derivatives satisfy uniform estimates.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Kernel.Regularity

def Symmetries (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ P q r : Fock.Momentum, ((Kernel.Construction.thresholdKernelC e he g hg hs P q r).re : ℂ) = Kernel.Construction.thresholdKernelC e he g hg hs P q r) ∧
  (∀ P q r : Fock.Momentum, Kernel.Construction.thresholdKernelC e he g hg hs P q r = Kernel.Construction.thresholdKernelC e he g hg hs P r q) ∧
  ∀ P q r : Fock.Momentum, Kernel.Construction.thresholdKernelC e he g hg hs (-P) (-q) (-r) = Kernel.Construction.thresholdKernelC e he g hg hs P q r

def DerivativeBounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ t : Fock.Momentum × (Fock.Momentum × Fock.Momentum), ‖t.1‖ < 1/3 →
    ContDiffAt ℝ 3 (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2) t) ∧
  (∀ x : Fin 9 → ℝ, ‖coordinateBlock 0 x‖ ≤ 1/4 →
    ContDiffAt ℝ 3 (cCoordinates e he g hg hs) x) ∧
  (∀ (alpha : Fin 9 → ℕ), (∑ i,alpha i) ≤ 3 → ∀ P q r : Fock.Momentum, ‖P‖ ≤ 1/4 →
    ‖Analysis.Calculus.coordinateMultiPartial alpha (cCoordinates e he g hg hs) (coordinatesFor P q r)‖ ≤ C) ∧
  ∀ k : ℕ, k ≤ 3 → ∀ t : Fock.Momentum × (Fock.Momentum × Fock.Momentum), ‖t.1‖ ≤ 1/4 →
    ‖iteratedFDeriv ℝ k (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2) t‖ ≤ C

def RegularityBounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  Symmetries e he g hg hs ∧ DerivativeBounds C e he g hg hs ∧
  ∀ P q r : Fock.Momentum, Kernel.Construction.thresholdKernelC e he g hg hs P q r =
    ((constant e he g hg hs P+psi e he g hg hs P q+
      psi e he g hg hs P r+remainderKernel e he g hg hs P q r : ℝ) : ℂ)

theorem kernel_regularity_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2), RegularityBounds C e he g hg hs := by
  obtain ⟨A,hA,hAB⟩ := c_physical_multiPartial_uniform
  obtain ⟨B,hB,hBB⟩ := c_product_iterated_uniform
  refine ⟨A+B,by positivity,?_⟩
  intro e he g hg hs
  refine ⟨⟨c_ofReal_re e he g hg hs,c_symmetric e he g hg hs,
    c_reflection e he g hg hs⟩,?_,c_decomposition e he g hg hs⟩
  refine ⟨c_contDiffAt e he g hg hs,
    cCoordinates_contDiffAt_closedBall e he g hg hs,?_,?_⟩
  · intro alpha ha P q r hP
    exact (hAB e he g hg hs alpha ha P q r hP).trans (le_add_of_nonneg_right hB.le)
  · intro k hk t ht
    exact (hBB e he g hg hs k hk t ht).trans (le_add_of_nonneg_left hA.le)

theorem kernel_regularity : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      RegularityBounds C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨C,hC,hB⟩ := kernel_regularity_uniform
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨C,s,hC,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,hsmall,_⟩ := hGround g hgSmall
  exact ⟨he,hg,hsmall,hB _ he g hg hsmall⟩

end WeakCoupling.Kernel.Regularity

module

public import WeakCoupling.Resolvent.Auxiliary.NormalizedForm
public import WeakCoupling.Resolvent.Auxiliary.FreeInverse

/-!
# The physical auxiliary resolvent

The formula G M⁻¹ G combines the reciprocal free weight G with the normalized inverse M⁻¹. It solves the weak equation on the complete high-sector energy space and defines a positive operator of norm at most two.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

theorem energyLift_high_physical (u : Hamiltonian.HighSectorSpace n) :
    Hamiltonian.highEnergyEmbedding (-p) n (energyLiftEquivalence n e p hn he u) =
      physicalFreeInverse n e p he.2 u := by
  apply Subtype.ext
  change Energy.embedding (-p)
    (energyLiftEquivalence n e p hn he u : EnergySpace (-p)) = _
  rw [energyLiftEquivalence_val,energyLift_physical n e p hn he]

def physicalLoad (f : Hamiltonian.HighSectorSpace n) : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p) n) :=
  (innerSLFlip ℂ f).comp (Hamiltonian.highEnergyEmbedding (-p) n)

theorem physicalLoad_pullback (f : Hamiltonian.HighSectorSpace n) :
    Analysis.Forms.loadRiesz ((physicalLoad n p f).comp
      (energyLiftEquivalence n e p hn he).toContinuousLinearMap) =
      physicalFreeInverse n e p he.2 f := by
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro u
  change ⟪Hamiltonian.highEnergyEmbedding (-p) n (energyLiftEquivalence n e p hn he u),f⟫_ℂ = _
  rw [energyLift_high_physical]
  simpa only [physicalFreeInverse_isSelfAdjoint] using
    ((physicalFreeInverse n e p he.2).adjoint_inner_right u f).symm

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2)

def resolvent : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (physicalFreeInverse n e p he.2).comp
    ((normalizedInverse g n e p he.2 hg hsmall).comp (physicalFreeInverse n e p he.2))

def physicalEnergySolution (f : Hamiltonian.HighSectorSpace n) : Hamiltonian.HighEnergySpace (-p) n :=
  energyLiftEquivalence n e p hn he
    (normalizedInverse g n e p he.2 hg hsmall (physicalFreeInverse n e p he.2 f))

theorem resolvent_solution_embedding (f : Hamiltonian.HighSectorSpace n) :
    Hamiltonian.highEnergyEmbedding (-p) n (physicalEnergySolution n e p hn he g hg hsmall f) =
      resolvent n e p he g hg hsmall f := by
  exact energyLift_high_physical n e p hn he _

theorem resolvent_weak (f : Hamiltonian.HighSectorSpace n) (w : Hamiltonian.HighEnergySpace (-p) n) :
    (Hamiltonian.form g (-p) none).form (w : EnergySpace (-p))
      (physicalEnergySolution n e p hn he g hg hsmall f : EnergySpace (-p)) +
      ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (physicalEnergySolution n e p hn he g hg hsmall f : EnergySpace (-p))⟫_ℂ =
      ⟪Hamiltonian.highEnergyEmbedding (-p) n w,f⟫_ℂ := by
  have h := dualSolution_weak n e p hn he g hg hsmall (physicalLoad n p f) w
  have hs : dualSolution n e p hn he g hg hsmall (physicalLoad n p f) =
      physicalEnergySolution n e p hn he g hg hsmall f := by
    unfold dualSolution
    rw [physicalLoad_pullback]
    rfl
  rw [hs] at h
  exact h

theorem resolvent_nonnegative (f : Hamiltonian.HighSectorSpace n) :
    0 ≤ (⟪f,resolvent n e p he g hg hsmall f⟫_ℂ).re := by
  change 0 ≤ (⟪f,physicalFreeInverse n e p he.2
    (normalizedInverse g n e p he.2 hg hsmall (physicalFreeInverse n e p he.2 f))⟫_ℂ).re
  rw [← (physicalFreeInverse n e p he.2).adjoint_inner_left,physicalFreeInverse_isSelfAdjoint]
  exact normalizedInverse_nonnegative g n e p he.2 hg hsmall _

theorem resolvent_norm_le : ‖resolvent n e p he g hg hsmall‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have hG (u : Hamiltonian.HighSectorSpace n) : ‖physicalFreeInverse n e p he.2 u‖ ≤ ‖u‖ :=
    ((physicalFreeInverse n e p he.2).le_opNorm u).trans
      (by nlinarith [physicalFreeInverse_norm_le n e p he.2,norm_nonneg u])
  have hM := (normalizedInverse g n e p he.2 hg hsmall).le_opNorm
    (physicalFreeInverse n e p he.2 f)
  have hMi := normalizedInverse_norm_le g n e p he.2 hg hsmall
  change ‖physicalFreeInverse n e p he.2
    (normalizedInverse g n e p he.2 hg hsmall (physicalFreeInverse n e p he.2 f))‖ ≤ 2*‖f‖
  exact (hG _).trans (hM.trans (by nlinarith [hG f,norm_nonneg (physicalFreeInverse n e p he.2 f)]))

end WeakCoupling.Resolvent.Auxiliary

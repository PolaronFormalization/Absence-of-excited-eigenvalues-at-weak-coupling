module

public import WeakCoupling.Cutoff.Inverse.Coupling
public import WeakCoupling.Cutoff.Inverse.PhysicalResolvent
public import WeakCoupling.Interaction.VacuumColumn

/-!
# Cutoff ingredients of the Schur correction

The two-sector coupling converges as the ultraviolet cutoff is removed. The cutoff and
singular reference inverses define the corresponding energy-space Schur corrections.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Cutoff.Inverse

local instance uvCorrectionHighNormedGroup (P : Fock.Momentum) : NormedAddCommGroup (Hamiltonian.HighEnergySpace P 2) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighEnergySpace P 2)
local instance uvCorrectionCouplingNormedGroup (P : Fock.Momentum) :
    NormedAddCommGroup (Energy.OneParticleSpace P →L[ℂ] Hamiltonian.HighEnergySpace P 2) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uvCorrectionInverseNormedGroup (P : Fock.Momentum) :
    NormedAddCommGroup (Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2) :=
  ContinuousLinearMap.toNormedAddCommGroup

theorem errorRate_tendsto {V : Type*} [NormedAddCommGroup V]
    (f : Analysis.PositiveCutoff → V) (v : V) (C : ℝ)
    (h : ∀ Λ : Analysis.PositiveCutoff, 1 ≤ Λ.val → ‖f Λ-v‖ ≤ C/Real.sqrt Λ.val) :
    Tendsto f atTop (𝓝 v) := by
  have hi := (Real.continuous_sqrt.tendsto 0).comp
    ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp Interaction.positiveCutoff_coe_tendsto)
  change Tendsto (fun Λ : Analysis.PositiveCutoff => Real.sqrt (Λ.val⁻¹)) atTop (𝓝 (Real.sqrt (0 : ℝ))) at hi
  have ht : Tendsto (fun Λ : Analysis.PositiveCutoff => C/Real.sqrt Λ.val) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_inv,Real.sqrt_zero,div_eq_mul_inv,mul_zero] using hi.const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun Λ => norm_nonneg (f Λ-v))) _ ht
  exact (Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop 1)).mono (fun Λ hΛ => h Λ hΛ)

theorem coupling_tendsto (g : ℝ) (P : Fock.Momentum) :
    Tendsto (coupling g P) atTop (𝓝 (Feshbach.coupling g P)) :=
  errorRate_tendsto _ _ (Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|) (coupling_error g P)

variable (e : ℝ) (P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def twoSectorInverse (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 := by
  simpa only [neg_neg] using! energyInverse 2 e (-P) (by norm_num) he g hg hsmall Λ

def singularTwoSectorInverse : Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 := by
  simpa only [neg_neg] using! Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hsmall

def schurCorrection (Λ : Analysis.PositiveCutoff) :
    Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  (coupling g P Λ).adjoint.comp
    ((twoSectorInverse e P he g hg hsmall Λ).comp
      (coupling g P Λ))

def singularSchurCorrection : Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  (Feshbach.coupling g P).adjoint.comp
    ((singularTwoSectorInverse e P he g hg hsmall).comp
      (Feshbach.coupling g P))

end WeakCoupling.Cutoff.Inverse

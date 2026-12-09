module

public import WeakCoupling.GroundSource.CutoffProjections
public import WeakCoupling.GroundSource.SectorEquations
public import WeakCoupling.Cutoff.Inverse.Coupling
public import Mathlib.Tactic.LinearCombination

/-!
# Cutoff source equations in each sector

The one-particle and high-sector equations hold for every finite ultraviolet cutoff.
They allow all tests in the original form domains and keep the reference energy fixed.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

theorem cutoffSource_one (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f : Energy.OneParticleSpace P) :
    Energy.cutoffSourceLoad g P Λ.val (Feshbach.energyLift P f) = Energy.oneParticleCutoffSourceLoad g P Λ.val f := by
  change Energy.oneParticleCutoffSourceLoad g P Λ.val (Energy.oneParticleProjection P (Feshbach.energyLift P f)) = _
  rw [Feshbach.oneParticleEnergyProjection_lift]

theorem cutoffSource_high (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (w : Hamiltonian.HighEnergySpace P 2) : Energy.cutoffSourceLoad g P Λ.val (w : EnergySpace P) = 0 := by
  change Energy.oneParticleCutoffSourceLoad g P Λ.val (Energy.oneParticleProjection P w) = 0
  rw [Feshbach.oneParticleEnergyProjection_high_two,map_zero]

theorem cutoffForm_one_one (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P) :
    (Hamiltonian.form g P (some Λ)).form (Feshbach.energyLift P f) (Feshbach.energyLift P h) = ⟪f,h⟫_ℂ := by
  have hz := Interaction.cutoffForm_sector_selection g Λ.val Λ.property P 1 1
    (Feshbach.energyLift P f) (Feshbach.energyLift P h) (by omega) (by omega)
  simp only [Feshbach.energyLift_sector] at hz
  rw [Hamiltonian.form_cutoff_apply,Feshbach.freeForm_onePhonon,hz,add_zero]

theorem cutoffForm_high_one (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P (some Λ)).form (w : EnergySpace P) (Feshbach.energyLift P f) =
      ⟪w,Cutoff.Inverse.coupling g P Λ f⟫_ℂ := by
  rw [Hamiltonian.form_cutoff_apply,Energy.Domains.freeForm_hermitian,Feshbach.freeForm_onePhonon_high,star_zero,zero_add]
  exact (Cutoff.Inverse.coupling_spec g P Λ f w).symm

theorem cutoffForm_one_high (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P (some Λ)).form (Feshbach.energyLift P f) (w : EnergySpace P) =
      ⟪f,(Cutoff.Inverse.coupling g P Λ).adjoint w⟫_ℂ := by
  rw [(Hamiltonian.form g P (some Λ)).hermitian,cutoffForm_high_one]
  simp only [Complex.star_def,inner_conj_symm]
  exact ((Cutoff.Inverse.coupling g P Λ).adjoint_inner_right f w).symm

private theorem one_physical_pair (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    ⟪Energy.embedding P (Feshbach.energyLift P f),Energy.embedding P (Feshbach.energyLift P h)⟫_ℂ =
      ⟪Energy.oneParticleEmbedding P f,Energy.oneParticleEmbedding P h⟫_ℂ := by
  rw [Feshbach.energyLift_physical,Feshbach.energyLift_physical,
    Fock.oneParticleInclusion_pairing,Fock.oneParticleExtraction_inclusion]

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoff_one_equation (Λ : Analysis.PositiveCutoff) (f : Energy.OneParticleSpace 0) :
    ⟪f,cutoffOneEnergy e he g hg hs Λ⟫_ℂ +
      ⟪f,(Cutoff.Inverse.coupling g 0 Λ).adjoint (cutoffHighEnergy e he g hg hs Λ)⟫_ℂ -
      (e : ℂ)*⟪Energy.oneParticleEmbedding 0 f,
        Energy.oneParticleEmbedding 0 (cutoffOneEnergy e he g hg hs Λ)⟫_ℂ =
      Energy.oneParticleCutoffSourceLoad g 0 Λ.val f := by
  have h := cutoffEnergy_weak e he g hg hs Λ (oneTest 0 f)
  change (Hamiltonian.form g 0 (some Λ)).form (Feshbach.energyLift 0 f)
      (cutoffEnergy e he g hg hs Λ : EnergySpace 0) -
    (e : ℂ)*⟪Energy.embedding 0 (Feshbach.energyLift 0 f),
      Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)⟫_ℂ =
    Energy.cutoffSourceLoad g 0 Λ.val (Feshbach.energyLift 0 f) at h
  rw [←cutoff_one_high_decomposition] at h
  simp only [map_add,inner_add_right] at h
  rw [cutoffForm_one_one,cutoffForm_one_high,one_physical_pair,
    Feshbach.high_physical_orthogonal,cutoffSource_one] at h
  simpa only [add_zero] using h

theorem cutoff_high_equation_test (Λ : Analysis.PositiveCutoff) (w : Hamiltonian.HighEnergySpace 0 2) :
    (Hamiltonian.form g 0 (some Λ)).form (w : EnergySpace 0)
        (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0) -
      (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
        Energy.embedding 0 (cutoffHighEnergy e he g hg hs Λ : EnergySpace 0)⟫_ℂ =
      -⟪w,Cutoff.Inverse.coupling g 0 Λ (cutoffOneEnergy e he g hg hs Λ)⟫_ℂ := by
  have h := cutoffEnergy_weak e he g hg hs Λ (highTest 0 w)
  change (Hamiltonian.form g 0 (some Λ)).form (w : EnergySpace 0)
      (cutoffEnergy e he g hg hs Λ : EnergySpace 0) -
    (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
      Energy.embedding 0 (cutoffEnergy e he g hg hs Λ : EnergySpace 0)⟫_ℂ =
    Energy.cutoffSourceLoad g 0 Λ.val (w : EnergySpace 0) at h
  rw [←cutoff_one_high_decomposition] at h
  simp only [map_add,inner_add_right] at h
  have hm := (inner_eq_zero_symm (𝕜 := ℂ)).mpr
    (Feshbach.high_physical_orthogonal 0 (cutoffOneEnergy e he g hg hs Λ) w)
  rw [cutoffForm_high_one,hm,cutoffSource_high] at h
  simp only [zero_add] at h
  linear_combination h

end WeakCoupling.GroundSource

module

public import WeakCoupling.Cutoff.Inverse.SourceAnchors
public import WeakCoupling.Cutoff.Inverse.PhysicalResolvent
public import WeakCoupling.Interaction.VacuumColumn
public import WeakCoupling.Fock.AnnihilationField

/-!
# The cutoff one-particle source

The cutoff coefficient defines an one-particle Hilbert-space source. Its
resolvent image is identified with the solution of the corresponding form-source
equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Source

def cutoffOneParticleSource (g : ℝ) (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighSectorSpace 1 :=
  ⟨Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property), by
    apply (Hamiltonian.highSector_mem_iff 1 _).mpr
    apply lp.ext
    funext m
    rw [Fock.highSectorProjection_apply]
    by_cases hm : 1 ≤ m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,Fock.oneParticleInclusion_apply,
        lp.single_apply_ne 2 1 (Fock.oneParticleCoordinate (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))
          (by omega : m ≠ 1)]⟩

theorem cutoffOneParticleSource_number (g : ℝ) (Λ : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (Fock.numberOneParticleLift (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)) =
      (cutoffOneParticleSource g Λ : Fock.Space) :=
  Fock.numberFormEmbedding_oneParticleLift _

theorem cutoffOneParticleSource_load (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (p : Fock.Momentum) (w : Hamiltonian.HighEnergySpace (-p) 1) :
    Cutoff.Inverse.sourceLoad g (-p) 1 Λ.val w =
      ⟪Hamiltonian.highEnergyEmbedding (-p) 1 w,cutoffOneParticleSource g Λ⟫_ℂ := by
  change Energy.cutoffSourceLoad g (-p) Λ.val (w : EnergySpace (-p)) = _
  rw [Interaction.cutoffFiberSourceLoad_eq_inner]
  have h := congrArg (starRingEnd ℂ)
    (Fock.oneParticleInclusion_pairing (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
      (Energy.embedding (-p) (w : EnergySpace (-p))))
  change ⟪Fock.oneParticleExtraction (Energy.embedding (-p) (w : EnergySpace (-p))),
      Interaction.cutoffFormFactorL2 g Λ.val Λ.property⟫_ℂ =
    ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
      Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)⟫_ℂ
  simpa only [Complex.star_def,inner_conj_symm] using! h.symm

theorem cutoffOneParticleSource_loadRiesz (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (p : Fock.Momentum) :
    Analysis.Forms.loadRiesz (Cutoff.Inverse.sourceLoad g (-p) 1 Λ.val) =
      (Hamiltonian.highEnergyEmbedding (-p) 1).adjoint (cutoffOneParticleSource g Λ) := by
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro w
  rw [cutoffOneParticleSource_load]
  exact ((Hamiltonian.highEnergyEmbedding (-p) 1).adjoint_inner_right w (cutoffOneParticleSource g Λ)).symm

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem cutoffEnergy_eq_physicalLoad (Λ : Analysis.PositiveCutoff) :
    Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ =
      Cutoff.Inverse.energyInverse 1 e p (by norm_num) he g hg hs Λ
        ((Hamiltonian.highEnergyEmbedding (-p) 1).adjoint (cutoffOneParticleSource g Λ)) := by
  rw [←cutoffOneParticleSource_loadRiesz,Cutoff.Inverse.energyInverse_load]
  rfl

theorem cutoffEnergy_physical (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.highEnergyEmbedding (-p) 1 (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ) =
      Cutoff.Inverse.resolvent 1 e p he Λ g hg hs (cutoffOneParticleSource g Λ) := by
  rw [cutoffEnergy_eq_physicalLoad]
  have h := congrArg (fun T : Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1 =>
      T (cutoffOneParticleSource g Λ))
    (Cutoff.Inverse.compressedEnergyInverse_physical 1 e p (by norm_num) he Λ g hg hs)
  exact h

end WeakCoupling.PullThrough.Source

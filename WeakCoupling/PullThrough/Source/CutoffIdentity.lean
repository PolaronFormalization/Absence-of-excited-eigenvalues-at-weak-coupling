module

public import WeakCoupling.PullThrough.Source.CutoffSource
public import WeakCoupling.PullThrough.Operator.GlobalCutoff
public import WeakCoupling.Cutoff.Inverse.Fields

/-!
# Pull-through for the cutoff form source

The regular-source pull-through identity applies to the cutoff one-particle source,
which is an L² vector. This gives the finite-cutoff identity used to approximate the
singular form source.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Source

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def cutoffNumberVector (Λ : Analysis.PositiveCutoff) : Fock.NumberFormSpace :=
  Energy.numberCoordinates (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p))

theorem cutoffNumberVector_graph (Λ : Analysis.PositiveCutoff) :
    cutoffNumberVector e p he g hg hs Λ =
      Fock.Annihilation.numberCoordinates (-p)
        (PullThrough.Operator.cutoffAuxiliaryGraphCoordinate 1 e p (by norm_num) he Λ g hg hs (cutoffOneParticleSource g Λ)) := by
  apply Fock.numberFormEmbedding_injective
  rw [cutoffNumberVector,Energy.numberCoordinates_intertwines,
    Fock.Annihilation.numberCoordinates_embedding,PullThrough.Operator.cutoffAuxiliaryGraphCoordinate_physical]
  exact congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (cutoffEnergy_physical e p he g hg hs Λ)

theorem cutoff_pull_through (Λ : Analysis.PositiveCutoff) :
    ∀ᵐ k ∂volume, Fock.annihilationField (cutoffNumberVector e p he g hg hs Λ) k =
      (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) •
        Cutoff.Inverse.z e (p+k) he Λ g hg hs
          (Fock.vacuum - Energy.embedding (-p)
            (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p))) := by
  let F := Fock.numberOneParticleLift (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
  have hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (0+1) := by
    rw [show Fock.numberFormEmbedding F = (cutoffOneParticleSource g Λ : Fock.Space) from
      cutoffOneParticleSource_number g Λ]
    exact (cutoffOneParticleSource g Λ).property
  have hi : (⟨Fock.numberFormEmbedding F,hF⟩ : Hamiltonian.HighSectorSpace (0+1)) = cutoffOneParticleSource g Λ :=
    Subtype.ext (cutoffOneParticleSource_number g Λ)
  have hpt := PullThrough.Operator.cutoff_global_source_domain 0 e p (by norm_num) he Λ g hg hs F hF
  rw [hi] at hpt
  have hh := congrArg (fun u : Hamiltonian.HighSectorSpace 1 => (u : Fock.Space))
    (cutoffEnergy_physical e p he g hg hs Λ)
  rw [Hamiltonian.highEnergyEmbedding_apply] at hh
  rw [cutoffNumberVector_graph]
  filter_upwards [hpt,Fock.coreAnnihilationField_oneParticle (Interaction.cutoffFormFactorL2 g Λ.val Λ.property),
    Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property] with k hk ha hv
  obtain ⟨q,hq,hout⟩ := hk
  change Fock.annihilationField F k = _ at ha
  rw [ha,hv,←hh,←smul_sub] at hq
  calc
    _ = (Cutoff.Inverse.resolvent 0 e (p+k) he Λ g hg hs q : Fock.Space) := hout
    _ = Cutoff.Inverse.z e (p+k) he Λ g hg hs (q : Fock.Space) :=
      (Cutoff.Inverse.extendedResolvent_on_high 0 e (p+k) he Λ g hg hs q).symm
    _ = _ := by rw [hq,map_smul]

end WeakCoupling.PullThrough.Source

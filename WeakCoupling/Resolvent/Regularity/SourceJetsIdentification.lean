module

public import WeakCoupling.Resolvent.Regularity.SourceJetsBounds
public import WeakCoupling.Symmetry.SourceLoads

/-!
# Identifying the normalized source vector

The normalized Riesz source equals the one-particle L² vector obtained by multiplying the singular coefficient by the inverse weight. The identity follows from absolutely integrable energy-space pairings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Regularity

theorem extraction_auxiliaryPhysicalWeightJet_ae (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (f : Hamiltonian.HighSectorSpace n) :
    Fock.oneParticleExtraction (Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he f : Fock.Space) =ᵐ[volume]
      (fun k => (Resolvent.Weights.auxiliaryInverseWeightJet is n e p 1 (fun _ => k) : ℂ)*
        Fock.oneParticleExtraction (f : Fock.Space) k) := by
  have hm : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm
      (volume : Measure Fock.Momentum) (Fock.sectorMeasure 1) :=
    (measurePreserving_funUnique (volume : Measure Fock.Momentum) (Fin 1)).symm _
  filter_upwards [hm.quasiMeasurePreserving.ae (Symmetry.extraction_physical_representative
      (Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he f : Fock.Space)),
    hm.quasiMeasurePreserving.ae (Symmetry.extraction_physical_representative (f : Fock.Space)),
    hm.quasiMeasurePreserving.ae (Resolvent.Weights.auxiliaryPhysicalWeightJet_ae is n 1 e p he f)] with k hout hin hjet
  simp only [smul_eq_mul] at hjet
  exact hout.symm.trans (hjet.symm.trans (congrArg
    (fun z : ℂ => (Resolvent.Weights.auxiliaryInverseWeightJet is n e p 1 (fun _ => k) : ℂ)*z) hin))

def sourceJetHigh (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace 1 :=
  ⟨Fock.oneParticleInclusion (sourceJetL2 is g e p he),by
    apply (Hamiltonian.highSector_mem_iff 1 _).mpr
    apply lp.ext
    funext m
    rw [Fock.highSectorProjection_apply]
    by_cases hm : 1 ≤ m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,Fock.oneParticleInclusion_apply,
        lp.single_apply_ne 2 1 (Fock.oneParticleCoordinate (sourceJetL2 is g e p he)) (by omega : m ≠ 1)]⟩

theorem sourceJetHigh_norm (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    ‖sourceJetHigh is g e p he‖ = ‖sourceJetL2 is g e p he‖ :=
  Fock.oneParticleInclusion_norm _

theorem normalizedSource_eq_sourceJetHigh (g e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    normalizedSource g e p he.2 = sourceJetHigh [] g e p he.2 := by
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro f
  change Energy.sourceLoad g (-p) (Resolvent.Auxiliary.energyLift 1 e p he.2 f) =
    ⟪(f : Fock.Space),Fock.oneParticleInclusion (sourceJetL2 [] g e p he.2)⟫_ℂ
  rw [Energy.sourceLoad_integral,Resolvent.Auxiliary.energyLift_physical 1 e p (by norm_num) he]
  have hp := Fock.oneParticleInclusion.adjoint_inner_left (sourceJetL2 [] g e p he.2)
    (f : Fock.Space)
  rw [Fock.oneParticleInclusion_adjoint] at hp
  rw [← hp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [extraction_auxiliaryPhysicalWeightJet_ae [] 1 e p he.2 f,
    sourceJetL2_ae [] g e p he.2] with k hG hz
  simp only [Resolvent.Weights.auxiliaryPhysicalWeightJet_nil] at hG
  rw [hG,hz]
  simp only [sourceJetFunction,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

end WeakCoupling.Resolvent.Regularity

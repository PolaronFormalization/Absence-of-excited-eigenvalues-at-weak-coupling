module

public import WeakCoupling.Feshbach.OneParticleSector
public import WeakCoupling.Interaction.Bounds.EnergyIdentity

/-!
# One Particle Kinetic

The one-particle kinetic term is the Fock momentum multiplier restricted through the
canonical one-particle isometry.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def kineticNorm (P : Fock.Momentum) (f : Energy.OneParticleSpace P) : ℝ :=
  Interaction.Bounds.energyKineticNorm P (energyLift P f)

theorem numberExpectation_onePhonon (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Interaction.Sectors.energyNumberExpectation P (energyLift P f) = ‖Energy.oneParticleEmbedding P f‖^2 := by
  unfold Interaction.Sectors.energyNumberExpectation
  rw [Fock.numberFormRoot_norm,Energy.numberCoordinates_intertwines,energyLift_physical,
    Fock.oneParticleInclusion_apply]
  rw [tsum_eq_single 1]
  · simp only [lp.single_apply_self,Nat.cast_one,one_mul,LinearIsometryEquiv.norm_map]
  · intro m hm
    simp only [lp.single_apply_ne 2 1 _ hm,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero]

theorem kineticNorm_identity (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    ‖f‖^2 = ‖Energy.oneParticleEmbedding P f‖^2 + kineticNorm P f ^ 2 := by
  have hk := Interaction.Bounds.energyKineticNorm_number_identity P (energyLift P f)
  change kineticNorm P f ^ 2 + Interaction.Sectors.energyNumberExpectation P (energyLift P f) =
    Energy.freeEnergy P (Energy.embedding P (energyLift P f)) at hk
  rw [numberExpectation_onePhonon,energyLift_physical] at hk
  have hn := Energy.embedding_norm_identity P (energyLift P f)
  rw [energyLift_norm_sq,energyLift_physical,Fock.oneParticleInclusion_norm] at hn
  linarith

/-- On the one-phonon sector, the momentum multiplier acts as `(k-P)ₐ`. -/
theorem kineticComponent_ae (P : Fock.Momentum) (a : Fin 3) (f : Energy.OneParticleSpace P) :
    (fun K : Fock.Configuration 1 => (((K 0-P) a : ℝ) : ℂ) • Energy.oneParticleEmbedding P f (K 0)) =ᵐ[Fock.sectorMeasure 1]
      Energy.physicalSector 1 (Interaction.Bounds.energyKineticComponent P a (energyLift P f) 1) := by
  have hk := Interaction.Bounds.energyKineticComponent_ae P a (energyLift P f) 1
  rw [energyLift_physical] at hk
  have hf := Symmetry.extraction_physical_representative (Fock.oneParticleInclusion (Energy.oneParticleEmbedding P f))
  rw [Fock.oneParticleExtraction_inclusion] at hf
  filter_upwards [hk,hf] with K hK hfK
  rw [← hK,hfK]
  simp only [Interaction.Bounds.energyKineticSymbol,Fock.sectorMomentum,Fin.sum_univ_one,WithLp.ofLp_sub,Pi.sub_apply]

end WeakCoupling.Feshbach

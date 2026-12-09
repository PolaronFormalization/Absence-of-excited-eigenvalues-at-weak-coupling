module

public import WeakCoupling.Fock.Coupling.TwoParticle
public import WeakCoupling.Fock.Commutators.FiniteGraphs
public import WeakCoupling.Interaction.Vacuum

/-!
# The two-particle creation source

Creation from a one-particle vector gives a two-particle vector in the number domain. Applying its annihilation field yields the exact two-term symmetric formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem oneToHighMap_lowProjection (v f : Fock.OneParticleSpace) :
    _root_.Fock.cutoff 2 (Fock.Coupling.oneToHigh v f : Fock.Space) = (Fock.Coupling.oneToHigh v f : Fock.Space) := by
  apply Fock.Commutators.cutoff_eq_of_bound
  intro n hn
  rw [Fock.Coupling.oneToHigh_physical,lp.single_apply_ne _ _ _ (show n ≠ 2 by omega)]

def oneToHighNumberMap (v : Fock.OneParticleSpace) : Fock.OneParticleSpace →L[ℂ] Fock.NumberFormSpace :=
  (Fock.Commutators.finiteRootLift 2).comp ((Hamiltonian.HighSectorSpace 2).subtypeL.comp (Fock.Coupling.oneToHigh v))

theorem oneToHighNumberMap_physical (v f : Fock.OneParticleSpace) :
    Fock.numberFormEmbedding (oneToHighNumberMap v f) = (Fock.Coupling.oneToHigh v f : Fock.Space) := by
  change Fock.numberFormEmbedding (Fock.Commutators.finiteRootLift 2 (Fock.Coupling.oneToHigh v f : Fock.Space)) = _
  rw [Fock.Commutators.finiteRootLift_embedding,oneToHighMap_lowProjection]

theorem oneToHighNumberMap_high (v f : Fock.OneParticleSpace) :
    Fock.numberFormEmbedding (oneToHighNumberMap v f) ∈ Hamiltonian.HighSectorSpace 2 := by
  rw [oneToHighNumberMap_physical]
  exact (Fock.Coupling.oneToHigh v f).property

theorem finiteRootLift_oneParticle (f : Fock.OneParticleSpace) :
    Fock.Commutators.finiteRootLift 1 (Fock.oneParticleInclusion f) = Fock.numberOneParticleLift f := by
  apply Fock.numberFormEmbedding_injective
  rw [Fock.Commutators.finiteRootLift_embedding,Fock.numberFormEmbedding_oneParticleLift]
  apply Fock.Commutators.cutoff_eq_of_bound
  intro n hn
  rw [Fock.oneParticleInclusion_apply,lp.single_apply_ne _ _ _ (show n ≠ 1 by omega)]

theorem finiteCreationMap_oneParticle (v f : Fock.OneParticleSpace) :
    Fock.Commutators.finiteCreationMap 1 v (Fock.oneParticleInclusion f) = (Fock.Coupling.oneToHigh v f : Fock.Space) := by
  change Fock.Field.creationRestriction v (Fock.Commutators.finiteRootLift 1 (Fock.oneParticleInclusion f)) = _
  rw [finiteRootLift_oneParticle,← Fock.Coupling.oneToHigh_eq_creation]

theorem finiteRootLift_vacuumCore : Fock.Commutators.finiteRootLift 1 Fock.vacuum = Fock.Core.numberLift Interaction.vacuumCore := by
  apply Fock.numberFormEmbedding_injective
  rw [Fock.Commutators.finiteRootLift_embedding,Fock.Core.numberLift_embedding]
  change _root_.Fock.cutoff 1 Fock.vacuum = Fock.vacuum
  apply Fock.Commutators.cutoff_eq_of_bound
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact Fock.vacuum_succ n

theorem finiteCreationMap_vacuum (v : Fock.OneParticleSpace) :
    Fock.Commutators.finiteCreationMap 1 v Fock.vacuum = Fock.oneParticleInclusion v := by
  change Fock.Field.creationRestriction v (Fock.Commutators.finiteRootLift 1 Fock.vacuum) = _
  rw [finiteRootLift_vacuumCore,Interaction.creationRestriction_vacuum]

theorem annihilationField_oneToHighMap (v f : Fock.OneParticleSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (oneToHighNumberMap v f) k =
        f k • Fock.oneParticleInclusion v + v k • Fock.oneParticleInclusion f := by
  have h := Fock.Commutators.finite_creation_field_commutator 1 v (Fock.oneParticleInclusion f)
  have hlow : _root_.Fock.cutoff 1 (Fock.oneParticleInclusion f) = Fock.oneParticleInclusion f := by
    have he := congrArg Fock.numberFormEmbedding (finiteRootLift_oneParticle f)
    rw [Fock.Commutators.finiteRootLift_embedding,Fock.numberFormEmbedding_oneParticleLift] at he
    exact he
  have hnumber : Fock.Commutators.finiteRootLift 2 (Fock.Commutators.finiteCreationMap 1 v (Fock.oneParticleInclusion f)) =
      oneToHighNumberMap v f := by
    rw [finiteCreationMap_oneParticle]
    rfl
  filter_upwards [h,Fock.annihilationField_oneParticle_ae f] with k hc hf
  have he := hc.2
  rw [hnumber,finiteRootLift_oneParticle,hf,map_smul,finiteCreationMap_vacuum,hlow] at he
  exact he

end WeakCoupling.Kernel.Construction

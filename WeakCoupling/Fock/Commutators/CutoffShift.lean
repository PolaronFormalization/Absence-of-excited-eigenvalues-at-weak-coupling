module

public import WeakCoupling.Fock.Commutators.CutoffCore
public import WeakCoupling.Fock.Commutators.Creation
public import WeakCoupling.Fock.Commutators.FiniteGraphs

/-!
# Field commutators on the bounded-momentum core

Core-preserving creation and annihilation actions agree with their maximal operator
graphs. The field commutation identities can consequently be evaluated on core vectors
and their almost-everywhere annihilation sections.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem creationRestriction_core_graph (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    ((u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u)) ∈ (Fock.smearedCreation f).graph := by
  have h := (Fock.smearedCreation f).mem_graph
    (Fock.smearedCreationRootInput f (Fock.numberFormRootInput (Fock.Core.numberLift u)))
  change (Fock.numberFormEmbedding (Fock.Core.numberLift u),Fock.Field.creationRestriction f (Fock.Core.numberLift u)) ∈ _ at h
  rwa [Fock.Core.numberLift_embedding] at h

theorem annihilationRestriction_core_graph (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    ((u : Fock.Space),Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)) ∈ (Fock.smearedAnnihilation f).graph := by
  have h := (Fock.smearedAnnihilation f).mem_graph
    (Fock.smearedAnnihilationRootInput f (Fock.numberFormRootInput (Fock.Core.numberLift u)))
  change (Fock.numberFormEmbedding (Fock.Core.numberLift u),Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)) ∈ _ at h
  rwa [Fock.Core.numberLift_embedding] at h

theorem core_field_creation_CCR (S : ℕ) (hS : 1 ≤ S) (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ q : Fock.Core.domain,
      (q : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k →
      Fock.annihilationField (Fock.Core.numberLift (coreCreationAction S hS f hf u)) k =
        Fock.Field.creationRestriction f (Fock.Core.numberLift q) + f k • (u : Fock.Space) := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := Fock.Core.domain_support u
  have hcut : _root_.Fock.cutoff M (u : Fock.Space) = (u : Fock.Space) :=
    cutoff_eq_of_bound M _ hfinite
  have hbase : finiteRootLift M (u : Fock.Space) = Fock.Core.numberLift u := by
    apply Fock.numberFormEmbedding_injective
    rw [finiteRootLift_embedding,Fock.Core.numberLift_embedding]
    exact hcut
  have hcreate : finiteCreationMap M f (u : Fock.Space) = Fock.Field.creationRestriction f (Fock.Core.numberLift u) := by
    change Fock.Field.creationRestriction f (finiteRootLift M (u : Fock.Space)) = _
    rw [hbase]
  have houtput : finiteRootLift (M+1) (finiteCreationMap M f (u : Fock.Space)) =
      Fock.Core.numberLift (coreCreationAction S hS f hf u) := by
    apply Fock.numberFormEmbedding_injective
    rw [finiteRootLift_embedding,Fock.Core.numberLift_embedding]
    change _root_.Fock.cutoff (M+1) (finiteCreationMap M f (u : Fock.Space)) =
      Fock.Field.creationRestriction f (Fock.Core.numberLift u)
    rw [← hcreate]
    exact finiteCreationMap_cutoff M f (u : Fock.Space)
  have h := finite_creation_field_commutator M f (u : Fock.Space)
  rw [hbase,houtput,hcut] at h
  filter_upwards [h] with k hk
  intro q hq
  have he := (Fock.smearedCreation f).mem_graph_snd_inj hk.1
    (creationRestriction_core_graph f q) hq.symm
  exact hk.2.trans (congrArg (fun z : Fock.Space => z + f k • (u : Fock.Space)) he)

theorem core_field_annihilation_CCR (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ q : Fock.Core.domain,
      (q : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k →
      Fock.annihilationField (Fock.Core.numberLift (coreAnnihilationAction f u)) k =
        Fock.Field.annihilationRestriction f (Fock.Core.numberLift q) := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := Fock.Core.domain_support u
  have hbase : finiteRootLift M (u : Fock.Space) = Fock.Core.numberLift u := by
    apply Fock.numberFormEmbedding_injective
    rw [finiteRootLift_embedding,Fock.Core.numberLift_embedding]
    exact cutoff_eq_of_bound M _ hfinite
  have hannihilate : finiteAnnihilationMap M f (u : Fock.Space) =
      Fock.Field.annihilationRestriction f (Fock.Core.numberLift u) := by
    change Fock.Field.annihilationRestriction f (finiteRootLift M (u : Fock.Space)) = _
    rw [hbase]
  have houtput : finiteRootLift M (finiteAnnihilationMap M f (u : Fock.Space)) =
      Fock.Core.numberLift (coreAnnihilationAction f u) := by
    apply Fock.numberFormEmbedding_injective
    rw [finiteRootLift_embedding,Fock.Core.numberLift_embedding]
    change _root_.Fock.cutoff M (finiteAnnihilationMap M f (u : Fock.Space)) =
      Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)
    rw [← hannihilate]
    exact finiteAnnihilationMap_cutoff M f (u : Fock.Space)
  have h := finite_annihilation_field_commutator M f (u : Fock.Space)
  rw [hbase,houtput] at h
  filter_upwards [h] with k hk
  intro q hq
  have he := (Fock.smearedAnnihilation f).mem_graph_snd_inj hk.1
    (annihilationRestriction_core_graph f q) hq.symm
  exact hk.2.trans he

end WeakCoupling.Fock.Commutators

module

public import WeakCoupling.Fock.Commutators.CCR
public import WeakCoupling.Fock.Commutators.CoreSlices

/-!
# Commutation identities for the maximal smeared operators

The bounded particle-cutoff formulas agree with the maximal smeared creation and
annihilation operators on almost every section. Every finite-sector vector is covered by
one of these cutoff lifts.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem cutoff_eq_of_bound (M : ℕ) (u : Fock.Space)
    (hu : ∀ n, M < n → u n = 0) : _root_.Fock.cutoff M u = u := by
  apply lp.ext
  funext n
  change lp.truncation Fock.Sector M u n = _
  rw [lp.truncation_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,hu n (lt_of_not_ge hn)]

theorem finiteRootLift_field_bound (M : ℕ) (u : Fock.Space) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n, M < n →
      (Fock.annihilationField (finiteRootLift M u) k) n = 0 := by
  apply annihilationField_finite_bound_ae
  intro n hn
  rw [finiteRootLift_embedding]
  change lp.truncation Fock.Sector M u n = 0
  rw [lp.truncation_apply,ite_eq_right (not_le.mpr hn)]

theorem finite_creation_field_commutator (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (finiteRootLift M u) k,
        finiteCreationMap M f (Fock.annihilationField (finiteRootLift M u) k)) ∈
          (Fock.smearedCreation f).graph ∧
      Fock.annihilationField (finiteRootLift (M+1) (finiteCreationMap M f u)) k =
        finiteCreationMap M f (Fock.annihilationField (finiteRootLift M u) k) +
          f k • _root_.Fock.cutoff M u := by
  filter_upwards [finiteRootLift_field_bound M u,
    Analysis.L2.amplify_ae volume (finiteCreationMap M f) (Fock.annihilationField (finiteRootLift M u)),
    Analysis.L2.tensorEmbedding_ae volume f (_root_.Fock.cutoff M u),
    Lp.coeFn_add
      (Analysis.L2.amplify volume (finiteCreationMap M f) (Fock.annihilationField (finiteRootLift M u)))
      (Analysis.L2.tensorEmbedding volume f (_root_.Fock.cutoff M u))] with k hbound hamp htensor hadd
  constructor
  · have hg := finiteCreationMap_graph M f (Fock.annihilationField (finiteRootLift M u) k)
    rwa [cutoff_eq_of_bound M _ hbound] at hg
  · have he := congrArg (fun q : Lp Fock.Space 2 (volume : Measure Fock.Momentum) => q k)
      (finite_field_creation_CCR M f u)
    simp only [Pi.add_apply] at hadd
    rw [hadd,hamp,htensor] at he
    exact he

theorem finite_annihilation_field_commutator (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (finiteRootLift M u) k,
        finiteAnnihilationMap M f (Fock.annihilationField (finiteRootLift M u) k)) ∈
          (Fock.smearedAnnihilation f).graph ∧
      Fock.annihilationField (finiteRootLift M (finiteAnnihilationMap M f u)) k =
        finiteAnnihilationMap M f (Fock.annihilationField (finiteRootLift M u) k) := by
  filter_upwards [finiteRootLift_field_bound M u,
    Analysis.L2.amplify_ae volume (finiteAnnihilationMap M f) (Fock.annihilationField (finiteRootLift M u))]
      with k hbound hamp
  constructor
  · have hg := finiteAnnihilationMap_graph M f (Fock.annihilationField (finiteRootLift M u) k)
    rwa [cutoff_eq_of_bound M _ hbound] at hg
  · have he := congrArg (fun q : Lp Fock.Space 2 (volume : Measure Fock.Momentum) => q k)
      (finite_field_annihilation_CCR M f u)
    exact he.trans hamp

/-- Every finite-sector input has one of the exact cutoff lifts above. -/
theorem finiteNumberLift_eq_some_cutoff (u : Analysis.HilbertSum.finiteSectorDomain Fock.Sector) :
    ∃ M : ℕ, finiteRootLift M (u : Fock.Space) = finiteNumberLift u := by
  obtain ⟨M,hM⟩ := (Analysis.HilbertSum.finiteSectorDomain_iff Fock.Sector (u : Fock.Space)).mp u.property
  refine ⟨M,?_⟩
  apply Fock.numberFormEmbedding_injective
  rw [finiteRootLift_embedding,finiteNumberLift_embedding]
  exact cutoff_eq_of_bound M _ hM

end WeakCoupling.Fock.Commutators

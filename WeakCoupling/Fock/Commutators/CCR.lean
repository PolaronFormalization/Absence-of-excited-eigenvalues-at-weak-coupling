module

public import WeakCoupling.Fock.Commutators.FiniteOperators

/-!
# Commutation relations with particle cutoffs

The bounded cutoff creation and annihilation maps have the expected maximal-operator
graphs and sector actions. Their mixed and annihilation commutators give the
corresponding identities for the momentum-dependent annihilation field.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem finiteCreationMap_graph (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    (_root_.Fock.cutoff M u,finiteCreationMap M f u) ∈ (Fock.smearedCreation f).graph := by
  have h := (Fock.smearedCreation f).mem_graph
    (Fock.smearedCreationRootInput f (Fock.numberFormRootInput (finiteRootLift M u)))
  change (Fock.numberFormEmbedding (finiteRootLift M u),finiteCreationMap M f u) ∈ _ at h
  rwa [finiteRootLift_embedding] at h

theorem finiteAnnihilationMap_graph (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    (_root_.Fock.cutoff M u,finiteAnnihilationMap M f u) ∈ (Fock.smearedAnnihilation f).graph := by
  have h := (Fock.smearedAnnihilation f).mem_graph
    (Fock.smearedAnnihilationRootInput f (Fock.numberFormRootInput (finiteRootLift M u)))
  change (Fock.numberFormEmbedding (finiteRootLift M u),finiteAnnihilationMap M f u) ∈ _ at h
  rwa [finiteRootLift_embedding] at h

theorem finiteCreationMap_succ (M n : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    finiteCreationMap M f u (n+1) =
      Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        (_root_.Fock.cutoff M u n) := by
  change Fock.Field.creationRestriction f (finiteRootLift M u) (n+1) = _
  rw [Fock.Field.creationRestriction_apply, Fock.smearedCreation_succ]
  change Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
    (Fock.numberFormEmbedding (finiteRootLift M u) n) = _
  rw [finiteRootLift_embedding]

theorem finiteAnnihilationMap_apply (M n : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    finiteAnnihilationMap M f u n =
      Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        (_root_.Fock.cutoff M u (n+1)) := by
  change Fock.Field.annihilationRestriction f (finiteRootLift M u) n = _
  rw [Fock.Field.annihilationRestriction_apply, Fock.smearedAnnihilation_apply]
  change Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
    (Fock.numberFormEmbedding (finiteRootLift M u) (n+1)) = _
  rw [finiteRootLift_embedding]

theorem finiteCreationMap_cutoff (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    _root_.Fock.cutoff (M+1) (finiteCreationMap M f u) = finiteCreationMap M f u := by
  apply lp.ext
  funext n
  change lp.truncation Fock.Sector (M+1) (finiteCreationMap M f u) n = _
  rw [lp.truncation_apply]
  by_cases hn : n ≤ M+1
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]
    cases n with
    | zero => omega
    | succ n =>
      rw [finiteCreationMap_succ]
      change 0 = Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        (lp.truncation Fock.Sector M u n)
      rw [lp.truncation_apply, ite_eq_right (by omega), map_zero]

theorem finiteAnnihilationMap_cutoff (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    _root_.Fock.cutoff M (finiteAnnihilationMap M f u) = finiteAnnihilationMap M f u := by
  apply lp.ext
  funext n
  change lp.truncation Fock.Sector M (finiteAnnihilationMap M f u) n = _
  rw [lp.truncation_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, finiteAnnihilationMap_apply]
    change 0 = Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
      (lp.truncation Fock.Sector M u (n+1))
    rw [lp.truncation_apply, ite_eq_right (by omega), map_zero]

theorem finite_maps_mixed_CCR (M : ℕ) (f g : Fock.OneParticleSpace) (u : Fock.Space) :
    finiteAnnihilationMap (M+1) g (finiteCreationMap M f u) =
      finiteCreationMap M f (finiteAnnihilationMap M g u) + ⟪g,f⟫_ℂ • _root_.Fock.cutoff M u := by
  let x : Fock.number.domain :=
    ⟨_root_.Fock.cutoff M u,Analysis.HilbertSum.scalarDiagonal_cutoff_mem Fock.Sector (fun n => (n : ℝ)) M u⟩
  obtain ⟨c,a,ac,ca,hc,ha,hac,hca,he⟩ := Fock.ordinaryCCR_mixed_graphs g f x
  have hc' := (Fock.smearedCreation f).mem_graph_snd_inj hc (finiteCreationMap_graph M f u) rfl
  have ha' := (Fock.smearedAnnihilation g).mem_graph_snd_inj ha (finiteAnnihilationMap_graph M g u) rfl
  subst c
  subst a
  have hac' := (Fock.smearedAnnihilation g).mem_graph_snd_inj hac
    (finiteAnnihilationMap_graph (M+1) g (finiteCreationMap M f u))
    (finiteCreationMap_cutoff M f u).symm
  have hca' := (Fock.smearedCreation f).mem_graph_snd_inj hca
    (finiteCreationMap_graph M f (finiteAnnihilationMap M g u))
    (finiteAnnihilationMap_cutoff M g u).symm
  rw [hac', hca'] at he
  have hresult : finiteAnnihilationMap (M+1) g (finiteCreationMap M f u) =
      ⟪g,f⟫_ℂ • _root_.Fock.cutoff M u + finiteCreationMap M f (finiteAnnihilationMap M g u) :=
    sub_eq_iff_eq_add.mp he
  exact hresult.trans (add_comm _ _)

theorem finite_maps_annihilation_CCR (M : ℕ) (f g : Fock.OneParticleSpace) (u : Fock.Space) :
    finiteAnnihilationMap M g (finiteAnnihilationMap M f u) =
      finiteAnnihilationMap M f (finiteAnnihilationMap M g u) := by
  let x : Fock.number.domain :=
    ⟨_root_.Fock.cutoff M u,Analysis.HilbertSum.scalarDiagonal_cutoff_mem Fock.Sector (fun n => (n : ℝ)) M u⟩
  obtain ⟨a,b,ab,ba,ha,hb,hab,hba,he⟩ := Fock.ordinaryCCR_annihilation_graphs g f x
  have ha' := (Fock.smearedAnnihilation f).mem_graph_snd_inj ha (finiteAnnihilationMap_graph M f u) rfl
  have hb' := (Fock.smearedAnnihilation g).mem_graph_snd_inj hb (finiteAnnihilationMap_graph M g u) rfl
  subst a
  subst b
  have hab' := (Fock.smearedAnnihilation g).mem_graph_snd_inj hab
    (finiteAnnihilationMap_graph M g (finiteAnnihilationMap M f u))
    (finiteAnnihilationMap_cutoff M f u).symm
  have hba' := (Fock.smearedAnnihilation f).mem_graph_snd_inj hba
    (finiteAnnihilationMap_graph M f (finiteAnnihilationMap M g u))
    (finiteAnnihilationMap_cutoff M g u).symm
  exact hab'.symm.trans (he.trans hba')

theorem finite_field_creation_CCR (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    Fock.annihilationField (finiteRootLift (M+1) (finiteCreationMap M f u)) =
      Analysis.L2.amplify volume (finiteCreationMap M f) (Fock.annihilationField (finiteRootLift M u)) +
        Analysis.L2.tensorEmbedding volume f (_root_.Fock.cutoff M u) := by
  apply fockField_ext_of_contractions
  intro g
  rw [map_add, ← Fock.Field.contraction_natural, Fock.Field.contraction_tensor]
  rw [← Fock.Field.annihilationRestriction_eq_contraction, ← Fock.Field.annihilationRestriction_eq_contraction]
  exact finite_maps_mixed_CCR M f g u

theorem finite_field_annihilation_CCR (M : ℕ) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    Fock.annihilationField (finiteRootLift M (finiteAnnihilationMap M f u)) =
      Analysis.L2.amplify volume (finiteAnnihilationMap M f) (Fock.annihilationField (finiteRootLift M u)) := by
  apply fockField_ext_of_contractions
  intro g
  rw [← Fock.Field.contraction_natural, ← Fock.Field.annihilationRestriction_eq_contraction,
    ← Fock.Field.annihilationRestriction_eq_contraction]
  exact finite_maps_annihilation_CCR M f g u

end WeakCoupling.Fock.Commutators

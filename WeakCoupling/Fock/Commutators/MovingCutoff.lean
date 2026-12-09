module

public import WeakCoupling.Fock.Commutators.CutoffShift
public import WeakCoupling.Fock.Commutators.CoreSlices

/-!
# Pulling annihilation through the cutoff Hamiltonian

The free pull-through relation and field commutators combine into the cutoff Hamiltonian
identity. The resulting Bochner field proves that the annihilation sections lie in the
shifted moving-cutoff operator domain almost everywhere.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem cutoffCore_decomposition (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (S : ℕ) (hS : 1 ≤ S)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → Interaction.cutoffFormFactorL2 g Λ.val Λ.property k = 0)
    (u : Fock.Core.domain) :
    coreCutoffActionCore g P Λ u = coreFreeActionCore P u +
      coreAnnihilationAction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u +
        coreCreationAction S hS (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) hf u := by
  apply Subtype.ext
  change coreFreeAction P u +
      (Fock.Field.annihilationRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u) +
        Fock.Field.creationRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u)) =
    (coreFreeAction P u + Fock.Field.annihilationRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u)) +
      Fock.Field.creationRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u)
  abel

theorem cutoffField_decomposition_ae (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (S : ℕ) (hS : 1 ≤ S)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → Interaction.cutoffFormFactorL2 g Λ.val Λ.property k = 0)
    (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) k =
        (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k +
          Fock.annihilationField (Fock.Core.numberLift (coreAnnihilationAction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u)) k) +
          Fock.annihilationField (Fock.Core.numberLift (coreCreationAction S hS (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) hf u)) k := by
  have he : Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) =
      (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) +
        Fock.annihilationField (Fock.Core.numberLift (coreAnnihilationAction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u))) +
        Fock.annihilationField (Fock.Core.numberLift (coreCreationAction S hS (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) hf u)) := by
    rw [cutoffCore_decomposition g P Λ S hS hf u]
    simp only [map_add]
  filter_upwards [Lp.coeFn_add
    (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) +
      Fock.annihilationField (Fock.Core.numberLift (coreAnnihilationAction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u)))
    (Fock.annihilationField (Fock.Core.numberLift (coreCreationAction S hS (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) hf u))),
    Lp.coeFn_add (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)))
      (Fock.annihilationField (Fock.Core.numberLift (coreAnnihilationAction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u)))]
      with k houter hinner
  have hk := congrArg (fun z : Lp Fock.Space 2 (volume : Measure Fock.Momentum) => z k) he
  simp only [Pi.add_apply] at houter hinner
  exact hk.trans (houter.trans (congrArg
    (fun z : Fock.Space => z + Fock.annihilationField
      (Fock.Core.numberLift (coreCreationAction S hS (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) hf u)) k) hinner))

def cutoffShiftField (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain) :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) - Fock.annihilationField (Fock.Core.numberLift u) -
    Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)

theorem cutoffShiftField_ae (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), cutoffShiftField g P Λ u k =
      Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) k -
        Fock.annihilationField (Fock.Core.numberLift u) k - Interaction.cutoffFormFactorL2 g Λ.val Λ.property k • (u : Fock.Space) := by
  filter_upwards [Lp.coeFn_sub
    (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) - Fock.annihilationField (Fock.Core.numberLift u))
    (Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)),
    Lp.coeFn_sub (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)))
      (Fock.annihilationField (Fock.Core.numberLift u)),
    Analysis.L2.tensorEmbedding_ae volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)]
      with k houter hinner htensor
  have he : cutoffShiftField g P Λ u k =
      (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) - Fock.annihilationField (Fock.Core.numberLift u)) k -
        Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space) k := houter
  simp only [Pi.sub_apply] at hinner
  rw [hinner,htensor] at he
  exact he

theorem cutoffShiftField_graph (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,cutoffShiftField g P Λ u k) ∈
        (Hamiltonian.cutoff g (P-k) Λ).graph := by
  obtain ⟨S,hS⟩ := exists_nat_ge (max 1 Λ.val)
  have hSpos : 1 ≤ S := by exact_mod_cast ((le_max_left 1 Λ.val).trans hS)
  let f := Interaction.cutoffFormFactorL2 g Λ.val Λ.property
  have hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0 := cutoffFormFactorL2_support_nat g Λ S hS
  filter_upwards [annihilationField_core_ae u,annihilationField_free_graph P u,
    core_field_annihilation_CCR f u,core_field_creation_CCR S hSpos f hf u,
    cutoffField_decomposition_ae g P Λ S hSpos hf u,cutoffShiftField_ae g P Λ u]
      with k hcore hfree hann hcre hdecomp houtput
  let q : Fock.Core.domain := ⟨Fock.annihilationField (Fock.Core.numberLift u) k,hcore⟩
  have hq : (q : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k := rfl
  have ha := hann q hq
  have hc := hcre q hq
  have hfreeAction := (Energy.freeOperator (P-k)).mem_graph_snd_inj hfree
    ((Energy.freeOperator (P-k)).mem_graph (coreFreeInput (P-k) q)) hq.symm
  have hout : cutoffShiftField g P Λ u k = coreCutoffAction g (P-k) Λ q := by
    rw [houtput,hdecomp,ha,hc]
    change ((Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k +
      Fock.Field.annihilationRestriction f (Fock.Core.numberLift q)) +
        (Fock.Field.creationRestriction f (Fock.Core.numberLift q) + f k • (u : Fock.Space))) -
          Fock.annihilationField (Fock.Core.numberLift u) k - f k • (u : Fock.Space) =
      coreFreeAction (P-k) q + (Fock.Field.annihilationRestriction f (Fock.Core.numberLift q) + Fock.Field.creationRestriction f (Fock.Core.numberLift q))
    calc
      _ = (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k - Fock.annihilationField (Fock.Core.numberLift u) k) +
          (Fock.Field.annihilationRestriction f (Fock.Core.numberLift q) + Fock.Field.creationRestriction f (Fock.Core.numberLift q)) := by abel
      _ = _ := congrArg (fun z : Fock.Space => z +
        (Fock.Field.annihilationRestriction f (Fock.Core.numberLift q) + Fock.Field.creationRestriction f (Fock.Core.numberLift q))) hfreeAction
  have hg := cutoffHamiltonian_core_graph g (P-k) Λ q
  rwa [hq,← hout] at hg

theorem annihilationField_movingCutoff_domain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift u) k ∈ (Hamiltonian.cutoff g (P-k) Λ).domain := by
  filter_upwards [cutoffShiftField_graph g P Λ u] with k hk
  exact (Hamiltonian.cutoff g (P-k) Λ).mem_domain_of_mem_graph hk

end WeakCoupling.Fock.Commutators

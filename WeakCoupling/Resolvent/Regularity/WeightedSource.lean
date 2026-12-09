module

public import WeakCoupling.Resolvent.Regularity.SourceEnergy
public import WeakCoupling.Resolvent.Regularity.SourceJetsIdentification

/-!
# Weighted bounds for the source solution

The physical source solution belongs to the high-particle sector. Its energy-space norm has a uniform bound linear in the coupling magnitude.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

theorem groundSourceVector_mem_high (g e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    Resolvent.Auxiliary.groundSourceVector e p he g hg hs ∈ Hamiltonian.HighSectorSpace 1 := by
  change (Hamiltonian.highEnergyEmbedding (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs) : Fock.Space) ∈ _
  exact (Hamiltonian.highEnergyEmbedding (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)).property

theorem groundSourceWeighted_uniform_linear : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2),
      ‖groundSourceWeighted g e p he hg hs‖ ≤ C*|g| := by
  obtain ⟨Cz,hCz,hz⟩ := sourceJets_uniform_bound
  refine ⟨2*Cz,by positivity,?_⟩
  intro g e p he hg hs
  have hZ : ‖normalizedSource g e p he.2‖ ≤ Cz*|g| := by
    rw [normalizedSource_eq_sourceJetHigh g e p he,sourceJetHigh_norm]
    simpa only [List.length_nil,Analysis.WeightCalculus.scalarDerivativeCoefficientBound,one_mul] using! hz [] g e p he.2
  calc
    _ ≤ 2*‖normalizedSource g e p he.2‖ := groundSourceWeighted_norm_le g e p he hg hs
    _ ≤ 2*(Cz*|g|) := mul_le_mul_of_nonneg_left hZ (by norm_num)
    _ = _ := by ring

end WeakCoupling.Resolvent.Regularity

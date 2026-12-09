module

public import WeakCoupling.Fock.Coupling.NumberPairing

/-!
# The coupling adjoint on the physical number form domain

Every vector in the square-root number domain has a unique lift to the number form
space. The adjoint coupling formula then applies directly to a physical high-sector
vector in that domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Coupling

def numberLift (u : (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain) : Fock.NumberFormSpace :=
  Classical.choose (Fock.numberFormEmbedding_range.symm.subset u.property)

theorem numberLift_embedding
    (u : (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain) :
    Fock.numberFormEmbedding (numberLift u) = (u : Fock.Space) :=
  Classical.choose_spec (Fock.numberFormEmbedding_range.symm.subset u.property)

theorem numberLift_unique
    (u : (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain)
    (x : Fock.NumberFormSpace) (hx : Fock.numberFormEmbedding x = (u : Fock.Space)) :
    x = numberLift u :=
  Fock.numberFormEmbedding_injective (hx.trans (numberLift_embedding u).symm)

theorem highToOne_numberDomain_ae (v : Fock.OneParticleSpace) (z : Hamiltonian.HighSectorSpace 2)
    (hz : (z : Fock.Space) ∈ (Analysis.HilbertSum.numberPower Fock.Sector (1/2)).domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), highToOne v z k =
      ⟪Fock.oneParticleInclusion v,Fock.annihilationField (numberLift ⟨(z : Fock.Space),hz⟩) k⟫_ℂ :=
  highToOne_numberField_ae v (numberLift ⟨(z : Fock.Space),hz⟩) z
    (numberLift_embedding ⟨(z : Fock.Space),hz⟩)

end WeakCoupling.Fock.Coupling

module

public import WeakCoupling.Hamiltonian.Compression

/-!
# Compression Action

The graphs and domains of the compressed operators are characterized by the complete
weak equations on the corresponding sector subspaces.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

def compressedFormCoordinate (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (u : (compressed g P n i).domain) : HighEnergySpace P n :=
  MathPhys.CoerciveForm.formCoordinate (compressedForm g P n i) u

theorem compressedFormCoordinate_embedding (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (u : (compressed g P n i).domain) :
    highEnergyEmbedding P n (compressedFormCoordinate g P n i u) = (u : HighSectorSpace n) :=
  MathPhys.CoerciveForm.formCoordinate_embedding (compressedForm g P n i) u

theorem compressed_form_identity (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (u : (compressed g P n i).domain)
    (w : HighEnergySpace P n) :
    (form g P i).form w (compressedFormCoordinate g P n i u) =
      ⟪highEnergyEmbedding P n w,compressed g P n i u⟫_ℂ :=
  MathPhys.CoerciveForm.associatedOperator_form_identity (compressedForm g P n i) u w

theorem compressed_domain_of_equation (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (u : HighEnergySpace P n) (f : HighSectorSpace n)
    (h : ∀ w : HighEnergySpace P n, (form g P i).form w u = ⟪highEnergyEmbedding P n w,f⟫_ℂ) :
    ∃ hm : highEnergyEmbedding P n u ∈ (compressed g P n i).domain,
      compressed g P n i ⟨highEnergyEmbedding P n u,hm⟩ = f :=
  MathPhys.CoerciveForm.associatedOperator_domain_of_equation (compressedForm g P n i) u f h

theorem compressed_graph_iff (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (u f : HighSectorSpace n) :
    (u,f) ∈ (compressed g P n i).graph ↔
      ∃ x : HighEnergySpace P n, highEnergyEmbedding P n x = u ∧
        ∀ w : HighEnergySpace P n, (form g P i).form w x = ⟪highEnergyEmbedding P n w,f⟫_ℂ := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (compressed g P n i).mem_graph_iff'.mp h
    refine ⟨compressedFormCoordinate g P n i x, ?_, ?_⟩
    · exact (compressedFormCoordinate_embedding g P n i x).trans (congrArg Prod.fst hx)
    · intro w
      exact (compressed_form_identity g P n i x w).trans
        (congrArg (fun z : HighSectorSpace n => ⟪highEnergyEmbedding P n w,z⟫_ℂ) (congrArg Prod.snd hx))
  · rintro ⟨x,hx,h⟩
    obtain ⟨hm,hv⟩ := compressed_domain_of_equation g P n i x f h
    exact (compressed g P n i).mem_graph_iff.mpr ⟨⟨highEnergyEmbedding P n x,hm⟩,hx,hv⟩

end WeakCoupling.Hamiltonian

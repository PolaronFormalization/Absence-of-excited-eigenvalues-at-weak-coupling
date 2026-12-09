module

public import WeakCoupling.Hamiltonian.CompressionAction

/-!
# Vacuum

The zero-sector complement is the full canonical physical space, including equality of
the complete operator graphs under its inclusion.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

theorem energyHighProjection_zero_apply (P : Fock.Momentum) (x : EnergySpace P) :
    Energy.highProjection P 0 x = x := by
  apply Energy.embedding_injective P
  rw [Energy.highProjection_intertwines]
  rfl

def highEnergyZeroLift (P : Fock.Momentum) (x : EnergySpace P) : HighEnergySpace P 0 :=
  ⟨x,(highEnergy_mem_iff P 0 x).mpr (energyHighProjection_zero_apply P x)⟩

def highSectorZeroLift (u : Fock.Space) : HighSectorSpace 0 :=
  ⟨u,(highSector_mem_iff 0 u).mpr rfl⟩

theorem compressed_zero_graph_iff (g : ℝ) (P : Fock.Momentum) (i : Option Analysis.PositiveCutoff)
    (u f : HighSectorSpace 0) :
    (u,f) ∈ (compressed g P 0 i).graph ↔
      ((u : Fock.Space),(f : Fock.Space)) ∈ (MathPhys.CoerciveForm.associatedOperator (form g P i)).graph := by
  constructor
  · intro hh
    obtain ⟨x,hx,h⟩ := (compressed_graph_iff g P 0 i u f).mp hh
    have ht : ∀ w : EnergySpace P, (form g P i).form w (x : EnergySpace P) =
        ⟪Energy.embedding P w,(f : Fock.Space)⟫_ℂ := by
      intro w
      exact h (highEnergyZeroLift P w)
    obtain ⟨hm,hv⟩ := MathPhys.CoerciveForm.associatedOperator_domain_of_equation
      (form g P i) (x : EnergySpace P) (f : Fock.Space) ht
    exact (MathPhys.CoerciveForm.associatedOperator (form g P i)).mem_graph_iff.mpr
      ⟨⟨Energy.embedding P x,hm⟩,congrArg (fun z : HighSectorSpace 0 => (z : Fock.Space)) hx,hv⟩
  · intro hh
    obtain ⟨v,hv⟩ := (MathPhys.CoerciveForm.associatedOperator (form g P i)).mem_graph_iff'.mp hh
    let x := MathPhys.CoerciveForm.formCoordinate (form g P i) v
    apply (compressed_graph_iff g P 0 i u f).mpr
    refine ⟨highEnergyZeroLift P x, ?_, ?_⟩
    · apply Subtype.ext
      exact (MathPhys.CoerciveForm.formCoordinate_embedding (form g P i) v).trans (congrArg Prod.fst hv)
    · intro w
      have ht := MathPhys.CoerciveForm.associatedOperator_form_identity (form g P i) v (w : EnergySpace P)
      exact ht.trans (congrArg (fun z : Fock.Space => ⟪Energy.embedding P w,z⟫_ℂ) (congrArg Prod.snd hv))

end WeakCoupling.Hamiltonian

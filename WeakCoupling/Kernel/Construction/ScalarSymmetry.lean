module

public import WeakCoupling.Cutoff.Inverse.Fields

/-!
# Symmetry of the cutoff resolvents

The normalized cutoff inverse and its physical resolvent are self-adjoint. Extending by zero preserves the corresponding full-Fock pairing symmetry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem cutoffNormalizedInverse_isSelfAdjoint (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ≤ 0) (Λ : Analysis.PositiveCutoff) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    (Cutoff.Inverse.normalizedInverse g Λ.val Λ.property n e p he hg hs).adjoint =
      Cutoff.Inverse.normalizedInverse g Λ.val Λ.property n e p he hg hs := by
  apply Analysis.Operators.inverse_isSelfAdjoint (Cutoff.Inverse.normalizedOperator g Λ.val Λ.property n e p he)
  · simp only [Cutoff.Inverse.normalizedOperator,map_add,
      ContinuousLinearMap.adjoint_one,Cutoff.Inverse.interactionOperator_isSelfAdjoint]
  · exact Cutoff.Inverse.normalizedInverse_left g Λ.val Λ.property n e p he hg hs
  · exact Cutoff.Inverse.normalizedInverse_right g Λ.val Λ.property n e p he hg hs

theorem cutoffResolvent_isSelfAdjoint (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    (Cutoff.Inverse.resolvent n e p he Λ g hg hs).adjoint =
      Cutoff.Inverse.resolvent n e p he Λ g hg hs := by
  simp only [Cutoff.Inverse.resolvent,ContinuousLinearMap.adjoint_comp,
    Resolvent.Auxiliary.physicalFreeInverse_isSelfAdjoint,cutoffNormalizedInverse_isSelfAdjoint,
    ContinuousLinearMap.comp_assoc]

theorem cutoffExtendedResolvent_pairing (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (u v : Fock.Space) :
    ⟪u,Cutoff.Inverse.extendedResolvent n e p he Λ g hg hs v⟫_ℂ =
      ⟪Cutoff.Inverse.extendedResolvent n e p he Λ g hg hs u,v⟫_ℂ := by
  let R := Cutoff.Inverse.resolvent n e p he Λ g hg hs
  have hleft (a : Fock.Space) (b : Hamiltonian.HighSectorSpace n) :
      ⟪a,(b : Fock.Space)⟫_ℂ = ⟪Hamiltonian.highSectorProject n a,b⟫_ℂ := by
    change ⟪a,(b : Fock.Space)⟫_ℂ = ⟪Fock.highSectorProjection n a,(b : Fock.Space)⟫_ℂ
    rw [Fock.highSectorProjection_pairing,(Hamiltonian.highSector_mem_iff n b).mp b.property]
  have hright (a : Hamiltonian.HighSectorSpace n) (b : Fock.Space) :
      ⟪(a : Fock.Space),b⟫_ℂ = ⟪a,Hamiltonian.highSectorProject n b⟫_ℂ := by
    change ⟪(a : Fock.Space),b⟫_ℂ = ⟪(a : Fock.Space),Fock.highSectorProjection n b⟫_ℂ
    rw [←Fock.highSectorProjection_pairing,(Hamiltonian.highSector_mem_iff n a).mp a.property]
  change ⟪u,(R (Hamiltonian.highSectorProject n v) : Fock.Space)⟫_ℂ =
    ⟪(R (Hamiltonian.highSectorProject n u) : Fock.Space),v⟫_ℂ
  rw [hleft,hright]
  have h := R.adjoint_inner_right (Hamiltonian.highSectorProject n u) (Hamiltonian.highSectorProject n v)
  rw [show R.adjoint = R from cutoffResolvent_isSelfAdjoint n e p he Λ g hg hs] at h
  exact h

end WeakCoupling.Kernel.Construction

module

public import WeakCoupling.Cutoff.Inverse

/-!
# Uniform convergence of physical auxiliary resolvents

Composing a common-space inverse with the physical embeddings produces its auxiliary
resolvent. A bounded-map estimate transfers uniform inverse convergence to operator-norm
convergence of the physical resolvents.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Cutoff.Convergence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def physicalInverseMap (j : V →L[ℂ] H) : (V →L[ℂ] V) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H V H j).comp ((ContinuousLinearMap.compL ℂ H V V).flip j.adjoint)

@[simp] theorem physicalInverseMap_apply (j : V →L[ℂ] H) (Q : V →L[ℂ] V) :
    physicalInverseMap j Q=j.comp (Q.comp j.adjoint) := rfl

theorem physicalInverseMap_error (j : V →L[ℂ] H) (Q T : V →L[ℂ] V) :
    ‖physicalInverseMap j Q-physicalInverseMap j T‖ ≤ ‖j‖^2*‖Q-T‖ := by
  rw [←map_sub,physicalInverseMap_apply]
  calc
    _ ≤ ‖j‖*‖(Q-T).comp j.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖j‖*(‖Q-T‖*‖j.adjoint‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) j.opNorm_nonneg
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem referenceInverse_physical (Λ : Analysis.PositiveCutoff) :
    physicalInverseMap (Hamiltonian.highEnergyEmbedding (-p0) n)
      (Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ) =
        Cutoff.Inverse.resolvent n e p he Λ g hg hsmall := by
  let B := Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) n
  have hj : (Hamiltonian.highEnergyEmbedding (-p0) n).comp B=Hamiltonian.highEnergyEmbedding (-p) n :=
    ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_physical (-p0) (-p) n)
  have ha := congrArg ContinuousLinearMap.adjoint hj
  simp only [ContinuousLinearMap.adjoint_comp] at ha
  have hc : physicalInverseMap (Hamiltonian.highEnergyEmbedding (-p0) n)
      (Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ) =
      (Hamiltonian.highEnergyEmbedding (-p) n).comp
        ((Cutoff.Inverse.energyInverse n e p hn he g hg hsmall Λ).comp (Hamiltonian.highEnergyEmbedding (-p) n).adjoint) := by
    simp only [physicalInverseMap_apply,Cutoff.Inverse.referenceInverse,ContinuousLinearMap.comp_assoc]
    rw [←ContinuousLinearMap.comp_assoc (Hamiltonian.highEnergyEmbedding (-p0) n),hj,ha]
  rw [hc]
  exact Cutoff.Inverse.compressedEnergyInverse_physical n e p hn he Λ g hg hsmall

theorem singularReferenceInverse_physical :
    physicalInverseMap (Hamiltonian.highEnergyEmbedding (-p0) n)
      (Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall) = Resolvent.Auxiliary.resolvent n e p he g hg hsmall := by
  let B := Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) n
  have hj : (Hamiltonian.highEnergyEmbedding (-p0) n).comp B=Hamiltonian.highEnergyEmbedding (-p) n :=
    ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_physical (-p0) (-p) n)
  have ha := congrArg ContinuousLinearMap.adjoint hj
  simp only [ContinuousLinearMap.adjoint_comp] at ha
  have hc : physicalInverseMap (Hamiltonian.highEnergyEmbedding (-p0) n)
      (Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall) =
      (Hamiltonian.highEnergyEmbedding (-p) n).comp
        ((Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall).comp (Hamiltonian.highEnergyEmbedding (-p) n).adjoint) := by
    simp only [physicalInverseMap_apply,Cutoff.Inverse.singularReferenceInverse,ContinuousLinearMap.comp_assoc]
    rw [←ContinuousLinearMap.comp_assoc (Hamiltonian.highEnergyEmbedding (-p0) n),hj,ha]
  rw [hc]
  exact Resolvent.Auxiliary.compressedEnergyInverse_physical n e p hn he g hg hsmall

include hn p0 in
theorem resolvent_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => Cutoff.Inverse.resolvent n e p he Λ g hg hsmall)
      (fun p : Fock.Momentum => Resolvent.Auxiliary.resolvent n e p he g hg hsmall) atTop K := by
  have h := (physicalInverseMap (Hamiltonian.highEnergyEmbedding (-p0) n)).uniformContinuous.comp_tendstoUniformlyOn
    (Cutoff.Inverse.referenceInverse_uniform_on_bounded n e p0 hn he g hg hsmall K hK)
  simpa only [Function.comp_def,referenceInverse_physical n e p0 _ hn he g hg hsmall,
    singularReferenceInverse_physical n e p0 _ hn he g hg hsmall] using! h

end WeakCoupling.Cutoff.Convergence

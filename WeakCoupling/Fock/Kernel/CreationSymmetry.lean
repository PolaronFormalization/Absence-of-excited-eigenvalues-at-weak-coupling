module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Operators

/-!
# Symmetry of raw creation maps

Raw creation commutes with permutations of the spectator coordinates. On product tensors
its action is insertion of the smearing function, which supplies the explicit formulas
used in the commutator proof.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1000000 in
lemma creationRaw_spectator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : _root_.WeakCoupling.Fock.OperatorValuedBosonKernel E) (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : _root_.WeakCoupling.Fock.KernelSector E n) :
    kernelPermutation (n+1) (extendSpectator n τ) (kernelCreationRaw F n u) =
      kernelCreationRaw F n (kernelPermutation n τ u) := by
  have hsplit (v : _root_.WeakCoupling.Fock.KernelSector E n) :
      kernelSplit (E := E) n (kernelCreationRaw F n v) = Analysis.L2.amplify (Fock.sectorMeasure n) F v := by
    change (kernelSplit (E := E) n) ((kernelSplit (E := E) n).symm (Analysis.L2.amplify (Fock.sectorMeasure n) F v)) = _
    exact (kernelSplit (E := E) n).apply_symm_apply _
  apply (kernelSplit (E := E) n).injective
  rw [kernelSplit_spectator,hsplit,hsplit]
  exact vectorPullback_amplify (Fock.permute n τ) (Fock.permute_preserving n τ) F u

lemma creationRaw_ordinary_spectator (f : _root_.Fock.OneParticleSpace) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (u : _root_.Fock.AmbientSector n) :
    Fock.permutation (n+1) (extendSpectator n τ) (kernelCreationRaw (_root_.WeakCoupling.Fock.scalarSmearingKernel f) n u) =
      kernelCreationRaw (_root_.WeakCoupling.Fock.scalarSmearingKernel f) n (Fock.permutation n τ u) :=
  creationRaw_spectator (_root_.WeakCoupling.Fock.scalarSmearingKernel f) n τ u

lemma rawTensor_permutation (n : ℕ) (f : Fin n → _root_.Fock.OneParticleSpace) (τ : Equiv.Perm (Fin n)) :
    Fock.permutation n τ (rawTensor n f) = rawTensor n (fun i => f (τ.symm i)) := by
  apply Lp.ext
  filter_upwards [Fock.permutation_ae n τ (rawTensor n f),
    (Fock.permute_preserving n τ).quasiMeasurePreserving.ae (rawTensor_ae n f),
    rawTensor_ae n (fun i => f (τ.symm i))] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp only [rawTensorRep,Fock.permute_apply]
  exact Fintype.prod_equiv τ _ _ (fun i => by simp)

lemma creationPrepend_tensor (n : ℕ) (f : _root_.Fock.OneParticleSpace) (h : Fin n → _root_.Fock.OneParticleSpace) :
    prependProduct n f (rawTensor n h) = rawTensor (n+1) (Fin.cons f h) := by
  have he : rawPrepend n f (rawTensor n h) = prependProduct n f (rawTensor n h) := by
    change (splitUnitary n 0).symm (Analysis.L2.productUnitary volume (Fock.sectorMeasure n)
      (Analysis.L2.tensorEmbedding volume f (rawTensor n h))) = _
    rw [Analysis.L2.productUnitary_tensor]
    rfl
  rw [← he,rawPrepend_tensor]

end WeakCoupling.Fock

module

public import WeakCoupling.Fock.Kernel.Field
public import MathPhys.QFT.Fock.Field

/-!
# Scalar kernels and ordinary field operators

The operator-valued kernel formalism used for the pull-through argument
specializes to the creation and annihilation operators of PolaronLibrary.
These identities compare the sector maps and maximal operator domains.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace WeakCoupling.Fock

theorem ordinarySectorKernel_embedding (n : ℕ) (u : _root_.Fock.Sector n) :
    (ordinarySectorKernel n u : KernelSector ℂ n) = _root_.Fock.sectorEmbedding n u := by
  cases n <;> rfl

theorem prependProduct_eq (f : _root_.Fock.OneParticleSpace) (n : ℕ)
    (u : _root_.Fock.AmbientSector n) :
    prependProduct n f u = _root_.Fock.prepend f n u := by
  apply Lp.ext
  exact (prependProduct_ae n f u).trans
    (by simpa only [smul_eq_mul] using (_root_.Fock.prepend_ae f n u).symm)

theorem scalar_creationSector (f : _root_.Fock.OneParticleSpace) (n : ℕ) :
    sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n =
      _root_.Fock.creationSector f n := by
  apply ContinuousLinearMap.ext
  intro u
  apply (_root_.Fock.sectorEmbedding (n + 1)).injective
  have h := (ordinarySectorKernel (n + 1)).apply_symm_apply
    (kernelCreation (scalarSmearingKernel f) n (ordinarySectorKernel n u))
  have he : _root_.Fock.sectorEmbedding (n + 1)
      (sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n u) =
      (kernelCreation (scalarSmearingKernel f) n (ordinarySectorKernel n u) :
        KernelSector ℂ (n + 1)) := by
    exact congrArg (fun v : kernelFixed (E := ℂ) (n + 1) => (v : KernelSector ℂ (n + 1))) h
  rw [he, kernelCreation_value, scalarSmearingKernelSymmetrizer,
    scalarSmearingKernelCreationRaw, ordinarySectorKernel_embedding,
    prependProduct_eq, _root_.Fock.creationSector_coe]

theorem scalar_annihilationSector (f : _root_.Fock.OneParticleSpace) (n : ℕ) :
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n =
      _root_.Fock.annihilationSector f n := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [← sectorCreation_pairing ordinarySectorKernel (scalarSmearingKernel f) n v u,
    scalar_creationSector, _root_.Fock.creationSector_pairing]

theorem scalar_creation (f : _root_.Fock.OneParticleSpace) :
    smearedCreation f = _root_.Fock.creation f := by
  unfold smearedCreation _root_.Fock.creation
  congr 1
  funext n
  exact scalar_creationSector f n

theorem scalar_annihilation (f : _root_.Fock.OneParticleSpace) :
    smearedAnnihilation f = _root_.Fock.annihilation f := by
  unfold smearedAnnihilation _root_.Fock.annihilation
  congr 1
  funext n
  exact scalar_annihilationSector f n

/-- The scalar-kernel field is the canonical creation-plus-annihilation field,
including its complete square-root-number domain. -/
theorem scalar_field (f : _root_.Fock.OneParticleSpace) :
    initialSmearedField f = _root_.Fock.field f := by
  apply LinearPMap.ext
  · rfl
  · intro u hu hv
    apply lp.ext
    funext n
    change smearedAnnihilation f (smearedAnnihilationRootInput f ⟨u, hu⟩) n +
        smearedCreation f (smearedCreationRootInput f ⟨u, hu⟩) n =
      _root_.Fock.creationOnRoot f ⟨u, hv⟩ n + _root_.Fock.annihilationOnRoot f ⟨u, hv⟩ n
    rw [smearedAnnihilation_apply, scalar_annihilationSector,
      _root_.Fock.annihilationOnRoot_apply]
    cases n with
    | zero =>
      rw [smearedCreation_zero, _root_.Fock.creationOnRoot_zero]
      exact add_comm _ _
    | succ n =>
      rw [smearedCreation_succ, scalar_creationSector, _root_.Fock.creationOnRoot_succ]
      exact add_comm _ _

end WeakCoupling.Fock

module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Adjoints
public import WeakCoupling.Fock.Kernel.Bounds

/-!
# Fields on the number form domain

The field is the sum of creation and annihilation on the square-root-number domain. The adjoint pairing proves symmetry; the common domain is the one used to define cutoff interactions.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock

section InitialField
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def initialField (C A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) (hC : V ≤ C.domain) (hA : V ≤ A.domain) :
    H →ₗ.[ℂ] H where
  domain := V
  toFun := A.toFun.comp (Submodule.inclusion hA) + C.toFun.comp (Submodule.inclusion hC)

lemma initialField_symmetric (C A : H →ₗ.[ℂ] H) (V : Submodule ℂ H)
    (hC : V ≤ C.domain) (hA : V ≤ A.domain)
    (hpair : ∀ (u : C.domain) (v : A.domain), ⟪C u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ) :
    (initialField C A V hC hA).IsFormalAdjoint (initialField C A V hC hA) := by
  intro u v
  let uc : C.domain := ⟨u,hC u.property⟩
  let ua : A.domain := ⟨u,hA u.property⟩
  let vc : C.domain := ⟨v,hC v.property⟩
  let va : A.domain := ⟨v,hA v.property⟩
  change ⟪A ua + C uc,(v : H)⟫_ℂ = ⟪(u : H),A va + C vc⟫_ℂ
  rw [inner_add_left,inner_add_right]
  have h₁ : ⟪(u : H),A va⟫_ℂ = ⟪C uc,(v : H)⟫_ℂ := (hpair uc va).symm
  have h₂ : ⟪(u : H),C vc⟫_ℂ = ⟪A ua,(v : H)⟫_ℂ := by
    calc
      _ = starRingEnd ℂ ⟪C vc,(u : H)⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪(v : H),A ua⟫_ℂ := congrArg (starRingEnd ℂ) (hpair vc ua)
      _ = _ := inner_conj_symm _ _
  rw [h₁,h₂,add_comm]

end InitialField

def smearedCreationRootInput (f : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.numberPower _root_.Fock.Sector (1/2)).domain) :
    (smearedCreation f).domain :=
  ⟨u,creation_mem_shiftedRoot ordinarySectorKernel (scalarSmearingKernel f)
    (Analysis.HilbertSum.shiftedNumberInput _root_.Fock.Sector (1/2) (by norm_num) u)⟩

def smearedAnnihilationRootInput (f : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.numberPower _root_.Fock.Sector (1/2)).domain) :
    (smearedAnnihilation f).domain :=
  ⟨u,annihilation_mem_root ordinarySectorKernel (scalarSmearingKernel f) u⟩

def initialSmearedField (f : _root_.Fock.OneParticleSpace) : _root_.Fock.Space →ₗ.[ℂ] _root_.Fock.Space :=
  initialField (smearedCreation f) (smearedAnnihilation f) (Analysis.HilbertSum.numberPower _root_.Fock.Sector (1/2)).domain
    (fun u hu => (smearedCreationRootInput f ⟨u,hu⟩).property)
    (fun u hu => (smearedAnnihilationRootInput f ⟨u,hu⟩).property)

lemma initialSmearedField_action (f : _root_.Fock.OneParticleSpace) (u : (initialSmearedField f).domain) :
    initialSmearedField f u =
      smearedAnnihilation f (smearedAnnihilationRootInput f u) +
        smearedCreation f (smearedCreationRootInput f u) := rfl

lemma initialSmearedField_symmetric (f : _root_.Fock.OneParticleSpace) :
    (initialSmearedField f).IsFormalAdjoint (initialSmearedField f) := by
  apply initialField_symmetric
  exact creation_annihilation_pairing _ _ (sectorCreation_pairing ordinarySectorKernel (scalarSmearingKernel f))

end WeakCoupling.Fock

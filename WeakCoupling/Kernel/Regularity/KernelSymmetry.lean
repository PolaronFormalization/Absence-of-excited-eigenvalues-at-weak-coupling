module

public import WeakCoupling.Kernel.Regularity.KernelReality
public import WeakCoupling.SelfEnergy.StaticBounded

/-!
# Exchange symmetry of the kernels

Self-adjointness of the auxiliary resolvent gives symmetry under exchange of the two kernel variables.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

theorem auxiliaryResolvent_isSelfAdjoint (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) :
    (Resolvent.Auxiliary.resolvent n e p he g hg hs).adjoint = Resolvent.Auxiliary.resolvent n e p he g hg hs := by
  simp only [Resolvent.Auxiliary.resolvent,ContinuousLinearMap.adjoint_comp,
    Resolvent.Auxiliary.physicalFreeInverse_isSelfAdjoint,SelfEnergy.normalizedInverse_isSelfAdjoint,
    ContinuousLinearMap.comp_assoc]

theorem auxiliaryExtendedResolvent_pairing (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (u v : Fock.Space) :
    ⟪u,Resolvent.Auxiliary.extendedResolvent n e p he g hg hs v⟫_ℂ =
      ⟪Resolvent.Auxiliary.extendedResolvent n e p he g hg hs u,v⟫_ℂ := by
  let R := Resolvent.Auxiliary.resolvent n e p he g hg hs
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
  rw [show R.adjoint = R from auxiliaryResolvent_isSelfAdjoint n e p he g hg hs] at h
  exact h

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem j_symmetric (P q r : Fock.Momentum) :
    Kernel.Construction.thresholdKernelJ e he g hg hs P q r = Kernel.Construction.thresholdKernelJ e he g hg hs P r q := by
  have hP : P+q+r = P+r+q := by abel
  have h := j_conj e he g hg hs P r q
  unfold Kernel.Construction.thresholdKernelJ at h ⊢
  simp only [map_add,inner_conj_symm] at h
  rw [show P+r+q = P+q+r from hP.symm] at h
  rw [show P+r+q = P+q+r from hP.symm]
  have hz := auxiliaryExtendedResolvent_pairing 0 e (P+q+r) he g hg hs
    (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e q he g hg hs)
    (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs)
  have hx := auxiliaryExtendedResolvent_pairing 2 e (-P) he g hg hs
    (Resolvent.Auxiliary.groundSourceVector e q he g hg hs) (Resolvent.Auxiliary.groundSourceVector e r he g hg hs)
  change ⟪_,Resolvent.Auxiliary.z e (P+q+r) he g hg hs _⟫_ℂ = ⟪Resolvent.Auxiliary.z e (P+q+r) he g hg hs _,_⟫_ℂ at hz
  change ⟪_,Resolvent.Auxiliary.x e he g hg hs P _⟫_ℂ = ⟪Resolvent.Auxiliary.x e he g hg hs P _,_⟫_ℂ at hx
  rw [hz,hx]
  exact h

theorem c_symmetric (P q r : Fock.Momentum) :
    Kernel.Construction.thresholdKernelC e he g hg hs P q r = Kernel.Construction.thresholdKernelC e he g hg hs P r q := by
  unfold Kernel.Construction.thresholdKernelC
  rw [j_symmetric e he g hg hs P q r]

end WeakCoupling.Kernel.Regularity

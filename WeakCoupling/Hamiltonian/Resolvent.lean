module

public import WeakCoupling.Analysis.Spectral.Resolvent
public import WeakCoupling.Hamiltonian.Action

/-!
# Resolvent

Construction-specific applications of the full-domain spectrum and form-inverse
interfaces to the canonical fiber family.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

theorem realSpectrum_preimage (g : ℝ) (P : Fock.Momentum) :
    LinearPMap.realSpectrum (hamiltonian g P) =
      Complex.ofReal ⁻¹' LinearPMap.complexSpectrum (hamiltonian g P) :=
  LinearPMap.realSpectrum_eq_preimage _

theorem nonreal_resolvent (g : ℝ) (P : Fock.Momentum) (z : ℂ) (hz : z.im ≠ 0) :
    z ∈ LinearPMap.complexResolventSet (hamiltonian g P) := by
  rw [← form_associatedOperator]
  exact Analysis.Spectral.associated_nonreal_resolvent (form g P none) z hz

theorem energyInverse_isResolvent (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (T R : EnergySpace P →L[ℂ] EnergySpace P)
    (hrep : ∀ w u, ⟪w,T u⟫_ℂ = Energy.Domains.freeForm P w u + Interaction.form g P w u -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ)
    (hRT : R*T = 1) (hTR : T*R = 1) :
    LinearPMap.IsResolvent (hamiltonian g P) (lam : ℂ)
      (Analysis.Forms.physicalEnergyInverse (form g P none) R) := by
  rw [← form_associatedOperator]
  exact Analysis.Forms.physicalEnergyInverse_isResolvent (form g P none) lam T R hrep hRT hTR

theorem energyKernel_hasEigenvector (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (T : EnergySpace P →L[ℂ] EnergySpace P)
    (hrep : ∀ w u, ⟪w,T u⟫_ℂ = Energy.Domains.freeForm P w u + Interaction.form g P w u -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ)
    (u : EnergySpace P) (hu : u ≠ 0) (hTu : T u = 0) :
    LinearPMap.HasEigenvalue (hamiltonian g P) lam := by
  rw [← form_associatedOperator]
  exact Analysis.Forms.energyKernel_hasEigenvector (form g P none) lam T hrep u hu hTu

end WeakCoupling.Hamiltonian

module

public import WeakCoupling.Symmetry.Forms
public import WeakCoupling.Hamiltonian.Action

/-!
# Shifted Forms

Symmetry of the full forms, including arbitrary real spectral shifts.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem energyConjugation_inner (P : Fock.Momentum) (w u : EnergySpace P) :
    ⟪energyConjugation P w,energyConjugation P u⟫_ℂ = (starRingEnd ℂ) ⟪w,u⟫_ℂ := by
  calc
    _ = ⟪Froehlich.Fiber.energyCoordinates P (energyConjugation P w),
        Froehlich.Fiber.energyCoordinates P (energyConjugation P u)⟫_ℂ := ((Froehlich.Fiber.energyCoordinates P).inner_map_map _ _).symm
    _ = (starRingEnd ℂ) ⟪Froehlich.Fiber.energyCoordinates P w,Froehlich.Fiber.energyCoordinates P u⟫_ℂ := by
      rw [energyConjugation_coordinates,energyConjugation_coordinates,fockConjugation_inner]
    _ = _ := by rw [LinearIsometryEquiv.inner_map_map]

theorem freeFiberForm_conjugation (P : Fock.Momentum) (w u : EnergySpace P) :
    Energy.Domains.freeForm P (energyConjugation P w) (energyConjugation P u) =
      (starRingEnd ℂ) (Energy.Domains.freeForm P w u) := by
  rw [Energy.Domains.freeForm_apply,Energy.Domains.freeForm_apply,energyConjugation_inner,
    energyConjugation_intertwines,energyConjugation_intertwines,fockConjugation_inner,map_sub]

theorem freeFiberForm_reflection (P : Fock.Momentum) (w u : EnergySpace P) :
    Energy.Domains.freeForm (-P) (energyReflection P w) (energyReflection P u) = Energy.Domains.freeForm P w u := by
  rw [Energy.Domains.freeForm_apply,Energy.Domains.freeForm_apply,LinearIsometryEquiv.inner_map_map,
    energyReflection_intertwines,energyReflection_intertwines]
  exact congrArg (fun z : ℂ => ⟪w,u⟫_ℂ-z) (Energy.Domains.reflectionEquiv.inner_map_map _ _)

theorem fiberTotalForm_conjugation (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    (Hamiltonian.form g P none).form (energyConjugation P w) (energyConjugation P u) =
      (starRingEnd ℂ) ((Hamiltonian.form g P none).form w u) := by
  rw [Hamiltonian.form_singular_apply,Hamiltonian.form_singular_apply,freeFiberForm_conjugation,
    singularInteraction_conjugation,map_add]

theorem fiberTotalForm_reflection (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    (Hamiltonian.form g (-P) none).form (energyReflection P w) (energyReflection P u) =
      (Hamiltonian.form g P none).form w u := by
  rw [Hamiltonian.form_singular_apply,Hamiltonian.form_singular_apply,freeFiberForm_reflection,
    singularInteraction_reflection]

theorem shiftedFiberForm_conjugation (g lam : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    (Hamiltonian.form g P none).form (energyConjugation P w) (energyConjugation P u) -
        (lam : ℂ)*⟪Energy.embedding P (energyConjugation P w),Energy.embedding P (energyConjugation P u)⟫_ℂ =
      (starRingEnd ℂ) ((Hamiltonian.form g P none).form w u -
        (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ) := by
  rw [fiberTotalForm_conjugation,energyConjugation_intertwines,energyConjugation_intertwines,
    fockConjugation_inner,map_sub,map_mul,Complex.conj_ofReal]

theorem shiftedFiberForm_reflection (g lam : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    (Hamiltonian.form g (-P) none).form (energyReflection P w) (energyReflection P u) -
        (lam : ℂ)*⟪Energy.embedding (-P) (energyReflection P w),Energy.embedding (-P) (energyReflection P u)⟫_ℂ =
      (Hamiltonian.form g P none).form w u - (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ := by
  rw [fiberTotalForm_reflection,energyReflection_intertwines,energyReflection_intertwines]
  exact congrArg (fun z : ℂ => (Hamiltonian.form g P none).form w u - (lam : ℂ)*z)
    (Energy.Domains.reflectionEquiv.inner_map_map _ _)

end WeakCoupling.Symmetry

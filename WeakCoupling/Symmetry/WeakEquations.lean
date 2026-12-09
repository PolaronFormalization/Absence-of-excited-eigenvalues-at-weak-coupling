module

public import WeakCoupling.Symmetry.Hamiltonian
public import WeakCoupling.Analysis.Forms.Coercivity

/-!
# Weak Equations

Transport of shifted weak equations. Coercive uniqueness below uses the inverse
construction, never a ground-state hypothesis.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem shiftedWeak_conjugation (g lam : ℝ) (P : Fock.Momentum)
    (F : Analysis.Forms.ConjugateLoad (EnergySpace P)) (x : EnergySpace P)
    (hx : ∀ w, (Hamiltonian.form g P none).form w x -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P x⟫_ℂ = F w) :
    ∀ w, (Hamiltonian.form g P none).form w (energyConjugation P x) -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P (energyConjugation P x)⟫_ℂ =
        (starRingEnd ℂ) (F (energyConjugation P w)) := by
  intro w
  have h := shiftedFiberForm_conjugation g lam P (energyConjugation P w) x
  rw [energyConjugation_involutive P w, hx] at h
  exact h

theorem shiftedWeak_reflection (g lam : ℝ) (P : Fock.Momentum)
    (F : Analysis.Forms.ConjugateLoad (EnergySpace P)) (x : EnergySpace P)
    (hx : ∀ w, (Hamiltonian.form g P none).form w x -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P x⟫_ℂ = F w) :
    ∀ w : EnergySpace (-P), (Hamiltonian.form g (-P) none).form w (energyReflection P x) -
      (lam : ℂ)*⟪Energy.embedding (-P) w,Energy.embedding (-P) (energyReflection P x)⟫_ℂ =
        F ((energyReflection P).symm w) := by
  intro w
  have h := shiftedFiberForm_reflection g lam P ((energyReflection P).symm w) x
  rw [LinearIsometryEquiv.apply_symm_apply, hx] at h
  exact h

theorem coercive_weak_unique {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (T : V →L[ℂ] V) (hT : T.adjoint = T) (alpha : ℝ) (ha : 0 < alpha)
    (hp : ∀ u, alpha*‖u‖^2 ≤ (⟪u,T u⟫_ℂ).re) (u v : V)
    (he : ∀ w, ⟪w,T u⟫_ℂ = ⟪w,T v⟫_ℂ) : u = v := by
  have hTu : T u = T v := ext_inner_left ℂ he
  calc
    u = ContinuousLinearMap.coerciveInverse T hT ha hp (T u) :=
      (ContinuousLinearMap.coerciveInverse_left T hT ha hp u).symm
    _ = ContinuousLinearMap.coerciveInverse T hT ha hp (T v) := congrArg _ hTu
    _ = v := ContinuousLinearMap.coerciveInverse_left T hT ha hp v

theorem shiftedWeak_unique (g lam : ℝ) (P : Fock.Momentum)
    (T : EnergySpace P →L[ℂ] EnergySpace P) (hT : T.adjoint = T)
    (alpha : ℝ) (ha : 0 < alpha) (hp : ∀ u, alpha*‖u‖^2 ≤ (⟪u,T u⟫_ℂ).re)
    (hrep : ∀ w u, ⟪w,T u⟫_ℂ = (Hamiltonian.form g P none).form w u -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ)
    (u v : EnergySpace P) (F : Analysis.Forms.ConjugateLoad (EnergySpace P))
    (hu : ∀ w, (Hamiltonian.form g P none).form w u -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ = F w)
    (hv : ∀ w, (Hamiltonian.form g P none).form w v -
      (lam : ℂ)*⟪Energy.embedding P w,Energy.embedding P v⟫_ℂ = F w) : u = v := by
  apply coercive_weak_unique T hT alpha ha hp u v
  intro w
  rw [hrep,hrep,hu,hv]

end WeakCoupling.Symmetry

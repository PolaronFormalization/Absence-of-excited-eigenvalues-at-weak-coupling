module

public import WeakCoupling.Resolvent.Regularity.SourceEnergy
public import WeakCoupling.Symmetry.SourceLoads

/-!
# Evenness of the self-energy

Reflection symmetry of the auxiliary source solution implies that the self-energy is even in momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.SelfEnergy

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem groundSourceEnergy_unique (u : Hamiltonian.HighEnergySpace (-p) 1)
    (hu : ∀ w : Hamiltonian.HighEnergySpace (-p) 1,
      (Hamiltonian.form g (-p) none).form (w : EnergySpace (-p)) (u : EnergySpace (-p))-
      (e : ℂ)*⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ =
        Symmetry.highFiberSourceLoad g (-p) 1 w) :
    u = Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall := by
  let T := Resolvent.Auxiliary.compressedEnergyOperator 1 e p (by norm_num) he g
  let Q := Resolvent.Auxiliary.compressedEnergyInverse 1 e p (by norm_num) he g hg hsmall
  have hleft : Function.LeftInverse Q T := by
    intro x
    have h := congrArg (fun A : Hamiltonian.HighEnergySpace (-p) 1 →L[ℂ] Hamiltonian.HighEnergySpace (-p) 1 => A x)
      (Resolvent.Auxiliary.compressedEnergyInverse_left 1 e p (by norm_num) he g hg hsmall)
    change Q (T x) = x at h
    exact h
  have hspec (w v : Hamiltonian.HighEnergySpace (-p) 1) : ⟪w,T v⟫_ℂ =
      (Hamiltonian.form g (-p) none).form (w : EnergySpace (-p)) (v : EnergySpace (-p))-
      (e : ℂ)*⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (v : EnergySpace (-p))⟫_ℂ := by
    have h := Resolvent.Auxiliary.compressedEnergyOperator_spec 1 e p (by norm_num) he g w v
    simp only [Nat.cast_one,sub_add_cancel] at h
    exact h
  apply hleft.injective
  apply ext_inner_left ℂ
  intro w
  rw [hspec w u,hspec w (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall),hu w,
    Resolvent.Auxiliary.groundSourceEnergy_weak e p he g hg hsmall w]

theorem groundSourceEnergy_reflection :
    Symmetry.highEnergyReflection (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall) =
      Resolvent.Auxiliary.groundSourceEnergy e (-p) he g hg hsmall := by
  apply groundSourceEnergy_unique e (-p) he g hg hsmall
  have hx (w : Hamiltonian.HighEnergySpace (-p) 1) :
      (Hamiltonian.compressedForm g (-p) 1 none).form w (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall)-
      (e : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-p) 1 w,
        Hamiltonian.highEnergyEmbedding (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall)⟫_ℂ =
      Symmetry.highFiberSourceLoad g (-p) 1 w :=
    Resolvent.Auxiliary.groundSourceEnergy_weak e p he g hg hsmall w
  have hr := Symmetry.compressedWeak_reflection g e (-p) 1 none (Symmetry.highFiberSourceLoad g (-p) 1)
    (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall) hx
  intro w
  have h := hr w
  rw [←Symmetry.highFiberSourceLoad_reflection g (-p) 1 (Symmetry.highEnergyReflectionInv (-p) 1 w),
    Symmetry.highEnergyReflection_apply_inverse] at h
  exact h

theorem value_even :
    Resolvent.Auxiliary.selfEnergy e (-p) he g hg hsmall = Resolvent.Auxiliary.selfEnergy e p he g hg hsmall := by
  unfold Resolvent.Auxiliary.selfEnergy
  rw [←groundSourceEnergy_reflection e p he g hg hsmall,
    Symmetry.highFiberSourceLoad_reflection g (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall)]

end WeakCoupling.SelfEnergy

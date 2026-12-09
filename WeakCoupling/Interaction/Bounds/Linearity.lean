module

public import WeakCoupling.Interaction.Cutoff
public import Mathlib.Tactic.Abel

/-!
# Linearity

Additivity in an L² form factor; no complex linearity is asserted for annihilation.
These are the finite-cutoff form identities used below.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Bounds

theorem annihilationRestriction_add_factor (f h : Fock.OneParticleSpace) (u : Fock.NumberFormSpace) :
    Fock.Field.annihilationRestriction (f+h) u = Fock.Field.annihilationRestriction f u + Fock.Field.annihilationRestriction h u := by
  calc
    _ = ∫ k, (starRingEnd ℂ) ((f+h) k) • Fock.annihilationField u k :=
      Fock.Field.annihilationRestriction_integral (f+h) u
    _ = ∫ k, ((starRingEnd ℂ) (f k) • Fock.annihilationField u k +
        (starRingEnd ℂ) (h k) • Fock.annihilationField u k) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f h] with k hk
      simp only [Pi.add_apply] at hk
      rw [hk,map_add,add_smul]
    _ = (∫ k, (starRingEnd ℂ) (f k) • Fock.annihilationField u k) +
        (∫ k, (starRingEnd ℂ) (h k) • Fock.annihilationField u k) :=
      integral_add (Fock.Field.annihilationRestriction_integrable f u) (Fock.Field.annihilationRestriction_integrable h u)
    _ = _ := congrArg₂ (fun x y : Fock.Space => x+y)
      (Fock.Field.annihilationRestriction_integral f u).symm (Fock.Field.annihilationRestriction_integral h u).symm

theorem creationRestriction_add_factor (f h : Fock.OneParticleSpace) (u : Fock.NumberFormSpace) :
    Fock.Field.creationRestriction (f+h) u = Fock.Field.creationRestriction f u + Fock.Field.creationRestriction h u := by
  apply ext_inner_right ℂ
  intro v
  have hL : Continuous (fun v : Fock.Space => ⟪Fock.Field.creationRestriction (f+h) u,v⟫_ℂ) :=
    continuous_const.inner continuous_id
  have hR : Continuous (fun v : Fock.Space =>
      ⟪Fock.Field.creationRestriction f u + Fock.Field.creationRestriction h u,v⟫_ℂ) :=
    continuous_const.inner continuous_id
  have he := hL.ext_on Fock.numberFormEmbedding_dense hR (by
    rintro v ⟨w,rfl⟩
    change ⟪Fock.Field.creationRestriction (f+h) u,Fock.numberFormEmbedding w⟫_ℂ =
      ⟪Fock.Field.creationRestriction f u + Fock.Field.creationRestriction h u,Fock.numberFormEmbedding w⟫_ℂ
    rw [inner_add_left, Fock.smeared_adjoint_pairing (f+h) u w,
      Fock.smeared_adjoint_pairing f u w, Fock.smeared_adjoint_pairing h u w,
      annihilationRestriction_add_factor, inner_add_right])
  exact congrFun he v

theorem fieldRestriction_add_factor (f h : Fock.OneParticleSpace) (u : Fock.NumberFormSpace) :
    Fock.Field.fieldRestriction (f+h) u = Fock.Field.fieldRestriction f u + Fock.Field.fieldRestriction h u := by
  change Fock.Field.annihilationRestriction (f+h) u + Fock.Field.creationRestriction (f+h) u =
    (Fock.Field.annihilationRestriction f u + Fock.Field.creationRestriction f u) +
      (Fock.Field.annihilationRestriction h u + Fock.Field.creationRestriction h u)
  rw [annihilationRestriction_add_factor, creationRestriction_add_factor]
  abel

theorem smearedForm_add_factor (P : Fock.Momentum) (f h : Fock.OneParticleSpace) :
    Interaction.smearedForm P (f+h) = Interaction.smearedForm P f + Interaction.smearedForm P h := by
  ext w u
  change ⟪Energy.embedding P w,Fock.Field.fieldRestriction (f+h) (Energy.numberCoordinates P u)⟫_ℂ =
    ⟪Energy.embedding P w,Fock.Field.fieldRestriction f (Energy.numberCoordinates P u)⟫_ℂ +
      ⟪Energy.embedding P w,Fock.Field.fieldRestriction h (Energy.numberCoordinates P u)⟫_ℂ
  rw [fieldRestriction_add_factor, inner_add_right]

theorem smearedForm_zero_factor (P : Fock.Momentum) : Interaction.smearedForm P 0 = 0 := by
  ext w u
  change Interaction.smearedPairing P 0 w u = 0
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [norm_zero, mul_zero, zero_mul] using Interaction.smearedPairing_mixed_bound P 0 w u

def energyInteractionAddHom (P : Fock.Momentum) : Fock.OneParticleSpace →+ MathPhys.BoundedForm (EnergySpace P) where
  toFun := Interaction.smearedForm P
  map_zero' := smearedForm_zero_factor P
  map_add' := smearedForm_add_factor P

end WeakCoupling.Interaction.Bounds

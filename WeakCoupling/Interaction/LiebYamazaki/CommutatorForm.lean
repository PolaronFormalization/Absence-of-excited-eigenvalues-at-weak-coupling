module

public import WeakCoupling.Fock.Commutators.Creation
public import WeakCoupling.Interaction.Bounds.Kinetic

/-!
# Commutator Form

The real diagonal commutator form, before any high-cutoff estimate.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

def coreSkewField (f : Fock.OneParticleSpace) (u : Fock.Core.domain) : Fock.Space :=
  Fock.Field.creationRestriction f (Fock.Core.numberLift u) - Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)

theorem coreSkewField_diagonal_real (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    (⟪(u : Fock.Space),coreSkewField f u⟫_ℂ).re = 0 := by
  have h := congrArg Complex.re (Fock.Commutators.core_creation_pairing f u u)
  have hs := inner_re_symm (𝕜 := ℂ) (Fock.Field.creationRestriction f (Fock.Core.numberLift u)) (u : Fock.Space)
  simp only [RCLike.re_eq_complex_re] at hs
  change (⟪(u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u) -
    Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re = 0
  rw [inner_sub_right,Complex.sub_re]
  linarith

theorem coreField_diagonal_real (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    (⟪(u : Fock.Space),Fock.Field.fieldRestriction f (Fock.Core.numberLift u)⟫_ℂ).re =
      2 * (⟪(u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re := by
  have h := coreSkewField_diagonal_real f u
  change (⟪(u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u) -
    Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re = 0 at h
  rw [inner_sub_right,Complex.sub_re] at h
  change (⟪(u : Fock.Space),Fock.Field.annihilationRestriction f (Fock.Core.numberLift u) +
    Fock.Field.creationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re = _
  rw [inner_add_right,Complex.add_re]
  linarith

theorem momentum_creation_diagonal_real (a : Fin 3) (S : ℕ) (hS : 1 ≤ S)
    (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) :
    (⟪(u : Fock.Space),Fock.Field.creationRestriction (Fock.Commutators.momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ).re =
      (⟪(Fock.Commutators.coreMomentumAction a u : Fock.Space),coreSkewField f u⟫_ℂ).re := by
  have hc := congrArg (fun z : Fock.Space => (⟪(u : Fock.Space),z⟫_ℂ).re)
    (Fock.Commutators.creation_momentum_action a S hS f hf u)
  have hp := congrArg Complex.re (Fock.Commutators.coreMomentum_pairing a u (Fock.Commutators.coreCreationAction S hS f hf u))
  have ha := congrArg Complex.re (Fock.Commutators.core_annihilation_pairing f u (Fock.Commutators.coreMomentumAction a u))
  have hs := inner_re_symm (𝕜 := ℂ) (Fock.Field.annihilationRestriction f (Fock.Core.numberLift u))
    (Fock.Commutators.coreMomentumAction a u : Fock.Space)
  simp only [RCLike.re_eq_complex_re] at hs
  change (⟪(u : Fock.Space),(Fock.Commutators.coreMomentumAction a (Fock.Commutators.coreCreationAction S hS f hf u) : Fock.Space)⟫_ℂ).re =
    (⟪(u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift (Fock.Commutators.coreMomentumAction a u)) +
      Fock.Field.creationRestriction (Fock.Commutators.momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ).re at hc
  rw [inner_add_right,Complex.add_re] at hc
  change (⟪(Fock.Commutators.coreMomentumAction a u : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re =
    (⟪(u : Fock.Space),(Fock.Commutators.coreMomentumAction a (Fock.Commutators.coreCreationAction S hS f hf u) : Fock.Space)⟫_ℂ).re at hp
  change _ = (⟪(Fock.Commutators.coreMomentumAction a u : Fock.Space),
    Fock.Field.creationRestriction f (Fock.Core.numberLift u) - Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)⟫_ℂ).re
  rw [inner_sub_right,Complex.sub_re]
  linarith

theorem coreSkewField_kinetic_shift_real (P : Fock.Momentum) (a : Fin 3)
    (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    (⟪Interaction.Bounds.coreKineticComponent P a u,coreSkewField f u⟫_ℂ).re =
      (⟪(Fock.Commutators.coreMomentumAction a u : Fock.Space),coreSkewField f u⟫_ℂ).re := by
  change (⟪(Fock.Commutators.coreMomentumAction a u : Fock.Space) - (P a : ℂ) • (u : Fock.Space),
    coreSkewField f u⟫_ℂ).re = _
  rw [inner_sub_left,inner_smul_left]
  simp only [Complex.sub_re,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,coreSkewField_diagonal_real,mul_zero]

theorem momentum_field_commutator_form (P : Fock.Momentum) (a : Fin 3) (S : ℕ) (hS : 1 ≤ S)
    (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) :
    (⟪(u : Fock.Space),Fock.Field.fieldRestriction (Fock.Commutators.momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ).re =
      2 * (⟪Interaction.Bounds.coreKineticComponent P a u,coreSkewField f u⟫_ℂ).re := by
  rw [coreField_diagonal_real,momentum_creation_diagonal_real a S hS f hf u,
    coreSkewField_kinetic_shift_real]

end WeakCoupling.Interaction.LiebYamazaki
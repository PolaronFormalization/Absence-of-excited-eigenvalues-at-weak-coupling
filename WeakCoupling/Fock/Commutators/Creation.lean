module

public import WeakCoupling.Fock.Commutators.Annihilation

/-!
# The creation-momentum commutator

Core pairing identities for momentum, creation, and annihilation determine the creation
commutator. The resulting operator identity includes the field with the momentum-
weighted smearing function.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreCreationAction (S : ℕ) (hS : 1 ≤ S) (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨Fock.Field.creationRestriction f (Fock.Core.numberLift u),Fock.Core.creation_mem f u S hS hf⟩

theorem coreMomentum_pairing (a : Fin 3) (w u : Fock.Core.domain) :
    ⟪(coreMomentumAction a w : Fock.Space),(u : Fock.Space)⟫_ℂ =
      ⟪(w : Fock.Space),(coreMomentumAction a u : Fock.Space)⟫_ℂ :=
  Energy.Domains.multiplier_symmetric (fun n K => Fock.sectorMomentum n K a)
    (coreMomentumInput a w) (coreMomentumInput a u)

theorem core_creation_pairing (f : Fock.OneParticleSpace) (w u : Fock.Core.domain) :
    ⟪Fock.Field.creationRestriction f (Fock.Core.numberLift w),(u : Fock.Space)⟫_ℂ =
      ⟪(w : Fock.Space),Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)⟫_ℂ := by
  simpa only [Fock.Core.numberLift_embedding] using Fock.smeared_adjoint_pairing f (Fock.Core.numberLift w) (Fock.Core.numberLift u)

theorem core_annihilation_pairing (f : Fock.OneParticleSpace) (w u : Fock.Core.domain) :
    ⟪Fock.Field.annihilationRestriction f (Fock.Core.numberLift w),(u : Fock.Space)⟫_ℂ =
      ⟪(w : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift u)⟫_ℂ := by
  rw [← inner_conj_symm (Fock.Field.annihilationRestriction f (Fock.Core.numberLift w)) (u : Fock.Space),
    ← core_creation_pairing f u w, inner_conj_symm]

theorem creation_momentum_pairing (a : Fin 3) (S : ℕ) (hS : 1 ≤ S) (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u w : Fock.Core.domain) :
    ⟪(w : Fock.Space),
      (coreMomentumAction a (coreCreationAction S hS f hf u) : Fock.Space)⟫_ℂ =
      ⟪(w : Fock.Space),
        Fock.Field.creationRestriction f (Fock.Core.numberLift (coreMomentumAction a u)) +
          Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ := by
  have he : Fock.Field.annihilationRestriction f (Fock.Core.numberLift (coreMomentumAction a w)) =
      (coreMomentumAction a (coreAnnihilationAction f w) : Fock.Space) +
        Fock.Field.annihilationRestriction (momentumSmearing a S f) (Fock.Core.numberLift w) := by
    rw [annihilation_momentum_action a S f hf w]
    abel
  calc
    _ = ⟪(coreMomentumAction a w : Fock.Space),
        (coreCreationAction S hS f hf u : Fock.Space)⟫_ℂ :=
      (coreMomentum_pairing a w (coreCreationAction S hS f hf u)).symm
    _ = ⟪Fock.Field.annihilationRestriction f (Fock.Core.numberLift (coreMomentumAction a w)),
        (u : Fock.Space)⟫_ℂ := (core_annihilation_pairing f (coreMomentumAction a w) u).symm
    _ = ⟪(coreMomentumAction a (coreAnnihilationAction f w) : Fock.Space),
        (u : Fock.Space)⟫_ℂ +
        ⟪Fock.Field.annihilationRestriction (momentumSmearing a S f) (Fock.Core.numberLift w),
          (u : Fock.Space)⟫_ℂ := by rw [he,inner_add_left]
    _ = ⟪(coreAnnihilationAction f w : Fock.Space),
        (coreMomentumAction a u : Fock.Space)⟫_ℂ +
        ⟪(w : Fock.Space),Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ := by
      rw [coreMomentum_pairing,core_annihilation_pairing]
    _ = ⟪(w : Fock.Space),Fock.Field.creationRestriction f (Fock.Core.numberLift (coreMomentumAction a u))⟫_ℂ +
        ⟪(w : Fock.Space),Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ := by
      change ⟪Fock.Field.annihilationRestriction f (Fock.Core.numberLift w),(coreMomentumAction a u : Fock.Space)⟫_ℂ + _ = _
      rw [core_annihilation_pairing]
    _ = _ := (inner_add_right _ _ _).symm

theorem creation_momentum_action (a : Fin 3) (S : ℕ) (hS : 1 ≤ S) (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) :
    (coreMomentumAction a (coreCreationAction S hS f hf u) : Fock.Space) =
      Fock.Field.creationRestriction f (Fock.Core.numberLift (coreMomentumAction a u)) +
        Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u) := by
  apply ext_inner_left ℂ
  intro z
  have hc : IsClosed {w : Fock.Space |
      ⟪w,(coreMomentumAction a (coreCreationAction S hS f hf u) : Fock.Space)⟫_ℂ =
        ⟪w,Fock.Field.creationRestriction f (Fock.Core.numberLift (coreMomentumAction a u)) +
          Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u)⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  apply closure_minimal (s := (Fock.Core.domain : Set Fock.Space)) _ hc (Fock.Core.domain_dense z)
  intro w hw
  exact creation_momentum_pairing a S hS f hf u ⟨w,hw⟩

theorem creation_momentum_commutator (a : Fin 3) (S : ℕ) (hS : 1 ≤ S) (f : Fock.OneParticleSpace)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0)
    (u : Fock.Core.domain) :
    (coreMomentumAction a (coreCreationAction S hS f hf u) : Fock.Space) -
      Fock.Field.creationRestriction f (Fock.Core.numberLift (coreMomentumAction a u)) =
        Fock.Field.creationRestriction (momentumSmearing a S f) (Fock.Core.numberLift u) := by
  rw [creation_momentum_action a S hS f hf u]
  abel

end WeakCoupling.Fock.Commutators

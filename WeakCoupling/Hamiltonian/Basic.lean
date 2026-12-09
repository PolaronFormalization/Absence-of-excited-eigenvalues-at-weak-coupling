module

public import WeakCoupling.Interaction.Identification
public import Froehlich.Coupling.Fiber

/-!
# Hamiltonian — Basic

The coupling-dependent form estimates are packaged as coercive forms. Associated-
operator uniqueness identifies their singular operator with the signed Hamiltonian from
the library.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

theorem form_upper (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u : EnergySpace P) :
    (Analysis.uniformTotalForm (Interaction.fiberUniformData g P) i u u).re +
        (Interaction.globalRemainder g+1)*‖Energy.embedding P u‖^2 ≤
      (2+2*Interaction.globalRemainder g)*‖u‖^2 := by
  have hd := Analysis.uniformIndexPerturbation_bound (Interaction.fiberUniformData g P) i u
  have hp := (le_abs_self (Analysis.uniformIndexPerturbation
    (Interaction.fiberUniformData g P) i u u).re).trans
      ((Complex.abs_re_le_norm _).trans hd)
  change (Analysis.uniformIndexPerturbation (Interaction.fiberUniformData g P) i u u).re ≤
    (1/2 : ℝ)*(Energy.Domains.freeForm P u u).re + Interaction.globalRemainder g*‖Energy.embedding P u‖^2 at hp
  have hn : 0 ≤ (Energy.Domains.freeForm P u u).re := by
    rw [Energy.Domains.freeForm_physical_energy]
    exact Interaction.freeEnergy_nonneg P _
  have hb := Interaction.globalRemainder_nonneg g
  have hm := mul_nonneg hb hn
  rw [← Energy.Domains.freeForm_shifted_norm P u]
  change (Energy.Domains.freeForm P u u).re +
      (Analysis.uniformIndexPerturbation (Interaction.fiberUniformData g P) i u u).re +
        (Interaction.globalRemainder g+1)*‖Energy.embedding P u‖^2 ≤ _
  nlinarith [sq_nonneg ‖Energy.embedding P u‖]

def form (g : ℝ) (P : Fock.Momentum) (i : Option Analysis.PositiveCutoff) :
    MathPhys.CoerciveForm (EnergySpace P) Fock.Space where
  embedding := Energy.embedding P
  embedding_injective := Energy.embedding_injective P
  embedding_dense := Energy.embedding_dense P
  form := Analysis.uniformTotalForm (Interaction.fiberUniformData g P) i
  hermitian := Analysis.uniformTotalForm_hermitian (Interaction.fiberUniformData g P) i
  continuous_form := (Energy.Domains.freeForm_continuous P).add
    (Analysis.uniformIndexPerturbation_continuous (Interaction.fiberUniformData g P) i)
  shift := Interaction.globalRemainder g+1
  lower := 1/2
  upper := 2+2*Interaction.globalRemainder g
  lower_pos := by norm_num
  lower_le_upper := by linarith [Interaction.globalRemainder_nonneg g]
  lower_bound u := by
    have h := (Analysis.uniform_shift_bounds (Interaction.fiberUniformData g P) i u).1
    change (1-(1/2 : ℝ))*‖u‖^2 ≤
      (Analysis.uniformTotalForm (Interaction.fiberUniformData g P) i u u).re +
        (Interaction.globalRemainder g+1)*‖Energy.embedding P u‖^2 at h
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num] at h
    exact h
  upper_bound := form_upper g P i

theorem form_singular_apply (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    (form g P none).form w u = Energy.Domains.freeForm P w u + Interaction.form g P w u := rfl

theorem form_cutoff_apply (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (w u : EnergySpace P) :
    (form g P (some Λ)).form w u =
      Energy.Domains.freeForm P w u + Interaction.cutoffForm g Λ.val Λ.property P w u := by
  change Analysis.uniformTotalForm (Interaction.fiberUniformData g P) (some Λ) w u = _
  rw [Analysis.uniformTotalForm, Analysis.uniformIndexPerturbation_some]
  rfl

/-- The weak-coupling form estimates describe the library's signed Hamiltonian. -/
theorem form_associatedOperator (g : ℝ) (P : Fock.Momentum) :
    (form g P none).associatedOperator = hamiltonian g P := by
  symm
  apply (form g P none).associatedOperator_eq_of_form_identity _
    (Froehlich.Signed.Fiber.hamiltonian_isSelfAdjoint g P)
  intro x
  refine ⟨(Froehlich.Signed.Fiber.form g P).formCoordinate x, ?_, ?_⟩
  · change Energy.embedding P _ = (x : Fock.Space)
    rw [Energy.embedding_eq]
    exact (Froehlich.Signed.Fiber.form g P).formCoordinate_embedding x
  · intro w
    rw [form_singular_apply, Interaction.freeForm_eq,
      Interaction.form_eq]
    change Froehlich.Fiber.freeForm P w _ + Froehlich.Signed.Fiber.interaction g P w _ =
      ⟪Energy.embedding P w, hamiltonian g P x⟫_ℂ
    rw [Energy.embedding_eq]
    exact (Froehlich.Signed.Fiber.form g P).associatedOperator_form_identity x w

def cutoff (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    Fock.Space →ₗ.[ℂ] Fock.Space :=
  MathPhys.CoerciveForm.associatedOperator (form g P (some Λ))

theorem domain (g : ℝ) (P : Fock.Momentum) (u : Fock.Space) :
    u ∈ (hamiltonian g P).domain ↔
      ∃ x : EnergySpace P, Energy.embedding P x = u ∧ ∃ f : Fock.Space,
        ∀ w : EnergySpace P, Energy.Domains.freeForm P w x + Interaction.form g P w x =
          ⟪Energy.embedding P w,f⟫_ℂ := by
  rw [← form_associatedOperator]
  exact (form g P none).associatedOperator_domain_iff u

end WeakCoupling.Hamiltonian

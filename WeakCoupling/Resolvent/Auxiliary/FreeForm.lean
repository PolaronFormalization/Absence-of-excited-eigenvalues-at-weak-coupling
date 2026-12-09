module

public import WeakCoupling.Resolvent.Auxiliary.FreeNorm
public import WeakCoupling.Resolvent.Auxiliary.Sandwich

/-!
# Normalization of the free form

The auxiliary weight turns the shifted free quadratic form into the Hilbert-space inner product. Polarization extends the norm identity to the complete sesquilinear form.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

include hn in
theorem freeForm_normalization (w u : AuxiliaryEnergySpace n e p he.2) :
    Energy.Domains.freeForm (-p) (toEnergy n e p he.2 w) (toEnergy n e p he.2 u) +
      ((1-(n : ℝ)-e : ℝ) : ℂ) *
        ⟪Energy.embedding (-p) (toEnergy n e p he.2 w),
          Energy.embedding (-p) (toEnergy n e p he.2 u)⟫_ℂ = ⟪w,u⟫_ℂ := by
  let L := toEnergy n e p he.2
  let J := (Energy.embedding (-p)).comp L
  let c : ℝ := (n : ℝ)+e
  let b : MathPhys.Form (AuxiliaryEnergySpace n e p he.2) :=
    Analysis.embeddingForm L - (c : ℂ) • Analysis.embeddingForm J - innerₛₗ ℂ
  have hb : ∀ v z, b v z = star (b z v) := by
    intro v z
    change ⟪L v,L z⟫_ℂ - (c : ℂ)*⟪J v,J z⟫_ℂ - ⟪v,z⟫_ℂ =
      star (⟪L z,L v⟫_ℂ - (c : ℂ)*⟪J z,J v⟫_ℂ - ⟪z,v⟫_ℂ)
    simp only [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,inner_conj_symm]
    ring
  have hd : ∀ v, ‖b v v‖ ≤ (0 : ℝ)*‖v‖^2 := by
    intro v
    have ha := weighted_norm_identity n e p hn he v
    have hx := Energy.embedding_norm_identity (-p) (L v)
    have hj : J v = fullEmbedding n e p he.2 (v : AuxiliaryFullEnergy n e p he.2) :=
      toEnergy_physical n e p hn he v
    change ‖L v‖^2 = ‖J v‖^2 + Energy.freeEnergy (-p) (J v) at hx
    rw [hj] at hx
    have hr : ‖L v‖^2 - c*‖J v‖^2 - ‖v‖^2 = 0 := by
      rw [hj]
      dsimp only [c]
      nlinarith
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_zero] at hc
    have hz : b v v = 0 := by
      change ⟪L v,L v⟫_ℂ - (c : ℂ)*⟪J v,J v⟫_ℂ - ⟪v,v⟫_ℂ = 0
      rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
      exact hc
    rw [hz,norm_zero,zero_mul]
  have hbound := MathPhys.Form.norm_le_of_diagonal_bound b hb (show (0 : ℝ) ≤ 0 by norm_num) hd w u
  have hz : b w u = 0 := norm_eq_zero.mp
    (le_antisymm (by simpa only [zero_mul] using hbound) (norm_nonneg _))
  change ⟪L w,L u⟫_ℂ - (c : ℂ)*⟪J w,J u⟫_ℂ - ⟪w,u⟫_ℂ = 0 at hz
  rw [Energy.Domains.freeForm_apply]
  change ⟪L w,L u⟫_ℂ - ⟪J w,J u⟫_ℂ + ((1-(n : ℝ)-e : ℝ) : ℂ)*⟪J w,J u⟫_ℂ = ⟪w,u⟫_ℂ
  dsimp only [c] at hz
  push_cast
  push_cast at hz
  linear_combination hz

include hn in
theorem energyLift_freeForm (w u : Hamiltonian.HighSectorSpace n) :
    Energy.Domains.freeForm (-p) (energyLift n e p he.2 w) (energyLift n e p he.2 u) +
      ((1-(n : ℝ)-e : ℝ) : ℂ) *
        ⟪Energy.embedding (-p) (energyLift n e p he.2 w),
          Energy.embedding (-p) (energyLift n e p he.2 u)⟫_ℂ = ⟪w,u⟫_ℂ := by
  have h := freeForm_normalization n e p hn he
    (freeInverseEnergy n e p he.2 w) (freeInverseEnergy n e p he.2 u)
  rw [LinearIsometryEquiv.inner_map_map] at h
  exact h

end WeakCoupling.Resolvent.Auxiliary

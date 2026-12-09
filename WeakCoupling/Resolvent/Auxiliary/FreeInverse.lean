module

public import WeakCoupling.Resolvent.Auxiliary.Sandwich
public import WeakCoupling.Energy.Domains.MultiplierSymmetry

/-!
# The inverse free weight

The physical free inverse is multiplication by the reciprocal auxiliary weight. Its sector formula, graph membership, norm bound, and self-adjointness are proved.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

theorem physicalFreeInverse_ae (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (f : Hamiltonian.HighSectorSpace n) :
    (fun K => (((weight n e p m K)⁻¹ : ℝ) : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((physicalFreeInverse n e p he f : Fock.Space) m) := by
  let u := freeInverseEnergy n e p he f
  have hu := weightedCoordinates_physical n m e p he u
  have hc : weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he) = (f : Fock.Space) := by
    have h := congrArg (fun z : Hamiltonian.HighSectorSpace n => (z : Fock.Space))
      ((energyCoordinates n e p he).apply_symm_apply f)
    rw [energyCoordinates_val] at h
    exact h
  have hg : fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he) =
      (physicalFreeInverse n e p he f : Fock.Space) := rfl
  rw [hc,hg] at hu
  filter_upwards [hu] with K hK
  let z : ℂ := Energy.physicalSector m ((physicalFreeInverse n e p he f : Fock.Space) m) K
  let v : ℂ := Energy.physicalSector m ((f : Fock.Space) m) K
  have hEq : (weight n e p m K : ℂ)*z = v := hK
  change (((weight n e p m K)⁻¹ : ℝ) : ℂ)*v = z
  have hW : (weight n e p m K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (weight_ge_one n m e p he K)))
  rw [Complex.ofReal_inv,← hEq]
  field_simp [hW]

theorem physicalFreeInverse_graph (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (f : Hamiltonian.HighSectorSpace n) :
    ((f : Fock.Space),(physicalFreeInverse n e p he f : Fock.Space)) ∈
      (Energy.Domains.multiplier (fun m K => (weight n e p m K)⁻¹)).graph :=
  (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr (fun m => physicalFreeInverse_ae n m e p he f)

theorem physicalFreeInverse_norm_le (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    ‖physicalFreeInverse n e p he‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have h := Energy.Domains.inclusion_norm_le (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)
    (freeInverseEnergy n e p he f : AuxiliaryFullEnergy n e p he)
  change ‖(physicalFreeInverse n e p he f : Fock.Space)‖ ≤ _ at h
  change ‖(physicalFreeInverse n e p he f : Fock.Space)‖ ≤ 1*‖f‖
  rw [one_mul]
  exact h.trans_eq ((freeInverseEnergy n e p he).norm_map f)

theorem physicalFreeInverse_isSelfAdjoint (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    (physicalFreeInverse n e p he).adjoint = physicalFreeInverse n e p he := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  let A := Energy.Domains.multiplier (fun m K => (weight n e p m K)⁻¹)
  obtain ⟨af,haf⟩ := A.mem_graph_iff'.mp (physicalFreeInverse_graph n e p he f)
  obtain ⟨ah,hah⟩ := A.mem_graph_iff'.mp (physicalFreeInverse_graph n e p he h)
  have hs := Energy.Domains.multiplier_symmetric (fun m K => (weight n e p m K)⁻¹) af ah
  have haf1 : (af : Fock.Space) = (f : Fock.Space) := congrArg Prod.fst haf
  have haf2 : A af = (physicalFreeInverse n e p he f : Fock.Space) := congrArg Prod.snd haf
  have hah1 : (ah : Fock.Space) = (h : Fock.Space) := congrArg Prod.fst hah
  have hah2 : A ah = (physicalFreeInverse n e p he h : Fock.Space) := congrArg Prod.snd hah
  change ⟪A af,(ah : Fock.Space)⟫_ℂ = ⟪(af : Fock.Space),A ah⟫_ℂ at hs
  rw [haf2,hah1,haf1,hah2] at hs
  exact hs

end WeakCoupling.Resolvent.Auxiliary

module

public import WeakCoupling.Resolvent.Auxiliary.Weights
public import WeakCoupling.Energy.Domains.WeightedConjugation
public import WeakCoupling.Hamiltonian.Sectors

/-!
# The auxiliary energy space

A weighted Fock graph is restricted to the sectors above the chosen particle threshold. Weighted coordinates identify this complete energy space isometrically with the physical high-sector Hilbert space.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Auxiliary

def weightedGraph (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Analysis.WeightedGraph Fock.Space Fock.Space :=
  Energy.Domains.weightedGraph (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)

abbrev AuxiliaryFullEnergy (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :=
  Analysis.WeightedDomain (weightedGraph n e p he)

def weightedCoordinates (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryFullEnergy n e p he ≃ₗᵢ[ℂ] Fock.Space :=
  Energy.Domains.coordinates (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)

def fullEmbedding (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryFullEnergy n e p he →L[ℂ] Fock.Space :=
  Energy.Domains.inclusion (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)

def highProjection (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryFullEnergy n e p he →L[ℂ] AuxiliaryFullEnergy n e p he :=
  (weightedCoordinates n e p he).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Fock.highSectorProjection n).comp
      (weightedCoordinates n e p he).toLinearIsometry.toContinuousLinearMap)

theorem highProjection_physical (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryFullEnergy n e p he) :
    fullEmbedding n e p he (highProjection n e p he u) =
      Fock.highSectorProjection n (fullEmbedding n e p he u) := by
  let G := Energy.Domains.sectorWeightGraph (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)
  change Energy.sumGraphEmbedding G
    (weightedCoordinates n e p he
      ((weightedCoordinates n e p he).symm
        (Fock.highSectorProjection n (weightedCoordinates n e p he u)))) =
      Fock.highSectorProjection n (Energy.sumGraphEmbedding G (weightedCoordinates n e p he u))
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext m
  change (G m).embedding ((Fock.highSectorProjection n (weightedCoordinates n e p he u)) m) = _
  rw [Fock.highSectorProjection_apply,Fock.highSectorProjection_apply]
  by_cases hnm : n ≤ m
  · rw [ite_eq_left hnm,ite_eq_left hnm]
    rfl
  · rw [ite_eq_right hnm,ite_eq_right hnm]
    exact (G m).embedding.map_zero

abbrev AuxiliaryEnergySpace (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :=
  (ContinuousLinearMap.id ℂ (AuxiliaryFullEnergy n e p he) - highProjection n e p he).ker

theorem energy_mem_iff (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryFullEnergy n e p he) :
    u ∈ AuxiliaryEnergySpace n e p he ↔ highProjection n e p he u = u := by
  change u - highProjection n e p he u = 0 ↔ highProjection n e p he u = u
  exact sub_eq_zero.trans eq_comm

def energyCoordinates (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryEnergySpace n e p he ≃ₗᵢ[ℂ] Hamiltonian.HighSectorSpace n where
  toLinearEquiv :=
    { toFun := fun u => ⟨weightedCoordinates n e p he u,by
        apply (Hamiltonian.highSector_mem_iff n _).mpr
        have h := congrArg (weightedCoordinates n e p he)
          ((energy_mem_iff n e p he u).mp u.property)
        change weightedCoordinates n e p he
          ((weightedCoordinates n e p he).symm
            (Fock.highSectorProjection n (weightedCoordinates n e p he u))) =
          weightedCoordinates n e p he u at h
        rw [LinearIsometryEquiv.apply_symm_apply] at h
        exact h⟩
      invFun := fun v => ⟨(weightedCoordinates n e p he).symm v,by
        apply (energy_mem_iff n e p he _).mpr
        change (weightedCoordinates n e p he).symm
          (Fock.highSectorProjection n (weightedCoordinates n e p he
            ((weightedCoordinates n e p he).symm v))) =
          (weightedCoordinates n e p he).symm v
        rw [LinearIsometryEquiv.apply_symm_apply,(Hamiltonian.highSector_mem_iff n v).mp v.property]⟩
      left_inv := by
        intro u
        apply Subtype.ext
        exact (weightedCoordinates n e p he).symm_apply_apply u
      right_inv := by
        intro v
        apply Subtype.ext
        exact (weightedCoordinates n e p he).apply_symm_apply v
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  norm_map' u := (weightedCoordinates n e p he).norm_map u

def energyEmbedding (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryEnergySpace n e p he →L[ℂ] Hamiltonian.HighSectorSpace n :=
  ((fullEmbedding n e p he).comp (AuxiliaryEnergySpace n e p he).subtypeL).codRestrict _ (by
    intro u
    apply (Hamiltonian.highSector_mem_iff n _).mpr
    change Fock.highSectorProjection n (fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he)) =
      fullEmbedding n e p he (u : AuxiliaryFullEnergy n e p he)
    rw [← highProjection_physical,
      (energy_mem_iff n e p he u).mp u.property])

/-- The energy-valued free inverse is an onto isometry. -/
def freeInverseEnergy (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n ≃ₗᵢ[ℂ] AuxiliaryEnergySpace n e p he :=
  (energyCoordinates n e p he).symm

end WeakCoupling.Resolvent.Auxiliary

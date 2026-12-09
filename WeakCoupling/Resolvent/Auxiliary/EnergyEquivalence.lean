module

public import WeakCoupling.Resolvent.Auxiliary.ReverseMap

/-!
# Equivalence of the two energy spaces

The forward and reverse weight comparisons are inverse bounded maps between the auxiliary energy space and the compressed fiber energy space. Both maps preserve their physical embeddings.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Resolvent.Auxiliary

theorem fullEmbedding_injective (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Function.Injective (fullEmbedding n e p he) :=
  Energy.Domains.inclusion_injective (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K)

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

def toHighEnergy : AuxiliaryEnergySpace n e p he.2 →L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  (toEnergy n e p he.2).codRestrict _ (by
    intro u
    apply (Hamiltonian.highEnergy_mem_iff (-p) n _).mpr
    apply Energy.embedding_injective (-p)
    rw [Energy.highProjection_intertwines,toEnergy_physical n e p hn he,
      ← energyEmbedding_val]
    exact (Hamiltonian.highSector_mem_iff n (energyEmbedding n e p he.2 u)).mp
      (energyEmbedding n e p he.2 u).property)

def fromHighEnergy : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] AuxiliaryEnergySpace n e p he.2 :=
  ((fromEnergyFull n e p he.2).comp (Hamiltonian.HighEnergySpace (-p) n).subtypeL).codRestrict _ (by
    intro u
    apply (energy_mem_iff n e p he.2 _).mpr
    apply fullEmbedding_injective n e p he.2
    change fullEmbedding n e p he.2
      (highProjection n e p he.2 (fromEnergyFull n e p he.2 (u : EnergySpace (-p)))) =
      fullEmbedding n e p he.2 (fromEnergyFull n e p he.2 (u : EnergySpace (-p)))
    rw [highProjection_physical,fromEnergyFull_physical n e p he,
      ← Energy.highProjection_intertwines,(Hamiltonian.highEnergy_mem_iff (-p) n u).mp u.property])

theorem fromHighEnergy_to (u : AuxiliaryEnergySpace n e p he.2) :
    fromHighEnergy n e p he (toHighEnergy n e p hn he u) = u := by
  apply Subtype.ext
  apply fullEmbedding_injective n e p he.2
  change fullEmbedding n e p he.2
    (fromEnergyFull n e p he.2 (toEnergy n e p he.2 u)) =
      fullEmbedding n e p he.2 (u : AuxiliaryFullEnergy n e p he.2)
  rw [fromEnergyFull_physical n e p he,toEnergy_physical n e p hn he]

theorem toHighEnergy_from (u : Hamiltonian.HighEnergySpace (-p) n) :
    toHighEnergy n e p hn he (fromHighEnergy n e p he u) = u := by
  apply Subtype.ext
  apply Energy.embedding_injective (-p)
  change Energy.embedding (-p)
    (toEnergy n e p he.2 (fromHighEnergy n e p he u)) =
      Energy.embedding (-p) (u : EnergySpace (-p))
  rw [toEnergy_physical n e p hn he]
  change fullEmbedding n e p he.2
    (fromEnergyFull n e p he.2 (u : EnergySpace (-p))) = _
  exact fromEnergyFull_physical n e p he u

def highEnergyEquivalence :
    AuxiliaryEnergySpace n e p he.2 ≃L[ℂ] Hamiltonian.HighEnergySpace (-p) n where
  toLinearEquiv :=
    { toLinearMap := (toHighEnergy n e p hn he).toLinearMap
      invFun := fromHighEnergy n e p he
      left_inv := fromHighEnergy_to n e p hn he
      right_inv := toHighEnergy_from n e p hn he }
  continuous_toFun := (toHighEnergy n e p hn he).continuous
  continuous_invFun := (fromHighEnergy n e p he).continuous

theorem highEnergyEquivalence_norm_le (u : AuxiliaryEnergySpace n e p he.2) :
    ‖highEnergyEquivalence n e p hn he u‖ ≤ Real.sqrt 3 * ‖u‖ :=
  toEnergy_norm_le n e p he.2 u

theorem highEnergyEquivalence_symm_norm_le (u : Hamiltonian.HighEnergySpace (-p) n) :
    ‖(highEnergyEquivalence n e p hn he).symm u‖ ≤ Real.sqrt (5/4 : ℝ) * ‖u‖ :=
  fromEnergyFull_norm_le n e p he.2 u

end WeakCoupling.Resolvent.Auxiliary

module

public import WeakCoupling.Resolvent.Auxiliary.EnergyEquivalence
public import WeakCoupling.Energy.Domains.FreeForm

/-!
# The auxiliary weighted norm

Summing the sector identities expresses the auxiliary energy norm as the shifted free energy. The terms below the sector threshold vanish by support.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

include hn in
theorem weighted_sector_norm_identity (u : AuxiliaryEnergySpace n e p he.2) (m : ℕ) :
    (∫ K, (weight n e p m K)^2 *
      ‖Energy.physicalSector m (Energy.embedding (-p) (toEnergy n e p he.2 u) m) K‖^2
        ∂Fock.sectorMeasure m) =
      Energy.freeSectorEnergy (-p) m (Energy.embedding (-p) (toEnergy n e p he.2 u) m) +
      (1-(n : ℝ)-e)*‖Energy.embedding (-p) (toEnergy n e p he.2 u) m‖^2 := by
  let x := toEnergy n e p he.2 u
  let v : Fock.Space := Energy.embedding (-p) x
  change (∫ K, (weight n e p m K)^2 * ‖Energy.physicalSector m (v m) K‖^2
    ∂Fock.sectorMeasure m) = Energy.freeSectorEnergy (-p) m (v m) + (1-(n : ℝ)-e)*‖v m‖^2
  have hf := Energy.freeSectorEnergy_integrable (-p) x m
  have hp := (Lp.memLp (Energy.physicalSector m (v m))).integrable_norm_pow
    (p := 2) (by norm_num)
  have hae : (fun K => (weight n e p m K)^2 * ‖Energy.physicalSector m (v m) K‖^2)
      =ᵐ[Fock.sectorMeasure m]
      (fun K => Froehlich.Fiber.freeSymbol (-p) m K * ‖Energy.physicalSector m (v m) K‖^2 +
        (1-(n : ℝ)-e)*‖Energy.physicalSector m (v m) K‖^2) := by
    by_cases hnm : n ≤ m
    · apply Eventually.of_forall
      intro K
      change (weight n e p m K)^2 * ‖Energy.physicalSector m (v m) K‖^2 =
        Froehlich.Fiber.freeSymbol (-p) m K * ‖Energy.physicalSector m (v m) K‖^2 +
        (1-(n : ℝ)-e)*‖Energy.physicalSector m (v m) K‖^2
      rw [weight_sq n m e p he.2 hnm]
      ring
    · have hz : Energy.physicalSector m (v m) = (0 : Fock.AmbientSector m) := by
        change Energy.physicalSector m (Energy.embedding (-p) (toEnergy n e p he.2 u) m) = _
        rw [toEnergy_physical n e p hn he,
          physical_below n m e p he.2 u (Nat.lt_of_not_ge hnm),map_zero]
      rw [hz]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure m)] with K hK
      simp only [hK,Pi.zero_apply,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,add_zero]
  rw [integral_congr_ae hae,integral_add hf (hp.const_mul (1-(n : ℝ)-e)),integral_const_mul]
  change Energy.freeSectorEnergy (-p) m (Energy.embedding (-p) x m) +
    (1-(n : ℝ)-e)*(∫ K, ‖Energy.physicalSector m (v m) K‖^2 ∂Fock.sectorMeasure m) = _
  rw [← MathPhys.L2.norm_sq (𝕜 := ℂ),LinearIsometry.norm_map]

include hn in
theorem weighted_norm_identity (u : AuxiliaryEnergySpace n e p he.2) :
    ‖u‖^2 = Energy.freeEnergy (-p) (fullEmbedding n e p he.2 (u : AuxiliaryFullEnergy n e p he.2)) +
      (1-(n : ℝ)-e)*‖fullEmbedding n e p he.2 (u : AuxiliaryFullEnergy n e p he.2)‖^2 := by
  let x := toEnergy n e p he.2 u
  have hnorm := Energy.Domains.weighted_norm_sq (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he.2 K)
    (fun m tau K => weight_permutation n m e p tau K) (u : AuxiliaryFullEnergy n e p he.2)
  have hi := Energy.Domains.inclusion_apply (weight n e p) (weight_measurable n e p)
    (fun m K => weight_ge_one n m e p he.2 K)
    (fun m tau K => weight_permutation n m e p tau K) (u : AuxiliaryFullEnergy n e p he.2)
  have hval : Energy.Domains.physicalValue (weight n e p) (weight_measurable n e p)
      (fun m K => weight_ge_one n m e p he.2 K)
      (fun m tau K => weight_permutation n m e p tau K) (u : AuxiliaryFullEnergy n e p he.2) =
      Energy.embedding (-p) x := hi.symm.trans (toEnergy_physical n e p hn he u).symm
  rw [hval] at hnorm
  have hfs := Energy.freeSectorEnergy_summable (-p) x
  have hps := (Analysis.memℓp_two_iff_sq _).mp (Energy.embedding (-p) x).property
  have hsum : (∑' m, ∫ K, (weight n e p m K)^2 *
      ‖Energy.physicalSector m (Energy.embedding (-p) x m) K‖^2 ∂Fock.sectorMeasure m) =
      ∑' m, (Energy.freeSectorEnergy (-p) m (Energy.embedding (-p) x m) +
        (1-(n : ℝ)-e)*‖Energy.embedding (-p) x m‖^2) :=
    tsum_congr (weighted_sector_norm_identity n e p hn he u)
  rw [hsum, Summable.tsum_add hfs (hps.mul_left (1-(n : ℝ)-e)),tsum_mul_left,
    ← Fock.norm_sq_eq_tsum] at hnorm
  rw [← toEnergy_physical n e p hn he u]
  exact hnorm

end WeakCoupling.Resolvent.Auxiliary

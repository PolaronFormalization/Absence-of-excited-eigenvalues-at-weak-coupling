module

public import WeakCoupling.Interaction.Bounds.Kinetic

/-!
# Kinetic Identity

On the bounded-momentum core, the free energy splits into the sum of the shifted
momentum-component norms and the number expectation.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.Bounds

theorem coreKineticComponent_sector_identity (P : Fock.Momentum) (u : Fock.Core.domain) (n : ℕ) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) +
        (n : ℝ) * ‖(u : Fock.Space) n‖^2 =
      Energy.freeSectorEnergy P n ((u : Fock.Space) n) := by
  have hi (a : Fin 3) := fockRealMultiplier_sector_norm_sq
    (fun n K => Fock.sectorMomentum n K a-P a) (u : Fock.Space)
    (coreKineticComponent P a u) (coreKineticComponent_graph P a u) n
  have hn : Integrable (fun K => (n : ℝ) * ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2)
      (Fock.sectorMeasure n) :=
    ((Lp.memLp (Energy.physicalSector n ((u : Fock.Space) n))).integrable_norm_pow
      (p := 2) (by norm_num)).const_mul (n : ℝ)
  have hu : ‖(u : Fock.Space) n‖^2 =
      ∫ K, ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 ∂Fock.sectorMeasure n := by
    rw [← (Energy.physicalSector n).norm_map ((u : Fock.Space) n), MathPhys.L2.norm_sq (𝕜 := ℂ)]
  have hs : (∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) =
      ∫ K, ∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2 *
        ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 ∂Fock.sectorMeasure n := by
    calc
      _ = ∑ a : Fin 3, ∫ K, (Fock.sectorMomentum n K a-P a)^2 *
          ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 ∂Fock.sectorMeasure n :=
        Finset.sum_congr rfl (fun a _ => (hi a).2)
      _ = _ := (integral_finsetSum Finset.univ (fun a _ => (hi a).1)).symm
  rw [hs,hu,← integral_const_mul]
  rw [← integral_add (integrable_finsetSum Finset.univ (fun a _ => (hi a).1)) hn]
  apply integral_congr_ae
  exact Eventually.of_forall (fun K => by
    change (∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2 *
      ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2) +
        (n : ℝ) * ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 = _
    rw [← Finset.sum_mul]
    have he : (∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2) = ‖Fock.sectorMomentum n K-P‖^2 := by
      simpa using (EuclideanSpace.real_norm_sq_eq (Fock.sectorMomentum n K-P)).symm
    rw [he]
    unfold Froehlich.Fiber.freeSymbol
    ring)

theorem coreKineticNumber_identity (P : Fock.Momentum) (u : Fock.Core.domain) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u‖^2) +
        ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Fock.Core.numberLift u))‖^2 =
      Energy.freeEnergy P (u : Fock.Space) := by
  have hf := Energy.freeSectorEnergy_summable P (Fock.Core.energyLift P u)
  rw [Fock.Core.energyLift_embedding] at hf
  have hs : Summable (fun n => ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (coreKineticComponent_sector_bound P u) hf
  have hn := Fock.numberFormRoot_summable (Fock.Core.numberLift u)
  rw [Fock.Core.numberLift_embedding] at hn
  have hnorm := Fock.numberFormRoot_norm (Fock.Core.numberLift u)
  rw [Fock.Core.numberLift_embedding] at hnorm
  have hd (a : Fin 3) : Summable (fun n => ‖coreKineticComponent P a u n‖^2) :=
    (Analysis.memℓp_two_iff_sq _).mp (coreKineticComponent P a u).property
  have he : (∑' n, ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) =
      ∑ a : Fin 3, ‖coreKineticComponent P a u‖^2 := by
    rw [Summable.tsum_finsetSum (fun a _ => hd a)]
    simp_rw [← Fock.norm_sq_eq_tsum]
  rw [← he,hnorm,← Summable.tsum_add hs hn]
  apply tsum_congr
  intro n
  exact coreKineticComponent_sector_identity P u n

end WeakCoupling.Interaction.Bounds

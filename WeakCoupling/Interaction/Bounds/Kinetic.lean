module

public import WeakCoupling.Fock.Commutators.Momentum
public import WeakCoupling.Fock.Core.Lifts

/-!
# Kinetic

Shifted momentum components on the core and their free-energy control, used in the
finite-cutoff Lieb–Yamazaki calculation.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.Bounds

theorem fockRealMultiplier_sector_norm_sq
    (m : ∀ n, Fock.Configuration n → ℝ) (u v : Fock.Space)
    (hg : (u,v) ∈ (Energy.Domains.multiplier m).graph) (n : ℕ) :
    Integrable (fun K => m n K ^ 2 * ‖Energy.physicalSector n (u n) K‖^2) (Fock.sectorMeasure n) ∧
      ‖v n‖^2 = ∫ K, m n K ^ 2 * ‖Energy.physicalSector n (u n) K‖^2 ∂Fock.sectorMeasure n := by
  have ha := (Energy.Domains.multiplier_graph_ae_iff m u v).mp hg n
  have he : (fun K => ‖Energy.physicalSector n (v n) K‖^2) =ᵐ[Fock.sectorMeasure n]
      (fun K => m n K ^ 2 * ‖Energy.physicalSector n (u n) K‖^2) := by
    filter_upwards [ha] with K hk
    rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨((Lp.memLp (Energy.physicalSector n (v n))).integrable_norm_pow (p := 2) (by norm_num)).congr he, ?_⟩
  rw [← (Energy.physicalSector n).norm_map (v n), MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact integral_congr_ae he

theorem fockRealMultiplier_shift_graph
    (m : ∀ n, Fock.Configuration n → ℝ) (c : ℝ) (u v : Fock.Space)
    (hg : (u,v) ∈ (Energy.Domains.multiplier m).graph) :
    (u,v-(c : ℂ) • u) ∈ (Energy.Domains.multiplier (fun n K => m n K-c)).graph := by
  apply (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr
  intro n
  have ha := (Energy.Domains.multiplier_graph_ae_iff m u v).mp hg n
  have he : Energy.physicalSector n ((v-(c : ℂ) • u) n) =
      Energy.physicalSector n (v n) - (c : ℂ) • Energy.physicalSector n (u n) := by
    change Energy.physicalSector n (v n - (c : ℂ) • u n) = _
    rw [map_sub,map_smul]
  rw [he]
  filter_upwards [ha, Lp.coeFn_sub (Energy.physicalSector n (v n)) ((c : ℂ) • Energy.physicalSector n (u n)),
    Lp.coeFn_smul (c : ℂ) (Energy.physicalSector n (u n))] with K hk hsub hsmul
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
  rw [hsub,hsmul,← hk]
  simp only [smul_eq_mul, Complex.ofReal_sub]
  ring

def coreKineticComponent (P : Fock.Momentum) (a : Fin 3) (u : Fock.Core.domain) : Fock.Space :=
  (Fock.Commutators.coreMomentumAction a u : Fock.Space) - (P a : ℂ) • (u : Fock.Space)

theorem coreKineticComponent_graph (P : Fock.Momentum) (a : Fin 3) (u : Fock.Core.domain) :
    ((u : Fock.Space),coreKineticComponent P a u) ∈
      (Energy.Domains.multiplier (fun n K => Fock.sectorMomentum n K a-P a)).graph :=
  fockRealMultiplier_shift_graph (fun n K => Fock.sectorMomentum n K a) (P a)
    (u : Fock.Space) (Fock.Commutators.coreMomentumAction a u) (Fock.Commutators.coreMomentumAction_graph a u)

theorem coreKineticComponent_sector_bound (P : Fock.Momentum) (u : Fock.Core.domain) (n : ℕ) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) ≤
      Energy.freeSectorEnergy P n ((u : Fock.Space) n) := by
  have hi (a : Fin 3) := fockRealMultiplier_sector_norm_sq
    (fun n K => Fock.sectorMomentum n K a-P a) (u : Fock.Space)
    (coreKineticComponent P a u) (coreKineticComponent_graph P a u) n
  have hfree := Energy.freeSectorEnergy_integrable P (Fock.Core.energyLift P u) n
  rw [Fock.Core.energyLift_embedding] at hfree
  calc
    _ = ∑ a : Fin 3, ∫ K, (Fock.sectorMomentum n K a-P a)^2 *
        ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 ∂Fock.sectorMeasure n :=
      Finset.sum_congr rfl (fun a _ => (hi a).2)
    _ = ∫ K, ∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2 *
        ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2 ∂Fock.sectorMeasure n :=
      (integral_finsetSum Finset.univ (fun a _ => (hi a).1)).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum Finset.univ (fun a _ => (hi a).1)) hfree
      intro K
      change (∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2 *
        ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2) ≤
          Froehlich.Fiber.freeSymbol P n K * ‖Energy.physicalSector n ((u : Fock.Space) n) K‖^2
      rw [← Finset.sum_mul]
      have he : (∑ a : Fin 3, (Fock.sectorMomentum n K a-P a)^2) = ‖Fock.sectorMomentum n K-P‖^2 := by
        simpa using (EuclideanSpace.real_norm_sq_eq (Fock.sectorMomentum n K-P)).symm
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (sq_nonneg ‖Energy.physicalSector n ((u : Fock.Space) n) K‖)

theorem coreKineticComponent_bound (P : Fock.Momentum) (u : Fock.Core.domain) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u‖^2) ≤ Energy.freeEnergy P (u : Fock.Space) := by
  have hf := Energy.freeSectorEnergy_summable P (Fock.Core.energyLift P u)
  rw [Fock.Core.energyLift_embedding] at hf
  have hs : Summable (fun n => ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (coreKineticComponent_sector_bound P u) hf
  have hn (a : Fin 3) : Summable (fun n => ‖coreKineticComponent P a u n‖^2) :=
    (Analysis.memℓp_two_iff_sq _).mp (coreKineticComponent P a u).property
  have he : (∑' n, ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) =
      ∑ a : Fin 3, ‖coreKineticComponent P a u‖^2 := by
    rw [Summable.tsum_finsetSum (fun a _ => hn a)]
    simp_rw [← Fock.norm_sq_eq_tsum]
  rw [← he]
  exact Summable.tsum_le_tsum (coreKineticComponent_sector_bound P u) hs hf

end WeakCoupling.Interaction.Bounds

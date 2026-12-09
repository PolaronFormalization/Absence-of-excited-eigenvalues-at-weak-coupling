module

public import WeakCoupling.Fock.Core.Multipliers

/-!
# Free energy, momentum, and number on the core

The free symbol, energy weight, momentum components, and particle number are bounded on
each fixed core cutoff. Core vectors lie in their maximal operator domains, and the free
and number operators preserve the core.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Core

theorem totalMomentum_bound_on_configuration (M R n : ℕ) (hn : n ≤ M)
    (k : Fock.Configuration n) (hk : k ∈ configurationBall n (R : ℝ)) :
    ‖Fock.sectorMomentum n k‖ ≤ (M : ℝ) * R := by
  calc
    ‖Fock.sectorMomentum n k‖ ≤ ∑ i : Fin n, ‖k i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (R : ℝ) := Finset.sum_le_sum (fun i _ => hk i)
    _ = (n : ℝ) * R := by simp
    _ ≤ (M : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg R)

theorem freeSymbol_bound_on_configuration (P : Fock.Momentum) (M R n : ℕ) (hn : n ≤ M)
    (k : Fock.Configuration n) (hk : k ∈ configurationBall n (R : ℝ)) :
    Froehlich.Fiber.freeSymbol P n k ≤ ((M : ℝ) * R + ‖P‖)^2 + M := by
  have htriangle : ‖Fock.sectorMomentum n k - P‖ ≤ ‖Fock.sectorMomentum n k‖ + ‖P‖ :=
    norm_sub_le (Fock.sectorMomentum n k) P
  have hadd : ‖Fock.sectorMomentum n k‖ + ‖P‖ ≤ (M : ℝ) * R + ‖P‖ :=
    add_le_add (totalMomentum_bound_on_configuration M R n hn k hk) (le_refl ‖P‖)
  have hnorm : ‖Fock.sectorMomentum n k - P‖ ≤ (M : ℝ) * R + ‖P‖ := htriangle.trans hadd
  have hsq := sq_le_sq₀ (norm_nonneg (Fock.sectorMomentum n k - P)) (by positivity : 0 ≤ (M : ℝ) * R + ‖P‖)
  have hn' : (n : ℝ) ≤ M := by exact_mod_cast hn
  exact add_le_add (hsq.mpr hnorm) hn'

theorem free_multiplier_graph (P : Fock.Momentum) (u : domain) :
    ∃ v : Fock.Space, v ∈ domain ∧
      ((u : Fock.Space),v) ∈ (Energy.freeOperator P).graph := by
  rw [Energy.Domains.freeOperator_eq_fockRealMultiplier]
  apply multiplier_graph_exists (Froehlich.Fiber.freeSymbol P) (Froehlich.Fiber.freeSymbol_measurable P) (Froehlich.Fiber.freeSymbol_permutation P)
  intro M R
  refine ⟨((M : ℝ) * R + ‖P‖)^2 + M, by positivity, ?_⟩
  intro n hn k hk
  rw [abs_of_nonneg (Froehlich.Fiber.freeSymbol_nonneg P n k)]
  exact freeSymbol_bound_on_configuration P M R n hn k hk

theorem mem_freeOperator_domain (P : Fock.Momentum) :
    domain ≤ (Energy.freeOperator P).domain := by
  intro u hu
  obtain ⟨v,hv,hg⟩ := free_multiplier_graph P ⟨u,hu⟩
  exact (Energy.freeOperator P).mem_domain_of_mem_graph hg

theorem freeOperator_mem (P : Fock.Momentum) (u : (Energy.freeOperator P).domain)
    (hu : (u : Fock.Space) ∈ domain) :
    Energy.freeOperator P u ∈ domain := by
  apply multiplier_mem (Froehlich.Fiber.freeSymbol P) ⟨u,hu⟩
  rw [← Energy.Domains.freeOperator_eq_fockRealMultiplier]
  exact (Energy.freeOperator P).mem_graph u

theorem mem_energyEmbedding_range (P : Fock.Momentum) (u : domain) :
    (u : Fock.Space) ∈ Set.range (Energy.embedding P) := by
  obtain ⟨v,hv,hg⟩ := free_multiplier_graph P u
  exact ⟨(Energy.embedding P).adjoint (v + (u : Fock.Space)),
    Energy.Domains.freeOperator_graph_energyLift P _ _ hg⟩

theorem mem_energyWeightOperator_domain (P : Fock.Momentum) :
    domain ≤ (Energy.weightOperator P).domain := by
  intro u hu
  have h := mem_energyEmbedding_range P ⟨u,hu⟩
  rwa [Energy.embedding_range] at h

theorem energyWeight_multiplier_graph (P : Fock.Momentum) (u : domain) :
    ∃ v : Fock.Space, v ∈ domain ∧
      ((u : Fock.Space),v) ∈ (Energy.Domains.multiplier (Froehlich.Fiber.energyWeight P)).graph := by
  apply multiplier_graph_exists (Froehlich.Fiber.energyWeight P) (Froehlich.Fiber.energyWeight_measurable P) (Froehlich.Fiber.energyWeight_permutation P)
  intro M R
  let C : ℝ := ((M : ℝ) * R + ‖P‖)^2 + M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1+C, by positivity, ?_⟩
  intro n hn k hk
  rw [abs_of_nonneg ((zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n k)).le)]
  change Real.sqrt (1 + Froehlich.Fiber.freeSymbol P n k) ≤ 1+C
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hF : Froehlich.Fiber.freeSymbol P n k ≤ C := freeSymbol_bound_on_configuration P M R n hn k hk
  nlinarith [sq_nonneg C]

theorem momentum_component_graph (a : Fin 3) (u : domain) :
    ∃ v : Fock.Space, v ∈ domain ∧
      ((u : Fock.Space),v) ∈ (Energy.Domains.multiplier (fun n k => Fock.sectorMomentum n k a)).graph := by
  apply multiplier_graph_exists (fun n k => Fock.sectorMomentum n k a)
  · intro n
    exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a).measurable.comp (Fock.sectorMomentum_measurable n)
  · intro n τ k
    rw [Fock.sectorMomentum_permutation]
  · intro M R
    refine ⟨(M : ℝ) * R, by positivity, ?_⟩
    intro n hn k hk
    exact (PiLp.norm_apply_le (Fock.sectorMomentum n k) a).trans
      (totalMomentum_bound_on_configuration M R n hn k hk)

theorem mem_number_domain : domain ≤ Fock.number.domain := by
  intro u hu
  exact Analysis.HilbertSum.finiteSectorDomain_le Fock.Sector (fun n => (n : ℝ))
    (domain_le_finiteSector hu)

theorem number_graph_is_multiplier (u : Fock.number.domain) :
    ((u : Fock.Space),Fock.number u) ∈
      (Energy.Domains.multiplier (fun n _ => (n : ℝ))).graph := by
  apply (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr
  intro n
  rw [_root_.Fock.number_apply, map_smul]
  exact (Lp.coeFn_smul (n : ℂ) (Energy.physicalSector n ((u : Fock.Space) n))).symm

theorem number_mem (u : Fock.number.domain)
    (hu : (u : Fock.Space) ∈ domain) :
    Fock.number u ∈ domain :=
  multiplier_mem (fun n _ => (n : ℝ)) ⟨u,hu⟩ _ (number_graph_is_multiplier u)

end WeakCoupling.Fock.Core

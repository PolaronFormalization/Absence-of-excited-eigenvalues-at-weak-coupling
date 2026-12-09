module

public import WeakCoupling.Energy.Domains.Multipliers

/-!
# Symmetry of real multipliers

Real sector multiplication satisfies the symmetric pairing identity on its maximal
domain. Summing the sector identities proves symmetry of the Fock multiplication
operator.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

theorem sectorMultiplier_graph_pairing (n : ℕ) (m : Fock.Configuration n → ℝ)
    (u f v g : Fock.AmbientSector n)
    (hu : (u,f) ∈ (MathPhys.L2.realMultiplier (H := ℂ) m (Fock.sectorMeasure n)).graph)
    (hv : (v,g) ∈ (MathPhys.L2.realMultiplier (H := ℂ) m (Fock.sectorMeasure n)).graph) :
    ⟪f,v⟫_ℂ = ⟪u,g⟫_ℂ := by
  obtain ⟨a,rfl,rfl⟩ := (MathPhys.L2.realMultiplier (H := ℂ) m (Fock.sectorMeasure n)).mem_graph_iff.mp hu
  obtain ⟨b,rfl,rfl⟩ := (MathPhys.L2.realMultiplier (H := ℂ) m (Fock.sectorMeasure n)).mem_graph_iff.mp hv
  exact MathPhys.L2.realMultiplier_symmetric m a b

/-- Formal symmetry needs real symbols and symmetric output graphs,
not a density or permutation-invariance hypothesis. -/
theorem multiplier_symmetric (m : ∀ n, Fock.Configuration n → ℝ) :
    (multiplier m).IsFormalAdjoint (multiplier m) := by
  intro u v
  have hu := (multiplier_graph_ae_iff m _ _).mp ((multiplier m).mem_graph u)
  have hv := (multiplier_graph_ae_iff m _ _).mp ((multiplier m).mem_graph v)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  have hgu := (realMultiplier_graph_ae_iff (m n) _ _).mpr (hu n)
  have hgv := (realMultiplier_graph_ae_iff (m n) _ _).mpr (hv n)
  have h := sectorMultiplier_graph_pairing n (m n) _ _ _ _ hgu hgv
  simpa only [LinearIsometry.inner_map_map] using h

end WeakCoupling.Energy.Domains

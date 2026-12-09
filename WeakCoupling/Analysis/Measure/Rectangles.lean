module

public import WeakCoupling.Analysis.L2.Amplification

/-!
# Rectangles

Density of finite sums of rectangle functions in a product L² space.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WeakCoupling.Analysis.Measure

theorem rectangle_density (n : ℕ)
    (V : Submodule ℂ (Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n))))
    (hV : IsClosed (V : Set (Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)))))
    (hrect : ∀ (A : Set Fock.Momentum) (B : Set (Fock.Configuration n))
      (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAf : volume A ≠ ∞) (hBf : Fock.sectorMeasure n B ≠ ∞) (z : ℂ),
      indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) z ∈ V) :
    V = ⊤ :=
  MathPhys.L2.rectangle_dense_criterion volume (Fock.sectorMeasure n) V hV hrect
end WeakCoupling.Analysis.Measure

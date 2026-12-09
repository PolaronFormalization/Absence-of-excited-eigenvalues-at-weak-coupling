module

public import WeakCoupling.Fock.Core.Multipliers

/-!
# Reciprocal

Away from the vacuum energy and below energy one, the reciprocal of the free multiplier
is uniformly bounded and defines the free resolvent.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Spectrum.Free

def freeReciprocal (P : Fock.Momentum) (lam : ℝ) (n : ℕ)
    (k : Fock.Configuration n) : ℝ := (Froehlich.Fiber.freeSymbol P n k - lam)⁻¹

theorem freeSymbol_zero (P : Fock.Momentum) (k : Fock.Configuration 0) :
    Froehlich.Fiber.freeSymbol P 0 k = ‖P‖^2 := by
  simp [Froehlich.Fiber.freeSymbol, Fock.sectorMomentum]

theorem freeSymbol_ge_one (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration (n+1)) :
    1 ≤ Froehlich.Fiber.freeSymbol P (n+1) k := by
  unfold Froehlich.Fiber.freeSymbol
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  nlinarith [sq_nonneg ‖Fock.sectorMomentum (n+1) k-P‖]

theorem freeSymbol_sub_ne_zero (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (hv : lam ≠ ‖P‖^2) (n : ℕ) (k : Fock.Configuration n) :
    Froehlich.Fiber.freeSymbol P n k-lam ≠ 0 := by
  cases n with
  | zero => rw [freeSymbol_zero]; exact sub_ne_zero.mpr hv.symm
  | succ n => have h := freeSymbol_ge_one P n k; linarith

theorem freeReciprocal_bound (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (n : ℕ) (k : Fock.Configuration n) :
    |freeReciprocal P lam n k| ≤ max |(‖P‖^2-lam)⁻¹| (1-lam)⁻¹ := by
  cases n with
  | zero => simp only [freeReciprocal, freeSymbol_zero]; exact le_max_left _ _
  | succ n =>
    have h := freeSymbol_ge_one P n k
    have hd : 0 < Froehlich.Fiber.freeSymbol P (n+1) k-lam := by linarith
    have hbase : 0 < 1-lam := by linarith
    apply le_trans _ (le_max_right _ _)
    rw [freeReciprocal, abs_of_pos (inv_pos.mpr hd)]
    exact (inv_le_inv₀ hd hbase).mpr (by linarith)

def freeReciprocalAction (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1) :
    Fock.Space →L[ℂ] Fock.Space :=
  Fock.Core.boundedMultiplier (freeReciprocal P lam)
    (fun n => ((Froehlich.Fiber.freeSymbol_measurable P n).sub measurable_const).inv)
    (max |(‖P‖^2-lam)⁻¹| (1-lam)⁻¹)
    (le_trans (abs_nonneg _) (le_max_left _ _))
    (freeReciprocal_bound P lam hl)
    (fun n τ k => by simp only [freeReciprocal, Froehlich.Fiber.freeSymbol_permutation])

theorem freeReciprocalAction_ae (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (u : Fock.Space) (n : ℕ) :
    (fun k => (freeReciprocal P lam n k : ℂ) • Energy.physicalSector n (u n) k)
      =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n (freeReciprocalAction P lam hl u n) :=
  Fock.Core.boundedMultiplier_ae _ _ _ _ _ _ u n

end WeakCoupling.Spectrum.Free

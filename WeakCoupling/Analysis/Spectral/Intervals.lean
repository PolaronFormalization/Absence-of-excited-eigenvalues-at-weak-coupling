module

public import WeakCoupling.Analysis.Forms.Resolvent

/-!
# Intervals

The relation between the real spectrum and the complex spectrum restricted to a real
interval.
-/

@[expose] public section

namespace WeakCoupling.Analysis.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem complexSpectrum_realInterval (A : H →ₗ.[ℂ] H) (b : ℝ) :
    LinearPMap.complexSpectrum A ∩ (Complex.ofReal '' Set.Iio b) =
      Complex.ofReal '' (LinearPMap.realSpectrum A ∩ Set.Iio b) := by
  ext z
  constructor
  · rintro ⟨hz, t, ht, rfl⟩
    exact ⟨t, ⟨hz, ht⟩, rfl⟩
  · rintro ⟨t, ⟨ht, htb⟩, rfl⟩
    exact ⟨ht, t, htb, rfl⟩

theorem realSpectralEquality_to_complex (A : H →ₗ.[ℂ] H) (b e : ℝ)
    (h : LinearPMap.realSpectrum A ∩ Set.Iio b = {e}) :
    LinearPMap.complexSpectrum A ∩ (Complex.ofReal '' Set.Iio b) = {(e : ℂ)} := by
  rw [complexSpectrum_realInterval, h, Set.image_singleton]
end WeakCoupling.Analysis.Spectral

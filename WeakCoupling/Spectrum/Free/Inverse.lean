module

public import WeakCoupling.Spectrum.Free.Reciprocal
public import WeakCoupling.Analysis.Spectral.Basic

/-!
# Inverse

Full two-sided free resolvent, including its maximal domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Spectrum.Free

theorem freeReciprocalAction_graph (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (hv : lam ≠ ‖P‖^2) (f : Fock.Space) :
    ∃ hu : freeReciprocalAction P lam hl f ∈ (Energy.freeOperator P).domain,
      Energy.freeOperator P ⟨freeReciprocalAction P lam hl f,hu⟩ =
        f + (lam : ℂ) • freeReciprocalAction P lam hl f := by
  apply (Energy.freeOperator_domain_action_iff P _ _).mpr
  intro n
  have ha := freeReciprocalAction_ae P lam hl f n
  have hlin := Lp.coeFn_add (Energy.physicalSector n (f n))
    ((lam : ℂ) • Energy.physicalSector n (freeReciprocalAction P lam hl f n))
  have hs := Lp.coeFn_smul (lam : ℂ)
    (Energy.physicalSector n (freeReciprocalAction P lam hl f n))
  change _ =ᵐ[_] Energy.physicalSector n ((f + (lam : ℂ) • freeReciprocalAction P lam hl f) n)
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    map_add, map_smul]
  filter_upwards [ha,hlin,hs] with k hk hsum hsmul
  rw [hsum]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [← hk]
  simp only [smul_eq_mul]
  have hn : (Froehlich.Fiber.freeSymbol P n k : ℂ) - (lam : ℂ) ≠ 0 := by
    exact_mod_cast freeSymbol_sub_ne_zero P lam hl hv n k
  simp only [freeReciprocal, Complex.ofReal_inv, Complex.ofReal_sub]
  field_simp [hn] ; ring

theorem freeReciprocalAction_isResolvent (P : Fock.Momentum) (lam : ℝ) (hl : lam < 1)
    (hv : lam ≠ ‖P‖^2) :
    LinearPMap.IsResolvent (Energy.freeOperator P) (lam : ℂ)
      (freeReciprocalAction P lam hl) where
  mem_domain f := (freeReciprocalAction_graph P lam hl hv f).choose
  left_inv f := by
    change Energy.freeOperator P _ - (lam : ℂ) • freeReciprocalAction P lam hl f = f
    exact (congrArg (fun v : Fock.Space => v - (lam : ℂ) • freeReciprocalAction P lam hl f)
      (freeReciprocalAction_graph P lam hl hv f).choose_spec).trans (add_sub_cancel_right _ _)
  right_inv u := by
    apply lp.ext
    funext n
    apply (Energy.physicalSector n).injective
    apply Lp.ext
    have ha := freeReciprocalAction_ae P lam hl
      (LinearPMap.shift (Energy.freeOperator P) (lam : ℂ) u) n
    have hu := Energy.freeOperator_ae P u n
    have he : Energy.physicalSector n ((LinearPMap.shift (Energy.freeOperator P) (lam : ℂ) u) n) =
        Energy.physicalSector n (Energy.freeOperator P u n) -
          (lam : ℂ) • Energy.physicalSector n ((u : Fock.Space) n) := by
      change Energy.physicalSector n ((Energy.freeOperator P u - (lam : ℂ) • (u : Fock.Space)) n) = _
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, map_sub, map_smul]
    rw [he] at ha
    have hsub := Lp.coeFn_sub (Energy.physicalSector n (Energy.freeOperator P u n))
      ((lam : ℂ) • Energy.physicalSector n ((u : Fock.Space) n))
    have hsmul := Lp.coeFn_smul (lam : ℂ) (Energy.physicalSector n ((u : Fock.Space) n))
    filter_upwards [ha,hu,hsub,hsmul] with k hk hu hs hm
    rw [← hk,hs]
    simp only [Pi.sub_apply]
    rw [hm]
    simp only [Pi.smul_apply]
    rw [← hu]
    simp only [smul_eq_mul, freeReciprocal, Complex.ofReal_inv, Complex.ofReal_sub]
    have hn : (Froehlich.Fiber.freeSymbol P n k : ℂ) - (lam : ℂ) ≠ 0 := by
      exact_mod_cast freeSymbol_sub_ne_zero P lam hl hv n k
    field_simp [hn]

end WeakCoupling.Spectrum.Free

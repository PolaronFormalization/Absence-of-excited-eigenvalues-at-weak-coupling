module

public import WeakCoupling.GroundSource.Lambda
public import WeakCoupling.Kernel.Construction.KernelConvergence
public import WeakCoupling.Kernel.Construction.BoundsCutoffCoefficient
public import WeakCoupling.Energy.Source

/-!
# The weighted right-side source functional

The right-side source is constructed as a functional on the one-particle energy space. A
shifted-weight majorant controls its pairings and the cutoff approximation error.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.GroundSource.Identity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def rightCoefficient (k : Fock.Momentum) : ℂ :=
  (1-(GroundSource.lambda e he g hg hs k : ℂ))*(Froehlich.Signed.formFactor g k : ℂ)

def cutoffRightCoefficient (Λ : Analysis.PositiveCutoff) (k : Fock.Momentum) : ℂ :=
  (1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0)*(Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)

theorem right_factor_measurable :
    Measurable (fun k : Fock.Momentum => 1-(GroundSource.lambda e he g hg hs k : ℂ)) :=
  measurable_const.sub (Complex.continuous_ofReal.comp (GroundSource.lambda_continuous e he g hg hs)).measurable

theorem cutoff_factor_measurable (Λ : Analysis.PositiveCutoff) :
    Measurable (fun k : Fock.Momentum => 1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) := by
  have hm : Measurable (fun k : Fock.Momentum => ((0 : Fock.Momentum),(k,(0 : Fock.Momentum)))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hJ : Measurable (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ t.1 t.2.1 t.2.2) :=
    (Kernel.Construction.cutoffThresholdKernelJ_continuous e he g hg hs Λ).measurable
  have hc := hJ.comp hm
  have hsection : Measurable (fun k : Fock.Momentum => Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) := by
    simpa only [Function.comp_def] using! hc
  exact measurable_const.sub hsection

theorem rightCoefficient_measurable : Measurable (rightCoefficient e he g hg hs) :=
  (right_factor_measurable e he g hg hs).mul
    (Complex.continuous_ofReal.measurable.comp (Interaction.formFactor_measurable g))

theorem cutoffRightCoefficient_measurable (Λ : Analysis.PositiveCutoff) :
    Measurable (cutoffRightCoefficient e he g hg hs Λ) := by
  have hv : Measurable (Froehlich.Signed.cutoffFormFactor g Λ.val) := by
    unfold Froehlich.Signed.cutoffFormFactor
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (Interaction.formFactor_measurable g) measurable_const
  exact (cutoff_factor_measurable e he g hg hs Λ).mul
    (Complex.continuous_ofReal.measurable.comp hv)

private theorem weighted_error (C : ℝ) (hC : 0 ≤ C) (g : ℝ) (k : Fock.Momentum)
    (a b vc : ℂ) (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hv : ‖vc‖ ≤ ‖(Froehlich.Signed.formFactor g k : ℂ)‖) :
    ‖(a*vc-b*(Froehlich.Signed.formFactor g k : ℂ))/(Energy.oneParticleWeight 0 k : ℂ)‖^2 ≤
      (4*C^2*g^2)*Analysis.Measure.shiftedSourceDensity 0 k := by
  have h1 : ‖a*vc‖ ≤ C*‖(Froehlich.Signed.formFactor g k : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_mul ha hv (norm_nonneg _) hC
  have h2 : ‖b*(Froehlich.Signed.formFactor g k : ℂ)‖ ≤ C*‖(Froehlich.Signed.formFactor g k : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have he : ‖a*vc-b*(Froehlich.Signed.formFactor g k : ℂ)‖ ≤ (2*C)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ :=
    (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hq : ‖(a*vc-b*(Froehlich.Signed.formFactor g k : ℂ))/(Energy.oneParticleWeight 0 k : ℂ)‖ ≤
      (2*C)*‖(Froehlich.Signed.formFactor g k : ℂ)/(Energy.oneParticleWeight 0 k : ℂ)‖ := by
    rw [norm_div,norm_div]
    exact (div_le_div_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hC) (norm_nonneg _))).mpr hq
  rw [mul_pow,Energy.source_quotient_norm_sq,neg_zero] at hsq
  exact hsq.trans_eq (by ring)

theorem right_uniform_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2),
      (∀ k : Fock.Momentum, ‖1-(GroundSource.lambda e he g hg hs k : ℂ)‖ ≤ C) ∧
      ∀ (Λ : Analysis.PositiveCutoff) (k : Fock.Momentum),
        ‖1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0‖ ≤ C ∧
        ‖(cutoffRightCoefficient e he g hg hs Λ k-rightCoefficient e he g hg hs k)/
          (Energy.oneParticleWeight 0 k : ℂ)‖^2 ≤ (4*C^2*g^2)*Analysis.Measure.shiftedSourceDensity 0 k := by
  obtain ⟨B,hB,hBound⟩ := Kernel.Construction.thresholdKernels_uniform_bound
  refine ⟨1+B,by linarith,?_⟩
  intro e he g hg hs
  have hb (k : Fock.Momentum) : ‖1-(GroundSource.lambda e he g hg hs k : ℂ)‖ ≤ 1+B := by
    rw [GroundSource.lambda_ofReal]
    exact (norm_sub_le _ _).trans (by
      simpa only [norm_one] using add_le_add (le_refl ‖(1 : ℂ)‖) (hBound g e he hg hs 0 k 0 (by simp)).1)
  refine ⟨hb,?_⟩
  intro Λ k
  have ha : ‖1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0‖ ≤ 1+B :=
    (norm_sub_le _ _).trans (by
      simpa only [norm_one] using add_le_add (le_refl ‖(1 : ℂ)‖)
        (((hBound g e he hg hs 0 k 0 (by simp)).2.2 Λ).1))
  exact ⟨ha,weighted_error (1+B) (by linarith) g k
    (1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) (1-(GroundSource.lambda e he g hg hs k : ℂ))
    (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) ha (hb k) (Kernel.Construction.cutoffCoefficient_norm_le g Λ k)⟩

theorem right_quotient_memLp :
    MemLp (fun k => rightCoefficient e he g hg hs k/(Energy.oneParticleWeight 0 k : ℂ)) 2 volume := by
  obtain ⟨C,hC,hBound⟩ := right_uniform_majorant
  exact Energy.weightedSource_factor_memLp (Energy.oneParticleWeight 0) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
    (fun k => 1-(GroundSource.lambda e he g hg hs k : ℂ)) (Energy.source_quotient_memLp g 0)
    (right_factor_measurable e he g hg hs) (hBound e he g hg hs).1

theorem cutoff_right_quotient_memLp (Λ : Analysis.PositiveCutoff) :
    MemLp (fun k => cutoffRightCoefficient e he g hg hs Λ k/(Energy.oneParticleWeight 0 k : ℂ)) 2 volume := by
  obtain ⟨C,hC,hBound⟩ := right_uniform_majorant
  exact Energy.weightedSource_factor_memLp (Energy.oneParticleWeight 0) (fun k => (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ))
    (fun k => 1-Kernel.Construction.cutoffThresholdKernelJ e he g hg hs Λ 0 k 0) (Energy.cutoffSource_quotient_memLp g Λ.val 0)
    (cutoff_factor_measurable e he g hg hs Λ) (fun k => ((hBound e he g hg hs).2 Λ k).1)

def rightLoad : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) :=
  Energy.weightedSourceLoad (Energy.oneParticleWeight 0) (rightCoefficient e he g hg hs)
    (right_quotient_memLp e he g hg hs)

def cutoffWeightedRightLoad (Λ : Analysis.PositiveCutoff) : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) :=
  Energy.weightedSourceLoad (Energy.oneParticleWeight 0) (cutoffRightCoefficient e he g hg hs Λ)
    (cutoff_right_quotient_memLp e he g hg hs Λ)

theorem error_majorant_integrable (C g : ℝ) :
    Integrable (fun k : Fock.Momentum => (4*C^2*g^2)*Analysis.Measure.shiftedSourceDensity 0 k) volume := by
  obtain ⟨Cv,hCv,hD⟩ := Analysis.Measure.shiftedSourceDensity_uniform
  exact (hD 0).1.const_mul (4*C^2*g^2)

theorem cutoff_right_quotient_tendsto (k : Fock.Momentum) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => cutoffRightCoefficient e he g hg hs Λ k/
      (Energy.oneParticleWeight 0 k : ℂ)) atTop
      (𝓝 (rightCoefficient e he g hg hs k/(Energy.oneParticleWeight 0 k : ℂ))) := by
  have hJ := Kernel.Construction.cutoffThresholdKernelJ_tendsto e he g hg hs 0 k 0
  rw [←GroundSource.lambda_ofReal e he g hg hs k] at hJ
  have hOne : Tendsto (fun _ : Analysis.PositiveCutoff => (1 : ℂ)) atTop (𝓝 (1 : ℂ)) := tendsto_const_nhds
  have hnum := (hOne.sub hJ).mul (Kernel.Construction.cutoffCoefficient_tendsto g k)
  have hquot := hnum.mul_const ((Energy.oneParticleWeight 0 k : ℂ)⁻¹)
  simpa only [cutoffRightCoefficient,rightCoefficient,div_eq_mul_inv] using hquot

/-- Norm convergence along the explicit cofinal positive natural cutoffs.
This is sufficient for the singular dual identity; no full-filter assertion
is silently inferred from a single cofinal sequence. -/
theorem weighted_right_load_tendsto_sequence :
    Tendsto (fun n : ℕ => cutoffWeightedRightLoad e he g hg hs (Analysis.positiveNatCutoff n))
      atTop (𝓝 (rightLoad e he g hg hs)) := by
  obtain ⟨C,hC,hBound⟩ := right_uniform_majorant
  refine Energy.weightedSourceLoad_tendsto_dominated (Energy.oneParticleWeight 0)
    (fun n => cutoffRightCoefficient e he g hg hs (Analysis.positiveNatCutoff n))
    (rightCoefficient e he g hg hs)
    (fun n => cutoff_right_quotient_memLp e he g hg hs (Analysis.positiveNatCutoff n))
    (right_quotient_memLp e he g hg hs) ?_
    (fun k => (4*C^2*g^2)*Analysis.Measure.shiftedSourceDensity 0 k) (error_majorant_integrable C g) ?_
  · exact Eventually.of_forall (fun k => (cutoff_right_quotient_tendsto e he g hg hs k).comp
      Analysis.positiveNatCutoff_tendsto)
  · intro n
    exact Eventually.of_forall (fun k => ((hBound e he g hg hs).2 (Analysis.positiveNatCutoff n) k).2)

end WeakCoupling.GroundSource.Identity

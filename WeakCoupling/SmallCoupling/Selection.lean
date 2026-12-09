module

public import WeakCoupling.SmallCoupling.Absorption
public import WeakCoupling.SmallCoupling.Monotonicity
public import WeakCoupling.SmallCoupling.WeightedBounds
public import WeakCoupling.SmallCoupling.ScalarBound
public import WeakCoupling.Threshold.Positivity.Uniform

/-!
# Small Coupling — Selection

All constants are chosen before the coupling and momentum. Their bounds give a single
positive coupling cutoff for the ground-state, resolvent, kernel, and positivity
estimates.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.SmallCoupling

/-- The source's six-entry preliminary range, with the physical constants. -/
def spectralCutoff : ℝ := initialCutoff Interaction.Sectors.sectorEnergyConstant Interaction.Sectors.sectorLinearConstant
  Interaction.Sectors.sectorQuadraticConstant Resolvent.Auxiliary.resolventConstant Feshbach.correctionConstant

def couplingCutoff (I K Cm : ℝ) : ℝ :=
  positivityCutoff (auxiliaryCutoff spectralCutoff Cm K I) I K

def Smallness (g : ℝ) : Prop :=
  |g| ≤ 1/4 ∧ Interaction.Sectors.sectorLinearConstant*|g| ≤ 1/8 ∧ Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ 1/8 ∧
  Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8 ∧ Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2 ∧
  Feshbach.correctionConstant*|g|^2 ≤ 1/2

/-- All objects here are the full-domain fiber Hamiltonian and its real spectrum. -/
def AuxiliarySmallness (I K Cm g : ℝ) : Prop :=
  Cm*|g|^2 ≤ 1/4 ∧ (Cm+K*I)*|g|^2 ≤ 1/2 ∧
  (4/3 : ℝ)*|g|^2*K*I ≤ 1/2 ∧ commonBound I K*|g| ≤ 1/4 ∧
  commonBound I K*|g|^2 ≤ 1/16

def GroundStateBounds (g : ℝ) (P : Fock.Momentum) : Prop :=
  LinearPMap.groundEnergy (hamiltonian g P) ≤ ‖P‖^2 ∧
  -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g P) ∧
  LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (Interaction.Sectors.nonvacuumThreshold g) =
    {LinearPMap.groundEnergy (hamiltonian g P)} ∧
  LinearPMap.HasEigenvalue (hamiltonian g P) (LinearPMap.groundEnergy (hamiltonian g P))

def Positivity (g : ℝ) : Prop :=
  ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
  ∃ hquarter : |g| ≤ 1/4,
  ∃ heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
  ∃ hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8,
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f : Energy.OneParticleSpace P),
    0 ≤ (Kernel.Construction.untranslatedThresholdForm (LinearPMap.groundEnergy (hamiltonian g 0)) he g
      hquarter heLower hquadratic P hP f f).re

/-- The source's explicit comparison constants bound the weighted solutions. -/
def WeightedEstimates (I K e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖ ≤ etaBound I K) ∧
  (∀ q : Fock.Momentum, |WeightedEquation.Operator.etaIntegral e he g hg hs 0
    (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) q| ≤ kernelBound I K*(Analysis.Measure.omega q)^2) ∧
  (∀ q : Fock.Momentum, |WeightedEquation.Solution.etaPrime e he g hg hs 0 hLower (by simp) q| ≤ zeroBound I K*(Analysis.Measure.omega q)^2) ∧
  (∀ᵐ q ∂volume, |WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ zeroBound I K*(Analysis.Measure.omega q)^2) ∧
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP-
      WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp)‖ ≤ comparisonBound I K*‖P‖) ∧
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4), ∀ᵐ q ∂volume,
    |WeightedEquation.Solution.eta e he g hg hs hLower P hP q-
      WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ comparisonBound I K*‖P‖*Analysis.Measure.omega q ∧
    |WeightedEquation.Solution.eta e he g hg hs hLower P hP q| ≤ quadraticBound I K*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖)

/-- The three operator/source bounds in the source's second range. -/
def OperatorBounds (I K e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖Threshold.Operator.integralOperator e he g hg hs P hP‖ ≤ K*I ∧
    ‖WeightedEquation.Operator.linftyOperator e he g hg hs P hP‖ ≤ K*I ∧
    ‖WeightedEquation.Operator.linftySource e he g hg hs P hP‖ ≤ 2*K

def WeightedBounds (I K Cm CW CD g : ℝ) : Prop :=
  ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
  ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
  ∃ hCD : 0 ≤ CD,
  ∃ hquad : ∀ q : Fock.Momentum,
    |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-
      LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
  ∃ hLower : ∀ q : Fock.Momentum,
    3/4 ≤ Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
  (∀ q : Fock.Momentum, |Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q-1| ≤ Cm*g^2) ∧
  WeightedEquation.Solution.Properties CW CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad hLower ∧
  WeightedEquation.Estimates.ScalarEstimates (linearResponseBound I K) (quadraticResponseBound I K) (sourceResponseBound I K) CD
    (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower hCD hquad ∧
  WeightedEstimates I K (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower ∧
  OperatorBounds I K (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs ∧
  (g ≠ 0 → ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (hP0 : P ≠ 0),
    1+WeightedEquation.Estimates.u _ he g hg hs CD hCD hquad P hP hP0 ≠ 0 ∧
    (220/256 : ℝ) ≤ ‖1+WeightedEquation.Estimates.u _ he g hg hs CD hCD hquad P hP hP0‖^2+
      WeightedEquation.Estimates.t _ he g hg hs CD hCD hquad P hP hP0*
        (Kernel.Regularity.constant _ he g hg hs P-WeightedEquation.Estimates.n _ he g hg hs CD hCD hquad P hP))

/-- Finite ordered selection. I and K are enlarged uniform witnesses first;
Cm is then enlarged by explicit finite absorption. This keeps the exact source
s_pre, s_aux, comparison-constant, and final-cutoff formulas, without an extra
minimum in g_star or any coupling-dependent choice of constants. -/
theorem exists_coupling_cutoff : ∃ I K Cm CW CD : ℝ,
    1 ≤ I ∧ 1 ≤ K ∧ 0 ≤ Cm ∧ 0 < CW ∧ 0 < CD ∧
    IntegralBound I ∧
    (∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2), Kernel.Cancellation.CancellationBounds K e he g hg hs) ∧
    0 < couplingCutoff I K Cm ∧
    ∀ g : ℝ, |g| < couplingCutoff I K Cm →
      Smallness g ∧ AuxiliarySmallness I K Cm g ∧
      (7/8 : ℝ) ≤ Interaction.Sectors.nonvacuumThreshold g ∧
      -(1/8 : ℝ) ≤ LinearPMap.groundEnergy (hamiltonian g 0) ∧
      LinearPMap.groundEnergy (hamiltonian g 0) ≤ 0 ∧
      (∀ (P : Fock.Momentum), ‖P‖ ≤ 1/4 → GroundStateBounds g P) ∧
      WeightedBounds I K Cm CW CD g ∧
      (g ≠ 0 → Positivity g) := by
  obtain ⟨CU,CT,CN,CW,CD,sW,hCU,hCT,hCN,hCW,hCD,hsW,hW⟩ := WeightedEquation.Estimates.scalar_estimates
  obtain ⟨CI,hCI,hIntegral⟩ := integralConstant_exists
  obtain ⟨KK,hKK,hKernel⟩ := Kernel.Cancellation.cancellation_bounds_uniform
  obtain ⟨CJ,hCJ,hJ⟩ := WeightedEquation.Regularity.eta_integral_zero_quadratic
  obtain ⟨CZ,hCZ,hZero⟩ := WeightedEquation.Regularity.eta_zero_quadratic_uniform
  obtain ⟨CDelta,hCDelta,hDelta⟩ := WeightedEquation.Comparison.solution_comparison_uniform
  obtain ⟨CE,hCE,hEta⟩ := WeightedEquation.Comparison.eta_comparison_uniform
  obtain ⟨CKop,hCKop,hKop⟩ := Threshold.Operator.integralOperator_norm_uniform
  obtain ⟨CLop,hCLop,hLop⟩ := WeightedEquation.Operator.linftyOperator_norm_uniform
  obtain ⟨CChi,hCChi,hChi⟩ := WeightedEquation.Operator.linftySource_norm_uniform
  obtain ⟨sSP,hsSP,hSP⟩ := GroundState.ground_state
  obtain ⟨sPos,hsPos,hPos⟩ := Threshold.Positivity.nonnegative
  let I := max 1 (CI+CT)
  let K := max 1 (KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi)
  have hI : 1 ≤ I := le_max_left _ _
  have hK : 1 ≤ K := le_max_left _ _
  have hCII : CI ≤ I := (by linarith : CI ≤ CI+CT).trans (le_max_right _ _)
  have hCTI : CT ≤ I := (by linarith : CT ≤ CI+CT).trans (le_max_right _ _)
  have hKKK : KK ≤ K := (by linarith : KK ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCUK : CU ≤ K := (by linarith : CU ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCNK : CN ≤ K := (by linarith : CN ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCWK : CW ≤ K := (by linarith : CW ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCJK : CJ ≤ K := (by linarith : CJ ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCZK : CZ ≤ K := (by linarith : CZ ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCDeltaK : CDelta ≤ K := (by linarith : CDelta ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCEK : CE ≤ K := (by linarith : CE ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCKopK : CKop ≤ K := (by linarith : CKop ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCLopK : CLop ≤ K := (by linarith : CLop ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  have hCChiK : CChi ≤ K := (by linarith : CChi ≤ KK+CU+CN+CW+CJ+CZ+CDelta+CE+CKop+CLop+CChi).trans (le_max_right _ _)
  let sigma := min sW (min sSP sPos)
  have hsigma : 0 < sigma := lt_min hsW (lt_min hsSP hsPos)
  obtain ⟨Cm,hCDCm,hCm,_hAbsorb,hAuxSigma⟩ := finite_absorption sigma CD hsigma hCD.le
  have hC2 : 0 ≤ Interaction.Sectors.sectorQuadraticConstant := by
    unfold Interaction.Sectors.sectorQuadraticConstant
    exact mul_nonneg (by norm_num) Interaction.LiebYamazaki.smallConstant_pos.le
  have hC1 : 0 ≤ Interaction.Sectors.sectorLinearConstant := by
    have hL := Interaction.LiebYamazaki.smallConstant_pos
    unfold Interaction.Sectors.sectorLinearConstant
    linarith
  have hCorrection : 0 ≤ Feshbach.correctionConstant := by unfold Feshbach.correctionConstant; positivity
  have hPre : 0 < spectralCutoff := preCutoff_pos _ _ _ _ _
    Interaction.Sectors.sectorEnergyConstant_pos.le hC1 hC2 Resolvent.Auxiliary.resolventConstant_pos.le hCorrection
  have hAux : 0 < auxiliaryCutoff spectralCutoff Cm K I :=
    auxCutoff_pos _ _ _ _ hPre hCm (zero_le_one.trans hK) (zero_le_one.trans hI)
  have hFinal : 0 < couplingCutoff I K Cm := finalCutoff_pos _ I K hAux
  refine ⟨I,K,Cm,CW,CD,hI,hK,hCm,hCW,hCD,
    IntegralBound_mono CI I hCII hIntegral,?_,hFinal,?_⟩
  · intro e he g hg hs
    exact CancellationBounds_mono KK K e he g hg hs hKKK (hKernel e he g hg hs)
  · intro g hgs
    have hgAux : |g| ≤ auxiliaryCutoff spectralCutoff Cm K I := by
      have hh : |g| < auxiliaryCutoff spectralCutoff Cm K I/2 :=
        hgs.trans_le (min_le_left _ _)
      linarith
    have hgSigma : |g| < sigma := by
      have hh : |g| < auxiliaryCutoff spectralCutoff Cm K I/2 := hgs.trans_le (min_le_left _ _)
      have hle := hAuxSigma spectralCutoff K I
      linarith
    have hgW : |g| < sW := hgSigma.trans_le (min_le_left _ _)
    have hgSP : |g| < sSP := hgSigma.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hgPos : |g| < sPos := hgSigma.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hauxGuards := auxCutoff_guards spectralCutoff Cm K I |g| hCm
      (zero_le_one.trans hK) (zero_le_one.trans hI) (abs_nonneg g) hgAux
    have hgPre : |g| ≤ spectralCutoff := by linarith [hauxGuards.1]
    have hnum : Smallness g := preCutoff_guards _ _ _ _ _ |g|
      Interaction.Sectors.sectorEnergyConstant_pos.le hC1 hC2 Resolvent.Auxiliary.resolventConstant_pos.le hCorrection
      (abs_nonneg g) hgPre
    have hCa : commonBound I K*|g| ≤ 1/4 := by
      have hCpos : 0 < commonBound I K := lt_of_lt_of_le zero_lt_one (commonC_dominance I K).1
      have hh : |g| ≤ 1/(4*commonBound I K) := hgs.le.trans (min_le_right _ _)
      have hmul := (le_div_iff₀ (by positivity : 0 < 4*commonBound I K)).mp hh
      nlinarith only [hmul]
    have hCaSq : commonBound I K*|g|^2 ≤ 1/16 := by
      have h := mul_le_mul hCa hnum.1 (abs_nonneg g) (by norm_num : (0 : ℝ) ≤ 1/4)
      nlinarith only [h]
    have hAuxNum : AuxiliarySmallness I K Cm g :=
      ⟨hauxGuards.2.1,hauxGuards.2.2.1,hauxGuards.2.2.2,hCa,hCaSq⟩
    have hVac (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) : GroundStateBounds g P := by
      obtain ⟨hgc,he,hl,hu,hlo,hr,huniq,hspec,hform,hcan,hcoeff,hneq,hm,hEV⟩ := hSP g hgSP P hP
      refine ⟨hu,?_,hspec,?_⟩
      · simpa only [neg_mul] using hlo
      · exact ⟨⟨_,hm⟩,hneq,hEV⟩
    have heLower : -(1/8 : ℝ) ≤ LinearPMap.groundEnergy (hamiltonian g 0) := by
      have hL := (hVac 0 (by simp)).2.1
      have hBound := hnum.2.2.1
      linarith
    have heUpper : LinearPMap.groundEnergy (hamiltonian g 0) ≤ 0 := by
      simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0)] using (hVac 0 (by simp)).1
    have hThreshold : (7/8 : ℝ) ≤ Interaction.Sectors.nonvacuumThreshold g := by
      have hL := hnum.2.1
      unfold Interaction.Sectors.nonvacuumThreshold
      linarith
    refine ⟨hnum,hAuxNum,hThreshold,heLower,heUpper,hVac,?_,?_⟩
    · obtain ⟨he,hg,hs,hCD0,hquad,hLower,hWeighted,hScalar⟩ := hW g hgW
      have hdom := comparison_dominance I K hI hK
      have hScalarNew := ScalarEstimates_mono CU CT CN _ _ _ CD _ he g hg hs hLower hCD0 hquad
        (hCUK.trans hdom.2.2.2.2.1) (hCTI.trans hdom.2.2.2.2.2.1)
        (hCNK.trans hdom.2.2.2.2.2.2) hScalar
      refine ⟨he,hg,hs,hCD0,hquad,hLower,?_,hWeighted,hScalarNew,?_,?_,?_⟩
      · intro q
        exact (Threshold.Operator.diagonalMultiplier_sub_one_bound _ he g hg hs CD hCD0 hquad q).trans
          (mul_le_mul_of_nonneg_right hCDCm (sq_nonneg g))
      · have hdom := comparison_dominance I K hI hK
        have hK0 : 0 ≤ K := zero_le_one.trans hK
        have hI0 : 0 ≤ I := zero_le_one.trans hI
        have hJC : K ≤ kernelBound I K := by
          have hKI : K ≤ K*I := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hI hK0
          have hEta1 : 1 ≤ etaBound I K := hK.trans hdom.1
          exact hKI.trans (by simpa only [kernelBound,mul_one] using
            mul_le_mul_of_nonneg_left hEta1 (mul_nonneg hK0 hI0))
        have hSmall0 := (hWeighted 0 (by simp)).1
        have hzero := hZero _ he g hg hs hLower CD hCD0 hquad hSmall0
        refine ⟨?_,?_,?_,?_,?_,?_⟩
        · intro P hP
          obtain ⟨_,_,_,_,_,_,_,hnorm,_⟩ := hWeighted P hP
          exact hnorm.trans (hCWK.trans hdom.1)
        · intro q
          exact (hJ _ he g hg hs hLower CD hCD0 hquad hSmall0 q).trans
            (mul_le_mul_of_nonneg_right (hCJK.trans hJC) (sq_nonneg _))
        · intro q
          exact (hzero.1 q).trans
            (mul_le_mul_of_nonneg_right (hCZK.trans hdom.2.1) (sq_nonneg _))
        · filter_upwards [hzero.2] with q hq
          exact hq.trans (mul_le_mul_of_nonneg_right (hCZK.trans hdom.2.1) (sq_nonneg _))
        · intro P hP
          exact (hDelta _ he g hg hs hLower CD hCD0 hquad hSmall0 P hP (hWeighted P hP).1).trans
            (mul_le_mul_of_nonneg_right (hCDeltaK.trans hdom.2.2.1) (norm_nonneg P))
        · intro P hP
          filter_upwards [hEta _ he g hg hs hLower CD hCD0 hquad hSmall0 P hP (hWeighted P hP).1] with q hq
          exact ⟨hq.1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hCEK.trans hdom.2.2.1) (norm_nonneg P)) (Analysis.Measure.omega_nonneg q)),
            hq.2.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hCEK.trans hdom.2.2.2.1) (Analysis.Measure.omega_nonneg q))
              (add_nonneg (Analysis.Measure.omega_nonneg q) (norm_nonneg P)))⟩
      · intro P hP
        have hK0 : 0 ≤ K := zero_le_one.trans hK
        have hKI : K ≤ K*I := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hI hK0
        have hK2 : K ≤ 2*K := by linarith
        exact ⟨(hKop _ he g hg hs P hP).trans (hCKopK.trans hKI),
          (hLop _ he g hg hs P hP).trans (hCLopK.trans hKI),
          (hChi _ he g hg hs P hP).trans (hCChiK.trans hK2)⟩
      · intro hg0
        have hanchor : Resolvent.Auxiliary.selfEnergy _ 0 he g hg hs = LinearPMap.groundEnergy (hamiltonian g 0) := by
          have hz := hquad 0
          simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
          exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))
        have hSat : WeightedEquation.Estimates.n _ he g hg hs CD hCD0 hquad 0 (by simp) = Kernel.Regularity.constant _ he g hg hs 0 := by
          simpa only [WeightedEquation.Estimates.n,Complex.ofReal_re] using congrArg Complex.re
            (GroundSource.Saturation.saturation _ he g hg hs CD hCD0 hquad hnum.1 (hVac 0 (by simp)).2.1
              hnum.2.2.2.1 hanchor (hScalar.1 0 (by simp)) hg0)
        exact scalar_margin I K hI hK _ he g hg hs hLower CD hCD0 hquad
          hScalarNew (CancellationBounds_mono KK K _ he g hg hs hKKK (hKernel _ he g hg hs)) hSat hCa
    · intro hg0
      exact hPos g hg0 hgPos

end WeakCoupling.SmallCoupling

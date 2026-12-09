module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Bounds

/-!
# Number weights for creation and annihilation

Creation and annihilation map between domains of shifted number powers. Sector estimates
control their weighted outputs and justify successive field operations on higher number
domains.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Fock

lemma annihilationShiftedWeight (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ((n:ℝ)+1)^r * Real.sqrt (n+1:ℕ) ≤ (((n+1:ℕ):ℝ)+1)^(r+1/2) := by
  have hbase : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  rw [Nat.cast_add,Nat.cast_one,Real.sqrt_eq_rpow,← Real.rpow_add (zero_lt_one.trans_le hbase)]
  exact Real.rpow_le_rpow (zero_le_one.trans hbase) (le_add_of_nonneg_right zero_le_one) (by linarith)

lemma creationShiftedWeight (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (((n+1:ℕ):ℝ)+1)^r * Real.sqrt (n+1:ℕ) ≤ (2:ℝ)^r * ((n:ℝ)+1)^(r+1/2) := by
  have hbase : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hscale : (n:ℝ)+1+1 ≤ 2*((n:ℝ)+1) := by linarith
  rw [Nat.cast_add,Nat.cast_one,Real.sqrt_eq_rpow]
  calc
    _ ≤ (2*((n:ℝ)+1))^r * ((n:ℝ)+1)^(1/2:ℝ) := by
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hscale hr)
        (Real.rpow_nonneg (zero_le_one.trans hbase) _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hbase),mul_assoc,
        ← Real.rpow_add (zero_lt_one.trans_le hbase)]

section SectorWeights
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
  (R : ∀ n, G n ≃ₗᵢ[ℂ] kernelFixed (E := E) n) (F : _root_.WeakCoupling.Fock.OperatorValuedBosonKernel E)

lemma shiftedNumberDomain_mono {a b : ℝ} (hab : a ≤ b) :
    (Analysis.HilbertSum.shiftedNumberPower G b).domain ≤ (Analysis.HilbertSum.shiftedNumberPower G a).domain := by
  intro u hu
  have h := (Analysis.HilbertSum.shiftedNumberPower_domain G b u).mp hu
  apply (Analysis.HilbertSum.shiftedNumberPower_domain G a u).mpr
  apply Summable.of_nonneg_of_le _ _ h
  · intro n; positivity
  · intro n
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    linarith

def shiftedRootSectorInput {r : ℝ} (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    (Analysis.HilbertSum.shiftedNumberPower G (1/2)).domain :=
  ⟨u,shiftedNumberDomain_mono (by linarith) u.property⟩

def rootSectorInputOfShifted {r : ℝ} (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    (Analysis.HilbertSum.numberPower G (1/2)).domain :=
  ⟨u,by
    rw [Analysis.HilbertSum.numberPower_domain_eq G (1/2) (by norm_num)]
    exact (shiftedRootSectorInput hr u).property⟩

def weightedCreationSectorInput (r : ℝ) (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    (_root_.lp.raise (_root_.WeakCoupling.Fock.sectorCreation R F)).domain :=
  ⟨u,creation_mem_shiftedRoot R F (shiftedRootSectorInput hr u)⟩

def weightedAnnihilationSectorInput (r : ℝ) (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    (_root_.lp.lower (_root_.WeakCoupling.Fock.sectorAnnihilation R F)).domain :=
  ⟨u,annihilation_mem_root R F (rootSectorInputOfShifted hr u)⟩

lemma weightedCreationCoordinate_bound (r : ℝ) (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) (n : ℕ) :
    ‖(((((n+1:ℕ):ℝ)+1)^r : ℝ) : ℂ) •
        _root_.WeakCoupling.Fock.sectorCreation R F n ((u : lp G 2) n)‖ ≤
      ((2:ℝ)^r*‖F‖) * ‖Analysis.HilbertSum.shiftedNumberPower G (r+1/2) u n‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Analysis.HilbertSum.shiftedNumberPower_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hb := ((_root_.WeakCoupling.Fock.sectorCreation R F n).le_opNorm ((u : lp G 2) n)).trans
    (mul_le_mul_of_nonneg_right (_root_.WeakCoupling.Fock.sectorCreation_norm R F n) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (by positivity) _)).trans ?_
  have h := mul_le_mul_of_nonneg_right (creationShiftedWeight r hr n)
    (mul_nonneg F.opNorm_nonneg (norm_nonneg ((u : lp G 2) n)))
  convert h using 1 <;> ring

lemma weightedAnnihilationCoordinate_bound (r : ℝ) (hr : 0 ≤ r) (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) (n : ℕ) :
    ‖(((((n:ℝ)+1)^r : ℝ)) : ℂ) •
        _root_.WeakCoupling.Fock.sectorAnnihilation R F n ((u : lp G 2) (n+1))‖ ≤
      ‖F‖ * ‖Analysis.HilbertSum.shiftedNumberPower G (r+1/2) u (n+1)‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Analysis.HilbertSum.shiftedNumberPower_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hb := ((_root_.WeakCoupling.Fock.sectorAnnihilation R F n).le_opNorm ((u : lp G 2) (n+1))).trans
    (mul_le_mul_of_nonneg_right (_root_.WeakCoupling.Fock.sectorAnnihilation_norm R F n) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg (by positivity) _)).trans ?_
  have h := mul_le_mul_of_nonneg_right (annihilationShiftedWeight r hr n)
    (mul_nonneg F.opNorm_nonneg (norm_nonneg ((u : lp G 2) (n+1))))
  convert h using 1 <;> ring

lemma weightedCreationSector_mem (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    _root_.lp.raise (_root_.WeakCoupling.Fock.sectorCreation R F) (weightedCreationSectorInput R F r hr u) ∈
      (Analysis.HilbertSum.shiftedNumberPower G r).domain := by
  let v := _root_.lp.raise (_root_.WeakCoupling.Fock.sectorCreation R F) (weightedCreationSectorInput R F r hr u)
  let w := Analysis.HilbertSum.shiftedNumberPower G (r+1/2) u
  let K := (2:ℝ)^r * ‖F‖
  change Memℓp (fun n : ℕ => ((((n:ℝ)+1)^r : ℝ) : ℂ) • v n) 2
  apply (WeakCoupling.Analysis.memℓp_two_iff_sq _).mpr
  apply (summable_nat_add_iff 1).mp
  have hw : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hw.mul_left (K^2))
  intro n
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have h : v (n+1) = _root_.WeakCoupling.Fock.sectorCreation R F n ((u : lp G 2) n) :=
    _root_.lp.raise_succ _ _ n
  rw [h]
  exact weightedCreationCoordinate_bound R F r hr u n

lemma weightedAnnihilationSector_mem (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) :
    _root_.lp.lower (_root_.WeakCoupling.Fock.sectorAnnihilation R F) (weightedAnnihilationSectorInput R F r hr u) ∈
      (Analysis.HilbertSum.shiftedNumberPower G r).domain := by
  let v := _root_.lp.lower (_root_.WeakCoupling.Fock.sectorAnnihilation R F) (weightedAnnihilationSectorInput R F r hr u)
  let w := Analysis.HilbertSum.shiftedNumberPower G (r+1/2) u
  change Memℓp (fun n : ℕ => ((((n:ℝ)+1)^r : ℝ) : ℂ) • v n) 2
  apply (WeakCoupling.Analysis.memℓp_two_iff_sq _).mpr
  have hw : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  have hw' : Summable (fun n => ‖w (n+1)‖^2) := (summable_nat_add_iff 1).mpr hw
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hw'.mul_left (‖F‖^2))
  intro n
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  have h : v n = _root_.WeakCoupling.Fock.sectorAnnihilation R F n ((u : lp G 2) (n+1)) :=
    _root_.lp.lower_apply _ _ n
  rw [h]
  exact weightedAnnihilationCoordinate_bound R F r hr u n

def weightedCreationSectorOutput (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) : (Analysis.HilbertSum.shiftedNumberPower G r).domain :=
  ⟨_root_.lp.raise (_root_.WeakCoupling.Fock.sectorCreation R F) (weightedCreationSectorInput R F r hr u),
    weightedCreationSector_mem R F r hr u⟩

def weightedAnnihilationSectorOutput (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower G (r+1/2)).domain) : (Analysis.HilbertSum.shiftedNumberPower G r).domain :=
  ⟨_root_.lp.lower (_root_.WeakCoupling.Fock.sectorAnnihilation R F) (weightedAnnihilationSectorInput R F r hr u),
    weightedAnnihilationSector_mem R F r hr u⟩

end SectorWeights

end WeakCoupling.Fock

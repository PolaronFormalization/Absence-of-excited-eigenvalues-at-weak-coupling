module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Commutation

/-!
# Number-operator pull-through identities

Annihilation shifts the phonon number by one. The identities here include the weighted domain inclusions needed to compose annihilation with powers of the number operator.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

lemma pullthrough_scalar_root (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ (n:ℝ)+1)
    (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) (V : _root_.Fock.Space)
    (hV : ∀ n, V n = (a n : ℂ) • U.val n) :
    V ∈ (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (1/2)).domain := by
  have hs := (Analysis.HilbertSum.shiftedNumberPower_domain _root_.Fock.Sector (3/2) U.val).mp U.property
  have hs' : Summable (fun n : ℕ => ((n:ℝ)+1)^3*‖U.val n‖^2) := by
    simpa only [show 2*(3/2:ℝ)=3 by norm_num,Real.rpow_ofNat] using hs
  apply (Analysis.HilbertSum.shiftedNumberPower_domain _root_.Fock.Sector (1/2) V).mpr
  simp only [show 2*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs'
  intro n
  rw [hV n,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*‖U.val n‖)^2 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)) 2) (by positivity)
    _ = _ := by ring

def pullthroughNumberInput (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) : _root_.Fock.number.domain :=
  ⟨U.val,by
    rw [ordinaryNumber_shiftedOne_domain]
    exact shiftedNumberDomain_mono (by norm_num) U.property⟩

lemma pullthroughNumber_root (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    _root_.Fock.number (pullthroughNumberInput U) ∈ (Analysis.HilbertSum.numberPower _root_.Fock.Sector (1/2)).domain := by
  rw [Analysis.HilbertSum.numberPower_domain_eq _root_.Fock.Sector (1/2) (by norm_num)]
  have ha (n : ℕ) : |(n:ℝ)| ≤ (n:ℝ)+1 := by
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    linarith
  exact pullthrough_scalar_root (fun n => (n:ℝ)) ha U _
    (fun n => _root_.Fock.number_apply (pullthroughNumberInput U) n)

def pullthroughShiftedNumberInput (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) : _root_.Fock.number.domain :=
  ⟨U.val,by rw [ordinaryNumber_shiftedOne_domain]; exact U.property⟩

lemma pullthrough_shifted_one_action (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1 U = _root_.Fock.number (pullthroughShiftedNumberInput U)+U.val := by
  apply lp.ext
  funext n
  rw [Analysis.HilbertSum.shiftedNumberPower_apply,Real.rpow_one]
  simp only [lp.coeFn_add,Pi.add_apply]
  rw [_root_.Fock.number_apply]
  simp only [pullthroughShiftedNumberInput,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,add_smul,one_smul]

def pullthroughWeightedInput (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (1+(1/2))).domain :=
  ⟨U.val,by simpa only [show (1+(1/2):ℝ)=3/2 by norm_num] using U.property⟩

def pullthroughAnnihilationOutput (f : _root_.Fock.OneParticleSpace) (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain :=
  weightedAnnihilationSectorOutput ordinarySectorKernel (scalarSmearingKernel f) 1 zero_le_one (pullthroughWeightedInput U)

lemma pullthroughAnnihilationOutput_coordinate (f : _root_.Fock.OneParticleSpace)
    (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) (n : ℕ) :
    (pullthroughAnnihilationOutput f U).val n =
      sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n (U.val (n+1)) :=
  _root_.lp.lower_apply _ _ n

def pullthroughAnnihilationNumberInput (f : _root_.Fock.OneParticleSpace) (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    (smearedAnnihilation f).domain :=
  smearedAnnihilationRootInput f ⟨_root_.Fock.number (pullthroughNumberInput U),pullthroughNumber_root U⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma ordinary_annihilation_number_pullthrough (f : _root_.Fock.OneParticleSpace) (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    smearedAnnihilation f (pullthroughAnnihilationNumberInput f U) =
      Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1 (pullthroughAnnihilationOutput f U) := by
  apply lp.ext
  funext n
  rw [smearedAnnihilation_apply,Analysis.HilbertSum.shiftedNumberPower_apply,Real.rpow_one,
    pullthroughAnnihilationOutput_coordinate]
  change sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n
    (_root_.Fock.number (pullthroughNumberInput U) (n+1)) = _
  rw [_root_.Fock.number_apply,map_smul]
  simp only [pullthroughNumberInput,Nat.cast_add,Nat.cast_one,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]

set_option backward.isDefEq.respectTransparency.types false in

lemma ordinary_annihilation_number_pullthrough_plus (f : _root_.Fock.OneParticleSpace)
    (U : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (3/2)).domain) :
    smearedAnnihilation f (pullthroughAnnihilationNumberInput f U) =
      _root_.Fock.number (pullthroughShiftedNumberInput (pullthroughAnnihilationOutput f U))+
        (pullthroughAnnihilationOutput f U).val := by
  rw [ordinary_annihilation_number_pullthrough,pullthrough_shifted_one_action]

end WeakCoupling.Fock

module

public import MathPhys
public import WeakCoupling.Fock.Kernel.NumberWeights
public import WeakCoupling.Fock.Kernel.Field
public import MathPhys.Analysis.Operators.DirectSum
public import WeakCoupling.Analysis.L2.Translation
public import WeakCoupling.Fock.Bochner.Coordinates
public import WeakCoupling.Analysis.Forms.Completion
public import WeakCoupling.Analysis.L2.RealMultiplier
public import WeakCoupling.Analysis.HilbertSum.Weighted

/-!
# Products of creation and annihilation operators

Weighted number domains control the successive action of two field operators.
The sector formulas identify the resulting vectors and their operator graphs.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace WeakCoupling.Fock

section SectorProducts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {S : ℕ → Type*} [∀ n, NormedAddCommGroup (S n)] [∀ n, InnerProductSpace ℂ (S n)]
  (R : ∀ n, S n ≃ₗᵢ[ℂ] kernelFixed (E := E) n)

def sectorWeightedChoice (b : Bool) (F : OperatorValuedBosonKernel E) (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower S (r+1/2)).domain) : (Analysis.HilbertSum.shiftedNumberPower S r).domain :=
  if b then weightedCreationSectorOutput R F r hr u else weightedAnnihilationSectorOutput R F r hr u

def sectorFieldChoice (b : Bool) (F : OperatorValuedBosonKernel E) : lp S 2 →ₗ.[ℂ] lp S 2 :=
  if b then _root_.lp.raise (sectorCreation R F) else _root_.lp.lower (sectorAnnihilation R F)

lemma sectorWeightedChoice_graph (b : Bool) (F : OperatorValuedBosonKernel E) (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower S (r+1/2)).domain) :
    (u.val,(sectorWeightedChoice R b F r hr u).val) ∈ (sectorFieldChoice R b F).graph := by
  cases b
  · exact (_root_.lp.lower (sectorAnnihilation R F)).mem_graph
      (weightedAnnihilationSectorInput R F r hr u)
  · exact (_root_.lp.raise (sectorCreation R F)).mem_graph
      (weightedCreationSectorInput R F r hr u)

end SectorProducts

set_option maxHeartbeats 450000 in

def ordinaryWeightedChoice (b : Bool) (f : _root_.Fock.OneParticleSpace) (r : ℝ) (hr : 0 ≤ r)
    (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (r+1/2)).domain) : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector r).domain :=
  if b then weightedCreationSectorOutput ordinarySectorKernel (scalarSmearingKernel f) r hr u
  else weightedAnnihilationSectorOutput ordinarySectorKernel (scalarSmearingKernel f) r hr u

def ordinaryTwoInput (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector ((1/2:ℝ)+1/2)).domain :=
  ⟨u.val,by simpa only [show (1/2:ℝ)+1/2=1 by norm_num] using u.property⟩

def ordinaryTwoMiddle (b : Bool) (g : _root_.Fock.OneParticleSpace) (u : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain) :
    (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (1/2)).domain :=
  ordinaryWeightedChoice b g (1/2) (by norm_num) (ordinaryTwoInput u)

def ordinaryRootToZero (w : (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector (1/2)).domain) :
    (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector ((0:ℝ)+1/2)).domain :=
  ⟨w.val,by simpa only [zero_add] using w.property⟩

lemma ordinaryNumber_shiftedOne_domain :
    _root_.Fock.number.domain = (Analysis.HilbertSum.shiftedNumberPower _root_.Fock.Sector 1).domain := by
  change (Analysis.HilbertSum.numberDiagonal _root_.Fock.Sector).domain = _
  rw [← Analysis.HilbertSum.numberPower_one,Analysis.HilbertSum.numberPower_domain_eq _root_.Fock.Sector 1 zero_lt_one]

end WeakCoupling.Fock

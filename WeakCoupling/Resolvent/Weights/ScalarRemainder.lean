module

public import WeakCoupling.Resolvent.Weights.AuxiliarySymbolDerivatives
public import WeakCoupling.Analysis.Calculus.GeneralRemainder
public import WeakCoupling.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Scalar Taylor bounds for the inverse weight

The inverse auxiliary-weight symbols have uniform quadratic Taylor remainders in
each momentum coordinate. Their second-derivative bounds give the constants used
to differentiate the corresponding bounded multiplication operators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Resolvent.Weights

theorem auxiliaryInverseWeightJetChart_coordinate_remainder
    (is : List (Fin 3)) (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p : Fin 3 → ℝ) (K : Fock.Configuration m) (i : Fin 3) (t : ℝ) :
    |Resolvent.Weights.auxiliaryInverseWeightJetChart is n e (Function.update p i t) m K -
      Resolvent.Weights.auxiliaryInverseWeightJetChart is n e p m K -
      (t-p i)*Resolvent.Weights.auxiliaryInverseWeightJetChart (i::is) n e p m K| ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2)*|t-p i|^2/2 := by
  let f := fun u : ℝ => Resolvent.Weights.auxiliaryInverseWeightJetChart is n e (Function.update p i u) m K
  let f1 := fun u : ℝ => Resolvent.Weights.auxiliaryInverseWeightJetChart (i::is) n e (Function.update p i u) m K
  let f2 := fun u : ℝ => Resolvent.Weights.auxiliaryInverseWeightJetChart (i::i::is) n e (Function.update p i u) m K
  have hd (js : List (Fin 3)) (u : ℝ) : HasDerivAt
      (fun v : ℝ => Resolvent.Weights.auxiliaryInverseWeightJetChart js n e (Function.update p i v) m K)
      (Resolvent.Weights.auxiliaryInverseWeightJetChart (i::js) n e (Function.update p i u) m K) u := by
    simpa only [Function.update_self,Function.update_idem] using
      Resolvent.Weights.auxiliaryInverseWeightJetChart_hasDerivAt_update js n m e he (Function.update p i u) K i
  have hderiv : deriv f = f1 := funext (fun u => (hd is u).deriv)
  have hsecond (u : ℝ) : iteratedDeriv 2 f u = f2 u := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hderiv]
    exact (hd (i::is) u).deriv
  have hc : ContDiff ℝ 2 f :=
    (Resolvent.Weights.auxiliaryInverseWeightJetChart_contDiff is n m e he K 2).comp (contDiff_update 2 p i)
  have hb (u : ℝ) : ‖iteratedFDeriv ℝ 2 f u‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hsecond u]
    simpa only [f2,Resolvent.Weights.auxiliaryInverseWeightJetChart,List.length_cons,Real.norm_eq_abs,Nat.add_assoc] using
      Resolvent.Weights.auxiliaryInverseWeightJet_bound (i::i::is) n m e
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Function.update p i u)) he K
  have ht := Analysis.Calculus.norm_secondTaylor_remainder f (p i) (t-p i)
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+2))
    (fun u _ => hc.contDiffAt) (fun u _ => hb _)
  have hp : p i+(t-p i) = t := by ring
  rw [hp,fderiv_eq_smul_deriv,hderiv] at ht
  simpa only [f,f1,Function.update_eq_self,Real.norm_eq_abs,smul_eq_mul] using ht

end WeakCoupling.Resolvent.Weights

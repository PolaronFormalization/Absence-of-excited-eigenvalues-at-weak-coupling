module

public import MathPhys
public import WeakCoupling.Analysis.L2.Representatives
public import WeakCoupling.Analysis.L2.RealMultiplier
public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic
public import WeakCoupling.Analysis.Forms.CrossBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Translations in L²

Translation of an L² equivalence class agrees almost everywhere with translation of its
representatives. This identifies the momentum shifts occurring in the pull-through
formulas.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal FourierTransform
namespace WeakCoupling.Analysis

section FourierActions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma translation_ae (y : _root_.Fock.Momentum) (u : Lp H 2 (volume : Measure _root_.Fock.Momentum)) :
    MathPhys.L2.translation y u =ᵐ[volume] (fun x => u (x-y)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume y)

variable [CompleteSpace H]

end FourierActions
end WeakCoupling.Analysis


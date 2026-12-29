module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real coordinates for a translated fractional linear path on the interval from −a to b. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

def center (a b z : ℝ) := (a*z + b) / (a+b)

def offset (a b z : ℝ) := a*b*(z-1) / (a*z + b)

def skew (a b z : ℝ) := (z-1) / (a*z + b)

def zoom (a b z : ℝ) := Real.log (|z| / center a b z ^ 2)

def past (a b x : ℝ) := (a+x) / (b-x)

def join (a b : ℝ) := a*b / (a+b)

def unit (a b : ℝ) := (a+b) / b^2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end

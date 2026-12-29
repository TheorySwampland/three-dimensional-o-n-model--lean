module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex
public import Mathlib.MeasureTheory.Function.Holder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder

/-! Multiplication by an (L^4) weight maps (L^4) to the vacuum
(L^2) space, so pairing with a fixed vector is continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical MeasureTheory
open Recovery.Plane (space)
open Selection.Reference.LocalTest (doubled)
open scoped ENNReal InnerProductSpace

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := by
  norm_cast
  exact_mod_cast doubled 2

variable {Q : FieldLaw 2} {f g : Field 2 → ℝ}

def weighted (u : space Q) (hg : MemLp g 4 Q.toMeasure) :
    Lp ℝ 4 Q.toMeasure →L[ℝ] ℂ :=
  ((innerSL ℂ u.val).restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 2 Q.toMeasure).comp
      ((ContinuousLinearMap.mul ℝ ℝ).holderL Q.toMeasure 4 4 2 (hg.toLp g)))

theorem weighted_apply (u : space Q) (hg : MemLp g 4 Q.toMeasure)
    (hf : MemLp f 4 Q.toMeasure) :
    weighted u hg (hf.toLp f) =
      ∫ w, star (u.val w) * ((g w * f w : ℝ) : ℂ) ∂Q.toMeasure := by
  let P := (ContinuousLinearMap.mul ℝ ℝ).holder 2 (hg.toLp g) (hf.toLp f)
  change ⟪u.val, Complex.ofRealCLM.compLpL 2 Q.toMeasure P⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL P,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hg.toLp g) (hf.toLp f),
    hg.coeFn_toLp, hf.coeFn_toLp] with w hw hw' hgw hfw
  change P w = _ at hw'
  rw [hw, hw', hgw, hfw, ContinuousLinearMap.mul_apply', Complex.ofRealCLM_apply,
    RCLike.inner_apply, starRingEnd_apply, mul_comm]

theorem mul_eight (hf : MemLp f 8 Q.toMeasure) (hg : MemLp g 8 Q.toMeasure) :
    MemLp (fun w => f w * g w) 4 Q.toMeasure := by
  have : ENNReal.HolderTriple 8 8 4 := by
    norm_cast
    exact_mod_cast doubled 4
  exact hf.mul hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

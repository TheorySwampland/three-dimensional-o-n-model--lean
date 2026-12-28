module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Word
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Differentiation of the inverse unit diamond flow. The spacetime
Jacobian contributes three powers of the local scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Metric QFTInfra.Foundation
open UniqueCFT.Diamond (time minkowski realTimeVector realTimeVariation)

theorem parameter_derivative : HasDerivAt flowParameter (-(1/2 : ℝ)) 0 := by
  have h := (hasDerivAt_id' (0 : ℝ)).div_const 2
  unfold flowParameter
  simp only [Real.tanh_eq_sinh_div_cosh]
  simpa using! (h.sinh.div h.cosh (Real.cosh_pos _).ne').neg

theorem denom_derivative (x : Point 2) :
    HasDerivAt (fun s => flowDenom s x) (-(x 0)) 0 := by
  have h := (((parameter_derivative.const_mul 2).mul_const (x 0)).const_add 1).add
    ((parameter_derivative.pow 2).mul_const (minkowski x x))
  exact h.congr_deriv (by simp)

theorem factor_derivative (x : Point 2) :
    HasDerivAt (fun s => flowFactor s x) (x 0) 0 := by
  have h := ((parameter_derivative.pow 2).const_sub 1).div (denom_derivative x) (by simp)
  exact h.congr_deriv (by simp)

theorem offset_derivative (x : Point 2) :
    HasDerivAt (fun s => flowOffset s x) (-(1 + minkowski x x) / 2) 0 := by
  have h := ((parameter_derivative.mul_const (1 + minkowski x x)).add
    (((parameter_derivative.pow 2).const_mul 2).mul_const (x 0))).div (denom_derivative x) (by simp)
  exact h.congr_deriv (by simp; ring)

theorem point_derivative (x : Point 2) :
    HasDerivAt (fun s => flowPoint s x) (realTimeVector x - (1/2 : ℝ) • time) 0 := by
  apply (((factor_derivative x).smul_const x).add
    ((offset_derivative x).smul_const time)).congr_deriv
  funext i
  simp only [realTimeVector, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable {f : RealTest}

theorem flow_zero (Δ : ℝ) (hf : tsupport ⇑f ⊆ closedBall 0 (1/4)) : flow Δ 0 f = f := by
  apply SchwartzMap.ext
  intro x
  rw [flow_apply, flowFactor_zero, Real.one_rpow, mul_one, flowPoint_zero]
  by_cases hx : x ∈ tsupport ⇑f
  · rw [flowCut.one_of_mem_closedBall (hf hx), one_mul]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem flow_derivative (Δ : ℝ) (hf : tsupport ⇑f ⊆ closedBall 0 (1/4)) (x : Point 2) :
    HasDerivAt (fun s => flow Δ s f x) (diamondVariation Δ f x) 0 := by
  have ha := (factor_derivative x).rpow_const (p := 3 - Δ) (Or.inl (by simp))
  have hb := (f.hasFDerivAt (flowPoint 0 x)).comp_hasDerivAt 0 (point_derivative x)
  apply ((ha.const_mul (flowCut x)).mul hb).congr_deriv
  simp only [flowFactor_zero, flowPoint_zero, Real.one_rpow, Function.comp_apply,
    map_sub, map_smul, smul_eq_mul, diamondVariation, realTimeVariation]
  by_cases hx : x ∈ tsupport ⇑f
  · rw [flowCut.one_of_mem_closedBall (hf hx)]
    ring
  rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  simp

theorem flowAt (Δ : ℝ) : FlowAt Δ (flow Δ) (closedBall 0 (1/4)) := by
  intro f _ hf
  exact ⟨flow_zero Δ hf, value_smooth Δ f,
    ⟨_, flowCut.hasCompactSupport.isCompact, fun t => value_support Δ t f⟩,
    flow_derivative Δ hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

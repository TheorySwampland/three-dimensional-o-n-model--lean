module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Chart
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The stationary edge subtracts the vertical component of the
normal from the radial speed. Its exact Jacobian is positive on the
open forward arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)

private def pair (q : ℝ × ℝ) := (q.1 * sin q.2, q.1 * (cos q.2 - 1))

private theorem pair_eq (q : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm (pair q) = point q.1 q.2 := rfl

private def derivative (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![sin q.2, q.1*cos q.2; cos q.2-1, -(q.1*sin q.2)]).toContinuousLinearMap

private theorem has_derivative (q : ℝ × ℝ) : HasFDerivAt pair (derivative q) q := by
  have hr : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hφ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  unfold derivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (hr.mul hφ.sin).prodMk (hr.mul (hφ.cos.sub_const 1)) using 1
  ext <;> simp

private theorem determinant (q : ℝ × ℝ) :
    (derivative q).det = -(q.1*(1-cos q.2)) := by
  simp only [derivative,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  linarith only [congrArg (fun u => q.1*u) (sin_sq_add_cos_sq q.2)]

variable {s t : ℝ}

theorem area (hs : 0 < s) (t : ℝ) (f : ℂ → ℝ) :
    (∫ z in face s t, f z) =
      ∫ p in domain s t, (p.1*(1-cos p.2)) * f (point p.1 p.2) := by
  have hm : MeasurableSet (domain s t) := measurableSet_Ioo.prod measurableSet_Ioo
  have he : face s t = Complex.measurableEquivRealProd.symm '' (pair '' domain s t) := by
    rw [image_image]
    rfl
  have hi : InjOn pair (domain s t) := by
    intro x hx y hy hxy
    exact injective hs t hx hy (congrArg Complex.measurableEquivRealProd.symm hxy)
  have hd (x) (_ : x ∈ domain s t) : HasFDerivWithinAt pair (derivative x) (domain s t) x :=
    (has_derivative x).hasFDerivWithinAt
  rw [he,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi]
  refine setIntegral_congr_fun hm fun q hq => ?_
  rw [determinant,abs_neg,abs_of_pos (mul_pos (hs.trans hq.1.1)
    (sub_pos.mpr (cos_below hq.2))),smul_eq_mul,pair_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reciprocal.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Cap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every compact spherical cutoff is fixed by the great-circle
reflections. Its stress density at the pole fixes the density on
the entire time-zero plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Real Filter Set Metric
open Scalar (Test)
open Channel (shape compact)
open Ward.Sphere (scale count signed)

variable {Q : FieldLaw 2} {Δ c t R : ℝ} {f : RealTest}
    (T : Component Q Δ) (d : Scalar.Law Q c Δ) (hT : 1 ≤ t)

theorem Component.spherical (n : ℕ) (e : Bool) (z : ℂ) :
    T.density c (shape e (Trial.cut d hT n).f) (compact e _) z =
      scale z ^ 3 * T.density c (shape e (Trial.cut d hT n).f) (compact e _) 0 := by
  have hs : scale 0 = 1 := by norm_num [scale]
  by_cases hz : z = 0
  · rw [hz,hs,one_pow,one_mul]
  obtain ⟨w,hw,he⟩ := Sphere.to_origin hz
  have hi := Sphere.invariant hw
  rw [he,hs,mul_one] at hi
  have hf := T.turned d e (Trial.cut d hT n) w hw
  rw [he,hi,Reciprocal.fixed d hT n w (Sphere.size_pos w) (Sphere.size_sq w)] at hf
  exact hf

theorem Component.uniform (w : ℂ) (hR : 0 < R) (c : ℝ) (hf : HasCompactSupport ⇑f)
    (he : ∀ z, T.density c f hf z = scale z ^ 3 * T.density c f hf 0) :
    T.response w R c f hf = π * T.density c f hf 0 * count w R := by
  rw [response,← integral_indicator measurableSet_ball,count,Sphere.mean,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ ball w R
  · have hh := mem_ball.mp hz
    rw [dist_eq_norm] at hh
    have hs : 0 ≤ signed w R z :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hh.le _)) hR.le)
        (Sphere.scale_pos _).le
    rw [indicator_of_mem hz,max_eq_left hs,he z,weight,signed]
    ring
  have hh := le_of_not_gt (mt mem_ball.mpr hz)
  rw [dist_eq_norm] at hh
  have hs : signed w R z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hR.le hh _)) hR.le)
      (Sphere.scale_pos _).le
  rw [indicator_of_notMem hz,max_eq_right hs,mul_zero,mul_zero]

theorem Component.cut_value (w : ℂ) (hR : 0 < R) (n : ℕ) :
    let a := Trial.cut d hT n
    T.diagonal w R a =
      (π * T.density c (pair a.f) (pair_compact a.support) 0 / ‖a.wave‖^2) * count w R := by
  let a := Trial.cut d hT n
  change T.diagonal w R a = _
  rw [Component.diagonal,T.uniform (f := pair a.f) w hR c (pair_compact a.support) (T.spherical d hT n true),div_mul_eq_mul_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end

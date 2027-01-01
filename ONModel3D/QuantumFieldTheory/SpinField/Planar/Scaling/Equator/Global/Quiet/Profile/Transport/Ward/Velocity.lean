module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each diagonal derivative of a conformal velocity is the same
scalar. Its sum contributes the three spatial dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

theorem smooth_value (a : Velocity) (j : Fin 3) :
    ContDiff ℝ 1 (fun y => a.value y j) := by
  simp only [Velocity.value,Velocity.quadratic]
  split <;> fun_prop

theorem value_continuous (a : Velocity) : Continuous a.value :=
  continuous_pi fun j => (smooth_value a j).continuous

theorem weight_continuous (a : Velocity) : Continuous a.weight := by
  unfold Velocity.weight
  fun_prop

theorem increment (a : Velocity) (x : Point 2) (i : Fin 3) (t : ℝ) :
    a.value (x+t • Pi.single i 1) i = a.value x i + a.weight x * t +
      (if a.i = i then a.bend else 0) * t^2 := by
  have hs : ∑ j, (x j+(t • Pi.single i 1 : Point 2) j)^2 =
      (∑ j, x j^2) + 2*x i*t + t^2 := by
    rw [Velocity.square x (t • Pi.single i 1)]
    simp [Pi.single_apply,ite_pow]
  simp only [Velocity.value,Velocity.quadratic,Velocity.weight,Pi.add_apply,hs]
  by_cases h : a.i = i
  · simp [h]; ring
  simp [h]
  ring

theorem diagonal (a : Velocity) (x : Point 2) (i : Fin 3) :
    fderiv ℝ (fun y => a.value y i) x (Pi.single i 1) = a.weight x := by
  let e : Point 2 := Pi.single i 1
  let Y (t : ℝ) := x + t • e
  have he : Y 0 = x := by simp [Y]
  have hf : HasFDerivAt (fun y => a.value y i) (fderiv ℝ (fun y => a.value y i) x) (Y 0) := by
    rw [he]
    exact ((smooth_value a i).differentiable one_ne_zero x).hasFDerivAt
  have hy : HasDerivAt Y e 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x
  refine (hf.comp_hasDerivAt 0 hy).unique ?_
  change HasDerivAt (fun t : ℝ => a.value (x+t • Pi.single i 1) i) _ _
  rw [show (fun t : ℝ => a.value (x+t • Pi.single i 1) i) = (fun t : ℝ =>
    a.value x i + a.weight x*t + (if a.i = i then a.bend else 0)*t^2) from funext (increment a x i)]
  have hd := hasDerivAt_id' (0:ℝ)
  simpa using! ((hd.const_mul (a.weight x)).const_add (a.value x i)).fun_add
    ((hd.pow 2).const_mul (if a.i = i then a.bend else 0))

theorem coordinates (df : Point 2 →L[ℝ] ℝ) (y : Point 2) :
    df y = ∑ i, y i * df (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' y]
  simp only [map_sum,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end

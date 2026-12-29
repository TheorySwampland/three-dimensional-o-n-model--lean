module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Spacetime coordinates of a boost about a displaced, rotated wedge vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open Real

/-- The coordinates are ordered as time, longitudinal position and transverse position. -/
def coordinates (t θ s u z x : ℝ) : ℝ × ℝ × ℝ :=
  let a := z * cos θ + x * sin θ + t/2
  let b := u - t/2
  let d := b * sinh s + a * (cosh s - 1)
  (b * cosh s + a * sinh s + t/2, z + d * cos θ, x + d * sin θ)

/-- The infinitesimal boost in the physical frame, at logarithmic parameter zero. -/
theorem coordinate_derivatives (t θ u z x : ℝ) :
    HasDerivAt (fun s => (coordinates t θ s u z x).1) (z * cos θ + x * sin θ + t/2) 0 ∧
    HasDerivAt (fun s => (coordinates t θ s u z x).2.1) ((u - t/2) * cos θ) 0 ∧
    HasDerivAt (fun s => (coordinates t θ s u z x).2.2) ((u - t/2) * sin θ) 0 := by
  let a := z * cos θ + x * sin θ + t/2
  let b := u - t/2
  have hd : HasDerivAt (fun s => b * sinh s + a * (cosh s - 1)) b 0 := by
    simpa only [Pi.add_def,sinh_zero,cosh_zero,mul_zero,mul_one,add_zero] using
      ((hasDerivAt_sinh 0).const_mul b).add (((hasDerivAt_cosh 0).sub_const 1).const_mul a)
  refine ⟨?_,?_,?_⟩
  · simpa only [coordinates,a,b,Pi.add_apply,sinh_zero,cosh_zero,mul_zero,mul_one,zero_add] using
      (((hasDerivAt_cosh 0).const_mul b).add ((hasDerivAt_sinh 0).const_mul a)).add_const (t/2)
  · simpa only [coordinates,a,b] using (hd.mul_const (cos θ)).const_add z
  · simpa only [coordinates,a,b] using (hd.mul_const (sin θ)).const_add x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end

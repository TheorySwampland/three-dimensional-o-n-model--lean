module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Second
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second derivatives of the comparison functions
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter
open scoped Topology

namespace Second

theorem quadratic_derivative (a b c r : ℝ) :
    HasDerivAt (fun t : ℝ => a + b*t + c*t^2) (b + 2*c*r) r := by
  have hd := (((hasDerivAt_id' r).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 r).const_mul c)
  convert hd using 1
  ring

theorem quadratic (a b c : ℝ) :
    Second (fun t : ℝ => a + b*t + c*t^2) (2*c) := by
  refine ⟨_,Eventually.of_forall (quadratic_derivative a b c),?_⟩
  simpa only [mul_one] using! ((hasDerivAt_id' (0 : ℝ)).const_mul (2*c)).const_add b

theorem root (a b : ℝ) (ha : 0 < a) :
    Second (fun t : ℝ => (a + (2*b)*t + 1*t^2)^(-(1 : ℝ)/2))
      ((3*b^2-a) * a^(-(5 : ℝ)/2)) := by
  let q := fun t : ℝ => a + (2*b)*t + 1*t^2
  have hq : q 0 = a := by simp [q]
  have hq' : 0 < q 0 := hq.symm ▸ ha
  have hd (t : ℝ) : HasDerivAt q (2*b + 2*1*t) t := quadratic_derivative _ _ _ _
  let p : ℝ := -1/2
  refine ⟨fun t => (2*b + 2*1*t) * p * q t ^ (p-1),?_,?_⟩
  · filter_upwards [(hd 0).continuousAt.eventually (lt_mem_nhds hq')] with t ht
    exact (hd t).rpow_const (Or.inl (ne_of_gt ht))
  · have dv := (((hasDerivAt_id' (0 : ℝ)).const_mul (2*1)).const_add (2*b)).mul_const p
    have hu := dv.mul ((hd 0).rpow_const (p := p-1) (Or.inl hq'.ne'))
    convert hu using 1
    rw [hq,show p-1-1 = -(5 : ℝ)/2 by unfold p; ring,
      show p-1 = -(5 : ℝ)/2+1 by unfold p; ring,Real.rpow_add ha,Real.rpow_one]
    unfold p
    ring

end Second

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end

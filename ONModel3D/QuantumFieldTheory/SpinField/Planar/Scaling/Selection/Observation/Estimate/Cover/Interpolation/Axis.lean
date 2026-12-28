module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth one-dimensional partition. Adjacent grid weights
overlap only in the middle half of each interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

def ramp (x : ℝ) := Real.smoothTransition (2*x-1/2)
def axis (x : ℝ) := ramp (x+1) - ramp x

theorem smooth_ramp : ContDiff ℝ ∞ ramp :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2*x-1/2) by fun_prop)

theorem smooth_axis : ContDiff ℝ ∞ axis :=
  (smooth_ramp.comp (contDiff_id.add contDiff_const)).sub smooth_ramp

theorem ramp_left {x : ℝ} (hx : x ≤ 1/4) : ramp x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hx])

theorem ramp_right {x : ℝ} (hx : 3/4 ≤ x) : ramp x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hx])

theorem axis_one {x : ℝ} (hx : |x| ≤ 1/4) : axis x = 1 := by
  rw [axis,ramp_right (by linarith only [(abs_le.mp hx).1]),ramp_left (abs_le.mp hx).2,sub_zero]

theorem axis_zero {x : ℝ} (hx : 3/4 ≤ |x|) : axis x = 0 := by
  rcases le_abs.mp hx with h|h
  · rw [axis,ramp_right (by linarith only [h]),ramp_right h,sub_self]
  rw [axis,ramp_left (by linarith only [h]),ramp_left (by linarith only [h]),sub_self]

theorem telescope (q : ℤ → ℝ) (l : ℤ) (n : ℕ) :
    ∑ k ∈ Icc l (l+n), (q (k-1)-q k) = q (l-1)-q (l+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Icc l (l+(↑(n+1:ℕ):ℤ)) = insert (l+(↑(n+1:ℕ):ℤ)) (Icc l (l+n)) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [hs,sum_insert (by rw [mem_Icc]; omega),ih,
      show l+(↑(n+1:ℕ):ℤ)-1 = l+n by omega]
    ring

theorem axis_sum (M : ℕ) {x : ℝ} (hx : |x| ≤ M) :
    ∑ k ∈ Icc (-(M:ℤ)) M, axis (x-k) = 1 := by
  have ht := telescope (fun k => ramp (x-k)) (-M) (2*M)
  rw [show -(M:ℤ)+↑(2*M:ℕ) = M by omega] at ht
  simp only [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,sub_sub_eq_add_sub] at ht
  have he (z : ℝ) : x + 1 - z = x - z + 1 := by ring
  simp only [he] at ht
  rw [show (∑ k ∈ Icc (-(M:ℤ)) M, axis (x-k)) =
      ramp (x - -(M:ℝ) + 1) - ramp (x-M) from ht,
    ramp_right (by linarith only [(abs_le.mp hx).1]),
    ramp_left (by linarith only [(abs_le.mp hx).2]),sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end

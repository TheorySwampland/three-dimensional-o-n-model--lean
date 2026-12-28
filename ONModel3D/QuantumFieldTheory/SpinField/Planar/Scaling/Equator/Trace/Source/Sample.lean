module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Adjoint

/-! Sample the two polynomial motions on the actual lattice. Centered
differences give the exact Jacobians, without a discretization error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Difference QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

def sampled (a : Spacing) (v : Point 2 → Point 2) (j : Fin 3) (x : Site) : ℝ :=
  v (latticePoint a.val x) j

theorem sampled_delta (a : Spacing) (v : Point 2 → Point 2) (i j : Fin 3) (x : Site) :
    delta i (sampled a v j) x =
      2 * a.val * Motion.slope v a.val (latticePoint a.val x) i j := by
  have ha : latticePoint a.val (x + step i) = latticePoint a.val x + Pi.single i a.val := by
    funext k
    by_cases h : k = i <;> simp [latticePoint, step, h, mul_add]
  have hs : latticePoint a.val (x - step i) = latticePoint a.val x - Pi.single i a.val := by
    funext k
    by_cases h : k = i <;> simp [latticePoint, step, h, mul_sub]
  simp only [delta, sampled, ha, hs, Motion.slope,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero a.property.ne')]

theorem divergence_shear (a : Spacing) (m : Motion) (x : Site) :
    divergence (sampled a m.shear) x = 0 := by
  simp only [divergence, sampled_delta, ← Finset.mul_sum,
    Motion.divergence a.property.ne', mul_zero]

theorem slope_axial {h : ℝ} (hh : h ≠ 0) (m : Motion) (x : Point 2) (i j : Fin 3) :
    Motion.slope m.axial h x i j = if i = 0 ∧ j = 0 then 3 * m.weight x else 0 := by
  rw [Motion.slope, div_eq_iff (mul_ne_zero two_ne_zero hh)]
  cases m <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [Motion.axial, Motion.weight, hi, hj, Ne.symm] <;> ring

theorem divergence_axial (a : Spacing) (m : Motion) (x : Site) :
    divergence (sampled a m.axial) x =
      2 * a.val * (3 * m.weight (latticePoint a.val x)) := by
  simp [divergence, sampled_delta, slope_axial a.property.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end

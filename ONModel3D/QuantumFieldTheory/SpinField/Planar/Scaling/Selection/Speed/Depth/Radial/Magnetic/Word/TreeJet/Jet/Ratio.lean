module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A clipped conditional row stays uniformly close to its unperturbed value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}

def ratio (k : ℕ) (r δ : ℝ) (v w : Direction) := clip k r δ v * (clip k r δ w)⁻¹

theorem ratio_eq (h : coeff 0 w = 1) :
    clip k r δ w * ratio k r δ v w = clip k r δ v := by
  have hh : constantCoeff (clip k r δ w) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,clip_zero h]
    exact one_ne_zero
  rw [ratio,mul_left_comm,PowerSeries.mul_inv_cancel _ hh,mul_one]

theorem ratio_price (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : coeff 0 w = 1) :
    testNorm k r (ratio k r δ v w - 1) ≤ 4*δ := by
  have hi : testNorm k r (1 - clip k r δ w) ≤ 1/2 := by
    rw [← neg_sub,map_neg_eq_map]
    exact (clip_price hδ).trans hd
  refine (cancel_near_one hi _).trans ?_
  rw [mul_sub,ratio_eq h,mul_one,← sub_sub_sub_cancel_right _ _ (1:Direction)]
  linarith only [(map_sub_le_add (testNorm k r) _ _).trans
    (add_le_add (clip_price (k := k) (r := r) (v := v) hδ)
      (clip_price (k := k) (r := r) (v := w) hδ))]

theorem ratio_bound (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : coeff 0 w = 1) :
    testNorm k r (ratio k r δ v w) ≤ 3 := by
  have hi := map_add_le_add (testNorm k r) (ratio k r δ v w - 1) 1
  rw [sub_add_cancel,test_one] at hi
  linarith only [hi,hd,ratio_price (k := k) (r := r) (v := v) hδ hd h]

theorem ratio_equation (hδ : 0 ≤ δ) (hd : δ ≤ 1/2) (h : coeff 0 w = 1) :
    testNorm k r (x-y*ratio k r δ v w) ≤
    2*(testNorm k r (x*w-y*v) +
      testNorm k r x * testNorm k r (w-clip k r δ w) +
      testNorm k r y * testNorm k r (v-clip k r δ v)) := by
  have hi : testNorm k r (1 - clip k r δ w) ≤ 1/2 := by
    rw [← neg_sub,map_neg_eq_map]
    exact (clip_price hδ).trans hd
  refine (cancel_near_one hi _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [mul_sub,mul_left_comm (clip k r δ w) y,ratio_eq h,
    show clip k r δ w*x - y*clip k r δ v = (x*w-y*v) -
      x*(w-clip k r δ w) + y*(v-clip k r δ v) by ring]
  exact (map_add_le_add _ _ _).trans (add_le_add
    ((map_sub_le_add _ _ _).trans (add_le_add le_rfl (map_mul_le_mul _ _ _)))
    (map_mul_le_mul _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

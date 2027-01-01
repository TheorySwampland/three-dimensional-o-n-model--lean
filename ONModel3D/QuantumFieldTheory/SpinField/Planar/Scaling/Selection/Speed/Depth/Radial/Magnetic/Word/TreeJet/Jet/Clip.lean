module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clip a normalized density in the dilated finite-jet seminorm. High moments make its squared error arbitrarily small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}

def clip (k : ℕ) (r δ : ℝ) (v : Direction) :=
  if testNorm k r (v-1) ≤ δ then v else 1

theorem clip_zero (h : coeff 0 v = 1) :
    coeff 0 (clip k r δ v) = 1 := by
  unfold clip
  split
  · exact h
  simp

theorem clip_price (hδ : 0 ≤ δ) : testNorm k r (clip k r δ v - 1) ≤ δ := by
  unfold clip
  split
  · assumption
  rwa [sub_self,map_zero]

theorem norm_scale (hr : 0 ≤ r) (hu : r ≤ 1) (k : ℕ) (v : Direction) :
    testNorm k r v ≤ testNorm k 1 v := by
  rw [testNorm,radius_eq,testNorm,radius_eq,abs_of_nonneg hr,abs_one]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr hu i) (apply_nonneg _ _)

theorem clip_loss (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    (h : coeff 0 v = 1) (p : ℕ) :
    testNorm k r (v-clip k r δ v)^2 ≤
      (r/δ)^p * (1+testNorm k 1 v)^(p+2) := by
  have ht := WordJet.test_positive hr hu k v
  rw [h,map_one] at ht
  have hn := apply_nonneg (testNorm k 1) v
  rw [clip]
  split
  · rw [sub_self,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity
  rename_i h'
  have hh : 1 ≤ r/δ * (1+testNorm k 1 v) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,one_mul]
    exact (le_of_not_ge h').trans
      (ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr))
  have hi := ht.trans ((mul_le_of_le_one_left hn hu).trans (le_add_of_nonneg_left zero_le_one))
  rw [pow_add,← mul_assoc,← mul_pow]
  exact (pow_le_pow_left₀ (apply_nonneg ..) hi 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

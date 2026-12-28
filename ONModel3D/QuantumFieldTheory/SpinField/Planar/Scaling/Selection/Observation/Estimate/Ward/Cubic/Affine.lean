module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Pattern

/-! # Affine reproduction from three full layers of lattice neighbors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Discrete.Cover (box_le shift_plus shift_minus)
open Construction.Displacement renaming step → axisStep

variable {a : Spacing} {f : Site → ℝ} {z y : Site} {b : ℝ} {c : Fin 3 → ℝ}

theorem difference_linear
    (hf : ∀ y, y-z ∈ box 3 → f y = b + ∑ i, c i * point a y i)
    (hy : y-z ∈ box 2) (i : Fin 3) : diff a i f y = c i := by
  rw [diff,hf _ (shift_plus hy i),hf _ (shift_minus hy i),add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · have ha : 0 < a.val := a.property
    simp only [point,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
      Construction.Displacement.step_self,Int.cast_one]
    field_simp
    ring
  intro j _ hj
  simp only [point,Pi.add_apply,Pi.sub_apply,Construction.Displacement.step_other (Ne.symm hj),
    add_zero,sub_zero,sub_self]

theorem difference_square
    (hf : ∀ y, y-z ∈ box 3 → f y = b + ∑ i, c i * point a y i)
    (hy : y-z ∈ box 1) (i j : Fin 3) : diff a i (diff a j f) y = 0 := by
  rw [diff,difference_linear hf (shift_plus hy i),difference_linear hf (shift_minus hy i),
    sub_self,mul_zero]

theorem difference_cube
    (hf : ∀ y, y-z ∈ box 3 → f y = b + ∑ i, c i * point a y i)
    (k i j : Fin 3) : diff a k (diff a i (diff a j f)) z = 0 := by
  have hz : z-z ∈ box 0 := by rw [sub_self]; exact Construction.Displacement.origin_mem _
  rw [diff,difference_square hf (shift_plus hz k),difference_square hf (shift_minus hz k),
    sub_self,mul_zero]

theorem affine
    (hf : ∀ y, y-z ∈ box 3 → f y = b + ∑ i, c i * point a y i) (p : Point 2) :
    poly a f z p = b + ∑ i, c i * p i := by
  have hz (r) : z-z ∈ box r := by rw [sub_self]; exact Construction.Displacement.origin_mem _
  have he (i j) : square a f z i j p = 0 := by
    simp only [square,lift,difference_square hf (hz 1),difference_cube hf,zero_div,mul_zero,
      Finset.sum_const_zero,add_zero]
  have hg (i) : slope a f z i p = c i := by
    simp only [slope,lift,linear,he,difference_linear hf (hz 2),difference_cube hf,mul_zero,
      Finset.sum_const_zero,sub_zero,add_zero]
  rw [poly,lift,hf _ (hz 3),add_assoc,← Finset.sum_add_distrib]
  refine congrArg (b + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end

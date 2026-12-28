module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Uniform

/-! Differentiating a map with a position-dependent flow time adds a
rank-one term. Transporting a covector together with the volume form
avoids dividing by the determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} {a b : E →L[ℝ] ℝ} {t A D : ℝ}

def shift (a : E →L[ℝ] ℝ) (v : E) (t : ℝ) (w : E) : E := w + (t*a w) • v

def ratio (a : E →L[ℝ] ℝ) (v : E) (t : ℝ) : ℝ := 1 + t * a v

def minor (a b : E →L[ℝ] ℝ) (v : E) (t : ℝ) (w : E) : ℝ :=
  ratio a v t * b w - (t*b v)*a w

theorem minor_shift (a b : E →L[ℝ] ℝ) (v : E) (t : ℝ) (w : E) :
    minor a b v t (shift a v t w) = ratio a v t * b w := by
  simp only [minor,shift,ratio,map_add,map_smul,smul_eq_mul]
  ring

theorem minor_same (a : E →L[ℝ] ℝ) (v : E) (t : ℝ) (w : E) :
    minor a a v t w = a w := by
  unfold minor ratio
  ring

theorem minor_zero (a : E →L[ℝ] ℝ) (v : E) (t : ℝ) (w : E) :
    minor a 0 v t w = 0 := by simp [minor]

theorem eval_le (ha : ‖a‖ ≤ A) (hv : ‖v‖ ≤ D) : |a v| ≤ A*D := by
  rw [← Real.norm_eq_abs]
  exact (a.le_of_opNorm_le ha _).trans (mul_le_mul_of_nonneg_left hv ((norm_nonneg _).trans ha))

theorem ratio_le (ha : ‖a‖ ≤ A) (hv : ‖v‖ ≤ D) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |ratio a v t| ≤ 1 + A*D := by
  refine (abs_add_le ..).trans ?_
  rw [abs_one,abs_mul,abs_of_nonneg ht.1]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (eval_le ha hv))

theorem minor_le (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    (hv : ‖v‖ ≤ D) (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : ‖w‖ ≤ 1) :
    |minor a b v t w| ≤ (1 + A*D)*A + (A*D)*A := by
  have hA := (norm_nonneg _).trans ha
  have hD := (norm_nonneg _).trans hv
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht.1]
  exact add_le_add (mul_le_mul (ratio_le ha hv ht) ((eval_le hb hw).trans_eq (mul_one _))
    (abs_nonneg _) (by positivity))
    (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (eval_le hb hv))
      ((eval_le ha hw).trans_eq (mul_one _)) (abs_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

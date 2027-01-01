module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a displacement by its own size. This keeps the
parameters bounded even when the second mark is far from the
centre, and controls their variation at the first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Set Real Motion
open QFTInfra.Foundation (Point)

def depth (x : Point 2) := 1 + ‖x‖

def parameters (x z : Point 2) (K : ℝ) : Variable :=
  let c := (depth (x+z))⁻¹
  (c • (x+z), (depth x)⁻¹ • (c • z), c, min 4 (K*c^2))

theorem depth_pos (x : Point 2) : 0 < depth x := by unfold depth; positivity

theorem depth_le (x : Point 2) : ‖x‖ ≤ depth x := le_add_of_nonneg_left one_pos.le

theorem unit (x : Point 2) : (depth x)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg _))

theorem unit_norm (x : Point 2) : ‖(depth x)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (depth_pos _)).le,
    inv_mul_le_iff₀ (depth_pos _),mul_one]
  exact depth_le _

theorem second_norm (x z : Point 2) :
    ‖(depth x)⁻¹ • ((depth (x+z))⁻¹ • z)‖ ≤ 2 := by
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (depth_pos _)).le,
    Real.norm_of_nonneg (inv_pos.mpr (depth_pos _)).le,
    inv_mul_le_iff₀ (depth_pos _),inv_mul_le_iff₀ (depth_pos _)]
  have hh := norm_sub_le (x+z) x
  rw [add_sub_cancel_left] at hh
  unfold depth
  linarith only [hh,norm_nonneg x,norm_nonneg (x+z),mul_nonneg (norm_nonneg x) (norm_nonneg (x+z))]

theorem norm_parameters (x z : Point 2) {K : ℝ} (hk : 0 ≤ K) :
    ‖parameters x z K‖ ≤ 4 := by
  simp only [parameters,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨(unit_norm _).trans (by norm_num),(second_norm _ _).trans (by norm_num),?_,?_⟩
  · rw [abs_of_pos (inv_pos.mpr (depth_pos _))]
    exact (unit _).trans (by norm_num)
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left ..

theorem move (x z : Point 2) :
    |(depth (x+z))⁻¹ - (depth x)⁻¹| ≤ ‖z‖ / depth x * (depth (x+z))⁻¹ := by
  have ha := depth_pos (x+z)
  have hb := depth_pos x
  rw [inv_sub_inv (ne_of_gt ha) (ne_of_gt hb),abs_div,abs_of_pos (mul_pos ha hb)]
  have he : |depth x - depth (x+z)| ≤ ‖z‖ := by
    rw [depth,depth,add_sub_add_left_eq_sub]
    exact (abs_norm_sub_norm_le _ _).trans_eq (by rw [← norm_sub_rev,add_sub_cancel_left])
  refine (div_le_div_of_nonneg_right he (mul_pos ha hb).le).trans_eq ?_
  field_simp

theorem direction_dist (x z : Point 2) :
    dist ((depth (x+z))⁻¹ • (x+z)) ((depth x)⁻¹ • x) ≤ 2 * (‖z‖ / depth x) := by
  rw [dist_eq_norm,show (depth (x+z))⁻¹ • (x+z) - (depth x)⁻¹ • x =
    ((depth (x+z))⁻¹ - (depth x)⁻¹) • (x+z) + (depth x)⁻¹ • z by
    rw [sub_smul,smul_add (depth x)⁻¹]; abel]
  refine (norm_add_le ..).trans ?_
  have hb := depth_pos x
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (inv_pos.mpr hb).le,
    inv_mul_eq_div, two_mul]
  refine add_le_add ?_ le_rfl
  refine (mul_le_mul_of_nonneg_right (move x z) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  have he := unit_norm (x+z)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (depth_pos _)).le] at he
  exact mul_le_of_le_one_right (by positivity) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end

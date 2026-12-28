module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Even.Uniform.Radius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! Place an integer prediction cube at the time of each shell. Its
radius is much smaller than every occupied offset of that shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset
open Speed (spacing)
open Equator.Peak.Wall (terminal)

def reach (t : ℝ) (d : ℤ) := terminal (t + d + Real.log (1/1000))

variable {t : ℝ} {d : ℤ} {m M : ℕ} {z : Site}

theorem reach_upper (t : ℝ) (d : ℤ) :
    (spacing t).val * reach t d ≤ Real.exp d / 1000 :=
  (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_pos _).le)
    (spacing t).property.le).trans_eq (Even.Uniform.scale t d)

theorem reach_lower (t : ℝ) (d : ℤ) :
    Real.exp d / 1000 < (spacing t).val * ((reach t d : ℝ) + 1) :=
  (Even.Uniform.scale t d).symm.trans_lt (mul_lt_mul_of_pos_left
    (Nat.lt_floor_add_one _) (spacing t).property)

theorem reach_large (hm : 4096 ≤ m) (hz : z ∈ offsets (spacing t) m M d) :
    2 ≤ reach t d := by
  have hu : (↑(m-1:ℕ):ℝ) < ‖z‖ :=
    lt_of_not_ge (mt mem_box_norm.mpr (mem_sdiff.mp (mem_offsets.mp hz).1).2)
  have h : (4095:ℝ) ≤ (m-1:ℕ) := by exact_mod_cast (show 4095 ≤ m-1 by omega)
  have hv := mul_lt_mul_of_pos_left (h.trans_lt hu) (spacing t).property
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_two]
  apply le_of_mul_le_mul_left _ (spacing t).property
  linarith only [hv.trans_le (offset_bounds hz).1,reach_lower t d,
    show 0 < (spacing t).val from (spacing t).property]

theorem reach_distance (hz : z ∈ offsets (spacing t) m M d) :
    20*(reach t d:ℝ) < ‖z‖ := by
  have ha : 0 < (spacing t).val := (spacing t).property
  have hh := (offset_bounds hz).2.trans_le (mul_le_mul_of_nonneg_right
    Real.exp_one_lt_three.le (by positivity))
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [reach_upper t d,hh,Real.exp_pos d]

theorem reach_bounds (hm : 4096 ≤ m) (hz : z ∈ offsets (spacing t) m M d) :
    2 ≤ reach t d ∧ Real.exp d / 2000 ≤ (spacing t).val * reach t d ∧
    (spacing t).val * reach t d ≤ Real.exp d / 1000 ∧
    20*(reach t d:ℝ) < ‖z‖ ∧ z ∈ box (2048*reach t d) := by
  have h := reach_large hm hz
  have ht : (2:ℝ) ≤ reach t d := by exact_mod_cast h
  have ha : 0 < (spacing t).val := (spacing t).property
  have hl : Real.exp d / 2000 ≤ (spacing t).val * reach t d := by
    linarith only [reach_lower t d,mul_le_mul_of_nonneg_left ht ha.le,ha]
  refine ⟨h,hl,reach_upper t d,reach_distance hz,?_⟩
  rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hl,(offset_bounds hz).1,Real.exp_pos d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end

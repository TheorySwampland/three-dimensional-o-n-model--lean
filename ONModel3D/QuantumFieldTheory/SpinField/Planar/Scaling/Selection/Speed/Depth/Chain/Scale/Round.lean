module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Reference
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

/-- The half-width of a nearest odd lattice block to a nonnegative real width. -/
def roundedRadius (y : ℝ) : ℕ := ⌊y / 2⌋₊

theorem width_radius (m L i : ℕ) : width (radius m L i) = width L * (width m)^i := by
  induction i with
  | zero => simp [radius]
  | succ i ih => rw [radius, Recovery.Layer.Band.Tree.width_combine, ih, pow_succ, mul_assoc]

theorem round_width {y : ℝ} (hy : 0 ≤ y) : |(width (roundedRadius y) : ℝ) - y| ≤ 1 := by
  change |(↑(2 * ⌊y / 2⌋₊ + 1 : ℕ) : ℝ) - y| ≤ 1
  push_cast
  have hlo := Nat.floor_le (div_nonneg hy zero_le_two)
  have hhi := Nat.lt_floor_add_one (y / 2)
  exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩

theorem round_width_iterate {y : ℝ} (hy : 0 ≤ y) (m i : ℕ) :
    |(width (radius m (roundedRadius y) i) : ℝ) - y * (width m : ℝ)^i| ≤ (width m : ℝ)^i := by
  have hb : 0 ≤ (width m : ℝ)^i := pow_nonneg (Nat.cast_nonneg _) _
  rw [width_radius, Nat.cast_mul, Nat.cast_pow, ← sub_mul, abs_mul, abs_of_nonneg hb]
  exact mul_le_of_le_one_left hb (round_width hy)

theorem round_relative {y : ℝ} (hy : 0 < y) (m i : ℕ) :
    |(width (radius m (roundedRadius y) i) : ℝ) / (y * (width m : ℝ)^i) - 1| ≤ 1 / y := by
  have hb : 0 < (width m : ℝ)^i := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  have hd := mul_pos hy hb
  have he (a : ℝ) : (a - y * (width m : ℝ)^i) / (y * (width m : ℝ)^i) =
      a / (y * (width m : ℝ)^i) - 1 := by rw [sub_div, div_self hd.ne']
  rw [← he, abs_div, abs_of_pos hd]
  calc
    _ ≤ (width m : ℝ)^i / (y * (width m : ℝ)^i) :=
      div_le_div_of_nonneg_right (round_width_iterate hy.le m i) hd.le
    _ = 1 / y := by
      nth_rw 1 [← one_mul ((width m : ℝ)^i)]
      exact mul_div_mul_right 1 y hb.ne'

/-- Rounding the length moves a translated block center by the same width error
times the norm of its cell index. -/
theorem round_center {y : ℝ} (hy : 0 ≤ y) (m i : ℕ) (c z : Site) :
    ‖Root.embed (Root.Block.center c (radius m (roundedRadius y) i) z) -
      (Root.embed c + (y * (width m : ℝ)^i) • Root.embed z)‖ ≤ (width m : ℝ)^i * ‖z‖ := by
  have hz : ‖Root.embed z‖ = ‖z‖ := Grid.norm_embed z
  rw [Root.Block.center, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hz]
  exact mul_le_mul_of_nonneg_right (round_width_iterate hy m i) (norm_nonneg _)

private theorem log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a - b ≤ 1) :
    Real.log a - Real.log b ≤ 1 / b := calc
  _ = Real.log (a / b) := (Real.log_div ha.ne' hb.ne').symm
  _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  _ = (a - b) / b := by rw [sub_div, div_self hb.ne']
  _ ≤ _ := div_le_div_of_nonneg_right h hb.le

theorem round_log {y : ℝ} (hy : 2 ≤ y) (m i : ℕ) :
    |Real.log (width (radius m (roundedRadius y) i)) -
      (Real.log y + Real.log (width m) * i)| ≤ 2 / y := by
  let a : ℝ := width (roundedRadius y)
  have ha : 0 < a := Nat.cast_pos.mpr (width_pos _)
  have hb : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hy' : 0 < y := by linarith only [hy]
  rw [width_radius, Nat.cast_mul, Nat.cast_pow, Real.log_mul ha.ne' (pow_ne_zero _ hb.ne'),
    Real.log_pow, mul_comm (i : ℝ), add_sub_add_right_eq_sub]
  have hd : -1 ≤ a - y ∧ a - y ≤ 1 := abs_le.mp (round_width hy'.le)
  have hc : 1 / a ≤ 2 / y := (div_le_div_iff₀ ha hy').mpr (by linarith only [hy, hd.1])
  have hlo := (log_sub_le hy' ha (by linarith only [hd.1])).trans hc
  have hhi := (log_sub_le ha hy' hd.2).trans
    (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 2 by norm_num) hy'.le)
  exact abs_le.mpr ⟨by linarith only [hlo], hhi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end

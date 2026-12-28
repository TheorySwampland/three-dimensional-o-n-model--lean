module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Board
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A lattice board for compact supports of arbitrary size

Only the board and its two-point estimates use the finer reciprocal
spacing. The physical sites and the magnetic fields retain their
original spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth

open Critical NonGaussian Scaling Filter MeasureTheory
open Recovery.Smooth (board distance)

def scale (k : ℕ) := k+2

theorem scale_pos (k : ℕ) : 0 < scale k := Nat.succ_pos _

def fine (k : ℕ) (a : Spacing) : Spacing :=
  ⟨((↑(scale k * meshRadius a : ℕ)) : ℝ)⁻¹,
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (scale_pos k) (meshRadius_pos a)))⟩

theorem fine_radius (k : ℕ) (a : Spacing) : meshRadius (fine k a) = scale k * meshRadius a :=
  meshRadius_reciprocal _ (Nat.mul_pos (scale_pos k) (meshRadius_pos a))

theorem fine_le (k : ℕ) (a : Spacing) : fine k a ≤ a := by
  change ((↑(scale k * meshRadius a : ℕ)) : ℝ)⁻¹ ≤ a.val
  have hp : 0 < (scale k : ℝ) := Nat.cast_pos.mpr (scale_pos k)
  rw [Nat.cast_mul,mul_inv_rev,← div_eq_mul_inv,div_le_iff₀ hp]
  refine (inv_meshRadius_le a).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 2 ≤ scale k by unfold scale; omega)) a.property.le

theorem tendsto_fine (k : ℕ) : Tendsto (fine k) atBot atBot :=
  tendsto_atBot.mpr fun b => (eventually_le_atBot b).mono fun a h => (fine_le k a).trans h

theorem closer (k : ℕ) (a : Spacing) (x y : Site) :
    dist (location (fine k a) x) (location (fine k a) y) ≤ dist (location a x) (location a y) := by
  rw [distance,distance]
  exact mul_le_mul_of_nonneg_right (fine_le k a) dist_nonneg

theorem on_board {a : Spacing} {k : ℕ} {x : Site} (hx : ‖location a x‖ ≤ (k:ℝ)+1) :
    x ∈ board (fine k a) := by
  have hb : a.val * ‖x‖ ≤ (k:ℝ)+1 := (norm_sample_site a x).symm.trans_le hx
  have hR : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hr := (inv_le_iff_one_le_mul₀ hR).mp (inv_meshRadius_le a)
  have hk := Nat.cast_nonneg (α := ℝ) k
  rw [board,fine_radius,mem_box_norm,scale]
  push_cast
  apply le_of_mul_le_mul_left _ a.property
  linarith only [hb,hr,hk,mul_le_mul_of_nonneg_left hr hk]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def factor (k : ℕ) := Real.sqrt (slidingConstant * (scale k:ℝ)^5)

theorem factor_pos (k : ℕ) : 0 < factor k := by
  have h := slidingConstant_pos
  have h₀ := scale_pos k
  unfold factor
  positivity

theorem amplitude (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (a : Spacing) :
    Critical.amplitude ν (meshRadius a) ≤
      factor k * Critical.amplitude ν (meshRadius (fine k a)) := by
  rw [fine_radius]
  let n := meshRadius a
  let m := scale k
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (scale_pos k)
  have h := Threshold.boxSum_scale hν (meshRadius_pos a) (Nat.le_mul_of_pos_left n (scale_pos k))
  change boxSum ν (m*n) / (↑(m*n:ℕ):ℝ)^2 ≤ slidingConstant * (boxSum ν n / (n:ℝ)^2) at h
  rw [Nat.cast_mul] at h
  field_simp at h
  have hs : 0 < Real.sqrt ((n:ℝ)^3 * boxSum ν n) :=
    Real.sqrt_pos.mpr (mul_pos (pow_pos hn _) (Threshold.boxSum_pos hν _))
  change (Real.sqrt ((n:ℝ)^3 * boxSum ν n))⁻¹ ≤
    Real.sqrt (slidingConstant * (m:ℝ)^5) *
      (Real.sqrt ((↑(m*n:ℕ):ℝ)^3 * boxSum ν (m*n)))⁻¹
  have hs' := Real.sqrt_pos.mpr (mul_pos (pow_pos (Nat.cast_pos.mpr
    (Nat.mul_pos (scale_pos k) (meshRadius_pos a))) 3) (Threshold.boxSum_pos hν (m*n)))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hs hs',one_mul,
    ← Real.sqrt_mul (mul_nonneg slidingConstant_pos.le (by positivity)),Nat.cast_mul]
  apply Real.sqrt_le_sqrt
  linarith only [mul_le_mul_of_nonneg_left h (pow_pos (mul_pos hm hn) 3).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Smooth
end

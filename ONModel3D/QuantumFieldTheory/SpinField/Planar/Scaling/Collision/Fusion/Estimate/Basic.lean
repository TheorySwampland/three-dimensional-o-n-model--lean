module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Limit

/-! The two units are positive at every radius used in the averages.
The outer ratio bounds the cost of the near mark, including its unit scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

open NonGaussian

variable {ν : State} {r R i j : ℕ} {C : ℝ}

theorem A_pos (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) : 0 < A ν r :=
  div_pos (Threshold.boxSum_pos hν r) (by positivity)

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hR : 0 < R) :
    0 < unit ν r R :=
  div_pos (mul_pos (A_pos hν hr) (Qualification.amplitude_pos hν R)) (A_pos hν hR)

theorem H_nonneg (hν : IsFreeBoundaryState betaChi ν) (x u v : Site) : 0 ≤ H ν x u v := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  exact Bridge.fourPoint_nonneg Threshold.betaChi_pos.le x x u v

theorem width_le_unit_at {ρ : Slope} (hν : IsFreeBoundaryState betaChi ν) (h : GoodAt ρ ν C i j) :
    NearLeg.width ν (ρ.val) i ≤ C * unit ν (2^i) (2^j) := by
  rw [unit,← mul_div_assoc,le_div_iff₀' (A_pos hν (by positivity))]
  exact h.ratio

theorem unit_floor_at {ρ : Slope} (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (h : GoodAt ρ ν C i j) :
    B ν 1 / C ≤ ((2:ℝ)^i)^(ρ.val:ℝ) * unit ν (2^i) (2^j) := by
  rw [div_le_iff₀' (zero_lt_one.trans_le hC),mul_left_comm]
  exact (NearLeg.budget_floor ν (ρ.val) i).trans
    (mul_le_mul_of_nonneg_left (width_le_unit_at hν h) (by positivity))

theorem width_le_unit (hν : IsFreeBoundaryState betaChi ν) (h : Good ν C i j) :
    NearLeg.width ν (7/4) i ≤ C * unit ν (2^i) (2^j) :=
  width_le_unit_at (ρ := Slope.base) hν h.at_base

theorem unit_floor (hν : IsFreeBoundaryState betaChi ν) (hC : 1 ≤ C) (h : Good ν C i j) :
    B ν 1 / C ≤ ((2:ℝ)^i)^(7/4:ℝ) * unit ν (2^i) (2^j) :=
  unit_floor_at (ρ := Slope.base) hν hC h.at_base

theorem Apart.swap {δ : ℝ} {u v : Site} {Y : Finset Site} (h : Apart r δ u v Y) :
    Apart r δ v u Y :=
  ⟨h.right,h.left,h.near,(dist_comm u v) ▸ h.gap,h.gapRight,h.gapLeft⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate

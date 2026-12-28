module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Basic

/-! The charge cost and its dyadic envelope on a free subcritical
row. These bounds use the true inner width and outer amplitude of that row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Collision (State)
open Collision.Fusion (Slope GoodAt A B)
open Collision.Fusion.Estimate (unit)

variable {ν : State} {r R i j : ℕ} {C : ℝ}

theorem boxSum_pos (hν : Active ν) (r : ℕ) : 0 < boxSum ν r := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact positive hb r

theorem A_pos (hν : Active ν) (hr : 0 < r) : 0 < A ν r :=
  div_pos (hν.boxSum_pos r) (by positivity)

theorem unit_pos (hν : Active ν) (hr : 0 < r) (hR : 0 < R) :
    0 < unit ν r R :=
  div_pos (mul_pos (hν.A_pos hr) (hν.amplitude_pos R)) (hν.A_pos hR)

theorem A_one (β : Band) : 1 ≤ A (XY.freeState β) 1 := by
  rw [A, Nat.cast_one, one_pow, div_one]
  exact Critical.one_le_susceptibility (band β).regular.nonneg 1

theorem integral_kernel (hν : Active ν) (x y : Site) :
    (∫ σ, XY.re ((XY.point (σ x) / XY.point (σ y)) ^ 2) ∂ν.toMeasure) = Charge.kernel ν (x-y) := by
  have he := integral_translate y ν (Charge.continuous_dipole (x-y) 0)
  rw [(translationInvariant_iff _).mp hν.regular.reflection.stationary y] at he
  simpa only [Charge.kernel, shift, add_zero, add_sub_cancel] using he.symm

theorem twoPoint_pos (hν : Active ν) (x : Site) : 0 < twoPoint ν x := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact Bridge.Arm.spinTwoPoint_pos hb.1 x

alias width_pos := Ratio.Window.width_pos

alias width_le := Ratio.Window.width_le

theorem width_le_unit_at {ρ : Slope} (hν : Active ν) (h : GoodAt ρ ν C i j) :
    NearLeg.width ν (ρ.val) i ≤ C * unit ν (2^i) (2^j) := by
  rw [unit,← mul_div_assoc,le_div_iff₀' (A_pos hν (by positivity))]
  exact h.ratio

theorem unit_floor_at {ρ : Slope} (hν : Active ν) (hC : 1 ≤ C) (h : GoodAt ρ ν C i j) :
    B ν 1 / C ≤ ((2:ℝ)^i)^(ρ.val:ℝ) * unit ν (2^i) (2^j) := by
  rw [div_le_iff₀' (zero_lt_one.trans_le hC),mul_left_comm]
  exact (NearLeg.budget_floor ν (ρ.val) i).trans
    (mul_le_mul_of_nonneg_left (width_le_unit_at hν h) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

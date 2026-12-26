module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Remainder
import Mathlib.Tactic

/-! A pressure difference at the same field eliminates the bulk pressure and all terms linear in the aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

def Relative (N : ℕ+) (β ρ : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → Tendsto (fun L =>
    Real.log (Z N L β r) - r * Real.log (Z N L β 1) -
      (main N L ρ r - r * main N L ρ 1)) widths (𝓝 0)

def drift (N L : ℕ+) (β ρ : ℝ) := H N L β 1 - main N L ρ 1

theorem log_ratio_relative (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    H N L β r - r * H N L β 1 =
      Real.log (Z N L β r) - r * Real.log (Z N L β 1) := by
  rw [H_eq N hβ hL hr 0, H_eq N hβ hL Nat.one_pos 0, D, D, Nat.cast_one]
  ring

theorem Relative.remainder (h : Relative N β ρ) (hβ : 0 ≤ β) (hr : 0 < r) :
    Tendsto (fun L => H N L β r - main N L ρ r - r * drift N L β ρ) widths (𝓝 0) := by
  refine (h r hr).congr' ?_
  filter_upwards [even] with L hL
  rw [← log_ratio_relative N hβ hL hr, drift]
  ring

theorem Relative.bounded (h : Relative N β ρ) (hβ : 0 ≤ β) (hρ : 0 < ρ) :
    ∃ A : ℝ, ∀ r : ℕ, 0 < r → ∀ᶠ L in widths,
      |H N L β r - basic N L r - r * drift N L β ρ| ≤ A := by
  refine ⟨1 + |d N * Real.log ρ - Real.log (cN N)| + d N * B 1, fun r hr => ?_⟩
  have hh := (h.remainder hβ hr).abs
  rw [abs_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one] with L hl
  have he := main_sub_basic N L hρ hr
  have hu := mul_le_mul_of_nonneg_left (B_le hr) (d_nonneg N)
  have hl' := mul_nonneg (d_nonneg N) (B_nonneg hr)
  have h₀ := le_abs_self (d N * Real.log ρ - Real.log (cN N))
  have h₁ := neg_le_abs (d N * Real.log ρ - Real.log (cN N))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1, he, hl', hu, h₁],
    by linarith only [(abs_le.mp hl).2, he, hu, h₀]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

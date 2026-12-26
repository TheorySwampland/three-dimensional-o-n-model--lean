module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Pressure
import Mathlib.Tactic

/-! Equivalent scaling by the volume factor in the local sphere chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

def coefficient (N : ℕ+) (ρ : ℝ) (r : ℕ) :=
  1 / cN N * (ρ / r) ^ d N * Real.exp (d N * B r)

theorem sqrt_pow (N : ℕ+) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ (N.val - 1) = x ^ d N := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx, Nat.cast_sub N.pos, Nat.cast_one, d]
  congr 1
  ring

theorem coefficient_pos (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) :
    0 < coefficient N ρ r := by
  have := cN_pos N
  unfold coefficient
  positivity

theorem scale_eq (N L : ℕ+) (hρ : 0 < ρ) (r : ℕ) :
    scale N L ρ r = coefficient N ρ r * Real.sqrt L.val ^ (N.val - 1) := by
  rw [scale, coefficient, show ρ * (L.val:ℝ) / r = ρ / r * (L.val:ℝ) by ring,
    Real.mul_rpow (by positivity) (by positivity), sqrt_pow N (Nat.cast_nonneg _)]
  ring

theorem Asymptotic.normalized (h : Asymptotic N β ρ) (hρ : 0 < ρ) (hr : 0 < r) :
    Tendsto (fun L => theta N L β r / Real.sqrt L.val ^ (N.val - 1))
      widths (𝓝 (coefficient N ρ r)) := by
  have ht := (h r hr).mul_const (coefficient N ρ r)
  rw [one_mul] at ht
  refine ht.congr fun L => ?_
  rw [scale_eq N L hρ]
  have := coefficient_pos N hρ hr
  have := width_pos L
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

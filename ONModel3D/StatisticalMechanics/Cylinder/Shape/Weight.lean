module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Event
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Normalization
import Mathlib.Tactic

/-! At time rL/2, the stationary pair puts a fixed positive mass within distance O(√(r/L)). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

def radius (a J : ℝ) (L : ℕ+) (r : ℕ) :=
  Real.sqrt (4 * J / a * r / L.val)

theorem radius_pos (ha : 0 < a) (hJ : 0 < J) (L : ℕ+) (hr : 0 < r) :
    0 < radius a J L r := by
  have := width_pos L
  unfold radius
  positivity

theorem log_radius (ha : 0 < a) (hJ : 0 < J) (L : ℕ+) (hr : 0 < r) :
    Real.log (radius a J L r) =
      (Real.log (4 * J / a) - Real.log ((L.val : ℝ) / r)) / 2 := by
  have := width_pos L
  rw [radius, Real.log_sqrt (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (width_pos L).ne' (by positivity)]
  ring

theorem jump_bound (hβ : 0 ≤ β) (ha : 0 < a) (hJ : 0 < J) (hr : 0 < r) (hm : 0 < m)
    (he : r * L.val = 2 * m) (h1 : jump N L β 1 ≤ J / (L.val : ℝ)^2) :
    jump N L β m / radius a J L r ^ 2 ≤ a / 4 := by
  have hl := width_pos L
  have hm' : (m : ℝ) ≤ (r : ℝ) * L.val := by exact_mod_cast (show m ≤ r * L.val by omega)
  have hu := (jump_le N L hβ hm).trans
    ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ J / (L.val : ℝ)^2)))
  rw [div_le_iff₀ (pow_pos (radius_pos ha hJ L hr) 2), radius, Real.sq_sqrt (by positivity)]
  exact hu.trans_eq (by field_simp)

theorem pair_high (hβ : 0 ≤ β) (ha : 0 < a) (hJ : 0 < J) (hr : 0 < r) (hm : 0 < m)
    (he : r * L.val = 2 * m) (h0 : a ≤ mass N L β) (h1 : jump N L β 1 ≤ J / (L.val : ℝ)^2) :
    a / 2 ≤ (pair N L β m).real (close N L (√(a/4)) (radius a J L r)) := by
  have h := h0.trans (mass_le N L β hm (√(a/4)) (radius_pos ha hJ L hr))
  rw [Real.sq_sqrt (by positivity)] at h
  linarith only [h, jump_bound hβ ha hJ hr hm he h1]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end

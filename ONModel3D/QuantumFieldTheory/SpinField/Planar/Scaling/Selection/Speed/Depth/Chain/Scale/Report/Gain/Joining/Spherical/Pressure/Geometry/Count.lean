module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The number of distinct parents is bounded by a uniform
constant times one plus the child count divided by the block ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset
open scoped Classical

variable {I E : Type*} [MetricSpace E] {G : Gas I}
    {S : Finset I} {x : I} {z : I → E} {r : ℝ}

variable {J : Type*} {p : I → J} {k M : ℕ}

theorem count (h : G.Connected S) (hz : ∀ i j, G.clash i j → dist (z i) (z j) ≤ r)
    (hk : 0 < k) (U : I → Finset J) (hu : ∀ i, (U i).card ≤ M)
    (hp : ∀ i j, dist (z j) (z i) ≤ (k:ℝ)*r → p i ∈ U j) :
    ((S.image p).card:ℝ) ≤ M * (1 + (S.card:ℝ) / k) := by
  have ht := charge h hz U hu hp
  rcases le_total S.card k with hs|hs
  · rw [min_eq_left hs,mul_comm S.card] at ht
    have he := Nat.le_of_mul_le_mul_right ht (card_pos.mpr h.1)
    refine (Nat.cast_le.mpr he).trans ?_
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right hs,mul_comm S.card] at ht
  rw [mul_add,mul_one,← mul_div_assoc]
  refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) ?_
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
  exact_mod_cast ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end

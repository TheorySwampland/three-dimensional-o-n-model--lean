module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Limit
import Mathlib.Tactic.Ring

/-! The rounded separation unit and the original mesh radius
are comparable, with room for eroding either face by a full unit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def factor (q : ℕ) := (2*q+1)*(2*q)

variable {a : Spacing} {δ : ℝ} {q n : ℕ} {x l u : ℤ}

theorem radius_bounds (a : Spacing) (ha : a.val ≤ 1) :
    1 ≤ a.val * Layer.radius a ∧ a.val * Layer.radius a ≤ 2 := by
  have hp := a.property
  have he : (Layer.radius a:ℝ) < a.val⁻¹ + 1 :=
    Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)
  refine ⟨((inv_le_iff_one_le_mul₀ hp).mp (Nat.le_ceil _)).trans_eq (mul_comm ..),?_⟩
  refine (mul_le_mul_of_nonneg_left he.le hp.le).trans ?_
  rw [mul_add,mul_inv_cancel₀ hp.ne',mul_one]
  linarith only [ha]

theorem cover (hq : 1 ≤ q) (hn : 1 ≤ n/q) : n ≤ 2*q*(n/q) := by
  have h := Nat.lt_mul_div_succ n hq
  refine h.le.trans ((Nat.mul_le_mul_left q (by omega : n/q+1 ≤ 2*(n/q))).trans_eq ?_)
  ring

theorem at_scale (ha : a.val ≤ 1) (q : ℕ) :
    a.val * (Layer.radius a/q:ℕ) * (q:ℝ) ≤ 2 := by
  rw [mul_assoc]
  refine le_trans ?_ (radius_bounds a ha).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self (Layer.radius a) q)
    a.property.le

theorem clearance (ha : a.val ≤ 1) (hq : 1 ≤ q) (hδ : 32 ≤ δ*q) :
    16 * a.val * (Layer.radius a / q : ℕ) ≤ δ := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hq : 0 < (q:ℝ))
  linarith only [hδ,at_scale ha q]

theorem length (ha : a.val ≤ 1) (hq : 1 ≤ q)
    (h : 204 ≤ (a.val * u - a.val * l) * q) :
    102 * ((Layer.radius a / q : ℕ) : ℤ) ≤ u-l := by
  have hh : 102 * ((Layer.radius a / q : ℕ) : ℝ) ≤ (u:ℝ) - l := by
    apply le_of_mul_le_mul_left _ (mul_pos a.property (Nat.cast_pos.mpr hq : 0 < (q:ℝ)))
    linarith only [h,at_scale ha q]
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  exact hh

theorem point (ha : a.val ≤ 1) (hx : |a.val * x| ≤ q) :
    -↑(q*Layer.radius a : ℕ) ≤ x ∧ x ≤ ↑(q*Layer.radius a : ℕ) := by
  have he : |(x:ℝ)| ≤ ↑(q*Layer.radius a : ℕ) := by
    apply le_of_mul_le_mul_left _ a.property
    rw [Nat.cast_mul,mul_left_comm _ (q:ℝ)]
    rw [abs_mul,abs_of_pos a.property] at hx
    exact hx.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (radius_bounds a ha).1)
  exact_mod_cast (abs_le.mp he)

theorem corner {z : Site} (ha : a.val ≤ 1) (hq : 1 ≤ q) (hn : 1 ≤ Layer.radius a / q)
    (hx : ∀ i, |a.val * z i| ≤ q) : z ∈ box (factor q * (Layer.radius a / q)) := by
  have hh : q * Layer.radius a ≤ factor q * (Layer.radius a / q) := by
    rw [factor,mul_assoc]
    exact Nat.mul_le_mul (by omega) (cover hq hn)
  rw [box_mem_iff]
  intro i
  have he := point ha (hx i)
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
end

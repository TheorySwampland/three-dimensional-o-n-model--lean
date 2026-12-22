module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Scale.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Scale.Volume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorption of the magnetic volume losses in large-charge/encounter.md
(8). The charge regularity is used only with the original outer endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

variable {X Y : ℕ → ℝ} {ε C : ℝ} {m L R r l : ℕ}

theorem ScaleChoice.cost_pos (hc : ScaleChoice ε m L) : 0 < scaleCost m L := by
  have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 2) hc.two
  unfold scaleCost volumeFactor
  positivity

/-- The spare half-exponents at the m - 1 other sites pay for nine
powers of the scale ratio, six for the magnetic legs and three for volume. -/
theorem ScaleChoice.charge_power (hc : ScaleChoice ε m L) (hC : 1 ≤ C)
    (hy : ∀ r, 1 ≤ Y r) (hym : Monotone Y) (hreg : Charge.Regular Y ε C R)
    (hr : 1 ≤ r) (hrR : r ≤ R) :
    Y r ^ m ≤ Y R * volumeScale Y ε C R r ^ (m-1) * ((r : ℝ) / R)^9 := by
  have hm := hc.three
  have h₀ := zero_lt_one.trans_le (hy r)
  have h₁ := zero_lt_one.trans_le (hy R)
  have hv := (volumeScale_bounds hc.positive hC hy hreg hr hrR).1
  have hv₀ := zero_lt_one.trans_le hv
  have hR : 0 < (R : ℝ) := by exact_mod_cast hr.trans hrR
  have ha : 0 < (r : ℝ) / R := by positivity
  have hb : (r : ℝ) / R ≤ 1 := (div_le_one hR).mpr (by exact_mod_cast hrR)
  have hp : (((r : ℝ) / R) ^ (ε / 2)) ^ (m-1) ≤ ((r : ℝ) / R)^9 := by
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast _ 9, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge ha hb hc.spread
  have h := pow_le_pow_left₀ h₀.le (mass_le_volumeScale hreg hr hrR) (m-1)
  rw [mul_pow] at h
  calc
    Y r ^ m = Y r * Y r ^ (m-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ Y R * (volumeScale Y ε C R r ^ (m-1) * (((r : ℝ) / R) ^ (ε / 2)) ^ (m-1)) :=
      mul_le_mul (hym hrR) h (by positivity) h₁.le
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- The second line of (8), in the normalization of the recursion. -/
theorem ScaleChoice.absorb (hc : ScaleChoice ε m L) (hC : 1 ≤ C)
    (hy : ∀ r, 1 ≤ Y r) (hym : Monotone Y) (hreg : Charge.Regular Y ε C R)
    (hr : 1 ≤ r) (hrR : r ≤ R) :
    Y r ^ m * ((R : ℝ) / r)^6 ≤
      ((r : ℝ) / R)^3 * Y R * volumeScale Y ε C R r ^ (m-1) := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast hr.trans hrR
  have ha : 0 < (r : ℝ) := by exact_mod_cast hr
  refine (mul_le_mul_of_nonneg_right (hc.charge_power hC hy hym hreg hr hrR)
    (by positivity : 0 ≤ ((R : ℝ) / r)^6)).trans_eq ?_
  field_simp

/-- Complete numerical bound for m-tuples. The constant is independent
of both the outer radius and the position of the parent cube. -/
theorem ScaleChoice.bound (hc : ScaleChoice ε m L) (hC : 1 ≤ C)
    (hx : ∀ r, 1 ≤ X r) (hy : ∀ r, 1 ≤ Y r) (hxm : Monotone X) (hym : Monotone Y)
    (hreg : Charge.Regular Y ε C R) (hl : 1 ≤ l) (hrR : L*l ≤ R) :
    (((L*l : ℕ) : ℝ)^3)^m * (Y (radius l) / (box (radius l)).card)^m *
        ((X (radius l) / (box (radius l)).card) / (X R / (box R).card))^2 ≤
      scaleCost m L * (((L*l : ℕ) : ℝ) / R)^3 * Y R * volumeScale Y ε C R (L*l) ^ (m-1) := by
  have hL := hc.two
  have hr : 1 ≤ L*l := Nat.mul_pos (by omega) hl
  refine (tuple_volume_bound hx hy hxm hym hL hl hrR m).trans ?_
  refine (mul_le_mul_of_nonneg_left (hc.absorb hC hy hym hreg hr hrR) hc.cost_pos.le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first line of large-charge/encounter.md (8). The endpoint
exclusion radius supplies the volume denominator for each insertion.
Only the two magnetic factors retain an outer-to-inner volume ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open StatisticalMechanics.PhaseDiagram (Pressure.box_card)

variable {X Y : ℕ → ℝ} {m L R l : ℕ}

/-- Cost of comparing the volume of a parent cube with a box of radius
max(1, ⌊l/3⌋) at child side l. -/
def volumeFactor (L : ℕ) : ℝ := (5 * (L : ℝ))^3

/-- The volume losses for m marked sites and the two magnetic factors. -/
def scaleCost (m L : ℕ) : ℝ := volumeFactor L ^ m * (27 * volumeFactor L)^2

theorem radius_le_side (hl : 1 ≤ l) : radius l ≤ l := by
  unfold radius
  omega

private theorem card_pos (r : ℕ) : 0 < ((box r).card : ℝ) := by
  rw [Pressure.box_card]
  positivity

private theorem parent_volume (L l : ℕ) :
    ((L*l : ℕ) : ℝ)^3 ≤ volumeFactor L * (box (radius l)).card := by
  have hl : l ≤ 5 * (2 * radius l + 1) := by unfold radius; omega
  rw [volumeFactor, Pressure.box_card, Nat.cast_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show L*l ≤ 5*L * (2 * radius l + 1) by
    rw [mul_comm 5 L, mul_assoc]
    exact Nat.mul_le_mul_left L hl)

private theorem volume_ratio (hL : 2 ≤ L) (hl : 1 ≤ l) (hrR : L*l ≤ R) :
    ((box R).card : ℝ) / (box (radius l)).card ≤
      (27 * volumeFactor L) * ((R : ℝ) / ((L*l : ℕ) : ℝ))^3 := by
  have hr : 1 ≤ L*l := Nat.mul_pos (by omega) hl
  have hR := hr.trans hrR
  have hu : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    rw [Pressure.box_card]
    exact_mod_cast (show (2*R+1)^3 ≤ 27 * R^3 by
      rw [show 27 = 3^3 by rfl, ← mul_pow]
      exact Nat.pow_le_pow_left (by omega) 3)
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (card_pos _) (by positivity)]
  refine (mul_le_mul hu (parent_volume L l) (by positivity) (by positivity)).trans_eq ?_
  ring

private theorem magnetic_ratio (hx : ∀ r, 1 ≤ X r) (hxm : Monotone X)
    (hL : 2 ≤ L) (hl : 1 ≤ l) (hrR : L*l ≤ R) :
    (X (radius l) / (box (radius l)).card) / (X R / (box R).card) ≤
      (27 * volumeFactor L) * ((R : ℝ) / ((L*l : ℕ) : ℝ))^3 := by
  have hX := zero_lt_one.trans_le (hx R)
  have hd := card_pos (radius l)
  have hR := card_pos R
  have hdl := radius_le_side hl
  have hlr := Nat.le_mul_of_pos_left l (show 0 < L by omega)
  refine le_trans ?_ (volume_ratio hL hl hrR)
  rw [div_le_iff₀ (div_pos hX hR)]
  refine (div_le_div_of_nonneg_right (hxm (hdl.trans (hlr.trans hrR))) hd.le).trans_eq ?_
  field_simp

private theorem charge_ratio (hy : ∀ r, 1 ≤ Y r) (hym : Monotone Y)
    (hL : 2 ≤ L) (hl : 1 ≤ l) :
    ((L*l : ℕ) : ℝ)^3 * (Y (radius l) / (box (radius l)).card) ≤
      volumeFactor L * Y (L*l) := by
  have hd := card_pos (radius l)
  have hY := zero_lt_one.trans_le (hy (radius l))
  have hdl := (radius_le_side hl).trans (Nat.le_mul_of_pos_left l (show 0 < L by omega))
  rw [← mul_div_assoc, div_le_iff₀ hd]
  refine (mul_le_mul (parent_volume L l) (hym hdl) hY.le
    (by unfold volumeFactor; positivity)).trans_eq ?_
  ring

/-- Compare an upper bound on the number of eligible ordered tuples
times the cost of one tuple to the charge mass at the parent scale. -/
theorem tuple_volume_bound (hx : ∀ r, 1 ≤ X r) (hy : ∀ r, 1 ≤ Y r)
    (hxm : Monotone X) (hym : Monotone Y) (hL : 2 ≤ L) (hl : 1 ≤ l)
    (hrR : L*l ≤ R) (m : ℕ) :
    (((L*l : ℕ) : ℝ)^3)^m * (Y (radius l) / (box (radius l)).card)^m *
        ((X (radius l) / (box (radius l)).card) / (X R / (box R).card))^2 ≤
      scaleCost m L * (Y (L*l)^m * ((R : ℝ) / ((L*l : ℕ) : ℝ))^6) := by
  have hx₀ := zero_lt_one.trans_le (hx (radius l))
  have hx₁ := zero_lt_one.trans_le (hx R)
  have hy₀ := zero_lt_one.trans_le (hy (radius l))
  have hy₁ := zero_lt_one.trans_le (hy (L*l))
  have hu := magnetic_ratio hx hxm hL hl hrR
  have hv := charge_ratio hy hym hL hl
  rw [← mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hv m)
    (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg _)
    (by unfold volumeFactor; positivity)).trans_eq ?_
  rw [scaleCost, mul_pow, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Control

/-! Explicit placement of a finite inspection series. Both the
aspect ratio and the gap factor can be fixed before choosing the
width of the activity window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

def series (R G u : ℕ) : Inspection where
  t j := (G*R)^j * u
  L j := R * ((G*R)^j * u)

variable {R G u j k m : ℕ} {B K n : ℕ} {p : Wall.Pair} {e side : Bool}

theorem gap (hR : 1 ≤ R) (hG : 1 ≤ G) (u : ℕ) (j k : ℕ) (hj : j < k) :
    G * (series R G u).L j ≤ (series R G u).t k := by
  have h := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hG hR)
    (show j+1 ≤ k from hj)
  change G * (R * ((G*R)^j * u)) ≤ (G*R)^k * u
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right u h)
  rw [pow_succ']
  ring

theorem lower (hR : 1 ≤ R) (hG : 1 ≤ G) (u j : ℕ) : u ≤ (series R G u).t j :=
  Nat.le_mul_of_pos_left _ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hG hR))

def width (R G m : ℕ) := R * (G*R)^m

theorem upper (hR : 1 ≤ R) (hG : 1 ≤ G) (u : ℕ) (hj : j < m) :
    (series R G u).L j ≤ width R G m * u := by
  rw [width, Nat.mul_assoc]
  exact Nat.mul_le_mul_left R (Nat.mul_le_mul_right u
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hG hR) hj.le))

/-- The integer starting radii are rounded independently at the two rims. -/
def initial (B K n : ℕ) (e side : Bool) : ℕ := ⌈start B K n e side⌉₊

def rings (R G B K n : ℕ) (e side : Bool) := series R G (initial B K n e side)

theorem initial_low (hB : 1 ≤ B) (hn : 3 ≤ scale B K e * n / B) (side : Bool) :
    scale B K e * n / B ≤ start B K n e side ∧
    start B K n e side ≤ initial B K n e side := by
  refine ⟨?_, Nat.le_ceil _⟩
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hp := (le_div_iff₀ (zero_lt_one.trans_le hb)).mp hn
  cases side
  · change scale B K e * n / B ≤ scale B K e * n / B + 2
    linarith
  · change scale B K e * n / B ≤ 2 * (scale B K e * n)
    exact (div_le_self (by linarith only [hb,hp]) hb).trans (by linarith only [hb,hp])

theorem initial_high {w : ℕ} (hB : 8 < B) (hw : 4*w ≤ B)
    (hn : 3 ≤ scale B K e * n / B) (side : Bool) :
    (w : ℝ) * initial B K n e side ≤ stop B K n e side := by
  have hb' : (8 : ℝ) < B := by exact_mod_cast hB
  have hb : (1 : ℝ) ≤ B := by linarith only [hb']
  have hw' : 4 * (w : ℝ) ≤ B := by exact_mod_cast hw
  have hp := (le_div_iff₀ (zero_lt_one.trans_le hb)).mp hn
  have ht := (initial_low (by omega) hn side).1
  have h := Nat.ceil_lt_add_one (by linarith only [ht,hn] : 0 ≤ start B K n e side)
  cases side
  · change (initial B K n e false : ℝ) < scale B K e * n / B + 2 + 1 at h
    have hu : (initial B K n e false : ℝ) ≤ 2 * (scale B K e * n / B) := by
      linarith only [h,hn]
    change (w : ℝ) * initial B K n e false ≤ scale B K e * n / 2
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)).trans ?_
    have hd := mul_le_mul_of_nonneg_right hw'
      (by linarith only [hn] : 0 ≤ scale B K e * n / B)
    rw [mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hb))] at hd
    linarith only [hd]
  · change (initial B K n e true : ℝ) < 2 * (scale B K e * n) + 1 at h
    have hu : (initial B K n e true : ℝ) ≤ 3 * (scale B K e * n) := by
      linarith only [h,hp,hb']
    change (w : ℝ) * initial B K n e true ≤ B * scale B K e * n - 2
    refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)).trans ?_
    have ht' : 1 ≤ scale B K e * n := by linarith only [hp,hb']
    have hl := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg B)
    have hd := mul_le_mul_of_nonneg_right hw' (zero_le_one.trans ht')
    linarith only [hb',hl,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end

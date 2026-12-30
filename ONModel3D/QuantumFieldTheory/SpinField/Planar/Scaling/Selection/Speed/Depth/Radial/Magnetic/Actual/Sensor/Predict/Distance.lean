module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a shielding radius using only the displacement. Short
layers lie beyond its fine box. Long layers are already discounted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset Real
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain.Carrier.Feedback (sum_exp_norm)

def radius (m : ℕ) (u : Site) : ℕ := ⌊‖u‖ / (3 * (width m:ℝ))⌋₊

theorem beyond {r m : ℕ} {u : Site} (hn : 1 ≤ radius m u) (hr : r ≤ radius m u) :
    ((Tree.combine (radius m u) m+r:ℕ):ℝ) < ‖u‖ := by
  let n := radius m u
  have hw : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
  have he : (n:ℝ) * (3 * (width m:ℝ)) ≤ ‖u‖ :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₁ : n ≤ n * width m := Nat.le_mul_of_pos_right n (width_pos m)
  have h₂ : m < n * width m :=
    (show m < width m by unfold width; omega).trans_le (Nat.le_mul_of_pos_left _ hn)
  have hu : Tree.combine n m+r < n * (3 * width m) := by
    rw [mul_left_comm n 3]
    unfold Tree.combine
    change r ≤ n at hr
    omega
  exact (Nat.cast_lt.mpr hu).trans_le (by push_cast; exact he)

theorem radius_sum {d : ℝ} (hd : 0 < d) (m : ℕ) :
    Summable fun u : Site => exp (-(d * radius m u)) := by
  have hw : 0 < (width m : ℝ) := Nat.cast_pos.mpr (width_pos m)
  let a := d / (3 * (width m:ℝ))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨C,_,hC⟩ := sum_exp_norm ha
  have hs := summable_of_sum_le (fun _ => (Real.exp_pos _).le) hC
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun u => ?_) (hs.mul_left (exp d))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : ‖u‖ / (3 * (width m:ℝ)) < radius m u + 1 := Nat.lt_floor_add_one _
  have he : a * ‖u‖ = d * (‖u‖ / (3 * (width m:ℝ))) := by unfold a; ring
  rw [he]
  linarith only [mul_lt_mul_of_pos_left h hd]

def price (C ω d : ℝ) (N j m : ℕ) (u : Site) :=
  (C + 2 * exp (min ω d * (8*N+j+40:ℕ))) * exp (-(min ω d * radius m u))

variable {C ω d : ℝ} {N j m : ℕ} {u : Site}

theorem price_nonneg (hC : 0 ≤ C) : 0 ≤ price C ω d N j m u := by unfold price; positivity

theorem price_sum (hω : 0 < ω) (hd : 0 < d) (C : ℝ) (N j m : ℕ) :
    Summable (price C ω d N j m) :=
  (radius_sum (lt_min hω hd) m).mul_left _

theorem far (hC : 0 ≤ C) (hd : 0 < d) (N j r : ℕ) :
    C * exp (-(ω * radius m u)) ≤ price C ω d N j m u * exp (d*r) := by
  have h : min ω d * radius m u ≤ ω * radius m u :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_right (price_nonneg hC) (Real.one_le_exp (by positivity)))
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (Real.exp_le_exp.mpr (neg_le_neg h))
    (Real.exp_nonneg _) (by positivity)

theorem near (hC : 0 ≤ C) (hω : 0 < ω) (hd : 0 < d) {r : ℕ}
    (h : radius m u < 8*N+j+40 ∨ radius m u < r) :
    2 ≤ price C ω d N j m u * exp (d*r) := by
  have hm := lt_min hω hd
  have hb : (radius m u:ℝ) ≤ (8*N+j+40:ℕ)+(r:ℝ) := by
    exact_mod_cast (show radius m u ≤ (8*N+j+40)+r by omega)
  rw [price,add_mul,add_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact le_mul_of_one_le_right zero_le_two (Real.one_le_exp (by
    linarith only [mul_le_mul_of_nonneg_left hb hm.le,
      mul_le_mul_of_nonneg_right (min_le_right ω d) (Nat.cast_nonneg (α := ℝ) r)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end

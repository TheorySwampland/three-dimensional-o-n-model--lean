module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Frame

/-! Summing a separated tuple leaves just its two free
coordinates. Both the coincident and the distinct term are bounded
with the original row and one full volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep padUnit Record)
open Relative (duration)
open NearLeg (width)
open Threshold (free_at_chi)


variable {S : Arrival} {ρ A F C n : ℝ} {N k i : ℕ}

def feeConstant (m : ℕ) (R : ℝ) :=
  ((m:ℝ)+2) * 8 + (((m:ℝ)+2) * 512 + ((m:ℝ)+2)*((m:ℝ)+1)*512) * R

theorem feeConstant_pos (m : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < feeConstant m R := by
  unfold feeConstant
  positivity

private theorem fee_le (m : ℕ) {V H T W R Y Z : ℝ} (hV : 0 < V) (hn : 0 ≤ n)
    (hZ : n ≤ Z) (hY : 0 ≤ Y) (hR : 0 ≤ R) (hH : H ≤ Y)
    (hT : T ≤ R * V * Y) (hW : W ≤ R * V * Z * Y) :
    fee m V n H T W ≤ feeConstant m R * (n^m * Z) * Y := by
  have hn' : n^(m+1) ≤ n^m * Z := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hZ (pow_nonneg hn _)
  unfold fee
  calc
    _ ≤ ((m:ℝ)+2) * (n^m*Z) * (8*Y) +
        V⁻¹ * (((m:ℝ)+2) * (n^m*Z) * (512 * (R * V * Y)) +
          ((m:ℝ)+2)*((m:ℝ)+1)*n^m * (512 * (R * V * Z * Y))) := by
      have hZ' := hn.trans hZ
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (inv_pos.mpr hV).le)
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by norm_num))
          (by positivity)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn' (by positivity)) (by positivity))
      · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT (by norm_num))
          (by positivity)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn' (by positivity)) (by positivity))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)
    _ = _ := by
      unfold feeConstant
      field_simp

theorem Ready.fare_le (h : Ready S ρ A F N k) (hi : i ≤ k)
    (hC : 0 < C) (hn : 0 ≤ n) (hn' : n ≤ cells k) (m : ℕ) :
    fare S (window k) S.q (fun x => x + axisStep i) S.a m (padUnit model ρ i C) n ≤
      feeConstant m (F * A^2 / C) * (n^m * cells k) * S.row k := by
  let V := padUnit model ρ i C
  have hw := (NearLeg.width_pos free_at_chi ρ i).le
  have ha := h.record.one
  have hA := zero_lt_one.trans_le ha
  have hF := zero_lt_one.trans_le h.positive
  have hg := Threshold.axial_pos free_at_chi (2^i)
  have hv : 0 < V := Long.Cone.Calm.padUnit_pos free_at_chi ρ i hC
  have hl : F * A * width model ρ i ≤ F * A^2 / C * V := by
    unfold V padUnit
    rw [← mul_div_assoc, le_div_iff₀ hg]
    exact (mul_le_mul_of_nonneg_left (h.record.decay i) (by positivity :
      0 ≤ F * A * width model ρ i)).trans_eq (by field_simp)
  have hb := Record.width_lower free_at_chi ρ (show i + (k-i) = k by omega)
  have hm : F * width model ρ i ≤ F * A * width model ρ i :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF.le ha) hw
  refine fee_le m hv hn hn' (row_nonneg _ _) (by positivity) h.row_le ?_ ?_
  · exact (h.moment.diagonal i hi).trans
      (mul_le_mul_of_nonneg_right (hm.trans hl) (row_nonneg _ _))
  refine (h.moment.cross i hi).trans (mul_le_mul_of_nonneg_right ?_ (row_nonneg _ _))
  have hu : duration model ρ k ≤ A * (cells k * width model ρ i) := by
    have hs := h.duration_le_unit
    rw [unit_eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (cells_pos _).le) hA.le)
  refine (mul_le_mul_of_nonneg_left hu hF.le).trans ?_
  rw [show F * (A * (cells k * width model ρ i)) =
    F * A * width model ρ i * cells k by ring]
  exact mul_le_mul_of_nonneg_right hl (cells_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end

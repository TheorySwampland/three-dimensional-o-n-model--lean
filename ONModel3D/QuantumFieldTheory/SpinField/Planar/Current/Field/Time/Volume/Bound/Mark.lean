module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Rate

/-! A surviving auxiliary dipole lowers the cost of each mark.
The tuple charge depends on the gap to the displacement but not
on the absolute size of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (Record tupleCost)
open Threshold (free_at_chi axial)
open Qualification (amplitude)


variable {ρ A C e : ℝ}

theorem Rate.shifted_fee (hA : 1 ≤ A) (hr : ρ ≤ 3) (m : ℕ) (hC : 0 < C) (he : 0 < e) :
    ∃ J > (0:ℝ), ∀ i k s t : ℕ, i+t = k → s+2 ≤ t → Record model ρ A k →
      ∀ n : ℝ, 0 ≤ n →
      tupleFee model ρ m (2^(k-s)) i C e * (n^m * cells k) ≤
        J * (((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^24) *
          (amplitude model (2^k))^(m+2) * (n^m * cells k) := by
  let P := C * (4608*A)^(m+1) * (C*A^2 + 4608*A + A^2)
  have ha := zero_lt_one.trans_le hA
  have hP : 0 < P := by unfold P; positivity
  refine ⟨e * 4^(m+2) * P,by positivity,?_⟩
  intro i k s t hik hs hk n hn
  have hc := hk.cost_le (m := m) free_at_chi hr hC hik hs
  rw [hik] at hc
  have hb := Qualification.amplitude_pos free_at_chi (2^k)
  have hx : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hn _) (cells_pos k).le)
  calc
    _ = e * 4^(m+2) * (tupleCost model ρ (m+2) (2^(k-s)) i C / axial model (2^i)) := by
      unfold tupleFee
      ring
    _ ≤ e * 4^(m+2) * (P * ((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^6 *
        amplitude model (2^k)^(m+2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = e * 4^(m+2) * P * (((2:ℝ)^s)^(3*(m+2)) * ((2:ℝ)^t)^6) *
        amplitude model (2^k)^(m+2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (show 6 ≤ 24 by decide))
        (by positivity)) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end

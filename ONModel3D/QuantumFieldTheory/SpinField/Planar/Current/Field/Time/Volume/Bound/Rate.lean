module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Decay

/-! The quota and the clock threshold are powers of the ratio
of the frame radius to the auxiliary displacement. The separated
charge has exactly one amplitude per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Long.Cone.Calm (Tuned)
open Qualification (amplitude)
open Threshold (free_at_chi)


namespace Rate

def amount (k t : ℕ) (γ : ℝ) := cells k * ((2:ℝ)^t)^(-(γ/2))
def scale (k t : ℕ) (r : ℝ) := ((2:ℝ)^t)^(-r) * unit (2^k)

theorem amount_pos (k t : ℕ) (γ : ℝ) : 0 < amount k t γ :=
  mul_pos (cells_pos k) (by positivity)

theorem amount_le (k t : ℕ) {γ : ℝ} (hγ : 0 < γ) : amount k t γ ≤ cells k :=
  mul_le_of_le_one_right (cells_pos k).le (Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_pow₀ one_le_two) (neg_nonpos.mpr (by positivity)))

theorem scale_pos (k t : ℕ) (r : ℝ) : 0 < scale k t r :=
  mul_pos (by positivity) (unit_pos (one_le_pow₀ one_le_two))

variable {β γ α κ J : ℝ} {T m : ℕ}

theorem threshold (ht : Tuned β γ T m α κ) (k t : ℕ) :
    scale k t α ≤ scale k t κ :=
  mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (neg_le_neg ht.first))
    (unit_pos (one_le_pow₀ one_le_two)).le

theorem close (ht : Tuned β γ T m α κ) (t : ℕ) :
    ((2:ℝ)^(t/T))^(-β) ≤ (2:ℝ)^β * ((2:ℝ)^t)^(-κ) := by
  have h₁ : ((2:ℝ)^t)^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (one_le_pow₀ one_le_two) (neg_nonpos.mpr ht.alpha.le)
  have h₂ : 1 ≤ ((((2:ℝ)^t)^(-α))^(m+1))⁻¹ :=
    one_le_inv₀ (by positivity) |>.mpr (pow_le_one₀ (by positivity) h₁)
  exact (le_mul_of_one_le_left (by positivity) h₂).trans (ht.close t)

private theorem remove {Z b δ R x w y : ℝ}
    (hZ : 0 < Z) (hb : 0 < b) (hδ : 0 < δ) (hJ : 0 ≤ J)
    (hh : (δ^(m+1))⁻¹ * (R*x^m) ≤ y)
    (hw : w ≤ J * R * b^(m+2) * ((Z*x)^m * Z)) :
    ((δ*(Z*b))^(m+1))⁻¹ * (Z*w) ≤ J * (y * (Z*b)) := by
  rw [inv_mul_le_iff₀ (by positivity)] at hh ⊢
  calc
    _ ≤ Z * (J * R * b^(m+2) * ((Z*x)^m * Z)) := mul_le_mul_of_nonneg_left hw hZ.le
    _ = J * (Z*b)^(m+2) * (R*x^m) := by ring
    _ ≤ J * (Z*b)^(m+2) * (δ^(m+1)*y) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem far (ht : Tuned β γ T m α κ) {k t : ℕ} {w : ℝ} (hJ : 0 ≤ J)
    (hw : w ≤ J * (((2:ℝ)^(t/T))^(3*(m+2)) * ((2:ℝ)^t)^24) *
      (amplitude model (2^k))^(m+2) * ((amount k t γ)^m * cells k)) :
    ((scale k t α)^(m+1))⁻¹ * (cells k * w) ≤ J * scale k t κ := by
  unfold scale
  rw [unit_eq]
  refine remove (cells_pos k) (Qualification.amplitude_pos free_at_chi _)
    (by positivity) hJ ?_ hw
  rw [show (((2:ℝ)^t)^(-(γ/2)))^m = ((2:ℝ)^t)^(-(γ/2*m)) by
    rw [← Real.rpow_mul_natCast (by positivity),neg_mul]]
  exact ht.apart t

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end

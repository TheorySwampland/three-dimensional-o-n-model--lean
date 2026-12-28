module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Density

/-!
# Centering on a side and on the joined graph

Subtracting the side mean suffices for the Fourier deficit. The other
reading is centered in the joined graph so the final expression equals
the covariance in that law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory hiding average
open StatisticalMechanics.LayerBridge.Twist (average)

variable {V : Type} [Fintype V] {W F G : Reading V} {S : Finset V} {K : ℝ}

def center (W F : Reading V) : Reading V := fun z => F z - average W F

def covariance (W F G : Reading V) : ℝ := average W (F * G) - average W F * average W G

theorem continuous_center (W : Reading V) (h : Continuous F) : Continuous (center W F) :=
  h.sub continuous_const

theorem Supported.center (h : Supported S F) (W : Reading V) : Supported S (Pressure.center W F) :=
  fun z w he => congrArg (· - average W F) (h z w he)

theorem EvenReading.center (h : EvenReading F) (W : Reading V) : EvenReading (Pressure.center W F) :=
  fun z => congrArg (· - average W F) (h z)

theorem Ferro.center_integral (h : Ferro W) (hF : Continuous F) :
    (∫ z, center W F z * W z ∂XY.product V) = 0 := by
  have hi : Integrable (fun z => F z * W z) (XY.product V) :=
    (hF.mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Integrable W (XY.product V) :=
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [center, sub_mul]
  rw [integral_sub hi (hw.const_mul _), integral_const_mul, average,
    div_mul_cancel₀ _ (Twist.total_pos h.continuous h.pos).ne', sub_self]

theorem Ferro.average_abs_le (h : Ferro W) (hF : Continuous F) (hb : ∀ z, |F z| ≤ K) :
    |average W F| ≤ K := by
  rw [average, abs_div, abs_of_pos (Twist.total_pos h.continuous h.pos),
    div_le_iff₀ (Twist.total_pos h.continuous h.pos), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hF.mul h.continuous).abs.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((h.continuous.const_mul K).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_)
  intro z
  change |F z * W z| ≤ K * W z
  rw [abs_mul, abs_of_pos (h.pos z)]
  exact mul_le_mul_of_nonneg_right (hb _) (h.pos _).le

theorem Ferro.center_abs_le (h : Ferro W) (hF : Continuous F) (hb : ∀ z, |F z| ≤ K)
    (z : Angles V) : |center W F z| ≤ 2 * K := by
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb _) (h.average_abs_le hF hb))

theorem Ferro.average_center_mul (h : Ferro W) (A : Reading V) (hF : Continuous F)
    (hG : Continuous G) :
    average W (center A F * G) = average W (F * G) - average A F * average W G := by
  have hi : Integrable (fun z => (F z * G z) * W z) (XY.product V) :=
    ((hF.mul hG).mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg : Integrable (fun z => G z * W z) (XY.product V) :=
    (hG.mul h.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [average, center, Pi.mul_apply, sub_mul, mul_assoc (_ / _)]
  rw [integral_sub hi (hg.const_mul _), integral_const_mul, sub_div, mul_div_assoc]

theorem Ferro.covariance_eq (h : Ferro W) (A : Reading V) (hF : Continuous F) (hG : Continuous G) :
    covariance W F G = average W (center A F * center W G) := by
  have hz : average W (center W G) = 0 := by rw [average, h.center_integral hG, zero_div]
  rw [h.average_center_mul A hF (continuous_center _ hG), hz, mul_zero, sub_zero,
    mul_comm F, h.average_center_mul W hG hF, mul_comm G F, mul_comm (average W G), covariance]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end

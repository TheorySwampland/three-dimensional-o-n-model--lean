module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Row

/-! A derivative tilt is confined to a shell of thickness proportional
to the amplitude. This radial factor cancels one of the three inverse
powers in the change of variables along a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open Wave MeasureTheory Set Metric
open Angle (Direction sector area)
open scoped ENNReal

variable {A : Form} {θ : ℝ} {D : Table} {S : Set Direction}

def thin (θ : ℝ) (S : Set Direction) := sector 0 (1-12*θ) (1+13*θ) S

theorem tilt_mem (hA : 0 < ‖A‖) (hθ : 0 < θ) (ht : 12*θ ≤ 1/2)
    (hD : D ∈ closedBall (0:Table) 2) (hS : direction (tilt A θ D) ∈ S) :
    imageVector A θ D ∈ thin θ S := by
  have he := tilt_error hD A hθ.le
  have hl := norm_sub_norm_le A (tilt A θ D)
  rw [norm_sub_rev] at hl
  have hu := norm_sub_norm_le (tilt A θ D) A
  have hp : 0 < ‖tilt A θ D‖ := by
    linarith only [hl,he,hA,mul_le_mul_of_nonneg_right ht hA.le]
  refine ⟨_,hS,‖tilt A θ D‖ / ‖A‖,⟨?_,?_⟩,?_⟩
  · rw [le_div_iff₀ hA]
    linarith only [hl,he]
  · rw [div_lt_iff₀ hA]
    linarith only [hu,he,mul_pos hθ hA]
  · rw [sub_zero,direction_eq hp,smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ hp.ne',one_div]
    rfl

theorem thin_volume (hθ : 0 < θ) (ht : 12*θ ≤ 1/2) (hS : MeasurableSet S) :
    volume (thin θ S) ≤ ENNReal.ofReal (100*θ) * area S := by
  have ha : 0 < 1 - 12*θ := by linarith
  have hb : 1-12*θ ≤ 1+13*θ := by linarith
  have h₂ : 1+13*θ ≤ 2 := by linarith
  have h₃ : (1+13*θ)^2 + (1-12*θ)*(1+13*θ) + (1-12*θ)^2 ≤ (2:ℝ)^2 + 2*2 + 2^2 := by
    gcongr <;> linarith
  have h₄ : ((1+13*θ)^3 - (1-12*θ)^3)/3 ≤ 100*θ := by
    linarith only [mul_le_mul_of_nonneg_left h₃ hθ.le]
  have hv : volume.real (thin θ S) ≤ area.real S * (100*θ) :=
    (Angle.volume_sector 0 ha hb hS).le.trans (mul_le_mul_of_nonneg_left h₄ measureReal_nonneg)
  unfold thin
  rw [← ofReal_measureReal (Angle.sector_finite ha (z := 0) (b := 1+13*θ) (S := S)),
    mul_comm _ (area S),← ofReal_measureReal (measure_ne_top area S),← ENNReal.ofReal_mul measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hv

theorem affine_volume (z : Space) {a : ℝ} (ha : θ/3 ≤ |a|)
    (hθ : 0 < θ) (ht : 12*θ ≤ 1/2) (hS : MeasurableSet S) :
    volume ((fun v => z + a • v) ⁻¹' thin θ S) ≤ ENNReal.ofReal (2700/θ^2) * area S := by
  have hp := (by positivity : 0 < θ/3).trans_le ha
  change volume ((fun v => a • v) ⁻¹' ((fun x => z+x) ⁻¹' thin θ S)) ≤ _
  rw [Measure.addHaar_preimage_smul _ (abs_pos.mp hp),measure_preimage_add,
    abs_inv,abs_pow,finrank_euclideanSpace,Fintype.card_fin]
  refine (mul_le_mul_right (thin_volume hθ ht hS) _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity : 0 ≤ θ/3) ha 3)) (by positivity)) ?_
  exact le_of_eq (by field_simp; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end

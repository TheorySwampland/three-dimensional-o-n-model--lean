module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Mark

/-! The crude bound at an arrival state. In units of `s^3 b_s` the relative
time on a chosen set is at most its relative volume divided by `b_s`. This
settles all versions without prefix clocks when the volume is small on the
scale of the amplitude, with no condition on the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter Bridge
open Long.Cone.State Long.Cone.Flow
open Height.Wave (Space)
open scoped ENNReal Topology

variable {S : Arrival} {ν : ProbabilityMeasure (SpinConfiguration 2)} {v M : ℕ}

private theorem clocks_nil (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) :
    prefixClocks S ν v [] = fun _ => 1 := by
  funext r
  simp [prefixClocks,clocks]

private theorem rescale (v : ℕ) (V D : ℝ≥0∞) :
    ENNReal.ofReal (unit ν v)⁻¹ * V / D =
      ENNReal.ofReal (Qualification.amplitude ν (2^v))⁻¹ *
        (V / (D * ENNReal.ofReal (((2:ℝ)^v)^3))) := by
  have hs : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have ha : 0 ≤ (Qualification.amplitude ν (2^v))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [unit,mul_inv,ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),ENNReal.ofReal_inv_of_pos hs,
    div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top)
      (.inr (ENNReal.ofReal_pos.mpr hs).ne')]
  ring

theorem time_le (h : S.Ready M v) (w : Space → ℝ) (A : Choice S v) :
    time S ν v w [] A ≤
      ENNReal.ofReal (Qualification.amplitude ν (2^v))⁻¹ * size S ν v w A := by
  rw [time,size,clocks_nil,← rescale]
  exact ENNReal.div_le_div_right (marked_volume _ h.intact.nonneg h.intact.upper A.measurable) _

theorem localTime_le (h : S.Ready M v) (f w : Space → ℝ) (A : Choice S v) :
    localTime S ν v f w [] A ≤
      ENNReal.ofReal (Qualification.amplitude ν (2^v))⁻¹ * localSize S ν v f w A := by
  rw [localTime,localSize,clocks_nil,← rescale]
  exact ENNReal.div_le_div_right (marked_volume _ h.intact.nonneg h.intact.upper A.measurable) _

theorem reverseTime_le (h : S.Ready M v) (f w : Space → ℝ) (A : Choice S v) :
    reverseTime S ν v f w [] A ≤
      ENNReal.ofReal (Qualification.amplitude ν (2^v))⁻¹ * reverseSize S ν v f w A := by
  rw [reverseTime,reverseSize,clocks_nil,← rescale]
  exact ENNReal.div_le_div_right (marked_volume _ h.intact.nonneg h.intact.upper A.measurable) _

theorem crude_limit {𝒰 : Filter ℕ} {S : ℕ → Arrival} {v : ℕ → ℕ}
    (hS : ∀ i, (S i).Ready M (v i)) (w : Space → ℝ) (A : (i : ℕ) → Choice (S i) (v i))
    (h : Tendsto (fun i => ENNReal.ofReal (Qualification.amplitude ν (2^(v i)))⁻¹ *
      size (S i) ν (v i) w (A i)) 𝒰 (𝓝 0)) :
    Tendsto (fun i => time (S i) ν (v i) w [] (A i)) 𝒰 (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun i => time_le (hS i) w (A i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end

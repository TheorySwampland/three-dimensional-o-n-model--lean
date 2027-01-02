module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the truncation after the fixed exterior tests. An arbitrary high
moment absorbs the polynomial cost of the one moving smooth insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter
open Meet.Marker (Second)
open Meet.Calibration (second_of_norm square_eq pairing enlarge)
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h q u : Ω → ℝ}
    {a b c C T : ℝ} {k : ℕ}

variable {σ : ℝ}

def rate (σ : ℝ) (n : ℕ) := (zoom n).val ^ (σ/2)

theorem rate_pos (σ : ℝ) (n : ℕ) : 0 < rate σ n :=
  Real.rpow_pos_of_pos (zoom_pos _) _

theorem rate_zero (hσ : 0 < σ) : Tendsto (rate σ) atTop (𝓝 0) := by
  have h := zoom_zero.rpow_const (p := σ/2) (.inr (half_pos hσ).le)
  rw [Real.zero_rpow (half_pos hσ).ne'] at h
  exact h

theorem rate_power (hk : 1 ≤ (σ/2)*(k:ℝ)) (n : ℕ) :
    rate σ n ^ k ≤ (zoom n).val := by
  unfold rate
  rw [← Real.rpow_mul_natCast (zoom_pos n).le]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (zoom_pos n) (zoom_small n) hk

theorem rate_sq (σ : ℝ) (n : ℕ) : rate σ n ^ 2 = (zoom n).val^σ := by
  rw [rate,← Real.rpow_mul_natCast (zoom_pos n).le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num)]

theorem price_small (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hk : 1 ≤ (σ/2)*(k:ℝ)) (n : ℕ) (e : ℝ) :
    let T := (rate σ n)⁻¹
    ((T^(k+1))⁻¹*a)*C + (e*(zoom n).val^σ)*(T*b) +
        ((T^(k+1))⁻¹*((n+1:ℝ)*c))*b ≤
      rate σ n * (a*C + e*b + c*b) := by
  intro T
  have hT : (T^(k+1))⁻¹ = rate σ n ^ (k+1) := by unfold T; rw [inv_pow,inv_inv]
  have hp := rate_pos σ n
  have hv := mul_le_mul_of_nonneg_right (rate_power hk n) hp.le
  have h₁ := hv.trans (mul_le_of_le_one_left hp.le (zoom_small n))
  have h₂ : (rate σ n ^ k * rate σ n)*(n+1:ℝ) ≤ rate σ n := by
    refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (n+1:ℝ))).trans_eq ?_
    rw [mul_right_comm]
    change ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1) * rate σ n = _
    rw [inv_mul_cancel₀ (by positivity),one_mul]
  rw [hT,pow_succ,← rate_sq]
  have he : (e * rate σ n ^ 2)*(T*b) = rate σ n*(e*b) := by
    unfold T
    field_simp
  rw [he,mul_add,mul_add]
  refine add_le_add (add_le_add ?_ le_rfl) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ ha) hC
  rw [← mul_assoc,← mul_assoc (rate σ n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hc) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end

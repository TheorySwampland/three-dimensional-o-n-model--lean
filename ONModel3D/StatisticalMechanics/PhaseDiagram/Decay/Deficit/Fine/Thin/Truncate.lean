module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Cut

/-! Test the clipped prediction against a clipped dual density, keeping both tails on the target scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F Z : Ω → ℝ} {B δ : ℝ} {q : ℕ}

def cap (δ : ℝ) (q : ℕ) := ((δ^2)⁻¹)^(q-1)

theorem truncate (hz : Dual μ q Z) (hf : Tame F) (hd : 0 < δ) (hb : 0 < B)
    (hm : ∫ ω, |F ω|^(2*q) ∂μ ≤ B^(2*q)) :
    |(∫ ω, Z ω * F ω ∂μ) - ∫ ω, clip (cap δ q) Z ω * clip (B/δ) F ω ∂μ| ≤ 2*δ*B := by
  let Y := clip (B/δ) F
  let X := clip (cap δ q) Z
  have hy : Tame Y := hf.clip _
  have hx : Tame X := hz.tame.clip _
  have h₁ : |(∫ ω, Z ω * F ω ∂μ) - ∫ ω, Z ω * Y ω ∂μ| ≤ δ*B := by
    rw [← integral_sub (hz.tame.mul hf).integrable (hz.tame.mul hy).integrable]
    simp only [← mul_sub]
    exact pair_le hz (hf.sub hy) (by positivity) (tail_le hf hd hb hm)
  have h₂ : |(∫ ω, Z ω * Y ω ∂μ) - ∫ ω, X ω * Y ω ∂μ| ≤ δ*B := by
    rw [← integral_sub (hz.tame.mul hy).integrable (hx.mul hy).integrable]
    simp only [← sub_mul]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono ((hz.tame.sub hx).mul hy).abs.integrable
      ((hz.tame.sub hx).abs.integrable.mul_const (B/δ)) fun ω => ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_clip_le_cut (by positivity) F ω) (abs_nonneg _)
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (hz.tail (pow_pos hd 2)) (by positivity)).trans_eq
      (by field_simp)
  refine (abs_sub_le _ (∫ ω, Z ω * Y ω ∂μ) _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

theorem cap_eq (hd : 0 < δ) (hq : 2 ≤ q) (B : ℝ) :
    δ^(2*q) * (B/δ * cap δ q) = δ*B := by
  unfold cap
  rw [pow_mul,show q = q-1+1 by omega,Nat.add_sub_cancel,pow_succ,inv_pow]
  field_simp

theorem gain_eq {s w t : ℕ} (hs : 0 < s) (hw : 0 < w) (hq : 2 ≤ q) (B m : ℝ) :
    let δ := ((s:ℝ)/w)^t
    m * (Source.gain*s/w)^(t*(2*q)) * (B/δ * (cap δ q * 1)) =
      m * Source.gain^(t*(2*q)) * (δ*B) := by
  intro δ
  rw [mul_div_assoc,mul_pow,pow_mul ((s:ℝ)/w),mul_one,← mul_assoc m,mul_assoc,
    cap_eq (by positivity) hq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Rescale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact field derivative is bounded by the vacuum-subtracted
real estimate. All constants are independent of the innermost
aperture and of the direction along the admissible segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

variable {F : Frame} {B : ℝ} {S : Schedule F.ν B} {a l q x b u v κ K V D : ℝ}
    {z : Site} {f g ω : Point 2 → ℝ}

theorem Line.accurate (h : Line F S a l q x b u v z f g ω)
    (hk : κ ≤ S.σ/2) (hv : |V| ≤ D*b^(-(6:ℝ)))
    (hc : S.ceiling D ≤ K) (he : S.error ≤ K)
    (ht : ∀ t : ℝ, |t| ≤ 1/2 → |response F a u v z f g ω t - V| * S.M^2 ≤ K*b^(-5+κ)) :
    Accurate κ l b K (weighted F a u v z f g ω V) (adjusted F a u v z f g ω V) := by
  have hb := h.range.1.1
  have hl := h.ready.positive
  refine ⟨(h.weighted_series hv).mono (mul_le_mul_of_nonneg_right hc (by positivity)),
    fun r hr => ?_,fun r hr t h₁ => ?_,fun t h₁ => ?_⟩
  · have hp := hl.trans_le hr.1
    exact (h.adjusted_series hr hv).mono (mul_le_mul_of_nonneg_right hc (by positivity))
  · have hp := hl.trans_le hr.1
    exact (h.error hr h₁ hk V).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity))
  have hm := h.segment.mass _ (half_mem h₁)
  have hf := h.segment.positive _ (half_mem h₁)
  have hp := zero_le_one.trans (Frame.mass_one h.segment.free h.segment.smooth
    hf.toCompactSource hf.nonneg)
  rw [weighted,abs_mul,abs_of_nonneg (sq_nonneg (F.mass (affine f g (t/2))))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hm 2) (abs_nonneg _)).trans (ht t h₁)

theorem Taylor.congr {Y Z : ℝ → ℝ} (h : Taylor K Y)
    (he : ∀ t : ℝ, |t| ≤ 1/2 → Y t = Z t) : Taylor K Z := by
  have hh : Y =ᶠ[𝓝 0] Z := by
    filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2)] with t ht
    exact he _ (by simpa [Metric.mem_ball,Real.dist_eq] using (Metric.mem_ball.mp ht).le)
  refine ⟨h.1.congr_of_eventuallyEq hh.symm,hh.deriv_eq ▸ h.2.1,fun t ht => ?_⟩
  rw [← he t ht,← hh.eq_of_nhds,← hh.deriv_eq]
  exact h.2.2 _ ht

theorem transfer (hκ : 0 < κ) :
    ∃ C ≥ (1:ℝ), ∀ {F : Frame} {B : ℝ} {S : Schedule F.ν B} {a l q x b u v K V D : ℝ}
      {z : Site} {f g ω : Point 2 → ℝ},
      Line F S a l q x b u v z f g ω → κ ≤ S.σ/2 → l ≤ b^(power κ) →
      |V| ≤ D*b^(-(6:ℝ)) → 1 ≤ K → S.ceiling D ≤ K → S.error ≤ K →
      (∀ t : ℝ, |t| ≤ 1/2 → |response F a u v z f g ω t - V| * S.M^2 ≤ K*b^(-5+κ)) →
      Taylor (price (C*K) (2*(S.M+S.M)) * b^(-5+κ/2))
        (fun t => response F a u v z f g ω t - V) := by
  obtain ⟨C,hC,hc⟩ := rescale hκ
  refine ⟨C,hC,?_⟩
  intro F B S a l q x b u v K V D z f g ω h hk hl hv hK h₁ h₂ ht
  have ha := h.accurate hk hv h₁ h₂ ht
  have hh := hc h.ready.positive hl h.range.1 hK ha
  have hm := (h.segment.mass_series S.P.wall).narrow.taylor
  have hu (t : ℝ) (ht : |t| ≤ 1/2) : 1 ≤ F.mass (affine f g (t/2)) := by
    have hj := h.segment.positive _ (half_mem ht)
    exact Frame.mass_one h.segment.free h.segment.smooth hj.toCompactSource hj.nonneg
  have h₃ : |weighted F a u v z f g ω V 0| ≤ C*K*b^(-5+κ/2) := by
    refine (ha.size 0 (by norm_num)).trans (mul_le_mul
      (le_mul_of_one_le_left (zero_le_one.trans hK) hC)
      (rpow_le_rpow_of_exponent_ge h.range.1.1 h.range.1.2 (by linarith only [hκ]))
      (rpow_pos_of_pos h.range.1.1 _).le (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hC hK)))
  have h₄ := hh.div hm hu h₃
  rw [show price (C*K*b^(-5+κ/2)) (2*(S.M+S.M)) =
    price (C*K) (2*(S.M+S.M))*b^(-5+κ/2) by unfold price; ring] at h₄
  exact h₄.congr fun t ht => mul_div_cancel_right₀ _ (pow_ne_zero _
    (zero_lt_one.trans_le (hu _ ht)).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end

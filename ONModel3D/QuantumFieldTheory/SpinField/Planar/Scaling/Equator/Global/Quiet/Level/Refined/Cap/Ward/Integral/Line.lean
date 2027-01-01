module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The integral of a tangential slice derivative is zero when its
primitive is continuous up to the two endpoints and vanishes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral

open MeasureTheory Metric Real Set
open scoped Topology

variable {D : ℝ} {F G : ℂ → ℝ}

theorem line (hD : 0 < D) (z : ℝ → ℂ) (hz : Continuous z) (y : ℝ)
    (hn : ∀ t, ‖z t‖^2 = t^2 + y^2)
    (hF : ContinuousOn F (closedBall 0 D)) (hG : ContinuousOn G (closedBall 0 D))
    (h₀ : ∀ w : ℂ, ‖w‖ = D → F w = 0)
    (hd : ∀ t, z t ∈ ball 0 D → HasDerivAt (F ∘ z) (G (z t)) t) :
    (∫ t, (ball 0 D).indicator G (z t)) = 0 := by
  have hm (t : ℝ) : z t ∈ ball 0 D ↔ t^2 < D^2-y^2 := by
    rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hD.le,hn,lt_sub_iff_add_lt]
  by_cases hy : 0 < D^2-y^2
  · let a := sqrt (D^2-y^2)
    have ha : 0 < a := sqrt_pos.mpr hy
    have ha' : a^2 = D^2-y^2 := sq_sqrt hy.le
    have hb : -a ≤ a := neg_le_self ha.le
    have hs (t : ℝ) : z t ∈ ball 0 D ↔ t ∈ Ioo (-a) a := by
      rw [hm,← ha',mem_Ioo,← abs_lt,sq_lt_sq,abs_of_pos ha]
    have hI : MapsTo z (Icc (-a) a) (closedBall 0 D) := by
      intro t ht
      rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) hD.le,hn]
      have he : t^2 ≤ a^2 := by
        rw [sq_le_sq,abs_of_pos ha]
        exact abs_le.mpr ht
      linarith only [he,ha']
    have he (t : ℝ) (ht : t^2 = a^2) : F (z t) = 0 := by
      apply h₀
      rw [← sq_eq_sq₀ (norm_nonneg _) hD.le,hn,ht,ha',sub_add_cancel]
    have hi : IntervalIntegrable (G ∘ z) volume (-a) a := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb]
      exact hG.comp hz.continuousOn hI
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := G ∘ z) hb
      (hF.comp hz.continuousOn hI) (fun t ht => hd t ((hs t).mpr ht)) hi
    have hi' : (fun t => (ball 0 D).indicator G (z t)) =
        (Ioo (-a) a).indicator (G ∘ z) := by
      funext t
      by_cases ht : t ∈ Ioo (-a) a
      · rw [indicator_of_mem ((hs t).mpr ht),indicator_of_mem ht,Function.comp_apply]
      rw [indicator_of_notMem (mt (hs t).mp ht),indicator_of_notMem ht]
    rw [hi',integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hb,hh,Function.comp_apply,Function.comp_apply,
      he a rfl,he (-a) (neg_sq _),sub_zero]
  have hv (t : ℝ) : z t ∉ ball 0 D := mt (hm t).mp
    (not_lt.mpr ((le_of_not_gt hy).trans (sq_nonneg _)))
  simp only [indicator_of_notMem (hv _),integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Integral
end

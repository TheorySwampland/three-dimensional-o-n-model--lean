module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Focus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The potential of the terminal window seen through a small window is uniformly bounded, the small window has a small mass, and the kernel has small integrals over small balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Metric
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

variable {G h φ Ψ : Space → ℝ} {ρ₀ ρ δ e C₀ : ℝ}

/-- The potential of a terminal window seen through the small window is uniformly bounded. -/
theorem Focus.cap_product (hΨ : Focus G C₀ Ψ δ) (hG : Regular G) (hh : Window h ρ₀) {H : ℝ}
    (hH : ∀ x, h x ≤ H) (p x : Space) : pot G (fun b => h b * Ψ (p-b)) x ≤ H * C₀ := by
  have hw := hΨ.window
  have hH₀ : 0 ≤ H := (hh.nonneg 0).trans (hH 0)
  have hc : Continuous fun b => Ψ (p-b) := hw.continuous.comp (continuous_const.sub continuous_id)
  have hs : HasCompactSupport fun b => Ψ (p-b) :=
    (Window.compact hw).comp_homeomorph (Homeomorph.subLeft p)
  have he : (∫ b, G (x-b) * Ψ (p-b)) = pot G Ψ (p-x) := by
    rw [pot,← integral_sub_left_eq_self (fun z => G (p-x-z) * Ψ z) volume p]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only
    rw [show p-x-(p-b) = -(x-b) by abel,hG.even]
  calc pot G (fun b => h b * Ψ (p-b)) x ≤ ∫ b, H * (G (x-b) * Ψ (p-b)) := by
        refine integral_mono (hG.shift (hh.continuous.mul hc) (Window.compact hh).mul_right x)
          ((hG.shift hc hs x).const_mul H) fun b => ?_
        have := mul_le_mul_of_nonneg_right (hH b) (mul_nonneg (hG.nonneg (x-b)) (hw.nonneg (p-b)))
        simp only
        linarith only [this]
    _ ≤ H * C₀ := by
      rw [integral_const_mul,he]
      exact mul_le_mul_of_nonneg_left (hΨ.cap _) hH₀

/-- A window with total potential one has small mass on small scales. -/
theorem Regular.mass_small (hG : Regular G) (he : 0 < e) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ Ψ, δ ≤ δ₀ → Focus G C₀ Ψ δ → (∫ z, Ψ z) ≤ e := by
  obtain ⟨δ₀,hδ₀,hb⟩ := hG.blow (1/e)
  refine ⟨δ₀,hδ₀,fun δ Ψ hδ hΨ => ?_⟩
  have hi : Integrable fun z => G z * Ψ z := by
    by_contra hn
    have := hΨ.unit
    rw [integral_undef hn] at this
    exact zero_ne_one this
  have hm : (∫ z, 1/e * Ψ z) ≤ ∫ z, G z * Ψ z := by
    refine integral_mono_ae ((Window.integrable hΨ.window).const_mul _) hi ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0:Space))] with z hz
    by_cases hz' : δ < ‖z‖
    · simp only [hΨ.window.outside z hz',mul_zero,le_refl]
    · exact mul_le_mul_of_nonneg_right (hb z hz ((not_lt.mp hz').trans hδ)) (hΨ.window.nonneg z)
  rw [integral_const_mul,hΨ.unit,one_div,inv_mul_le_iff₀ he,mul_one] at hm
  exact hm

/-- The integral of the kernel over a shifted small ball is uniformly small. -/
theorem Regular.small_ball (hG : Regular G) (R : ℝ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ p x : Space, ‖x‖ ≤ R →
      ∫⁻ y in ball p r ∩ closedBall 0 R, ENNReal.ofReal (G (x-y)) ≤ ε := by
  have hm : Measurable fun z => ENNReal.ofReal (G z) := hG.measurable.ennreal_ofReal
  have hi : ∫⁻ z in closedBall (0:Space) (2*R), ENNReal.ofReal (G z) ≠ ⊤ :=
    (hG.integrable (2*R)).lintegral_lt_top.ne
  obtain ⟨η,hη,hs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hi hε
  have hv : volume (ball (0:Space) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hc : Filter.Tendsto (fun r : ℝ => ENNReal.ofReal (r^(Module.finrank ℝ Space)) *
      volume (ball (0:Space) 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h₁ : Filter.Tendsto (fun r : ℝ => ENNReal.ofReal (r^(Module.finrank ℝ Space))) (nhds 0)
        (nhds 0) := by
      have := ENNReal.tendsto_ofReal ((continuous_pow (M := ℝ) (Module.finrank ℝ Space)).tendsto 0)
      have hf : Module.finrank ℝ Space ≠ 0 := by simp
      rwa [zero_pow hf,ENNReal.ofReal_zero] at this
    have h₂ := ENNReal.Tendsto.mul_const (b := volume (ball (0:Space) 1)) h₁ (.inr hv)
    rw [zero_mul] at h₂
    exact h₂.mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₀⟩ := ((hc.eventually (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
  refine ⟨r,hr₀,fun p x hx => ?_⟩
  have hA : MeasurableSet (ball p r ∩ closedBall (0:Space) R) :=
    measurableSet_ball.inter measurableSet_closedBall
  set A := ball p r ∩ closedBall (0:Space) R
  set B := ball (x-p) r ∩ closedBall (0:Space) (2*R)
  have hle : ∫⁻ y in A, ENNReal.ofReal (G (x-y)) ≤ ∫⁻ z in B, ENNReal.ofReal (G z) := by
    rw [← lintegral_indicator hA,← lintegral_indicator (measurableSet_ball.inter
      measurableSet_closedBall),← lintegral_sub_left_eq_self
        (fun z => B.indicator (fun z => ENNReal.ofReal (G z)) z) x]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ A
    · have hz : x - y ∈ B := by
        refine ⟨?_,?_⟩
        · rw [mem_ball,dist_eq_norm,sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm]
          exact hy.1
        · have h₁ := hy.2
          rw [mem_closedBall,dist_zero_right] at h₁ ⊢
          linarith only [norm_sub_le x y,h₁,hx]
      rw [Set.indicator_of_mem hy,Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  refine hle.trans ?_
  have hb := hs (ball (x-p) r) ((Measure.restrict_apply_le _ _).trans_lt (by
    rw [Measure.addHaar_ball_of_pos volume _ hr₀]
    exact hr))
  rw [Measure.restrict_restrict measurableSet_ball] at hb
  exact hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

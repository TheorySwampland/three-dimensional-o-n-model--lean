module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Smear

/-! Replace the potential of a small cell by the kernel itself, at a fixed distance from the origin. The replacement passes through every further mark, and the limiting constants are the chains at the centre by symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State State.Arrival
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {ζ f g : Space → ℝ} {C δ ρ τ w : ℝ} {y : Space}

theorem Core.cell_kernel (h : Core U) (hζ : Window ζ 1) (hρ : 0 < ρ) (hh : ∀ x, ‖x‖ ≤ ρ → ζ x = 0)
    (hδ : 0 < δ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, ζ y ≠ 0 →
      |pot U (cell τ) y - cellMass τ * U y| ≤ δ * cellMass τ := by
  let K : Set Space := Metric.closedBall 0 2 ∩ {x | ρ/2 ≤ ‖x‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn U K := h.continuous.mono fun x hx => norm_pos_iff.mp ((half_pos hρ).trans_le hx.2)
  obtain ⟨β,hβ,hb⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hc) δ hδ
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (min (1/2) (ρ/4)) (β/2) by positivity)] with τ hτ y hy
  have h₁ := hτ.2.trans_le ((min_le_left ..).trans (min_le_left ..))
  have h₂ := hτ.2.trans_le ((min_le_left ..).trans (min_le_right (1/2) (ρ/4)))
  have h₃ := hτ.2.trans_le (min_le_right (min (1/2) (ρ/4)) (β/2))
  have hw := cell_window hτ.1
  have hy₁ : ‖y‖ ≤ 1 := by
    by_contra! hn
    exact hy (hζ.outside y hn)
  have hy₂ : ρ < ‖y‖ := by
    by_contra! hn
    exact hy (hh y hn)
  have he : pot U (cell τ) y - cellMass τ * U y = ∫ z, (U (y-z) - U y) * cell τ z := by
    simp only [sub_mul]
    rw [integral_sub (h.integrand hw y) (hw.integrable.const_mul _),integral_const_mul,mul_comm (U y)]
    rfl
  rw [he,cellMass,← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.integrable.const_mul δ) (.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hw.nonneg z)]
  by_cases h0 : cell τ z = 0
  · rw [h0,mul_zero,mul_zero]
  have hz : ‖z‖ ≤ 2*τ := by
    by_contra! hn
    exact h0 (hw.outside z hn)
  refine mul_le_mul_of_nonneg_right ?_ (hw.nonneg z)
  have ha := norm_sub_le y z
  have hb' := norm_sub_norm_le y z
  refine (hb (y-z) ⟨mem_closedBall_zero_iff.mpr (by linarith),?_⟩ y
    ⟨mem_closedBall_zero_iff.mpr (by linarith),?_⟩ ?_).le
  · change ρ/2 ≤ ‖y-z‖
    linarith
  · change ρ/2 ≤ ‖y‖
    linarith
  · rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
    linarith

/-- One more mark keeps the relative error up to the size of its own potential. -/
theorem Core.replace_mark (h : Core U) (hζ : Window ζ 1) (hf : Window (fun y => ζ y * f y) 1)
    (hg : Window (fun y => ζ y * g y) 1) (hd : ∀ y, ζ y ≠ 0 → |f y - w * g y| ≤ δ) (x : Space) :
    |chained U ζ f x - w * chained U ζ g x| ≤ δ * pot U ζ x := by
  have he : chained U ζ f x - w * chained U ζ g x = ∫ y, U (x-y) * (ζ y * (f y - w * g y)) := by
    rw [chained,chained,pot,pot,← integral_const_mul,← integral_sub (h.integrand hf x)
      ((h.integrand hg x).const_mul w)]
    exact integral_congr_ae (.of_forall fun y => by ring)
  rw [he,← pot_scale,pot,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((h.integrand hζ x).const_mul δ).congr
    (.of_forall fun y => mul_left_comm ..)) (.of_forall fun y => ?_)
  rw [norm_mul,Real.norm_of_nonneg (h.nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (h.nonneg _)
  rw [norm_mul,Real.norm_of_nonneg (hζ.nonneg y),mul_comm]
  by_cases h0 : ζ y = 0
  · rw [h0,mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (hd y h0) (hζ.nonneg y)

/-- The kernel times a mark away from the origin is a window. -/
theorem Core.hollow_window (h : Core U) (hζ : Window ζ 1) (hρ : 0 < ρ) (hh : ∀ x, ‖x‖ ≤ ρ → ζ x = 0) :
    Window (fun y => ζ y * U y) 1 := by
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,fun x => mul_nonneg (hζ.nonneg x) (h.nonneg x),
    fun x hx => by rw [hζ.outside x hx,zero_mul]⟩
  by_cases hx : ‖x‖ < ρ
  · have : (fun y => ζ y * U y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      rw [hh y (le_of_lt hy),zero_mul]
    exact continuousAt_const.congr this.symm
  · have h0 : x ≠ 0 := norm_pos_iff.mp (hρ.trans_le (not_lt.mp hx))
    exact hζ.continuous.continuousAt.mul (h.continuous.continuousAt (isOpen_ne.mem_nhds h0))

theorem Core.total_one (h : Core U) (ζ : Space → ℝ) : ∫ x, ζ x * U x = pot U ζ 0 := by
  rw [pot]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change ζ y * U y = U (0-y) * ζ y
  rw [zero_sub,h.even,mul_comm]

theorem Core.total_two (h : Core U) (hζ : Window ζ 1) (hU : Window (fun y => ζ y * U y) 1) :
    ∫ x, ζ x * chained U ζ U x = chained U ζ (pot U ζ) 0 := by
  rw [chained,h.symmetric hζ hU,chained,← h.total_one]
  exact integral_congr_ae (.of_forall fun y => by ring)

theorem Core.total_three (h : Core U) (hζ : Window ζ 1) (hU : Window (fun y => ζ y * U y) 1) :
    ∫ x, ζ x * chained U ζ (chained U ζ U) x = chained U ζ (chained U ζ (pot U ζ)) 0 := by
  have h₂ : Window (fun y => ζ y * chained U ζ U y) 1 := h.mark hζ hU
  have hp : Window (fun y => ζ y * pot U ζ y) 1 := h.mark hζ hζ
  rw [chained,h.symmetric hζ h₂]
  have he : ∫ x, ζ x * chained U ζ U x * pot U ζ x = ∫ x, ζ x * pot U ζ x * pot U (fun y => ζ y * U y) x :=
    integral_congr_ae (.of_forall fun y => mul_right_comm ..)
  rw [he,h.symmetric hp hU,chained,← h.total_one]
  exact integral_congr_ae (.of_forall fun y => by simp only [chained]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Grid

/-! The short legs. At a fixed radius the potential of the tent is nearly constant on one cell. As the radius tends to zero it is small on the clock window, relative to its value at the centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State State.Arrival Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {ω κ ζ a b φ : Space → ℝ} {r τ α β θ ρ s : ℝ} {y p : Space}

theorem Core.tent_centre (h : Core U) (hr : 0 < r) : 0 < pot U (tent r) 0 := by
  have hw := tent_window r
  have hm := h.pos _ (mark_ne hr)
  have ht : 0 < ∫ x, tent r x := hw.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hw.compact
    hw.nonneg (x := 0) (tent_pos (by rwa [norm_zero])).ne'
  refine (mul_pos hm ht).trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hw.integrable.const_mul _) (h.integrand hw 0) (off_zero.mono fun x hx => ?_)
  change U (mark r) * tent r x ≤ U (0-x) * tent r x
  rw [zero_sub,h.even]
  by_cases hn : r < ‖x‖
  · rw [hw.outside x hn,mul_zero,mul_zero]
  · exact mul_le_mul_of_nonneg_right (h.anti _ _ hx ((not_lt.mp hn).trans_eq (mark_norm hr.le).symm)) (hw.nonneg x)

/-- The potential of a tent is small at a fixed distance, relative to its centre. -/
theorem Core.tent_far (h : Core U) (hρ : 0 < ρ) (hθ : 0 < θ) :
    ∃ s : ℝ, 0 < s ∧ ∀ r, 0 < r → r ≤ s → ∀ y, ρ ≤ ‖y‖ → pot U (tent r) y ≤ θ * pot U (tent r) 0 := by
  have hm := h.pos _ (mark_ne (half_pos hρ))
  obtain ⟨b,hb,hU⟩ := h.blow (U (mark (ρ/2))/θ)
  refine ⟨min (ρ/2) b,by positivity,fun r hr hs y hy => ?_⟩
  have hw := tent_window r
  have h₁ := h.pot_far hw (half_pos hρ) (show r+ρ/2 ≤ ‖y‖ by linarith [hs.trans (min_le_left ..)])
  have h₂ : U (mark (ρ/2))/θ * ∫ x, tent r x ≤ pot U (tent r) 0 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hw.integrable.const_mul _) (h.integrand hw 0) (off_zero.mono fun x hx => ?_)
    change U (mark (ρ/2))/θ * tent r x ≤ U (0-x) * tent r x
    rw [zero_sub,h.even]
    by_cases hn : r < ‖x‖
    · rw [hw.outside x hn,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (hU x hx ((not_lt.mp hn).trans (hs.trans (min_le_right ..)))) (hw.nonneg x)
  refine h₁.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₂ hθ.le))
  field_simp

/-- Near its centre the potential of the tent is almost constant, also after a small increase of the radius. -/
theorem Core.tent_near (h : Core U) (hr : 0 < r) (hβ : 0 < β) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y, ‖y‖ ≤ 2*τ →
    (1-β) * pot U (tent r) 0 ≤ pot U (tent r) y ∧
      pot U (tent (r+4*τ)) y ≤ (1+β) * pot U (tent r) 0 := by
  have hw := tent_window r
  have hJ := h.tent_centre hr
  have hb : 0 < β/2 * pot U (tent r) 0 := by positivity
  obtain ⟨a,ha,hc⟩ := Metric.tendsto_nhds_nhds.mp ((h.pot_continuous hw).tendsto 0) _ hb
  have hW := tent_window (r+2)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Space) 1).bddAbove_image (h.pot_continuous hW).continuousOn
  have hK' (y : Space) (hy : ‖y‖ ≤ 1) : pot U (tent (r+2)) y ≤ |K|+1 :=
    (hK ⟨y,mem_closedBall_zero_iff.mpr hy,rfl⟩).trans ((le_abs_self K).trans (by linarith))
  have hd : 0 < β/2 * pot U (tent r) 0/(4*(|K|+1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (min (a/2) (1/4)) (β/2 * pot U (tent r) 0/(4*(|K|+1))) by
    positivity)] with τ hτ y hy
  have h₁ := hτ.2.trans_le ((min_le_left ..).trans (min_le_left ..))
  have h₂ := hτ.2.trans_le ((min_le_left ..).trans (min_le_right (a/2) (1/4)))
  have h₃ := hτ.2.trans_le (min_le_right (min (a/2) (1/4)) _)
  have hτ₀ := hτ.1
  have hv := hc (x := y) (by rw [dist_zero_right]; linarith)
  rw [Real.dist_eq] at hv
  have hv := abs_lt.mp hv
  refine ⟨by nlinarith only [hv.1,hJ,hβ],?_⟩
  have hle (x : Space) : tent (r+4*τ) x ≤ tent r x + 4*τ*tent (r+2) x := by
    by_cases hx : r+4*τ ≤ ‖x‖
    · rw [show tent (r+4*τ) x = 0 from max_eq_left (by linarith)]
      exact add_nonneg (hw.nonneg x) (mul_nonneg (by linarith) (hW.nonneg x))
    · have h1 : 1 ≤ tent (r+2) x := le_max_of_le_right (by linarith [not_le.mp hx])
      have h2 : tent (r+4*τ) x = r+4*τ-‖x‖ := max_eq_right (by linarith [not_le.mp hx])
      have h3 : r-‖x‖ ≤ tent r x := le_max_right ..
      rw [h2]
      nlinarith only [h1,h3,hτ₀]
  have hs : Window (fun x => tent r x + 4*τ*tent (r+2) x) (r+2) :=
    ⟨hw.continuous.add (continuous_const.mul hW.continuous),
      fun x => add_nonneg (hw.nonneg x) (mul_nonneg (by linarith) (hW.nonneg x)),
      fun x hx => by rw [hw.outside x (by linarith),hW.outside x hx,mul_zero,add_zero]⟩
  have hp := h.pot_mono (tent_window (r+4*τ)) hs hle y
  have he : pot U (fun x => tent r x + 4*τ*tent (r+2) x) y = pot U (tent r) y + 4*τ*pot U (tent (r+2)) y := by
    rw [← pot_scale,pot,pot,pot,← integral_add (h.integrand hw y)
      (h.integrand (hW.mul_const (show 0 ≤ 4*τ by linarith)) y)]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have hl : 4*τ*pot U (tent (r+2)) y ≤ β/2 * pot U (tent r) 0 := by
    refine (mul_le_mul_of_nonneg_left (hK' y (by linarith)) (by linarith)).trans ?_
    have := (lt_div_iff₀ (show 0 < 4*(|K|+1) by positivity)).mp h₃
    linarith only [this]
  rw [he] at hp
  nlinarith only [hp,hl,hv.2,hJ,hβ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end

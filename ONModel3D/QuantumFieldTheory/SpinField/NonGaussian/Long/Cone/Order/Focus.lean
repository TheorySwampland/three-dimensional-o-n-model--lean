module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Cells

/-! A small window with total potential one at the origin. The finite partition of the moving window reproduces the terminal window up to its oscillation on the scale of the small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory
open Height.Wave (Space)
open State (Window)

variable {G h κ Ψ : Space → ℝ} {s ρ₀ ρ δ d ω e B C₀ : ℝ} {x : Space} {T : Finset Space}
  {χ : Space → Space → ℝ}

/-- A small window whose potential at the origin is one and never exceeds the constant C₀. -/
structure Focus (G : Space → ℝ) (C₀ : ℝ) (Ψ : Space → ℝ) (δ : ℝ) : Prop where
  window : Window Ψ δ
  unit : ∫ z, G z * Ψ z = 1
  cap : ∀ x, pot G Ψ x ≤ C₀

theorem Focus.scale_nonneg (hΨ : Focus G C₀ Ψ δ) : 0 ≤ δ := by
  by_contra hn
  have hz : (fun z => G z * Ψ z) = fun _ => 0 := funext fun z => by
    rw [hΨ.window.outside z ((not_le.mp hn).trans_le (norm_nonneg z)),mul_zero]
  have := hΨ.unit
  rw [hz,integral_zero] at this
  exact zero_ne_one this

theorem Window.uniform (h : Window Ψ δ) (hω : 0 < ω) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y, ‖x-y‖ < d → |Ψ x - Ψ y| ≤ ω := by
  have hu := (Window.compact h).uniformContinuous_of_continuous h.continuous
  obtain ⟨d,hd,hh⟩ := Metric.uniformContinuous_iff.mp hu ω hω
  exact ⟨d,hd,fun x y hxy => (hh (by rwa [dist_eq_norm])).le⟩

/-- The potential of the terminal window seen through the moving window. -/
def glimpse (G h Ψ : Space → ℝ) (x : Space) : ℝ := ∫ b, G (x-b) * (h b * Ψ (x-b))

theorem Focus.glimpse_near (hΨ : Focus G C₀ Ψ δ) (hG : Regular G) (hh : Window h ρ₀)
    (ho : ∀ x y, ‖x-y‖ ≤ δ → |h x - h y| ≤ e) (x : Space) : |glimpse G h Ψ x - h x| ≤ e := by
  have hw := hΨ.window
  have hi : Integrable fun z => G z * Ψ z := by
    by_contra hn
    have := hΨ.unit
    rw [integral_undef hn] at this
    exact zero_ne_one this
  have hg : glimpse G h Ψ x = ∫ z, G z * (h (x-z) * Ψ z) := by
    rw [glimpse,← integral_sub_left_eq_self (fun z => G z * (h (x-z) * Ψ z)) volume x]
    simp only [sub_sub_cancel]
  have hj : Integrable fun z => G z * (h (x-z) * Ψ z) := by
    obtain ⟨C,hC,hc⟩ := Window.bounded hh
    refine (hi.const_mul C).mono' ?_ (.of_forall fun z => ?_)
    · exact (hG.measurable.mul ((hh.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        hw.continuous.measurable)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (hG.nonneg z) (mul_nonneg (hh.nonneg _) (hw.nonneg z)))]
      have := mul_le_mul_of_nonneg_right (hc (x-z)) (mul_nonneg (hG.nonneg z) (hw.nonneg z))
      linarith only [this]
  have hx : h x = ∫ z, h x * (G z * Ψ z) := by rw [integral_const_mul,hΨ.unit,mul_one]
  rw [hg,hx,← integral_sub hj (hi.const_mul _)]
  calc |∫ z, G z * (h (x-z) * Ψ z) - h x * (G z * Ψ z)| ≤ ∫ z, e * (G z * Ψ z) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hi.const_mul e) (.of_forall fun z => ?_)
        rw [show G z * (h (x-z) * Ψ z) - h x * (G z * Ψ z) = (h (x-z) - h x) * (G z * Ψ z) by ring,
          norm_mul,Real.norm_of_nonneg (mul_nonneg (hG.nonneg z) (hw.nonneg z)),Real.norm_eq_abs]
        by_cases hz : δ < ‖z‖
        · simp only [hw.outside z hz,mul_zero,le_refl]
        · refine mul_le_mul_of_nonneg_right (ho _ _ ?_) (mul_nonneg (hG.nonneg z) (hw.nonneg z))
          rw [sub_sub_cancel_left,norm_neg]
          exact not_lt.mp hz
    _ = e := by rw [integral_const_mul,hΨ.unit,mul_one]

/-- The partition of the moving window reproduces the terminal window. -/
theorem Focus.cells (hΨ : Focus G C₀ Ψ δ) (hG : Regular G) (hh : Window h ρ₀) (hs : ρ₀ + δ ≤ s)
    (hρ : s < ρ) (hχ : ∀ p ∈ T, Window (χ p) ρ) (hc : ∀ x, ∑ p ∈ T, χ p x = cut s ρ x)
    (hd : ∀ p ∈ T, ∀ x, χ p x ≠ 0 → ‖x-p‖ < d)
    (hω : ∀ x y, ‖x-y‖ < d → |Ψ x - Ψ y| ≤ ω) (h₀ : 0 ≤ ω)
    (ho : ∀ x y, ‖x-y‖ ≤ δ → |h x - h y| ≤ e) (hB : ∀ x, ‖x‖ ≤ ρ → pot G h x ≤ B) (x : Space) :
    |(∑ p ∈ T, χ p x * pot G (fun b => h b * Ψ (p-b)) x) - h x| ≤ (ω*B + e) * cut s ρ x := by
  have hw := hΨ.window
  have hδ := hΨ.scale_nonneg
  have he : 0 ≤ e := (abs_nonneg _).trans (ho 0 0 (by rw [sub_self,norm_zero]; exact hδ))
  have hC := cut_nonneg s ρ x
  by_cases hx : ρ < ‖x‖
  · have hz (p) (hp : p ∈ T) : χ p x = 0 := (hχ p hp).outside x hx
    rw [Finset.sum_eq_zero fun p hp => by rw [hz p hp,zero_mul],
      hh.outside x (by linarith only [hx,hs,hρ,hδ]),sub_zero,abs_zero,
      cut_zero hρ hx.le,mul_zero]
  have hxρ := not_lt.mp hx
  have hcomp (p : Space) : HasCompactSupport fun b => h b * Ψ (p-b) :=
    (Window.compact hh).mul_right
  have hcont (p : Space) : Continuous fun b => h b * Ψ (p-b) :=
    hh.continuous.mul (hw.continuous.comp (continuous_const.sub continuous_id))
  have h₁ (p) (hp : p ∈ T) : |χ p x * pot G (fun b => h b * Ψ (p-b)) x - χ p x * glimpse G h Ψ x| ≤
      χ p x * (ω*B) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ((hχ p hp).nonneg x)]
    by_cases hz : χ p x = 0
    · simp only [hz,zero_mul,le_refl]
    refine mul_le_mul_of_nonneg_left ?_ ((hχ p hp).nonneg x)
    have i₁ := hG.shift (hcont p) (hcomp p) x
    have i₂ := hG.shift (hcont x) (hcomp x) x
    have i₃ := hG.shift hh.continuous (Window.compact hh) x
    rw [pot,glimpse,← integral_sub i₁ i₂,← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le (i₃.const_mul ω) (.of_forall fun b => ?_)) ?_
    · rw [show G (x-b) * (h b * Ψ (p-b)) - G (x-b) * (h b * Ψ (x-b)) =
        (Ψ (p-b) - Ψ (x-b)) * (G (x-b) * h b) by ring,norm_mul,
        Real.norm_of_nonneg (mul_nonneg (hG.nonneg _) (hh.nonneg b)),Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (hω _ _ ?_) (mul_nonneg (hG.nonneg _) (hh.nonneg b))
      rw [sub_sub_sub_cancel_right,norm_sub_rev]
      exact hd p hp x hz
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB x hxρ) h₀
  have h₂ : |(∑ p ∈ T, χ p x * pot G (fun b => h b * Ψ (p-b)) x) - cut s ρ x * glimpse G h Ψ x| ≤
      cut s ρ x * (ω*B) := by
    rw [← hc x,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)
  have h₃ : |cut s ρ x * glimpse G h Ψ x - h x| ≤ e * cut s ρ x := by
    by_cases hz : ‖x‖ ≤ s
    · rw [cut_one hρ hz,one_mul,mul_one]
      exact hΨ.glimpse_near hG hh ho x
    · have hg (b : Space) : h b * Ψ (x-b) = 0 := by
        by_cases hb : ρ₀ < ‖b‖
        · rw [hh.outside b hb,zero_mul]
        · rw [hw.outside (x-b) ?_,mul_zero]
          have := norm_sub_norm_le x b
          linarith only [this,not_le.mp hz,not_lt.mp hb,hs]
      have hn : h x = 0 := by
        by_contra hn
        have hx₀ : ‖x‖ ≤ ρ₀ := not_lt.mp fun hb => hn (hh.outside x hb)
        linarith only [not_le.mp hz,hx₀,hs,hδ]
      simp only [glimpse,hg,mul_zero,integral_zero,hn,sub_zero,abs_zero]
      exact mul_nonneg he hC
  calc _ ≤ _ := abs_sub_le _ (cut s ρ x * glimpse G h Ψ x) _
    _ ≤ cut s ρ x * (ω*B) + e * cut s ρ x := add_le_add h₂ h₃
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end

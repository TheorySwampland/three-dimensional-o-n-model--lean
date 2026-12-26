module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Square
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Radial.Definition

/-! On the independent block law the full path event can replace the
angular average inside a radial weight, including the squared envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Window
open scoped ENNReal

variable {m : ℕ} {β Δ : ℝ} {H : (Fin m → ℂ) → ℝ}

theorem adjusted_radial (Δ : ℝ) (H : (Fin m → ℂ) → ℝ) (i : Arm) :
    Radial.Test (adjusted Δ H i) := by
  intro x y h
  have he : radii (x.2 i) = radii (y.2 i) := funext (h.2 i)
  rw [adjusted, adjusted, h.1, last_congr he, he]

theorem bound_radial (β : ℝ) : Radial.Test (bound (m := m) β) := by
  intro x y h
  have he (i : Arm) : radii (x.2 i) = radii (y.2 i) := funext (h.2 i)
  simp only [bound, h.1, last_congr (he _)]

theorem lintegral_free (β : ℝ) (hΔ : 0 < Δ) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (i : Arm) {f : Sample m → ℝ}
    (hf : Measurable f) (hr : Radial.Test f) :
    (∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (H (x.2 i)) ∂law β m Δ) =
      ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (average Δ H (radii (x.2 i))) ∂law β m Δ := by
  have hm : Measurable (fun x : Sample m => x.2 i) := (measurable_pi_apply i).comp measurable_snd
  have ha := (measurable_average Δ hH).comp (continuous_radii.measurable.comp hm)
  unfold law
  rw [lintegral_prod _ (by exact (hf.ennreal_ofReal.mul (hH.comp hm).ennreal_ofReal).aemeasurable)]
  conv_rhs => rw [lintegral_prod _ (by exact (hf.ennreal_ofReal.mul ha.ennreal_ofReal).aemeasurable)]
  refine lintegral_congr fun C => product_free i hΔ hH hp ?_ ?_
  · exact (hf.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  exact fun x y h => congrArg ENNReal.ofReal (hr _ _ ⟨fun _ => rfl,fun k => congrFun (h k)⟩)

theorem integral_free (β : ℝ) (hΔ : 0 < Δ) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (i : Arm) {f : Sample m → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hr : Radial.Test f) :
    (∫ x, f x * H (x.2 i) ∂law β m Δ) =
      ∫ x, f x * average Δ H (radii (x.2 i)) ∂law β m Δ := by
  have hm : Measurable (fun x : Sample m => x.2 i) := (measurable_pi_apply i).comp measurable_snd
  have ha := (measurable_average Δ hH).comp (continuous_radii.measurable.comp hm)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
    mul_nonneg (hn x) (hp (x.2 i)).1) (by exact (hf.mul (hH.comp hm)).aestronglyMeasurable),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x =>
      mul_nonneg (hn x) (average_mem Δ hH hp (radii (x.2 i))).1)
      (by exact (hf.mul ha).aestronglyMeasurable)]
  simp only [ENNReal.ofReal_mul (hn _)]
  exact congrArg ENNReal.toReal (lintegral_free β hΔ hH hp i hf hr)

theorem square_free (β : ℝ) (hΔ : 0 < Δ) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (i : Arm) :
    (∫ x, bound β x ^ 2 * H (x.2 i) ∂law β m Δ) =
      ∫ x, bound β x ^ 2 * average Δ H (radii (x.2 i)) ∂law β m Δ :=
  integral_free β hΔ hH hp i ((Buffer.continuous_bound β).measurable.pow_const 2)
    (fun _ => sq_nonneg _) (fun x y h => congrArg (· ^ 2) (bound_radial β x y h))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end

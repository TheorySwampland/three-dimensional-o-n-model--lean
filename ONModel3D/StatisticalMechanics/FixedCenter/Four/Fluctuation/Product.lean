module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Update
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Drift

/-! Apply the one-path comparison inside a finite family, fixing
all other paths. The test on the other coordinates is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Function
open scoped ENNReal

variable {I : Type} [Fintype I] {m : ℕ} {Δ C : ℝ} {H : (Fin m → ℂ) → ℝ}
  {f : (I → Fin m → ℂ) → ℝ≥0∞}

def Invariant (f : (I → Fin m → ℂ) → ℝ≥0∞) :=
  ∀ x y, (∀ i, radii (x i) = radii (y i)) → f x = f y

omit [Fintype I] in
theorem Invariant.radial [DecidableEq I] (hr : Invariant f) (y : I → Fin m → ℂ) (i : I) :
    RadialTest (fun z => f (update y i z)) := by
  intro z z' h
  refine hr _ _ fun k => ?_
  by_cases he : k = i
  · subst k; simpa only [update_self] using h
  simp only [update_of_ne he]

theorem product_drift (D : I → ℂ) (i : I) (hΔ : 0 < Δ) (hD : ‖D i‖ ≤ C)
    (hH : Measurable H) (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1)
    (hf : Measurable f) (hr : Invariant f) :
    (∫⁻ y, f y * ENNReal.ofReal (H (y i)) ∂Measure.pi fun l => Polar.law m Δ (D l)) ≤
      ∫⁻ y, f y * ENNReal.ofReal
        (Real.exp (2*C*‖Polar.last (y i)‖) * average Δ H (radii (y i)))
        ∂Measure.pi fun l => Polar.law m Δ (D l) := by
  classical
  have he : Measurable (fun y : I → Fin m → ℂ => Real.exp (2*C*‖Polar.last (y i)‖)) :=
    (measurable_const.mul (Polar.continuous_last.measurable.comp (measurable_pi_apply i)).norm).exp
  have ha : Measurable (fun y : I → Fin m → ℂ => average Δ H (radii (y i))) :=
    (measurable_average Δ hH).comp (continuous_radii.measurable.comp (measurable_pi_apply i))
  rw [lintegral_update _ i (by exact hf.mul (hH.comp (measurable_pi_apply i)).ennreal_ofReal)]
  conv_rhs => rw [lintegral_update _ i (by exact hf.mul (he.mul ha).ennreal_ofReal)]
  refine lintegral_mono fun y => ?_
  simp only [update_self]
  exact drift hΔ hD hH hp (hf.comp (measurable_update y)) (hr.radial y i)

theorem product_free (i : I) (hΔ : 0 < Δ) (hH : Measurable H)
    (hp : ∀ z, H z ∈ Set.Icc (0:ℝ) 1) (hf : Measurable f) (hr : Invariant f) :
    (∫⁻ y, f y * ENNReal.ofReal (H (y i)) ∂Measure.pi fun _ => Polar.law m Δ 0) =
      ∫⁻ y, f y * ENNReal.ofReal (average Δ H (radii (y i)))
        ∂Measure.pi fun _ => Polar.law m Δ 0 := by
  classical
  have ha : Measurable (fun y : I → Fin m → ℂ => average Δ H (radii (y i))) :=
    (measurable_average Δ hH).comp (continuous_radii.measurable.comp (measurable_pi_apply i))
  rw [lintegral_update _ i (by exact hf.mul (hH.comp (measurable_pi_apply i)).ennreal_ofReal)]
  conv_rhs => rw [lintegral_update _ i (by exact hf.mul ha.ennreal_ofReal)]
  refine lintegral_congr fun y => ?_
  simp only [update_self]
  exact free hΔ hH hp (hf.comp (measurable_update y)) (hr.radial y i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-!
# Linearity of the measured coefficient

The denominator of the antipodal reading is common to all local observables.
Linearity at each radius passes to the leading coefficient via the ratio limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
  {V X Y : Observable} {w : ℕ → ℝ} {η : ℝ}

/-- The real magnetic pair is a bounded Borel observable on the full configuration space. -/
theorem pair_bounded (y : Site) :
    IsBoundedObservable (fun σ => (σ y).val 0 * (σ (-y)).val 0) :=
  (coordinate_bounded y 0).mul (coordinate_bounded (-y) 0)

/-- Finite-scale linearity requires no nonvanishing assumption about the spin pair. -/
theorem antipodal_linear (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a b : ℝ) (n : ℕ) :
    antipodal ν Δ c (a • X + b • Y) n =
      a * antipodal ν Δ c X n + b * antipodal ν Δ c Y n := by
  let y := n • ray c
  let P : Observable := fun σ => (σ y).val 0 * (σ (-y)).val 0
  have hP : IsBoundedObservable P := pair_bounded y
  have hx := (hX.mul hP).integrable ν
  have hy := (hY.mul hP).integrable ν
  have he : (∫ σ, (a • X + b • Y : Observable) σ * P σ ∂ν.toMeasure) =
      a * (∫ σ, X σ * P σ ∂ν.toMeasure) + b * (∫ σ, Y σ * P σ ∂ν.toMeasure) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    rw [integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul, integral_const_mul]
  unfold antipodal
  dsimp only
  rw [he]
  ring

/-- The antipodal ratio determines the coefficient on the entire linear span of
any two observables for which it converges. -/
theorem leading_linear_of_tendsto {x y : ℝ}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (hx : Tendsto (fun n => antipodal ν Δ c X n / w n) atTop (𝓝 x))
    (hy : Tendsto (fun n => antipodal ν Δ c Y n / w n) atTop (𝓝 y))
    (a b : ℝ) :
    leading ν Δ c w (a • X + b • Y) = a * x + b * y := by
  apply Tendsto.limUnder_eq
  refine ((hx.const_mul a).add (hy.const_mul b)).congr' (.of_forall fun n => ?_)
  dsimp only
  rw [antipodal_linear ν Δ c hX hY a b n, add_div, mul_div_assoc, mul_div_assoc]

theorem leading_linear (hη : 0 < η) (hp : ∀ n, 0 < w n) (hs : Slow w)
    (h : ∀ X, Admissible c X → ∃ t, PowerSaving ν Δ c V w η X t)
    (X Y : Observable) (hX : Admissible c X) (hY : Admissible c Y) (a b : ℝ) :
    leading ν Δ c w (a • X + b • Y) =
      a * leading ν Δ c w X + b * leading ν Δ c w Y := by
  obtain ⟨x, hx⟩ := h X hX
  obtain ⟨y, hy⟩ := h Y hY
  rw [← hx.eq_leading hp hs hη, ← hy.eq_leading hp hs hη]
  exact leading_linear_of_tendsto (.of_admissible hX) (.of_admissible hY)
    (hx.tendsto hp hs hη) (hy.tendsto hp hs hη) a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end

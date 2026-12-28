module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Row

/-! Test an outer wall by a continuous approximation of its sign.
The prediction at an inner wall can be used in the same pairing by
consistency of the two Gibbs updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Collision MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

def score (X : Observable) {t : ℝ} (ht : 0 < t) : Observable :=
  ⟨fun σ => X σ / (|X σ| + t), X.continuous.div
    (X.continuous.abs.add continuous_const) (fun _ => by positivity)⟩

theorem score_bound (X : Observable) {t : ℝ} (ht : 0 < t) (σ : SpinConfiguration 2) :
    |score X ht σ| ≤ 1 := by
  change |X σ / (|X σ| + t)| ≤ 1
  rw [abs_div, abs_of_pos (by positivity : 0 < |X σ| + t)]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right ht.le)

def pairing (π : State) (X Y : Observable) : ℝ :=
  ∫ σ, X σ * Y σ ∂π.toMeasure

theorem integrable_mul (π : State) (X Y : Observable) :
    Integrable (fun σ => X σ * Y σ) π.toMeasure :=
  (X.continuous.mul Y.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem pairing_sign (π : State) (X : Observable) {t : ℝ} (ht : 0 < t) :
    (∫ σ, |X σ| ∂π.toMeasure) ≤ pairing π X (score X ht) + t := by
  have hi := X.continuous.abs.integrable_of_hasCompactSupport (μ := π.toMeasure)
    (.of_compactSpace _)
  rw [← sub_le_iff_le_add]
  have he : (∫ σ, |X σ| ∂π.toMeasure) - t = ∫ σ, |X σ| - t ∂π.toMeasure := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [he]
  refine integral_mono (hi.sub (integrable_const _)) (integrable_mul π X (score X ht)) ?_
  intro σ
  change |X σ| - t ≤ X σ * (X σ / (|X σ| + t))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [sq_abs (X σ), sq_nonneg t]

/-- The two walls and the normalization are all at the row's own
temperature. The softened sign has norm at most one regardless of the
size of the multiplier. -/
theorem Row.full_le_pairing (R : Row) (G : ℝ → ℝ) (H : Dipole) (r : ℝ)
    {s u z t : ℝ} (hs : s ≤ u) (hz : 0 ≤ z) (ht : 0 < t) :
    z * fullPrediction R.β (R.radius u) (R.probe G H r) ≤
      Infrared.pairing R.state (z • R.prediction G H r s) (score (z • R.prediction G H r u) ht) + t := by
  let X := R.probe G H r
  let Y := score (z • R.prediction G H r u) ht
  have hy : ∀ σ η, Y (fillRegion (box (R.radius u-1)) σ η) = Y σ := by
    intro σ η
    simp only [Y, score, ContinuousMap.coe_mk, ContinuousMap.smul_apply, prediction,
      predict, resample_fill]
  have he : Infrared.pairing R.state (z • R.prediction G H r s) Y =
      Infrared.pairing R.state (z • R.prediction G H r u) Y := by
    simp only [Infrared.pairing, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    exact congrArg (z * ·) ((integral_predict_outer R.β (R.radius u)
      (predict R.β (R.radius s) X) Y hy).trans (by rw [predict_predict _ _ (R.radius_mono hs)]; rfl))
  rw [he]
  have hb := pairing_sign R.state (z • R.prediction G H r u) ht
  simpa only [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hz,
    integral_const_mul] using! hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

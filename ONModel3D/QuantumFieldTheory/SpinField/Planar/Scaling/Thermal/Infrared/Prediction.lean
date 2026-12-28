module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free
public import ONModel3D.StatisticalMechanics.Resampling
import ONModel3D.StatisticalMechanics.FiniteDLR
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! First absolute moments of genuine wall predictions at the row's own
temperature. Only the prediction is evaluated in a free box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

/-- Resample the strict interior of the cube. -/
def predict (β : ℝ) (n : ℕ) (X : Observable) : Observable :=
  ⟨_, continuous_resample β (box (n-1)) X⟩

/-- First absolute moment on the fourfold free cube. -/
def freePrediction (β : ℝ) (n : ℕ) (X : Observable) : ℝ :=
  ∫ σ, |predict β n X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure

/-- The same observable under the whole-lattice free state. -/
def fullPrediction (β : ℝ) (n : ℕ) (X : Observable) : ℝ :=
  ∫ σ, |predict β n X σ| ∂(XY.freeState β).toMeasure

theorem freePrediction_nonneg (β : ℝ) (n : ℕ) (X : Observable) :
    0 ≤ freePrediction β n X := integral_nonneg fun _ => abs_nonneg _

theorem fullPrediction_nonneg (β : ℝ) (n : ℕ) (X : Observable) :
    0 ≤ fullPrediction β n X := integral_nonneg fun _ => abs_nonneg _

/-- An observation supported outside the resampled interior is unchanged
by replacing the inner test by its exact prediction. -/
theorem integral_predict_outer (β : ℝ) (n : ℕ) (X Y : Observable)
    (hY : ∀ σ η, Y (fillRegion (box (n-1)) σ η) = Y σ) :
    (∫ σ, X σ * Y σ ∂(XY.freeState β).toMeasure) =
      ∫ σ, predict β n X σ * Y σ ∂(XY.freeState β).toMeasure := by
  have h := Stiffness.Window.integral_resample (XY.freeState_gibbs β) (box (n-1)) (X*Y)
  simp only [ExternalField.resample_mul_exterior β _ X Y hY] at h
  exact h

theorem predict_predict (β : ℝ) (X : Observable) {l n : ℕ} (hl : l ≤ n) :
    predict β n (predict β l X) = predict β n X := by
  apply ContinuousMap.ext
  intro σ
  exact (integral_resample_of_subset β
    (Cut.box_subset (Nat.sub_le_sub_right hl 1)) σ X).symm

private theorem predict_abs_le (β : ℝ) (n : ℕ) (X : Observable) (σ : SpinConfiguration 2) :
    |predict β n X σ| ≤ predict β n |X| σ := by
  change |resample β _ X σ| ≤ resample β _ |X| σ
  rw [← integral_updateLaw, ← integral_updateLaw]
  exact abs_integral_le_integral_abs

/-- Jensen's inequality in the actual free box. -/
theorem freePrediction_le (β : ℝ) {n : ℕ} (hn : 0 < n) (X : Observable) :
    freePrediction β n X ≤ ∫ σ, |X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure := by
  have hb : neighborhood (box (n-1)) ⊆ box (4*n) :=
    (Activation.neighborhood_box _).trans (Cut.box_subset (by omega))
  have ht := integral_resample_of_interior β hb 0 XY.aligned |X|
  refine (integral_mono ((predict β n X).continuous.abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((predict β n |X|).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)) (predict_abs_le β n X)).trans_eq ?_
  exact ht.symm

/-- To compare radii it is enough to compare the two free volumes on
the smaller wall. The two successive predictions themselves contract. -/
theorem freePrediction_le_inner (β : ℝ) {l n : ℕ} (hn : 0 < n) (hl : l ≤ n) (X : Observable) :
    freePrediction β n X ≤
      ∫ σ, |predict β l X σ| ∂(XY.freeLaw β (box (4*n))).toMeasure := by
  have h := freePrediction_le β hn (predict β l X)
  rwa [freePrediction, predict_predict β X hl] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

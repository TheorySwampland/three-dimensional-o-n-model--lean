module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Definition

/-! Higher moments of the prediction on one wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)

/-- The order-p norm is taken in the free cube of radius four times the wall radius. -/
def high (β : ℝ) (p : ℕ) (X : Observable) (r : ℕ) : ℝ :=
  (∫ σ, |gibbsAverage β (box (r-1)) X σ|^p ∂(freeCube β r).toMeasure)^((p : ℝ)⁻¹)

/-- A reading bounded by the order-p norm of the prediction. -/
def Strong (β : ℝ) (p : ℕ) (l : Observable → ℝ) (r : ℕ) (N : ℝ) : Prop :=
  ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) → |l X| ≤ N * high β p X r

variable {β : ℝ} {p r : ℕ} {X : Observable}

theorem high_nonneg (β : ℝ) (p : ℕ) (X : Observable) (r : ℕ) : 0 ≤ high β p X r :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

theorem high_pow (β : ℝ) (hp : 0 < p) (X : Observable) (r : ℕ) :
    high β p X r ^ p =
      ∫ σ, |gibbsAverage β (box (r-1)) X σ|^p ∂(freeCube β r).toMeasure :=
  Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

theorem high_one (β : ℝ) (X : Observable) (r : ℕ) :
    high β 1 X r = prediction β X r := by
  simpa only [pow_one,Detect.prediction] using high_pow β Nat.one_pos X r

theorem high_wall (hp : 0 < p) (hr : 0 < r) (hX : Continuous X) :
    high β p X r ^ p ≤ ∫ σ, |X σ|^p ∂(freeCube β r).toMeasure := by
  let F : Observable := fun σ => |X σ|^p
  have hF : Continuous F := hX.abs.pow _
  have hi := IsBoundedObservable.of_continuous hF
  rw [high_pow β hp,← wall_integral hr (hi.integrable (freeCube β r))]
  refine integral_mono
    ((IsBoundedObservable.of_continuous ((continuous_update _ hX).abs.pow p)).integrable _)
    ((IsBoundedObservable.of_continuous (continuous_update _ hF)).integrable _) fun σ => ?_
  let μ := wallKernel β r σ
  have hx : Integrable X μ := hX.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf : Integrable F μ := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs (f := X) (μ := μ)) p).trans ?_
  exact (convexOn_pow p).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
    (ae_of_all _ fun _ => abs_nonneg _) hx.abs hf

theorem high_le_one (hp : 0 < p) (hr : 0 < r) (hX : Continuous X) (h : ∀ σ, |X σ| ≤ 1) :
    high β p X r ≤ 1 := by
  refine le_of_pow_le_pow_left₀ hp.ne' zero_le_one ?_
  rw [one_pow]
  refine (high_wall hp hr hX).trans ?_
  have hq := integral_mono
    ((IsBoundedObservable.of_continuous (hX.abs.pow p)).integrable (freeCube β r))
    (integrable_const (1:ℝ)) fun σ => pow_le_one₀ (abs_nonneg _) (h σ)
  simpa using hq

theorem Strong.tested {N : ℝ} {l : Observable → ℝ} (h : Strong β p l r N)
    (hp : 0 < p) (hr : 0 < r) (hN : 0 ≤ N) : Tested l r N :=
  fun X hX hs hb => (h X hX hs).trans
    (mul_le_of_le_one_right hN (high_le_one hp hr hX hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
end

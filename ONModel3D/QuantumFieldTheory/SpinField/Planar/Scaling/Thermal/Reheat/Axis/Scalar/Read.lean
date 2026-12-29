module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Shell

/-! The actual stress two-point function is read in degree six
on the orbit. A single positive time gap detects whether its
joint spectrum vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Magnetic (length)
open NonGaussian.Harmonic.Pair (axisPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open scoped Topology

def kernel (A : FieldLaw 2 → ℝ) (Q : FieldLaw 2) (x : Point 2) : ℝ :=
  (length x ^ 6)⁻¹ * A (action (Real.log (length x)) Q)

variable {P Q : FieldLaw 2} {A : FieldLaw 2 → ℝ} {σ : Measure EnergyPoint}
    {B η : ℝ} {G : ℝ → ℝ}

theorem axis {r : ℝ} (hr : 0 ≤ r) :
    kernel A Q (axisPoint r) = (r^6)⁻¹ * A (action (Real.log r) Q) := by
  have he : length (axisPoint r) = r := by
    simp [length,axisPoint,hr]
  rw [kernel,he]

theorem radial (A : FieldLaw 2 → ℝ) (Q : FieldLaw 2) : Radial (kernel A Q) :=
  fun _ => (axis (norm_nonneg _)).symm

theorem read (h : Law (kernel A Q) σ) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) :
    (∫ z, Real.exp (-(1*z.1)) ∂σ) = A Q := by
  rw [h.laplace one_pos,axis zero_le_one,one_pow,inv_one,one_mul,Real.log_one,ho.action_zero hQ]

theorem nonneg (h : Law (kernel A Q) σ) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) : 0 ≤ A Q := by
  rw [← read h ho hQ]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

theorem zero_iff (h : Law (kernel A Q) σ) (ho : Orbit P G η)
    (hQ : Q ∈ Infrared.cluster P G) : A Q = 0 ↔ σ = 0 := by
  rw [← read h ho hQ]
  constructor
  · intro hz
    by_contra hn
    have : NeZero σ := ⟨hn⟩
    exact (integral_exp_pos (h.integrable one_pos)).ne' hz
  intro he
  simp [he]

theorem decay (h : Law (kernel A Q) σ) (hm : ∀ s, A (action s Q) ≤ B) :
    Tendsto (fun t => kernel A Q (axisPoint t)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => (t^6)⁻¹ * B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop (α := ℝ) (by decide : (6:ℕ) ≠ 0)).inv_tendsto_atTop.mul_const B)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
    rw [← h.laplace ht']
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht'
  rw [axis ht'.le]
  exact mul_le_mul_of_nonneg_left (hm _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end

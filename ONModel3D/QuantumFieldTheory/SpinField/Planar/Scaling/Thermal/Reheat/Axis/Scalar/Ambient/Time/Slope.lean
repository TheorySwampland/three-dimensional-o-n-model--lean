module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Level

/-! Right differences of the scalar Laplace packets converge with the squared energy weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time

open MeasureTheory Set Filter
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence.Radial (Form Shifts Plane primitive)
open Equator.Rigid.Special.Axis.Probe (Clock)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourierKernel)
open scoped Topology InnerProductSpace

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ}

def quotient (s t : ℝ) (z : EnergyPoint) : ℝ :=
  (t⁻¹ * (Real.exp (-(t*z.1))-1))^2 * Real.exp (-(2*s*z.1))

private theorem majorant (hσ : Law P σ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : EnergyPoint => z.1^2 * Real.exp (-(2*s*z.1))) σ := by
  have h := (hσ.integrable hs).const_mul (2/s^2)
  refine h.mono' (by fun_prop) ?_
  filter_upwards [hσ.cone] with z hz
  have h₀ : 0 ≤ z.1 := (abs_nonneg _).trans (hz 0)
  have h₃ := Real.pow_div_factorial_le_exp (s*z.1) (by positivity) 2
  have h₄ : z.1^2 ≤ 2/s^2 * Real.exp (s*z.1) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    norm_num [Nat.factorial] at h₃
    nlinarith only [h₃]
  rw [Real.norm_of_nonneg (by positivity)]
  have h₅ : Real.exp (-(2*s*z.1)) = Real.exp (-(s*z.1)) * Real.exp (-(s*z.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₆ : Real.exp (s*z.1) * Real.exp (-(s*z.1)) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  calc
    _ ≤ (2/s^2 * Real.exp (s*z.1)) * Real.exp (-(2*s*z.1)) :=
      mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le
    _ = 2/s^2 * Real.exp (-(s*z.1)) * (Real.exp (s*z.1) * Real.exp (-(s*z.1))) := by rw [h₅]; ring
    _ = _ := by rw [h₆,mul_one]

private theorem bounded {s t : ℝ} (ht : 0 < t) {z : EnergyPoint} (hz : 0 ≤ z.1) :
    ‖quotient s t z‖ ≤ z.1^2 * Real.exp (-(2*s*z.1)) := by
  have hn : Real.exp (-(t*z.1)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hd : |t⁻¹ * (Real.exp (-(t*z.1)) - 1)| ≤ z.1 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht),abs_of_nonpos (sub_nonpos.mpr hn),
      inv_mul_le_iff₀ ht]
    linarith only [Real.add_one_le_exp (-(t*z.1))]
  rw [quotient,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2

private theorem limit (s : ℝ) (z : EnergyPoint) :
    Tendsto (fun t => quotient s t z) (𝓝[>] (0:ℝ)) (𝓝 (z.1^2 * Real.exp (-(2*s*z.1)))) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-(t*z.1))) (-z.1) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const z.1).neg.exp)
  simpa only [quotient,zero_add,zero_mul,neg_zero,Real.exp_zero,smul_eq_mul,neg_sq] using
    (hd.tendsto_slope_zero_right.pow 2).mul_const (Real.exp (-(2*s*z.1)))

theorem laplace_limit (hσ : Law P σ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t => ∫ z, quotient s t z ∂σ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, z.1^2 * Real.exp (-(2*s*z.1)) ∂σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun t => ?_) ?_ (majorant hσ hs) (.of_forall (limit s))
  · unfold quotient
    fun_prop
  filter_upwards [self_mem_nhdsWithin] with t ht
  filter_upwards [hσ.cone] with z hz
  exact bounded ht ((abs_nonneg _).trans (hz 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time
end

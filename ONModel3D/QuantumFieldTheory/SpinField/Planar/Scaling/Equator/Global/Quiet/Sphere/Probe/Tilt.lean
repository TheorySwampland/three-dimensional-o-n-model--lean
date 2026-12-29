module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.State

/-! Test the cap average against the true exponential source.
Every center gives the same tilted first moment, so one compact
magnetic window reads the derivative of the spherical pressure. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}
    (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hm hΔ hz

theorem whole_square (T : ℝ) : MemLp (fun x => exp (T * whole hu x)) 2 μ.toMeasure := by
  have h := whole_laplace hu hm hΔ hz
  rw [memLp_two_iff_integrable_sq (h T).aestronglyMeasurable]
  simpa only [add_mul,exp_add,← sq] using h (T+T)

private theorem tilted_inner (T : ℝ) (Y : Lp ℝ 2 μ.toMeasure) :
    ⟪(whole_square hu hm hΔ hz T).toLp _,Y⟫_ℝ =
      ∫ x, Y x * exp (T * whole hu x) ∂μ.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(whole_square hu hm hΔ hz T).coeFn_toLp] with x hx
  rw [Real.inner_apply,hx,mul_comm]

private theorem tilted_joint (T : ℝ) (Y : Lp ℝ 2 μ.toMeasure) :
    ⟪(whole_square hu hm hΔ hz T).toLp _,Y⟫_ℝ =
      ∫ z, z.2 * exp (T * z.1) ∂joint (wholeLp hu hz) Y := by
  rw [tilted_inner hu hm hΔ hz,joint_integral _ _ (F := fun z => z.2 * exp (T*z.1)) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [whole_ae hu hz] with x hx
  rw [hx]

theorem tilted_patch (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ) (T s : ℝ) :
    (∫ a, weight 3 a) * (∫ x, patch hu s 0 x * exp (T * whole hu x) ∂μ.toMeasure) =
      capMass s * (∫ x, whole hu x * exp (T * whole hu x) ∂μ.toMeasure) := by
  let Y := (whole_square hu hm hΔ hz T).toLp _
  have he (a : Point 2) : ⟪Y,patch hu s a⟫_ℝ = ⟪Y,patch hu s 0⟫_ℝ := by
    dsimp only [Y]
    rw [tilted_joint hu hm hΔ hz,tilted_joint hu hm hΔ hz,patch_law hu hΔ hc hz s a]
  have hg : ⟪Y,wholeLp hu hz⟫_ℝ = ∫ x, whole hu x * exp (T * whole hu x) ∂μ.toMeasure := by
    refine (tilted_inner hu hm hΔ hz T _).trans (integral_congr_ae ?_)
    filter_upwards [whole_ae hu hz] with x hx
    rw [hx]
  rw [← hg,← real_inner_smul_right,← patch_mean hu hΔ hz s,
    ← integral_inner (integrable_patch hu hΔ s),← integral_mul_const]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [real_inner_smul_right,he]
  exact congrArg (weight 3 a * ·) (tilted_inner hu hm hΔ hz T _).symm

theorem patch_deriv (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ)
    (T : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (free hu) (((∫ a, weight 3 a) / capMass s) *
      ((∫ x, patch hu s 0 x * exp (T * whole hu x) ∂μ.toMeasure) / exp (free hu T))) T := by
  refine (free_deriv hu hm hΔ hz T).congr_deriv ?_
  rw [div_mul_div_comm,← div_div,tilted_patch hu hm hΔ hz hc T s,
    mul_div_cancel_left₀ _ (capMass_pos hs).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end

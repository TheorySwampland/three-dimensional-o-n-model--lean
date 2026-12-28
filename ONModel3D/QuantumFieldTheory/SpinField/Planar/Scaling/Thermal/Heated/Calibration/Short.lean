module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! Every short ray reads its actual critical kernel, including its
amplitude in the original probe normalization. The whole statement
is made separately for each realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Dose (OneArm Forest)
open QFTInfra.Foundation (Point)
open Reheat (kernel profile)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line line_of_scales)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {t Δ e r : ℝ} {X : Point 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem homogeneous (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hr : 0 < r) (hX : X ≠ 0) : r^(2*Δ) * kernel Q (r • X) = kernel Q X := by
  have hi := smul_ne_zero hr.ne' hX
  have hx := Collision.radius_pos (sub_ne_zero.mpr hX.symm)
  have he : radius (0 - r • X) = r * radius (0 - X) := by
    rw [show (0 : Point 2) - r • X = r • (0 - X) by rw [smul_sub,smul_zero]]
    exact Stress.Geometry.radius_smul hr.le _
  rw [pair Q hi,pair Q hX]
  erw [Equator.Rigid.radial hν hS hp hQ hi.symm,Equator.Rigid.radial hν hS hp hQ hX.symm,he,
    line_of_scales hν hS hp hQ hd _ (mul_pos hr hx),line_of_scales hν hS hp hQ hd _ hx,
    Real.mul_rpow hr.le hx.le,neg_mul,Real.rpow_neg hr.le]
  field_simp

variable (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M)
    (ht : 0 ≤ t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)

include hb hd ha hf ht h

theorem short (hX : X ≠ 0) :
    Tendsto (fun r : ℝ => r^(2*Δ) * kernel P (r • X)) (𝓝[>] 0) (𝓝 (kernel Q X)) := by
  let c := ‖X‖ + 1
  have hc : 0 < c := by unfold c; positivity
  let Y := c⁻¹ • X
  have hy : Y ≠ 0 := smul_ne_zero (inv_pos.mpr hc).ne' hX
  have hn : ‖Y‖ < 1 := by
    rw [show Y = c⁻¹ • X from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),
      inv_mul_lt_iff₀ hc,mul_one]
    exact lt_add_one _
  have ht' : Tendsto (fun r : ℝ => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hi.const_mul c,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hc hr
  have hl := (interior hν hS hp hb hd ha hf ht h hy hn).comp ht'
  have hw := hl.div_const (c^(2*Δ))
  have he := homogeneous hν hS hp h.cluster (hb.scales hν hp h.cluster hd) hc hy
  have hx : c • Y = X := smul_inv_smul₀ hc.ne' X
  rw [hx] at he
  rw [← he,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hc _).ne'] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [Function.comp_apply,mul_comm c r,mul_smul,hx,Real.mul_rpow hr.le hc.le]
  field_simp

theorem axial :
    Tendsto (fun r : ℝ => r^(2*Δ) * profile P r) (𝓝[>] 0) (𝓝 (profile Q 1)) := by
  refine (short hν hS hp hb hd ha hf ht h (axis_ne one_pos)).congr fun r => ?_
  have he : r • axisPoint 1 = axisPoint r := by
    funext j
    simp [axisPoint,Pi.single_apply]
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

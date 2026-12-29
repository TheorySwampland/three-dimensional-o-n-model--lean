module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
import Mathlib.Tactic.Ring

/-! Rescaling a centered dilation current cancels the cutoff derivative
scale and makes its work a reading on the fixed unit shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical hiding cutoff
open Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed.Gap.Visitor (cutoff cutoff_smooth unitShell compact_unitShell)
open Stress.Fixed.Gap.Visitor.Global (scaled scaled_smooth window window_apply window_one window_zero)
open scoped Topology

def blowUp (T : TwoTensor) (p : Point 2) (r : ℝ) : TwoTensor :=
  fun i j u => r^3 * T i j (p + r • u)

def density (T : TwoTensor) (u : Point 2) :=
  ∑ i, ∑ j, (u j * fderiv ℝ cutoff u (Rotation.axis i)) * T i j u

def shell (T : TwoTensor) := ∫ u in unitShell, density T u

private theorem scaled_derivative (p : Point 2) {r : ℝ} (hr : 0 < r) (u : Point 2) (i : Fin 3) :
    r * fderiv ℝ (scaled p r) (p + r • u) (Rotation.axis i) =
      fderiv ℝ cutoff u (Rotation.axis i) := by
  let H (z : Point 2) := p + r • z
  have hH : HasFDerivAt H (r • ContinuousLinearMap.id ℝ (Point 2)) u :=
    ((hasFDerivAt_id (𝕜 := ℝ) u).const_smul r).const_add p
  have he : scaled p r ∘ H = cutoff := by
    funext z
    simp only [Function.comp_apply, scaled, H, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hd := ((scaled_smooth p r).differentiable (by simp) (H u)).hasFDerivAt.comp u hH
  rw [he] at hd
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]

private theorem cutoff_deriv_off {u : Point 2} (hu : u ∉ unitShell) :
    fderiv ℝ cutoff u = 0 := by
  let g := window (r := 1) 0 one_pos
  have he : (⇑g : Point 2 → ℝ) = cutoff := by
    funext z
    simp [g, window_apply, scaled]
  have hlocal : ∃ c : ℝ, (⇑g : Point 2 → ℝ) =ᶠ[𝓝 u] (fun _ => c) := by
    by_cases hlow : radius u < 1
    · exact ⟨1, window_one (p := 0) one_pos (by simpa only [sub_zero] using hlow)⟩
    have hhigh : 2 < radius u := lt_of_not_ge fun h => hu ⟨not_lt.mp hlow, h⟩
    exact ⟨0, window_zero (p := 0) one_pos (by simpa only [sub_zero, mul_one] using hhigh)⟩
  obtain ⟨c, hc⟩ := hlocal
  rw [← he, hc.fderiv_eq, fderiv_const_apply]

theorem work_shell (T : TwoTensor) (p : Point 2) {r : ℝ} (hr : 0 < r) :
    work (contracted T p) (scaled p r) = shell (blowUp T p r) := by
  have hoff (u : Point 2) (hu : u ∉ unitShell) : density (blowUp T p r) u = 0 := by
    simp only [density, cutoff_deriv_off hu, zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [work, Stress.WardFlux.integral_scale_shift _ p hr, shell,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [current, contracted, density, blowUp, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp : (p + r • u) j - p j = r * u j := by
    change ((p + r • u) - p) j = _
    rw [add_sub_cancel_left]
    rfl
  rw [hp, ← scaled_derivative p hr u i]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

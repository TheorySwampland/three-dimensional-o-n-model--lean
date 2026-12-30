module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Inversion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
import Mathlib.Tactic.Ring

/-! The time and position variables of the exterior cap vary smoothly
away from the reflection plane. The tangent is the special conformal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open Critical QFTInfra.Foundation QFTInfra.CFT
open Planar.Stress.Geometry (radius_pos)
open Planar.Stress.Insertion.Radial (radius_smooth inv_ne inv_radius)
open Thermal.Exclusion.Delete.Exterior
open scoped ContDiff

variable {S : ℝ} {x : Point 2}

private theorem along_axis (S t : ℝ) : offset S t = ((1-t)/S) • axis 2 := by
  ext i
  by_cases hi : i = 2
  · subst i
    simp [offset, axis]
  · simp [offset, axis, Pi.single_eq_of_ne hi]

private theorem translate_smooth (S t : ℝ) (hx : x 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => inversion p.2 + offset S p.1) (t,x) := by
  have hn : x ≠ 0 := fun h => hx (congrFun h 0)
  have hi : ContDiffAt ℝ ∞ inversion x := UniqueCFT.Kelvin.inv_smooth hn
  refine (hi.comp (t,x) contDiffAt_snd).add ?_
  simp only [along_axis, div_eq_mul_inv]
  fun_prop

theorem transport_smooth (_hS : 0 < S) (hx : x 0 ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => Cap.transport S p.1 p.2) (t,x) := by
  have hi : ContDiffAt ℝ ∞ inversion (inversion x + offset S t) :=
    UniqueCFT.Kelvin.inv_smooth (shifted_ne S hx t)
  exact hi.comp (t,x) (translate_smooth S t hx)

theorem factor_smooth (Δ : ℝ) (_hS : 0 < S) (hx : x 0 ≠ 0) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Point 2 => factor Δ S p.1 p.2) (t,x) := by
  have hn : x ≠ 0 := fun h => hx (congrFun h 0)
  have hz := shifted_ne S hx t
  have hs (y : Point 2) (hy : y ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : Point 2 => radius z ^ (2 * -Δ)) y :=
    (radius_smooth hy).rpow_const_of_ne (radius_pos hy).ne'
  exact ((hs x hn).comp (t,x) contDiffAt_snd).mul
    ((hs _ hz).comp (t,x) (translate_smooth S t hx))

theorem translate_deriv (S : ℝ) (x : Point 2) (t : ℝ) :
    HasDerivAt (fun r => inversion x + offset S r) ((-S⁻¹) • axis 2) t := by
  simp only [along_axis]
  simpa only [neg_div,one_div] using
    ((((hasDerivAt_id' t).const_sub 1).div_const S).smul_const
      (axis (d := 2) 2)).const_add (inversion x)

private theorem inversion_axis {z : Point 2} (hz : z ≠ 0) :
    fderiv ℝ inversion z (axis 2) = bent 2 (inversion z) := by
  rw [inversion_fderiv hz, bent_eq (inv_ne hz), reflection_inversion hz, inv_radius hz, inv_pow]

theorem transport_deriv (_hS : 0 < S) (hx : x 0 ≠ 0) (t : ℝ) :
    HasDerivAt (fun r => Cap.transport S r x)
      (Shell.velocity S (Cap.transport S t x)) t := by
  have hz := shifted_ne S hx t
  have hi : ContDiffAt ℝ ∞ inversion (inversion x + offset S t) :=
    UniqueCFT.Kelvin.inv_smooth hz
  have hd := (hi.differentiableAt (by simp)).hasFDerivAt
  refine (hd.comp_hasDerivAt t (translate_deriv S x t)).congr_deriv ?_
  rw [map_smul, inversion_axis hz, bent, neg_smul, smul_neg, neg_neg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end

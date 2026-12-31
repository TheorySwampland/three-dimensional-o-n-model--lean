module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single translation derivative of the radial magnetic
density has zero mass, fourth-power pointwise cost and
first-power integrated absolute cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}

theorem partial_eq (ρ : ℝ) (i : Fin 3) (x : Point 2) :
    partialKernel ρ i x = ρ⁻¹^4 * axisDerivative i referenceKernel (ρ⁻¹ • x) := by
  have he : kernel ρ = fun y => ρ⁻¹^3 * referenceKernel (ρ⁻¹ • y) := by
    funext y
    change kernel ρ y = ρ⁻¹^3 * kernel 1 (ρ⁻¹ • y)
    rw [kernel,kernel,one_pow,one_mul,inv_one,one_smul,mul_inv,inv_pow]
    ring
  have hd := referenceKernel.differentiableAt.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ρ⁻¹)
  rw [partialKernel,he]
  erw [(hd.const_mul (ρ⁻¹^3)).fderiv]
  change ρ⁻¹^3 * fderiv ℝ referenceKernel (ρ⁻¹ • x)
    (ρ⁻¹ • (Pi.single i 1 : Point 2)) =
      ρ⁻¹^4 * fderiv ℝ referenceKernel (ρ⁻¹ • x) (Pi.single i 1)
  rw [map_smul,smul_eq_mul]
  ring

theorem partial_zero (hρ : 0 < ρ) (hy : ρ < ‖y‖) (i : Fin 3) :
    partialKernel ρ i y = 0 := by
  have he : kernel ρ =ᶠ[𝓝 y] fun _ => (0:ℝ) := by
    filter_upwards [(continuous_norm.tendsto y).eventually_const_lt hy] with t ht
    exact kernel_zero hρ ht.le
  rw [partialKernel,he.fderiv_eq,fderiv_const_apply,zero_apply]

theorem partial_integrable (hρ : 0 < ρ) (i : Fin 3) :
    Integrable (partialKernel ρ i) := by
  have hc : HasCompactSupport ⇑referenceKernel := kernel_compact one_pos
  have hf := (axisDerivative i referenceKernel).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compact_axisDerivative i hc)
  simp only [funext (partial_eq ρ i)]
  exact (hf.comp_smul (inv_pos.mpr hρ).ne').const_mul _

theorem partial_mass (ρ : ℝ) (i : Fin 3) : (∫ y, partialKernel ρ i y) = 0 := by
  have he (y : Point 2) : kernel ρ (-y) = kernel ρ y := by
    simp only [kernel,Sphere.flatWeight,smul_neg,Stress.Geometry.radius_neg]
  have ho (y : Point 2) : partialKernel ρ i (-y) = -partialKernel ρ i y := by
    have hd := ((kernel_smooth ρ).differentiable (by simp) (-y)).hasFDerivAt.comp y
      (hasFDerivAt_id (𝕜 := ℝ) y).neg
    have hz : kernel ρ ∘ (fun z => -z) = kernel ρ := funext he
    have hh := hd.fderiv
    change fderiv ℝ (kernel ρ ∘ (fun z => -z)) y = _ at hh
    rw [hz] at hh
    rw [partialKernel,partialKernel,hh]
    change _ = -fderiv ℝ (kernel ρ) (-y) (-(Pi.single i 1 : Point 2))
    rw [map_neg,neg_neg]
  have ht := integral_neg_eq_self (partialKernel ρ i) volume
  simp only [ho,integral_neg] at ht
  linarith

def unit (i : Fin 3) := axisDerivative i referenceKernel

def size (i : Fin 3) :=
  1 + SchwartzMap.seminorm ℝ 0 0 (unit i) + ∫ y, |unit i y|

theorem size_pos (i : Fin 3) : 0 < size i :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (apply_nonneg _ _))
    (integral_nonneg fun _ => abs_nonneg _)

theorem partial_bound (hρ : 0 < ρ) (i : Fin 3) (x : Point 2) :
    ρ^4 * |partialKernel ρ i x| ≤ size i := by
  rw [partial_eq,abs_mul,abs_of_pos (by positivity : 0 < ρ⁻¹^4),inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hρ.ne')]
  refine (Real.norm_eq_abs _).symm.le.trans ((SchwartzMap.norm_le_seminorm ℝ (unit i) _).trans ?_)
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _))

theorem partial_cost (hρ : 0 < ρ) (i : Fin 3) :
    (∫ y, |partialKernel ρ i y|) ≤ ρ⁻¹ * size i := by
  simp only [partial_eq,abs_mul,abs_of_pos (by positivity : 0 < ρ⁻¹^4),integral_const_mul]
  have he := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => |unit i y|) hρ.le
  rw [show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_eq_mul] at he
  change ρ⁻¹^4 * (∫ y, |unit i (ρ⁻¹ • y)|) ≤ _
  rw [he,← mul_assoc,show ρ⁻¹^4 * ρ^3 = ρ⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg zero_le_one (apply_nonneg _ _))) (inv_pos.mpr hρ).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Gradient
end

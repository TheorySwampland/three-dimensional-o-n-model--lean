module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Cell.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform differentiation of the translated density.
The zeroth, seventh and eighth orders suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Root (nearest shiftedCell measurableSet_shiftedCell measurable_nearest)
open Mesh.Root.Pulse.Cell (shifted_integral shifted_iff)
open scoped Topology ContDiff Convolution

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}
variable {a b : Spacing} {x : Point 2}

open Insertion (kernel kernel_smooth kernel_compact)
variable {ρ : ℝ}

def referenceKernel : RealTest :=
  (kernel_compact (by norm_num : (0:ℝ) < 1)).toSchwartzMap (kernel_smooth _)

theorem density_eq (hρ : 0 < ρ) (a : Spacing) (n : ℕ) (x : Point 2) :
    ⇑(density hρ a n x) = fun y => (ρ^3)⁻¹ • referenceKernel
      (ρ⁻¹ • (x-halfStep a) + (-(ρ⁻¹ * ratio a n)) • y) := by
  funext y
  have he : ρ⁻¹ • (x-halfStep a) + (-(ρ⁻¹ * ratio a n)) • y =
      ρ⁻¹ • (x - (ratio a n • y + halfStep a)) := by
    rw [neg_smul,← smul_smul,← smul_neg,← smul_add]
    congr 1
    abel
  rw [he]
  change kernel ρ _ = (ρ^3)⁻¹ * kernel 1 _
  rw [kernel,kernel,one_pow,one_mul,inv_one,one_smul,mul_inv]
  ring

theorem density_bound (hρ : 0 < ρ) (hu : ρ ≤ 1) (hq : ratio a n ≤ 1)
    (x : Point 2) {j : ℕ} (hj : j ≤ 8) (y : Point 2) :
    ‖iteratedFDeriv ℝ j (density hρ a n x) y‖ ≤
      ρ⁻¹^11 * SchwartzMap.seminorm ℝ 0 j referenceKernel := by
  let p := ρ⁻¹ • (x-halfStep a)
  let b := -(ρ⁻¹ * ratio a n)
  let g := fun z => referenceKernel (p+z)
  have hg : ContDiff ℝ j g := (referenceKernel.smooth _).comp (contDiff_const.add contDiff_id)
  have hd : ContDiff ℝ j (fun z : Point 2 => g (b • z)) := hg.comp (contDiff_const_smul _)
  have hb : ‖b‖ ≤ ρ⁻¹ := by
    have ht := ratio_pos a n
    rw [Real.norm_eq_abs,show b = -(ρ⁻¹ * ratio a n) by rfl,abs_neg,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hq
  have hf : ⇑(density hρ a n x) = fun z => (ρ^3)⁻¹ • g (b • z) := density_eq hρ a n x
  rw [hf,iteratedFDeriv_const_smul_apply' hd.contDiffAt,iteratedFDeriv_comp_const_smul b hg,
    norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (ρ^3)⁻¹),norm_pow,← inv_pow,
    ← mul_assoc]
  unfold g
  rw [iteratedFDeriv_comp_add_left]
  refine mul_le_mul ?_ (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ _ _ _)
    (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb j)
    (by positivity : 0 ≤ ρ⁻¹^3)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ ((one_le_inv₀ hρ).mpr hu) (by omega)

theorem mass_bound (hf : Near f) :
    Probe.mass f ≤ SchwartzMap.seminorm ℝ 0 0 f := by
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have he (y : Point 2) (hy : y ∉ Cell.cube) : |f y| = 0 := by
    rw [abs_eq_zero]
    by_contra h
    exact hy (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (hf _ (subset_tsupport _ h)).trans (by norm_num)))
  rw [Probe.mass,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Cell.cube) he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const Cell.compact_cube.measure_lt_top
    (C := C) ?_).trans_eq (by rw [Cell.cube_mass,mul_one])
  intro y _
  rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
  exact SchwartzMap.norm_le_seminorm ℝ f y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end

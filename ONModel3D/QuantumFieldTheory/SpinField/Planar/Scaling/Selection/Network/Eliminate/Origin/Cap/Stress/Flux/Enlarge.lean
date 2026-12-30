module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Shear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Special conformal work at the outer cutoff. A variable change
places the entire charge on the same unit annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Thermal.Exclusion.Delete.Exterior.Shell (velocity)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)

variable {d : ℝ} {y : Point 2}

def disc : ContDiffBump (0 : Point 2) := ⟨1,2,zero_lt_one,by norm_num⟩

def enlarge (d : ℝ) (x : Point 2) := disc (d⁻¹ • x)

theorem enlarge_smooth (d : ℝ) : ContDiff ℝ ∞ (enlarge d) :=
  disc.contDiff.comp (contDiff_id.const_smul _)

theorem enlarge_compact (hd : 0 < d) : HasCompactSupport (enlarge d) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 (d*2)) fun y hy => ?_
  refine image_eq_zero_of_notMem_tsupport (f := ⇑disc) ?_
  rw [disc.tsupport_eq,mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
    inv_mul_le_iff₀ hd]
  exact fun h => hy (mem_closedBall.mpr (by rw [dist_zero_right]; exact h))

theorem enlarge_one (hd : 0 < d) (hy : ‖y‖ < d) : enlarge d =ᶠ[𝓝 y] fun _ => 1 := by
  have h : d⁻¹ • y ∈ ball (0 : Point 2) 1 := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_lt_iff₀ hd,mul_one]
    exact hy
  have hc : Continuous (fun x : Point 2 => d⁻¹ • x) := by fun_prop
  exact (hc.tendsto y).eventually (disc.eventuallyEq_one_of_mem_ball h)

theorem enlarge_slope (hd : 0 < d) (hy : y ∈ tsupport (fderiv ℝ (enlarge d))) : d ≤ ‖y‖ := by
  by_contra! h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
  filter_upwards [(enlarge_one hd h).eventually_nhds] with u hu
  rw [Filter.EventuallyEq.fderiv_eq hu,fderiv_const_apply,Pi.zero_apply]

theorem enlarge_gradient (hd : 0 < d) (y : Point 2) (i : Fin 3) :
    fderiv ℝ (enlarge d) (d • y) (axis i) = d⁻¹ * fderiv ℝ disc y (axis i) := by
  have hs : ContDiff ℝ ∞ ⇑disc := disc.contDiff
  have hb : HasFDerivAt (fun x : Point 2 => d⁻¹ • x)
      (d⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) (d • y) :=
    (hasFDerivAt_id (𝕜 := ℝ) _).const_smul d⁻¹
  have he := (hs.differentiable (by simp) (d⁻¹ • (d • y))).hasFDerivAt.comp (d • y) hb
  change fderiv ℝ (⇑disc ∘ (fun x => d⁻¹ • x)) _ _ = _
  rw [he.fderiv,inv_smul_smul₀ hd.ne',ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul]

theorem velocity_scale (hd : 0 < d) (A : ℝ) (y : Point 2) (j : Fin 3) :
    velocity A (d • y) j = d^2 * velocity A y j := by
  simp only [velocity,Planar.Stress.WardFlux.specialField,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Planar.Stress.Geometry.radius_smul hd.le]
  ring

theorem charge_scale (hd : 0 < d) (H : Point 2 → Tensor) (A : ℝ) :
    charge H (velocity A) (enlarge d) =
      d^4 * ∫ y, density (fun u => H (d • u)) (velocity A) disc y := by
  let f (y : Point 2) := density H (velocity A) (enlarge d) (d • y)
  have he := Measure.integral_comp_inv_smul_of_nonneg volume f hd.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [f,smul_inv_smul₀ hd.ne',hdim,smul_eq_mul] at he
  refine he.trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [density,Finset.mul_sum,enlarge_gradient hd,velocity_scale hd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end

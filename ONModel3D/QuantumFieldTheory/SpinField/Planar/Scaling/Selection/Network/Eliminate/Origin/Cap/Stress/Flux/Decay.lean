module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Enlarge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A gain strictly above one makes the special conformal charge
on the outer cutoff converge to zero. -/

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

variable {d : ℝ} {H : Point 2 → Tensor}

def majorant (A : ℝ) (y : Point 2) : ℝ :=
  ∑ i, ∑ j, |fderiv ℝ disc y (axis i) * velocity A y j|

theorem majorant_integrable (A : ℝ) : Integrable (majorant A) := by
  have hs : ContDiff ℝ ∞ ⇑disc := disc.contDiff
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      ((continuous_apply j).comp (velocity_smooth A).continuous))).abs
  · refine HasCompactSupport.intro (disc.hasCompactSupport.fderiv ℝ).isCompact fun y hy => ?_
    simp [majorant,image_eq_zero_of_notMem_tsupport hy]

theorem annulus_bound (hd : 0 < d) (A B : ℝ)
    (h : ∀ y : Point 2, d ≤ ‖y‖ → ∀ i j, |H y i j| ≤ B) (y : Point 2) :
    ‖density (fun u => H (d • u)) (velocity A) disc y‖ ≤ B * majorant A y := by
  by_cases hy : ‖y‖ < 1
  · have he : fderiv ℝ disc y = 0 := by
      have ho : ⇑disc =ᶠ[𝓝 y] fun _ => 1 :=
        disc.eventuallyEq_one_of_mem_ball (mem_ball.mpr (by rw [dist_zero_right]; exact hy))
      rw [ho.fderiv_eq,fderiv_const_apply]
    simp [density,majorant,he]
  have hh : d ≤ ‖d • y‖ := by
    rw [norm_smul,Real.norm_of_nonneg hd.le]
    exact le_mul_of_one_le_right hd.le (not_lt.mp hy)
  rw [Real.norm_eq_abs]
  simp only [density,majorant,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h _ hh i j) (abs_nonneg _)

theorem charge_bound (hd : 0 < d) (A B : ℝ)
    (h : ∀ y : Point 2, d ≤ ‖y‖ → ∀ i j, |H y i j| ≤ B) :
    ‖charge H (velocity A) (enlarge d)‖ ≤ d^4 * (B * ∫ y, majorant A y) := by
  rw [charge_scale hd,norm_mul,Real.norm_of_nonneg (pow_nonneg hd.le _),← integral_const_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((majorant_integrable A).const_mul B)
    (.of_forall (annulus_bound hd A B h))) (pow_nonneg hd.le _)

def Decays (H : Point 2 → Tensor) : Prop :=
  ∃ D g : ℝ, 0 ≤ D ∧ 1 < g ∧ ∀ᶠ d : ℝ in atTop, ∀ y : Point 2, d ≤ ‖y‖ →
    ∀ i j, |H y i j| ≤ D * d^(-g) * d^(-(3:ℝ))

theorem Decays.limit (h : Decays H) (A : ℝ) :
    Tendsto (fun d => charge H (velocity A) (enlarge d)) atTop (𝓝 0) := by
  obtain ⟨D,g,_,hg,ht⟩ := h
  have hd := (tendsto_rpow_neg_atTop (sub_pos.mpr hg)).const_mul (D * ∫ y, majorant A y)
  rw [mul_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with d h₁ h₂
  refine (charge_bound h₂ A _ h₁).trans_eq ?_
  rw [show -(g-1) = 4 + -g + -(3:ℝ) by ring,Real.rpow_add h₂,Real.rpow_add h₂,Real.rpow_ofNat]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end

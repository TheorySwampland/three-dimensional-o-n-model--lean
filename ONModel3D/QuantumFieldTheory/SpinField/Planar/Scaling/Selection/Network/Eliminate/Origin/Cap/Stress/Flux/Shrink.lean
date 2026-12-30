module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.AnchorBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A cutoff in physical coordinates obtained by shrinking the fixed
collar, and an exact change of variables in its flux. -/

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

variable {n : ℕ} {R₀ R d : ℝ} {x y v : Point 2} {z : Config 2 n}

/-- Passage back to the unit frame. -/
def back (x : Point 2) (d : ℝ) (y : Point 2) := base + d⁻¹ • (y-x)

def shrink (x : Point 2) (d : ℝ) := ⇑collar ∘ back x d

theorem back_frame (x : Point 2) (hd : 0 < d) (y : Point 2) : back x d (frameMap x d y) = y := by
  rw [back,frameMap,add_sub_cancel_left,inv_smul_smul₀ hd.ne',add_sub_cancel]

theorem back_continuous (x : Point 2) (d : ℝ) : Continuous (back x d) := by
  unfold back
  fun_prop

theorem shrink_smooth (x : Point 2) (d : ℝ) : ContDiff ℝ ∞ (shrink x d) := by
  exact collar.contDiff.comp (by unfold back; fun_prop)

theorem shrink_support (x : Point 2) (hd : 0 < d) : tsupport (shrink x d) ⊆ closedBall x (d*(unit/512)) := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  have hm : back x d y ∈ tsupport ⇑collar := subset_tsupport _ hy
  rw [collar.tsupport_eq,mem_closedBall,back,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd] at hm
  rw [mem_closedBall,dist_eq_norm]
  exact hm

theorem shrink_one (x : Point 2) (hd : 0 < d) (hv : dist v base ≤ reach) :
    shrink x d =ᶠ[𝓝 (frameMap x d v)] fun _ => 1 := by
  have h₁ : dist v base < unit/1024 := by
    unfold reach at hv
    linarith only [unit_pos,hv]
  have h₂ := (back_continuous x d).tendsto (frameMap x d v)
  rw [back_frame _ hd] at h₂
  exact h₂.eventually (collar_inside h₁)

theorem shrink_screen (h : Clearing R₀ x z R) (hd : 0 < d) (hd' : 2*d < R) (hv : dist v base ≤ reach) :
    Screen R₀ (frameMap x d v) z (shrink x d) := by
  refine ⟨shrink_smooth _ _,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (shrink_support x hd),fun y hy => h.free ?_,shrink_one x hd hv⟩
  have hu : unit/512 ≤ 1 := by unfold unit; norm_num
  exact closedBall_subset_closedBall ((mul_le_of_le_one_right hd.le hu).trans
    (by linarith only [hd,hd'])) (shrink_support x hd hy)

theorem shrink_gradient (x : Point 2) (hd : 0 < d) (y : Point 2) (i : Fin 3) :
    d * fderiv ℝ (shrink x d) (frameMap x d y) (axis i) = fderiv ℝ collar y (axis i) := by
  have hc := (show ContDiff ℝ ∞ ⇑collar from collar.contDiff).differentiable (by simp)
  have hb : HasFDerivAt (back x d) (d⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) (frameMap x d y) :=
    (((hasFDerivAt_id (𝕜 := ℝ) _).sub_const x).const_smul d⁻¹).const_add base
  have he := (hc (back x d (frameMap x d y))).hasFDerivAt.comp (frameMap x d y) hb
  rw [shrink,he.fderiv,back_frame x hd,ContinuousLinearMap.comp_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,mul_inv_cancel_left₀ hd.ne']

theorem frame_integral (x : Point 2) (hd : 0 < d) (f : Point 2 → ℝ) :
    (∫ y, f y) = d^3 * ∫ y, f (frameMap x d y) := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume (fun y => f (frameMap x d y)) hd.le
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have hh (y : Point 2) : frameMap x d (d⁻¹ • y) = y + (x - d • base) := by
    rw [frameMap_add,smul_inv_smul₀ hd.ne']
  simp only [hh,integral_add_right_eq_self,hdim,smul_eq_mul] at he
  exact he

theorem charge_frame (x : Point 2) (hd : 0 < d) (H : Point 2 → Tensor) (V : Point 2 → Point 2) :
    d * charge H V (shrink x d) =
      d^3 * ∫ y in shell, ∑ i, ∑ j, (fderiv ℝ collar y (axis i) * V (frameMap x d y) j) * H (frameMap x d y) i j := by
  rw [charge,← integral_const_mul,frame_integral x hd,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [collar_gradient hy])]
  refine congrArg (d^3 * ·) (integral_congr_ae (.of_forall fun y => ?_))
  simp only [density,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,← mul_assoc,shrink_gradient x hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end

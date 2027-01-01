module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Crop

/-! The bulk update only pays for retained sites, and the discarded integral vanishes on all tests carried by those sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal
open Network.Volume (Space)

variable {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

variable (hb : Bulk.Size F u r b) (hE : MeasurableSet E) (e : Bulk.Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Bulk.Law F T u r b η (x y))
    (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem agree : EqualOn Y (Bulk.bare hb hE e hs h hw hK X)
    (Bulk.bare hb (measured r Y hE) e hs h hw hK X) := by
  intro a ha _ n w f hf
  rw [Bulk.kernel_eval hb hE e hs h hw hK ha,
    Bulk.kernel_eval hb (measured r Y hE) e hs h hw hK ha]
  refine setIntegral_congr_fun (Acceleration.Start.Local.region_measurable ..) fun y hy => ?_
  rw [cropped]
  by_cases hY : y ∈ region r Y
  · rw [Set.indicator_of_mem hY]
  have ht : Shell.test f (site r y) = 0 := by
    apply Table.ext
    intro v
    rw [Shell.test,N.pre_apply]
    exact hf _ hy hY
  rw [Bulk.placed,ht,map_zero]
  change _ * (0:ℝ) = _ * (0:ℝ)
  rw [mul_zero,mul_zero]

theorem cost_bulk (hYX : Y ⊆ X) :
    Small Y (Bulk.bare hb (measured r Y hE) e hs h hw hK X) := by
  intro a j w
  let d := Shell.adjust η a
  have hn := (Bulk.law_coeff e hs h j).normal
  have hu : ‖(Bulk.bare hb (measured r Y hE) e hs h hw hK X).run a j w‖ ≤
      ‖e.z j‖ * ∫ y in region r X, |Bulk.weight F T b d (crop r Y E) w.val y| :=
    (Bulk.channel hn T b d w).push.le_of_opNorm_le_of_le
      (Bulk.channel hn T b d w).bound
      (N.norm_integralForm_le (Bulk.integrable hb T d (measured r Y hE) w.val X))
  rw [cost_crop hYX] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left (Bulk.total hb T d hE w.val Y)
    (norm_nonneg _)).trans ?_)
  rw [mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Bulk.cost_bound hb T e j) (budget_nonneg ..)

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end

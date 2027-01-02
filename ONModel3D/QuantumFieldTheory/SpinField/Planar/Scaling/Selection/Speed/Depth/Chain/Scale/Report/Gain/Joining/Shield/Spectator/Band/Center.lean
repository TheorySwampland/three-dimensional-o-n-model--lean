module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Agree

/-! Redistribute the previously computed response of one fresh letter over its central region. This action is linear and natural in every permitted width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}
open Acceleration.Start.Local (site site_measurable)
variable {T : Tuning κ} {b : ℝ} {η : Wide} {y : Network.Volume.Space}
    {S : Set Network.Volume.Space} {B : Kernel}

def center (F : Frame κ) (u r : ℝ) (i : Site) (θ : Wide)
    (hS : MeasurableSet S) (d : ℝ) : Space F u r {i} →L[ℝ] Kernel :=
  (ContinuousLinearMap.compL ℝ _ _ _
      ((restrict r i hS).comp (distribute F d))).comp (attach F u r i true θ)

theorem center_norm (hS : MeasurableSet S) (d : ℝ) :
    ‖center F u r i θ hS d‖ ≤ 2^3 * eraseCost F * |d| := by
  have hp := eraseCost_pos F
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro m
  let L := (restrict r i hS).comp (distribute F d)
  have hl : ‖L‖ ≤ 2^3 * eraseCost F * |d| :=
    ((restrict r i hS).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (restrict_norm hS)).trans (distribute_norm ..))
  exact (L.opNorm_comp_le (attach F u r i true θ m)).trans
    (mul_le_mul hl (adjoint_norm _ _ _) (norm_nonneg _) (by positivity))

theorem center_value (hS : MeasurableSet S) (d : ℝ) (m : Space F u r {i})
    (f : Table.Map Flow.Family) :
    center F u r i θ hS d m f (Bulk.point F T b a w y) =
      if site r y = i ∧ y ∈ S then
        share F d (Bulk.point F T b a w y) * attach F u r i true θ m f (a,w)
      else 0 :=
  restrict_value hS (distribute F d (attach F u r i true θ m f))

theorem center_law (hS : MeasurableSet S) (d : ℝ) (m : Space F u r {i}) :
    Law F T u r b η θ (center F u r i θ hS d m) := by
  refine ⟨((restrict_normal hS).comp (distribute_normal F d)).comp
    (attach_normal (first := true) (χ := θ) m),?_⟩
  intro w X y hw hy a a' ha ha' hh f g he
  rw [center_value,center_value]
  by_cases h : site r y = i ∧ y ∈ S
  · rw [ite_eq_left h,ite_eq_left h,share_balance,share_balance]
    have hi : i ∈ insert (site r y) X := by
      rw [h.1]
      exact Finset.mem_insert_self _ _
    have hz := hw.enlarge le_rfl (Finset.subset_insert (site r y) X)
    exact congrArg (min (Bulk.ball F T b w y).2.val 2 ^ 3 * d * ·)
      (attach_agree (first := true) m hz le_rfl hi hh f g he)
  rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end

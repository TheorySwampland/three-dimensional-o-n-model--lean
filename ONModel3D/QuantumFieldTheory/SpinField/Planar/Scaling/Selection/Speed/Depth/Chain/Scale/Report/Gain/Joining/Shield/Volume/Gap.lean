module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Valid

/-! The cap for a new bulk site is smaller than its distance to every protected ball on a separated component, even when the two radii differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site region cap)
open Acceleration.Start.Transfer.Bulk (Size)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r b d K : ℝ} {X Y U : Finset Site}
    {w z v : Flow.Family} {i : Item} {y : Space}

theorem remote (h : Precision.Circuit.Board.RoomFor r u d u X Y U) (hv : Carrier F d r Y v) :
    Remote F u r X v := by
  intro x hx i hi
  obtain ⟨j,rfl⟩ := mem_nodes.mp hi
  obtain ⟨z,hz,he⟩ := hv.2.2 j
  have ht := dist_triangle (r • embed x) (v.2 j).center (r • embed z)
  rw [dist_comm (r • embed x) (v.2 j).center] at ht
  simp only [dist_eq_norm] at ht
  linarith only [ht,he,h.gap x hx z hz]

theorem gap (hb : Size F u r b) (hv : Remote F u r X v)
    (hy : y ∈ region r X) (hi : i ∈ nodes v) :
    F.protect * b + F.protect * i.last F.ratio.val <
      QFTInfra.Foundation.radius (WithLp.ofLp y - i.center) := by
  have hx := hv _ (show site r y ∈ X from hy) _ hi
  have ht := norm_sub_le_norm_sub_add_norm_sub i.center (WithLp.ofLp y) (r • embed (site r y))
  rw [norm_sub_rev i.center (WithLp.ofLp y)] at ht
  exact lt_of_lt_of_le (by linarith only [ht,hx,Local.site_near hb.spacing y,hb.room])
    (Current.Multiple.norm_le_radius _)

theorem far (hf : Fit F) (hb : Size F u r b) (hv : Remote F u r X v)
    (hy : y ∈ region r X) (hi : i ∈ nodes v) :
    b < QFTInfra.Foundation.radius (WithLp.ofLp y - i.center) ∧
    i.first < QFTInfra.Foundation.radius (WithLp.ofLp y - i.center) := by
  have hg := gap hb hv hy hi
  have h₁ := le_mul_of_one_le_left hb.positive.le hf.one
  have h₂ := (i.first_le F.ratio_ge).trans
    (le_mul_of_one_le_left (i.last_pos F.ratio_ge).le hf.one)
  constructor <;> linarith only [hg,h₁,h₂,hb.positive,i.first_pos]

theorem pit_le (F : Frame κ) (T : Tuning κ) (i : Item) :
    F.pit T (i.center,i.scaleOf) ≤ i.first := by
  change (F.finer (T.core+T.hollow)).val * i.first ≤ i.first
  exact mul_le_of_le_one_left i.first_pos.le (inv_le_one_of_one_le₀
    (one_le_pow₀ F.period_gt.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Region
end

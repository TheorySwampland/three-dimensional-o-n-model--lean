module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Display
import Mathlib.Tactic.Linarith

/-! The old and fresh carriers fit in the enlarged region. The inner and outer portions have enough clearance to be evaluated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Network.Volume (Space)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer.Bulk (Size)
open Acceleration.Start.Local (site region cap tone)
open Trace.Component (Remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u r v b K : ℝ} {X U : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family} {y : Space}
open Network.Flow.Room (of_fit tag)
open Trace.Component.Diamond (Gate Ready Natural)
open Transfer (openValue Values)
variable {q : Flow.Sphere} {n : ℕ} {W V : Values} {s : ℝ}
    {o' : Flow.Family}
open Trace.Component.Diamond (order selected drop_added inside_same outside_added)
open Passage (SiteInput)
open Transfer (localValue)
open Trace.Component (points)
open Trace.Component.Region (domain_iff cap_lower pit_le)
open Transfer.Bulk (ball display)
variable {Q : Site → Values}

open Precision.Circuit.Board (RoomFor)

theorem partition (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hi : i ∉ X) (hX : X ⊆ U) (hi' : i ∈ U) : RoomFor r u v u X {i} U := by
  refine ⟨hX,singleton_subset_iff.mpr hi',le_rfl,by linarith only [hu,hg],?_⟩
  intro x hx y hy
  rw [mem_singleton.mp hy,← smul_sub,norm_smul_of_nonneg hr.le]
  exact hg.le.trans (le_mul_of_one_le_right hr.le
    (Acceleration.Start.spacing (show x ≠ i from fun h => hi (h ▸ hx))))

theorem together (h : RoomFor r u v u X {i} U)
    (hw : Carrier F u r X w) (hp : Carrier F v r {i} p) :
    Carrier F u r U (Flow.join w p) :=
  Acceleration.Support.joined (hw.enlarge h.left h.fst) (hp.enlarge h.right h.snd)
    (h.free ⟨w,hw⟩ ⟨p,hp⟩)

theorem inner_distance (h : Moat F r u v i w) (hg : u+v < r)
    (hgap : F.protect*b ≤ margin r u v) (hy : y ∈ core r u v i) : Distant F b y w := by
  intro j hj
  linarith only [hgap,h.gap hy hj,margin_pos hg]

theorem outer_distance (hp : Carrier F v r {i} p) (hg : u+v < r)
    (hgap : F.protect*b ≤ margin r u v) (hy : y ∉ core r u v i) : Distant F b y p := by
  intro j hj
  linarith only [hgap,edge_gap hp hy hj,margin_pos hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Location
import Mathlib.Tactic.Linarith

/-! Use the final spherical scale of the native leg. The eligible region
may be any measurable subset of its protected ball. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Network Network.Flow
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution (entry inventory reorder_of_inventory)

open Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {v : Graph} {a b : Fin v.word.1} {x : Atlas.Space}
    {d : Item × Atlas.Space → Set Atlas.Space} {D B : ℝ}


def reach (B : ℝ) (e : Item × Atlas.Space) := Atlas.unit e.1.center * e.1.last B

def enclosure (D B : ℝ) (e : Item × Atlas.Space) :=
  Metric.closedBall (native e) (D*reach B e)

theorem reach_entry (B : ℝ) (v : Graph) (a : Fin v.word.1) :
    reach B (entry v a) = v.finalScale B a := rfl

theorem measurable_reach (B : ℝ) : Measurable (reach B) := by
  have hu : Measurable (fun a : Item × Atlas.Space => a.1.center) :=
    Item.measurable_center.comp measurable_fst
  have hl : Measurable (fun a : Item × Atlas.Space => a.1.last B) :=
    (Item.measurable_last B).comp measurable_fst
  exact (Atlas.unit_smooth.continuous.measurable.comp hu).mul hl

theorem measurable_enclosure (D B : ℝ) :
    MeasurableSet {z : (Item × Atlas.Space) × Atlas.Space | z.2 ∈ enclosure D B z.1} :=
  measurableSet_le (measurable_snd.dist (measurable_native.comp measurable_fst))
    (((measurable_reach B).comp measurable_fst).const_mul D)

def Sheltered (D B : ℝ) (d : Item × Atlas.Space → Set Atlas.Space) (v : Graph) :=
  ∀ a, d (entry v a) ⊆ enclosure D B (entry v a)

theorem Sheltered.bound (h : Sheltered D B d v) (ha : x ∈ d (entry v a)) :
    dist x (v.point a) ≤ D*v.finalScale B a :=
  Metric.mem_closedBall.mp (h a ha)

theorem sheltered_enclosure (hB : 1 ≤ B) {L : ℝ} (hl : L ≤ D) (v : Graph) :
    Sheltered D B (enclosure L B) v := by
  intro a
  exact Metric.closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right hl (Graph.final_pos (g := v) hB a).le)

theorem Sheltered.contained (h : Sheltered M.guard F.ratio.val d v) : Contained M d v := by
  intro a z hz
  have h₀ := h.bound (a := a) hz
  linarith only [h₀,dist_nonneg (x := z) (y := v.point a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end

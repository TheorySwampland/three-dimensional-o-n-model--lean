module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Support

/-! On a fixed coefficient the unvisited tensor has a fixed index set. Both the active domain and its enlarged receiver contain every resulting graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (price_stack)
open Acceleration.Support (Space Carrier Fiber)
open Acceleration.Start.Local (clip measurable_clip)
open Translation.Reversal.Monomial
  (Frozen frozen frozenPrice frozenPrice_pos join join_measurable join_carrier unassigned)
open scoped Classical

variable {κ Z : Type} {F : Frame κ}
    {V X W Y M : Finset Site} {u v r u₁ : ℝ} {η a χ : Wide}

set_option maxHeartbeats 1000000

namespace Entry

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

variable (p : ↥V → Z) (ha : η.val ≤ a.val) (hχ : η.val ≤ χ.val)

def names (V W : Finset Site) : Finset ↥V := univ.filter fun i => i.val ∈ W

theorem names_eq {x : Front} (h : OnBoard W x) : x.1.seen = names V W := by
  ext i
  simp only [names,mem_filter,mem_univ,true_and]
  exact (h.2.2 i).symm

theorem missing {x : Front} (h : OnBoard W x) :
    Disjoint W (unassigned V (names V W)) := by
  rw [← names_eq h]
  exact h.2.1

theorem joint {x : Front} (h : OnBoard W x)
    (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r) (h₁ : u ≤ u₁)
    (hs : V ∪ W ⊆ M) (y : Frozen F v r (unassigned V (names V W))) :
    Carrier F u₁ r M (Translation.Reversal.Monomial.join x.2.val y) := by
  have hh : W ∪ unassigned V (names V W) ⊆ M :=
    (union_subset subset_union_right (sdiff_subset.trans subset_union_left)).trans hs
  exact (join_carrier hr hu hg (missing h) hh h.1 y).enlarge h₁ Subset.rfl

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end

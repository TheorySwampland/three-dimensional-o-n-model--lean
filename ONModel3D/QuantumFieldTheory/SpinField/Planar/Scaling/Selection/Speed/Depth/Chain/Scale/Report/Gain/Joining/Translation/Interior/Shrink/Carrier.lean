module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Tuple
import Mathlib.Tactic.Linarith

/-! Strict separation of every unactivated word supplies the full joined carrier, including adjacent cells and the empty carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space Carrier unit tensor joined stacked)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (stack measurable_stack)
open Letter.Period.Magnetic.Initial.Place (stack_mem)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site}
    {w : Flow.Family} {χ : Wide}

set_option maxHeartbeats 800000

open Precision.Circuit.Board (RoomFor)

theorem free_rooms (hr : 0 < r) (hg : u+v ≤ r) (hd : Disjoint Y V)
    (x : Fiber G u r Y) (y : Fiber G v r V) :
    FreePair G.protect G.ratio.val x.val y.val := by
  have h : RoomFor r u v (max u v) Y V (Y∪V) := by
    refine ⟨subset_union_left,subset_union_right,le_max_left ..,le_max_right ..,?_⟩
    intro i hi j hj
    rw [← smul_sub,norm_smul_of_nonneg hr.le]
    exact hg.trans (le_mul_of_one_le_right hr.le (Acceleration.Start.spacing
      (fun he => disjoint_left.mp hd hi (he.symm ▸ hj))))
  exact h.free x y

theorem frozen_carrier (hr : 0 < r) (hv : v+v ≤ r) (y : Frozen G v r V) :
    Carrier G v r V (stack fun i => (y i).val) := by
  refine stacked (fun i => (y i).property.enlarge le_rfl
    (singleton_subset_iff.mpr (V.equivFin.symm i).property)) ?_
  intro i j hij
  refine free_rooms hr hv ?_ (y i) (y j)
  exact disjoint_singleton.mpr (fun h => hij (V.equivFin.symm.injective (Subtype.ext h)))

theorem join_carrier (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r) (hd : Disjoint Y V)
    (hs : Y ∪ V ⊆ X) (hw : Carrier G u r Y w) (y : Frozen G v r V) :
    Carrier G u r X (join w y) := by
  have h := frozen_carrier hr (by linarith only [hu,hg]) y
  refine joined (hw.enlarge le_rfl (subset_union_left.trans hs))
    (h.enlarge (by linarith only [hu,hg]) (subset_union_right.trans hs)) ?_
  exact free_rooms hr hg.le hd ⟨w,hw⟩ ⟨_,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

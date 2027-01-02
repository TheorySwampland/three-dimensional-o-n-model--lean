module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Removed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Raw
import Mathlib.Tactic.Linarith

/-! Moving a specified pin into the active chart preserves the true physical reading. No order of the other slots appears after evaluation. -/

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

open Function (update_self update_of_ne)
open Acceleration.Support (point)
open Letter.Period.Magnetic.Initial (Tested)

variable {J : Finset ↥V}
    {x : ∀ i : ↥V, Space G v r {i.val}}

local notation "V₀" => unassigned V J

open Letter.Period.Magnetic.Initial.Place (Invariant)
open Letter.Period.Magnetic.Placement (empty)
open Letter.Period.Magnetic.Recovery.Full (empty_join)
open Translation.Reversal.Direct.Joint (same_nodes)

variable (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {B : Flow.Family → ℝ} (hB : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant G B)
    {i : ↥V} (b : Fiber G v r {i.val})
    {T : Table.Map (Frozen G v r V)}
    {S : Table.Map (Frozen G v r (unassigned V {i}))}
    (hT : ∀ y, frozenPrice χ y * T y = B (join empty y))
    (hS : ∀ y, frozenPrice χ y * S y = B (join b.val y))

theorem free_cell (i : ↥V) : Disjoint ({i.val} : Finset Site) (unassigned V {i}) := by
  rw [disjoint_singleton_left]
  intro h
  exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_singleton_self _,rfl⟩)

include hr hu hg hV hB hT hS in
theorem detach :
    N.eval _ (frozen (Function.update x i (point χ b))) T = N.eval _ (frozen (unfilled {i} x)) S := by
  refine erase_pair χ i b T S fun z hz => ?_
  rw [hT,hS]
  have h₁ := join_carrier hr hu hg (disjoint_empty_left _)
    (union_subset (empty_subset _) hV) (unit G u r ∅).property (frozenOrder z)
  have h₂ := join_carrier hr hu hg (free_cell i)
    (union_subset (singleton_subset_iff.mpr (hV i.property)) (sdiff_subset.trans hV))
    (b.property.enlarge (by linarith only [hg,hu] : v ≤ u) Subset.rfl) (frozenOrder (rest {i} z))
  refine same_nodes hB ⟨h₁.1,h₁.2.1⟩ ⟨h₂.1,h₂.2.1⟩ ?_
  have he := erase_nodes empty z i
  rw [hz,empty_join] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

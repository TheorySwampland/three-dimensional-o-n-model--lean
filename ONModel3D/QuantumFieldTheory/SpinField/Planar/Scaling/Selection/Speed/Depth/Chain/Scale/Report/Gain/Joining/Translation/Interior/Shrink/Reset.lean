module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Detach

/-! Before the first activation, restricting to the remaining letters changes their enumeration only. This remains true in the presence of a disjoint active graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow
open Acceleration.Support (Space Carrier unit)
open Letter.Period.Magnetic (N)
open Translation.Reversal.Direct.Joint (same_nodes)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site} {χ : Wide}
    {w : Flow.Family} {x : ∀ i : ↥V, Space G v r {i.val}}

set_option maxHeartbeats 800000

theorem reset_pair (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hd : Disjoint Y V) (hs : Y ∪ V ⊆ X) (hw : Carrier G u r Y w)
    {B : Flow.Family → ℝ} (hB : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant G B)
    {T : Table.Map (Frozen G v r V)} {S : Table.Map (Frozen G v r (unassigned V ∅))}
    (hT : ∀ y, frozenPrice χ y * T y = B (join w y))
    (hS : ∀ y, frozenPrice χ y * S y = B (join w y)) :
    N.eval _ (frozen x) T = N.eval _ (frozen (unfilled ∅ x)) S := by
  refine trimmed χ ∅ T S (fun i => unit G v r {i.val}) ?_
    (fun _ h => (notMem_empty _ h).elim)
  intro z _
  rw [hT,hS]
  have h₁ := join_carrier hr hu hg hd hs hw (frozenOrder z)
  have h₂ := join_carrier hr hu hg (hd.mono_right sdiff_subset)
    ((union_subset_union Subset.rfl sdiff_subset).trans hs) hw (frozenOrder (rest ∅ z))
  exact same_nodes hB ⟨h₁.1,h₁.2.1⟩ ⟨h₂.1,h₂.2.1⟩ (initial_nodes w z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

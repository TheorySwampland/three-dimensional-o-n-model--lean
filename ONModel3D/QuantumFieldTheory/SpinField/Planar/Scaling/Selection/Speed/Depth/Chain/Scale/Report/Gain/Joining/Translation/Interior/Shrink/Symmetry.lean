module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Shrink.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! On every sampled real chart the empty seen set restricts the whole tuple by a harmless permutation. The paired table need only be symmetric at the actual sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Network Network.Flow
open Acceleration.Support (Carrier Space Fiber unit)
open Letter.Period.Magnetic (N)
open Direct.Stack (Symmetric)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {V Y X : Finset Site} {β χ : Wide}
    {w : Fiber G u r X} {x : ∀ i : ↥V, Space G v r {i.val}}

set_option maxHeartbeats 900000

theorem symmetric_reset (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hd : Disjoint Y V) (hs : Y ∪ V ⊆ X) (hw : Carrier G u r Y w.val)
    (hβ : β.val ≤ χ.val) {T : Table.Map (Fiber G u r X)} (hT : Symmetric β T) :
    N.eval _ (frozen x) (frozenLift V v hβ w T) =
      N.eval _ (frozen (unfilled ∅ x)) (frozenLift (unassigned V ∅) v hβ w T) := by
  refine trimmed χ ∅ _ _ (fun i => unit G v r {i.val}) ?_
    (fun _ h => (notMem_empty _ h).elim)
  intro z _
  have h₁ := join_carrier hr hu hg hd hs hw (frozenOrder z)
  have h₂ := join_carrier hr hu hg (hd.mono_right sdiff_subset)
    ((union_subset_union Subset.rfl sdiff_subset).trans hs) hw (frozenOrder (rest ∅ z))
  exact (frozenLift_apply hβ w T (frozenOrder z) h₁).trans
    ((hT ⟨_,h₁⟩ ⟨_,h₂⟩ (initial_nodes w.val z)).trans
      (frozenLift_apply hβ w T (frozenOrder (rest ∅ z)) h₂).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Compare

/-! The initial slot uses the true price of the marked inverse graph and the moving tensor on the remaining positions, before removing the power of the parameter. -/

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


open Translation.Reversal.Monomial (unfilled frozenLift frozenLift_apply frozenChart)
open Translation.Reversal.Origin (onChart)
open Shield.Frontier.Letter.Activation.Record.Arc (change_value)

variable {β : Wide}
    (p : ↥V → Z) (hβ : β.val ≤ χ.val)
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (z : ℝ → Table.Map F.Tone)

open Shield.Zoom (Columns)
open Activation.Record (unmarkedGraph)

variable {ξ θ : Wide} {B C K : ℝ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [Fintype Z]
    (hη : η.val ≤ β.val) (T₀ : Translation.Tilt A)
    (c : Columns A F u r θ) (z₀ : Z)
    (P : Kernels ↥V Z F u r T₀.zone ξ θ B C K)
    (h₀ : ξ.val < β.val) (h₁ : β.val < θ.val)
    (y : ℝ → ∀ i : ↥V, Space F v r {i.val})

local notation "R₀" => unmarkedGraph T₀ c z₀ P h₀ h₁ (T₀.zone \ V)

def rowAt (u₁ : ℝ) (t : ℝ) (W : Finset Site) : Space F u₁ r (V ∪ W) :=
  packed p hη (hη.trans hβ) u₁ (V ∪ W) (R₀ t W)
    (frozen (unfilled (names V W) (y t)))

def seed (u₁ : ℝ) (t : ℝ) (W : Finset Site) : Space F u₁ r (V ∪ W) :=
  (t^W.card)⁻¹ • rowAt p hβ hη T₀ c z₀ P h₀ h₁ y u₁ t W

variable (hu₁ : u₁ ≤ 1) (hg : u+v < r) (hw : u ≤ u₁)
    (hs : V ∪ W ⊆ T₀.zone)
    (hP : Keeps P)
    (d : Record.Crops (record P) tracked (Label.start z₀,∅,Acceleration.Support.unit F u r T₀.zone))

include hg hw hs hP d in
theorem initial (t : ℝ) :
    N.eval _ (rowAt p hβ hη T₀ c z₀ P h₀ h₁ y u₁ t W)
        (onChart hA hu₁ r (V ∪ W) η η o z t) =
      N.eval _ (R₀ t W) (observation p hβ hA hu o z η y t) := by
  rw [rowAt,evaluate]
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine Occupancy.support c z₀ h₀ h₁ T₀ hP d sdiff_subset
    (subset_union_right.trans hs) (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2) t _ ?_
  intro w h
  rw [← Table.eval_apply,map_sub,Table.eval_apply,Table.eval_apply,sub_eq_zero]
  exact compare p hβ hA hu o z hη hu₁ c.pos c.lower hg hw hs y t w h

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end

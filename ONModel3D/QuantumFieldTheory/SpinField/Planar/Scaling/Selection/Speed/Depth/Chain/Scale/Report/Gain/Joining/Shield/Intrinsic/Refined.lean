module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Refine

/-! Refinement of touched points preserves the identity on diagrams with equal sets of items. The second branch is evaluated on the actual yielded diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}
open Flow.Joint.Density (unchanged_form changed_form opened_weight)
open Room (Entry tag)
variable {d : ℕ} {o : F.Tables} (p : Fin d)
    (hf : Fit F) (hp : Slot.Placement F (1/3)) (ht : Ample F T F.bound)
    (hW : Symmetric F W)
set_option maxHeartbeats 950000

variable (S : F.Quantity o (Fin F.ends.count × Fin d)) (hS : S.weight = Weight.one)
    (K : F.Quantity o (Transfer.Pair F)) (hK : K.weight = Weight.one)
    (L : F.Quantity o ℕ) (hL : L.weight = Weight.one)

local notation "E" => F.opened (F.insert S hS) K hK T.depth
local notation "R" => F.refined T.finer (Subtype.val (F.finer T.finer)) E L hL

include hf hp ht hW

theorem refined (hq : ∃ i : ℤ, q.2.val = F.period^i)
    (hw : F.Tuned w) (hz : F.Tuned z)
    (hw' : Entry F.protect F.ratio.val q (F.finer T.finer) w)
    (hz' : Entry F.protect F.ratio.val q (F.finer T.finer) z) (he : nodes w = nodes z) :
    (R).form W (w,q,p) = (R).form W (z,q,p) := by
  have h₁ := ht.soundAt hf hp hq hw hw'
  have h₂ := ht.soundAt hf hp hq hz hz'
  have h₃ : F.touched (tag (w,q)) = F.touched (tag (z,q)) := by
    rw [Diamond.touched hf hw'.legal,Diamond.touched hf hz'.legal,he]
  have h₄ : (E).weight = F.placed d := opened_weight (E₀ := F.insert S hS) rfl K hK _
  by_cases hn : F.touched (tag (w,q)) = 0
  · have hn' := h₃.symm.trans hn
    rw [unchanged_form L hL h₄ h₁ W p hn,unchanged_form L hL h₄ h₂ W p hn']
    exact opened S hS K hK p hf hp ht hW
      (at_depth ht h₁.proper hq (hw'.before hn)) (at_depth ht h₂.proper hq (hz'.before hn')) he
  have hn' : F.touched (tag (z,q)) ≠ 0 := h₃ ▸ hn
  rw [changed_form L hL h₄ h₁ W p hn,changed_form L hL h₄ h₂ W p hn',h₃]
  have h₅ := hw'.after (Room.of_fit hf).pos.le
  have h₆ := hz'.after (Room.of_fit hf).pos.le
  have hy : nodes (F.yielded T.finer (tag (w,q))).1 =
      nodes (F.yielded T.finer (tag (z,q))).1 := by
    rw [Diamond.yielded,Diamond.yielded,he]
  have hw₁ : Proper F (F.yielded T.finer (tag (w,q))).1 :=
    ⟨h₅.legal,Room.tuned_yield hw _ _⟩
  have hz₁ : Proper F (F.yielded T.finer (tag (z,q))).1 :=
    ⟨h₆.legal,Room.tuned_yield hz _ _⟩
  exact congrArg₂ (· * ·) rfl (congrArg₂ (· * ·)
    (opened S hS K hK p hf hp ht hW (at_depth ht hw₁ hq h₅)
      (at_depth ht hz₁ hq h₆) hy) rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side

/-! Apply an additional protected letter after the active graph. The actual admissibility test depends only on the two finite sets of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}
open Diamond (Natural)
open Transfer (Values)
open Acceleration.Support (joined)
variable {A D c : ℝ} {V : Values} {y : Flow.Family}

theorem against : FreePair A D w z ↔ ∀ x ∈ nodes w, ∀ y ∈ nodes z, Free A D x y := by
  constructor
  · intro h x hx y hy
    obtain ⟨i,rfl⟩ := mem_nodes.mp hx
    obtain ⟨j,rfl⟩ := mem_nodes.mp hy
    exact h i j
  exact fun h i j => h _ (mem_nodes.mpr ⟨i,rfl⟩) _ (mem_nodes.mpr ⟨j,rfl⟩)

theorem free_left : FreePair A D (Flow.join w p) y ↔ FreePair A D w y ∧ FreePair A D p y := by
  constructor
  · intro h
    rw [against,nodes_join] at h
    exact ⟨against.mpr fun x hx => h x (mem_union_left _ hx),
      against.mpr fun x hx => h x (mem_union_right _ hx)⟩
  exact fun h => h.1.left h.2

theorem free_right : FreePair A D w (Flow.join p y) ↔ FreePair A D w p ∧ FreePair A D w y :=
  ⟨fun h => ⟨(free_left.mp h.swap).1.swap,(free_left.mp h.swap).2.swap⟩,
    fun h => (h.1.swap.left h.2.swap).swap⟩

def addLetter (F : Frame κ) (c : ℝ) (p : Flow.Family) (V : Values) : Values :=
  fun w => Transfer.amount c p * Cell.attach F p V w

theorem natural (hp : Carrier F u r U p)
    (hV : Natural F u r U V) (c : ℝ) : Natural F u r U (addLetter F c p V) := by
  intro w z hw hz he
  have hh : FreePair F.protect F.ratio.val w p ↔ FreePair F.protect F.ratio.val z p := by
    rw [against,against,he]
  by_cases ha : FreePair F.protect F.ratio.val w p
  · rw [addLetter,addLetter,Cell.attach,Cell.attach,ite_eq_left ha,ite_eq_left (hh.mp ha)]
    exact congrArg (_ * ·) (hV _ _ (joined hw hp ha) (joined hz hp (hh.mp ha))
      (by rw [nodes_join,nodes_join,he]))
  rw [addLetter,addLetter,Cell.attach,Cell.attach,ite_eq_right ha,ite_eq_right (mt hh.mpr ha)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end

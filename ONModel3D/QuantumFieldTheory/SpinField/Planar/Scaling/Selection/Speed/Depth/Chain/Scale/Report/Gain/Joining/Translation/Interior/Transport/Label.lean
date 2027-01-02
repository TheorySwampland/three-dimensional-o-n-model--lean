module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Inclusion

/-! A partially labelled table tests a prescribed word. The unvisited factors are loaded in the order inherited from the original support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Occupancy.Entry (matchesPin)
open scoped Classical

variable {κ Z : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    (p : ↥V → Z) (a χ : Wide)
    (U : ∀ i : ↥V, Space F v r {i.val}) (f : Table.Map (Fiber F u r X))

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

set_option maxHeartbeats 800000

def pinGate : Table.Map (Fiber F u r X) →L[ℝ] Table.Map Front :=
  N.pull Prod.snd (fun x : Front => if matchesPin p x.1 then 1 else 0) measurable_snd
    (Measurable.ite (measurable_fst (show MeasurableSet {l : Label ↥V Z | matchesPin p l}
      from trivial)) measurable_const measurable_const)
    zero_le_one (fun _ => by split <;> norm_num)

def dressed : Table.Map Front :=
  ∑ J : Finset ↥V, Occupancy.Entry.mask J (pinGate p (collect a χ U (pending J) f))

theorem dressed_at (w : Front) :
    dressed p a χ U f w =
      if matchesPin p w.1 then collect a χ U (pending w.1.seen) f w.2 else 0 := by
  rw [dressed,Occupancy.Entry.selected (fun J => pinGate p (collect a χ U (pending J) f)),
    pinGate,N.pull_apply]
  split <;> simp

theorem presented (l : Label ↥V Z) :
    Patch.slice l (dressed p a χ U f) =
      if matchesPin p l then collect a χ U (pending l.seen) f else 0 := by
  refine Table.ext fun w => ?_
  rw [Patch.slice,N.pre_apply,dressed_at]
  by_cases h : matchesPin p l
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  rfl

theorem matches_add (l : Label ↥V Z) {i : ↥V} (hi : i ∉ l.seen) (z : Z) :
    matchesPin p (l.add i z) ↔ matchesPin p l ∧ z = p i := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · rw [← Label.preserved l hi z hj]
      exact h j (mem_insert_of_mem hj)
    simpa only [Label.add,Function.update_self] using h i (mem_insert_self _ _)
  rintro ⟨h,rfl⟩ j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact Function.update_self ..
  rw [Label.preserved l hi _ hj]
  exact h j hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body

/-! Only one prescribed payload contributes at each unvisited position. This is a statement for every coefficient of the actual route, with either compatible or incompatible previous labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Occupancy.Entry (matchesPin)
open scoped Classical

variable {κ Z : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    (p : ↥V → Z) (a : Wide)

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

set_option maxHeartbeats 800000

variable [Fintype Z] {η θ : Wide} {B C : ℝ}
    (D : Body (↥V) Z F u r X η θ B C)
    {H : Table.Map (Label.State (↥V) Z F u r X)} {A : List ↥V → Table.Map (Fiber F u r X)}
    (hH : ∀ l, Patch.slice l H = if matchesPin p l then A (pending l.seen) else 0)

include hH in
omit [Fintype Z] in
theorem projected_after (l : Label ↥V Z) {i : ↥V} (hi : i ∉ l.seen) (z : Z) :
    Patch.slice (l.add i z) H =
      if matchesPin p l ∧ z = p i then A ((pending l.seen).erase i) else 0 := by
  rw [hH,matches_add p l hi]
  simp only [Label.add,pending_add]

include hH in

theorem projected_run (k : ℕ) (w : Front) :
    N.eval _ (D.record.run a k w) H =
      if matchesPin p w.1 then
        N.eval _ ((D.ordinary w.1.seen).run a k w.2)
          (N.pre Prod.snd measurable_snd (A (pending w.1.seen))) +
        ∑ i ∈ (pending w.1.seen).toFinset,
          N.eval _ (D.marked.run a k w.1.seen i (p i) w.2)
            (A ((pending w.1.seen).erase i))
      else 0 := by
  have he : w.1.seenᶜ = (pending w.1.seen).toFinset :=
    Finset.ext fun i => (mem_compl).trans ((pending_mem ..).symm.trans List.mem_toFinset.symm)
  rw [Body.record,Patch.total_eval,hH]
  by_cases h : matchesPin p w.1
  · rw [ite_eq_left h,ite_eq_left h,← he]
    refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
    have hf := mem_compl.mp hi
    rw [sum_eq_single_of_mem (p i) (mem_univ _)]
    · rw [projected_after p hH w.1 hf,ite_eq_left (And.intro h rfl)]
    intro z _ hz
    rw [projected_after p hH w.1 hf,ite_eq_right (fun h' => hz h'.2),map_zero]
  rw [ite_eq_right h,ite_eq_right h,map_zero,map_zero,zero_add]
  refine sum_eq_zero fun i hi => sum_eq_zero fun z _ => ?_
  rw [projected_after p hH w.1 (mem_compl.mp hi),ite_eq_right (fun h' => h h'.1),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end

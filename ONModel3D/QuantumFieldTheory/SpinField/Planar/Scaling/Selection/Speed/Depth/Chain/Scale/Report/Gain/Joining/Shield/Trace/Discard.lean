module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bridge

/-! Keep the full difference term when a transition first leaves the observation window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Activation.Record (Inside Scope)

def insideWeight (X : Finset Site) (w : State I Z F u r V) : ℝ :=
  if tracked w ⊆ X then 1 else 0

theorem measurable_insideWeight (X : Finset Site) :
    Measurable (insideWeight (I := I) (Z := Z) (F := F) (u := u) (r := r) (V := V) X) :=
  Measurable.ite (measurable_tracked (Set.to_countable {s : Finset Site | s ⊆ X}).measurableSet)
    measurable_const measurable_const

def sectionAt (X : Finset Site) (f : Table.Map (State I Z F u r V)) :=
  N.pull id (insideWeight X) measurable_id (measurable_insideWeight X)
    zero_le_one (fun w => by unfold insideWeight; split <;> simp) f

theorem section_apply (X : Finset Site) (f : Table.Map (State I Z F u r V))
    (w : State I Z F u r V) :
    sectionAt X f w = if tracked w ⊆ X then f w else 0 := by
  rw [sectionAt,N.pull_apply,insideWeight,id_eq]
  split <;> simp

def discard (X : Finset Site) (f : Table.Map (State I Z F u r V)) := f - sectionAt X f

theorem discard_apply (X : Finset Site) (f : Table.Map (State I Z F u r V))
    (w : State I Z F u r V) :
    discard X f w = if tracked w ⊆ X then 0 else f w := by
  change Table.eval w (f-sectionAt X f) = _
  rw [map_sub,Table.eval_apply,Table.eval_apply,section_apply]
  split <;> simp

theorem section_inside (X : Finset Site) (f : Table.Map (State I Z F u r V)) :
    Inside tracked X (sectionAt X f) := by
  intro w hw
  rw [section_apply,ite_eq_right hw]

theorem section_nest (hv : X ⊆ V) (f : Table.Map (State I Z F u r V)) :
    N.pre (nest hv) (measurable_nest hv) (sectionAt X f) =
      N.pre (nest hv) (measurable_nest hv) f := by
  refine Table.ext fun w => ?_
  have he : tracked w ⊆ X := inter_subset_right
  rw [N.pre_apply,N.pre_apply,section_apply,tracked_nest,ite_eq_left he]

theorem scope_split {hv : X ⊆ V}
    {P : Record F (State I Z F u r V) η θ B V}
    {D : Record F (State I Z F u r X) η θ C W}
    (h : Scope P D tracked tracked (nest hv) X)
    (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (j : ℕ) (w : State I Z F u r X) (f : Table.Map (State I Z F u r V)) :
    N.eval _ (P.run a j (nest hv w)) f =
      N.eval _ (D.run a j w) (N.pre (nest hv) (measurable_nest hv) f) +
      N.eval _ (P.run a j (nest hv w)) (discard X f) := by
  rw [discard,map_sub,h.run a ha hb j _ (section_inside X f) w,section_nest]
  exact ((add_comm _ _).trans (sub_add_cancel _ _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end

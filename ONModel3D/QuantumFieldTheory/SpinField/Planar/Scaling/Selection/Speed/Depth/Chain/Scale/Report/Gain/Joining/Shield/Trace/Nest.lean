module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Tracked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Placement

/-! Embed a position register in a larger domain, retaining precisely the sites of the original chart. -/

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

def enlarge (h : X ⊆ V) (w : Fiber F u r X) : Fiber F u r V :=
  ⟨w.val,w.property.enlarge le_rfl h⟩

theorem measurable_enlarge (h : X ⊆ V) :
    Measurable (enlarge (F := F) (u := u) (r := r) h) :=
  measurable_subtypeVal.subtype_mk

def nest (h : X ⊆ V) (w : State I Z F u r X) : State I Z F u r V :=
  (w.1,w.2.1 ∩ X,enlarge h w.2.2)

theorem measurable_nest (h : X ⊆ V) :
    Measurable (nest (I := I) (Z := Z) (F := F) (u := u) (r := r) h) :=
  measurable_fst.prodMk (measurable_tracked.prodMk
    ((measurable_enlarge h).comp (measurable_snd.comp measurable_snd)))

theorem tracked_nest (h : X ⊆ V) (w : State I Z F u r X) :
    tracked (nest h w) = tracked w :=
  inter_eq_left.mpr (inter_subset_right.trans h)

def trim (X : Finset Site) (w : State I Z F u r W) : State I Z F u r X :=
  (w.1,w.2.1 ∩ X,Acceleration.Start.Local.clip F u r X w.2.2.val)

theorem measurable_trim (X : Finset Site) :
    Measurable (trim (I := I) (Z := Z) (F := F) (u := u) (r := r) (W := W) X) :=
  measurable_fst.prodMk
    (((measurable_of_countable (fun S : Finset Site => S ∩ X)).comp measurable_sites).prodMk
      ((Acceleration.Start.Local.measurable_clip ..).comp
        (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))))

def retain (X : Finset Site) (w : State I Z F u r W) : ℝ :=
  if tracked w ⊆ X ∧ Carrier F u r X w.2.2.val then 1 else 0

theorem measurable_retain (X : Finset Site) :
    Measurable (retain (I := I) (Z := Z) (F := F) (u := u) (r := r) (W := W) X) :=
  Measurable.ite ((measurable_tracked (Set.to_countable {s : Finset Site | s ⊆ X}).measurableSet).inter
    ((measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
      (Acceleration.Support.measurable_carrier F u r X))) measurable_const measurable_const

theorem retain_bound (X : Finset Site) (w : State I Z F u r W) :
    |retain X w| ≤ 1 := by unfold retain; split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end

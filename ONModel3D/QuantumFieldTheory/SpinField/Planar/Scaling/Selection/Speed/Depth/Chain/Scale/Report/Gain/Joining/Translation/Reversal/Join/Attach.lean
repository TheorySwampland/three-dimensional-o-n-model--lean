module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Probe

/-! Absorb a passive letter into the terminal test. The induced action is normal and pairing with it is tested in the incoming measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow MeasureTheory
open Mark.Tree (nodes nodes_join mem_nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber Carrier unit)
open Acceleration.Start.Local (clip)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V Y W : Finset Site}
    {a χ : Wide} {l : List ↥V} {i j : ↥V}
    (p : ∀ i : ↥V, Fiber F v r {i.val})
variable (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hV : V ⊆ X) {x : Fiber F u r X} (hd : Disjoint Y (named l))
    (hy : Y ⊆ X) (hw : Carrier F u r Y x.val)
open Slot (price price_pos)
open Acceleration.Start (damp)
open Acceleration.Start.Local (region)
open Acceleration.Support (point joined)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable (ha : a.val ≤ χ.val) {f : Table.Map (Fiber F u r X)}
    (hf : Symmetric a (fixed f)) {k : Site}
local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 550000
open Acceleration.Start.Transfer
open Scaling.Selection.Letter.Period.Magnetic
variable (U : ∀ i : ↥V, Space F v r {i.val})

def loadLetter (a χ : Wide) (m : Space F v r {k}) : Obs →L[ℝ] Obs :=
  (N.pre (fun t : Fiber F u r X => (a,t.val))
    (measurable_const.prodMk measurable_subtypeVal)).comp
      ((Band.attach F v r k false χ m).comp
        ((N.pre (Shell.target F u r X k) (Shell.measurable_target ..)).comp
          (N.pre Prod.snd measurable_snd)))

theorem load_normal (a χ : Wide) (m : Space F v r {k}) :
    Normal (loadLetter (u := u) (X := X) a χ m) :=
  (normal_pre _).comp ((Band.attach_normal _).comp ((normal_pre _).comp (normal_pre _)))

theorem load_value (a χ : Wide) (m : Space F v r {k}) (w : Fiber F u r X) (f : Obs) :
    loadLetter a χ m f w =
      N.eval _ m (N.slice (a,w.val) (Band.paste F v r k false χ (Shell.test (fixed f) k))) := by
  rw [loadLetter,ContinuousLinearMap.comp_apply,N.pre_apply]
  exact Band.attach_value m (Shell.test (fixed f) k) (a,w.val)

theorem load_point (a χ : Wide) (z : Fiber F v r {k}) (f : Obs) :
    loadLetter a χ (point χ z) f = testPoint a χ z f := by
  refine Table.ext fun w => ?_
  rw [load_value,point,_root_.map_smul,_root_.smul_apply,N.eval_dirac,← Band.cross_eval]
  rfl

theorem load_tested (a χ : Wide) (μ : Space F u r X) (f : Obs) :
    Tested (fun m : Space F v r {k} => N.eval _ μ (loadLetter a χ m f)) := by
  refine ⟨N.average μ (Band.cross v k a χ (fixed f)),fun m => ?_⟩
  rw [← N.eval_product,Initial.swap]
  refine congrArg (N.eval _ μ) (Table.ext fun w => ?_)
  rw [load_value,N.average_apply]
  refine congrArg (N.eval _ m) (Table.ext fun z => ?_)
  rw [← Band.cross_eval,N.slice_apply,N.slice_apply,N.pre_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end

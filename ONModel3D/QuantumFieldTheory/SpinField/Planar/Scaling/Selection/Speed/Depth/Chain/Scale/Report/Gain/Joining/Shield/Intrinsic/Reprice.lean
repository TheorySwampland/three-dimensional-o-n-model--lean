module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Pairing

/-! A common period and protection parameter let both sides of the repricing use the same scalar symmetry. -/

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
    {w z : Flow.Family} {i j : Item} {n m : ℕ}
    {W : Values}

open Calibration.High (weight)
open Calibration.High.Interpret (Stamp)
open Acceleration.Support (Carrier)
variable {G : Frame κ} {a c u r : ℝ} {X : Finset Site}

structure Aligned (F G : Frame κ) : Prop where
  period : G.period = F.period
  long : G.long = F.long
  protect : G.protect = F.protect

namespace Aligned

variable (h : Aligned F G)
include h

theorem reverse : Aligned G F := ⟨h.period.symm,h.long.symm,h.protect.symm⟩

theorem ratio : G.ratio = F.ratio := by
  apply Subtype.ext
  change G.period^G.long = F.period^F.long
  rw [h.period,h.long]

theorem proper (hw : Proper F w) : Proper G w := by
  constructor
  · rw [h.protect,h.ratio]
    exact hw.legal
  simpa only [Frame.Tuned,Frame.octave,h.period] using hw.tuned

theorem carrier (hw : Carrier F u r X w) : Carrier G u r X w := by
  have hs := h.proper (w := w) ⟨hw.1,hw.2.1⟩
  refine ⟨hs.legal,hs.tuned,?_⟩
  rw [h.protect,h.ratio]
  exact hw.2.2

theorem transfer (hW : Symmetric F W) : Symmetric G W :=
  fun w z hw hz => hW w z (h.reverse.proper hw) (h.reverse.proper hz)

end Aligned

variable {o : F.Tables} {g : G.Tables} {η : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)

include e in
theorem from_stamp [Fintype κ] {γ : ℝ} {h : Slot.Room G u η γ}
    (hf : Fit F) (hG : G.protect = F.protect) {t : ℝ} (p : Stamp h a g (y t)) :
    Symmetric F (Contact.raw F o η x t) := by
  have h₀ : Aligned F G := ⟨e.period,e.long,hG⟩
  have hh := h₀.reverse.transfer (stamped p)
  rw [e.read t] at hh
  exact hh.recover hf e.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Commute

/-! After the pointwise permutation is paid for, the frozen letter may be placed before or after the new one. -/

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

theorem placed {P : Values}
    (hw : Carrier F u r U w) (hp : Carrier F u r U p) (hy : Carrier F u r U y)
    (hpy : FreePair F.protect F.ratio.val p y)
    (hV : Natural F u r U V) (he : ∀ t, Carrier F u r U t → P t = addLetter F c y V t) :
    addLetter F c p P w = addLetter F c (Flow.join p y) V w := by
  rw [successive hw hp hy hV he,ite_eq_left hpy,mul_one]

theorem swap (hw : Carrier F u r U w) (hp : Carrier F u r U p) (hy : Carrier F u r U y)
    (hpy : FreePair F.protect F.ratio.val p y) (hV : Natural F u r U V) (c : ℝ) :
    addLetter F c (Flow.join p y) V w = addLetter F c (Flow.join y p) V w := by
  have hh : FreePair F.protect F.ratio.val w (Flow.join p y) ↔
      FreePair F.protect F.ratio.val w (Flow.join y p) := by
    rw [free_right,free_right,and_comm]
  unfold addLetter Cell.attach
  rw [Transfer.amount_join,Transfer.amount_join,mul_comm (Transfer.amount c p)]
  by_cases h : FreePair F.protect F.ratio.val w (Flow.join p y)
  · rw [ite_eq_left h,ite_eq_left (hh.mp h)]
    exact congrArg (_ * ·) (hV _ _ (joined hw (joined hp hy hpy) h)
      (joined hw (joined hy hp hpy.swap) (hh.mp h))
      (by rw [nodes_join,nodes_join,nodes_join,nodes_join,union_comm (nodes p)]))
  rw [ite_eq_right h,ite_eq_right (mt hh.mpr h)]

theorem commute {P Q : Values}
    (hw : Carrier F u r U w) (hp : Carrier F u r U p) (hy : Carrier F u r U y)
    (hpy : FreePair F.protect F.ratio.val p y) (hV : Natural F u r U V)
    (hP : ∀ t, Carrier F u r U t → P t = addLetter F c y V t)
    (hQ : ∀ t, Carrier F u r U t → Q t = addLetter F c p V t) :
    addLetter F c p P w = addLetter F c y Q w := by
  rw [placed hw hp hy hpy hV hP,placed hw hy hp hpy.swap hV hQ,swap hw hp hy hpy hV]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end

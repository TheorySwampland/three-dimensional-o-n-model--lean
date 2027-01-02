module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cross.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value
import Mathlib.Tactic.Ring

/-! The order of two additions does not change a legal observation. When either addition is inadmissible, both readings vanish. -/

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

theorem successive {P : Values}
    (hw : Carrier F u r U w) (hp : Carrier F u r U p) (hy : Carrier F u r U y)
    (hV : Natural F u r U V) (he : ∀ t, Carrier F u r U t → P t = addLetter F c y V t) :
    addLetter F c p P w = addLetter F c (Flow.join p y) V w *
      (if FreePair F.protect F.ratio.val p y then 1 else 0) := by
  unfold addLetter Cell.attach
  by_cases hw₀ : FreePair F.protect F.ratio.val w p
  · rw [ite_eq_left hw₀,he _ (joined hw hp hw₀),addLetter,Cell.attach]
    by_cases hw₁ : FreePair F.protect F.ratio.val w y
    · rw [ite_eq_left (free_right.mpr ⟨hw₀,hw₁⟩)]
      by_cases h₁ : FreePair F.protect F.ratio.val p y
      · have hv := hV _ _
          (joined (joined hw hp hw₀) hy (hw₁.left h₁))
          (joined hw (joined hp hy h₁) (free_right.mpr ⟨hw₀,hw₁⟩))
          (by rw [nodes_join,nodes_join,nodes_join,nodes_join,union_assoc])
        rw [ite_eq_left (hw₁.left h₁),ite_eq_left h₁,Transfer.amount_join,hv,mul_one,mul_assoc]
      rw [ite_eq_right (show ¬FreePair F.protect F.ratio.val (Flow.join w p) y
        from fun h => h₁ (free_left.mp h).2),ite_eq_right h₁,mul_zero,mul_zero,mul_zero]
    rw [ite_eq_right (show ¬FreePair F.protect F.ratio.val (Flow.join w p) y
      from fun h => hw₁ (free_left.mp h).1),
      ite_eq_right (show ¬FreePair F.protect F.ratio.val w (Flow.join p y)
      from fun h => hw₁ (free_right.mp h).2),mul_zero,mul_zero,mul_zero,zero_mul]
  rw [ite_eq_right hw₀,ite_eq_right (show ¬FreePair F.protect F.ratio.val w (Flow.join p y)
    from fun h => hw₀ (free_right.mp h).1),mul_zero,mul_zero,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Cross
end

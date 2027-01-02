module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.JoinSum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity

/-! The actual polynomial of a fixed word satisfies the two active initial conditions, with the same source and scaled test on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Translation.Reversal.Passive (Joins Legal both)
open Precision.Seed (stamp Mark)
variable {T : Finset Site} {k : ℕ} {h : RoomFor r u u u X Y (X ∪ Y)}
set_option maxHeartbeats 1000000

open Shield.Frontier.Letter.Activation.Record (labelledSource)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Start.Source F u r η E)
    (J : Site → A → E →L[ℝ] Space F (r/2) r {0})
    (W : Site → A → Space F (r/2) r {0}) (d : E)

theorem polynomial_join (hd : Disjoint X Y) (c : ↥(X ∪ Y) → A) :
    Joins h η (fun i => polynomial S J W (subword h.fst c) i (fun _ => d))
      (fun i => polynomial S J W (subword h.snd c) i (fun _ => d))
      (fun i => polynomial S J W c i (fun _ => d)) := by
  intro k f hf
  let a (i : ℕ) (z : ↥(X.powersetCard i)) :=
    assigned S J W (mem_powersetCard.mp z.property).1 (mem_powersetCard.mp z.property).2
      (subword h.fst c) (fun _ => d)
  let b (i : ℕ) (z : ↥(Y.powersetCard i)) :=
    assigned S J W (mem_powersetCard.mp z.property).1 (mem_powersetCard.mp z.property).2
      (subword h.snd c) (fun _ => d)
  let s (z : ↥((X ∪ Y).powersetCard k)) :=
    assigned S J W (mem_powersetCard.mp z.property).1 (mem_powersetCard.mp z.property).2
      c (fun _ => d)
  simp only [polynomial,_root_.sum_apply]
  exact join_sum (h := h) hd a b s (fun _ hi => assignment_join S J W d h hd c hi) f hf

theorem labelled_join (U : Site → A → Space F (r/2) r {0}) (t : ℝ)
    (hd : Disjoint X Y) (c : ↥(X ∪ Y) → A) :
    Joins h η (labelledSource S d J U W t (subword h.fst c))
      (labelledSource S d J U W t (subword h.snd c)) (labelledSource S d J U W t c) :=
  polynomial_join (h := h) (augment S) (augmented J U W t) W (1,t⁻¹ • d) hd c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end

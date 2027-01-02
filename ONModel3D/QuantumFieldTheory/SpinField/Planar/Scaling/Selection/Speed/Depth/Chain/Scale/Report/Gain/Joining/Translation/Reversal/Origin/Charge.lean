module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Reading

/-! The unlabelled physical table has the required price on the entire visited-state space at all intermediate widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
variable {a b : Wide}
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)
local notation "D₀" => marked D
set_option maxHeartbeats 1100000

def markedChart (r : ℝ) (X : Finset Site) (η b : Wide) (t : ℝ) :
    Table.Map (Mark F u r X) :=
  N.pre Prod.snd measurable_snd (onChart hA hu r X η b o y t)

theorem marked_seed (hm : η.val ≤ b.val) :
    (D₀).seed (markedChart hA hu o y r X η η t) b = markedChart hA hu o y r X η b t := by
  refine Table.ext fun w => ?_
  apply mul_left_cancel₀ (Slot.price_pos F b.val ((D₀).graph w)).ne'
  rw [(D₀).seed_price _ _ hm]
  change Slot.price F η.val w.2.val * markedChart hA hu o y r X η η t w =
    Slot.price F b.val w.2.val * markedChart hA hu o y r X η b t w
  rw [markedChart,markedChart,N.pre_apply,N.pre_apply,onChart,onChart,
    Arc.change_value hA hu le_rfl,Arc.change_value hA hu hm]

def predicted (b : Wide) (t : ℝ) :=
  forecast ((D₀).finite (markedChart hA hu o y r X η η 0)) b t

theorem predicted_zero :
    (D₀).finite (markedChart hA hu o y r X η η 0) θ 0 =
      markedChart hA hu o y r X η θ 0 := by
  rw [finite,evolution,jet,marked_seed D _ _ _ _ _ D.room.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

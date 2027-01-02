module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Insertion

/-! Test the first discrepancy against a plain graph. Even for a marked initial row the response only depends on its graph projection. -/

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

open Joining.Translation.Reversal.Origin (onChart)
open Acceleration.Start.Transfer.RealArc (sample)

variable {D}

open Network.Flow.Mark.Tree (nodes)
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
variable (D : Bare F u r X η θ B)

def discrepancyTable (b : Wide) : Table.Map (Fiber F u r X) :=
  N.pre (fun w => (∅,w)) (measurable_const.prodMk measurable_id) (firstError hA hu o y D b)

theorem response_value (hd : D.Natural) (h₀ : y 0 = F.slice o η.width)
    (hy : AnalyticAt ℝ y 0) (h₁ : η.val < b.val) (h₂ : b.val < θ.val) (w : Fiber F u r X) :
    discrepancyTable hA hu o y D b w =
      N.eval _ (D.run b 0 w) (N.pre Prod.snd measurable_snd (onChart hA hu r X η b o y 0)) -
      deriv (onChart hA hu r X η b o y) 0 w := by
  rw [discrepancyTable,N.pre_apply]
  exact firstError_apply hA hu o y D hd h₀ hy h₁ h₂ _

theorem response_test (x : Space F u r X) :
    N.eval _ (Seed.stamp F u r X ∅ x) (firstError hA hu o y D b) =
      N.eval _ x (discrepancyTable hA hu o y D b) := by
  rw [Seed.stamp,N.eval_reindex]
  rfl

theorem unit_test {g : Table.Map (Fiber F u r X)} (x : Space F u r X) :
    N.eval _ (Seed.stamp F u r X ∅ x) (N.pre Prod.snd measurable_snd g) = N.eval _ x g := by
  rw [Seed.stamp,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

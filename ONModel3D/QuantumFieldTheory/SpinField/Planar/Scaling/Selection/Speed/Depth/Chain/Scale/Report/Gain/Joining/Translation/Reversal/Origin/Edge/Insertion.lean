module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Difference

/-! The first term reads only the unmarked local graph and the insertion actually attached to it. Auxiliary visited sites no longer occur. -/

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

variable (D : Bare F u r X η θ B)

theorem marked_insertion (hd : D.Natural) (h₁ : η.val < b.val) (h₂ : b.val < θ.val)
    (w : Mark F u r X) :
    (marked D).finite (markedChart hA hu o y r X η η 0) b 1 w =
      N.eval _ (D.run b 0 w.2) (N.pre Prod.snd measurable_snd
        (onChart hA hu r X η b o y 0)) := by
  let f := markedChart hA hu o y r X η η 0
  have h := (finite_equation (marked_closed D hd) f h₁ h₂).2 b le_rfl h₂.le 0 w
  rw [sum_range_one,Nat.cast_one,one_mul] at h
  have he : (marked D).finite f b 0 = markedChart hA hu o y r X η b 0 := by
    unfold f
    rw [finite,evolution,jet,marked_seed D 0 hA hu o y h₁.le]
  refine h.symm.trans ?_
  change N.eval _ (D.visit b 0 w) ((marked D).finite f b 0) = _
  rw [he,Bare.visit,N.eval_reindex]
  refine congrArg (N.eval _ (D.run b 0 w.2)) (Table.ext fun z => ?_)
  rw [N.pre_apply,markedChart,N.pre_apply,N.pre_apply]
  rfl

theorem firstError_apply (hd : D.Natural) (h₀ : y 0 = F.slice o η.width)
    (hy : AnalyticAt ℝ y 0) (h₁ : η.val < b.val) (h₂ : b.val < θ.val)
    (w : Mark F u r X) :
    firstError hA hu o y D b w =
      N.eval _ (D.run b 0 w.2) (N.pre Prod.snd measurable_snd (onChart hA hu r X η b o y 0)) -
      deriv (onChart hA hu r X η b o y) 0 w.2 := by
  let P : Table.Map (Fiber F u r X) →L[ℝ] Table.Map (Mark F u r X) :=
    N.pre Prod.snd measurable_snd
  have h := (onChart_analytic hA hu o y r X η b h₀ hy).differentiableAt.hasDerivAt
  have he : deriv (markedChart hA hu o y r X η b) 0 =
      P (deriv (onChart hA hu r X η b o y) 0) :=
    (P.hasFDerivAt.comp_hasDerivAt _ h).deriv
  rw [firstError,← Table.eval_apply,map_sub,he,Table.eval_apply,Table.eval_apply,
    marked_insertion hA hu o y D hd h₁ h₂]
  exact congrArg (_ - ·) (N.pre_apply ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

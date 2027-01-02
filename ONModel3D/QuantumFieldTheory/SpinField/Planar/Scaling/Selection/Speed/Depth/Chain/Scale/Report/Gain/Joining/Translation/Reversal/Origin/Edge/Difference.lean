module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Charge

/-! The table error is zero at the origin. Its derivative is defined before taking any coefficient of the inverse word. -/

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

theorem onChart_analytic (r : ℝ) (X : Finset Site) (η b : Wide)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0) :
    AnalyticAt ℝ (onChart hA hu r X η b o y) 0 := by
  have h : AnalyticAt ℝ (Acceleration.Start.Transfer.RealArc.sample F o η y) 0 :=
    ((N.pre (Prod.mk η) measurable_prodMk_left).analyticAt _).comp
      ((F.read o id measurable_id).analytic.comp_of_eq
        ((Slot.put_analytic o η _).comp hy) (by rw [h₀,F.put_slice]))
  exact ((Arc.change hA hu r X η b).analyticAt _).comp h

theorem marked_analytic (r : ℝ) (X : Finset Site) (η b : Wide)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0) :
    AnalyticAt ℝ (markedChart hA hu o y r X η b) 0 :=
  ((N.pre Prod.snd measurable_snd).analyticAt _).comp (onChart_analytic hA hu o y r X η b h₀ hy)

variable (D : Bare F u r X η θ B)

def tableError (b : Wide) (t : ℝ) :=
  predicted D hA hu o y b t - markedChart hA hu o y r X η b t

def firstError (b : Wide) :=
  (marked D).finite (markedChart hA hu o y r X η η 0) b 1 -
    deriv (markedChart hA hu o y r X η b) 0

theorem tableError_zero (hm : η.val ≤ b.val) :
    tableError hA hu o y D b 0 = 0 := by
  rw [tableError,predicted,forecast_zero,finite,evolution,jet,marked_seed D 0 hA hu o y hm,sub_self]

theorem tableError_derivative (hd : D.Natural) (h₀ : y 0 = F.slice o η.width)
    (hy : AnalyticAt ℝ y 0) (h₁ : η.val < a.val) (hm : a.val < b.val) (h₂ : b.val < θ.val) :
    HasDerivAt (tableError hA hu o y D b) (firstError hA hu o y D b) 0 :=
  (finite_derivative (marked_closed D hd) (markedChart hA hu o y r X η η 0) h₁ hm h₂).sub
    (marked_analytic hA hu o y r X η b h₀ hy).differentiableAt.hasDerivAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

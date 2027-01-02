module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Value

/-! The true chart value for each prescribed word is the forward table on the inverse row of that word. -/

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

open Joining.Translation.Reversal.Origin (Displays initial_sum)
variable {D S J U W t c v}
    {T : Reading (Mark F u r X)} {f : Table.Map (Fiber F u r X)}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ}

omit [Fintype A] in
theorem observed_word
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (v : V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (c : ↥X → A)
    (hd : D.Natural) (hs : (marked D).Scaled T) (hv : (marked D).Velocity T)
    (ho : Displays θ f O) (hT : T θ 0 = N.pre Prod.snd measurable_snd f) (ht : t ≠ 0)
    (hr : Summable fun n => ‖t^n • (marked D).reverse (labelledSource S v J U W t c) n‖)
    (ha : Summable fun n => ‖t^n • T η n‖) :
    O (fun i => W i.val (c i) + Seed.augmented J U W t i.val (c i) (t,v)) =
      N.eval _ ((marked D).gathered (labelledSource S v J U W t c) t) (forecast T η t) := by
  refine forecast_gathered (marked_closed D hd) hs hv ?_ hr ha
  rw [hT]
  exact initial_sum S J W v c U ho ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Finite

/-! Apply the cancellation to the actual marked word. The terminal scalar is a single common vacuum times the unlabelled graph measurement. -/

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

open Translation.Reversal.Origin (Displays initial_sum)

variable {D S J U W t c v}
    {T : Reading (Mark F u r X)} {f : Table.Map (Fiber F u r X)}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ}
    {α : ℂ}

omit [Fintype A] in
theorem measured_word
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (v : V) (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (c : ↥X → A)
    (hd : D.Natural) (hs : (marked D).Scaled T) (hv : (marked D).Velocity T)
    (ho : Displays θ f O) (hT : T θ 0 = N.pre Prod.snd measurable_snd f) (ht : t ≠ 0)
    (hr : Summable fun n => ‖t^n • (marked D).reverse (labelledSource S v J U W t c) n‖)
    (ha : Summable (diagonals T η ((marked D).reverse (labelledSource S v J U W t c)) t))
    (g : Table.Map (Fiber F u r X))
    (he : ∀ y, continuation T η y t = α * ↑(N.eval _ y (N.pre Prod.snd measurable_snd g))) :
    (O (fun i => W i.val (c i) + Seed.augmented J U W t i.val (c i) (t,v)) : ℂ) =
      α * ↑(N.eval _ ((marked D).gathered (labelledSource S v J U W t c) t)
        (N.pre Prod.snd measurable_snd g)) := by
  refine gather (marked_closed D hd) hs hv ?_ ha hr _ (fun _ => he _)
  rw [hT]
  exact initial_sum S J W v c U ho ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

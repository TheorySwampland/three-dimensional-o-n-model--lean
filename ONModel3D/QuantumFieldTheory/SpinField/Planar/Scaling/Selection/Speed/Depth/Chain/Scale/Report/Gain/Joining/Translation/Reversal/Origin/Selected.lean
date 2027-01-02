module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total

/-! The sum of the whole inverse history splits across the exact visited subsets of the same region. -/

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


open Joining.Translation.Reversal

omit [Fintype A] in
theorem gathered_inside
    (hr : Summable fun n => ‖t^n • (marked D).reverse (labelledSource S v J U W t c) n‖) :
    (marked D).gathered (labelledSource S v J U W t c) t ∈ grade (outsideGrade 0) 0 := by
  intro f hf
  have h := hr.of_norm.hasSum.mapL ((N.eval _).flip f)
  refine h.unique (hasSum_zero.congr_fun fun n => ?_)
  rw [ContinuousLinearMap.flip_apply,map_smul,_root_.smul_apply]
  have hz : N.eval _ ((marked D).reverse (labelledSource S v J U W t c) n) f = 0 := by
    refine reverse_inside D S v J U W t c n f fun w hw => hf w ?_
    by_cases hs : w.1 ⊆ X
    · rw [outsideGrade,ite_eq_left hs]
    rw [outsideGrade,ite_eq_right hs] at hw
    exact (Nat.not_succ_le_self _ hw).elim
  rw [hz,smul_zero]

omit [Fintype A] in
theorem projected_gathered
    (hr : Summable fun n => ‖t^n • (marked D).reverse (labelledSource S v J U W t c) n‖)
    (f : Table.Map (Fiber F u r X)) :
    N.eval _ ((marked D).gathered (labelledSource S v J U W t c) t)
      (N.pre Prod.snd measurable_snd f) =
      ∑ Y ∈ X.powerset, N.eval _ (Passive.project Y
        ((marked D).gathered (labelledSource S v J U W t c) t)) f :=
  projected (gathered_inside D S v J U W t c hr) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

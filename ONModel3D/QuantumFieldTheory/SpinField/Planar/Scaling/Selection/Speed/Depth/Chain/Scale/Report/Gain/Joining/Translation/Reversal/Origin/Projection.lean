module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Confinement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Output

/-! Partition the full reversed history by its exact visited set. The summation uses the same ambient history for every projection. -/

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

open Translation.Reversal
variable {n : ℕ}

theorem projected {x : N (Mark F u r X)} (hx : x ∈ grade (outsideGrade n) n)
    (f : Table.Map (Fiber F u r X)) :
    N.eval _ x (N.pre Prod.snd measurable_snd f) =
      ∑ Y ∈ X.powerset, N.eval _ (Passive.project Y x) f := by
  simp only [Passive.project,N.eval_push]
  rw [← map_sum,← sub_eq_zero,← map_sub]
  refine hx _ fun w hw => ?_
  have hs : w.1 ⊆ X := by
    by_contra hn
    rw [outsideGrade,ite_eq_right hn] at hw
    exact Nat.not_succ_le_self _ hw
  rw [← Table.eval_apply,map_sub,map_sum,sum_eq_single_of_mem w.1 (mem_powerset.mpr hs)]
  · rw [Table.eval_apply,Table.eval_apply,N.pre_apply,N.pull_apply,Passive.tag,
      ite_eq_left rfl,one_mul,sub_self]
  intro Y _ hY
  rw [Table.eval_apply,N.pull_apply,Passive.tag,ite_eq_right (Ne.symm hY),zero_mul]

omit [Fintype A] in
theorem projected_row (n : ℕ) (f : Table.Map (Fiber F u r X)) :
    N.eval _ ((marked D).reverse (labelledSource S v J U W t c) n)
        (N.pre Prod.snd measurable_snd f) =
      ∑ Y ∈ X.powerset,
        N.eval _ (Passive.project Y ((marked D).reverse (labelledSource S v J U W t c) n)) f :=
  projected (reverse_inside D S v J U W t c n) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

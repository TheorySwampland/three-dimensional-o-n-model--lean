module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Grouping

/-! The unnormalized error has one exterior insertion divided by the number of derivative slots. The graph and all explicit letter degrees are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (splitAt sign)
open Acceleration.Start (width width_lower width_upper)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B : ℝ}
    {D : Record F W η θ B X} {T U : Reading W} {x : ℕ → N W} {t z : ℝ} {m n : ℕ}

def remainder (D : Record F W η θ B X) (U : Reading W) (x : ℕ → N W) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => t^(m+1) * splitAt m fun l i => partRead D U x l i / ((i+1:ℕ):ℝ)

theorem coefficient (hd : D.closed) (hs : D.Scaled T) (hu : D.Scaled U)
    (hv : Difference D T U) (x : ℕ → N W) (t : ℝ) (n : ℕ) :
    t^n * N.eval W (x n) (T θ 0) - collected T η (D.reverse x) t n =
      remainder D U x t n := by
  rw [group hd]
  cases n with
  | zero => simp only [splitAt,Nat.zero_add,sum_range_one,Nat.sub_zero,part_zero hs,sub_self,remainder]
  | succ m =>
    rw [splitAt,sum_range_succ,Nat.sub_self,part_zero hs,remainder,splitAt]
    have he : (∑ l ∈ range (m+1), partRead D T x l (m+1-l)) =
        -(∑ l ∈ range (m+1), partRead D U x l (m-l) / ((m-l+1:ℕ):ℝ)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hh := mem_range.mp hl
      rw [show m+1-l = m-l+1 by omega,part_succ hd hs hu hv]
    rw [he,add_comm _ (N.eval W (x (m+1)) (T θ 0)),← sub_eq_add_neg,mul_sub,sub_sub_cancel]

theorem first (hs : D.Scaled U) (x : ℕ → N W) (t : ℝ) :
    remainder D U x t 1 = t * N.eval W (x 0) (U θ 0) := by
  simp only [remainder,splitAt,sum_range_one,Nat.sub_zero,part_zero hs,
    Nat.zero_add,Nat.cast_one,div_one,pow_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end

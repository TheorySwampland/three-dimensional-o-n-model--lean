module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Schedule

/-! Group by the explicit degree of the source before integrating. It contributes to the total degree but does not count as a derivative. -/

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

theorem reverse_at (hd : D.closed) (x : ℕ → N W) (T : Reading W) (m q : ℕ) :
    N.eval W (D.reverse x m) (T η q) =
      splitAt m fun l a => splitAt a fun k i =>
        sign k * N.eval W (endpoint D x l k i) (T η q) := by
  change terminalRead T η q (D.reverse x m) = _
  rw [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.through]
  refine Precision.Shuffle.congr fun l a ha => ?_
  rw [Precision.Shuffle.final,one_pow,one_smul,Precision.Shuffle.through]
  refine Precision.Shuffle.congr fun k i hi => ?_
  rw [Precision.Shuffle.evaluate,map_smul,smul_eq_mul,endpoint,
    D.exit_history x hd (show k ≤ m by omega) le_rfl]
  rfl

theorem group (hd : D.closed) (x : ℕ → N W) (T : Reading W) (t : ℝ) (n : ℕ) :
    collected T η (D.reverse x) t n =
      t^n * splitAt n (fun l m => partRead D T x l m) := by
  let f := fun l k i q => sign k * N.eval W (endpoint D x l k i) (T η q)
  have h : collected T η (D.reverse x) t n =
      t^n * splitAt n (fun a q => splitAt a fun l b =>
        splitAt b fun k i => f l k i q) := by
    rw [collected,splitAt,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi)),
      reverse_at hd]
  rw [h,Precision.Shuffle.group n (fun l b q => splitAt b fun k i => f l k i q)]
  refine congrArg (t^n * ·) (Precision.Shuffle.congr fun l m _ => ?_)
  rw [Precision.Shuffle.group m (f l)]
  refine Precision.Shuffle.congr fun k j _ => ?_
  simp only [f,splitAt,mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end

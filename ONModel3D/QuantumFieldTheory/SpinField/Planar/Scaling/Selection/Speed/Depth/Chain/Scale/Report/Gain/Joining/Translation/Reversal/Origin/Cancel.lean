module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Series

/-! Cancel the forward movement against the reversed row at each total degree. There is no support projection in this calculation, so every original passive letter is still present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {X : Finset Site} {B t z : ℝ} {α : ℂ}
    {D : Record F W η θ B X} {T : Reading W} {x : ℕ → N W}

theorem before_pair (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (x : ℕ → N W) (t : ℝ) (n : ℕ) :
    collected T η (D.reverse x) t n = t^n * N.eval _ (x n) (T θ 0) := by
  have he := (D.paired hs hv n).collect (D.physical x t n)
    (fun l _ => D.physical_follows x t n l) t
  refine Eq.trans ?_ (he.trans ?_)
  · refine sum_congr rfl fun i hi => congrArg (_ * ·) ?_
    have hw := Precision.Shuffle.weighted t (D.exit n) (D.physical x t n)
      (terminalRead T η (n-i)) (D.evaluate T n) (a := i) (j := n-i)
      (fun k _ μ => D.exit_read hs n k (n-i) μ)
    rw [D.recovered x t hd (Nat.le_of_lt_succ (mem_range.mp hi)),map_smul,smul_eq_mul] at hw
    exact hw
  change N.eval W (D.physical x t n n 0 0)
    (T (Acceleration.Start.width D.room (max n X.card) 0) 0) = _
  simp only [Acceleration.Start.width_zero,physical,history,↓reduceIte,map_smul,
    _root_.smul_apply,smul_eq_mul]

theorem before_sum (hd : D.closed) (hs : D.Scaled T) (hv : D.Velocity T)
    (hx : HasSum (fun n => t^n * N.eval _ (x n) (T θ 0)) z) :
    HasSum (collected T η (D.reverse x) t) z :=
  hx.congr_fun fun n => before_pair hd hs hv x t n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end

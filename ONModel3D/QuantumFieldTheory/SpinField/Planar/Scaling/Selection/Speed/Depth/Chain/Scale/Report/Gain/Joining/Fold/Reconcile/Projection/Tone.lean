module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Bridge
import Mathlib.Tactic.Positivity

/-! At a normalized label the rotated reading has the same lag, the same
weight and the same sign as the original unscaled family. The maximal
width of the frame pays for both readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
open PowerSeries Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open Flow.Mark.Orbit (polarity)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Flow.Family} {t : F.Tone} {i n : ℕ}

theorem load_le_fee (u : Wide) (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) :
    Layer.load F u.val t ≤ F.fee v := by
  rw [label_load u.val ht,Frame.fee,Flow.load,Flow.load]
  have hq := Flow.markPrice_pos F.ratio.property
  have hc := F.cost_pos
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u.le_one
      (zero_le_one.trans (Flow.expense_nonneg _ _)))) (by positivity)

theorem fee_empty (F : Frame κ) (hv : v.1 = 0) : 1 ≤ F.fee v := by
  have : IsEmpty (Fin v.1) := by rw [hv]; exact Fin.isEmpty'
  have hc : Flow.count v.2 = 0 := sum_of_isEmpty _
  rw [Frame.fee,Flow.load,hc,pow_zero,mul_one,
    show F.cost ^ v.1 = 1 from by rw [hv,pow_zero],one_mul,one_mul]
  exact Real.one_le_exp (zero_le_one.trans (Flow.expense_nonneg _ _))

variable (o : F.Tables) (u : Wide) (l s : ℕ)
    (R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (x : X)

theorem word_rotation (hi : i ≤ n)
    (ht : t.val.val = Flow.shrink F.ratio.val F.period F.period_pos v) (a : Group3) :
    let f := fun w => coeff i (words o u l (Lag.Clock.sample R p s n) x w)
    f v - twist a f v = Layer.load F u.val t *
      deviation a t (Lag.Clock.signed R p
        (Flow.period F.ratio.val F.period v - (((l+1)*F.long:ℕ):ℤ)) s i (fun _ => x)) := by
  have he : (Cubic.tone a t).val.val = Flow.shrink F.ratio.val F.period F.period_pos
      (Cube.family a v) := by
    rw [Cubic.shrink,← ht]
    rfl
  have hp : polarity a.2 t.val.val = polarity a.2 v := by
    rw [ht]
    exact Chain.Scale.Report.Gain.Joining.Turn.Integral.Zoom.move_sign a _ v
  dsimp only
  rw [twist,word_coord o u l s R p x hi ht,word_coord o u l s R p x hi he,
    Cubic.period,load_rotate,deviation_apply,hp,mul_sub,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end

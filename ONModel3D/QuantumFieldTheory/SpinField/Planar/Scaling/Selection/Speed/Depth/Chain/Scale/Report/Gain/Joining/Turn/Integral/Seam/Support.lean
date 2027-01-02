module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Side

/-! Evaluate all four terms on the moving outer template after removing each individual price cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam

open Finset Network Network.Flow
open Mark.Tree (nodes nodes_join)
open Mark.Orbit (polarity)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {T : Tuning κ} {o : F.Tables} {d : ℕ}
    {M : Motor F T d o} {W : Flow.Family → ℝ}
    {w v : Flow.Family} {q : Flow.Sphere}
    {i j : Fin F.ends.count}

set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Motor (capped word tip hull)
open Joint.Density (paid shut)
open Room (same_weight)
open MeasureTheory

variable (M W)

theorem expansion (ha : Room.Ample F T F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Room.Pane F true w q) (i : Fin F.ends.count) (k : Fin d) :
    (M.side true i).form W ((w,q),k) = (volume M i).form W ((w,q),k) +
      (-((word F true i).size : ℝ) * (W (capped F true i (w,q)) * M.drift.form W k) +
        (M.away.form W ((capped F true i (w,q),hull F T q),k) +
          ∑ a, M.touch.form W (Flow.root (capped F true i (w,q)) (tip F true i a (w,q)),k))) := by
  let p := ((w,q),k)
  have h₀ : (M.sideTerm true i none).form W p = (volume M i).form W p := by
    rw [Motor.sideTerm,paid,one_mul]
    · rfl
    change |(1:ℝ)| * ((F.hulledRow d).amp p * 1) * _ ≤ _
    rw [mul_one]
    exact same_weight (F.hulledRow d) (m := fun _ => 1) (p := p)
      (abs_one.trans_le ha.bounds.one)
  have h₁ : (M.sideTerm true i (some none)).form W p =
      -((word F true i).size : ℝ) * (W (capped F true i (w,q)) * M.drift.form W k) := by
    rw [Motor.sideTerm,paid W _ _ _ _ p (same_weight (F.hulledRow d)
      (m := fun _ => -((word F true i).size : ℝ)) (p := p) (ha.word_price true i))]
    exact congrArg (fun x => -((word F true i).size : ℝ) * (x * M.drift.form W k))
      (shut ha hf true i (w,q) o W)
  have h₂ : (M.sideTerm true i (some (some none))).form W p =
      M.away.form W ((capped F true i (w,q),hull F T q),k) := by
    rw [Motor.sideTerm,paid]
    · exact one_mul _
    exact ha.hull_price hf true i w q
  have h₃ (a : Fin (word F true i).size) :
      (M.sideTerm true i (some (some (some a)))).form W p =
      M.touch.form W (Flow.root (capped F true i (w,q)) (tip F true i a (w,q)),k) := by
    rw [Motor.sideTerm,paid]
    · exact one_mul _
    exact ha.tip_price hf hp hw i a
  change (∑ a, (M.sideTerm true i a).form W p) = _
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option,h₀,h₁,h₂]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_))
  exact sum_congr rfl fun a _ => h₃ a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

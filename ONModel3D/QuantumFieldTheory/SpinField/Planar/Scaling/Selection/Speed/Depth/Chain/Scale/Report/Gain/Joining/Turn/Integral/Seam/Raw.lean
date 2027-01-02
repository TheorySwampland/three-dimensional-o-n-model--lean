module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Drift

/-! Remove the actual weight gates in the three raw terms and in the change of point normalization. -/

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

open MeasureTheory
open Joint.Density (paid)
open Motor (heavy)

variable (M W)

theorem raw_form (ha : Room.Ample F T F.bound) (p : Hulled × Fin d) :
    M.raw.form W p =
      M.bulk.form W p + M.touches.form W p + M.away.form W p := by
  have h (X : F.Quantity o (Hulled × Fin d))
      (hp : Weight.Pays X.weight (heavy F d) (fun _ => 1) F.bound p) :
      (F.scale X (heavy F d) (fun _ => 1) measurable_const).form W p = X.form W p :=
    (paid W X _ _ _ p hp).trans (one_mul _)
  obtain ⟨h₁,h₂,h₃⟩ := ha.raw M p
  rw [Motor.raw,Symbol.sum]
  dsimp only
  rw [Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h M.bulk h₁)
    (h M.touches h₂)) (h M.away h₃)

theorem answer_form (ha : Room.Ample F T F.bound) (w : Flow.Family)
    (q : Flow.Sphere) (k : Fin d) :
    M.answer.form W ((w,q),k) =
      M.bulk.form W ((w,q),k) + M.touches.form W ((w,q),k) + M.away.form W ((w,q),k) +
        (-(pointCount w : ℝ)) * (W w * M.drift.form W k) := by
  rw [Motor.answer,Symbol.sum]
  dsimp only
  rw [Fintype.sum_bool]
  refine congrArg₂ (· + ·) (raw_form M W ha ((w,q),k)) ?_
  exact paid W _ _ _ _ ((w,q),k) (ha.drift ((w,q),k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

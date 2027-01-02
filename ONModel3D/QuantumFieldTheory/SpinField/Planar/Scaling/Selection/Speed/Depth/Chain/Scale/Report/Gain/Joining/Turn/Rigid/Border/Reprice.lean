module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Cast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Link

/-! The marked seam uses the link kernel of the original frame, evaluated at the two repriced endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000
open Calibration.Parent.Seed.Kernel (PairInvariant)
open Transfer.RealArc (lift)

theorem cast_top (he : G.ends = F.ends) (i : Fin G.ends.count) :
    G.topWord i Frame.unit.2 = F.topWord (Fin.cast (congrArg Ends.count he) i) Frame.unit.2 := by
  cases G
  cases F
  dsimp only at he
  subst_vars
  rfl

theorem cast_pair (he : G.ends = F.ends) {M : Pair F → ℝ} (hM : PairInvariant F M) :
    PairInvariant G (fun i => M (lift he i.1,lift he i.2)) := by
  intro γ f
  let b := finCongr (congrArg Ends.count he)
  let q := Equiv.prodCongr b b
  have ht := hM γ f
  rw [← Equiv.sum_comp q,← Equiv.sum_comp q (fun i => M i *
    f (nodes (F.topWord i.1 Frame.unit.2)) (nodes (F.lowWord i.2)))] at ht
  simp only [cast_top he,cast_low he]
  exact ht

theorem pair_sum {d : ℕ} {M : Fin d → Pair F → ℝ}
    (hM : ∀ j, PairInvariant F (M j)) (v : Fin d → ℝ) :
    PairInvariant F (fun i => ∑ j, v j * M j i) := by
  intro γ f
  simp only [sum_mul,mul_assoc]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum,← mul_sum]
  simpa only [mul_assoc] using congrArg (v j * ·) (hM j γ f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end

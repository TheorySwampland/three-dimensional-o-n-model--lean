module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer

/-! Open the far formula into the occupied integral, the vacuum subtraction and the signed reading of the enclosing templates. -/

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
open Network.Flow.Frame (wrap measurable_wrap shellsOnly measurable_shellsOnly)
open Room (same_weight)

variable (M W)
local notation "X" => F.exterior T M.density M.density_weight (F.flat o) rfl
    wrap measurable_wrap Prod.snd measurable_snd 0 F.hulled
local notation "Y" => F.exterior T M.density M.density_weight (F.flat o) rfl
    shellsOnly measurable_shellsOnly Prod.snd measurable_snd 0 Weight.one
local notation "Z" => F.distantTerm T M.density M.density_weight M.far M.far_weight

omit [Fintype κ] [DiscreteMeasurableSpace κ] in
theorem distant (ha : Room.Ample F T F.bound) (w : Flow.Family) (q : Flow.Sphere) (k : Fin d) :
    M.away.form W ((w,q),k) =
      (X).form W ((w,q),k) + (-1 * (W w * (Y).form W ((w,q),k)) +
        ∑ i, M.far.form W (i,k) * (F.swing o i).form W (w,q)) := by
  let p := ((w,q),k)
  have h₁ := abs_one.trans_le ha.bounds.one
  have h₂ : |(-1:ℝ)| ≤ 1 := (abs_neg _).trans_le abs_one.le
  have hx : (Z none).form W p = (X).form W p := by
    rw [Frame.distantTerm,paid W _ _ _ _ p (same_weight (F.hulledRow d)
      (m := fun _ => 1) (p := p) h₁),one_mul]
  have hy : (Z (some none)).form W p = -1 * (W w * (Y).form W p) := by
    rw [Frame.distantTerm,paid]
    · rfl
    exact ha.drop w q h₂
  have hz (i) : (Z (some (some i))).form W p = M.far.form W (i,k) *
      (F.swing o i).form W (w,q) := by
    rw [Frame.distantTerm,paid W _ _ _ _ p (same_weight (F.hulledRow d)
      (m := fun _ => 1) (p := p) h₁),one_mul,mul_comm]
    rfl
  change (∑ a, (Z a).form W p) = _
  rw [Fintype.sum_option,Fintype.sum_option,hx,hy]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  exact sum_congr rfl fun i _ => hz i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

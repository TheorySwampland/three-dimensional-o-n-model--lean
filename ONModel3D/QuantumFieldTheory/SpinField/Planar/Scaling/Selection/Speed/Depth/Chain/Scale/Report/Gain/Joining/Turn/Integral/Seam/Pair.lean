module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Hull

/-! Read the pairing of two facing templates at the common center and compare their full answers under the signed rotation. -/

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

open Rigid (pairNodes pairSign transformed turning)
open Acceleration.Start.Transfer (Pair)
open Network.Flow.Frame (unit)

local notation "q₀" => Motor.hull F T unit

theorem Covariance.pair (H : Covariance M W) (g : Group3) (a b : Pair F)
    (he : transformed g (pairNodes F a) = pairNodes F b) (k : Fin d) :
    facing M W k a = pairSign F g a * facing M W k b := by
  let z (i : Pair F) := join (F.topWord i.1 unit.2) (F.lowWord i.2)
  have hh (i : Pair F) : Room.Housed F T (z i) q₀ :=
    H.ample.margins.facing H.fit H.placement i
  have hp (i : Pair F) : Plain (z i) :=
    (F.topWord_plain i.1 unit.2).join (F.lowWord_plain i.2)
  have hn : (nodes (z a)).image (turning g).item = nodes (z b) := by
    unfold z
    rw [Rigid.turned_item,nodes_join,nodes_join,image_union]
    exact congrArg₂ (· ∪ ·) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hq : (turning g).sphere q₀ = q₀ := Prod.ext (Sphere.origin g) rfl
  have h := H.answer (turning g) (hh a) (hh b) (hp a) (hp b) hn hq k
  unfold z at h
  rw [polarity_join] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

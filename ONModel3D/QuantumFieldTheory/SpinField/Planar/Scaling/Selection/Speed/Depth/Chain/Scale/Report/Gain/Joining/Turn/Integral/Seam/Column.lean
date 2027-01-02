module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pattern

/-! The tip coefficients use a signed measure with the external color factor. Only the selected representatives are compared. -/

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

namespace Covariance


variable (H : Covariance M W) (R : Rigid)
    (hw : Room.ClearAt F w q) (hv : Room.ClearAt F v (R.sphere q))
    (he : (nodes w).image R.item = nodes v)

include H hw hv he

theorem tips (b : Fin 2) (k : Fin d) :
    (∑ i, (Acceleration.Start.Contact.dual M).form W (i,b,k) * (F.stems T i M.first M.first_weight).form W (w,q,b)) =
    polarity R.turn.2 w * R.turn.2.sign b *
      ∑ i, (Acceleration.Start.Contact.dual M).form W (i,R.turn.2.perm b,k) *
        (F.stems T i M.first M.first_weight).form W (v,R.sphere q,R.turn.2.perm b) := by
  let f := fun i => (F.stems T i M.first M.first_weight).form W (w,q,b)
  let g := fun i => (F.stems T i M.first M.first_weight).form W (v,R.sphere q,R.turn.2.perm b)
  rw [mul_assoc,mul_sum]
  simp_rw [← mul_assoc (R.turn.2.sign b)]
  refine Rigid.weighted (fun i => (Acceleration.Start.Contact.dual M).form W (i,b,k))
    (fun i => R.turn.2.sign b * (Acceleration.Start.Contact.dual M).form W (i,R.turn.2.perm b,k))
    (fun i => polarity R.turn.2 (F.lowWord i))
    (fun i => (nodes (F.lowWord i)).image (Cube.item R.turn))
    (fun i => nodes (F.lowWord i)) (polarity R.turn.2 w) f g
    (fun i => Cube.square _ _) ?_ ?_ (fun _ _ h => H.stems_equal hv _ h)
    (fun _ _ h => H.stems R hw hv he b h)
  · intro φ
    rw [H.near.tip R.turn b k φ,mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  intro i j h
  have hu := Rigid.unturn R.turn h
  exact congrArg₂ (· * ·)
    (Rigid.signs_eq R.turn H.fit ((H.fit.inner i).legal _) ((H.fit.inner j).legal _) hu)
    (H.stems_equal hw b hu)

end Covariance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Seam
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern

/-! Rotating the two endpoint patterns rotates the entire ordered bridge.
Every intervening sphere is fixed, so the only signs are at the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Finset Network Network.Flow
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Mark.Group (pattern)
open Mark.Orbit (polarity)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ}

open Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Chain.Scale.Report.Gain.Joining.Turn.Integral.Endpoint (ring_sign)

theorem family_pattern (g : Group3) (p : Flow.Pattern) (a t : Spacing) :
    Cube.family g (p.at a (0,t)) = (pattern g p).at a (0,t) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  refine congrArg Sum.inl (Prod.ext (show point_linear g.1 (0 + t.val • p.point i) =
    0 + t.val • point_linear g.1 (p.point i) from ?_) rfl)
  rw [zero_add,zero_add,map_smul]

theorem family_ring (g : Group3) (t : Spacing) (n : ℕ) :
    Cube.family g (Flow.ring (0,t) n) = Flow.ring (0,t) n := by
  cases n with
  | zero => exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))
  | succ n =>
    exact Sigma.ext rfl (heq_of_eq (funext fun _ =>
      congrArg Sum.inr (Prod.ext (map_zero (point_linear g.1)) rfl)))

theorem polarity_pattern (g : Group3) (p : Flow.Pattern) (a : Spacing) (q : Flow.Sphere) :
    polarity g.2 (p.at a q) = factor g.2 p.color := rfl

theorem family_ladder (g : Group3) (F : Frame κ) (v w : Flow.Pattern) (n : ℕ) :
    Cube.family g (F.ladder v w n) = F.ladder (pattern g v) (pattern g w) n := by
  cases n with
  | zero => rw [Frame.ladder,Frame.ladder,Cube.family_join,Frame.unit,family_pattern,family_pattern]
  | succ n =>
    rw [Frame.ladder,Frame.ladder,reachOut,reachOut,Cube.family_join,Cube.family_join]
    simp only [resize,Frame.unit,family_pattern,family_ring]

theorem polarity_ladder (g : Group3) (F : Frame κ) (v w : Flow.Pattern) (n : ℕ) :
    polarity g.2 (F.ladder v w n) = factor g.2 v.color * factor g.2 w.color := by
  cases n with
  | zero => rw [Frame.ladder,polarity_join,polarity_pattern,polarity_pattern]
  | succ n =>
    rw [Frame.ladder,reachOut,polarity_join,polarity_join,ring_sign,one_mul,
      polarity_pattern,polarity_pattern]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end

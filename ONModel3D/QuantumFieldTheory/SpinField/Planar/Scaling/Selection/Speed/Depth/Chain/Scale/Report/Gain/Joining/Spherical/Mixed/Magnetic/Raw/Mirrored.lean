module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.State

/-! Reflect the complete open state of a raw graph, before any exterior test or evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (spatial Coherent)
open Projection.Registration (Model)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C A Δ : ℝ}

set_option maxHeartbeats 1800000 in
theorem state_mirror (he : F.ends = b.ends) (hc : Coherent b)
    (p : Grade.Raw t b η C A Δ) (z : Atlas.Space) (g : Graph) :
    g.mirror.state (Atlas.flip z) b p.L p.D F =
      spatial Reflection.axis (g.state z b p.L p.D F) := by
  have hL : ∀ x, p.L (spatial Reflection.axis x) = p.L x := Calibration.Symmetry.Cube.Raw.law_turn Reflection.axis p.exchangeable p.conformal
  have hh := Reflection.program he hc p.right hL
    (a := draw (kinds g.word) g.word.2) (a' := draw (kinds g.word) g.mirror.word.2)
    (v := fun i => g.pole (pick (chained (kinds g.word)) i)) (z := z)
    (p := draw (kinds g.word) (g.place z).2)
    (p' := draw (kinds g.word) (g.mirror.place (Atlas.flip z)).2)
    (fun i => by
      let j := pick (Network.Flow.single (kinds g.word)) i
      change spatial Reflection.axis (token ℝ ((g.place z).2 j).pin) =
        token ℝ ((g.mirror.place (Atlas.flip z)).2 j).pin
      rw [Reflection.index,Reflection.leg])
    (fun i => Reflection.seat (g.word.2 (pick (chained (kinds g.word)) i)))
    (Reflection.order g z F.protect F.ratio.val)
  rw [Graph.state_indexed,Graph.state_indexed,Reflection.shape]
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end

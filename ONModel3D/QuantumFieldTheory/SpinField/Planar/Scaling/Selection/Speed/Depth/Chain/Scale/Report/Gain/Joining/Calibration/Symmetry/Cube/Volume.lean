module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Local
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Signed coordinate permutations preserve the Euclidean union of
balls in the gap integral as well as the ambient cube norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network.Volume MeasureTheory Metric Set
open QFTInfra.Foundation (Point radius)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply)
open Letter.Packet.Field.Annulus.Symmetry (radius_point)
open scoped Classical

variable (g : Recovery.Letter.Restart.Symmetry.Space)

theorem radius_spin (x : Point 2) :
    QFTInfra.Foundation.radius (point_linear g x) = QFTInfra.Foundation.radius x :=
  radius_point g x

def spin : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).trans
    ((point_linear g).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm)
  norm_map' x := by
    have hn (z : Point 2) : ‖Network.Volume.center z‖ = QFTInfra.Foundation.radius z := by
      simpa only [sub_zero,show Network.Volume.center 0 = 0 from rfl,dist_zero_right] using dist_center z 0
    change ‖Network.Volume.center (point_linear g (WithLp.ofLp x))‖ = ‖Network.Volume.center (WithLp.ofLp x)‖
    rw [hn,hn,radius_spin]

variable {ι : Type*}

theorem balls_turn (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) :
    spin g ⁻¹' balls (fun i => point_linear g (z i)) s u = balls z s u := by
  ext x
  simp only [balls,mem_preimage,mem_iUnion,mem_ofPred_eq,mem_ball]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  change dist (spin g x) (spin g (Network.Volume.center (z i))) < u ↔ _
  rw [(spin g).isometry.dist_eq]

variable [Fintype ι]

theorem mass_turn (z : ι → Point 2) (s : ι → ℝ) (u : ℝ) :
    Network.Volume.mass (fun i => point_linear g (z i)) s u = Network.Volume.mass z s u := by
  rw [Network.Volume.mass,Network.Volume.mass,measureReal_def,measureReal_def,← balls_turn g z s u,
    (spin g).measurePreserving.measure_preimage
      (measurableSet_balls (fun i => point_linear g (z i)) s u).nullMeasurableSet]

theorem omega_turn (z : ι → Point 2) (s : ι → ℝ) (D : ℝ) :
    omega (fun i => point_linear g (z i)) s D = omega z s D := by
  simp only [omega,density,mass_turn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end

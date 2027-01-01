module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Pullback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Wall

/-! The transported projection commutes with the simultaneous
reflection of the common pole and the original sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection

open Finset Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (spatial rotate Coherent spatial_affine)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ}
  {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)}
  (he : F.ends = b.ends) (hc : Coherent b) (hD : ∀ y, gram F L (D y) = y)
  (hL : ∀ x, L (spatial axis x) = L x)

include he hc hD hL

theorem project_mirror (z w : Atlas.Space) (q : Sphere) (x : Space ℝ) :
    spatial axis (project b L D w z q x) =
      project b L D (Atlas.flip w) (Atlas.flip z) (rotate axis q) (spatial axis x) := by
  let A := (lift ℝ z w).comp (affine ℝ q)
  let B := (lift ℝ (Atlas.flip z) (Atlas.flip w)).comp (affine ℝ (rotate axis q))
  have ht (y) : spatial axis (A y) = B (spatial axis y) := by
    rw [show A y = _ from AlgHom.comp_apply _ _ y,lifted,spatial_affine]
    rfl
  rw [project,project,map_sub]
  refine congrArg (spatial axis x - ·) ?_
  simpa only [A,B,Function.comp_def,AlgHom.comp_apply,Book.affine_front,Book.affine_rear]
    using intertwine he hc hD hL ht x

theorem chain_mirror (B : Spacing) (z w : Atlas.Space) (q : Sphere) (x : Space ℝ) (n : ℕ) :
    spatial axis (chain b L D B w z q x n) =
      chain b L D B (Atlas.flip w) (Atlas.flip z) (rotate axis q) (spatial axis x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,project_mirror he hc hD hL,ih]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection
end

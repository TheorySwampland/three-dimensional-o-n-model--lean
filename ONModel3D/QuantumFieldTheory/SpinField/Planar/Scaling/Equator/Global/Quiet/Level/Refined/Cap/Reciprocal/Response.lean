module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reciprocal.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reciprocal.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Affine

/-! For the compact spherical source the inverse-face reading is the same axial component evaluated at the complementary radius. The statement uses no normalization of that component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r k : ℝ} {w : ℂ} {d : Scalar.Law Q c Δ}

open Channel (shape compact)
open Ward (Component)

theorem response (A : Component Q Δ) (d : Scalar.Law Q c Δ) (e : Bool)
    (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    A.response w R c (shape e a.f) (compact e a) =
      A.response 0 1 c (shape e (near d w hR a).f) (compact e _) :=
  scale w hR _ _ (A.centred d e w hR a)

theorem diagonal (A : Component Q Δ) (d : Scalar.Law Q c Δ)
    (w : ℂ) (hR : 0 < R) (a : Test Q c) :
    A.diagonal w R a = A.diagonal 0 1 (near d w hR a) := by
  have h := response A d true w hR a
  rw [Component.diagonal,Component.diagonal,Port.near_norm]
  exact congrArg (· / ‖a.wave‖^2) h

theorem swap (A : Component Q Δ) (d : Scalar.Law Q c Δ)
    (hT : 1 ≤ T) (n : ℕ) (w : ℂ) (hR : 0 < R) :
    A.diagonal w R ((Trial.cut d hT n).circle d w hR) =
      A.diagonal w (radius w R) (Trial.cut d hT n) := by
  rw [diagonal A d w hR,diagonal A d w (pos w hR),normalized]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal
end

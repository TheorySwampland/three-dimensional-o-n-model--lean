module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Place

/-! Both the single source and its reflection pair can be read in the
coordinate disk before or after evaluating the transferred state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set
open QFTInfra.Foundation (Point radius)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c R : ℝ} {f g : RealTest}
    (T : Component Q Δ)

open Channel (shape compact)
open Pose (near)

theorem shape_gap (e : Bool) (a : Test Q c) : ∃ r, Clear r (shape e a.f) := by
  obtain ⟨r,hr⟩ := gap a
  refine ⟨r,?_⟩
  cases e
  · exact fun x hx => (hr x hx).trans_le (le_abs_self _)
  exact pair_support hr

theorem Component.centred (d : Scalar.Law Q c Δ) (e : Bool) (w : ℂ) (hR : 0 < R)
    (a : Test Q c) (y : ℂ) :
    T.density c (shape e (near d w hR a).f) (compact e _) y =
      R^3 * T.density c (shape e a.f) (compact e _) (R • y + w) := by
  obtain ⟨r,hr⟩ := shape_gap e (near d w hR a)
  obtain ⟨u,hu⟩ := shape_gap e a
  exact T.placed w y ⟨R,hR⟩ c _ _ hr hu (Port.place_record T.system d e w hR a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end

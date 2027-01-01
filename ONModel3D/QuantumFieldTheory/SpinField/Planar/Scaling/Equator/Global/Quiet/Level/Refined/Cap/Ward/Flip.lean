module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Invert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Kelvin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Fixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Apply unit inversion to a compact exponential and to its time
double. The power of six comes from energy three at one inserted
point, independent of the number of source factors. -/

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
open QFTInfra.CFT (inversion)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)

private theorem density_lift (y : ℂ) : inversion (planeLift y) = planeLift (Corner.flip y) := by
  have he : radius (planeLift y)^2 = ‖y‖^2 := Disk.plane_radius y
  rw [inversion,he,Corner.flip_eq]
  have h := affine_lift 0 y ((‖y‖^2)⁻¹)
  rw [add_zero,Cayley.origin,add_zero] at h
  exact h.symm

private theorem packet_eq (s : Radial.System Q Δ) (c : ℝ)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (h : f = g) :
    packet s c f hf = packet s c g hg := by
  subst g
  rfl

theorem Component.flipped (d : Scalar.Law Q c Δ) (e : Bool)
    (a : Test Q c) {y : ℂ} (hy : y ≠ 0) :
    T.density c (shape e (Cayley.radial d a).f) (compact e _) (Corner.flip y) =
      ‖y‖^6 * T.density c (shape e a.f) (compact e _) y := by
  obtain ⟨r,hr⟩ := shape_gap e (Cayley.radial d a)
  obtain ⟨u,hu⟩ := shape_gap e a
  have h : planeLift y ≠ 0 := by
    intro hz
    have ht : radius (planeLift y)^2 = ‖y‖^2 := Disk.plane_radius y
    rw [hz] at ht
    have hy' := norm_pos_iff.mpr hy
    exact (sq_pos_of_pos hy').ne' (by simpa [QFTInfra.Foundation.radius] using ht.symm)
  have he := Channel.radial_shape d e a
  have hb : tsupport ⇑(kelvin Δ (shape e a.f)) ⊆ remote (inversion (planeLift y)) r := by
    rw [he,density_lift]
    exact hr.remote _
  have hi := invert_packet T h rfl (Channel.good e a) (hu.remote y) hb c
  have hi' : radius (planeLift y)^6 = ‖y‖^6 :=
    calc
      _ = (radius (planeLift y)^2)^3 := by rw [← pow_mul]
      _ = (‖y‖^2)^3 := congrArg (·^3) (Disk.plane_radius y)
      _ = _ := by rw [← pow_mul]
  rw [density_lift,hi',packet_eq T.system c _ (compact e _) he] at hi
  rw [T.density_eq _ _ hr,T.density_eq _ _ hu,insertion,insertion,inner_neg_left,
    inner_neg_left,hi,mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end

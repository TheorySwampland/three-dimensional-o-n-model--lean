module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Area
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Conjugating unit inversion by the disk chart gives the
great-circle identity in physical plane coordinates. -/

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

private theorem circle_point (w y : ℂ) :
    Sphere.size w • Corner.flip ((Sphere.size w)⁻¹ • (y-w)) + w = Sphere.turn w y := by
  rw [Corner.flip_smul,inv_inv,Corner.flip_eq,smul_smul,smul_smul,← sq,Sphere.size_sq,
    Sphere.turn_eq,Sphere.ratio,div_eq_mul_inv]

private theorem circle_power {y w : ℂ} (h : y ≠ w) :
    ‖(Sphere.size w)⁻¹ • (y-w)‖^6 * (Sphere.ratio w y)^3 = 1 := by
  have hp := Sphere.size_pos w
  have hu := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,Sphere.ratio,← Sphere.size_sq]
  field_simp

theorem Component.turned (d : Scalar.Law Q c Δ) (e : Bool) (a : Test Q c)
    (w : ℂ) {y : ℂ} (hy : y ≠ w) :
    T.density c (shape e a.f) (compact e _) y = Sphere.ratio w y ^ 3 *
      T.density c (shape e (a.circle d w (Sphere.size_pos w)).f) (compact e _) (Sphere.turn w y) := by
  let u := (Sphere.size w)⁻¹ • (y-w)
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero (Sphere.size_pos w).ne') (sub_ne_zero.mpr hy)
  have he := T.flipped d e (near d w (Sphere.size_pos w) a) hu
  rw [← Port.centre_near,T.centred d e w (Sphere.size_pos w),T.centred d e w (Sphere.size_pos w),
    show Sphere.size w • u + w = y by unfold u; rw [smul_inv_smul₀ (Sphere.size_pos w).ne',sub_add_cancel],
    show Sphere.size w • Corner.flip u + w = Sphere.turn w y from circle_point w y] at he
  have h : ‖u‖^6 * (Sphere.ratio w y)^3 = 1 := circle_power hy
  apply mul_left_cancel₀ (pow_ne_zero 3 (Sphere.size_pos w).ne')
  rw [mul_left_comm (Sphere.size w ^ 3),he,← mul_assoc,mul_comm (Sphere.ratio w y ^ 3),h,one_mul]

theorem Sphere.to_origin {z : ℂ} (h : z ≠ 0) :
    ∃ w, z ≠ w ∧ Sphere.turn w z = 0 := by
  let w : ℂ := -(4:ℝ) • Corner.flip z
  have hw : w ≠ 0 := smul_ne_zero (by norm_num : -(4:ℝ) ≠ 0) (Corner.flip_ne h)
  have hf : Sphere.turn w 0 = z := by
    have hp := norm_pos_iff.mpr hw
    rw [Sphere.turn_eq,zero_sub,smul_neg,neg_add_eq_sub,show w - Sphere.ratio w 0 • w =
      ((1:ℝ) - Sphere.ratio w 0) • w from by rw [sub_smul,one_smul]]
    have he : (1:ℝ) - Sphere.ratio w 0 = -4 * (‖w‖^2)⁻¹ := by
      rw [Sphere.ratio,zero_sub,norm_neg]
      field_simp
      ring
    rw [he,mul_smul,← Corner.flip_eq]
    unfold w
    rw [Corner.flip_smul,Corner.flip_twice,smul_inv_smul₀ (by norm_num : (-4:ℝ) ≠ 0)]
  have h₁ : z ≠ w := by
    intro hh
    exact hw ((EuclideanGeometry.inversion_eq_center (Sphere.size_pos w).ne').mp (hf.trans hh)).symm
  refine ⟨w,h₁,?_⟩
  rw [← hf]
  exact EuclideanGeometry.inversion_involutive w (Sphere.size_pos w).ne' (0:ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end

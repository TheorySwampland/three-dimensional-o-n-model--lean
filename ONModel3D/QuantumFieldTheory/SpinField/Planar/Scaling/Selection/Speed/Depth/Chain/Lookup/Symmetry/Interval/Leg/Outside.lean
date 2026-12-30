module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Coefficient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! The reflected one-leg atom is one ordinary exterior spin test.
The radial normalization is included in its scalar test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Stress.Geometry (radius_smul radius_pos)
open Stress.Insertion.Radial (inv_radius)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest placeTest_apply
  placeTest_image placeTest_compact placeTest_support)
open Stress.Shear.Net.Window (placed radial)
open Stress.Fusion.Odd
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System inward_single)
open Depth.Radial.Magnetic.Spin (leg leg_interior leg_pair)
open scoped RealInnerProductSpace

variable {d Δ : ℝ} {Q : FieldLaw 2} (a : Detector d)

theorem Detector.pair (s : System Q Δ) (i j : Fin 2) :
    ⟪Magnet.state (normalizedKernel Q) Δ j,radial (normalizedKernel Q) Δ (a.atom i).val⟫ =
      if j = i then 1 else 0 := by
  let u : Spacing := ⟨1,one_pos⟩
  have he : placeTest Δ u 0 a.test = a.test := by
    refine SchwartzMap.ext fun y => ?_
    simpa only [u,one_smul,add_zero,Real.one_rpow,one_mul] using placeTest_image Δ u 0 a.test y
  have hb : (a.atom i).val.place Δ u 0 = (a.atom i).val := by
    simp only [Detector.atom,Stress.Multiple.Expansion.Window.Block.place,
      Stress.Multiple.Expansion.Window.Block.map,Function.comp_def,he]
  have hp : leg s i a.test = placed s.regular.products Δ 0 u (a.atom i) := by
    rw [placed,hb]
    rfl
  let P := (⟨leg s i a.test,leg_interior s i a.compact a.away (r := u) a.inside⟩ :
    Letter.Packet.Field.Radial.interior Q 0 u)
  rw [real_inner_comm,← inward_single s 0 u P (a.atom i) hp]
  exact (leg_pair s i a.compact a.away (r := u) a.inside j).trans (by simp [a.mass,u])

def Detector.window (Δ : ℝ) : RealTest := placeTest Δ ball 0 (kelvin Δ a.test)

theorem Detector.window_compact (Δ : ℝ) : HasCompactSupport ⇑(a.window Δ) :=
  placeTest_compact _ _ _ ((kelvin_acts Δ).good ⟨a.compact,a.away⟩).1

theorem Detector.window_nonneg (Δ : ℝ) (x : Point 2) : 0 ≤ a.window Δ x := by
  rw [Detector.window,placeTest_apply,kelvin_acts Δ a.test ⟨a.compact,a.away⟩]
  exact mul_nonneg (Real.rpow_nonneg ball.property.le _)
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (a.nonneg _))

theorem Detector.window_far {x : Point 2} (hx : x ∈ tsupport ⇑(a.window Δ)) : d < ‖x‖ := by
  have hg : UniqueCFT.Kelvin.Good a.test := ⟨a.compact,a.away⟩
  obtain ⟨y,hy,rfl⟩ := placeTest_support Δ ball 0 ((kelvin_acts Δ).good hg).1 hx
  obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support hg hy
  have hn := hg.nonzero hv
  have hh := (lt_inv_comm₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 d))
    (Stress.Geometry.radius_pos hn)).mpr (a.small v hv)
  simp only [add_zero]
  refine lt_of_mul_lt_mul_left (a := (2:ℝ)) (lt_of_lt_of_le ?_
    (Collision.Ring.radius_le_two_norm _)) zero_le_two
  change 2*d < QFTInfra.Foundation.radius (ball.val • inversion v)
  rw [radius_smul ball.property.le,inv_radius hn]
  exact mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hh) zero_lt_two

def Detector.probe (Δ : ℝ) : RealTest := weight Δ • a.window Δ

theorem Detector.probe_compact (Δ : ℝ) : HasCompactSupport ⇑(a.probe Δ) :=
  (a.window_compact Δ).smul_left (f := fun _ => weight Δ)

theorem Detector.probe_nonneg (Δ : ℝ) (x : Point 2) : 0 ≤ a.probe Δ x :=
  mul_nonneg (weight_pos Δ).le (a.window_nonneg Δ x)

theorem Detector.probe_far {x : Point 2} (hx : x ∈ tsupport ⇑(a.probe Δ)) : d < ‖x‖ :=
  a.window_far (tsupport_smul_subset_right (fun _ => weight Δ) ⇑(a.window Δ) hx)

theorem Detector.probe_apply (Δ : ℝ) (i : Fin 2) (ω : Field 2) :
    ω (componentTest i (a.probe Δ)) = weight Δ * outside Δ (a.atom i) ω := by
  have he : outside Δ (a.atom i) ω = ω (componentTest i (a.window Δ)) := Fin.prod_univ_one _
  rw [he]
  change Critical.component (N := 2) i ω (weight Δ • a.window Δ) = weight Δ * Critical.component (N := 2) i ω (a.window Δ)
  rw [map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end

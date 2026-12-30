module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Place
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Ring

/-! Normalize a future test, invert it, and return to the same
coordinates. The density acquires the conformal factor to the power
three minus the magnetic dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped Topology
open Stress.Geometry (interaction_radius radius_smul)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts placeTest placeTest_apply
  placeTest_image placeTest_support placeTest_compact)
open Selection.Letter.Packet.Field.Plane.Vertex (inversion_upper)
open UniqueCFT.Kelvin (Good)
open Projection (Inside)

variable (Δ : ℝ) (w : ℂ) {s : ℝ} (hs : 0 < s) {f : RealTest}

def centreTest (f : RealTest) : RealTest :=
  stretch Δ hs (SchwartzMap.compSubConstCLM ℝ (-planeLift w) f)

theorem centreTest_apply (f : RealTest) (x : Point 2) :
    centreTest Δ w hs f x = (s^(Δ-3))⁻¹ * f (s • x + planeLift w) := by
  rw [centreTest,stretch_apply,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add]

theorem centreTest_inside (hf : Inside future f) : Inside future (centreTest Δ w hs f) := by
  have h : Inside future (SchwartzMap.compSubConstCLM ℝ (-planeLift w) f) := by
    refine ⟨hf.1.comp_homeomorph (Homeomorph.subRight (-planeLift w)),fun x hx => ?_⟩
    have hx' : x - -planeLift w ∈ tsupport ⇑f :=
      tsupport_comp_subset_preimage ⇑f (continuous_id.sub continuous_const) hx
    have hp := hf.2 hx'
    change 0 < x 0 - -0 at hp
    rwa [neg_zero,sub_zero] at hp
  exact stretch_inside Δ hs (D := future) (D' := future)
    (fun x hx => pos_of_mul_pos_right (show 0 < s * x 0 from hx) hs.le) h

theorem centreTest_good (hf : Inside future f) : Good (centreTest Δ w hs f) := by
  have hi := centreTest_inside Δ w hs hf
  exact ⟨hi.1,fun hz => lt_irrefl (0:ℝ) (hi.2 hz)⟩

def circleTest (f : RealTest) : RealTest :=
  placeTest Δ ⟨s,hs⟩ (planeLift w) (kelvin Δ (centreTest Δ w hs f))

theorem centreTest_circle (f : RealTest) :
    centreTest Δ w hs (circleTest Δ w hs f) = kelvin Δ (centreTest Δ w hs f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [centreTest_apply,circleTest,placeTest_image,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hs _).ne']

theorem circleTest_inside (hf : Inside future f) : Inside future (circleTest Δ w hs f) := by
  have hg := centreTest_good Δ w hs hf
  have h := ((kelvin_acts Δ).good hg).1
  refine ⟨placeTest_compact Δ ⟨s,hs⟩ _ h,fun x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := placeTest_support Δ ⟨s,hs⟩ (planeLift w) h hx
  obtain ⟨z,hz,rfl⟩ := (kelvin_acts Δ).support hg hy
  have hp := inversion_upper ((centreTest_inside Δ w hs hf).2 hz)
  change 0 < s * (QFTInfra.CFT.inversion z) 0 + 0
  rw [add_zero]
  exact mul_pos hs hp

include hs in
theorem factor_normal (x : Point 2) :
    factor w s x = (radius (s⁻¹ • (x - planeLift w))^2)⁻¹ := by
  rw [factor,interaction_radius,interaction_radius,radius_smul (inv_nonneg.mpr hs.le),mul_pow,
    inv_pow,mul_inv,inv_inv,div_eq_mul_inv]

theorem circleTest_apply (hf : Inside future f) (x : Point 2) :
    circleTest Δ w hs f x = factor w s x ^ (3-Δ) * f (turn w s x) := by
  let y := s⁻¹ • (x - planeLift w)
  have hr : 0 ≤ radius y := Real.sqrt_nonneg _
  have ht : s • (QFTInfra.CFT.inversion y) + planeLift w = turn w s x := by
    rw [QFTInfra.CFT.inversion,turn,factor_normal w hs,smul_comm s]
    change (radius y ^ 2)⁻¹ • (s • s⁻¹ • (x - planeLift w)) + _ = _
    rw [smul_inv_smul₀ hs.ne']
  have he : factor w s x ^ (3-Δ) = radius y ^ (2*Δ-6) := by
    rw [factor_normal w hs,Real.inv_rpow (sq_nonneg _),← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast_mul hr]
    congr 1
    push_cast
    ring
  rw [circleTest,placeTest_apply]
  change s^(Δ-3) * kelvin Δ (centreTest Δ w hs f) y = _
  rw [kelvin_acts Δ _ (centreTest_good Δ w hs hf),centreTest_apply]
  change s^(Δ-3) * (radius y ^ (2*Δ-6) * ((s^(Δ-3))⁻¹ *
    f (s • (QFTInfra.CFT.inversion y) + planeLift w))) = _
  rw [ht,he,mul_left_comm, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hs _).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

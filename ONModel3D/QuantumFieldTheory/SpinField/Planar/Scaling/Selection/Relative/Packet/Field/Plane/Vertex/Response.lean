module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation

/-! The degree-three response of a bounded region can be tested
at any larger aperture. Scaling acts on this functional by the
third power. A lowest state also makes it translation invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow flow_symm)
open Annulus.Symmetry.Physical.Translation (Represents dense shift test_pair)
local notation "G" => magneticExtension (normalizedKernel Q)
variable (h : Joint Q) {z : space Q Δ} {r R : Spacing}

def response (z : space Q Δ) (R : Spacing) : Radial.Ambient Q →L[ℝ] ℝ :=
  R.val^3 • (innerSL ℝ (chart s h 0 R z))

theorem response_apply (z : space Q Δ) (R : Spacing) (F : Radial.Ambient Q) :
    response s h z R F = R.val^3 * ⟪chart s h 0 R z,F⟫ := rfl

theorem response_norm (z : space Q Δ) (R : Spacing) (F : Radial.Ambient Q) :
    |response s h z R F| ≤ R.val^3 * ‖z‖ * ‖F‖ := by
  rw [response_apply,abs_mul,abs_of_pos (pow_pos R.property _),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans_eq
    (by rw [LinearIsometry.norm_map])) (pow_nonneg R.property.le _)

theorem response_read (z : space Q Δ) (R : Spacing) :
    Represents s R z (innerSL ℝ (chart s h 0 R z)) := by
  intro X
  rw [innerSL_apply_apply,real_inner_comm,chart_inner,real_inner_comm]

theorem response_local (z : space Q Δ) (R : Spacing) (F : Radial.interior Q 0 R) :
    response s h z R F.val = R.val^3 * ⟪z,Radial.inward s 0 R F⟫ := by
  rw [response_apply]
  exact congrArg (R.val^3 * ·) (response_read s h z R F)

theorem response_grow (hz : Eigen G Δ 3 z) (hr : r.val ≤ R.val)
    {F : Radial.Ambient Q} (hF : F ∈ Radial.interior Q 0 r) :
    response s h z R F = response s h z r F := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  let X : Radial.interior Q 0 R := ⟨F,Shear.Net.Law.localSpace_mono _ _ hr hF⟩
  have hX : Radial.inward s 0 R X = flow G Δ t.val (Radial.inward s 0 r ⟨F,hF⟩) :=
    Radial.nested s 0 he ht.2 ⟨F,hF⟩
  rw [response_local s h z R X,response_local s h z r ⟨F,hF⟩,hX,
    ← flow_symm s.geometry.conformal s.geometry.bounded ht,hz _ ht,
    Real.rpow_ofNat,real_inner_smul_left,← mul_assoc,← mul_pow,← he]

theorem response_agrees (hz : Eigen G Δ 3 z)
    {F : Radial.Ambient Q} (hr : F ∈ Radial.interior Q 0 r)
    (hR : F ∈ Radial.interior Q 0 R) : response s h z R F = response s h z r F := by
  rcases le_total r.val R.val with h₁|h₁
  · exact response_grow s h hz h₁ hr
  exact (response_grow s h hz h₁ hR).symm

theorem response_shift (hz : Lowest z) {u : Point 2}
    (hu : r.val + radius u ≤ R.val) {F : Radial.Ambient Q}
    (hF : F ∈ Radial.interior Q 0 r) :
    response s h z R (shift s u F) = response s h z R F := by
  let L := innerSL ℝ (chart s h 0 R z)
  let T := L.comp (shift s u).toContinuousLinearMap - L
  have hd : Radial.interior Q 0 r ≤ T.ker :=
    dense s u r T fun _ ha => sub_eq_zero.mpr (test_pair s (response_read s h z R) hz ha hu)
  have he : L (shift s u F) - L F = 0 := hd hF
  exact congrArg (R.val^3 * ·) (sub_eq_zero.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end

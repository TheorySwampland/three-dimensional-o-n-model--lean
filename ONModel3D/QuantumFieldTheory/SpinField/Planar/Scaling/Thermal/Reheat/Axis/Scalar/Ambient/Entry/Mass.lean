module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison.Margin.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis

/-! The thermal cube mass agrees with the local normalization and doubles by at most eight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Collision (State moment Window)
open Equator.Rigid (line)
open Equator.Rigid.Special
open Equator.Rigid.Special.Pair.Physical (localWindow)
open Equator.Rigid.Special.Axis.Divergence.Field (cap)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open Stress StatisticalMechanics.PhaseDiagram
open Root.Gaussian.Read (boxMass boxMass_pos unitMass)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S)

include hS hQ

theorem kernel_line {x : Point 2} (hx : x ≠ 0) :
    Reheat.kernel Q x = 2 * line Q (Interaction.radius x) := by
  have hi : Function.Injective (![0,x] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hx.symm
  have he : Reheat.kernel Q x = 2 * Equator.Magnetic.kernel Q 2 ![0,0] ![0,x] := by
    rw [Reheat.kernel,Equator.Magnetic.kernel,ite_eq_left hi]
    congr 1
  rw [he,Reheat.Axis.radial hS hQ hx.symm,zero_sub]
  simp [Interaction.radius]

theorem box_eq (t : ℝ) : boxMass Q (2*t) = Pair.Physical.mass Q t := by
  refine setIntegral_congr_ae Metric.isClosed_closedBall.measurableSet ?_
  filter_upwards [Measure.ae_ne (volume : Measure (Point 2)) 0] with x hx
  exact fun _ => kernel_line hS hQ hx

theorem window_eq (W : Grid.Window) (t : ℝ) :
    Limit.window W (unitMass Q t) = localWindow W Q t := by
  rw [unitMass,box_eq hS hQ,localWindow]

include hg hη hc hC

theorem mass_positive {ε : ℝ} (hε : 0 < ε) : 0 < Pair.Physical.mass Q ε := by
  rw [← box_eq hS hQ]
  exact boxMass_pos hQ hS hg hη hc hC (by positivity)

theorem line_order {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    0 ≤ line Q x ∧ line Q y ≤ line Q x := by
  obtain ⟨b,a,z,h⟩ := hQ
  refine ⟨((Reheat.Axis.strict (h.strict hS hg hη hc hC)).positive x hx).le,?_⟩
  have he : profile Q y ≤ profile Q x := by
    refine le_of_tendsto_of_tendsto' (h.axis hS hg hη hc (hx.trans_le hy))
      (h.axis hS hg hη hc hx) fun i => ?_
    exact mul_le_mul_of_nonneg_left ((free_regular (Length.in_band (b i).property)).axial_antitone
      (Nat.floor_mono (mul_le_mul_of_nonneg_right hy (inv_nonneg.mpr (a i).property.le)))) (sq_nonneg _)
  rw [Reheat.Axis.component Q (hx.trans_le hy),Reheat.Axis.component Q hx] at he
  exact le_of_mul_le_mul_left he two_pos

theorem bulk (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun x : Point 2 => 2 * line Q (Interaction.radius x)) (Metric.closedBall 0 (2*ε)) := by
  by_contra h
  exact (mass_positive hS hg hη hc hC hQ hε).ne' (integral_undef h)

theorem line_nonneg {x : Point 2} (hx : x ≠ 0) :
    0 ≤ line Q (Interaction.radius x) :=
  (line_order hS hg hη hc hC hQ (Collision.radius_pos hx) le_rfl).1

/-- Doubling of the susceptibility. -/
theorem mass_double {ε : ℝ} (hε : 0 < ε) : Pair.Physical.mass Q (2*ε) ≤ 8 * Pair.Physical.mass Q ε := by
  let f (x : Point 2) := 2 * line Q (Interaction.radius x)
  have hs : Pair.Physical.mass Q (2*ε) = 8 * ∫ x in Metric.closedBall (0 : Point 2) (2*ε), f ((2:ℝ) • x) := by
    have h := Measure.setIntegral_comp_smul (volume : Measure (Point 2)) f
      (Metric.closedBall (0 : Point 2) (2*ε)) (two_ne_zero (α := ℝ))
    rw [smul_closedBall _ _ (by positivity),smul_zero,Real.norm_two] at h
    rw [h,Module.finrank_fin_fun,abs_of_pos (by norm_num),smul_eq_mul,← mul_assoc]
    norm_num
    rfl
  rw [hs]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hb := bulk hS hg hη hc hC hQ ε hε
  have hne : ∀ᵐ x : Point 2 ∂volume.restrict (Metric.closedBall 0 (2*ε)), x ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  refine integral_mono_of_nonneg ?_ hb ?_
  · filter_upwards [hne] with x hx
    exact mul_nonneg two_pos.le (line_nonneg hS hg hη hc hC hQ (smul_ne_zero two_ne_zero hx))
  · filter_upwards [hne] with x hx
    have hr : Interaction.radius ((2:ℝ) • x) = 2 * Interaction.radius x :=
       Stress.Geometry.radius_smul two_pos.le x
    change 2 * line Q (Interaction.radius ((2:ℝ) • x)) ≤ 2 * line Q (Interaction.radius x)
    rw [hr]
    have hp' := Collision.radius_pos hx
    exact mul_le_mul_of_nonneg_left (line_order hS hg hη hc hC hQ hp' (by linarith only [hp'])).2 two_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry
end

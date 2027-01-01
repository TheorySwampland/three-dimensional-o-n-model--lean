module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual radius, the cube wall and the normalization of the magnetic point use one and the same spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel Measured)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous)
open Stress (position)
open Network.Mobius.Table (Mesh dilate_unit)
open Critical.Interaction (UnitTwoPoint)
open scoped Topology Classical
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {v : Point 2} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ}

open Equator.Window.Ramp.Budget.Plan.Scale (growth_of_contact)
open NonGaussian.Threshold (axial_pos boxDensity)

theorem axial_arm (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : Spacing, 5 ≤ meshRadius b →
      (axialUnit hν b).val * arm betaChi (box (meshRadius b - 1)) 0 ≤ K := by
  obtain ⟨α,C,hg⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Construction.WallGate.heatedPinning Current.bounded_twist
  have hC := zero_lt_one.trans_le hg.constant
  refine ⟨32*D * Real.sqrt (C*2),by positivity,fun b hb => ?_⟩
  let r := meshRadius b
  have hr : 0 < r / 5 := by unfold r; omega
  have hw := Stress.Fixed.Shell.Arm.estimate hν
    (hd _ Threshold.betaChi_pos.le le_rfl _ hr).1 hD hr
    (show 5*(r/5) ≤ r by omega) (by unfold r; omega)
  have ha := (axialUnit hν b).property
  refine (mul_le_mul_of_nonneg_left hw ha.le).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  have hv := NonGaussian.Threshold.boxDensity_pos hν (show 1 ≤ r by unfold r; omega)
  change (_ * Real.sqrt (boxDensity ν r))^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hg.density r (by unfold r; omega)).2 (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have he := axialUnit_exact hν b
  rw [← mul_div_assoc,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),one_mul] at he
  exact he.le

def lens (r b : Spacing) := Dilation.mesh ⟨r.val⁻¹,inv_pos.mpr r.property⟩ b

theorem lens_limit {a : ℕ → Spacing} (ha : Vanishing a) (r : Spacing) :
    Tendsto (fun i => (a i).val * meshRadius (lens r (a i))) atTop (𝓝 r.val) := by
  have hb : Vanishing (fun i => lens r (a i)) := by
    have hh := ha.const_mul r.val⁻¹
    rwa [mul_zero] at hh
  refine (Thermal.Reheat.distance_limit ha r.property).congr' ?_
  filter_upwards [hb.eventually_le_const zero_lt_one] with i hi
  rw [meshRadius_eq_floor hi,Thermal.Reheat.distance]
  change _ = (a i).val * (⌊(r.val⁻¹ * (a i).val)⁻¹⌋₊ : ℕ)
  rw [mul_inv,inv_inv]

theorem lens_grows {a : ℕ → Spacing} (ha : Vanishing a) (r : Spacing) :
    Tendsto (fun i => meshRadius (lens r (a i))) atTop atTop := by
  have hz := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ha,.of_forall fun i => (a i).property⟩)
  have hh := Tendsto.pos_mul_atTop r.property (lens_limit ha r) hz
  refine tendsto_natCast_atTop_iff.mp (hh.congr fun i => ?_)
  change (a i).val * _ * (a i).val⁻¹ = _
  rw [mul_right_comm,mul_inv_cancel₀ (a i).property.ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end

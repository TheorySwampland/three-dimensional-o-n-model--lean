module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! On a moving pair of meshes the actual axial units converge in ratio whenever the relative physical length converges. This includes rounded radii at the interior walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open NonGaussian.Threshold (axial)
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (axialUnit_ratio line Growth line_of_scales)
open Identify (leg_mesh)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ : ℝ}


variable {b : ℕ → Spacing} {R : ℝ}

theorem physical_length (ha : Vanishing a) (hr : 0 < R)
    (hab : Tendsto (fun i => (a i).val / (b i).val) atTop (𝓝 R)) :
    Tendsto (fun i => (a i).val * meshRadius (b i)) atTop (𝓝 R) := by
  have hb : Vanishing b := by
    have h := ha.div hab hr.ne'
    rw [zero_div] at h
    refine h.congr fun i => ?_
    rw [Pi.div_apply,div_div_eq_mul_div,mul_div_cancel_left₀ _ (a i).property.ne']
  have hl : Tendsto (fun i => (b i).val * meshRadius (b i)) atTop (𝓝 1) := by
    refine (Short.radius_limit hb ⟨1,one_pos⟩).congr fun i => ?_
    have hx : leg_mesh (b i) ⟨1,one_pos⟩ = b i := Subtype.ext (show (1:ℝ)⁻¹ * (b i).val = (b i).val by
      rw [inv_one,one_mul])
    rw [hx]
  have h := hab.mul hl
  rw [mul_one] at h
  refine h.congr fun i => ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (b i).property.ne']

theorem moving_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q Δ) (hr : 0 < R)
    (hh : Tendsto (fun i => (a i).val * meshRadius (b i)) atTop (𝓝 R)) :
    Tendsto (fun i => (axialUnit hν (a i)).val^2 * (axial ν (meshRadius (b i))/2))
      atTop (𝓝 (((R^Δ)⁻¹)^2)) := by
  let r := fun i => meshRadius (b i)
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  have hz : Tendsto (fun i => Stress.position (a i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    funext j
    simp [Stress.position]
  have ht := (Equator.Magnetic.twoPoint_limit hν hS hp ha hl (axis_ne hr)
    (Thermal.Reheat.position_axis hh) hz).div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ht
  have hv : Tendsto (fun i => (probeUnit ν S p (a i)).val^2 * (axial ν (r i)/2))
      atTop (𝓝 (line Q R)) := by
    simpa only [line,axisPoint,axial,r,sub_zero,mul_div_assoc] using! ht
  have h := ((axialUnit_ratio hν hS hp ha hl hu).pow 2).mul hv
  rw [inv_pow,Real.sq_sqrt hu.le,line_of_scales hν hS hp hQ hs R hr,
    inv_mul_cancel_left₀ hu.ne',show -2 * Δ = -(Δ * ↑(2:ℕ)) by push_cast; ring,
    Real.rpow_neg hr.le,Real.rpow_mul_natCast hr.le,← inv_pow] at h
  refine h.congr fun i => ?_
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (probeUnit ν S p (a i)).property.ne')]


theorem moving_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q Δ) (hr : 0 < R)
    (hab : Tendsto (fun i => (a i).val / (b i).val) atTop (𝓝 R)) :
    Tendsto (fun i => (axialUnit hν (b i)).val / (axialUnit hν (a i)).val)
      atTop (𝓝 (R^Δ)) := by
  have hd := Real.rpow_pos_of_pos hr Δ
  have h := (moving_pair hν hS hp ha hl hs hr (physical_length ha hr hab)).sqrt
  rw [Real.sqrt_sq (inv_pos.mpr hd).le] at h
  have he := h.inv₀ (inv_pos.mpr hd).ne'
  rw [inv_inv] at he
  refine he.congr fun i => ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (axialUnit hν (a i)).property.le]
  unfold axialUnit
  dsimp only
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end

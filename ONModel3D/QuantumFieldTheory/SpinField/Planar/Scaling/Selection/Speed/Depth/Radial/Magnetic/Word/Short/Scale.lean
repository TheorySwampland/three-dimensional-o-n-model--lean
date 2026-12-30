module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate

/-! Compare the actual unit of a short leg with the base unit of
its wall. For every fixed leg ratio the residual multiplier tends to
one along all sequences realizing the same law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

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

def gain (hν : IsFreeBoundaryState betaChi ν) (τ : Spacing) (Δ : ℝ) (b : Spacing) : Spacing :=
  ⟨(axialUnit hν (leg_mesh b τ)).val / ((axialUnit hν b).val * τ.val^Δ),
   div_pos (axialUnit hν _).property
     (mul_pos (axialUnit hν b).property (Real.rpow_pos_of_pos τ.property Δ))⟩

theorem radius_limit (ha : Vanishing a) (τ : Spacing) :
    Tendsto (fun i => (a i).val * meshRadius (leg_mesh (a i) τ)) atTop (𝓝 τ.val) := by
  have hb : Vanishing (fun i => leg_mesh (a i) τ) := by
    have hh := ha.const_mul τ.val⁻¹
    rwa [mul_zero] at hh
  refine (Thermal.Reheat.distance_limit ha τ.property).congr' ?_
  filter_upwards [hb.eventually_le_const zero_lt_one] with i hi
  rw [meshRadius_eq_floor hi,Thermal.Reheat.distance]
  change _ = (a i).val * (⌊(τ.val⁻¹ * (a i).val)⁻¹⌋₊ : ℕ)
  rw [mul_inv,inv_inv]

theorem unit_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q Δ) (τ : Spacing) :
    Tendsto (fun i => (axialUnit hν (a i)).val^2 *
      (axial ν (meshRadius (leg_mesh (a i) τ))/2)) atTop (𝓝 (((τ.val^Δ)⁻¹)^2)) := by
  let r := fun i => meshRadius (leg_mesh (a i) τ)
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  have hz : Tendsto (fun i => Stress.position (a i) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun i => ?_
    funext j
    simp [Stress.position]
  have ht := (Equator.Magnetic.twoPoint_limit hν hS hp ha hl (axis_ne τ.property)
    (Thermal.Reheat.position_axis (radius_limit ha τ)) hz).div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at ht
  have hv : Tendsto (fun i => (probeUnit ν S p (a i)).val^2 * (axial ν (r i)/2))
      atTop (𝓝 (line Q τ.val)) := by
    simpa only [line,axisPoint,axial,r,sub_zero,mul_div_assoc] using! ht
  have h := ((axialUnit_ratio hν hS hp ha hl hu).pow 2).mul hv
  rw [inv_pow,Real.sq_sqrt hu.le,line_of_scales hν hS hp hQ hs τ.val τ.property,
    inv_mul_cancel_left₀ hu.ne',show -2 * Δ = -(Δ * ↑(2:ℕ)) by push_cast; ring,
    Real.rpow_neg τ.property.le,Real.rpow_mul_natCast τ.property.le,← inv_pow] at h
  refine h.congr fun i => ?_
  rw [div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (probeUnit ν S p (a i)).property.ne')]

theorem gain_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q Δ) (τ : Spacing) :
    Tendsto (fun i => (gain hν τ Δ (a i)).val) atTop (𝓝 1) := by
  have hd := Real.rpow_pos_of_pos τ.property Δ
  have h := (unit_pair hν hS hp ha hl hs τ).sqrt
  rw [Real.sqrt_sq (inv_pos.mpr hd).le] at h
  have he := (h.mul_const (τ.val ^ Δ)).inv₀ (mul_pos (inv_pos.mpr hd) hd).ne'
  rw [inv_mul_cancel₀ hd.ne',inv_one] at he
  refine he.congr fun i => ?_
  have hi : 0 < (axialUnit hν (a i)).val := (axialUnit hν _).property
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hi.le]
  unfold gain axialUnit
  dsimp only
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end

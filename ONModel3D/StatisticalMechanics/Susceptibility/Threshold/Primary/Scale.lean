module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Critical.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Calibration of the angular mesh along one primary subsequence.
Rounding the scaled radius down makes the change of coordinates
expanding, so it preserves the same two-point bound at every layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary

open QuantumFieldTheory.SpinField Filter MeasureTheory QFTInfra.Foundation
open Critical Planar.Scaling Planar.Scaling.Thermal
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Insertion.Radial Planar.Stress.Geometry
open NonGaussian (betaChi twoPoint)
open Equator.Law (dimension)
open Equator.Rigid (normalizedKernel Growth)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial
open scoped Topology InnerProductSpace
open Planar.Stress.Shear.Net.Quadrature (tile)
open Wall.Read (gain)
open Angular.Response.Critical (spacing amplitude)
open Infrared.Moving (beat)
open Infrared.Moving.Kelvin
open NonGaussian.Threshold (axial axial_nonneg)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q)
include hν hS hf hQ h

private theorem unit_bound (j : ℕ) :
    ∀ᶠ i in atTop, let b := (amplitude ν S f Q hh h.pos (j,i)).val
      b*b*axial ν ⌊(beat (j+2)).val * (u i:ℝ)⌋₊ ≤ 3 := by
  let s := beat (j+2)
  have hs := s.property
  have ht := Equator.Rigid.tendsto_axial hν hS hf h.pos h.strict.tendsto_atTop h.limit.1
    (m := fun i => ⌊s.val * (u i:ℝ)⌋₊) hs
    ((tendsto_nat_floor_mul_div_atTop hs.le).comp (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop))
  have hsc := (Equator.Rigid.Special.Radial.primary_dimension hν hS hf hQ).1
  rw [Equator.Rigid.line_of_scales hν hS hf h.cluster hsc _ hs] at ht
  have hb := ht.const_mul (gain Q ^ 2 * (s.val ^ dimension f Q)^2)
  have hp : 0 < Equator.Rigid.line Q 1 := Real.sqrt_pos.mp (inv_pos.mp hh)
  have he : gain Q ^ 2 * (s.val ^ dimension f Q)^2 *
      (2 * (Equator.Rigid.line Q 1 * s.val ^ (-2 * dimension f Q))) = 2 := by
    rw [gain,inv_pow,Real.sq_sqrt hp.le,← Real.rpow_mul_natCast hs.le,
      show -2 * dimension f Q = -(dimension f Q * ↑(2 : ℕ)) by push_cast; ring,
      Real.rpow_neg hs.le]
    field_simp
    exact div_self (Real.rpow_pos_of_pos hs _).ne'
  rw [he] at hb
  filter_upwards [hb.eventually_le_const (by norm_num : (2:ℝ)<3)] with i hi
  refine le_trans (le_of_eq ?_) hi
  dsimp only [Angular.Response.Critical.amplitude,Infrared.Moving.scaledUnit,Wall.Read.Word.scale,Equator.Rigid.factor,s]
  ring

theorem scale_bound :
    ∃ α C : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < C ∧ ∀ j,
      ∀ᶠ i in atTop, Mean.Scaled ν α C (spacing h.pos (j,i)) (amplitude ν S f Q hh h.pos (j,i)) := by
  obtain ⟨η,hg⟩ := Growth.of_twist hν Planar.Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := Angular.Lattice.Power.uniform hν hg
  let α := 3/2-η
  have hα : 0 < α := by unfold α; linarith only [hg.small]
  refine ⟨α,A*3,hα,by unfold α; linarith only [hg.gap],by positivity,fun j => ?_⟩
  let s := beat (j+2)
  have hs := s.property
  have ht : Tendsto (fun i => s.val * (u i:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop).const_mul_atTop hs
  filter_upwards [unit_bound hν hS hf hQ h hh j,ht.eventually_ge_atTop 1] with i hi hu x y hxy
  let n := ⌊s.val * (u i:ℝ)⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hu
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let c := s.val * (u i:ℝ) / n
  have hc : 1 ≤ c := (one_le_div hn').mpr (Nat.floor_le (zero_le_one.trans hu))
  have hc' := zero_lt_one.trans_le hc
  have he (z : Point 2) : tile (reciprocal n hn) (c • z) = tile (spacing h.pos (j,i)) z := by
    funext k
    change ⌊(c * z k) / (n:ℝ)⁻¹⌋ = ⌊z k / ((u i:ℝ)⁻¹ / s.val)⌋
    congr 1
    rw [div_inv_eq_mul,div_div_eq_mul_div,div_inv_eq_mul]
    unfold c
    field_simp
  have h₀ := ha n hn (c • x) (c • y) ((smul_right_injective (Point 2) hc'.ne').ne hxy)
  dsimp only at h₀ hi
  rw [he,he,← smul_sub,radius_smul hc'.le] at h₀
  have hp := radius_pos (sub_ne_zero.mpr hxy)
  have hle := Real.rpow_le_rpow_of_nonpos hp (le_mul_of_one_le_left hp.le hc) (neg_nonpos.mpr hα.le)
  have hu' := h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) hA.le) (axial_nonneg hν n))
  let b := (amplitude ν S f Q hh h.pos (j,i)).val
  refine (mul_le_mul_of_nonneg_left hu' (mul_self_nonneg b)).trans ?_
  have hgap := zero_le_one.trans (Angular.Lattice.gap_one α x y)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi hA.le) hgap)
  unfold Angular.Lattice.gap
  dsimp only [n,s,b]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Primary
end

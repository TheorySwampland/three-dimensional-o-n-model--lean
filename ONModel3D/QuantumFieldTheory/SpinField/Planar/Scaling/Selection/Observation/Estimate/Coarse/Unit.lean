module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Moment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # An integrable pair power for all real report spacings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology
open NonGaussian.Threshold QFTInfra.Foundation
open Rotation (magneticUnit)
open Rotation.Cone (magneticUnit_sq)

variable {ν : Grid.Law} {R v p : ℝ} {n k : ℕ}

theorem unit_upper (hν : IsFreeBoundaryState betaChi ν) (hR : 1 ≤ R) :
    magneticUnit ν R ^ 2 * axial ν ⌊R⌋₊ ≤ 8 * pointDecayConstant := by
  have hp := zero_lt_one.trans_le hR
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hn' : 0 < (⌊R⌋₊ : ℝ) := Nat.cast_pos.mpr hn
  have hx := boxSum_pos hν ⌊R⌋₊
  have hy := boxSum_mono hν (by omega : ⌊R⌋₊ ≤ 2 * ⌊R⌋₊)
  have hh : R ≤ 2 * (⌊R⌋₊:ℝ) := by linarith only [Nat.div_two_lt_floor hR]
  rw [magneticUnit_sq hν hp]
  refine (mul_le_mul (div_le_div₀ (pow_nonneg (by positivity) 3)
    (pow_le_pow_left₀ hp.le hh 3) hx hy) (axial_upper hν hn)
      (axial_nonneg hν _) (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem grid_ratio (hp : 0 < p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hv : 0 < v) (hd : n * v ≤ 3 * (k:ℝ)) :
    ((n:ℝ) / (min k n:ℕ)) ^ p ≤ (3:ℝ)^p * (1 + v^(-p)) := by
  rcases le_total k n with h|h
  · rw [min_eq_left h]
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hx := (div_le_div_iff₀ hk' hv).mpr hd
    refine (Real.rpow_le_rpow (by positivity) hx hp.le).trans ?_
    rw [Real.div_rpow (by norm_num) hv.le,Real.rpow_neg hv.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  rw [min_eq_right h,div_self (Nat.cast_pos.mpr hn).ne',Real.one_rpow]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hp.le)
    (le_add_of_nonneg_right (by positivity))

theorem pair_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p C : ℝ, 0 < p ∧ p < 3/4 ∧ 0 < C ∧ ∀ R : ℝ, 1 ≤ R → Rotation.PairBound ν R p C := by
  obtain ⟨η,_,D,hη,hη',_,hD,hd⟩ := (Current.Twist.contact_bounds hν).growth
  let p := (3/2-η)/2
  have hp : 0 < p := by unfold p; linarith only [hη']
  have hp' : p < 3/4 := by unfold p; linarith only [hη]
  have h₂ : 3/2-η = 2*p := by unfold p; ring
  obtain ⟨A,hA,ha⟩ := Equator.Rigid.point hν
  have hC := pointDecayConstant_pos
  let B := 8 * pointDecayConstant
  let K := (3:ℝ)^(2*p) * (2:ℝ)^(2*p)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨p,A * D * K * B,hp,hp',by unfold B; positivity,?_⟩
  intro R hR x y hxy
  let n := ⌊R⌋₊
  let z := Rotation.site R x - Rotation.site R y
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hR)
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨k,hk,hk',hz⟩ := ha z
  have hv := norm_sub_pos_iff.mpr hxy
  have hs : (n:ℝ) * ‖x-y‖ ≤ 3 * (k:ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le hR'.le) hv.le).trans
      (((le_inv_mul_iff₀ hR').mp (Rotation.site_gap hR' x y)).trans hk')
  have hx := grid_ratio (mul_pos zero_lt_two hp) hk hn hv hs
  rw [h₂] at hd
  have hratio := (hd (min k n) n (le_min hk hn) (min_le_right ..)).2.2.2
  have hu := axial_antitone hν (min_le_left k n)
  have hb := hx.trans (mul_le_mul_of_nonneg_left
    (Rotation.compare_radius (sub_ne_zero.mpr hxy) hp) (by positivity))
  have hf := hz.trans (mul_le_mul_of_nonneg_left (hu.trans
    (hratio.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hD.le)
      (axial_nonneg hν _)))) hA.le)
  refine (mul_le_mul_of_nonneg_left hf (sq_nonneg (magneticUnit ν R))).trans ?_
  have hrad := hv.trans_le (Collision.norm_le_radius (x-y))
  rw [mul_right_comm _ B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unit_upper hν hR)
    (mul_nonneg (mul_nonneg (mul_nonneg hA.le hD.le) hK.le)
      (add_nonneg zero_le_one (Real.rpow_nonneg hrad.le (-2*p)))))
  unfold K n
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Coarse
end

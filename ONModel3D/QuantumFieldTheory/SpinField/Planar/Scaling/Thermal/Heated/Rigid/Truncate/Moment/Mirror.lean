module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Each subtraction of the spatial average gains one power of the mirror distance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd (sparse sparse_apply count count_pos count_one
  count_eq reach cell cell_inside cell_separated)
open Stress.Fixed.Construction.Displacement.Posterior (Local)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg Costs)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift shift_zero shift_sub)

open Shell (mirror mirror_nonneg)
open Stress.Fixed.Construction.Displacement (rate_pos)
open Stress.Fixed.Construction.Displacement renaming rate → speed

variable {d r m : ℕ}

theorem reach_eq (d r : ℕ) : reach d r = 64 * (d*r) := by
  unfold reach
  ring

theorem full_support (hd : 1 ≤ d) :
    r + m * reach d r ≤ (64*m+1) * (d*r) := by
  rw [reach_eq,show (64*m+1) * (d*r) = d*r + m*(64*(d*r)) by ring]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hd) _

private theorem scaled {s : ℕ} (hs : 2 ≤ s) (m : ℕ) {u v z W : ℝ} (hz : 0 ≤ z) (hv : 0 ≤ v)
    (hq : u ≤ 3*speed*(64*z)/s*v)
    (hw : (((s/2 : ℕ) : ℝ)^m)*v ≤ W) :
    (s:ℝ)^(m+1)*u ≤ (3*speed*64*3^m)*z*W := by
  have hrt := rate_pos
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₁ : (s : ℝ) ≤ 3*((s/2:ℕ):ℝ) := by exact_mod_cast (by omega : s ≤ 3*(s/2))
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀.le hs₁ m) hv
  rw [mul_pow,mul_assoc] at he
  calc
    _ ≤ (s:ℝ)^(m+1) * (3*speed*(64*z)/s*v) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 3*speed*64*z * ((s:ℝ)^m*v) := by rw [pow_succ]; field_simp
    _ ≤ 3*speed*64*z * (3^m*W) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hw (by positivity)))
        (by positivity)
    _ = _ := by ring

theorem mirror_bound (m : ℕ) :
    ∃ (F : ℕ) (C : ℝ), 64*m+9 ≤ F ∧ 0 < C ∧ ∀ β ν, Row β ν → ∀ d r : ℕ,
      1 ≤ d → 1 ≤ r → ∀ X : Observable, Continuous X → DependsOn X (box r : Set Site) →
      ∀ s : ℕ, F*(d*r) ≤ s →
        (s:ℝ)^m * mirror ν (diff d r m X) s ≤
          C * ((d*r : ℕ):ℝ)^m * prediction β X r := by
  induction m with
  | zero =>
    obtain ⟨C,hC,h⟩ := Detect.mirror_bound_of_twist Current.bounded_twist
    refine ⟨9,C,by decide,hC,?_⟩
    intro β ν hν d r hd hr X hX hdX s hs
    have := Nat.le_mul_of_pos_left r hd
    simp only [diff,pow_zero,one_mul,mul_one]
    exact h β ν hν r hr X (.of_continuous hX) hdX s (by omega)
  | succ m ih =>
    obtain ⟨F,C,hF,hC,he⟩ := ih
    have hrt := rate_pos
    refine ⟨2*F + 8*(64*m+128),3*speed*64*3^m*C,by omega,by positivity,?_⟩
    intro β ν hν d r hd hr X hX hdX s hs
    have hbox := diff_box hν d r m (box_of_continuous ν hX hdX)
    have hu := full_support (r := r) (m := m) hd
    have hv := Nat.mul_le_mul_right (d*r) (show 64*m+1 ≤ 64*m+128 by omega)
    have hw := Nat.mul_le_mul_right (d*r) (show 64 ≤ 64*m+128 by omega)
    have hz : 1 ≤ d*r := Nat.mul_pos hd hr
    rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 8] at hs
    have hs₁ : 8*(r+m*reach d r) ≤ s := by omega
    have hs₂ : 8*reach d r ≤ s := by rw [reach_eq]; omega
    have hs₀ : 2 ≤ s := by omega
    have hh := Detect.Displacement.average_error hν hbox hs₁ hs₂ (by omega)
      (S := box d) (f := cell r) ⟨0,Stress.Fixed.Construction.Displacement.origin_mem d⟩
      (fun _ hu => cell_inside r hu)
    rw [reach_eq,Nat.cast_mul,Nat.cast_ofNat] at hh
    have hi := he β ν hν d r hd hr X hX hdX (s/2) (by omega)
    refine (scaled hs₀ m (Nat.cast_nonneg (d*r)) (mirror_nonneg ..) hh hi).trans_eq ?_
    rw [pow_succ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

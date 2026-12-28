module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid

/-! A common integrable grid envelope. Only the weak upper endpoint
three quarters of the magnetic dimension is used, before ruling out
collisions and with no covariance assumption at contact. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial axial_pos axial_antitone axial_nonneg twoPoint_nonneg)
open Collision (grid cell cell_gap)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}

theorem Recovers.axial_power (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      axial ν r ≤ D * ((R : ℝ) / r)^2 * axial ν R := by
  let Y (n : ℕ) := 1 / ((n : ℝ)^2 * axial ν n)
  have hp (n : ℕ) (hn : 0 < n) : 0 < Y n :=
    div_pos zero_lt_one (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn)) (axial_pos hν _))
  have hd : ∀ᶠ n in atTop, Y (2*n) ≤ Y n := by
    filter_upwards [h.axial_step hν hf, eventually_gt_atTop 0] with n hh hn
    refine one_div_le_one_div_of_le
      (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn)) (axial_pos hν _)) ?_
    rw [Nat.cast_mul,Nat.cast_two,mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)
  have hb : ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n → Y m ≤ 4 * Y n := by
    filter_upwards [h.axial_step hν hf, eventually_gt_atTop 0] with n hh hn m hm hm'
    have hg := hh.trans (mul_le_mul_of_nonneg_left (axial_antitone hν hm') (by norm_num))
    have h1 := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ))) (axial_pos hν n)
    have h2 := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hn.trans_le hm) : 0 < (m : ℝ)))
      (axial_pos hν m)
    unfold Y
    rw [← mul_div_assoc,div_le_div_iff₀ h2 h1,one_mul,mul_one]
    exact (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2) hg
      (axial_pos hν _).le (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨D,hD,hb'⟩ := cost_bound hp (cost_tail (by norm_num : (0 : ℝ) < 4) hd hb)
  refine ⟨D,hD,fun r R hr hR => ?_⟩
  have hx : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hy : 0 < (R : ℝ) := Nat.cast_pos.mpr (hr.trans_le hR)
  have h₁ := axial_pos hν r
  have h₂ := axial_pos hν R
  have hh := hb' r R hr hR
  unfold Y at hh
  rw [div_pow]
  field_simp at hh ⊢
  linarith only [hh]

/-- This bound also covers the case of two points in one cell. -/
theorem Recovers.grid_bound (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (x y : Point 2), x ≠ y →
      |grid ν (probeUnit ν S f) (reciprocal n hn) x y| ≤
        C * (1 + ‖x - y‖ ^ (-(2 : ℝ))) := by
  obtain ⟨D,hD,hd⟩ := h.axial_power hν hf
  obtain ⟨B,hB,hb⟩ := h.b_comparable hν hf
  obtain ⟨A,hA,ha⟩ := Equator.Rigid.point hν
  refine ⟨A*D*9*B,by positivity,fun n hn x y hxy => ?_⟩
  let d := reciprocal n hn
  let z := cell d x - cell d y
  let t := (probeUnit ν S f d).val ^ 2
  have ht : 0 ≤ t := sq_nonneg _
  have hs : t * axial ν n ≤ B := by
    have hh := (div_le_iff₀ (sq_pos_of_pos (b_pos ν S f n))).mpr (hb n).1
    simpa only [t,d,b,dite_eq_left hn,inv_pow,div_inv_eq_mul,mul_comm] using hh
  change |t * twoPoint ν z| ≤ _
  rw [abs_of_nonneg (mul_nonneg ht (twoPoint_nonneg hν z))]
  obtain ⟨k,hk,hk',hz⟩ := ha z
  have hx := Equator.Rigid.grid_ratio hk hn (norm_sub_pos_iff.mpr hxy)
    ((cell_gap d x y).trans (mul_le_mul_of_nonneg_left hk' d.property.le))
  have hpow := (hd (min k n) n (lt_min hk hn) (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hD.le) (axial_nonneg hν _))
  have he := hz.trans (mul_le_mul_of_nonneg_left
    ((axial_antitone hν (min_le_left k n)).trans hpow) hA.le)
  refine (mul_le_mul_of_nonneg_left he ht).trans ?_
  rw [mul_right_comm _ B]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

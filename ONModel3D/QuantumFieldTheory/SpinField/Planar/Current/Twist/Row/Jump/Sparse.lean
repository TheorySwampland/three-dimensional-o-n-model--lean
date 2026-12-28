module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! A sparse weighted set with total weight at most `C*K*t^3`
costs only the two-thirds power of K in the ordinary row bound.
No separation or ordering of the constituent windows is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Critical StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian (betaChi)
open NonGaussian.Bridge (response)

variable {β C K : ℝ} {r t m : ℕ} {D : Finset Site}
    {d R : Site → ℝ} {i : Site}

theorem weighted_split (hβ : β ∈ Set.Ioc 0 betaChi) (hC : 0 ≤ C) (r : ℕ)
    (hd : ∀ j ∈ D, 0 ≤ d j) (hu : ∀ j ∈ D, d j ≤ C)
    (hR : ∀ j ∈ D, R j ≤ 2 * spinTwoPoint (XY.freeState β) (j-i)) :
    (∑ j ∈ D, d j * R j) ≤
      2 * C * X β r + 2 * Drop.axial (XY.freeState β) r * ∑ j ∈ D, d j := by
  let A := D.filter fun j => rad (j-i) ≤ r
  let B := D.filter fun j => ¬ rad (j-i) ≤ r
  have hf := free_regular hβ
  have he : (∑ j ∈ D, d j * R j) = (∑ j ∈ A, d j * R j) + ∑ j ∈ B, d j * R j :=
    (Finset.sum_filter_add_sum_filter_not D (fun j => rad (j-i) ≤ r) _).symm
  rw [he]
  refine add_le_add ?_ ?_
  · change _ ≤ 2 * C * ∑ x ∈ box r, spinTwoPoint (XY.freeState β) x
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun j => j-i)
      (fun _ _ _ _ h => sub_left_inj.mp h) ?_ ?_
      (fun _ _ _ => mul_nonneg (mul_nonneg zero_le_two hC) (hf.nonneg _))
    · exact Finset.image_subset_iff.mpr fun j hj => mem_box_iff.mpr (Finset.mem_filter.mp hj).2
    intro j hj
    have h := (Finset.mem_filter.mp hj).1
    refine (mul_le_mul_of_nonneg_left (hR j h) (hd j h)).trans ?_
    rw [mul_left_comm, mul_assoc 2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hu j h)
      (hf.nonneg _)) zero_le_two
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => ¬ rad (j-i) ≤ r) D)
      (fun j hj _ => hd j hj)) (mul_nonneg zero_le_two (hf.axial_nonneg r)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨h,hr⟩ := Finset.mem_filter.mp hj
  obtain ⟨k,hk⟩ := exists_rad (j-i)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hR j h).trans (mul_le_mul_of_nonneg_left
    ((hf.le_axial _ k).trans (hf.axial_antitone (by omega))) zero_le_two)) (hd j h)

theorem weighted_multiple (hβ : β ∈ Set.Ioc 0 betaChi) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hd : ∀ j ∈ D, 0 ≤ d j) (hu : ∀ j ∈ D, d j ≤ C)
    (hs : (∑ j ∈ D, d j) ≤ C * ((m:ℝ) * t)^3)
    (hR : ∀ j ∈ D, R j ≤ 2 * spinTwoPoint (XY.freeState β) (j-i)) :
    (∑ j ∈ D, d j * R j) ≤
      2 * C * (1+pointDecayConstant) * slidingConstant * (m:ℝ)^2 * X β t := by
  have hmt : 1 ≤ m*t := ht.trans (Nat.le_mul_of_pos_left _ hm)
  have hr : 0 < ((m*t:ℕ):ℝ) := Nat.cast_pos.mpr hmt
  have hp := pointDecayConstant_pos
  have hx := positive hβ (m*t)
  have ha : Drop.axial (XY.freeState β) (m*t) ≤
      pointDecayConstant * (X β (m*t) / ((m*t:ℕ):ℝ)^3) :=
    Scaling.Record.Axis.regular_upper (free_regular hβ) hmt
  rw [← Nat.cast_mul] at hs
  refine (weighted_split hβ hC (m*t) hd hu hR).trans ?_
  have he := mul_le_mul (mul_le_mul_of_nonneg_left ha zero_le_two)
    hs (Finset.sum_nonneg hd) (by positivity)
  refine (add_le_add le_rfl he).trans ?_
  calc
    _ = 2 * C * (1+pointDecayConstant) * X β (m*t) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (scale hβ ht hm) (by positivity)).trans_eq (by ring)

def fee (C : ℝ) : ℝ := 8 * C * (1+pointDecayConstant) * slidingConstant

theorem fee_nonneg (hC : 0 ≤ C) : 0 ≤ fee C :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC)
    (add_nonneg zero_le_one pointDecayConstant_pos.le)) slidingConstant_pos.le

theorem sparse (hβ : β ∈ Set.Ioc 0 betaChi) (hC : 0 ≤ C)
    (ht : 1 ≤ t) (hK : 1 ≤ K)
    (hd : ∀ j ∈ D, 0 ≤ d j) (hu : ∀ j ∈ D, d j ≤ C)
    (hs : (∑ j ∈ D, d j) ≤ C * K * (t:ℝ)^3)
    (hR : ∀ j ∈ D, R j ≤ 2 * spinTwoPoint (XY.freeState β) (j-i)) :
    (∑ j ∈ D, d j * R j) ≤ fee C * K^(2/3:ℝ) * X β t := by
  let a := K^(1/3:ℝ)
  let m := ⌈a⌉₊
  have ha : 1 ≤ a := Real.one_le_rpow hK (by norm_num)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hm : 1 ≤ m := Nat.ceil_pos.mpr ha'
  have hm' : (m:ℝ) ≤ 2*a := (Nat.ceil_lt_add_one ha'.le).le.trans (by linarith)
  have he : a^3 = K := by
    rw [show a = K^(1/3:ℝ) from rfl, ← Real.rpow_mul_natCast (zero_le_one.trans hK)]
    norm_num
  have hf : a^2 = K^(2/3:ℝ) := by
    rw [show a = K^(1/3:ℝ) from rfl, ← Real.rpow_mul_natCast (zero_le_one.trans hK)]
    norm_num
  have hs' : (∑ j ∈ D, d j) ≤ C * ((m:ℝ) * t)^3 := by
    refine hs.trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (he.ge.trans (pow_le_pow_left₀ ha'.le (Nat.le_ceil a) 3)) hC) (by positivity)
  refine (weighted_multiple hβ hC ht hm hd hu hs' hR).trans ?_
  have hp := pointDecayConstant_pos
  have hv := slidingConstant_pos
  refine mul_le_mul_of_nonneg_right ?_ (positive hβ t).le
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) hm' 2)
    (by positivity)).trans_eq ?_
  rw [← hf,fee]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end

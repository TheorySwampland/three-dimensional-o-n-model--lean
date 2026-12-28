module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Witness

/-! The second spatial moment of the charge-two kernel is measured
in the full cube and divided by both the squared radius and the
actual susceptibility. A positive fraction on the axis forces a
positive fraction of this moment to lie in a fixed annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian QFTInfra.Foundation
open IntegerCharge.Growth.History (State)
open Harmonic.Spatial (point)
open Charge (kernel mass)

@[expose] noncomputable def secondMoment (ν : State) (j : ℕ) : ℝ :=
  (∑ x ∈ box (2^j), kernel ν x * ‖point j x‖^2) / mass ν (2^j)

variable {ν : State}

theorem weight_moment (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    volumeWeight ν (i+4) ≤ 1048576 *
      (secondMoment ν (i+4) * mass ν (2^(i+4))) := by
  let r := (2:ℕ)^i
  let R := (2:ℕ)^(i+4)
  have hr : r ≤ R := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  let E := box R \ box r
  have he : ∑ x ∈ E, kernel ν x = mass ν R - mass ν r :=
    eq_sub_of_add_eq (Finset.sum_sdiff (Critical.Cut.box_subset hr))
  have hn (x : Site) (hx : x ∈ E) : (1:ℝ)/16 ≤ ‖point (i+4) x‖ := by
    have hs := lt_of_not_ge (mt Critical.mem_box_norm.mpr (Finset.mem_sdiff.mp hx).2)
    unfold r at hs
    rw [Nat.cast_pow,Nat.cast_two] at hs
    rw [Harmonic.Volume.snap_norm,pow_add,le_div_iff₀ (by positivity)]
    linarith only [hs]
  have hu : (∑ x ∈ E, kernel ν x) * (1/256) ≤
      ∑ x ∈ box R, kernel ν x * ‖point (i+4) x‖^2 := by
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (show 1/256 ≤ ‖point (i+4) x‖^2 by
        exact le_trans (by norm_num : (1:ℝ)/256 ≤ (1/16)^2)
          (pow_le_pow_left₀ (by norm_num) (hn x hx) 2)) (Charge.kernel_nonneg hν _)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun x _ _ => mul_nonneg (Charge.kernel_nonneg hν x) (sq_nonneg _))
  rw [he] at hu
  rw [secondMoment,div_mul_cancel₀ _ (Charge.mass_pos hν _).ne']
  unfold R r at hu
  linarith only [hu,weight_step hν i]

private theorem cutoff (j : ℕ) {x : Site} (hx : x ∈ box (2^j)) :
    max 0 (1-‖point j x‖^2) = 1-‖point j x‖^2 := by
  have he := Critical.mem_box_norm.mp hx
  rw [Nat.cast_pow,Nat.cast_two] at he
  have hu : ‖point j x‖ ≤ 1 := by
    rw [Harmonic.Volume.snap_norm,div_le_one (by positivity)]
    exact he
  exact max_eq_right (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hu))

theorem moment_complement (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    (∑' x : Site, kernel ν x * max 0 (1-‖point j x‖^2)) / mass ν (2^j) =
      1 - secondMoment ν j := by
  rw [tsum_eq_sum (s := box (2^j)) (fun x hx => ?_)]
  · have he := Finset.sum_congr (s₁ := box (2^j)) (s₂ := box (2^j)) rfl
      (fun x hx => congrArg (kernel ν x * ·) (cutoff j hx))
    rw [he]
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sub_div,secondMoment,mass]
    rw [div_self (show (∑ x ∈ box (2^j), kernel ν x) ≠ 0 from (Charge.mass_pos hν _).ne')]
  · have ht := lt_of_not_ge (mt Critical.mem_box_norm.mpr hx)
    rw [Nat.cast_pow,Nat.cast_two] at ht
    have hh : 1 ≤ ‖point j x‖ := by
      rw [Harmonic.Volume.snap_norm,one_le_div (by positivity)]
      exact ht.le
    rw [max_eq_left (sub_nonpos.mpr (one_le_pow₀ hh)),mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

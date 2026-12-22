module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Center
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Separated

/-! A lower estimate before averaging over the two separated cubes.
It uses the actual change in the mixed moment, without dividing by a
possibly small magnetic two-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}

theorem sum_cost (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∑ x ∈ box R, ∑ y ∈ box R, cost ν R x y) = 2 * variance ν R ^ 2 * gap ν R := by
  have hf : (∫ σ, ‖window ν R σ‖^4 ∂ν.toMeasure) =
      (variance ν R)⁻¹ ^ 2 * ∫ σ, ‖total R σ‖^4 ∂ν.toMeasure := by
    simp only [window,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      show 4 = 2*2 from rfl, pow_mul,sq_abs,weight_sq hν,integral_const_mul]
  have hp := variance_pos hν R
  have he : (∑ x ∈ box R, ∑ y ∈ box R, cost ν R x y) =
      ∑ x ∈ box R, ∑ i ∈ box R, ∑ y ∈ box R, ∑ j ∈ box R, Bridge.deficit ν x i y j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he,sum_deficit hν,gap,hf]
  field_simp

theorem sum_legs (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x : Site) :
    (∑ y ∈ box R, leg ν R x y) = variance ν R * fusion ν R x := by
  rw [Encounter.fusion_eq_div hν, mul_div_cancel₀ _ (variance_pos hν _).ne']
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Bridge.fourPoint_swap ν x x i j

theorem sum_pair (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    (∑ i ∈ box R, ∑ j ∈ box R, Bridge.fourPoint ν x i y j) =
      twoPoint ν (x-y) * variance ν R + row ν R y * row ν R x - cost ν R x y := by
  have hs (a b : Site) : spinTwoPoint ν (b-a) = twoPoint ν (a-b) := by
    rw [← neg_sub a b]
    exact spinTwoPoint_neg (Threshold.state_of_free hν).stationary _
  have h (i j : Site) : Bridge.fourPoint ν x i y j =
      twoPoint ν (x-y) * spinTwoPoint ν (j-i) + twoPoint ν (i-y) * twoPoint ν (j-x) -
        Bridge.deficit ν x i y j := by
    rw [Bridge.deficit, hs x y, hs i y]
    change _ = _ + _ - (_ + twoPoint ν (j-x) * twoPoint ν (i-y) - _)
    ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,variance_eq_sum hν,row,cost]

theorem exchange_box (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    kernel ν (x-y) * (row ν R x * row ν R y) ≤
      kernel ν (x-y) * cost ν R x y +
        twoPoint ν (x-y) * variance ν R * (mixed ν R x y - kernel ν (x-y)) +
        leg ν R x y * leg ν R y x := by
  have h := Finset.sum_le_sum (s := box R) (fun i _ =>
    Finset.sum_le_sum (s := box R) (fun j _ => exchange hν x y i j))
  have hJ : (∑ i ∈ box R, ∑ j ∈ box R, Dipole.mixed ν x y i j) =
      variance ν R * mixed ν R x y := by
    rw [mixed_sum,weight_sq hν,mul_inv_cancel_left₀ (variance_pos hν R).ne']
  have hT : (∑ i ∈ box R, ∑ j ∈ box R,
      Bridge.fourPoint ν x x y j * Bridge.fourPoint ν y y x i) =
      leg ν R x y * leg ν R y x := by
    rw [Finset.sum_comm]
    exact (Finset.sum_mul_sum _ _ _ _).symm
  simp only [Finset.sum_add_distrib] at h
  rw [hT] at h
  simp only [← Finset.mul_sum,hJ,sum_pair hν] at h
  linarith only [h]

theorem separated_point (hν : IsFreeBoundaryState betaChi ν)
    (hs : Separated ν M R D E) {x y : Site} (hx : x ∈ D) (hy : y ∈ E) :
    mass ν R / (box R).card * (boxSum ν R)^2 / 128 ≤
      (M * (mass ν R / (box R).card)) * cost ν R x y +
      M * (boxSum ν R / (box R).card) * variance ν R *
        (mixed ν R x y - kernel ν (x-y)) + leg ν R x y * leg ν R y x := by
  have hy₀ := row_nonneg hν R y
  have hx₀ := row_nonneg hν R x
  have hX := Threshold.boxSum_pos hν R
  have hY := mass_pos hν R
  have hr := mul_le_mul (row_lower hν (hs.left hx)) (row_lower hν (hs.right hy))
    hX.le (by positivity)
  have hl := mul_le_mul (hs.lower x hx y hy) hr (mul_self_nonneg _) (kernel_nonneg hν _)
  have hrow : mass ν R / (box R).card * (boxSum ν R)^2 / 128 ≤
      kernel ν (x-y) * (row ν R x * row ν R y) := by linarith only [hl]
  refine hrow.trans ((exchange_box hν R x y).trans ?_)
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (hs.upper x hx y hy) (cost_nonneg hν R x y))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hs.magnetic x hx y hy) (variance_pos hν R).le)
      (sub_nonneg.mpr (kernel_le_mixed hν R x y)))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower
end

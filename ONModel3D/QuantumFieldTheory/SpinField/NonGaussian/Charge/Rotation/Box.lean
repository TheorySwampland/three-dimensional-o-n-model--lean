module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! The sum of the complex four-point deficits is the negative real
box cumulant times 8/3. Sliding the susceptibility bound allows a fixed
enlargement of the summation box while retaining the original denominator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Critical Mesh Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2}

theorem sum_fourPoint (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, Bridge.fourPoint ν o z x y) =
      ∫ σ, ‖total R σ‖^4 ∂ν.toMeasure := by
  let Z (x : Site) (σ : SpinConfiguration 2) := XY.point (σ x)
  let T (o z x y : Site) (σ : SpinConfiguration 2) :=
    XY.re (Z o σ * Z z σ / (Z x σ * Z y σ))
  have hc (x) : Continuous (Z x) := XY.point.continuous.comp (continuous_apply x)
  have hi (o z x y) : Integrable (T o z x y) ν.toMeasure := by
    have h : Continuous (T o z x y) :=
      XY.continuous_re.comp (((hc o).mul (hc z)).div' ((hc x).mul (hc y)))
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : ‖total R σ‖^4 =
      ∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, T o z x y σ := by
    have h : ‖total R σ‖^4 = ((total R σ * total R σ) * conj (total R σ * total R σ)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_mul]
      ring
    have hp : total R σ * total R σ =
        ∑ o ∈ box R, ∑ z ∈ box R, (Z o σ : ℂ) * (Z z σ : ℂ) :=
      Finset.sum_mul_sum _ _ (fun o => (Z o σ : ℂ)) (fun z => (Z z σ : ℂ))
    rw [h, hp]
    simp only [map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum, T, div_eq_mul_inv, XY.re, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
  simp only [he]
  rw [integral_finsetSum _ (fun o _ => integrable_finsetSum _ fun z _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi o z x y)]
  apply Finset.sum_congr rfl
  intro o _
  rw [integral_finsetSum _ (fun z _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi o z x y)]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi o z x y)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi o z x y)]
  rfl

theorem sum_deficit (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, Bridge.deficit ν o z x y) =
      2 * (variance ν R)^2 - ∫ σ, ‖total R σ‖^4 ∂ν.toMeasure := by
  let G (o x : Site) := spinTwoPoint ν (x-o)
  let row (o) := ∑ x ∈ box R, G o x
  have hp (o z) : (∑ x ∈ box R, ∑ y ∈ box R, G o x * G z y) = row o * row z :=
    (Finset.sum_mul_sum _ _ (G o) (G z)).symm
  have hq (o z) : (∑ x ∈ box R, ∑ y ∈ box R, G o y * G z x) = row o * row z :=
    Finset.sum_comm.trans (hp o z)
  have hr : (∑ o ∈ box R, ∑ z ∈ box R, row o * row z) = (variance ν R)^2 := by
    rw [variance_eq_sum hν, sq]
    exact (Finset.sum_mul_sum _ _ row row).symm
  simp only [Bridge.deficit, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_fourPoint]
  change (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, G o x * G z y) +
    (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, G o y * G z x) - _ = _
  simp only [hp, hq, hr, two_mul]

theorem sum_deficit_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    (∑ o ∈ box R, ∑ z ∈ box R, ∑ x ∈ box R, ∑ y ∈ box R, Bridge.deficit ν o z x y) =
      8 / 3 * boxDeficit ν R := by
  rw [sum_deficit hν, variance_eq hν, integral_total_fourth (input_of_free hν).symmetric,
    boxDeficit]
  ring

/-- The ordered-tuple version includes every partial diagonal. -/
theorem sum_deficit_tuple (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    3 * (∑ x : Fin 4 → ↥(box R),
      Bridge.deficit ν (x 0).val (x 1).val (x 2).val (x 3).val) = 8 * boxDeficit ν R := by
  let e := (Fin.appendEquiv (α := ↥(box R)) 2 2).symm.trans
    (Equiv.prodCongr (finTwoArrowEquiv _) (finTwoArrowEquiv _))
  have h := Equiv.sum_comp e (fun p =>
    Bridge.deficit ν p.1.1.val p.1.2.val p.2.1.val p.2.2.val)
  simp only [Fintype.sum_prod_type] at h
  have h' := sum_deficit_eq hν R
  simp only [← Finset.sum_coe_sort (box R)] at h'
  change 3 * (∑ x, Bridge.deficit ν (e x).1.1.val (e x).1.2.val
    (e x).2.1.val (e x).2.2.val) = _
  rw [h, h']
  ring

private theorem box_scale (hν : IsFreeBoundaryState betaChi ν)
    {k R : ℕ} (hk : 0 < k) (hR : 0 < R) :
    (↑(k*R) : ℝ)^3 * boxSum ν (k*R) ≤
      (k^5 * slidingConstant) * ((R:ℝ)^3 * boxSum ν R) := by
  have hs := Threshold.boxSum_scale hν hR (Nat.le_mul_of_pos_left R hk)
  calc
    _ = (↑(k*R) : ℝ)^5 * (boxSum ν (k*R) / (↑(k*R) : ℝ)^2) := by field_simp
    _ ≤ (↑(k*R) : ℝ)^5 * (slidingConstant * (boxSum ν R / (R:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [Nat.cast_mul]; field_simp

theorem boxDeficit_mul (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun R : ℕ =>
      (∑ o ∈ box (k*R), ∑ z ∈ box (k*R), ∑ x ∈ box (k*R), ∑ y ∈ box (k*R),
        Bridge.deficit ν o z x y) / ((R:ℝ)^3 * boxSum ν R)^2) atTop (𝓝 0) := by
  let C : ℝ := k^5 * slidingConstant
  have hk' : Tendsto (fun R : ℕ => k*R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R hk) tendsto_id
  have hl := ((boxDeficit_tendsto hν hF hW).comp hk').const_mul (C^2)
  rw [mul_zero] at hl
  have ht : Tendsto (fun R : ℕ => boxDeficit ν (k*R) / ((R:ℝ)^3 * boxSum ν R)^2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun R =>
      div_nonneg (boxDeficit_nonneg hν _) (sq_nonneg _)) ?_ hl
    filter_upwards [eventually_gt_atTop 0] with R hR
    have hp := Threshold.boxSum_pos hν R
    have hq := Threshold.boxSum_pos hν (k*R)
    simp only [Function.comp_apply]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ boxDeficit ν (k*R) * (C * ((R:ℝ)^3 * boxSum ν R))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (box_scale hν hk hR) 2)
          (boxDeficit_nonneg hν _)
      _ = _ := by ring
  simpa only [sum_deficit_eq hν, mul_div_assoc, mul_zero] using ht.const_mul (8 / 3)

theorem boxDeficit_three (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (hW : VanishingFourth ν F) :
    Tendsto (fun R : ℕ =>
      (∑ o ∈ box (3*R), ∑ z ∈ box (3*R), ∑ x ∈ box (3*R), ∑ y ∈ box (3*R),
        Bridge.deficit ν o z x y) / ((R:ℝ)^3 * boxSum ν R)^2) atTop (𝓝 0) :=
  boxDeficit_mul hν hF hW (by decide : 0 < 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Interior

/-! Relate the positive-field charge on the axis to a fixed box of
pairs. For this direction the scalar transverse reading and its axis
sum suffice. The difference of two sites costs at most a factor four
in the zero-field radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open MeasureTheory NonGaussian Threshold Qualification StatisticalMechanics
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Product.Axis (IsReading axisSum)
open PhaseDiagram.Decay.Radial (rad rad_add_le mem_box_iff rad_neg card_box)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h : ℝ}

private theorem square_count (s : ℕ) :
    (s:ℝ)^3 ≤ 3 * ∑ i ∈ Finset.range (s+1), (1 + (i:ℝ))^2 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith only [ih,Nat.cast_nonneg (α := ℝ) s]

theorem sine_axis :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ s : ℕ,
      (s:ℝ)^3 * sine h (axis s) ≤ C * ∑ x ∈ box s, sine h x := by
  obtain ⟨C,hC,hc⟩ := IsReading.axisSum_le
  refine ⟨3*C,by positivity,fun h hh s => ?_⟩
  rw [mul_assoc (3:ℝ)]
  refine (mul_le_mul_of_nonneg_right (square_count s) (sine_bounds hh _).1).trans ?_
  rw [mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hc (sine_reading hh) s)) (by norm_num)
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((sine_reading hh).antitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (by positivity)

private theorem charge_nonneg (hh : 0 < h) (x : Site) : 0 ≤ Charge.kernel (state h) x :=
  (mul_nonneg zero_le_two (sine_bounds hh x).1).trans (sine_neutral hh x)

theorem pair_lower (hh : 0 < h) (s : ℕ) :
    (s:ℝ)^3 * (2 * ∑ x ∈ box s, sine h x) ≤ sumPairs (state h) (box (2*s)) := by
  have hv : (s:ℝ)^3 ≤ ((box s).card:ℝ) := by
    rw [card_box]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) s]) 3
  refine (mul_le_mul_of_nonneg_right hv
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun x _ => (sine_bounds hh x).1))).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const,sumPairs]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Critical.Cut.box_subset (by omega : s ≤ 2*s))
    (fun x _ _ => Finset.sum_nonneg fun y _ => charge_nonneg hh (x-y)))
  refine Finset.sum_le_sum fun x hx => ?_
  let f := fun z : Site => x-z
  have hf : (box s).image f ⊆ box (2*s) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_box_iff,show f z = x + -z from sub_eq_add_neg ..]
    have h₁ := mem_box_iff.mp hx
    have h₂ := mem_box_iff.mp hz
    have h₃ := rad_add_le x (-z)
    rw [rad_neg] at h₃
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hf
    (fun y _ _ => charge_nonneg hh (x-y)))
  rw [Finset.sum_image (show Function.Injective f from sub_right_injective).injOn,Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by rw [show x - f y = y from sub_sub_cancel x y]; exact sine_neutral hh y

theorem axis_pair :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ s : ℕ,
      (s:ℝ)^6 * Charge.axial (state h) s ≤
        (s:ℝ)^6 * harmonic h ^ 2 + C * sumPairs (state h) (box (2*s)) := by
  obtain ⟨C,hC,hc⟩ := sine_axis
  refine ⟨C,hC,fun h hh s => ?_⟩
  refine (mul_le_mul_of_nonneg_left (neutral_upper hh (axis s)) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hl := mul_le_mul_of_nonneg_left (hc h hh s) (by positivity : 0 ≤ 2 * (s:ℝ)^3)
  have hr := mul_le_mul_of_nonneg_left (pair_lower hh s) hC.le
  linarith only [hl,hr]

theorem pair_upper (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) :
    sumPairs ν (box (2*s)) ≤ ((box (2*s)).card:ℝ) * (1001^2 * Charge.mass ν s) := by
  have hc := (Charge.mass_doubling hν (2*s)).trans
    (mul_le_mul_of_nonneg_left (Charge.mass_doubling hν s) (by norm_num))
  rw [← mul_assoc (1001:ℝ),← sq] at hc
  rw [sumPairs,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  let f := fun z : Site => x-z
  have hf : (box (2*s)).image f ⊆ box (2*(2*s)) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_box_iff,show f z = x + -z from sub_eq_add_neg ..]
    have h₁ := mem_box_iff.mp hx
    have h₂ := mem_box_iff.mp hz
    have h₃ := rad_add_le x (-z)
    rw [rad_neg] at h₃
    omega
  rw [← Finset.sum_image (f := Charge.kernel ν) (show Function.Injective f from sub_right_injective).injOn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hf (fun y _ _ => Charge.kernel_nonneg hν y)).trans hc

theorem volume {s : ℕ} (hs : 1 ≤ s) : ((box (2*s)).card:ℝ) ≤ 125 * (s:ℝ)^3 := by
  rw [card_box]
  push_cast
  rw [show (125:ℝ) = 5^3 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [(Nat.one_le_cast.mpr hs : (1:ℝ) ≤ s)]) 3

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

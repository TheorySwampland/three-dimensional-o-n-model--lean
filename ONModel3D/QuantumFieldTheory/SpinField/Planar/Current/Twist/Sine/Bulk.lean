module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine

/-! The inner part costs a constant times the box work times the square
of the second harmonic. On the complement, comparison with the real
transverse kernel gives a preliminary fourth-power bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open Filter StatisticalMechanics Susceptibility NonGaussian Threshold
open IntegerCharge.Growth.History (State)
open Stiffness.Slab (fieldKernel)
open Charge.Tail (radius radius_le rowConstant rowConstant_pos)
open Current.Field

variable {ν : State} {h b D δ A : ℝ} {s : ℕ}

theorem exterior_point (hν : IsFreeBoundaryState betaChi ν)
    (hh : 0 < h) (hs : 1 ≤ s) (hb : 0 < b)
    (hm : b * Real.sqrt (boxDensity ν s) ≤ magnet h) (x : Site) (hx : x ∉ box s) :
    sine h x ≤ (4 * (Critical.pointDecayConstant / b ^ 2) + 6) * magnet h ^ 2 *
      fieldKernel (N := 2) betaChi 0 1 h x := by
  have hr := Kernel.reading (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh
  obtain ⟨i,hi⟩ := radius_coord x
  have hu := hr.le_coord x i
  rw [hi] at hu
  have ht := hu.trans ((hr.antitone (show s ≤ radius x from le_of_not_ge (mt radius_le.mp hx))).trans
    (ordinary_axis hν hh hs hb hm))
  exact (point hh x).trans (mul_le_mul_of_nonneg_right (by linarith only [ht])
    (Kernel.nonneg (by decide) (by decide) betaChi_pos hh _))

theorem exterior_sum (hν : IsFreeBoundaryState betaChi ν)
    (hh : 0 < h) (hs : 1 ≤ s) (hb : 0 < b)
    (hm : b * Real.sqrt (boxDensity ν s) ≤ magnet h) :
    h * magnet h * (∑' x, sine h x) ≤ h * magnet h * (∑ x ∈ box s, sine h x) +
      (4 * (Critical.pointDecayConstant / b ^ 2) + 6) * magnet h ^ 4 := by
  let C := 4 * (Critical.pointDecayConstant / b ^ 2) + 6
  have hp := magnet_pos hh
  have hc : 0 ≤ C := by unfold C; have := Critical.pointDecayConstant_pos; positivity
  have hu : (∑' x, sine h x) ≤ (∑ x ∈ box s, sine h x) +
      C * magnet h ^ 2 * Moment.mass h := by
    refine le_of_tendsto' (sine_sum hh).1.hasSum fun F => ?_
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x => x ∈ box s)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => (sine_bounds hh x).1)) ?_
    refine (Finset.sum_le_sum (fun x hx =>
      exterior_point hν hh hs hb hm x (Finset.mem_filter.mp hx).2)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Kernel.summable (N := 2) (i := 0) (j := 1) (by decide) (by decide) betaChi_pos hh).sum_le_tsum
        _ (fun x _ => Kernel.nonneg (by decide) (by decide) betaChi_pos hh x)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hu (mul_pos hh hp).le).trans_eq ?_
  rw [mul_add]
  congr 1
  unfold C
  rw [ward hh]
  ring

/-- This estimate controls the entire inner part of the charge-two
row, including the diagonal, at the smaller harmonic scale. -/
theorem interior_sum (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      (∀ i : ℕ, 2^i ≤ 2^j → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) →
      h * magnet h * (∑ x ∈ box (2^j), sine h x) ≤ C * work (2^j) h * harmonic h ^ 2 := by
  obtain ⟨K,hK,hv⟩ := harmonic_volume hν hδ hA hy hb
  have hr := rowConstant_pos hδ hA
  let E := 1 + 1000 * D * rowConstant δ A
  have he : 0 < E := by unfold E; positivity
  refine ⟨E*K,by positivity,fun j h hh hm hk => ?_⟩
  have hu := (sine_box hν hδ hA (hy j) hh hD hk).trans
    (mul_le_mul_of_nonneg_left (hv j h hh hm) he.le)
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans hu)
    (mul_pos hh (magnet_pos hh)).le).trans_eq ?_
  unfold work E
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

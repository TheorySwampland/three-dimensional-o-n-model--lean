module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SpinTransfer
import MaximalCorrelation.Basis

/-! Sum the reflected point differences on a short lattice path.
The admissible displacement is measured in the same maximum norm
that defines the susceptibility boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState exists_good_path)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b : ℕ} {M : ℝ} {x w : Site}

private theorem spinTwoPoint_edge (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hm : 0 ≤ M)
    (hM : ∀ y : Site, (b:ℝ) ≤ dist y 0 → spinTwoPoint ν y ≤ M)
    (n : Normal) (hx : 4 * (b:ℝ) + 10 * dist w 0 ≤ |(n.ht x : ℝ)|)
    {u v : Site} (hu : dist u 0 ≤ 5 * dist w 0) (hv : dist v 0 ≤ 5 * dist w 0)
    (he : v = u + n.v) :
    |spinTwoPoint ν (x+v) - spinTwoPoint ν (x+u)| ≤ M / ((b:ℝ)+1) := by
  rcases le_total 0 (n.ht x : ℝ) with h | h
  · rw [abs_of_nonneg h] at hx
    have hu' : 4 * (b:ℤ) ≤ n.ht (x+u) := by
      rw [map_add]
      exact_mod_cast (show 4 * (b:ℝ) ≤ (n.ht x : ℝ) + n.ht u by
        linarith [(abs_le.mp (n.bound u)).1])
    rw [he,← add_assoc]
    exact spinTwoPoint_step hr hs hg hm hM n hu'
  · rw [abs_of_nonpos h] at hx
    have hv' : 4 * (b:ℤ) ≤ n.ht (-(x+v)) := by
      rw [map_neg,map_add]
      exact_mod_cast (show 4 * (b:ℝ) ≤ -((n.ht x : ℝ) + n.ht v) by
        linarith [(abs_le.mp (n.bound v)).2])
    have hstep := spinTwoPoint_step hr hs hg hm hM n hv'
    rw [show -(x+v)+n.v = -(x+u) by rw [he]; abel,
      spinTwoPoint_neg hr.stationary,spinTwoPoint_neg hr.stationary,abs_sub_comm] at hstep
    exact hstep

theorem spinTwoPoint_displacement (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hm : 0 ≤ M)
    (hM : ∀ y : Site, (b:ℝ) ≤ dist y 0 → spinTwoPoint ν y ≤ M)
    (hx : 4 * (b:ℝ) + 10 * dist w 0 ≤ dist x 0) :
    |spinTwoPoint ν (x+w) - spinTwoPoint ν x| ≤
      5 * dist w 0 * (M / ((b:ℝ)+1)) := by
  obtain ⟨p,m,h0,hw,hl,he,hd⟩ := exists_good_path x w
  let f (a : ℕ) := spinTwoPoint ν (x+p a)
  have hstep (a : ℕ) (ha : a < m) : |f (a+1) - f a| ≤ M / ((b:ℝ)+1) := by
    obtain ⟨n,hn,h⟩ := he a ha
    have hu := hd a ha.le
    have hv := hd (a+1) ha
    rcases h with h | h
    · exact spinTwoPoint_edge hr hs hg hm hM n (hx.trans hn) hu hv h
    · rw [abs_sub_comm]
      exact spinTwoPoint_edge hr hs hg hm hM n (hx.trans hn) hv hu
        (by rw [h,sub_add_cancel])
  have h := Finset.abs_sum_le_sum_abs (fun a => f (a+1) - f a) (Finset.range m)
  rw [Finset.sum_range_sub] at h
  have hsum := h.trans (Finset.sum_le_card_nsmul _ _ _ fun a ha =>
    hstep a (Finset.mem_range.mp ha))
  rw [Finset.card_range,nsmul_eq_mul] at hsum
  have hfin := hsum.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  simpa only [f,h0,hw,add_zero] using hfin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end

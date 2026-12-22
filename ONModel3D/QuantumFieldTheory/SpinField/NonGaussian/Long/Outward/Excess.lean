module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Exchange

/-! Sum the six-point estimate over the two marked boxes. The error
is paid once by the annular mass, with no dependence on the last
ordinary endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Bridge Threshold
open ResidencePower (near far shell cross_magnetic second near_card far_card Cubic first)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B R : ℕ}
    {d c A t a M : ℝ} {b : Site}

theorem second_lower (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) (ha : 0 < a) (ht : 0 < t) (hA : 0 < A)
    (hg : ∀ z ∈ ringSites (span B) R, d * a ≤ twoPoint ν z)
    (hdrop : 8 * axial ν (B*(5*R)) ≤ axial ν (5*R))
    (hk : ∀ x ∈ near R, ∀ y ∈ far B R, c * t^2 ≤ Charge.kernel ν (y-x))
    (hh : ∀ u ∈ ringSites (span B) R, ∀ v ∈ ringSites (span B) R,
      fourPoint ν 0 0 u v ≤ A * a * t) (hb : b ∈ far (B+2) R) :
    c/2 * ((R:ℝ)^3 * t)^2 ≤ secondSum ν b (near R) (far B R) +
      (A/d^2 * (t/a)) * pairMass ν (ringSites (span B) R) := by
  have hl (x) (hx : x ∈ near R) (y) (hy : y ∈ far B R) :
      c/2 * t^2 ≤ second ν b x y / 2 + (A/d^2 * (t/a)) * fourPoint ν x x y 0 := by
    rw [fourPoint_swap ν x x]
    apply exchange hν hd ha ht hA (hg _ (cross_mem hx hy)) (hg _ (sink_mem hb))
      (cross_magnetic hν (fun _ => Charge.twoPoint_axis_le hν le_rfl) hdrop hx hy)
      (closer hν hb hy) (hk x hx y hy)
    rw [NearLeg.Mirror.center hν]
    apply hh _ _ _ (sink_sub_mem hb (Finset.mem_union_right _ hy))
    rw [← neg_sub y x]
    exact neg_mem (cross_mem hx hy)
  have hu := Finset.sum_le_sum (s := near R) fun x hx =>
    Finset.sum_le_sum (s := far B R) (hl x hx)
  simp only [Finset.sum_const,nsmul_eq_mul,near_card,far_card,Nat.cast_pow,
    Finset.sum_add_distrib,← Finset.mul_sum] at hu
  refine le_trans (by ring : _ = (R:ℝ)^3 * ((R:ℝ)^3 * (c/2*t^2))).le (hu.trans ?_)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_sum hν
    (fun _ hx => neg_mem (shell_mem (Finset.mem_union_left _ hx)))
    (fun _ hx _ hy => cross_mem hx hy)) (by positivity))

theorem first_lower (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (ht : 0 < t) (hc : 0 < c) (hm : 0 < M)
    (h : ∀ᶠ r : ℕ in atTop, Cubic (freeLaw betaChi (box r)) b (near R) (far B R)
      (shell B R) (M * ((R:ℝ)^3*t)^3))
    (hs : c/4 * ((R:ℝ)^3*t)^2 ≤ secondSum ν b (near R) (far B R)) :
    (c/4)^2 / M * ((R:ℝ)^3*t) ≤ ∑ x ∈ shell B R, first ν b x := by
  have he := lower_limit hν Finset.subset_union_left Finset.subset_union_right (by positivity) h
  have hp := pow_le_pow_left₀ (by positivity) (hs.trans (le_max_right 0 _)) 2
  apply le_of_mul_le_mul_left _ (show 0 < M * ((R:ℝ)^3*t)^3 by positivity)
  exact le_trans (le_of_eq (by field_simp)) (hp.trans he)

theorem first_mass (hν : IsFreeBoundaryState betaChi ν) (B R : ℕ) :
    (∑ b ∈ far (B+2) R, ∑ x ∈ shell B R, Arm.visitMoment ν x b) ≤
      pairMass ν (ringSites (span B) R) := by
  rw [Finset.sum_comm]
  have hl := mass_sum hν (E := shell B R) (F := far (B+2) R)
    (fun _ hx => neg_mem (shell_mem hx)) (fun _ hx _ hb => sink_sub_mem hb hx)
  refine le_trans (le_of_eq ?_) hl
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fourPoint_comm_right,ResidencePower.fourPoint_shift hν,sub_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end

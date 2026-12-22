module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Excess

/-! The same annular sum dominates the exchange error and the averaged
first moment. These alternatives give one uniform lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Bridge Threshold
open ResidencePower (near far shell far_card Cubic)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B R : ℕ}
    {d c A t a M : ℝ}

def price (c d A M : ℝ) := min (c/4 / (A/d^2)) ((c/4)^2 / M * (2*d))

theorem price_pos (hc : 0 < c) (hd : 0 < d) (hA : 0 < A) (hm : 0 < M) :
    0 < price c d A M := by unfold price; positivity

theorem mass_lower (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (hd : 0 < d) (ha : 0 < a) (ht : 0 < t)
    (hA : 0 < A) (hc : 0 < c) (hm : 0 < M)
    (hg : ∀ z ∈ ringSites (span B) R, d * a ≤ twoPoint ν z)
    (hdrop : 8 * axial ν (B*(5*R)) ≤ axial ν (5*R))
    (hk : ∀ x ∈ near R, ∀ y ∈ far B R, c * t^2 ≤ Charge.kernel ν (y-x))
    (hh : ∀ u ∈ ringSites (span B) R, ∀ v ∈ ringSites (span B) R,
      fourPoint ν 0 0 u v ≤ A * a * t)
    (hT : ∀ b ∈ far (B+2) R, ∀ᶠ r : ℕ in atTop,
      Cubic (freeLaw betaChi (box r)) b (near R) (far B R) (shell B R)
        (M * ((R:ℝ)^3*t)^3)) :
    price c d A M * ((R:ℝ)^3)^2 * a * t ≤ pairMass ν (ringSites (span B) R) := by
  let J := pairMass ν (ringSites (span B) R)
  let V := (R:ℝ)^3
  have hp : 0 < V := by unfold V; positivity
  rcases le_total (c/4 / (A/d^2) * V^2 * a * t) J with h | h
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg V)) ha.le) ht.le) h
  have he : A/d^2 * (t/a) * J ≤ c/4 * (V*t)^2 :=
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A/d^2 * (t/a))).trans_eq
      (by field_simp)
  have hb (b : Site) (h : b ∈ far (B+2) R) :
      (c/4)^2 / M * (V*t) * (2*(d*a)) ≤ ∑ x ∈ shell B R, Arm.visitMoment ν x b := by
    have hs : c/2 * (V*t)^2 ≤ secondSum ν b (near R) (far B R) + A/d^2 * (t/a) * J :=
      second_lower hν hd ha ht hA hg hdrop hk hh h
    have hu : c/4 * (V*t)^2 ≤ secondSum ν b (near R) (far B R) := by
      linarith only [hs,he]
    rw [← visit_sum hν]
    exact mul_le_mul (first_lower hν hR ht hc hm (hT b h) hu)
      (mul_le_mul_of_nonneg_left (hg b (sink_mem h)) zero_le_two) (by positivity)
      ((show 0 ≤ (c/4)^2 / M * (V*t) by positivity).trans
        (first_lower hν hR ht hc hm (hT b h) hu))
  have hu := (Finset.sum_le_sum hb).trans (first_mass hν B R)
  rw [Finset.sum_const,nsmul_eq_mul,far_card,Nat.cast_pow] at hu
  refine le_trans ?_ hu
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg V)) ha.le) ht.le).trans_eq
      (by unfold V; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end

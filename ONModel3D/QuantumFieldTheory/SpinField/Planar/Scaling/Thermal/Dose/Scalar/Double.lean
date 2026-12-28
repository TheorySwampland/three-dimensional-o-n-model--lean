module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Stage

/-! At a doubling step the old part of the envelope loses a factor
2^(-α). On its new part the distant-bond cancellation applies. The
coefficient change is evaluated on the same corrected observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open MeasureTheory NonGaussian Stress.Fixed

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n j k K : ℕ} {α C U L ε B V : ℝ}

private theorem weighted (ha : 0 < α) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : 2 ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B)
    (he : Envelope ν α r n (remove ν (meter ν n F) F) B)
    (hj : r ≤ j) (hj' : j ≤ 2*n) :
    weight α j (2*n) * size ν j (remove ν (meter ν n F) F) ≤
      (((1:ℝ)/2)^α + ε) * B := by
  rcases le_total j n with h | h
  · rw [weight_double,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (he _ hj h) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc.positive.le) hB)
  · refine (mul_le_of_le_one_left (size_nonneg ..) (weight_one ha hj')).trans ?_
    exact (hc.remainder hν hT hr hn hB he _ h hj').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB)

theorem Bound.advance (h : Bound ν k C U L) (ha : 0 < α) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (hn : K*r ≤ n) (hs : Stage ν α r n F V) :
    Stage ν α r (2*n) F V := by
  obtain ⟨B,hB,hv,he⟩ := hs
  have hδ := h.change hc hν hT hr hn hB he
  have hL := h.test
  have hU := h.unit
  have hε := hc.positive
  let q := ((1:ℝ)/2)^α
  have hq : 0 ≤ q := by unfold q; positivity
  refine ⟨(q+ε+L*ε*U)*B,by positivity,?_,?_⟩
  · have ht := hc.contract
    change q + _ + _ + _ ≤ _ at ht
    have hl := mul_le_mul_of_nonneg_right ht hB
    linarith only [hl,hv,hδ,abs_sub_abs_le_abs_sub (meter ν (2*n) F) (meter ν n F)]
  · intro j hj hj'
    have hy := rebase hT.scalar.bounded ν (meter ν n F) (meter ν (2*n) F) j
    refine (mul_le_mul_of_nonneg_left hy (weight_nonneg ..)).trans ?_
    rw [mul_add]
    have hm := weighted ha hc hν hT (h.threshold.trans hr) hn hB he hj hj'
    have hp := mul_le_mul hδ (h.anchor j (hr.trans hj)) (size_nonneg ..)
      (show 0 ≤ L * (ε*B) by positivity)
    have hsmall := (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (size_nonneg ..))
      (weight_one ha hj')).trans hp
    exact (add_le_add hm hsmall).trans_eq (by unfold q; ring)

theorem Bound.interval (h : Bound ν k C U L) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (hn : K*r ≤ n) (hs : Stage ν α r n F V)
    (hj : n ≤ j) (hj' : j ≤ 2*n) :
    size ν j F ≤ (ε+U)*V := by
  obtain ⟨B,hB,hv,he⟩ := hs
  have hB' := (le_add_of_nonneg_left (abs_nonneg _)).trans hv
  have hv' := hB.trans hB'
  have hm := (le_add_of_nonneg_right hB).trans hv
  have hk := hr.trans ((Nat.le_mul_of_pos_left r hc.radius).trans (hn.trans hj))
  refine (restore hT.scalar.bounded ν (meter ν n F) j).trans ?_
  rw [add_mul,mul_comm U]
  exact add_le_add ((hc.remainder hν hT (h.threshold.trans hr) hn hB he j hj hj').trans
    (mul_le_mul_of_nonneg_left hB' hc.positive.le))
    (mul_le_mul hm (h.anchor _ hk) (size_nonneg ..) hv')

theorem Bound.stage (h : Bound ν k C U L) (ha : 0 < α) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (i : ℕ) :
    Stage ν α r (2^i*(K*r)) F ((1+L+L*U) * (C * (K:ℝ)^3 * size ν r F)) := by
  induction i with
  | zero =>
    rw [pow_zero,one_mul]
    exact h.start_stage ha hT hr hc.radius
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact h.advance ha hc hν hT hr (Nat.le_mul_of_pos_left _ (by positivity)) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end

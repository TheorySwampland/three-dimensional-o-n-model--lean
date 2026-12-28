module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Envelope

/-! A scale records the measured coefficient and a budget for the
corrected word. Their sum can be kept bounded when the scale doubles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open MeasureTheory NonGaussian Stress.Fixed

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {r n j k K : ℕ} {α C U L E ε B V : ℝ}

def Stage (ν : ProbabilityMeasure (SpinConfiguration 2)) (α : ℝ) (r n : ℕ)
    (F : Observable) (V : ℝ) : Prop :=
  ∃ B ≥ (0:ℝ), |meter ν n F| + B ≤ V ∧
    Envelope ν α r n (remove ν (meter ν n F) F) B

/-- A single small error is used throughout all doubling steps. -/
structure Choice (ν : ProbabilityMeasure (SpinConfiguration 2)) (α U L ε : ℝ)
    (K : ℕ) : Prop where
  positive : 0 < ε
  radius : 0 < K
  contract : ((1:ℝ)/2)^α + ε + L*ε*U + L*ε ≤ 1
  reduce : ∀ r ≥ 2, ∀ n ≥ K*r, ∀ F : Observable, Test ν r F →
    meter ν n F = 0 → ∀ B ≥ (0:ℝ), Envelope ν α r n F B →
      ∀ j, n ≤ j → j ≤ 2*n → size ν j F ≤ ε * B

theorem Eliminates.choose (h : Eliminates ν α) (hα : 0 < α) (hU : 0 < U) (hL : 0 < L) :
    ∃ ε K, Choice ν α U L ε K := by
  let q := ((1:ℝ)/2)^α
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let D := 1 + L*U + L
  have hd : 0 < D := by unfold D; positivity
  let ε := (1-q) / D
  have he : 0 < ε := div_pos (sub_pos.mpr hq) hd
  obtain ⟨K,hK,h⟩ := h ε he
  refine ⟨ε,K,he,hK,?_,h⟩
  have hh : ε * D = 1-q := div_mul_cancel₀ _ hd.ne'
  change q + _ + _ + _ ≤ _
  unfold D at hh
  linarith only [hh]

theorem Bound.start_stage (h : Bound ν k C U L) (ha : 0 < α) (hT : Test ν r F)
    (hr : k ≤ r) (hK : 0 < K) :
    Stage ν α r (K*r) F ((1+L+L*U) * (C * (K:ℝ)^3 * size ν r F)) := by
  let X := C * (K:ℝ)^3 * size ν r F
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg h.basic.le (by positivity)) (size_nonneg ..)
  have hn := Nat.le_mul_of_pos_left r hK
  have hm : |meter ν (K*r) F| ≤ L * X :=
    (h.pair _ hr _ hn _ hT).trans
      (mul_le_mul_of_nonneg_left (h.start K _ hr _ hn le_rfl _ hT) h.test.le)
  refine ⟨X + L*X*U,add_nonneg hX (mul_nonneg (mul_nonneg h.test.le hX) h.unit.le),?_,?_⟩
  · change _ ≤ (1+L+L*U) * X
    linarith only [hm]
  · intro j hj hj'
    refine (mul_le_of_le_one_left (size_nonneg ..) (weight_one ha hj')).trans ?_
    refine (remove_size hT.scalar.bounded ν _ _).trans ?_
    exact add_le_add (h.start K _ hr _ hj hj' _ hT)
      (mul_le_mul hm (h.anchor _ (hr.trans hj)) (size_nonneg ..) (mul_nonneg h.test.le hX))

theorem Choice.remainder (h : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : 2 ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B)
    (he : Envelope ν α r n (remove ν (meter ν n F) F) B) :
    ∀ j, n ≤ j → j ≤ 2*n → size ν j (remove ν (meter ν n F) F) ≤ ε*B :=
  h.reduce _ hr _ hn _ (hT.remove hr _) (by
    rw [meter_remove hν hT.scalar.bounded,sub_self]) _ hB he

theorem Bound.change (h : Bound ν k C U L) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (hn : K*r ≤ n) (hB : 0 ≤ B)
    (he : Envelope ν α r n (remove ν (meter ν n F) F) B) :
    |meter ν (2*n) F - meter ν n F| ≤ L * (ε*B) := by
  have hr' := h.threshold.trans hr
  have hnr := (Nat.le_mul_of_pos_left r hc.radius).trans hn
  rw [← meter_remove hν hT.scalar.bounded]
  exact (h.pair _ hr _ (by omega) _ (hT.remove hr' _)).trans
    (mul_le_mul_of_nonneg_left (hc.remainder hν hT hr' hn hB he _ (by omega) le_rfl)
      h.test.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end

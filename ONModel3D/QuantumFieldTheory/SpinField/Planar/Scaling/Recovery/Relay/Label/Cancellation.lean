module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Residual

/-! An approximation of a finite label forecast controls all tests
against a probability vector, uniformly in the number of its entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Filter

variable {Ω B I : Type*} {L X : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {b : Ω → B}
variable [Fintype B] [Fintype I] {F : I → Ω → ℝ} {W : B → I → Ω → ℝ}
    {V : B → Ω → ℝ}

def mark (b : Ω → B) (k : B) : Ω → ℝ :=
  (b ⁻¹' {k}).indicator fun _ => 1

omit [Fintype B] in
theorem mark_measurable (hb : Measurable b) (k : B) : Measurable (mark b k) :=
  measurable_const.indicator (hb (measurableSet_singleton k))

omit m [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem mark_unit (b : Ω → B) (k : B) (ω : Ω) : 0 ≤ mark b k ω ∧ mark b k ω ≤ 1 := by
  classical
  by_cases h : b ω = k <;> simp [mark,h]

def forecast (μ : Measure Ω) (X : MeasurableSpace Ω) (b : Ω → B) (k : B) : Ω → ℝ :=
  μ[mark b k | X]

def score (μ : Measure Ω) (L : MeasurableSpace Ω) (F : I → Ω → ℝ)
    (W : B → I → Ω → ℝ) (k : B) (ω : Ω) : ℝ :=
  ∑ i, centered (m := m) μ L (F i) ω * W k i ω

variable (hW₀ : ∀ k i ω, 0 ≤ W k i ω) (hW₁ : ∀ k ω, ∑ i, W k i ω = 1)

omit m [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
include hW₀ hW₁ in
theorem entry_le_one (k : B) (i : I) (ω : Ω) : W k i ω ≤ 1 := by
  rw [← hW₁ k ω]
  exact Finset.single_le_sum (fun j _ => hW₀ k j ω) (Finset.mem_univ i)

omit [IsFiniteMeasure μ] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
include hW₀ hW₁ in
theorem score_bound (hF : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1)
    (k : B) (ω : Ω) : |score μ L F W k ω| ≤ 1 := by
  unfold score
  calc
    _ ≤ ∑ i, |centered μ L (F i) ω * W k i ω| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, W k i ω := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (hW₀ k i ω)]
      exact mul_le_of_le_one_left (hW₀ k i ω) (centered_bound (hF i) ω)
    _ = 1 := hW₁ k ω

variable (hLX : L ≤ X) (hXm : X ≤ m)
    (hFm : ∀ i, Measurable[X] (F i)) (hF : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1)
    (hWm : ∀ k i, Measurable[L] (W k i))

omit [IsFiniteMeasure μ] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
include hLX hFm hWm in
theorem score_measurable (k : B) : Measurable[X] (score μ L F W k) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (centered_measurable hLX (hFm i)).mul ((hWm k i).mono hLX le_rfl)

omit [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
include hW₀ hW₁ hLX hXm hFm hF hWm in
private theorem score_cancel (hVm : ∀ k, Measurable[L] (V k))
    (hV : ∀ k ω, |V k ω| ≤ 1) (k : B) :
    (∫ ω, V k ω * score μ L F W k ω ∂μ) = 0 := by
  have hWL (i ω) : |W k i ω| ≤ 1 :=
    (abs_of_nonneg (hW₀ k i ω)).trans_le (entry_le_one hW₀ hW₁ k i ω)
  have hm (i : I) : Measurable[L] (fun ω => V k ω * W k i ω) :=
    (hVm k).mul (hWm k i)
  have hh (i : I) : ∀ ω, |V k ω * W k i ω| ≤ 1 := fun ω => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hV k ω)).trans (hWL i ω)
  calc
    _ = ∫ ω, ∑ i, centered μ L (F i) ω * (V k ω * W k i ω) ∂μ := by
      apply integral_congr_ae
      refine .of_forall fun ω => ?_
      change V k ω * (∑ i, centered μ L (F i) ω * W k i ω) =
        ∑ i, centered μ L (F i) ω * (V k ω * W k i ω)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, ∫ ω, centered μ L (F i) ω * (V k ω * W k i ω) ∂μ := by
      apply integral_finsetSum
      intro i _
      exact integrable_bound (((centered_measurable hLX (hFm i)).mono hXm le_rfl).mul
        ((hm i).mono (hLX.trans hXm) le_rfl)) (.of_forall fun ω => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (centered_bound (hF i) ω)).trans (hh i ω))
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact integral_centered_mul (hLX.trans hXm) ((hFm i).mono hXm le_rfl)
        (hF i) (hm i) (.of_forall (hh i))

omit m [Fintype I] [MeasurableSpace B] [MeasurableSingletonClass B] in
private theorem select_sum (b : Ω → B) (f : B → Ω → ℝ) (ω : Ω) :
    f (b ω) ω = ∑ k, mark b k ω * f k ω := by
  classical
  symm
  rw [Finset.sum_eq_single (b ω)]
  · simp [mark]
  · intro k _ hk
    simp [mark,Ne.symm hk]
  · simp

include hW₀ hW₁ hLX hXm hFm hF hWm in
theorem cancellation (hb : Measurable b) (hVm : ∀ k, Measurable[L] (V k))
    (hV : ∀ k ω, |V k ω| ≤ 1) :
    |∫ ω, score μ L F W (b ω) ω ∂μ| ≤
      ∑ k, ∫ ω, |forecast μ X b k ω - V k ω| ∂μ := by
  have hMeas (k : B) := score_measurable (μ := μ) hLX hFm hWm k
  have hBound := score_bound (μ := μ) (L := L) hW₀ hW₁ hF
  have hs (k : B) : Integrable (fun ω => score μ L F W k ω) μ :=
    integrable_bound ((hMeas k).mono hXm le_rfl) (.of_forall (hBound k))
  have hmark (k : B) : Integrable (mark b k) μ :=
    integrable_bound (mark_measurable hb k)
      (.of_forall fun ω => (abs_of_nonneg (mark_unit b k ω).1).trans_le (mark_unit b k ω).2)
  have hprod (k : B) : Integrable (mark b k * score μ L F W k) μ :=
    (hmark k).mul_bdd (hs k).aestronglyMeasurable
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hBound k ω))
  have ht (k : B) : Integrable (fun ω => V k ω * score μ L F W k ω) μ :=
    (integrable_bound ((hVm k).mono (hLX.trans hXm) le_rfl) (.of_forall (hV k))).mul_bdd
      (hs k).aestronglyMeasurable
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hBound k ω))
  have hp (k : B) : Integrable (fun ω => forecast μ X b k ω * score μ L F W k ω) μ :=
    integrable_condExp.mul_bdd (hs k).aestronglyMeasurable
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hBound k ω))
  have he (k : B) :
      (∫ ω, mark b k ω * score μ L F W k ω ∂μ) =
        ∫ ω, (forecast μ X b k ω - V k ω) * score μ L F W k ω ∂μ := by
    rw [integral_mul_condExp hXm (hmark k) (hMeas k) (hprod k)]
    change (∫ ω, forecast μ X b k ω * score μ L F W k ω ∂μ) = _
    simp only [sub_mul,integral_sub (hp k) (ht k),
      score_cancel hW₀ hW₁ hLX hXm hFm hF hWm hVm hV k,sub_zero]
  simp_rw [select_sum b (score μ L F W)]
  rw [integral_finsetSum (f := fun k ω => mark b k ω * score μ L F W k ω) _ fun k _ => hprod k]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [he k]
  refine abs_integral_le_integral_abs.trans ?_
  have hdiff : Integrable (fun ω => forecast μ X b k ω - V k ω) μ :=
    integrable_condExp.sub (integrable_bound ((hVm k).mono (hLX.trans hXm) le_rfl)
      (.of_forall (hV k)))
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hdiff.abs
    (.of_forall fun ω => by
      change |(forecast μ X b k ω - V k ω) * score μ L F W k ω| ≤ _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hBound k ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end

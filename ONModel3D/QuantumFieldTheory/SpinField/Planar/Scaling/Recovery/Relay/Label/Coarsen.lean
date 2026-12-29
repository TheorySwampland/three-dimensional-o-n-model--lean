module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! Changing the conditioning field costs only the change of the
conditional law of the remote observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Finset Filter

variable {Ω I : Type*} {L L' : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → I} {F : I → Ω → ℝ}

theorem selected_centered (hL : L ≤ m) (hg : Measurable g) (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) :
    (∫ ω, centered (m := m) μ L (F (g ω)) ω ∂μ) =
      ∑ i, ∫ ω, F i ω * (mark g i ω - forecast (m := m) μ L g i ω) ∂μ := by
  have hC (i : I) := centered_ae (μ := μ) hL (hF i) (hFb i)
  have hFint (i : I) := integrable_bound (μ := μ) (hF i) (.of_forall fun ω =>
    (abs_of_nonneg (hFb i ω).1).trans_le (hFb i ω).2)
  have hM (i : I) := mark_measurable hg i
  have hMint (i : I) : Integrable (mark g i) μ :=
    integrable_bound (hM i) (.of_forall fun ω => (abs_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2)
  have hMa (i : I) : ∀ᵐ ω ∂μ, ‖mark g i ω‖ ≤ 1 := .of_forall fun ω =>
    (Real.norm_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2
  have hQ (i : I) : Measurable[L] (forecast (m := m) μ L g i) :=
    stronglyMeasurable_condExp.measurable
  have hQa (i : I) : ∀ᵐ ω ∂μ, ‖forecast (m := m) μ L g i ω‖ ≤ 1 := by
    filter_upwards [condExp_unit (μ := μ) hL (hM i) (mark_unit g i)] with ω hω
    exact (Real.norm_of_nonneg hω.1).trans_le hω.2
  have hEq (i : I) :
      (∫ ω, (μ[F i | L]) ω * mark g i ω ∂μ) =
        ∫ ω, F i ω * forecast (m := m) μ L g i ω ∂μ := by
    simp_rw [mul_comm ((μ[F i | L]) _)]
    have hCE : Measurable[L] (μ[F i | L]) := stronglyMeasurable_condExp.measurable
    have he := integral_mul_condExp (μ := μ) hL (hMint i) hCE
      (by
        rw [mul_comm]
        exact integrable_condExp.mul_bdd (hM i).aestronglyMeasurable (hMa i))
    have hp := integral_mul_condExp (μ := μ) hL (hFint i) (hQ i)
      ((hFint i).mul_bdd ((hQ i).mono hL le_rfl).aestronglyMeasurable (hQa i))
    exact he.trans (by simpa only [forecast,mul_comm] using hp.symm)
  have hs (ω : Ω) : centered (m := m) μ L (F (g ω)) ω =
      ∑ i, centered (m := m) μ L (F i) ω * mark g i ω := by
    classical
    symm
    rw [sum_eq_single (g ω)]
    · simp [mark]
    · intro i _ hi
      simp [mark,Ne.symm hi]
    · simp
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_bound (μ := μ) (centered_measurable hL (hF i))
      (.of_forall (centered_bound (m := m) (μ := μ) (L := L) (hFb i)))).mul_bdd
      (hM i).aestronglyMeasurable (hMa i))]
  apply sum_congr rfl
  intro i _
  have he : (fun ω => centered (m := m) μ L (F i) ω * mark g i ω) =ᵐ[μ]
      (fun ω => (F i ω - (μ[F i | L]) ω) * mark g i ω) :=
    (hC i).mul (EventuallyEq.rfl : mark g i =ᵐ[μ] mark g i)
  rw [integral_congr_ae he]
  simp only [sub_mul,mul_sub]
  rw [integral_sub (f := fun ω => F i ω * mark g i ω)
      (g := fun ω => (μ[F i | L]) ω * mark g i ω)
      ((hFint i).mul_bdd (hM i).aestronglyMeasurable (hMa i))
      (integrable_condExp.mul_bdd (hM i).aestronglyMeasurable (hMa i)),hEq,
    integral_sub (f := fun ω => F i ω * mark g i ω)
      (g := fun ω => F i ω * forecast (m := m) μ L g i ω)
      ((hFint i).mul_bdd (hM i).aestronglyMeasurable (hMa i))
      ((hFint i).mul_bdd ((hQ i).mono hL le_rfl).aestronglyMeasurable (hQa i))]

theorem conditioning_change (hL : L ≤ m) (hL' : L' ≤ m) (hg : Measurable g)
    (hF : ∀ i, Measurable (F i)) (hFb : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) :
    |(∫ ω, centered (m := m) μ L' (F (g ω)) ω ∂μ) -
      ∫ ω, centered (m := m) μ L (F (g ω)) ω ∂μ| ≤
      ∑ i, ∫ ω, |forecast (m := m) μ L g i ω - forecast (m := m) μ L' g i ω| ∂μ := by
  have hi (i : I) {H : Ω → ℝ} (h : Integrable H μ) :
      Integrable (fun ω => F i ω * H ω) μ := by
    simp_rw [mul_comm (F i _)]
    exact h.mul_bdd (hF i).aestronglyMeasurable (.of_forall fun ω =>
      (Real.norm_of_nonneg (hFb i ω).1).trans_le (hFb i ω).2)
  have hm (i : I) : Integrable (mark g i) μ :=
    integrable_bound (mark_measurable hg _) (.of_forall fun ω =>
      (abs_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2)
  have hc (S : MeasurableSpace Ω) (i : I) : Integrable (forecast (m := m) μ S g i) μ :=
    integrable_condExp
  rw [selected_centered hL' hg hF hFb,selected_centered hL hg hF hFb,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [← integral_sub
    (f := fun ω => F i ω * (mark g i ω - forecast (m := m) μ L' g i ω))
    (g := fun ω => F i ω * (mark g i ω - forecast (m := m) μ L g i ω))
    (hi i ((hm i).sub (hc L' i))) (hi i ((hm i).sub (hc L i)))]
  simp only [← mul_sub,sub_sub_sub_cancel_left]
  refine (abs_integral_le_integral_abs ..).trans ?_
  apply integral_mono (hi i ((hc L i).sub (hc L' i))).abs ((hc L i).sub (hc L' i)).abs
  intro ω
  change |F i ω * _| ≤ _
  rw [abs_mul,abs_of_nonneg (hFb i ω).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hFb i ω).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end

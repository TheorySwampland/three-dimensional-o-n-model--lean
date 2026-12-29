module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! Changing the underlying law by one bounded-test distance controls
the conditional probability vector with an alphabet-independent cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {Ω I : Type*} {L D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] {g : Ω → I} {p : I → Ω → ℝ}
    {d : ℝ}

theorem forecast_law_distance (hD : D ≤ m) (hLD : L ≤ D) (hg : Measurable[D] g)
    (hp : ∀ i, Measurable[L] (p i)) (h₀ : ∀ i ω, 0 ≤ p i ω) (h₁ : ∀ ω, ∑ i, p i ω = 1)
    (htrial : ∀ i (f : Ω → ℝ), Measurable[L] f → (∀ ω, |f ω| ≤ 1) →
      (∫ ω, f ω * mark g i ω ∂ν) = ∫ ω, f ω * p i ω ∂ν)
    (hlaw : ∀ f : Ω → ℝ, Measurable[D] f → (∀ ω, |f ω| ≤ 1) →
      |(∫ ω, f ω ∂μ) - ∫ ω, f ω ∂ν| ≤ d) [IsFiniteMeasure ν] :
    (∑ i, ∫ ω, |forecast (m := m) μ L g i ω - p i ω| ∂μ) ≤ 2*d := by
  have hL := hLD.trans hD
  have hgm := hg.mono hD le_rfl
  let s (i : I) (ω : Ω) : ℝ := if 0 ≤ forecast (m := m) μ L g i ω - p i ω then 1 else -1
  have hs (i : I) : Measurable[L] (s i) :=
    measurable_const.ite (measurableSet_le measurable_const
      (stronglyMeasurable_condExp.measurable.sub (hp i))) measurable_const
  have hs1 (i : I) (ω : Ω) : |s i ω| = 1 := by
    unfold s
    split_ifs <;> norm_num
  have hp1 (i : I) (ω : Ω) : |p i ω| ≤ 1 := by
    rw [abs_of_nonneg (h₀ i ω),← h₁ ω]
    exact single_le_sum (fun k _ => h₀ k ω) (mem_univ i)
  have hm1 (i : I) (ω : Ω) : |mark g i ω| ≤ 1 :=
    (abs_of_nonneg (mark_unit g i ω).1).trans_le (mark_unit g i ω).2
  have hm_sum (ω : Ω) : ∑ i, mark g i ω = 1 := by
    classical
    rw [sum_eq_single (g ω)]
    · simp [mark]
    · intro i _ hi
      simp [mark,Ne.symm hi]
    · simp
  let F (ω : Ω) := ∑ i, s i ω * mark g i ω
  let G (ω : Ω) := ∑ i, s i ω * p i ω
  have hF (i : I) : Measurable (fun ω => s i ω * mark g i ω) :=
    ((hs i).mono hL le_rfl).mul (mark_measurable hgm i)
  have hG (i : I) : Measurable (fun ω => s i ω * p i ω) :=
    ((hs i).mono hL le_rfl).mul ((hp i).mono hL le_rfl)
  have hFb (i : I) (ω : Ω) : |s i ω * mark g i ω| = mark g i ω := by
    rw [abs_mul,hs1,abs_of_nonneg (mark_unit g i ω).1,one_mul]
  have hGb (i : I) (ω : Ω) : |s i ω * p i ω| = p i ω := by
    rw [abs_mul,hs1,abs_of_nonneg (h₀ i ω),one_mul]
  have hFD (i : I) : Measurable[D] (fun ω => s i ω * mark g i ω) :=
    ((hs i).mono hLD le_rfl).mul (mark_measurable (m := D) hg i)
  have hGD (i : I) : Measurable[D] (fun ω => s i ω * p i ω) :=
    ((hs i).mono hLD le_rfl).mul ((hp i).mono hLD le_rfl)
  have hFd := hlaw F (Finset.measurable_fun_sum _ fun i _ => hFD i) fun ω =>
    (abs_sum_le_sum_abs ..).trans_eq (by simp only [hFb,hm_sum])
  have hGd := hlaw G (Finset.measurable_fun_sum _ fun i _ => hGD i) fun ω =>
    (abs_sum_le_sum_abs ..).trans_eq (by simp only [hGb,h₁])
  have hAux : (∫ ω, F ω ∂ν) = ∫ ω, G ω ∂ν := by
    unfold F G
    rw [integral_finsetSum _ (fun i _ => integrable_bound (hF i) (.of_forall fun ω =>
        (hFb i ω).trans_le (mark_unit g i ω).2)),
      integral_finsetSum _ (fun i _ => integrable_bound (hG i) (.of_forall fun ω =>
        (hGb i ω).trans_le ((abs_of_nonneg (h₀ i ω)).symm.trans_le (hp1 i ω))))]
    exact sum_congr rfl fun i _ => htrial i (s i) (hs i) (fun ω => (hs1 i ω).le)
  have hDiff : (∑ i, ∫ ω, |forecast (m := m) μ L g i ω - p i ω| ∂μ) =
      (∫ ω, F ω ∂μ) - ∫ ω, G ω ∂μ := by
    unfold F G
    have hf (i : I) : Integrable (fun ω => s i ω * mark g i ω) μ :=
      integrable_bound (hF i) (.of_forall fun ω => (hFb i ω).trans_le (mark_unit g i ω).2)
    have hg' (i : I) : Integrable (fun ω => s i ω * p i ω) μ :=
      integrable_bound (hG i) (.of_forall fun ω => (hGb i ω).trans_le ((abs_of_nonneg (h₀ i ω)).symm.trans_le (hp1 i ω)))
    rw [integral_finsetSum _ (fun i _ => hf i),integral_finsetSum _ (fun i _ => hg' i),← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hm : Integrable (mark g i) μ := integrable_bound (mark_measurable hgm i) (.of_forall (hm1 i))
    have he := integral_mul_condExp (μ := μ) hL hm (hs i)
      (by rw [mul_comm]; exact hf i)
    have he' : (∫ ω, s i ω * mark g i ω ∂μ) =
        ∫ ω, forecast (m := m) μ L g i ω * s i ω ∂μ := by
      simpa only [mul_comm (s i _),forecast] using he
    rw [he',← integral_sub
      (f := fun ω => forecast (m := m) μ L g i ω * s i ω)
      (g := fun ω => s i ω * p i ω)
      (integrable_condExp.mul_bdd ((hs i).mono hL le_rfl).aestronglyMeasurable
        (.of_forall fun ω => by rw [Real.norm_eq_abs,hs1])) (hg' i)]
    apply integral_congr_ae
    exact .of_forall fun ω => by
      change |forecast (m := m) μ L g i ω - p i ω| =
        forecast (m := m) μ L g i ω * s i ω - s i ω * p i ω
      have eq : forecast (m := m) μ L g i ω * s i ω - s i ω * p i ω =
          (forecast (m := m) μ L g i ω - p i ω) * s i ω := by rw [sub_mul,mul_comm (p i ω)]
      rw [eq]
      by_cases h : 0 ≤ forecast (m := m) μ L g i ω - p i ω
      · simp only [s,ite_eq_left h,abs_of_nonneg h,mul_one]
      · simp only [s,ite_eq_right h,abs_of_neg (lt_of_not_ge h),mul_neg,mul_one]
  rw [hDiff]
  linarith only [(abs_le.mp hFd).2,(abs_le.mp hGd).1,hAux]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end

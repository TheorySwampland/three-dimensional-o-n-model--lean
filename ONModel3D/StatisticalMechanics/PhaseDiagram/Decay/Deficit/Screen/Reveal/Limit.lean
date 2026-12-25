module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Budget

/-! Many readings with a constant gain reveal the signals: the posterior variance of a signal
which is read `M` times with the gain `g` is at most `1 / (g √M)` in the mean. The full
revealing in non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [MeasurableSpace Ω] {K k : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K} {g : ℝ} {x : V}

/-- A posterior variance is the mean square of the centred signal. -/
theorem cond_centre_sq (hq : Regular q μ) (k : ℕ) (x : V) (ξ : Record K) :
    P.cond q μ k (fun ξ ω => (q x ω - P.cond q μ k (fun _ => q x) ξ) ^ 2) ξ =
      P.cov q μ k (q x) (q x) ξ := by
  set m := P.cond q μ k (fun _ => q x) with hm
  have hi := hq.integrable_mul x (hq.integrable x)
  have h1 : (fun ξ ω => (q x ω - m ξ) ^ 2) = fun ξ ω =>
      (q x ω * q x ω + -2 * m ξ * q x ω) + m ξ ^ 2 := by
    funext ξ ω
    ring
  have hk : Known k m := P.known_cond
  rw [h1, P.cond_add (Φ := fun ξ ω => q x ω * q x ω + -2 * m ξ * q x ω) hq
      (fun ξ => hi.add ((hq.integrable x).const_mul _)) fun _ => integrable_const _,
    P.cond_add hq (fun _ => hi) (fun ξ => (hq.integrable x).const_mul _),
    P.cond_record hq (hk.comp (· ^ 2)), P.cond_mul (hk.comp (-2 * ·)), Protocol.cov, ← hm]
  ring

theorem cov_self_nonneg (hq : Regular q μ) (k : ℕ) (x : V) (ξ : Record K) :
    0 ≤ P.cov q μ k (q x) (q x) ξ := by
  rw [← cond_centre_sq hq]
  exact P.cond_nonneg hq fun _ _ => sq_nonneg _

open scoped Classical in
/-- The posterior variance after many readings. -/
theorem total_centre_le (hq : Regular q μ) (hP : ∀ i ξ, P.gain i ξ = g) {M : ℕ}
    (hM : M ≤ #{i : Fin K | P.site i = x}) :
    M * (g * P.total q μ fun ξ ω => (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) ^ 2 ≤ 1 := by
  let ξ₀ : Record K := fun _ => true
  have hx := hq.integrable x
  have hxx := hq.integrable_mul x hx
  set c := fun k => P.cond q μ 0 (fun ξ _ => P.cov q μ k (q x) (q x) ξ) ξ₀ with hc
  have h0 (k : ℕ) : 0 ≤ c k := P.cond_nonneg hq fun ξ _ => cov_self_nonneg hq k x ξ
  have h1 : (P.total q μ fun ξ ω => (q x ω - P.cond q μ K (fun _ => q x) ξ) ^ 2) = c K := by
    rw [P.total_eq hq _ ξ₀, ← P.cond_cond hq (Nat.zero_le K)]
    exact P.cond_congr fun ξ _ _ => cond_centre_sq hq K x ξ
  have h2 (i : Fin K) : c K ≤ c i.val := by
    simp only [hc]
    rw [← P.cond_cond hq (Nat.zero_le i.val) (Φ := fun ξ _ => P.cov q μ K (q x) (q x) ξ)]
    exact P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _) fun ξ _ =>
      P.cov_antitone hq hx hx hxx i.isLt.le le_rfl (fun _ _ => mul_self_nonneg _) ξ
  have h3 (i : Fin K) : c i.val ^ 2 ≤
      P.cond q μ 0 (fun ξ _ => P.cov q μ i.val (q x) (q x) ξ ^ 2) ξ₀ := by
    have h := P.cond_mul_sq_le (k := 0) (ξ := ξ₀) (Φ := fun _ _ => 1)
      (Ψ := fun ξ _ => P.cov q μ i.val (q x) (q x) ξ) hq (fun _ => integrable_const _)
      (fun _ => integrable_const _) fun _ => integrable_const _
    simpa only [one_mul, one_pow, P.cond_const hq] using h
  have h4 := P.budget hq hx hx hxx (Nat.zero_le K) le_rfl (fun _ _ => mul_self_nonneg _)
    (fun ξ => cov_self_nonneg hq K x ξ) ξ₀
  have h5 : P.cov q μ 0 (q x) (q x) ξ₀ ≤ 1 := by
    rw [P.cov_zero hq hx hx hxx]
    have h6 : ∫ ω, q x ω * q x ω ∂μ ≤ ∫ _, (1:ℝ) ∂μ := integral_mono hxx (integrable_const _)
      fun ω => by
        have := abs_le.mp (hq.bound x ω)
        simp only
        nlinarith
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h6
    linarith [mul_self_nonneg (∫ ω, q x ω ∂μ)]
  rw [h1]
  refine le_trans ?_ (h4.trans h5)
  rw [P.cond_sum hq _ fun _ _ _ => integrable_const _]
  have h7 (i : Fin K) (hi : i ∈ univ.filter fun i : Fin K => P.site i = x) : (g * c K) ^ 2 ≤
      P.cond q μ 0 (fun ξ _ => P.gain i ξ ^ 2 * (P.cov q μ i.val (q x) (q (P.site i)) ξ *
        P.cov q μ i.val (q x) (q (P.site i)) ξ)) ξ₀ := by
    simp only [hP, (mem_filter_univ _).mp hi, ← pow_two]
    rw [P.cond_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (h0 K) (h2 i) 2).trans (h3 i)) (sq_nonneg g)
  have h8 (i : Fin K) : 0 ≤ P.cond q μ 0 (fun ξ _ => P.gain i ξ ^ 2 *
      (P.cov q μ i.val (q x) (q (P.site i)) ξ * P.cov q μ i.val (q x) (q (P.site i)) ξ)) ξ₀ :=
    P.cond_nonneg hq fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  calc (M:ℝ) * (g * c K) ^ 2 ≤ #{i : Fin K | P.site i = x} * (g * c K) ^ 2 := by gcongr
    _ = ∑ i : Fin K with P.site i = x, (g * c K) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h7
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i _ => by simp) fun i _ _ => h8 i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end

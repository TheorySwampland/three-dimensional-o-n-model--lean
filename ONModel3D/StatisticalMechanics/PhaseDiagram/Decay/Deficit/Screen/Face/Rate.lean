module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Interface.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Budget
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Rule

/-! The rate of a clock which is slowed down by a weighted row sum of the current
covariances. The inequality of Jensen keeps a fixed part of the rate in the mean, since the
covariances decrease in the mean, discovery/tilt/thin.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face

open MeasureTheory Report

variable {V Ω : Type} [Fintype V] [MeasurableSpace Ω] {K : ℕ} {q : V → Ω → ℝ} {μ : Measure Ω}
  {c : V → V → ℝ} {D u : ℝ}

/-- The weighted row sum of the covariances in front of the step `k`, plus one. -/
def load (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (c : V → V → ℝ) (x : V) (k : ℕ)
    (ξ : Record K) : ℝ := 1 + ∑ y, c x y * P.cov q μ k (q x) (q y) ξ

variable [IsProbabilityMeasure μ]

/-- The mean of the load is at most its value without any report. -/
theorem mean_load (hq : Regular q μ) (hc : ∀ x y, 0 ≤ c x y) (P : Protocol V K)
    (hP : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (x : V) {k : ℕ} (hk : k ≤ K)
    (hD : 1 + ∑ y, c x y * link μ (q x) (q y) ≤ D) (ξ : Record K) :
    P.cond q μ 0 (fun ξ _ => load P q μ c x k ξ) ξ ≤ D := by
  refine le_trans ?_ hD
  unfold load
  rw [P.cond_add hq (fun _ => integrable_const _) (fun _ => integrable_const _),
    P.cond_const hq, P.cond_sum hq _ fun _ _ _ => integrable_const _]
  refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
  rw [P.cond_smul]
  refine mul_le_mul_of_nonneg_left ?_ (hc x y)
  have hi := hq.integrable_mul y (hq.integrable x)
  refine (P.cov_antitone hq (hq.integrable x) (hq.integrable y) hi (Nat.zero_le k) hk
    (fun i ξ => mul_nonneg (hP _ _ _ _) (hP _ _ _ _)) ξ).trans_eq ?_
  rw [P.cov_zero hq (hq.integrable x) (hq.integrable y) hi]
  rfl

/-- A protocol with prescribed sites which is slowed down by the weighted row sums. -/
theorem exists_rate (hq : Regular q μ) (hc : ∀ x y, 0 ≤ c x y)
    (hP : ∀ (P : Protocol V K) k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hu : 0 < u)
    (hu' : u ≤ 1/4) (hD₀ : 0 < D) (hD : ∀ x, 1 + ∑ y, c x y * link μ (q x) (q y) ≤ D)
    (site : Fin K → V) : ∃ P : Protocol V K, P.site = site ∧
      (∀ k ξ, P.gain k ξ ^ 2 ≤ u) ∧
        (∀ k ξ, P.gain k ξ ^ 2 *
          ∑ y, c (site k) y * P.cov q μ k (q (site k)) (q y) ξ ≤ u) ∧
          ∀ k, D⁻¹ * u ≤ P.mean q μ fun ξ => P.gain k ξ ^ 2 := by
  let rule (k : Fin K) (L : Ω → ℝ) : ℝ := min (1/2)
    (√(u / (1 + ∑ y, c (site k) y * spread μ L (q (site k)) (q y))))
  have hr (k : Fin K) (L : Ω → ℝ) : 0 ≤ rule k L ∧ rule k L ≤ 1/2 :=
    ⟨le_min (by norm_num) (Real.sqrt_nonneg _), min_le_left _ _⟩
  let P := ruled site rule q hr
  have hs (k : Fin K) (ξ : Record K) :
      0 ≤ ∑ y, c (site k) y * P.cov q μ k (q (site k)) (q y) ξ :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hc _ _) (hP P _ _ _ _)
  have hl (k : Fin K) (ξ : Record K) : 1 ≤ load P q μ c (site k) k ξ :=
    le_add_of_nonneg_right (hs k ξ)
  have hg (k : Fin K) (ξ : Record K) :
      P.gain k ξ ^ 2 = u / load P q μ c (site k) k ξ := by
    have h1 : P.gain k ξ = min (1/2) (√(u / load P q μ c (site k) k ξ)) := by
      refine (ruled_gain hr k ξ).trans ?_
      simp only [rule, load, cov_spread hq (hq.integrable _) (hq.integrable _)
        (hq.integrable_mul _ (hq.integrable _))]
      rfl
    have h2 : u / load P q μ c (site k) k ξ ≤ (1/2) ^ 2 :=
      ((div_le_self hu.le (hl k ξ)).trans hu').trans_eq (by norm_num)
    rw [h1, min_eq_right (Real.sqrt_le_iff.mpr ⟨by norm_num, h2⟩),
      Real.sq_sqrt (div_nonneg hu.le (zero_le_one.trans (hl k ξ)))]
  refine ⟨P, rfl, fun k ξ => ?_, fun k ξ => ?_, fun k => ?_⟩
  · rw [hg]
    exact div_le_self hu.le (hl k ξ)
  · have h1 := zero_lt_one.trans_le (hl k ξ)
    rw [hg, div_mul_eq_mul_div, div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hu.le
  · rw [Protocol.mean, P.total_eq hq _ fun _ => true]
    have h1 := mean_load hq hc P (hP P) (site k) k.isLt.le (hD _) fun _ => true
    have h2 : P.cond q μ 0 (fun ξ _ => 2 * D⁻¹ * u - D⁻¹ ^ 2 * u *
        load P q μ c (site k) k ξ) (fun _ => true) ≤
          P.cond q μ 0 (fun ξ _ => P.gain k ξ ^ 2) fun _ => true := by
      refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _)
        fun ξ _ => ?_
      have h3 := zero_lt_one.trans_le (hl k ξ)
      rw [hg, le_div_iff₀ h3]
      nlinarith [mul_nonneg hu.le (sq_nonneg (D⁻¹ * load P q μ c (site k) k ξ - 1))]
    rw [P.cond_sub hq (fun _ => integrable_const _) (fun _ => integrable_const _),
      P.cond_const hq, P.cond_smul] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D⁻¹ ^ 2 * u)
    have h5 : D⁻¹ ^ 2 * u * D = D⁻¹ * u := by field_simp
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face
end

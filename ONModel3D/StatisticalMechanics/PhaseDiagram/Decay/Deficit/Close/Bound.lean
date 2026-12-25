module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Mean

/-! The closing step for one stopped protocol, non-gaussianity/positive/active.md, the last
section: stable kept responses of both blocks give a lower bound for the covariance of the
blocks. The errors are used at first order, so that no clock estimate is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} [Fintype V] {K m : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Fin 2 → Ω → ℝ} {G : Record K → Ω → ℝ}
  {α : Fin K → Record K → ℝ} {step : V × Fin m ≃ Fin K} {Y τ c δ M ε A β r : ℝ}

/-- Two nonnegative numbers which are close to large values have a large product. -/
theorem product_ge {c₁ c₂ l₁ l₂ β t : ℝ} (hβ : 0 ≤ β) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (hl₁ : β ≤ l₁)
    (hl₂ : β ≤ l₂) (ht : 1/2 ≤ t) :
    β^2/16 - β/4 * (|c₁ - t*l₁| + |c₂ - t*l₂|) ≤ c₁ * c₂ := by
  have a₁ := neg_abs_le (c₁ - t*l₁)
  have a₂ := neg_abs_le (c₂ - t*l₂)
  have b₁ := abs_nonneg (c₁ - t*l₁)
  have b₂ := abs_nonneg (c₂ - t*l₂)
  have m₁ : β/2 ≤ t*l₁ := by nlinarith
  have m₂ : β/2 ≤ t*l₂ := by nlinarith
  by_cases h : |c₁ - t*l₁| + |c₂ - t*l₂| ≤ β/4
  · have k₁ : β/4 ≤ c₁ := by linarith
    have k₂ : β/4 ≤ c₂ := by linarith
    have := mul_le_mul k₁ k₂ (by linarith) h₁
    nlinarith [mul_nonneg hβ (add_nonneg b₁ b₂)]
  · push Not at h
    nlinarith [mul_nonneg h₁ h₂,mul_le_mul_of_nonneg_left h.le hβ]

namespace Stable

variable (hs : Stable P q μ T G α m step Y τ c δ M ε)
include hs

omit [IsProbabilityMeasure μ] in
theorem tame (ξ : Record K) : Tame (G ξ) := by
  refine ⟨hs.measurable ξ,1,fun ω => ?_⟩
  rcases hs.indicator ξ ω with h | h <;> simp [h]

omit [IsProbabilityMeasure μ] in
theorem alive_mem (k : Fin K) (ξ : Record K) : 0 ≤ α k ξ ∧ α k ξ ≤ 1 := by
  rcases hs.alive k ξ with h | h <;> simp [h]

theorem start_ge (hq : Signal q) (hδ : δ ≤ 1/2) (ξ : Record K) :
    1/2 ≤ P.cond q μ 0 G ξ := by
  have h1 : (P.total q μ fun ξ ω => 1 - G ξ ω) + P.total q μ G = 1 := by
    rw [← P.total_add_total (hq.regular μ) (fun ξ => (tame_const 1).sub (hs.tame ξ)) hs.tame]
    simp only [sub_add_cancel]
    rw [(posterior_holds P q μ hq _ (tame_const 1)).1]
    simp
  rw [P.cond_zero (hq.regular μ)]
  linarith [hs.lost]

theorem cond_le_one (hq : Signal q) (k : ℕ) (ξ : Record K) : P.cond q μ k G ξ ≤ 1 := by
  refine P.cond_le (hq.regular μ) (fun ξ => (hs.tame ξ).integrable) fun ξ ω => ?_
  rcases hs.indicator ξ ω with h | h <;> simp [h]

/-- The part of the error which comes from the lost event. -/
def waste (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (T : Ω → ℝ) (G : Record K → Ω → ℝ)
    (M : ℝ) (k : ℕ) (x : V) (ξ : Record K) : ℝ :=
  |P.response q μ k (fun ξ ω => T ω * (1 - G ξ ω)) x ξ| +
    M * |P.response q μ k (fun ξ ω => 1 - G ξ ω) x ξ|

omit [Fintype V] [IsProbabilityMeasure μ] hs in
theorem waste_nonneg (hM : 0 ≤ M) (F : Ω → ℝ) (k : ℕ) (x : V) (ξ : Record K) :
    0 ≤ waste P q μ F G M k x ξ :=
  add_nonneg (abs_nonneg _) (mul_nonneg hM (abs_nonneg _))

theorem waste_sum (hq : Signal q)
    (hqq : ∀ k x y ξ, 0 ≤ P.cov q μ k (q x) (q y) ξ) (hT : ∀ a, Tame (T a)) (hM : 0 ≤ M)
    (hA : ∀ a, Real.sqrt (P.total q μ fun ξ ω => (T a ω * (1 - G ξ ω)) ^ 2) +
      M * Real.sqrt (P.total q μ fun ξ ω => (1 - G ξ ω) ^ 2) ≤ A)
    (hr : Real.sqrt (∑ x, ∑ y, link μ (q x) (q y)) ≤ r) (hA₀ : 0 ≤ A) (a : Fin 2) (κ : V → ℕ)
    (hκ : ∀ x, κ x ≤ K) : ∑ x, P.mean q μ (waste P q μ (T a) G M (κ x) x) ≤ A * r := by
  have h1 := mass_holds P q μ hq hqq (fun ξ ω => T a ω * (1 - G ξ ω))
    (fun ξ => (hT a).mul ((tame_const 1).sub (hs.tame ξ))) κ hκ
  have h2 := mass_holds P q μ hq hqq (fun ξ ω => 1 - G ξ ω)
    (fun ξ => (tame_const 1).sub (hs.tame ξ)) κ hκ
  have h3 : ∑ x, P.mean q μ (waste P q μ (T a) G M (κ x) x) =
      ∑ x, P.mean q μ (fun ξ => |P.response q μ (κ x) (fun ξ ω => T a ω * (1 - G ξ ω)) x ξ|) +
        M * ∑ x, P.mean q μ (fun ξ => |P.response q μ (κ x) (fun ξ ω => 1 - G ξ ω) x ξ|) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← P.mean_const_mul,← P.mean_add_mean]
    rfl
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h2 hM
  have h5 := (mul_le_mul_of_nonneg_right (hA a) (Real.sqrt_nonneg
    (∑ x, ∑ y, link μ (q x) (q y)))).trans (mul_le_mul_of_nonneg_left hr hA₀)
  refine (add_le_add h1 h4).trans (le_trans (le_of_eq ?_) h5)
  ring

/-- The error of one active step. -/
theorem error_le (hq : Signal q) (hT : ∀ a, Tame (T a)) (hδ : δ ≤ 1/2)
    (a : Fin 2) (k : Fin K) (ξ : Record K) (hk : α k ξ = 1) :
    |P.cov q μ k (T a) (q (P.site k)) ξ - P.cond q μ k G ξ / P.cond q μ 0 G ξ *
        link μ (T a) (q (P.site k))| ≤
      waste P q μ (T a) G M k (P.site k) ξ +
        |P.keptCov q μ G k (T a) (q (P.site k)) ξ - P.keptCov q μ G 0 (T a) (q (P.site k)) ξ| +
        2 * waste P q μ (T a) G M 0 (P.site k) ξ := by
  have h0 := hs.start_ge hq hδ ξ
  have hk' := hs.half k ξ hk
  have h1 := hs.cond_le_one hq k.val ξ
  set π := P.cond q μ k G ξ
  set π₀ := P.cond q μ 0 G ξ
  have g₀ : 0 < π₀ := by linarith
  have w1 : |P.cov q μ k (T a) (q (P.site k)) ξ - π * P.keptCov q μ G k (T a) (q (P.site k)) ξ| ≤
      waste P q μ (T a) G M k (P.site k) ξ :=
    P.kept_compare (hq.regular μ) hq.tame (hT a) hs.tame hs.indicator
    (hs.bound a) (P.site k) (k := k) (ξ := ξ) (by linarith)
  have w2 : |P.cov q μ 0 (T a) (q (P.site k)) ξ - π₀ * P.keptCov q μ G 0 (T a) (q (P.site k)) ξ| ≤
      waste P q μ (T a) G M 0 (P.site k) ξ :=
    P.kept_compare (hq.regular μ) hq.tame (hT a) hs.tame hs.indicator
    (hs.bound a) (P.site k) (k := 0) (ξ := ξ) g₀
  have e : P.cov q μ 0 (T a) (q (P.site k)) ξ = link μ (T a) (q (P.site k)) := by
    simp only [Protocol.cov,P.cond_zero (hq.regular μ),link]
    rw [(posterior_holds P q μ hq _ ((hT a).mul (hq.tame _))).1,(posterior_holds P q μ hq _ (hT a)).1,
      (posterior_holds P q μ hq _ (hq.tame _)).1]
  rw [e] at w2
  set u := P.cov q μ k (T a) (q (P.site k)) ξ
  set v := P.keptCov q μ G k (T a) (q (P.site k)) ξ
  set v₀ := P.keptCov q μ G 0 (T a) (q (P.site k)) ξ
  set l := link μ (T a) (q (P.site k))
  have hd : 0 ≤ π/π₀ := by positivity
  have hd' : π/π₀ ≤ 2 := by
    rw [div_le_iff₀ g₀]
    linarith
  have he : u - π/π₀*l = (u - π*v) + π*(v-v₀) + π/π₀*(π₀*v₀-l) := by
    field_simp
    ring
  rw [he]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add w1 ?_) ?_)
  · rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ π)]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  · rw [abs_mul,abs_of_nonneg hd]
    refine mul_le_mul hd' ?_ (abs_nonneg _) (by norm_num)
    rwa [abs_sub_comm]

end Stable

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end

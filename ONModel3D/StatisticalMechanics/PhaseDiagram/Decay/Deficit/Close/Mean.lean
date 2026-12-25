module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Result

/-! Means over the records of a protocol, conditional means and the kept event,
as used in the closing step of non-gaussianity/positive/active.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {Φ Ψ : Record K → Ω → ℝ} {X Y : Record K → ℝ}
  {G : Record K → Ω → ℝ}

theorem Signal.tame (h : Signal q) (x : V) : Tame (q x) := ⟨h.measurable x,1,h.bounded x⟩

theorem Tame.sub {F H : Ω → ℝ} (hF : Tame F) (hH : Tame H) : Tame fun ω => F ω - H ω := by
  obtain ⟨hm,B,hB⟩ := hF
  obtain ⟨hm',B',hB'⟩ := hH
  exact ⟨hm.sub hm',B + B',fun ω => (abs_sub _ _).trans (add_le_add (hB ω) (hB' ω))⟩

theorem tame_const (c : ℝ) : Tame fun _ : Ω => c := ⟨measurable_const,|c|,fun _ => le_rfl⟩

/-- The probability of a record. -/
def Protocol.probability (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (ξ : Record K) : ℝ :=
  P.mass q μ K ξ / 2 ^ K

theorem Protocol.mean_weight : P.mean q μ X = ∑ ξ, X ξ * P.probability q μ ξ := by
  simp only [Protocol.mean, Protocol.total, Protocol.probability, Protocol.mass, integral_const_mul,
    Finset.sum_div, mul_div_assoc]

theorem Protocol.probability_nonneg (hq : Regular q μ) (ξ : Record K) : 0 ≤ P.probability q μ ξ :=
  div_nonneg (integral_nonneg fun ω => (P.like_pos hq K ξ ω).le) (by positivity)

theorem Protocol.mean_le_mean (hq : Regular q μ) (h : ∀ ξ, X ξ ≤ Y ξ) :
    P.mean q μ X ≤ P.mean q μ Y := by
  rw [Protocol.mean_weight,Protocol.mean_weight]
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (h ξ) (P.probability_nonneg hq ξ)

theorem Protocol.mean_add_mean : P.mean q μ (fun ξ => X ξ + Y ξ) = P.mean q μ X + P.mean q μ Y := by
  simp only [Protocol.mean_weight,add_mul,Finset.sum_add_distrib]

theorem Protocol.mean_const_mul (c : ℝ) : P.mean q μ (fun ξ => c * X ξ) = c * P.mean q μ X := by
  simp only [Protocol.mean_weight,mul_assoc,Finset.mul_sum]

theorem Protocol.mean_finset_sum {ι : Type} (s : Finset ι) (Z : ι → Record K → ℝ) :
    P.mean q μ (fun ξ => ∑ i ∈ s, Z i ξ) = ∑ i ∈ s, P.mean q μ (Z i) := by
  simp only [Protocol.mean_weight,Finset.sum_mul]
  exact Finset.sum_comm

section Conditional

variable [IsProbabilityMeasure μ]

theorem Protocol.total_le_total (hq : Regular q μ) (hΦ : ∀ ξ, Tame (Φ ξ)) (hΨ : ∀ ξ, Tame (Ψ ξ))
    (h : ∀ ξ ω, Φ ξ ω ≤ Ψ ξ ω) : P.total q μ Φ ≤ P.total q μ Ψ := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ξ _ => ?_) (by positivity)
  exact integral_mono (P.integrable_mul hq K ξ (hΦ ξ).integrable)
    (P.integrable_mul hq K ξ (hΨ ξ).integrable) fun ω =>
      mul_le_mul_of_nonneg_right (h ξ ω) (P.like_pos hq K ξ ω).le

theorem Protocol.total_add_total (hq : Regular q μ) (hΦ : ∀ ξ, Tame (Φ ξ)) (hΨ : ∀ ξ, Tame (Ψ ξ)) :
    P.total q μ (fun ξ ω => Φ ξ ω + Ψ ξ ω) = P.total q μ Φ + P.total q μ Ψ := by
  simp only [Protocol.total,add_mul,← add_div]
  rw [← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun ξ _ => integral_add (P.integrable_mul hq K ξ (hΦ ξ).integrable)
    (P.integrable_mul hq K ξ (hΨ ξ).integrable)

omit [IsProbabilityMeasure μ] in
theorem Protocol.total_const_mul (c : ℝ) :
    P.total q μ (fun ξ ω => c * Φ ξ ω) = c * P.total q μ Φ := by
  simp only [Protocol.total,mul_assoc,integral_const_mul,← Finset.mul_sum,mul_div_assoc]

theorem Protocol.cond_zero (hq : Regular q μ) : P.cond q μ 0 Φ ξ = P.total q μ Φ :=
  (P.total_eq hq Φ ξ).symm

/-- The difference of the response and of the kept response is paid by the lost event. -/
theorem Protocol.kept_compare (hq : Regular q μ) (hq' : ∀ x, Tame (q x)) {T : Ω → ℝ} (hT : Tame T)
    (hG : ∀ ξ, Tame (G ξ)) (h0 : ∀ ξ ω, G ξ ω = 0 ∨ G ξ ω = 1) {M : ℝ}
    (hM : ∀ ξ ω, G ξ ω = 1 → |T ω| ≤ M) (x : V) (hpos : 0 < P.cond q μ k G ξ) :
    |P.cov q μ k T (q x) ξ - P.cond q μ k G ξ * P.keptCov q μ G k T (q x) ξ| ≤
      |P.response q μ k (fun ξ ω => T ω * (1 - G ξ ω)) x ξ| +
        M * |P.response q μ k (fun ξ ω => 1 - G ξ ω) x ξ| := by
  have t1 (ξ : Record K) : Tame fun ω => G ξ ω * T ω := (hG ξ).mul hT
  have t2 (ξ : Record K) : Tame fun ω => G ξ ω * q x ω := (hG ξ).mul (hq' x)
  have t3 (ξ : Record K) : Tame fun ω => G ξ ω * (T ω * q x ω) := (hG ξ).mul (hT.mul (hq' x))
  have e1 : P.cond q μ k (fun ξ ω => T ω * (1 - G ξ ω)) ξ =
      P.cond q μ k (fun _ => T) ξ - P.cond q μ k (fun ξ ω => G ξ ω * T ω) ξ := by
    rw [← P.cond_sub hq (fun _ => hT.integrable) fun ξ => (t1 ξ).integrable]
    exact congrArg (P.cond q μ k · ξ) (funext fun ξ => funext fun ω => by ring)
  have e2 : P.cond q μ k (fun ξ ω => T ω * (1 - G ξ ω) * q x ω) ξ =
      P.cond q μ k (fun _ ω => T ω * q x ω) ξ -
        P.cond q μ k (fun ξ ω => G ξ ω * (T ω * q x ω)) ξ := by
    rw [← P.cond_sub hq (fun _ => (hT.mul (hq' x)).integrable) fun ξ => (t3 ξ).integrable]
    exact congrArg (P.cond q μ k · ξ) (funext fun ξ => funext fun ω => by ring)
  have e3 : P.cond q μ k (fun ξ ω => 1 - G ξ ω) ξ = 1 - P.cond q μ k G ξ := by
    rw [P.cond_sub hq (fun _ => integrable_const 1) fun ξ => (hG ξ).integrable,P.cond_const hq]
  have e4 : P.cond q μ k (fun ξ ω => (1 - G ξ ω) * q x ω) ξ =
      P.cond q μ k (fun _ => q x) ξ - P.cond q μ k (fun ξ ω => G ξ ω * q x ω) ξ := by
    rw [← P.cond_sub hq (fun _ => (hq' x).integrable) fun ξ => (t2 ξ).integrable]
    exact congrArg (P.cond q μ k · ξ) (funext fun ξ => funext fun ω => by ring)
  have hb : |P.cond q μ k (fun ξ ω => G ξ ω * T ω) ξ| ≤ M * P.cond q μ k G ξ := by
    have hp (ξ : Record K) (ω : Ω) : |G ξ ω * T ω| ≤ M * G ξ ω := by
      rcases h0 ξ ω with h | h
      · simp [h]
      · rw [h,one_mul,mul_one]
        exact hM ξ ω h
    have t4 (ξ : Record K) : Tame fun ω => M * G ξ ω := (tame_const M).mul (hG ξ)
    have t5 (ξ : Record K) : Tame fun ω => -1 * (M * G ξ ω) := (tame_const (-1)).mul (t4 ξ)
    refine abs_le.mpr ⟨?_,?_⟩
    · have h := P.cond_mono hq (k := k) (ξ := ξ) (fun ξ => (t5 ξ).integrable)
        (fun ξ => (t1 ξ).integrable) fun ξ ω => by
        linarith [(abs_le.mp (hp ξ ω)).1]
      rw [P.cond_smul,P.cond_smul] at h
      linarith
    · have h := P.cond_mono hq (k := k) (ξ := ξ) (fun ξ => (t1 ξ).integrable)
        (fun ξ => (t4 ξ).integrable) fun ξ ω => (abs_le.mp (hp ξ ω)).2
      rwa [P.cond_smul] at h
  have hk : |P.cond q μ k (fun ξ ω => G ξ ω * T ω) ξ / P.cond q μ k G ξ| ≤ M := by
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr hb
  have he : P.cov q μ k T (q x) ξ - P.cond q μ k G ξ * P.keptCov q μ G k T (q x) ξ =
      P.response q μ k (fun ξ ω => T ω * (1 - G ξ ω)) x ξ -
        P.cond q μ k (fun ξ ω => G ξ ω * T ω) ξ / P.cond q μ k G ξ *
          P.response q μ k (fun ξ ω => 1 - G ξ ω) x ξ := by
    rw [Protocol.response,Protocol.response,e1,e2,e3,e4,Protocol.cov,Protocol.keptCov,
      Protocol.kept,Protocol.kept,Protocol.kept]
    field_simp
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

end Conditional

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end

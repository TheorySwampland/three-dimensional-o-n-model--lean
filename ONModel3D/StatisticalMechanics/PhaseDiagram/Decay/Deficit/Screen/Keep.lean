module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Ahead
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Drift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Result

/-! The kept process: a decreasing indicator which compares with the conditional
probability of every test of a finite family, non-gaussianity/positive/companion.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} [MeasurableSpace Ω] {K k l : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {ω : Ω} {ζ : I → Record K → Ω → ℝ} {g₀ : Ω → ℝ}

open scoped Classical in
/-- The indicator that `g₀` holds and that no test had a conditional probability of at most one
half up to the time `k`. -/
def gate (P : Protocol V K) (q : V → Ω → ℝ) (ζ : I → Record K → Ω → ℝ) (g₀ : Ω → ℝ) (k : ℕ)
    (ξ : Record K) (ω : Ω) : ℝ :=
  if g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ ω then 1 else 0

theorem like_measurable (hq : Signal q) (k : ℕ) (ξ : Record K) : Measurable (P.like q k ξ) := by
  unfold Protocol.like
  exact Finset.measurable_fun_prod _ fun l _ => ((hq.measurable _).const_mul _).const_add _

theorem measurable_ahead (hq : Signal q) {Φ : Record K → Ω → ℝ} (h : ∀ ξ, Measurable (Φ ξ)) (k : ℕ)
    (ξ : Record K) : Measurable (P.ahead q k Φ ξ) := by
  unfold Protocol.ahead
  exact (Finset.measurable_fun_sum _ fun ξ' _ => (h ξ').mul (like_measurable hq K ξ')).div
    (Finset.measurable_fun_sum _ fun ξ' _ => like_measurable hq K ξ')

omit [MeasurableSpace Ω] in
theorem gate_eq (k : ℕ) (ξ : Record K) (ω : Ω) :
    gate P q ζ g₀ k ξ ω = 0 ∨ gate P q ζ g₀ k ξ ω = 1 := by
  unfold gate
  split_ifs <;> simp

omit [MeasurableSpace Ω] in
theorem known_gate (ω : Ω) : Known k fun ξ => gate P q ζ g₀ k ξ ω := fun ξ ξ' h => by
  have h1 : ∀ b, ∀ r ≤ k, P.ahead q r (ζ b) ξ ω = P.ahead q r (ζ b) ξ' ω := fun b r hr =>
    known_ahead P q (ζ b) ω ξ ξ' (h.mono hr)
  have h2 : (g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ ω) =
      (g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ' ω) :=
    propext (and_congr_right fun _ => forall_congr' fun b => forall₂_congr fun r hr => by
      rw [h1 b r hr])
  simp only [gate]
  by_cases h3 : g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ ω
  · rw [ite_eq_left h3, ite_eq_left (h2.mp h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.mpr h4)]

omit [MeasurableSpace Ω] in
theorem gate_antitone (h : k ≤ l) : gate P q ζ g₀ l ξ ω ≤ gate P q ζ g₀ k ξ ω := by
  unfold gate
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, fun b r hr => h1.2 b r (hr.trans h)⟩ h2
  · exact zero_le_one
  · exact le_rfl

theorem gate_measurable [Finite I] (hq : Signal q) (h₀ : Measurable g₀)
    (hζ : ∀ b ξ, Measurable (ζ b ξ)) (k : ℕ) (ξ : Record K) :
    Measurable (gate P q ζ g₀ k ξ) := by
  classical
  have h1 : MeasurableSet {ω | g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ ω} := by
    have h2 : {ω | g₀ ω = 1 ∧ ∀ b, ∀ r ≤ k, 1/2 < P.ahead q r (ζ b) ξ ω} = {ω | g₀ ω = 1} ∩
        ⋂ b, ⋂ r, ⋂ (_ : r ≤ k), {ω | 1/2 < P.ahead q r (ζ b) ξ ω} := by
      ext ω
      simp
    rw [h2]
    exact (measurableSet_eq_fun h₀ measurable_const).inter (MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        measurableSet_lt measurable_const (measurable_ahead hq (hζ b) r ξ))
  unfold gate
  exact Measurable.ite h1 measurable_const measurable_const

theorem gate_le (hq : Regular q μ) (hζ : ∀ b ξ ω, 0 ≤ ζ b ξ ω) (b : I) :
    gate P q ζ g₀ k ξ ω ≤ 2 * P.ahead q k (ζ b) ξ ω := by
  unfold gate
  split_ifs with h
  · linarith [h.2 b k le_rfl]
  · exact mul_nonneg zero_le_two (ahead_nonneg hq fun ξ => hζ b ξ ω)

theorem gate_le_test (hq : Regular q μ) (hζ : ∀ b ξ ω, ζ b ξ ω = 0 ∨ ζ b ξ ω = 1) (b : I) :
    gate P q ζ g₀ K ξ ω ≤ ζ b ξ ω := by
  unfold gate
  split_ifs with h
  · have h1 := h.2 b K le_rfl
    rw [ahead_known hq (known_top _)] at h1
    rcases hζ b ξ ω with h2 | h2 <;> rw [h2] at h1 ⊢
    norm_num at h1
  · rcases hζ b ξ ω with h2 | h2 <;> simp [h2]

omit [MeasurableSpace Ω] in
theorem gate_le_start (h₀ : ∀ ω, g₀ ω = 0 ∨ g₀ ω = 1) : gate P q ζ g₀ k ξ ω ≤ g₀ ω := by
  unfold gate
  split_ifs with h
  · exact h.1.ge
  · rcases h₀ ω with h2 | h2 <;> simp [h2]

/-- The mass which is lost for a fixed configuration. -/
theorem gate_lost [Fintype I] (hq : Regular q μ) (h₀ : ∀ ω, g₀ ω = 0 ∨ g₀ ω = 1)
    (hζ : ∀ b ξ ω, ζ b ξ ω = 0 ∨ ζ b ξ ω = 1) (ω : Ω) :
    ∑ ξ, (1 - gate P q ζ g₀ K ξ ω) * P.like q K ξ ω ≤ (1 - g₀ ω) * 2 ^ K +
      ∑ b, 2 * ∑ ξ, (1 - ζ b ξ ω) * P.like q K ξ ω := by
  classical
  have h1 (b : I) (ξ : Record K) : 0 ≤ 1 - ζ b ξ ω := by
    rcases hζ b ξ ω with h | h <;> simp [h]
  have h2 (b : I) : (1/2) * ∑ ξ with ∃ r ≤ K, 1/2 ≤ 1 - P.ahead q r (ζ b) ξ ω, P.like q K ξ ω ≤
      ∑ ξ, P.like q K ξ ω * (1 - ζ b ξ ω) := by
    refine weak_maximal (X := fun ξ => 1 - ζ b ξ ω)
      (M := fun r ξ => 1 - P.ahead q r (ζ b) ξ ω) (fun ξ => (P.like_pos hq K ξ ω).le) (h1 b)
      (fun k => (known_ahead P q (ζ b) ω).comp fun t => 1 - t) fun k _ ξ => ?_
    have h3 := ahead_mul_sum (P := P) hq k (ζ b) ξ ω
    simp only [mul_comm (P.like q K _ ω), sub_mul, Finset.sum_sub_distrib]
    rw [h3]
  have h4 : ∀ ξ, (1 - gate P q ζ g₀ K ξ ω) * P.like q K ξ ω ≤ (1 - g₀ ω) * P.like q K ξ ω +
      ∑ b, if ∃ r ≤ K, 1/2 ≤ 1 - P.ahead q r (ζ b) ξ ω then P.like q K ξ ω else 0 := fun ξ => by
    have hp := (P.like_pos hq K ξ ω).le
    have hs : ∀ b ∈ univ, 0 ≤ if ∃ r ≤ K, 1/2 ≤ 1 - P.ahead q r (ζ b) ξ ω then
        P.like q K ξ ω else 0 := fun b _ => by
      split_ifs
      · exact hp
      · exact le_rfl
    have hg : 0 ≤ (1 - g₀ ω) * P.like q K ξ ω :=
      mul_nonneg (by rcases h₀ ω with h | h <;> simp [h]) hp
    by_cases h : g₀ ω = 1 ∧ ∀ b, ∀ r ≤ K, 1/2 < P.ahead q r (ζ b) ξ ω
    · rw [gate, ite_eq_left h, sub_self, zero_mul]
      exact add_nonneg hg (Finset.sum_nonneg hs)
    · rw [gate, ite_eq_right h, sub_zero, one_mul]
      rcases h₀ ω with h5 | h5
      · rw [h5, sub_zero, one_mul]
        exact le_add_of_nonneg_right (Finset.sum_nonneg hs)
      · have h6 : ∃ b, ∃ r ≤ K, P.ahead q r (ζ b) ξ ω ≤ 1/2 := by
          by_contra h7
          push Not at h7
          exact h ⟨h5, h7⟩
        obtain ⟨b, r, hr, h7⟩ := h6
        refine le_trans ?_ (le_add_of_nonneg_left hg)
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hs (mem_univ b))
        exact (ite_eq_left ⟨r, hr, by linarith⟩).symm
  refine (Finset.sum_le_sum fun ξ _ => h4 ξ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_like_top, Finset.sum_comm]
  refine add_le_add_right (Finset.sum_le_sum fun b _ => ?_) _
  have h8 := h2 b
  rw [Finset.sum_filter] at h8
  simp only [mul_comm (P.like q K _ ω)] at h8
  linarith

theorem keep_holds : Report.Keep := fun {V Ω} _ {K} P q μ _ hq I _ ζ g₀ h₀ h₁ hζ hζ' => by
  have hq' := hq.regular μ
  have hζ0 (b : I) (ξ : Record K) (ω : Ω) : 0 ≤ ζ b ξ ω ∧ ζ b ξ ω ≤ 1 := by
    rcases hζ' b ξ ω with h | h <;> simp [h]
  refine ⟨gate P q ζ g₀, fun k ω => known_gate ω, gate_measurable hq h₀ hζ, gate_eq,
    fun k l ξ ω h => gate_antitone h, fun b k ξ ω => gate_le hq' (fun b ξ ω => (hζ0 b ξ ω).1) b,
    fun b ξ ω => gate_le_test hq' hζ' b, fun k ξ ω => gate_le_start h₁, ?_⟩
  have hb {F : Ω → ℝ} (hF : Measurable F) (h : ∀ ω, F ω = 0 ∨ F ω = 1) :
      Integrable (fun ω => 1 - F ω) μ :=
    Tame.integrable ⟨hF.const_sub 1, 1, fun ω => by rcases h ω with h | h <;> simp [h]⟩
  have h2 (F : Record K → Ω → ℝ) (hF : ∀ ξ, Integrable (F ξ) μ) :
      P.total q μ F * 2 ^ K = ∫ ω, ∑ ξ, F ξ ω * P.like q K ξ ω ∂μ := by
    rw [Protocol.total, div_mul_cancel₀ _ (by positivity),
      integral_finsetSum _ fun ξ _ => P.integrable_mul hq' K ξ (hF ξ)]
  have hi (F : Record K → Ω → ℝ) (hF : ∀ ξ, Integrable (F ξ) μ) :
      Integrable (fun ω => ∑ ξ, F ξ ω * P.like q K ξ ω) μ :=
    integrable_finsetSum _ fun ξ _ => P.integrable_mul hq' K ξ (hF ξ)
  have hG (ξ : Record K) := hb (gate_measurable (P := P) hq h₀ hζ K ξ) (gate_eq K ξ)
  have hZ (b : I) (ξ : Record K) := hb (hζ b ξ) (hζ' b ξ)
  have h3 := integral_mono (hi _ hG) (((hb h₀ h₁).mul_const (2 ^ K)).add
    (integrable_finsetSum univ fun b _ => (hi _ (hZ b)).const_mul 2))
      (gate_lost (P := P) hq' h₁ hζ')
  rw [← h2 _ hG] at h3
  have h4 : ∫ ω, ((1 - g₀ ω) * 2 ^ K + ∑ b, 2 * ∑ ξ, (1 - ζ b ξ ω) * P.like q K ξ ω) ∂μ =
      (∫ ω, (1 - g₀ ω) ∂μ + 2 * ∑ b, P.total q μ fun ξ ω => 1 - ζ b ξ ω) * 2 ^ K := by
    rw [integral_add ((hb h₀ h₁).mul_const _)
      (integrable_finsetSum _ fun b _ => (hi _ (hZ b)).const_mul 2), integral_mul_const,
      integral_finsetSum _ fun b _ => (hi _ (hZ b)).const_mul 2, add_mul, mul_assoc,
      Finset.sum_mul, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => ?_)
    rw [integral_const_mul, h2 _ (hZ b)]
  exact le_of_mul_le_mul_right (h3.trans_eq h4) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end

module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Like
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Pairing

/-! Comparison of the final kept mean with the earlier wide mean, onset/last.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Finset Report Ladder


variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K j k R : ℕ}
  {P : Protocol V K} {q : V → Ω → ℝ}

variable {ι : Type} {pass : ι → Record K → Ω → ℝ} {g : ℕ → Record K → Ω → ℝ}
  {ξ : Record K}

/-- A comparison for a pair of prefixes with the same configuration. -/
structure Ratio (T : Walk μ K) (j k : ℕ) (ξ : Record K) : Prop where
  nonzero : T.mass k ξ ≠ 0
  upper : ∀ {F : Ω → ℝ}, Walk.Tame μ F → (∀ ω, 0 ≤ F ω) →
    T.mean k ξ F ≤ 8 * T.wide j ξ F

variable [IsProbabilityMeasure μ] (h : Keeping P q pass g) (hq : Regular q μ)
  (hg : ∀ i ξ, P.gain i ξ ≤ gain R)
  (hj : j ≤ k) (hk : k ≤ K) (hd : k-j ≤ length R)
  (hπ : ∀ i ≤ k, 1/2 ≤ P.cond q μ i (g K) ξ)

include hg hj hk hd in
theorem density_le (ξ : Record K) (ω : Ω) :
    (h.walk hq).density k ξ ω ≤ 2 * (h.walk hq).shadow j ξ ω := by
  refine ((h.walk hq).density_le k ξ ω).trans ?_
  change P.like q k ξ ω * g (min k K) ξ ω ≤ 2 * (P.like q j ξ ω * g (min j K) ξ ω)
  rw [min_eq_left hk,min_eq_left (hj.trans hk),← mul_assoc]
  exact mul_le_mul (like_short hq hg hj hk hd ξ ω).2 (h.anti j k ξ ω hj)
    (indicator_mem (h.indicator k) ξ ω).1 (mul_nonneg zero_le_two (P.like_pos hq j ξ ω).le)

include hg hj hk hd hπ in
theorem mass_le : (h.walk hq).mass j ξ ≤ 4 * (h.walk hq).mass k ξ := by
  have h₁ : P.cond q μ j (g K) ξ ≤ 1 :=
    P.cond_le hq (indicator_integrable (h.indicator K) (h.measurable K))
      fun η ω => (indicator_mem (h.indicator K) η ω).2
  rw [walk_mass h hq (hj.trans hk),walk_mass h hq hk]
  have h₂ := mul_le_of_le_one_left (P.mass_pos hq j ξ).le h₁
  have h₃ := mul_le_mul_of_nonneg_right (hπ k le_rfl) (P.mass_pos hq k ξ).le
  linarith [mass_short hq hg hj hk hd ξ]

include hg hj hk hd hπ in
theorem comparison : Ratio (h.walk hq) j k ξ := by
  let T := h.walk hq
  have hm (i) (hi : i ≤ k) : 0 < T.mass i ξ := by
    rw [show T = h.walk hq from rfl,walk_mass h hq (hi.trans hk)]
    exact mul_pos (lt_of_lt_of_le (by norm_num) (hπ i hi)) (P.mass_pos hq i ξ)
  refine ⟨(hm k le_rfl).ne',fun {F} hF hf => ?_⟩
  let X := ∫ ω, T.shadow j ξ ω * F ω ∂μ
  have hX : 0 ≤ X :=
    integral_nonneg fun ω => mul_nonneg (T.shadow_nonneg _ _ _) (hf ω)
  have h₁ : (∫ ω, T.density k ξ ω * F ω ∂μ) ≤ 2*X := by
    unfold X
    rw [← integral_const_mul]
    refine integral_mono (hF.integrable (T.density_integrable _ _))
      ((hF.integrable (T.shadow_integrable _ _)).const_mul 2) fun ω => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (density_le h hq hg hj hk hd ξ ω) (hf ω)
  change _ / T.mass k ξ ≤ 8 * (X / T.mass j ξ)
  rw [← mul_div_assoc,div_le_div_iff₀ (hm _ le_rfl) (hm _ hj)]
  exact (mul_le_mul h₁ (mass_le h hq hg hj hk hd hπ) (hm _ hj).le
    (mul_nonneg zero_le_two hX)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end

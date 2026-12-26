module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Dual

/-! Truncate a test in the dual of the target moment. The error is bounded by
the desired square-root gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open MeasureTheory Cumulant

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q : ℕ} {Z : Ω → ℝ} {s : ℝ}

theorem clip_diff (z T : ℝ) (hT : 0 ≤ T) :
    |z - max (-T) (min z T)| ≤ |z| := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h,max_eq_right (le_min (by linarith) (by linarith)),
      abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact sub_le_self _ (le_min h hT)
  rw [abs_of_nonpos h,min_eq_left (h.trans hT),
    abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))]
  linarith [max_le (neg_nonpos.mpr hT) h]

theorem Dual.tail (h : Dual μ q Z) (hs : 0 < s) :
    ∫ ω, |Z ω - clip ((s⁻¹)^(q-1)) Z ω| ∂μ ≤ s := by
  obtain ⟨Y,ht,hm,he⟩ := h.source
  let T := s⁻¹ ^ (q-1)
  have hp : 0 < T := by unfold T; positivity
  have hw (ω : Ω) : |Z ω - clip T Z ω| ≤ s * |Y ω|^q := by
    rcases le_or_gt |Z ω| T with h0|h0
    · obtain ⟨h₁,h₂⟩ := abs_le.mp h0
      rw [clip,min_eq_left h₂,max_eq_right h₁,sub_self,abs_zero]
      positivity
    refine (clip_diff (Z ω) T hp.le).trans ?_
    have h₀ : s⁻¹ ≤ |Y ω| := by
      by_contra! hn
      exact h0.not_ge ((he ω).le.trans (pow_le_pow_left₀ (abs_nonneg _) hn.le _))
    have hq := h.order
    rw [he,show |Y ω| ^ q = |Y ω| * |Y ω|^(q-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)], ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hs).mp h₀)
  refine (integral_mono (h.tame.sub (h.tame.clip T)).abs.integrable
    ((Tame.const _).mul (ht.abs.pow q)).integrable hw).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hs.le hm

theorem test_charge (hq : 2 ≤ q) (hs : 0 < s) : s^q * (s⁻¹)^(q-1) = s := by
  conv_lhs => lhs; rw [show q = q-1+1 by omega,pow_succ']
  rw [inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end

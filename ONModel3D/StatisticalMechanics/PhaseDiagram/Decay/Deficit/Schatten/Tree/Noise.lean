module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.Noise

/-! The centered reports are a noise of size between one half and three halves, and
the posterior means move by a known multiple of it. See slow/far.md and
non-gaussianity/positive/change.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open MeasureTheory Finset

variable {V Ω : Type} {K k : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {F : Ω → ℝ}

/-- The report with its conditional mean removed. -/
def Protocol.noise (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (ξ : Record K) : ℝ :=
  if h : k < K then sign (ξ ⟨k,h⟩) - P.gain ⟨k,h⟩ ξ * P.signal q μ ⟨k,h⟩ ξ else 0

theorem Protocol.noise_eq (i : Fin K) (ξ : Record K) :
    P.noise q μ i.val ξ = sign (ξ i) - P.gain i ξ * P.signal q μ i ξ := by
  rw [Protocol.noise, dite_eq_left i.isLt]

/-- The coefficient of the noise in the posterior mean of a function. -/
def Protocol.slope (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (F : Ω → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ := P.gain i ξ * P.cov q μ i.val F (q (P.site i)) ξ /
  (1 - P.gain i ξ ^ 2 * P.signal q μ i ξ ^ 2)

variable [IsProbabilityMeasure μ]

theorem Protocol.abs_drift_le (hq : Regular q μ) (i : Fin K) (ξ : Record K) :
    |P.gain i ξ * P.signal q μ i ξ| ≤ 1/2 := by
  rw [abs_mul, abs_of_nonneg (P.nonneg i ξ)]
  have h1 := mul_le_mul (P.le_half i ξ) (P.abs_signal_le hq i ξ) (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 1/2)
  linarith

/-- The centered reports are a noise on the tree of the records. -/
theorem Protocol.tree_noise (hq : Regular q μ) : Row.Noise (P.tree hq) K (P.noise q μ) := by
  have hb (i : Fin K) (ξ : Record K) : 1/2 ≤ |P.noise q μ i.val ξ| ∧
      |P.noise q μ i.val ξ| ≤ 3/2 := by
    have h1 := abs_le.mp (P.abs_drift_le hq i ξ)
    rw [P.noise_eq]
    rcases sign_eq (ξ i) with h | h <;> rw [h]
    · rw [abs_of_nonneg (by linarith)]; constructor <;> linarith
    · rw [abs_of_neg (by linarith)]; constructor <;> linarith
  refine ⟨fun k hk => ?_, fun k hk X hX => ?_, fun k hk ξ => ?_, fun k hk ξ => ?_⟩
  · have h1 : Known (k+1) fun ξ : Record K => sign (ξ ⟨k,hk⟩) := known_sign (Nat.lt_succ_self k)
    have h2 := h1.comp₂ (((P.adapted ⟨k,hk⟩).comp₂ (P.known_signal (q := q) (μ := μ) ⟨k,hk⟩)
      (· * ·)).mono (Nat.le_succ k)) (· - ·)
    exact fun ξ ξ' hs => (P.noise_eq ⟨k,hk⟩ ξ).trans ((h2 ξ ξ' hs).trans (P.noise_eq ⟨k,hk⟩ ξ').symm)
  · have h1 (ξ : Record K) : (P.tree hq).cond k (P.noise q μ k) ξ = 0 := by
      have h2 := P.cond_report hq ⟨k,hk⟩ (ξ := ξ)
        (R := fun s ξ => s - P.gain ⟨k,hk⟩ ξ * P.signal q μ ⟨k,hk⟩ ξ)
        fun s => ((P.adapted ⟨k,hk⟩).comp₂ (P.known_signal (q := q) (μ := μ) ⟨k,hk⟩)
          fun a b => s - a * b)
      rw [P.tree_cond hq]
      simp only [P.noise_eq ⟨k,hk⟩]
      rw [h2]
      ring
    have h2 := (P.tree hq).mean_cond_mul k X (P.noise q μ k)
    simp only [h1, mul_zero] at h2
    rw [Schatten.Tree.cond_of_known hX] at h2
    rw [h2, (P.tree hq).mean_const]
  · rw [← sq_abs]
    nlinarith [(hb ⟨k,hk⟩ ξ).1]
  · rw [← sq_abs]
    nlinarith [(hb ⟨k,hk⟩ ξ).2, (hb ⟨k,hk⟩ ξ).1]

/-- The posterior mean moves by a known multiple of the noise. -/
theorem Protocol.cond_step_noise (hq : Regular q μ) (i : Fin K) (hF : Integrable F μ) :
    P.cond q μ (i.val+1) (fun _ => F) ξ - P.cond q μ i.val (fun _ => F) ξ =
      P.slope q μ F i ξ * P.noise q μ i.val ξ := by
  have h1 := abs_le.mp (P.abs_drift_le hq i ξ)
  have h2 := P.factor_pos hq i ξ (ξ i)
  have h3 : (0:ℝ) < 1 - P.gain i ξ ^ 2 * P.signal q μ i ξ ^ 2 := by nlinarith
  rw [P.cond_step hq i hF, P.noise_eq, Protocol.slope, div_mul_eq_mul_div, div_eq_div_iff h2.ne' h3.ne']
  have h4 := sign_mul_self (ξ i)
  linear_combination (-(P.gain i ξ * P.cov q μ i.val F (q (P.site i)) ξ) * P.gain i ξ *
    P.signal q μ i ξ) * h4

omit [IsProbabilityMeasure μ] in
theorem Protocol.known_slope (i : Fin K) : Known i.val (P.slope q μ F i) := fun ξ ξ' h => by
  simp only [Protocol.slope]
  rw [P.adapted i ξ ξ' h, P.known_cov ξ ξ' h, P.known_signal i ξ ξ' h]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end

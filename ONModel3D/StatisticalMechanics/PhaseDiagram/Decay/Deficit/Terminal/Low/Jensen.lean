module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Event
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Mean

/-! Nonnegative powers, products, and square sums of conditional readings on
the report tree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report Deficit.Subspace

variable {Ω V I : Type} [MeasurableSpace Ω] {K l n : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Record K}
  {G : Record K → Ω → ℝ}

/-- The ordinary posterior expectation. -/
abbrev after (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (l : ℕ) (ξ : Record K) (F : Ω → ℝ) : ℝ :=
  P.cond q μ l (fun _ => F) ξ

/-- The posterior expectation weighted by a test, without normalization. -/
abbrev passing (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω)
    (l : ℕ) (ξ : Record K) (G : Record K → Ω → ℝ) (F : Ω → ℝ) : ℝ :=
  P.cond q μ l (fun η σ => G η σ * F σ) ξ

omit [IsProbabilityMeasure μ] in
theorem weight_of_indicator (hm : ∀ η, Measurable (G η))
    (hi : ∀ η ω, G η ω = 0 ∨ G η ω = 1) : Weight G := by
  refine ⟨hm,?_,?_⟩ <;> intro η ω <;> rcases hi η ω with h | h <;> rw [h] <;> norm_num

theorem passing_sq (hq : Regular q μ) (hG : Weight G) {F : Ω → ℝ} (hF : Tame F) :
    passing P q μ l ξ G F ^ 2 ≤ after P q μ l ξ (fun ω => F ω ^ 2) := by
  have hg (η) := (Screen.tame_pow (hG.tame_test η) 2).integrable (μ := μ)
  have h := P.cond_mul_sq_le (k := l) (ξ := ξ) (Φ := G) (Ψ := fun _ => F) hq hg
    (fun _ => (Screen.tame_pow hF 2).integrable) (fun η => ((hG.tame_test η).mul hF).integrable)
  refine h.trans (mul_le_of_le_one_left (P.cond_nonneg hq fun _ _ => sq_nonneg _)
    (P.cond_le hq hg fun η ω => ?_))
  exact pow_le_one₀ (hG.nonneg η ω) (hG.le_one η ω)

theorem after_pow (hq : Regular q μ) {F : Ω → ℝ} (hF : Tame F)
    (hf : ∀ ω, 0 ≤ F ω) (n : ℕ) :
    after P q μ l ξ F ^ n ≤ after P q μ l ξ (fun ω => F ω ^ n) := by
  cases n with
  | zero => simp only [after,pow_zero,P.cond_const hq,le_refl]
  | succ n =>
    let c := after P q μ l ξ F
    let d := ((n:ℝ)+1)*c^n
    have hc : 0 ≤ c := P.cond_nonneg hq fun _ => hf
    have ht := Screen.tame_sub_const hF c
    have h₁ := P.cond_mono (k := l) (ξ := ξ)
      (Φ := fun _ ω => c^(n+1) + d * (F ω - c)) (Ψ := fun _ ω => F ω^(n+1)) hq
      (fun _ => (integrable_const _).add (ht.integrable.const_mul _))
      (fun _ => (Screen.tame_pow hF (n+1)).integrable)
      (fun _ ω => Screen.tangent_nonneg (hf ω) hc n)
    rw [P.cond_add hq (fun _ => integrable_const _) (fun _ => ht.integrable.const_mul _),
      P.cond_const hq,P.cond_smul,P.cond_sub hq (fun _ => hF.integrable)
        (fun _ => integrable_const _),P.cond_const hq] at h₁
    simpa only [c,after,sub_self,mul_zero,add_zero] using h₁

theorem after_table (hq : Regular q μ) (hG : Weight G)
    (X : Finset I) (F : I → Ω → ℝ) (hF : ∀ i, Tame (F i)) (n : ℕ) :
    Real.sqrt (∑ i ∈ X, passing P q μ l ξ G (F i) ^ 2) ^ (2*n) ≤
      after P q μ l ξ (fun ω => (∑ i ∈ X, F i ω ^ 2)^n) := by
  rw [pow_mul,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  have ht (i) := Screen.tame_pow (hF i) 2
  refine le_trans ?_ (after_pow (P := P) (l := l) (ξ := ξ) hq
    (Screen.tame_sum X fun i _ => ht i) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) n)
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) ?_ _
  rw [after,P.cond_sum hq X (Φ := fun i _ ω => F i ω ^ 2)
    (fun i _ _ => (ht i).integrable)]
  exact sum_le_sum fun i _ => passing_sq hq hG (hF i)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end

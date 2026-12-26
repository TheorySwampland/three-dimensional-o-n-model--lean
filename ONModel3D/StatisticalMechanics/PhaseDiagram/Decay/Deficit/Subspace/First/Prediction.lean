module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Factor

/-! Even moments of the past prediction on a subset of a full layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Moment

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R n : ℕ} {p : ℤ} {u v : ℝ} {S V : Finset Site}
    {X : Site → SpinConfiguration N → ℝ}

/-- The squared length of the past predictions, as a random variable. -/
def estimate (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (S : Finset Site) (X : Site → SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ x ∈ S, (∫ τ, X x τ ∂draw ν p σ)^2

theorem estimate_nonneg (σ : SpinConfiguration N) : 0 ≤ estimate ν p S X σ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem estimate_bounded (hX : ∀ x, Bounded (X x)) : Bounded (estimate ν p S X) :=
  Bounded.sum _ fun x => ((bounded ((draw_past ν p).tame (tame (hX x))))).pow 2

/-- The even moment needed in a single application of the maximal estimate. -/
def Predicted (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ)
    (S : Finset Site) (X : Site → SpinConfiguration N → ℝ) (n : ℕ) (u : ℝ) : Prop :=
  (∫ σ, estimate ν p S X σ ^ n ∂ν.toMeasure) ≤ u^(2*n)

theorem Predicted.zero (hn : 1 ≤ n) (hz : ∀ x ∈ S, X x = 0) :
    Predicted ν p S X n u := by
  have he : estimate ν p S X = 0 :=
    funext fun _ => sum_eq_zero fun x hx => by simp [hz x hx]
  rw [Predicted, he, pow_mul]
  simpa [show n ≠ 0 by omega] using pow_nonneg (sq_nonneg u) n

theorem Predicted.mono (h : Predicted ν p S X n u) (h₀ : 0 ≤ u) (h₁ : u ≤ v) :
    Predicted ν p S X n v := (show _ ≤ u^(2*n) from h).trans (pow_le_pow_left₀ h₀ h₁ _)

theorem Predicted.of_rows (hn : 1 ≤ n) (hS : S ⊆ V) (hX : ∀ x, Bounded (X x))
    {o : Site} {d : ℕ} {H : Site → Site → ℝ}
    (he : ∀ x ∈ S, Mirror.Small.reading i j ν R (fun _ => o) (fun _ => d) (fun _ => H)
      (fun _ : Fin 1 => x) = X x)
    (h : squareNorm ν (2*n) (fun _ : Fin 1 => V)
      (Mirror.Small.prediction i j ν R p (fun _ => o) (fun _ => d) (fun _ => H)) ≤ u) :
    Predicted ν p S X n u := by
  let F (x : Site) := Mirror.Small.reading i j ν R (fun _ => o) (fun _ => d) (fun _ => H)
    (fun _ : Fin 1 => x)
  have hF (x) : Bounded (F x) := continuous_bound Mirror.Small.reading_continuous
  have ha (x) := (predict_draw ν p (hF x)).symm.trans (Mirror.Small.cond_rows p _)
  have heq : squareNorm ν (2*n) (fun _ : Fin 1 => V)
      (Mirror.Small.prediction i j ν R p (fun _ => o) (fun _ => d) (fun _ => H)) =
      (∫ σ, estimate ν p V F σ ^ n ∂ν.toMeasure) ^ (1/((2*n:ℕ):ℝ)) := by
    unfold squareNorm
    refine congrArg (· ^ (1/((2*n:ℕ):ℝ))) (integral_congr_ae ?_)
    filter_upwards [ae_all_iff.mpr ha] with σ hσ
    rw [sum_one, pow_mul, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact congrArg (· ^ n) (sum_congr rfl fun x _ => congrArg (· ^ 2) (hσ x).symm)
  rw [heq] at h
  have h₀ : 0 ≤ ∫ σ, estimate ν p V F σ ^ n ∂ν.toMeasure :=
    integral_nonneg fun σ => pow_nonneg (estimate_nonneg _) _
  have ht := pow_le_pow_left₀ (Real.rpow_nonneg h₀ _) h (2*n)
  rw [← Real.rpow_mul_natCast h₀, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one] at ht
  refine le_trans (integral_mono (((estimate_bounded hX).pow n).integrable _)
    (((estimate_bounded hF).pow n).integrable _) fun σ => ?_) ht
  refine pow_le_pow_left₀ (estimate_nonneg _) ?_ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun x _ _ => sq_nonneg
    (∫ τ, F x τ ∂draw ν p σ)))
  exact sum_le_sum fun x hx => by rw [show F x = X x from he x hx]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end

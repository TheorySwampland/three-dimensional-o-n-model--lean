module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Mean

/-! A protocol whose gain is a prescribed function of the likelihood of the earlier
reports, so in particular of the posterior covariances. See the clocks in
non-gaussianity/positive/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face

open MeasureTheory Report

variable {V Ω : Type} {K : ℕ}

/-- The likelihood after the first `k` reports when the gains follow the rule. -/
def follow (site : Fin K → V) (rule : Fin K → (Ω → ℝ) → ℝ) (q : V → Ω → ℝ) :
    ℕ → Record K → Ω → ℝ
  | 0, _ => fun _ => 1
  | k+1, ξ => fun ω => if hk : k < K then follow site rule q k ξ ω *
      (1 + rule ⟨k, hk⟩ (follow site rule q k ξ) * sign (ξ ⟨k, hk⟩) * q (site ⟨k, hk⟩) ω)
        else follow site rule q k ξ ω

theorem known_follow (site : Fin K → V) (rule : Fin K → (Ω → ℝ) → ℝ) (q : V → Ω → ℝ) (k : ℕ) :
    Known k (follow site rule q k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ξ ξ' h
    funext ω
    rw [follow, follow, ih ξ ξ' (h.mono (Nat.le_succ k))]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rfl

/-- The protocol which follows a rule. -/
def ruled (site : Fin K → V) (rule : Fin K → (Ω → ℝ) → ℝ) (q : V → Ω → ℝ)
    (h : ∀ k L, 0 ≤ rule k L ∧ rule k L ≤ 1/2) : Protocol V K where
  site := site
  gain k ξ := rule k (follow site rule q k ξ)
  nonneg k _ := (h k _).1
  le_half k _ := (h k _).2
  adapted k := (known_follow site rule q k).comp (rule k)

theorem ruled_like {site : Fin K → V} {rule : Fin K → (Ω → ℝ) → ℝ} {q : V → Ω → ℝ}
    (h : ∀ k L, 0 ≤ rule k L ∧ rule k L ≤ 1/2) {k : ℕ} (hk : k ≤ K) (ξ : Record K) :
    (ruled site rule q h).like q k ξ = follow site rule q k ξ := by
  induction k with
  | zero => exact funext fun ω => Protocol.like_zero
  | succ k ih =>
    funext ω
    have h1 := (ruled site rule q h).like_succ (q := q) (ξ := ξ) (ω := ω) ⟨k, hk⟩
    refine h1.trans ?_
    simp only [follow, Nat.lt_of_succ_le hk, dite_true, ih (Nat.le_of_succ_le hk)]
    rfl

theorem ruled_gain {site : Fin K → V} {rule : Fin K → (Ω → ℝ) → ℝ} {q : V → Ω → ℝ}
    (h : ∀ k L, 0 ≤ rule k L ∧ rule k L ≤ 1/2) (k : Fin K) (ξ : Record K) :
    (ruled site rule q h).gain k ξ = rule k ((ruled site rule q h).like q k ξ) := by
  rw [ruled_like h k.isLt.le]
  rfl

/-- The covariance of two readings for the prior with the density `L`. -/
def spread [MeasurableSpace Ω] (μ : Measure Ω) (L F G : Ω → ℝ) : ℝ :=
  (∫ ω, F ω * G ω * L ω ∂μ) / (∫ ω, L ω ∂μ) -
    (∫ ω, F ω * L ω ∂μ) / (∫ ω, L ω ∂μ) * ((∫ ω, G ω * L ω ∂μ) / ∫ ω, L ω ∂μ)

theorem cov_spread [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hq : Regular q μ) {F G : Ω → ℝ} (hF : Integrable F μ)
    (hG : Integrable G μ) (hFG : Integrable (fun ω => F ω * G ω) μ) (k : ℕ) (ξ : Record K) :
    P.cov q μ k F G ξ = spread μ (P.like q k ξ) F G := by
  rw [Protocol.cov, P.cond_posterior hq hF, P.cond_posterior hq hG, P.cond_posterior hq hFG]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face
end

module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Expectation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Range.Scalar

/-! Integration of the outcome-wise bound followed by the numerical estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Moderate Upper
open Variance (Tame chance)

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+}
  {p : ℝ} {H : (Vertex T → Spin N) → ℝ}

variable {d : (T → Bool) → (Vertex T → Spin N) → Data T}
  {n u α h t M z σ L δ : ℝ}

variable {U V E F : Rank.Outcome T N}

theorem estimate_chance (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 0 < σ) (hd : 0 ≤ δ)
    (hH : Continuous H)
    (hu : ∀ ω, Tame (U ω)) (hv : ∀ ω, Tame (V ω))
    (he : ∀ ω, Tame (E ω)) (hf : ∀ ω, Tame (F ω))
    (ha : ∀ ω, Tame (fun τ => ∑ i, (d ω τ).A i))
    (hx : ∀ ω, Tame (fun τ => tail M (d ω τ).x))
    (ht : ∀ ω, Tame (fun τ => expense h t M (d ω τ)))
    (hc : ∀ ω τ, Control (d ω τ) u h M z t L)
    (hD : ∀ ω τ, samplingError h (d ω τ) = 0)
    (hn : ∀ ω τ, Normal (d ω τ).K (U ω τ) (V ω τ))
    (hg : ∀ ω τ, Groups (d ω τ).K M L (E ω τ) (F ω τ)) :
    chance p H (fun ω τ => expense h t M (d ω τ)) + δ ≤ L ^ 80 *
      allowance (Fintype.card T) h t M z σ
        (chance p H U) (chance p H V) (chance p H E) (chance p H F)
        (chance p H (fun ω τ => ∑ i, (d ω τ).A i))
        (chance p H (fun ω τ => tail M (d ω τ).x)) δ := by
  have h₁ := (averaged_allowance (p := p) hH hu hv he hf ha hx
    (Fintype.card T) h t M z σ δ).scale (L ^ 80)
  have h₂ := (averaged p H ht).add (Averaged.const p hH δ) hH
  exact h₂.eq.ge.trans (h₁.mono hp.le hp₁ hH h₂.tame fun ω τ =>
    estimate_add (hc ω τ) hs hd (hD ω τ) (hn ω τ) (hg ω τ))

theorem Numeric.half (c : Numeric u α M h) (hu : u ≤ 1 / 2) :
    probability u α ≤ 1 / 2 := by
  refine le_trans ?_ ((Real.rpow_one u).le.trans hu)
  exact Real.rpow_le_rpow_of_exponent_ge c.pos c.small (by linarith only [c.αhi])

theorem Numeric.balanced {n : ℝ} (c : Numeric u α M h) (hn : 0 ≤ n)
    {Y U V E F A X : ℝ}
    (hu : U ≤ slack u ^ 30 / Real.sqrt (probability u α) * n)
    (hv : V ≤ slack u ^ 30 * probability u α * n)
    (he : E ≤ slack u ^ 30 * probability u α * n)
    (hf : F ≤ slack u ^ 30 / M ^ 2 * n)
    (ha : A ≤ 2 * u ^ 4 * n)
    (hx : X ≤ slack u ^ 30 * probability u α / M ^ 2 * n)
    (hy : Y ≤ slack u ^ 80 * allowance n h (h / probability u α) M (cutoff u α)
      (balance u) U V E F A X (u ^ 10 * n)) :
    slack u * Y ≤ Pressure.goal u * n :=
  (mul_le_mul_of_nonneg_left hy (zero_le_one.trans c.Lone)).trans
    (c.scalar hn hu hv he hf ha hx le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Peak

/-! The common experiment for the budget. Both endpoints, all stages
and all auxiliary variables live in the same finite free region.
The upper increment factor is the one for the actual wave schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Wave Budget Crossing Bridge Threshold MeasureTheory
open scoped ENNReal

def retained {Λ : Finset Site} (μ : Measure Table) (a : ↥Λ) (D₁ R : ℕ)
    (r K A δ : ℝ) (k₀ k : ℕ) (L : List Segment) :=
  Crossing.volume μ a D₁ R r L (events Subtype.val K A δ k₀ k L)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Λ : Finset Site} {a b : ↥Λ} {D D₁ : ℕ}
    {X : ℕ → ℝ} {δ η K A c : ℝ} {k₀ k J N : ℕ} {L : List Segment}

theorem endpoints (hν : IsFreeBoundaryState betaChi ν)
    (hN : 1 ≤ N) (hD : 2 ≤ D) (ha : a.val = -pole D (2^N)) (hb : b.val = pole D (2^N))
    (hc : 0 < c) (hconf : ENNReal.ofReal (c * boxDensity ν (2^N)) ≤
      ∑' w, confined a b D₁ (2^N) w)
    (hL : Admissible X η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hK : 1/2 ≤ K) (hA : 3 ≤ A) (μ : Measure Table) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) :
    let M := retained μ a D₁ (2^N) r K A δ k₀ k L
    (∀ i < L.length, M (i+1) ≤ M i) ∧ 0 < U δ k₀ L ∧
      M 0 ≤ ENNReal.ofReal (Critical.slidingConstant * (↑(D₁+1+D:ℕ):ℝ)^2 * boxSum ν (2^N)) ∧
      ENNReal.ofReal ((2:ℝ)^N / U δ k₀ L) ≤ ENNReal.ofReal (expense c) * M L.length := by
  have hR := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hN
  rw [pow_one] at hR
  refine ⟨mass_decreasing hL hr,U_pos _ _ _,incoming μ hν (by positivity) ha D₁,?_⟩
  have hp := wave_profile hL hδ hk₀ hk (by linarith only [hsm])
  rw [← Nat.cast_two (R := ℝ),← Nat.cast_pow]
  exact outgoing μ hν hR hD ha hb hc hconf hp (U_pos _ _ _)
    (fun s _ j w => measurable_events _ _ _ _ _ _ _ s j w)
    (fun ω _ _ _ h => peak hL hk₀ hk hδ hsm hK hA ω h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end

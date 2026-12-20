module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Average.Closed
public import ONModel3D.StatisticalMechanics.Averaging

/-! Average inside the closed set where all translates satisfy the
aligned constraints. Only the final, stationary law is required to
obey the original Gibbs specification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Activation (Record pr continuous_pr)

namespace AlignedConstraints

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ κ : ProbabilityMeasure (SpinConfiguration N)}
    {b : Site → ℝ}

theorem average {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    (h : ∀ m, AlignedConstraints i j β μ b (u m)) (n : ℕ) :
    AlignedConstraints i j β μ b (averageLaw u n) := by
  have he (z : ℝ) : (∑ _m ∈ Finset.range (n+1), z) = z * ((n+1:ℕ):ℝ) := by
    simp [mul_comm]
  have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
  constructor
  · intro H
    rw [integral_averageLaw u n (F := fun τ => H (pr i j τ))
      (H.continuous.comp (continuous_pr i j)),div_eq_iff hn.ne',← he]
    exact Finset.sum_congr rfl fun m _ => (h m).projection H
  · intro x
    rw [integral_averageLaw u n (continuous_reading i x),le_div_iff₀ hn,← he]
    exact Finset.sum_le_sum fun m _ => (h m).lower x
  · intro r F hc hp hd
    rw [integral_averageLaw u n hc,div_le_iff₀ hn,← he]
    exact Finset.sum_le_sum fun m _ => (h m).surface r F hc hp hd

theorem exists_stationary {ρ : ProbabilityMeasure (SpinConfiguration N)}
    (hμ : IsGibbsState β μ)
    (hρ : ∀ a : Site, AlignedConstraints i j β μ b (translate a ρ)) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν ∧
      IsGibbsState β ν ∧ AlignedConstraints i j β μ b ν := by
  let K := {ν : ProbabilityMeasure (SpinConfiguration N) |
    ∀ a : Site, AlignedConstraints i j β μ b (translate a ν)}
  have hc : IsClosed K := by
    unfold K
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => (closed i j β μ b).preimage (continuous_translate a)
  have ht (ν) (hν : ν ∈ K) (a : Site) : translate a ν ∈ K := by
    intro c
    rw [translate_add]
    exact hν (a+c)
  have hav (u : ℕ → ProbabilityMeasure (SpinConfiguration N)) (hu : ∀ m, u m ∈ K)
      (n : ℕ) : averageLaw u n ∈ K := by
    intro a
    rw [translate_averageLaw]
    exact average (fun m => hu m a) n
  obtain ⟨ν,hν,hs⟩ := exists_translationInvariant_of_closed K ⟨ρ,hρ⟩ hc ht hav
  have ha : AlignedConstraints i j β μ b ν := by simpa only [translate_zero] using hν 0
  exact ⟨ν,hs,ha.gibbs hs hμ,ha⟩

end AlignedConstraints

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end

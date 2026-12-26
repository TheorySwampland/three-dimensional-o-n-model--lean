module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Moment
import Mathlib.Tactic

/-! Choose the absolute test amplitude so that the moderate-count and
large-count expenses are each one sixteenth of the drift saving per
direction. The terminal gain is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {b K R H A : ℝ} {n : ℕ} (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (h : Support K R ν) (hn : 0 < n)

include w h hn

theorem noise_pair (he : Shift.Entropy ν (G.law (2*n) (Ito.size b n)) H)
    (hl : Large G a b A ν) :
    (∫ ω, noise G a b false ω ∂ν) - (∫ ω, noise G a b true ω ∂ν) ≤
      1048576 * H +
      Ito.size b n * ((∫ ω, bill G a b false ω ∂ν)+(∫ ω, bill G a b true ω ∂ν))/131072 +
      b*A := by
  have hm := entropy_pair w G a h hn he (1/524288)
  rw [integral_moderate w G a h hn, integral_moderate w G a h hn] at hm
  simp only [orientation,Bool.false_eq_true,↓reduceIte] at hm
  linarith only [hm,tail_pair w G a h hn hl]

theorem initial_le (hi : Integrable (drift G a b) ν) :
    0 ≤ (∫ ω, G.gain a (b/2) (now ω n) ∂ν) +
      (∫ ω, |Flow.error G a ω.1 b n ω.2| ∂ν) +
      Ito.size b n * (∫ ω, drift G a b ω ∂ν) +
      (∫ ω, noise G a b false ω ∂ν) - (∫ ω, noise G a b true ω ∂ν) := by
  have h₁ := integrable_start w G a h
  have h₂ := (integrable_error w G a h hn).abs
  have h₃ := hi.const_mul (Ito.size b n)
  have h₄ := integrable_noise w G a h hn false
  have h₅ := integrable_noise w G a h hn true
  rw [← integral_add h₁ h₂, ← integral_const_mul, ← integral_add (h₁.fun_add h₂) h₃,
    ← integral_add ((h₁.fun_add h₂).fun_add h₃) h₄,
    ← integral_sub (((h₁.fun_add h₂).fun_add h₃).fun_add h₄) h₅]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h.ae] with ω hw
  have hs : b ∈ Ito.slab b := ⟨(half_lt_self w.hb).le,le_rfl⟩
  have hg := gain_nonneg w G a hs (snapshot_mem hw le_rfl)
  have hu := le_abs_self (Flow.error G a ω.1 b n ω.2)
  rw [Pi.zero_apply]
  linarith only [hu,hg,error_eq G a b w hn hw]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end

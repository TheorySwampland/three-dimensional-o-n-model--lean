module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Small
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Large
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complete entropy bound for the drift at a single snapshot,
including the large counts in centerstep/drift.md (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window

open Four.Stream MeasureTheory
open Leaf (Side)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {ν : Measure (Snapshot N V E)} [IsProbabilityMeasure ν] {K R s b B t : ℝ}
  (w : Window b K R) (G : Graph N V E) (a : E → ℝ)

include w

theorem integral_rate (he : Shift.Entropy ν (G.snap s) (B*t^2)) (hs : s ∈ Ito.slab b)
    (ht : 0 < t) (hy : t * √s < 1/4)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hx : ∀ᵐ ω ∂ν, ∀ j, |ω.2 j| ≤ R) :
    (∫ ω, Flow.rate G a ω.1 s ω.2 ∂ν) + (∫ ω, ∑ i, cost G a b s ω i ∂ν)/16384 ≤
      8/b * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t / √s +
      3 * (Fintype.card (Side E) : ℝ) * Real.exp (-(1 / (2*√b))) := by
  obtain ⟨hi,hj⟩ := w.integrable G a hs hq hx
  obtain ⟨hk,hl⟩ := short_le G a he (w.pos hs) ht hy w.hb w.hK (w.product hs)
    hq (w.box_ae G hs hq hx)
  let C := 3 * (Fintype.card (Side E) : ℝ) * Real.exp (-(1 / (2*√b)))
  have h := integral_mono_ae (hi.fun_add (hj.div_const 16384)) (hk.fun_add (integrable_const C))
    (by filter_upwards [hq,hx] with ω hq' hx' using w.rate_le G a hs hq' hx')
  rw [integral_add hi (hj.div_const 16384), integral_div, integral_add hk (integrable_const C),
    integral_const, probReal_univ, one_smul] at h
  exact h.trans (add_le_add_left hl _)

theorem uniform_rate (he : Shift.Entropy ν (G.snap s) (B*t^2)) (hs : s ∈ Ito.slab b)
    (ht : 0 < t) (hy : t * √b < 1/4) (hB : 0 ≤ B)
    (hq : ∀ᵐ ω ∂ν, Flow.Bounded K ω.1)
    (hx : ∀ᵐ ω ∂ν, ∀ j, |ω.2 j| ≤ R) :
    (∫ ω, Flow.rate G a ω.1 s ω.2 ∂ν) + (∫ ω, ∑ i, cost G a b s ω i ∂ν)/16384 ≤
      16/b * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t / √b +
      3 * (Fintype.card (Side E) : ℝ) * Real.exp (-(1 / (2*√b))) := by
  have hb := w.hb
  have hs' := w.pos hs
  have hy' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) ht.le) hy
  refine (w.integral_rate G a he hs ht hy' hq hx).trans (add_le_add_left ?_ _)
  have h : √b ≤ 2*√s := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow,Real.sq_sqrt hs'.le]; linarith only [hs.1,hs']⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 8/b * (3*B + 64 * (Fintype.card (Side E) : ℝ)) * t by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Window
end

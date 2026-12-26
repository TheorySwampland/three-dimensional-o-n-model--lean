module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Joint
import Mathlib.Tactic

/-! Dropping a single label probability retains the cutoff on the old
centers. Charging the replacement cost then leaves a weight that only
depends on the cardinality of the selected set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {m : ℕ} {Δ C R B : ℝ}
  {π : World N V E m → Finset E → ℝ} {ρ : World N V E m → ℝ}

omit [DecidableEq V] [DecidableEq E] in
theorem mask (G : Graph N V E) (Δ : ℝ) (hp : Plan C π)
    (I : Finset E) (H : World N V E m → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (π x I) * H x ∂G.law m Δ) ≤
      ∫⁻ x in {x | Fill.Keep C I x.1}, H x ∂G.law m Δ := by
  have hm : MeasurableSet {x : World N V E m | Fill.Keep C I x.1} :=
    (Fill.measurableSet_keep C I).preimage measurable_fst
  rw [← lintegral_indicator hm]
  refine lintegral_mono fun x => ?_
  by_cases hx : Fill.Keep C I x.1
  · rw [Set.indicator_of_mem (show x ∈ {x : World N V E m | Fill.Keep C I x.1} from hx)]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hp.le_one x I))
  have h0 : π x I = 0 := by_contra fun h => hx (hp.keep x I h)
  rw [h0, ENNReal.ofReal_zero, zero_mul]
  exact bot_le

def penalty (G : Graph N V E) (C a : ℝ) := Fill.cost G.β * (1 + C) + a

theorem single (hd : Fill.Degree G) (hC : 1 ≤ C) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hp : Plan C π) (I : Finset E) (a : ℝ) {f : World N V E m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (π x I) * (∫⁻ y, ENNReal.ofReal (Real.exp (-(penalty G C a) * I.card)) *
      f (Fill.replaceWorld G I x y) ∂Fill.refill G m Δ C R I) ∂G.law m Δ) ≤
      ENNReal.ofReal (Real.exp (-a * I.card)) * ∫⁻ x, f x ∂G.law m Δ := by
  refine (mask G Δ hp I _).trans ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (Fill.bound_world hd hC hκ I hf) _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  unfold penalty
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end

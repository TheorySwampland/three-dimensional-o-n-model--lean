module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Cutoff
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Replacement
import Mathlib.Tactic

/-! The tilted probability of a failed modulus cutoff is bounded by
the sum of the centered bad-event probabilities, with one local
comparison factor in each term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {s L K : ℝ} {Y : Finset E} {F : Snapshot N V E → ℝ}

omit [DecidableEq E] in
theorem measurableSet_bad (G : Graph N V E) (s L : ℝ) (Y : Finset E) :
    MeasurableSet {x | ¬ Elevate.Good s L Y (View.record G s x)} :=
  ((Elevate.measurableSet_good s L Y).preimage (View.continuous_record G s).measurable).compl

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem bad_site (G : Graph N V E) (s L : ℝ) (Y : Finset E)
    (x : Snapshot N V E) (hx : ¬ Elevate.Good s L Y (View.record G s x)) :
    ∃ e ∈ Y, ¬ Elevate.Good s L {e} (View.record G s x) := by
  by_contra! hu
  exact hx ⟨fun e he => (hu e he).1 e (mem_singleton_self e),
    fun e he => (hu e he).2 e (mem_singleton_self e)⟩

theorem edge_bound (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 8 * G.β ≤ L)
    (hK : 0 ≤ K) (hm : Measurable F) (hi : Integrable F (G.snap s)) (hf : ∀ x, 0 ≤ F x)
    (hst : Stable Y K F) {e : E} (he : e ∈ Y) :
    (∫ x in {x | ¬ Elevate.Good s L {e} (View.record G s x)}, F x ∂G.snap s) ≤
      K * (12 * Real.exp (-(decay G.β) * L ^ 2)) * ∫ x, F x ∂G.snap s := by
  have h0 : 0 ≤ L := by linarith only [G.pos, hL]
  have hB : MeasurableSet {x : Snapshot N V E | ¬ Safe s L e x} :=
    (measurableSet_safe s L e).compl
  have hr := (draw_preserving G s).comp (refresh_preserving G s e)
  refine (replace_le (draw_preserving G s) hr (measurableSet_bad G s L {e}) hB
    hK hm hi hf ?_ ?_).trans ?_
  · exact fun u hu hn => hu (good_refresh hs hs' hL hn u.1)
  · exact fun u => hst e he _ _ (same_refresh G e u.1 u.2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail G hs h0 e) hK)
    (integral_nonneg hf)

theorem bound (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 8 * G.β ≤ L)
    (hK : 0 ≤ K) (hm : Measurable F) (hi : Integrable F (G.snap s)) (hf : ∀ x, 0 ≤ F x)
    (hst : Stable Y K F) :
    (∫ x in {x | ¬ Elevate.Good s L Y (View.record G s x)}, F x ∂G.snap s) ≤
      12 * K * Y.card * Real.exp (-(decay G.β) * L ^ 2) * ∫ x, F x ∂G.snap s := by
  have h := union_le Y (measurableSet_bad G s L Y) (fun e => measurableSet_bad G s L {e})
    (bad_site G s L Y) hi hf
  refine (h.trans (sum_le_sum fun e he => edge_bound G hs hs' hL hK hm hi hf hst he)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

theorem bound_profile (G : Graph N V E) (hs : 0 < s) (hs' : s ≤ 1) (hL : 8 * G.β ≤ L)
    (hK : 0 ≤ K) (hm : Measurable F) (hi : Integrable F (G.snap s)) (hf : ∀ x, 0 ≤ F x)
    (hst : Stable Y K F) :
    (∫ x in {x | ¬ Elevate.Good s L Y (G.profile s x)}, F x ∂G.snap s) ≤
      12 * K * Y.card * Real.exp (-(decay G.β) * L ^ 2) * ∫ x, F x ∂G.snap s :=
  bound G hs hs' hL hK hm hi hf hst

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end

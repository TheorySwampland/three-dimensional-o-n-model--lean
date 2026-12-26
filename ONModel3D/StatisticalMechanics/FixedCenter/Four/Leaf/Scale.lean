module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Direction

/-! Varying a radius changes exactly the two log strengths on its strand.
Varying time changes all central bonds and leaves all terminal bonds fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

def clock (a : Bond E) : ℝ := if a.2 then 0 else 1

variable {α T : Side E → ℝ} {s : ℝ} {i : Side E}

theorem strength_time (α : Side E → ℝ) (T : Side E → ℝ) (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    strength α r T =
      Arrow.scale (strength α s T) clock (Real.log s - Real.log r) := by
  funext a
  rcases a with ⟨i, _ | _⟩
  · change T i / r = T i / s * Real.exp ((Real.log s - Real.log r) * 1)
    rw [mul_one, Real.exp_sub, Real.exp_log hs, Real.exp_log hr]
    field_simp
  · simp [Arrow.scale, clock, strength]

theorem of_time_scale {f g : ℝ → ℝ} {a : ℝ} (hs : 0 < s) (hf : HasDerivAt f a 0)
    (he : ∀ r, 0 < r → g r = f (Real.log s - Real.log r)) :
    HasDerivAt g (-a / s) s := by
  have h : HasDerivAt f a (Real.log s - Real.log s) := by rwa [sub_self]
  refine ((h.comp s ((Real.hasDerivAt_log hs.ne').const_sub (Real.log s))).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [lt_mem_nhds hs] with r hr
    exact he r hr

variable [DecidableEq E]

theorem strength_update (α : Side E → ℝ) (s : ℝ) (hT : Pos T) (i : Side E)
    {r : ℝ} (hr : 0 < r) :
    strength α s (Function.update T i r) =
      Arrow.scale (strength α s T) (Strand.pair (k i) (c i)) (Real.log r - Real.log (T i)) := by
  have hi := hT i
  funext a
  rcases a with ⟨j, b⟩
  by_cases hj : j = i
  · subst j
    cases b
    · simp [Arrow.scale, Strand.pair, strength, k, c, Real.exp_sub,
        Real.exp_log hr, Real.exp_log hi]
      rw [div_eq_mul_inv (T i) s, mul_right_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hi.ne',
        div_eq_mul_inv]
    · simp [Arrow.scale, Strand.pair, strength, k, c, Real.exp_sub,
        Real.exp_log hr, Real.exp_log hi]
      field_simp
  · have hk : (j,b) ≠ k i := fun h => hj (congrArg Prod.fst h)
    have hc : (j,b) ≠ c i := fun h => hj (congrArg Prod.fst h)
    simp [Arrow.scale, Strand.pair, strength, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hc, hj]

theorem of_radial_scale {f : ℝ → ℝ} {g : (Side E → ℝ) → ℝ} {a : ℝ}
    (hT : Pos T) (hf : HasDerivAt f a 0) (he : ∀ r, 0 < r →
      g (Function.update T i r) = f (Real.log r - Real.log (T i))) :
    HasPartial g (a / T i) T i := by
  have h : HasDerivAt f a (Real.log (T i) - Real.log (T i)) := by rwa [sub_self]
  refine ((h.comp (T i) ((Real.hasDerivAt_log (hT i).ne').sub_const _)).congr_deriv
    ?_).congr_of_eventuallyEq ?_
  · ring
  · filter_upwards [lt_mem_nhds (hT i)] with r hr
    exact he r hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end

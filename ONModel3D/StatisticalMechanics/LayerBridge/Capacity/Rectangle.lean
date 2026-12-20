module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! Apply the capacity term on the positive square in logarithmic
coordinates. The lower corner is compared with the origin separately.
See ising-ii/center.md, lines 31–49, and os/vector/bridge.md, lines 40–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

variable {P Q D : ℝ → ℝ → ℝ} {C A l M : ℝ}

private theorem log_mean {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hl : 0 < l) (hm : l ≤ M) :
    ∃ t, 0 < t ∧ f M - f l = g t * t * (Real.log M - Real.log l) := by
  rcases hm.eq_or_lt with he | hlt
  · exact ⟨l, hl, by simp [he]⟩
  have hlog := Real.log_lt_log hl hlt
  have hd (x : ℝ) : HasDerivAt (f ∘ Real.exp) (g (Real.exp x) * Real.exp x) x :=
    (hf _).comp x (Real.hasDerivAt_exp x)
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope (f ∘ Real.exp)
    (fun x => g (Real.exp x) * Real.exp x) hlog
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn (fun x _ => hd x)
  rw [Function.comp_apply, Function.comp_apply, Real.exp_log hl, Real.exp_log (hl.trans hlt),
    eq_div_iff (sub_pos.mpr hlog).ne'] at hx
  exact ⟨Real.exp x, Real.exp_pos x, hx.symm⟩

theorem rectangle_bound
    (hp : ∀ t s : ℝ, HasDerivAt (fun r => P r s) (Q t s) t)
    (hq : ∀ t s : ℝ, HasDerivAt (fun r => Q t r) (D t s) s)
    (hc : ∀ t s : ℝ, 0 < t → 0 < s → t * s * |D t s| ≤ C)
    (hl : 0 < l) (hm : l ≤ M) :
    |P l l + P M M - P l M - P M l| ≤ C * (Real.log M - Real.log l)^2 := by
  obtain ⟨t,ht,he⟩ := log_mean (f := fun r => P r M - P r l)
    (g := fun r => Q r M - Q r l) (fun r => (hp r M).sub (hp r l)) hl hm
  obtain ⟨s,hs,hf⟩ := log_mean (hq t) hl hm
  have hu : P l l + P M M - P l M - P M l =
      t * s * D t s * (Real.log M - Real.log l)^2 := by
    rw [show P l l + P M M - P l M - P M l =
      (P M M - P M l) - (P l M - P l l) by ring, he, hf]
    ring
  rw [hu, abs_mul, abs_mul, abs_of_pos (mul_pos ht hs),
    abs_of_nonneg (sq_nonneg (Real.log M - Real.log l))]
  exact mul_le_mul_of_nonneg_right (hc t s ht hs) (sq_nonneg _)

theorem rectangle_zero
    (hp : ∀ t s : ℝ, HasDerivAt (fun r => P r s) (Q t s) t)
    (hq : ∀ t s : ℝ, HasDerivAt (fun r => Q t r) (D t s) s)
    (hc : ∀ t s : ℝ, 0 < t → 0 < s → t * s * |D t s| ≤ C)
    (hbound : ∀ t s : ℝ, |P t s - P 0 0| ≤ A * (|t| + |s|))
    (hl : 0 < l) (hm : l ≤ M) :
    |P 0 0 + P M M - P l M - P M l| ≤ C * (Real.log M - Real.log l)^2 + A * (l+l) := by
  have hb := hbound l l
  rw [abs_of_pos hl] at hb
  rw [show P 0 0 + P M M - P l M - P M l =
    (P l l + P M M - P l M - P M l) - (P l l - P 0 0) by ring]
  exact (abs_sub _ _).trans (add_le_add (rectangle_bound hp hq hc hl hm) hb)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end

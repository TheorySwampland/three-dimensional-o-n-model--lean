module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sharp triangle estimate is needed on the unweighted transition. Even a fixed factor above one would be paid at every step of the ancestor walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset UniqueCFT.Report
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open scoped Classical

variable {X : Type} [Fintype X] {p : Law X} {k : ℕ} {a b : ℝ} {f g : X → ℝ}

theorem zero_of_moment (hk : 0 < k) (h : Moment p k 0 f) : f = 0 := by
  have hm := h.bound
  rw [zero_pow hk.ne'] at hm
  have hn (x : X) (_ : x ∈ univ) : 0 ≤ p.mass x * |f x|^k :=
    mul_nonneg (p.positive x).le (pow_nonneg (abs_nonneg _) _)
  have he := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hm (sum_nonneg hn))
  funext x
  exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp (he x (mem_univ _))).resolve_left (p.positive x).ne'))

theorem fraction_mean (ha : 0 < a) (h : Moment p k a f) :
    p.mean (fun x => (|f x|/a)^k) ≤ 1 := by
  simp only [div_pow]
  simp only [div_eq_mul_inv]
  rw [p.mean_mul_const,← div_eq_mul_inv]
  exact (div_le_one (pow_pos ha _)).mpr h.bound

theorem convex_pair (ha : 0 < a) (hb : 0 < b) (x y : ℝ) (k : ℕ) :
    |x+y|^k ≤ (a+b)^k * (a/(a+b) * (|x|/a)^k + b/(a+b) * (|y|/b)^k) := by
  let u := a/(a+b)
  let v := b/(a+b)
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : u+v = 1 := by unfold u v; rw [← add_div,div_self (by positivity)]
  have he := (convexOn_pow (𝕜 := ℝ) k).2
    (show 0 ≤ |x|/a by positivity) (show 0 ≤ |y|/b by positivity) hu hv hw
  simp only [smul_eq_mul] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg (by positivity : 0 ≤ a+b) _))
  rw [← mul_pow]
  have hm : (a+b) * (u * (|x| / a) + v * (|y| / b)) = |x|+|y| := by
    unfold u v
    rw [mul_add,← mul_assoc,← mul_assoc (a+b),mul_div_cancel₀ _ (by positivity : a+b ≠ 0),
      mul_div_cancel₀ _ (by positivity : a+b ≠ 0),mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ hb.ne']
  rw [hm]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) k

theorem sharp_add (hk : 0 < k) (hf : Moment p k a f) (hg : Moment p k b g) :
    Moment p k (a+b) (fun x => f x+g x) := by
  rcases hf.nonneg.eq_or_lt with ha|ha
  · subst a
    have hf' := zero_of_moment hk hf
    subst f
    simpa using hg
  rcases hg.nonneg.eq_or_lt with hb|hb
  · subst b
    have hg' := zero_of_moment hk hg
    subst g
    simpa using hf
  refine ⟨add_nonneg ha.le hb.le,(p.mean_mono fun x => convex_pair ha hb (f x) (g x) k).trans ?_⟩
  rw [p.mean_const_mul,p.mean_add,p.mean_const_mul,p.mean_const_mul]
  apply mul_le_of_le_one_right (pow_nonneg (by positivity) _)
  refine (add_le_add (mul_le_mul_of_nonneg_left (fraction_mean ha hf) (by positivity))
    (mul_le_mul_of_nonneg_left (fraction_mean hb hg) (by positivity))).trans_eq ?_
  rw [mul_one,mul_one,← add_div,div_self (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end

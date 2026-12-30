module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Bayes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A first order change of law for bounded tests. The error is bounded
by the entropy, which is at most the two log likelihood second moments. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

theorem log_swap (p q : Law X) (x : X) : logChange q p x = -logChange p q x := by
  unfold logChange
  rw [← inv_div,Real.log_inv]

theorem log_mass (p q : Law X) (x : X) :
    p.mass x - q.mass x ≤ p.mass x * logChange p q x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (q.positive x) (p.positive x))
  change logChange q p x ≤ _ at h
  rw [log_swap p q,le_sub_iff_add_le,le_div_iff₀ (p.positive x)] at h
  linarith only [h]

theorem entropy_nonneg (p q : Law X) : 0 ≤ p.mean (logChange p q) := by
  have h := sum_le_sum (s := univ) fun x _ => log_mass p q x
  rwa [sum_sub_distrib,p.total,q.total,sub_self] at h

theorem entropy_upper (p q : Law X) :
    p.mean (logChange p q) ≤ p.mean (fun x => logChange p q x ^ 2) +
      q.mean (fun x => logChange p q x ^ 2) := by
  have hq : q.mean (logChange p q) ≤ 0 := by
    have h := entropy_nonneg q p
    simp only [Law.mean,log_swap p q,mul_neg,sum_neg_distrib,neg_nonneg] at h
    exact h
  refine le_trans (b := p.mean (logChange p q) - q.mean (logChange p q)) (by linarith only [hq]) ?_
  unfold Law.mean
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul]
  rcases le_total 0 (logChange p q x) with h | h
  · have he := mul_le_mul_of_nonneg_right (log_mass p q x) h
    rw [mul_assoc,← sq] at he
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (q.positive _).le (sq_nonneg _)))
  · have he := log_mass q p x
    rw [log_swap p q] at he
    have hh := mul_le_mul_of_nonpos_right he h
    linarith only [hh,mul_nonneg (p.positive x).le (sq_nonneg (logChange p q x))]

theorem entropy_error (p q : Law X) (hf : ∀ x, |f x| ≤ M) :
    |p.mean f - q.mean f - p.mean (fun x => f x * logChange p q x)| ≤
      M * p.mean (logChange p q) := by
  let R := fun x => p.mass x * logChange p q x - (p.mass x - q.mass x)
  have ht : ∑ x, R x = p.mean (logChange p q) := by
    simp only [R,sum_sub_distrib,p.total,q.total,sub_self,sub_zero,Law.mean]
  have he : p.mean f - q.mean f - p.mean (fun x => f x * logChange p q x) =
      ∑ x, -f x * R x := by
    unfold Law.mean
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold R; ring
  rw [he,← ht,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have hx : 0 ≤ R x := sub_nonneg.mpr (log_mass p q x)
  rw [abs_mul,abs_neg,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (hf x) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end

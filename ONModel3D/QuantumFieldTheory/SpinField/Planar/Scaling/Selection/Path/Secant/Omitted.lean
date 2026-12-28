module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant.Action
import Mathlib.Tactic.Positivity

/-! At a large displacement degree the whole term is small. At a small
displacement degree the omitted powers of the independent variable are
small. This separates the two remainders without comparing their scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {w : ι → ℝ}
    {u : Family ι X X} {y z : ι → X} {m n j N : ℕ}

theorem jet_scale (hu : BoundedCoeff l u) (h₀ : (fun t => origin (u t)) =O[l] w)
    (h : Small l y w) (m : ℕ) : jet u m y =O[l] scale y w 1 := by
  have hs : (fun t => ‖y t‖) =O[l] scale y w 1 := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [h.nonneg] with s hw
    rw [scale, pow_one, Real.norm_of_nonneg (norm_nonneg _)]
    exact le_add_of_nonneg_right hw
  have hw : w =O[l] scale y w 1 := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [h.nonneg] with s hw
    rw [scale, pow_one, Real.norm_of_nonneg hw]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have he (s : ι) : jet u 0 y s = origin (u s) := by
    rw [jet_eq_sum, Nat.zero_add, sum_range_one]
    exact congrArg (u s 0) (Subsingleton.elim _ _)
  have hb := hu.tail h.displacement (Nat.zero_le m)
  simp only [he, zero_add, pow_one] at hb
  exact ((hb.trans hs).add (h₀.trans hw)).congr_left fun _ => sub_add_cancel _ _

omit [NormedSpace ℝ X] in
theorem large_power (h : Small l y w) (hj : m < j) (hN : N ≤ j) :
    (fun s => scale y w 1 s ^ j) =O[l] error y w m N := by
  refine IsBigO.of_bound (2 ^ (j-1)) ?_
  filter_upwards [h.nonneg, h.unit, h.speed.eventually_le_const zero_lt_one,
    h.error_nonneg m N] with s hs hy hw he
  rw [Real.norm_of_nonneg he, scale, error, pow_one, Real.norm_of_nonneg (by positivity)]
  exact (add_pow_le (norm_nonneg _) hs j).trans (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_of_le_one (norm_nonneg _) hy hj)
      (pow_le_pow_of_le_one hs hw hN)) (by positivity))

theorem tail_at {p : Family ι X (X [×j]→L[ℝ] E)} (hp : BoundedCoeff l p)
    (h : Small l y w) (hz : z =O[l] scale y w 1)
    (hj : m ≤ n ∨ m < j ∧ N ≤ j) :
    (fun s => jet p m y s (fun _ => z s) - jet p n y s (fun _ => z s)) =O[l]
      error y w m N := by
  rcases hj with hmn | ⟨hm, hN⟩
  · have hz' := hz.trans_tendsto (h.scale_zero (by decide : 0 < 1))
    have h₁ : z =O[l] fun _ => (1 : ℝ) :=
      IsBigO.of_norm_eventuallyLE (hz'.norm.eventually_le_const (by simp))
    refine ((diagonal_bound (hp.tail h.displacement hmn) h₁).neg_left.trans
      (h.power m N)).congr_left fun s => ?_
    rw [sub_apply, neg_sub]
  have hb := (hp.jet_le h.displacement m).sub (hp.jet_le h.displacement n)
  have he := (hz.norm_left.pow j).trans (large_power h hm hN)
  have hu := hb.norm_left.mul he
  simp only [one_mul] at hu
  refine (IsBigO.of_norm_le fun s => ?_).trans hu
  rw [← sub_apply]
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (jet p m y s - jet p n y s).le_opNorm (fun _ => z s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Secant

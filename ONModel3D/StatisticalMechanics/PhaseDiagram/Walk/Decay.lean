module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Cosine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise Gaussian decay in the central cube and geometric decay
outside it, ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

private theorem even_pow_le_exp {p d : ℝ} (hp : 0 ≤ p) (hd : p ≤ 1 - d/2) (n : ℕ) :
    p^(2*n) ≤ Real.exp (-d * n) := by
  have h : p ≤ Real.exp (-(d/2)) := by
    rw [sub_eq_neg_add] at hd
    exact hd.trans (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ hp h (2*n)).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem decay {x y z : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi)
    (hz : |z| ≤ Real.pi) (hp : 0 ≤ (Real.cos x + Real.cos y + Real.cos z)/3) (n : ℕ) :
    ((Real.cos x + Real.cos y + Real.cos z)/3)^(2*n) ≤
      Real.exp (-(47/144 * (n:ℝ)) * (x^2+y^2+z^2)) + Real.exp (-(47:ℝ)/576 * n) := by
  by_cases hs : |x| ≤ 1/2 ∧ |y| ≤ 1/2 ∧ |z| ≤ 1/2
  · have h : (Real.cos x + Real.cos y + Real.cos z)/3 ≤
        1 - (47/144 * (x^2+y^2+z^2))/2 := by
      linarith only [one_sub_cos_small hs.1, one_sub_cos_small hs.2.1,
        one_sub_cos_small hs.2.2]
    refine (even_pow_le_exp hp h n).trans (le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le)
    exact le_of_eq (congrArg Real.exp (by ring))
  · have h : (Real.cos x + Real.cos y + Real.cos z)/3 ≤ 1 - (47/576)/2 := by
      rcases le_total (1/2) |x| with h | h
      · linarith only [one_sub_cos_large h hx, Real.cos_le_one y, Real.cos_le_one z]
      rcases le_total (1/2) |y| with g | g
      · linarith only [one_sub_cos_large g hy, Real.cos_le_one x, Real.cos_le_one z]
      have e : 1/2 ≤ |z| := le_of_not_ge (fun f => hs ⟨h,g,f⟩)
      linarith only [one_sub_cos_large e hz, Real.cos_le_one x, Real.cos_le_one y]
    rw [neg_div]
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le (even_pow_le_exp hp h n)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Path
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Gram
import Mathlib.Tactic

/-! The quadratic-form inequality and lower bounds from a diagonal entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)

include hs hA hc

theorem M_gram (x v : I → ℝ) :
    (∑ i, ∑ j, v i * v j * M A c x i j) ≤ (∑ i, v i * m A c x i) ^ 2 := by
  have hz : 0 < mass A c x := mass_pos _
  simp only [M, m, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_pow, div_le_div_iff₀ hz (by positivity)]
  have h := mul_le_mul_of_nonneg_right (gram hs hA hc x v) hz.le
  linarith

theorem M_quad (x : I → ℝ) (i j : I) (s t : ℝ) :
    s ^ 2 * M A c x i i + 2 * s * t * M A c x i j + t ^ 2 * M A c x j j ≤
      (s * m A c x i + t * m A c x j) ^ 2 := by
  let v := fun k : I => (if i = k then s else 0) + (if j = k then t else 0)
  have ev (f : I → ℝ) : (∑ k, v k * f k) = s * f i + t * f j := by
    simp only [v, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have q (k) : (∑ l, v k * v l * M A c x k l) =
      v k * (s * M A c x k i + t * M A c x k j) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [ev]
  have h := M_gram hs hA hc x v
  simp only [q, ev] at h
  rw [M_comm hs x j i] at h
  linarith

theorem M_anchor {x : I → ℝ} (i j : I) (hi : |x i| ≤ 1) :
    M A c x i i * m A c x j / 2 ≤ M A c x i j := by
  have h₀ := M_nonneg hs hA hc x i j
  rcases (m_nonneg hs hA hc x j).eq_or_lt with hj | hj
  · rw [← hj, mul_zero, zero_div]
    exact h₀
  have h₁ : m A c x i ≤ 1 := (le_abs_self _).trans ((abs_m_le hs x i).trans hi)
  have h₂ := mul_nonneg (sq_nonneg (m A c x i)) (M_nonneg hs hA hc x j j)
  have h₃ := M_quad hs hA hc x i j (m A c x j) (-m A c x i)
  rw [show m A c x j * m A c x i + -m A c x i * m A c x j = 0 by ring] at h₃
  apply le_of_mul_le_mul_right _ hj
  have h₄ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg h₀ hj.le)
  linarith

theorem M_le_one {x : I → ℝ} (hx : ∀ i, |x i| ≤ 1) (i j : I) :
    M A c x i j ≤ 1 := by
  refine (M_le_product hs hA hc x i j).trans ((mul_le_of_le_one_left (m_nonneg hs hA hc x j) ?_).trans ?_)
  · exact (le_abs_self _).trans ((abs_m_le hs x i).trans (hx i))
  exact (le_abs_self _).trans ((abs_m_le hs x j).trans (hx j))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end

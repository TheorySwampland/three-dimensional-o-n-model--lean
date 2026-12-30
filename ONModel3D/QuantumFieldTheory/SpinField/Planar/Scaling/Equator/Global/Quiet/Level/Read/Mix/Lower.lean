module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Mix.Diagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A component of a pair is dominated by the total state. At the
optimizer this gives a bound on an inverse spectral moment. Only
nonzero overlaps enter the limit and the logarithmic inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix

open Filter Real
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : VonNeumannAlgebra H} {x y : H} {m n : ℕ}
    {R : Spectrum A (Fin m)} {S : Spectrum A (Fin n)} {t : ℝ}

theorem positive (hr : R.Diagonal x) (S : Spectrum A (Fin n)) (y : H)
    {i : Fin m} {j : Fin n} (h : R.overlap S x i j ≠ 0) :
    0 < R.weights x i ∧ 0 < mass S x y j :=
  ⟨(hr.positive S h).1,add_pos_of_pos_of_nonneg (hr.positive S h).2
    ((S.ray j).weight_nonneg y)⟩

private theorem optimum_le (hr : R.Diagonal x) (hs : Paired S x y) (ht : 0 < t) :
    ∑ i, ∑ j, R.overlap S x i j * R.weights x i / (mass S x y j + t * R.weights x i)
      ≤ ‖x‖^2 := by
  let u := R.optimum S (mass S x y) x t
  have hu : u ∈ A := R.optimum_mem S _ _ _
  rw [← R.optimum_value S (mass S x y) hr t]
  change (expect x (star u)).re ≤ _
  have h₁ (v : H) (a : H →L[ℂ] H) : (expect v (star a * a)).re = ‖a v‖^2 := by
    rw [expect_star_mul]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h₂ : ‖u x‖^2 ≤ (expect x (star u)).re := by
    have he := R.equation S (mass S x y) hr (mass_nonneg _ _ _) ht (star u) (star_mem hu)
    change expect x (star u) = (t : ℂ) * expect x (u * star u) +
      S.mix (mass S x y) (star u * u) at he
    rw [← hs _ (mul_mem (star_mem hu) hu)] at he
    have h₃ := h₁ x (star u)
    rw [star_star] at h₃
    rw [he,Complex.add_re,Complex.re_ofReal_mul,Complex.add_re,h₃,h₁,h₁]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg ht.le (sq_nonneg _)))
  have h₄ : (expect x (star u)).re ≤ ‖x‖ * ‖u x‖ := by
    rw [expect_star,Complex.star_def,Complex.conj_re,expect_apply]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h₅ : ‖u x‖ ≤ ‖x‖ := by
    by_contra! h
    exact (h₂.trans h₄).not_gt (by
      rw [sq]
      exact mul_lt_mul_of_pos_right h ((norm_nonneg x).trans_lt h))
  exact h₄.trans ((mul_le_mul_of_nonneg_left h₅ (norm_nonneg _)).trans_eq (sq _).symm)

theorem inverse_le (hr : R.Diagonal x) (hs : Paired S x y) :
    ∑ i, ∑ j, R.overlap S x i j * R.weights x i / mass S x y j ≤ ‖x‖^2 := by
  let f (t : ℝ) (i : Fin m) (j : Fin n) :=
    R.overlap S x i j * R.weights x i / (mass S x y j + t * R.weights x i)
  have ht (i : Fin m) (j : Fin n) : ContinuousAt (fun t => f t i j) 0 := by
    by_cases h : R.overlap S x i j = 0
    · simp only [f,h,zero_mul,zero_div]
      exact continuousAt_const
    refine continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) ?_
    simpa only [id_eq,zero_mul,add_zero] using (positive hr S y h).2.ne'
  have h : Tendsto (fun t => ∑ i, ∑ j, f t i j) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, f 0 i j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ht i j).continuousWithinAt
  have hu : (∑ i, ∑ j, f 0 i j) ≤ ‖x‖^2 :=
    le_of_tendsto h (by
      filter_upwards [self_mem_nhdsWithin] with _ h'
      exact optimum_le hr hs h')
  simpa only [f,zero_mul,add_zero] using hu

/-- Entropy of one component minus its contribution to the entropy
of the total state, in a chart diagonalizing the latter. -/
def excess (S : Spectrum A (Fin n)) (x y : H) : ℝ :=
  factorEntropy x A + ∑ j, S.weights x j * log (mass S x y j)

theorem excess_eq (hr : R.Diagonal x) (S : Spectrum A (Fin n)) (y : H) :
    excess S x y = ∑ i, ∑ j, R.overlap S x i j * (log (mass S x y j) - log (R.weights x i)) := by
  rw [excess,hr.factor_eq,Spectrum.entropy]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => R.overlap S x i j * log (mass S x y j))]
  simp only [← Finset.sum_mul,hr.row S,hr.column S]
  ring

theorem excess_nonneg (ha : Factor A) (hs : Paired S x y) : 0 ≤ excess S x y := by
  obtain ⟨m,R,hr⟩ := ha.exists_diagonal x
  rw [excess_eq hr S]
  have h (i : Fin m) (j : Fin n) :
      R.overlap S x i j - R.overlap S x i j * R.weights x i / mass S x y j ≤
        R.overlap S x i j * (log (mass S x y j) - log (R.weights x i)) := by
    by_cases h₀ : R.overlap S x i j = 0
    · simp [h₀]
    obtain ⟨hp,hq⟩ := positive hr S y h₀
    have ht := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at ht
    rw [mul_div_assoc]
    have hw : 0 ≤ R.overlap S x i j := sq_nonneg _
    linarith only [mul_le_mul_of_nonneg_left ht hw]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  simp only [Finset.sum_sub_distrib,overlap_sum hr S] at h₁
  exact (sub_nonneg.mpr (inverse_le hr hs)).trans h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Mix
end

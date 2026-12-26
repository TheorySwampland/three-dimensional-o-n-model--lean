module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Control
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! A scalar estimate along a line segment, with the error of the directional
derivative bounded by its coordinate errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Elliptic Set

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem coordinate_le (x : State ι) (i : ι) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

omit [DecidableEq ι] in
theorem abs_sum_bound {f : ι → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    |∑ i, f i| ≤ (Fintype.card ι : ℝ) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq ?_)
  simp

theorem basis_sum (L : State ι →L[ℝ] ℝ) (y : State ι) :
    L y = ∑ i, L (Pi.single i 1) * y i := by
  have he : ∑ i, y i • (Pi.single i (1:ℝ)) = y := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem line_derivative {f : State ι → ℝ} (hf : Differentiable ℝ f)
    (x y : State ι) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • y))
      (∑ i, D i f (x + t • y) * y i) t := by
  have h : HasDerivAt (fun r : ℝ => x + r • y) y t := by
    simpa using ((hasDerivAt_id' t).smul_const y).const_add x
  refine ((hf _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  exact basis_sum _ _

omit [DecidableEq ι] in
theorem segment (g : ℝ → ℝ) (f : ℝ → ι → ℝ) (p q y : State ι) {M : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (∑ i, f t i * y i) t)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, |f t i - p i - t * q i| ≤ M) :
    |g 1 - g 0 - (∑ i, p i * y i) - (∑ i, q i * y i) / 2| ≤
      (Fintype.card ι : ℝ) * (M * ‖y‖) := by
  let P := ∑ i, p i * y i
  let Q := ∑ i, q i * y i
  let h (t : ℝ) := g t - t * P - t ^ 2 * (Q / 2)
  let d (t : ℝ) := ∑ i, (f t i - p i - t * q i) * y i
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt h (d t) t := by
    have ha := (hasDerivAt_id' t).mul_const P
    have hb := ((hasDerivAt_id' t).pow 2).mul_const (Q / 2)
    refine (((hd t ht).sub ha).sub hb).congr_deriv ?_
    simp only [d, P, Q, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    norm_num
    ring
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖d t‖ ≤ (Fintype.card ι : ℝ) * (M * ‖y‖) := by
    rw [Real.norm_eq_abs]
    refine abs_sum_bound fun i => ?_
    rw [abs_mul]
    have hi := he t (Ico_subset_Icc_self ht) i
    exact mul_le_mul hi (coordinate_le y i) (abs_nonneg _) ((abs_nonneg _).trans hi)
  have hr := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hh t ht).hasDerivWithinAt) hb
  have h₁ : h 1 - h 0 = g 1 - g 0 - P - Q / 2 := by unfold h; ring
  rw [Real.norm_eq_abs, h₁] at hr
  exact hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end

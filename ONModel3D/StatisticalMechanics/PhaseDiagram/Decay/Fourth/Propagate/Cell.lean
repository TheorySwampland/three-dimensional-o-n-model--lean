module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A smooth partition of the space into cells of a small size, with bounds on the
second derivatives of the cut functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Finset
open scoped ContDiff Laplacian

/-- The increment of the smooth transition. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

theorem bump_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  unfold bump
  rcases le_abs'.mp ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h,sub_self]

theorem bump_sum {t : ℝ} {n : ℕ} (ht : |t| + 1 ≤ n) :
    ∑ j ∈ range (2*n), bump (t - ((j:ℝ) - n)) = 1 := by
  have h := sum_range_sub' (fun j : ℕ => Real.smoothTransition (t + n + 1 - j)) (2*n)
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith),
    Real.smoothTransition.zero_of_nonpos (by push_cast; linarith),sub_zero] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  unfold bump
  congr 2 <;> push_cast <;> ring

/-- The product of three increments. -/
def unit (x : Space) : ℝ := ∏ i, bump (x i)

theorem unit_zero {x : Space} (hx : 2 < ‖x‖) : unit x = 0 := by
  by_contra h
  have hi (i : Fin 3) : (x i)^2 ≤ 1 := by
    have := not_le.mp fun hb => h (prod_eq_zero (mem_univ i) (bump_zero hb))
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) this.le
  have hs := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hs
  nlinarith [hi 0,hi 1,hi 2]

theorem unit_smooth : Smooth unit := by
  refine ⟨contDiff_prod fun i _ => bump_smooth.comp
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff,?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0:Space) 2) fun x hx => unit_zero ?_
  simpa using hx

/-- The cell of size `s` at `s • a`. -/
def cell (s : ℝ) (a x : Space) : ℝ := unit (s⁻¹ • x - a)

theorem cell_smooth (s : ℝ) (a : Space) : ContDiff ℝ ∞ (cell s a) :=
  unit_smooth.smooth.comp ((contDiff_const_smul _).sub contDiff_const)

theorem cell_support {s : ℝ} (hs : 0 < s) {a x : Space} (hx : cell s a x ≠ 0) :
    ‖x - s • a‖ ≤ 2 * s := by
  have h := le_of_not_gt fun h => hx (unit_zero h)
  have he : x - s • a = s • (s⁻¹ • x - a) := by rw [smul_sub,smul_inv_smul₀ hs.ne']
  rw [he,norm_smul,Real.norm_of_nonneg hs.le,mul_comm]
  gcongr

theorem cell_tsupport {s : ℝ} (hs : 0 < s) (a : Space) :
    tsupport (cell s a) ⊆ Metric.closedBall (s • a) (2*s) :=
  closure_minimal (fun x hx => by
    rw [Metric.mem_closedBall,dist_eq_norm]; exact cell_support hs hx) Metric.isClosed_closedBall

/-- The labels of the cells of a cube. -/
def label (n : ℕ) (α : Fin 3 → ℕ) : Space := WithLp.toLp 2 fun i => (α i : ℝ) - n

/-- The cells of a cube. -/
def cube (n : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => range (2*n)

theorem cube_card (n : ℕ) : (cube n).card = (2*n)^3 := by
  simp [cube,Fintype.card_piFinset]

theorem cell_sum {s : ℝ} (hs : 0 < s) {n : ℕ} {x : Space} (hx : ‖x‖ + s ≤ s * n) :
    ∑ α ∈ cube n, cell s (label n α) x = 1 := by
  have he (α : Fin 3 → ℕ) : cell s (label n α) x =
      ∏ i, bump (s⁻¹ * x i - ((α i : ℝ) - n)) := rfl
  simp_rw [he]
  rw [cube,sum_prod_piFinset (range (2*n)) fun i j => bump (s⁻¹ * x i - ((j:ℝ) - n))]
  refine prod_eq_one fun i _ => bump_sum ?_
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  rw [abs_mul,abs_of_pos (inv_pos.mpr hs),inv_mul_eq_div,div_add_one hs.ne',div_le_iff₀ hs]
  linarith

theorem smooth_mul {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hg : Smooth g) :
    Smooth fun x => g x * f x := ⟨hg.smooth.mul hf,hg.compact.mul_right⟩

/-- A smooth function is the sum of its restrictions to the cells. -/
theorem split {f : Space → ℝ} {s A : ℝ} (hs : 0 < s) (hA : ∀ x, f x ≠ 0 → ‖x‖ ≤ A) {n : ℕ}
    (hn : A + s ≤ s * n) : f = ∑ α ∈ cube n, fun x => f x * cell s (label n α) x := by
  funext x
  rw [Finset.sum_apply,← mul_sum]
  by_cases hx : f x = 0
  · rw [hx,zero_mul]
  · rw [cell_sum hs (by linarith [hA x hx]),mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end

module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint

/-! Exact fine marginals, contraction of posterior averages, and averaging over phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ] {R' R : ℕ}
    {J : Joint Ω Θ U V R' R} [MeasurableSpace V] {q : Letters V}

/-- The fine box has exactly its stated law. -/
theorem Joint.Exact.fine_mean [MeasurableSpace U] [Fintype U] {p : Letters U}
    (h : J.Exact p q) (f : Word U (8*R') → ℝ) :
    J.Q.mean (fun x => f (J.X x)) = ∑ u, entries p (box (8*R')) u * f u := by
  rw [Law.mean,← sum_fiberwise univ J.X (fun x => J.Q.mass x * f (J.X x))]
  refine sum_congr rfl fun u _ => ?_
  rw [← h.fine,sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem Joint.posterior_nonneg (J : Joint Ω Θ U V R' R) (hq : ∀ S x, 0 < entries q S x)
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (y : Word V (8*R)) : 0 ≤ J.posterior q y f :=
  div_nonneg (sum_nonneg fun x _ => mul_nonneg (J.Q.positive x).le (hf x)) (hq _ _).le

theorem Joint.posterior_sum [Fintype V] (J : Joint Ω Θ U V R' R) (hq : ∀ S x, 0 < entries q S x)
    (f : Ω → ℝ) :
    ∑ y, entries q (box (8*R)) y * J.posterior q y f = J.Q.mean f := by
  unfold posterior
  simp only [mul_div_cancel₀ _ (hq _ _).ne']
  exact sum_fiberwise _ _ _

theorem Joint.posterior_contraction [Fintype V] (J : Joint Ω Θ U V R' R)
    (hq : ∀ S x, 0 < entries q S x) (f g : Ω → ℝ) :
    ∑ y, entries q (box (8*R)) y * |J.posterior q y f - J.posterior q y g| ≤
      J.Q.mean (fun x => |f x - g x|) := by
  rw [← J.posterior_sum hq]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hq _ _).le
  rw [posterior,posterior,posterior,← sub_div,abs_div,abs_of_pos (hq _ y)]
  refine div_le_div_of_nonneg_right ?_ (hq _ _).le
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [← mul_sub,abs_mul,abs_of_pos (J.Q.positive x)]

theorem phase_error {Y : Type} [Fintype Y] (θ : Law Θ) (r : Y → ℝ) (hr : ∀ y, 0 ≤ r y)
    (f : Θ → Y → ℝ) {M : ℝ} (h : ∀ t, ∑ y, r y * |f t y| ≤ M) :
    ∑ y, r y * |θ.mean (fun t => f t y)| ≤ M := by
  refine le_trans ?_ (θ.mean_le h)
  rw [θ.mean_sum univ (fun y t => r y * |f t y|)]
  refine sum_le_sum fun y _ => ?_
  rw [θ.mean_const_mul]
  exact mul_le_mul_of_nonneg_left (θ.abs_mean_le _) (hr y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end

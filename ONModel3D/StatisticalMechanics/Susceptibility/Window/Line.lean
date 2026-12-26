module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Route

/-! Integrating a discrete gradient along a route leaves only the two
endpoints. The residual is bounded with unsigned visits, including repeated
visits to a vertex and repeated traversals in either direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open Susceptibility.Path

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {s t : E → V}

omit [Fintype V] [DecidableEq V] in
theorem line_subtract (P : Route s t) (b : E → ℝ) (f : V → ℝ) :
    P.line b = f P.stop - f P.start +
      ∑ e, P.flow e * (b e - (f (t e) - f (s e))) := by
  rw [← P.gradient f]
  simp only [mul_sub, Finset.sum_sub_distrib, Route.line]
  ring

theorem line_le (P : Route s t) (b : E → ℝ) (f u v : V → ℝ)
    (hf : ∀ x, |f x| ≤ u x)
    (he : ∀ e, |b e - (f (t e) - f (s e))| ≤ v (s e) + v (t e)) :
    |P.line b| ≤ (∑ x, P.legs x * u x) + ∑ x, P.visit x * v x := by
  rw [line_subtract P b f, P.sum_legs u, P.sum_visit v]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_sub_comm, sub_eq_add_neg]
    apply (abs_add_le _ _).trans
    rw [abs_neg]
    exact add_le_add (hf _) (hf _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun e _ => ?_
  rw [abs_mul]
  exact mul_le_mul (P.flow_abs_le_count e) (he e) (abs_nonneg _) (P.count_nonneg _)

theorem sum_on (S : Finset V) (f g : V → ℝ) :
    ∑ x, f x * (if x ∈ S then g x else 0) = ∑ x ∈ S, f x * g x := by
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

theorem line_region (P : Route s t) (b : E → ℝ) (S : Finset V)
    (A r : ℝ) (f k : V → ℝ)
    (hf : ∀ x, |f x| ≤ if x ∈ S then A*r else 0)
    (he : ∀ e, |b e - (f (t e) - f (s e))| ≤
      (if s e ∈ S then 2*A * k (s e) else 0) + (if t e ∈ S then 2*A * k (t e) else 0)) :
    |P.line b| ≤ A*r * (∑ x ∈ S, P.legs x) + 2*A * ∑ x ∈ S, P.visit x * k x := by
  apply (line_le P b f (fun x => if x ∈ S then A*r else 0)
    (fun x => if x ∈ S then 2*A * k x else 0) hf he).trans
  rw [sum_on S _ (fun _ => A*r), sum_on S _ (fun x => 2*A * k x),
    ← Finset.sum_mul, mul_comm _ (A*r), Finset.mul_sum (s := S) (a := 2*A)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun x _ => by rw [mul_left_comm])

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end

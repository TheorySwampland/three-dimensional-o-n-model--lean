module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Bound
import Mathlib.Tactic.Positivity

/-! A single radius controls the inverse of every projected response with the same stationary matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter Set
open scoped Topology

variable {X G E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : G ≃L[ℝ] E} {P : X → G →L[ℝ] E} {o x : X} {r K C δ : ℝ}

theorem back_bound (J : G ≃L[ℝ] E) :
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ B ∈ Metric.ball J.toContinuousLinearMap δ,
      Bound (back J) B C := by
  apply analytic_bound
  exact inverse_analytic (A := id) (P := ContinuousLinearMap.id ℝ E)
    (o := J.toContinuousLinearMap) (J := J) analyticAt_id rfl

def radius (r δ K : ℝ) := min (min r 1) (δ / (4*K+1))

theorem radius_pos (hr : 0 < r) (hδ : 0 < δ) (hK : 0 ≤ K) : 0 < radius r δ K := by
  unfold radius
  positivity

omit [NormedSpace ℝ X] in
theorem radius_bounds (hx : x ∈ Metric.ball o (radius r δ K)) :
    x ∈ Metric.ball o r ∧ dist x o ≤ 1 := by
  rw [Metric.mem_ball,radius,lt_min_iff,lt_min_iff] at hx
  exact ⟨Metric.mem_ball.mpr hx.1.1,hx.1.2.le⟩

omit [CompleteSpace G] in
theorem back_comp [CompleteSpace E]
    (hb : ∀ B ∈ Metric.ball J.toContinuousLinearMap δ, Bound (back J) B C)
    (hp : Majorant P o r K) (hJ : P o = J.toContinuousLinearMap)
    (hK : ‖J.toContinuousLinearMap‖ ≤ K) (hx : x ∈ Metric.ball o (radius r δ K)) :
    Bound (back J ∘ P) x (C*(5*K+1)) := by
  obtain ⟨hr,hd⟩ := radius_bounds hx
  refine Bound.comp (hb _ ?_) (hp.bound (hJ.symm ▸ hK) hr hd)
  have hK' := (norm_nonneg _).trans hK
  have h₁ := hp.difference hr (Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hr)))
  rw [Metric.mem_ball,radius,lt_min_iff] at hx
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 4*K+1)).mp hx.2
  rw [Metric.mem_ball,← hJ,dist_eq_norm]
  rw [← dist_eq_norm x o] at h₁
  linarith only [h₁,h₂,dist_nonneg (x := x) (y := o)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end

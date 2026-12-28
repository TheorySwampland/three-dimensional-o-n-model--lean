module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Majorant
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! Track the first derivative and norm with one constant through composition of response matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter
open scoped Topology

variable {X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x o : X} {a b r : ℝ}

structure Bound (f : X → E) (x : X) (a : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ f x
  value : ‖f x‖ ≤ a
  derivative : ‖fderiv ℝ f x‖ ≤ a

theorem Bound.nonneg {f : X → E} (h : Bound f x a) : 0 ≤ a :=
  (norm_nonneg _).trans h.value

theorem Bound.comp {g : E → F} {f : X → E}
    (hg : Bound g (f x) b) (hf : Bound f x a) : Bound (g ∘ f) x (b*(a+1)) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hg.differentiable.comp x hf.differentiable,?_,?_⟩
  · exact hg.value.trans (le_mul_of_one_le_right hb (le_add_of_nonneg_left ha))
  rw [fderiv_comp x hg.differentiable hf.differentiable]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hg.derivative (hf.derivative.trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _) hb)

theorem Bound.chain {f : X → E →L[ℝ] F} {g : X → G →L[ℝ] E}
    (hf : Bound f x a) (hg : Bound g x b) :
    Bound (fun x => (f x).comp (g x)) x (2*a*b) := by
  have ha := hf.nonneg
  have hb := hg.nonneg
  refine ⟨hf.differentiable.clm_comp hg.differentiable,?_,?_⟩
  · refine ((f x).opNorm_comp_le (g x)).trans ?_
    have h := mul_le_mul hf.value hg.value (norm_nonneg _) ha
    linarith only [h,mul_nonneg ha hb]
  rw [fderiv_clm_comp hf.differentiable hg.differentiable]
  have h₁ : ‖ContinuousLinearMap.compL ℝ G E F (f x)‖ ≤ a :=
    ContinuousLinearMap.opNorm_le_bound _ ha fun y =>
      ((f x).opNorm_comp_le y).trans (mul_le_mul_of_nonneg_right hf.value (norm_nonneg y))
  have h₂ : ‖(ContinuousLinearMap.compL ℝ G E F).flip (g x)‖ ≤ b :=
    ContinuousLinearMap.opNorm_le_bound _ hb fun y =>
      (y.opNorm_comp_le (g x)).trans
        ((mul_le_mul_of_nonneg_left hg.value (norm_nonneg y)).trans_eq (mul_comm _ _))
  apply (norm_add_le _ _).trans
  refine (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h₁ hg.derivative (norm_nonneg _) ha))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h₂ hf.derivative (norm_nonneg _) hb))).trans ?_
  exact le_of_eq (by ring)

theorem Majorant.bound [CompleteSpace E] {f : X → E} (h : Majorant f o r a)
    (hf : ‖f o‖ ≤ a) (hx : x ∈ Metric.ball o r) (hd : dist x o ≤ 1) :
    Bound f x (5*a) := by
  have ha := (norm_nonneg _).trans hf
  obtain ⟨ht,hu⟩ := h.derivative hx
  refine ⟨ht,?_,by linarith only [hu,ha]⟩
  have h₁ := h.difference hx (Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hx)))
  rw [dist_eq_norm] at hd
  have h₂ := h₁.trans (mul_le_of_le_one_right (by positivity) hd)
  linarith only [norm_le_norm_sub_add (f x) (f o),h₂,hf]

theorem analytic_bound [CompleteSpace E] {f : X → E} (h : AnalyticAt ℝ f o) :
    ∃ b > (0:ℝ), ∃ δ > (0:ℝ), ∀ y ∈ Metric.ball o δ, Bound f y b := by
  let b := ‖f o‖ + ‖fderiv ℝ f o‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have he : ∀ᶠ y in 𝓝 o, Bound f y b := by
    have ht : ‖f o‖ < b := by unfold b; linarith only [norm_nonneg (fderiv ℝ f o)]
    have hd : ‖fderiv ℝ f o‖ < b := by unfold b; linarith only [norm_nonneg (f o)]
    filter_upwards [h.eventually_analyticAt,h.continuousAt.tendsto.norm.eventually_le_const ht,
      h.fderiv.continuousAt.tendsto.norm.eventually_le_const hd] with y hy hy' hy''
    exact ⟨hy.differentiableAt,hy',hy''⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨b,hb,δ,hδ,fun _ hy => hball hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end

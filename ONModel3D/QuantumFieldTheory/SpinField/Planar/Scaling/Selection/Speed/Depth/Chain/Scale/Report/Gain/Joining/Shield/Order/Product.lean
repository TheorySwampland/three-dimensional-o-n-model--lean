module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Degree
import Mathlib.Tactic.Positivity
/-! Combining finitely many activities adds their orders of vanishing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Metric
open scoped Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedAddCommGroup G]
    {k l : ℕ} {f : ℝ → E} {C : ℝ}


theorem AtLeast.product {I : Type} [Fintype I] {F : I → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [NormedSpace ℝ E] {v : ∀ i, ℝ → F i} {d : I → ℕ}
    (h : ∀ i, AtLeast (d i) (v i))
    (L : ContinuousMultilinearMap ℝ F E) :
    AtLeast (∑ i, d i) (fun t => L (fun i => v i t)) := by
  unfold AtLeast at h
  choose C hC h using h
  refine ⟨‖L‖ * ∏ i, C i,mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => hC _),?_⟩
  filter_upwards [eventually_all.mpr h] with t ht
  rw [mul_assoc,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => ht _)) (norm_nonneg _))

theorem AtLeast.bounded [NormedSpace ℝ E] [NormedSpace ℝ G]
    {L : ℝ → E →L[ℝ] G} (h : AtLeast k f) (hl : ContinuousAt L 0) :
    AtLeast k (fun t => L t (f t)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(‖L 0‖+1)*C,mul_nonneg (by positivity) hC,?_⟩
  filter_upwards [h,hl.norm.tendsto.eventually_lt_const (lt_add_of_pos_right ‖L 0‖ zero_lt_one)] with t ht he
  rw [mul_assoc]
  exact ((L t).le_opNorm (f t)).trans (mul_le_mul (le_of_lt he) ht (norm_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end

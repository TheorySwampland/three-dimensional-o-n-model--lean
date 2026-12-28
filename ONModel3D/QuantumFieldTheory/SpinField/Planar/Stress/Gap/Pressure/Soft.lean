module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Passing a positive-field pressure comparison to hard pins

The two source sets are disjoint, so the normalizing factors of
their focusing kernels multiply exactly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open LayerBridge.Twist (pinned)
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] {S T : Finset V}
    {W : (V → Circle) → ℝ} {k : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem scale_union (hd : Disjoint S T) (t : ℝ) :
    Twist.scale (S ∪ T) t = Twist.scale S t * Twist.scale T t := by
  have hc (A : Finset V) : Continuous (Twist.star A id t 1) :=
    continuous_curry _ (Twist.continuous_star A id t)
  rw [← Twist.integral_star _ id _ (1 : V → Circle),
    ← Twist.integral_star S id _ (1 : V → Circle),
    ← Twist.integral_star T id _ (1 : V → Circle),
    ← Twist.integral_independent hd (hc S) (hc T)
      (Twist.star_congr _ _ _ _) (Twist.star_congr _ _ _ _)]
  simp only [Twist.star, Finset.sum_union hd, mul_add, Real.exp_add]

theorem soft_to_hard (hd : Disjoint S T) (hc : Continuous W) (h : Soft W S T k) :
    Aligned W S T k := by
  have hlim (A : Finset V) :
      Tendsto (fun t => soft W A t / Twist.scale A t) atTop (𝓝 (pinned A W 1)) :=
    Twist.tendsto_star A id 1 hc
  refine le_of_tendsto_of_tendsto ((hlim (S ∪ T)).mul_const _)
    (((hlim S).const_mul k).mul (hlim T)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [div_mul_eq_mul_div, ← mul_div_assoc, div_div, scale_union hd]
  exact div_le_div_of_nonneg_right (h t ht) (mul_pos (Twist.scale_pos S t) (Twist.scale_pos T t)).le

theorem continuous_field {Ω : Finset Site} (w : Site → ℝ) :
    Continuous (field (Ω := Ω) w) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul
    (XY.continuous_re.comp (continuous_apply i))).rexp

theorem continuous_source {R : ℕ} (o : ↥(volume R)) (w : Site → ℝ) :
    Continuous (source o w) :=
  (Twist.continuous_graphWeight _ _ _).fun_mul (continuous_field w)

theorem inner_disjoint {R : ℕ} (hR : 0 < R) : Disjoint (inner R) (seam R) := by
  refine Finset.disjoint_left.mpr fun x hi hs => (Finset.mem_sdiff.mp hs).2 ?_
  exact Critical.Cut.box_subset (by omega) (Finset.mem_inter.mp hi).1

theorem Small.of_soft (h : SmallSoft ν) : Small ν := by
  intro ε he
  obtain ⟨K, hk, hh⟩ := h ε he
  refine ⟨K, hk, ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with R hr hp
  obtain ⟨w, hw, hs⟩ := hr
  exact ⟨w, hw, fun o => soft_to_hard (region_disjoint (inner_disjoint hp))
    (continuous_source o w) (hs o)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end

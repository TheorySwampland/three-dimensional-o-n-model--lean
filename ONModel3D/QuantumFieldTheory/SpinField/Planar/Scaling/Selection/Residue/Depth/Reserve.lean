module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-! Pass from every fixed complexity cutoff to the full table. A
bounded coefficient in a stronger weight pays a tail that is uniform
over visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter
open scoped Topology

variable {σ V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter σ}
  {x : σ → W} {z : W} {L : W →L[ℝ] V} {cut : ℕ → V →L[ℝ] V}

theorem reserve (hc : Tendsto (fun A => L - (cut A).comp L) atTop (𝓝 0))
    (hb : IsBoundedUnder (· ≤ ·) l (fun s => ‖x s‖))
    (h : ∀ A, Tendsto (fun s => cut A (L (x s))) l (𝓝 (cut A (L z)))) :
    Tendsto (fun s => L (x s)) l (𝓝 (L z)) := by
  obtain ⟨C, hC⟩ := hb
  have ht := hc.norm.mul_const (C + ‖z‖)
  rw [norm_zero, zero_mul] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A, hA⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  filter_upwards [eventually_map.mp hC, Metric.tendsto_nhds.mp (h A) _ (half_pos hε)]
    with s hs hi
  rw [dist_eq_norm, ← map_sub, ← map_sub] at hi
  rw [dist_eq_norm, ← map_sub]
  let T := L - (cut A).comp L
  have hu : ‖T (x s - z)‖ < ε/2 := by
    refine (T.le_opNorm _).trans_lt (lt_of_le_of_lt ?_ hA)
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left hs _))
      (norm_nonneg T)
  rw [show L (x s - z) = T (x s - z) + cut A (L (x s-z)) from
    (sub_add_cancel _ _).symm]
  exact (norm_add_le _ _).trans_lt (by linarith only [hu, hi])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

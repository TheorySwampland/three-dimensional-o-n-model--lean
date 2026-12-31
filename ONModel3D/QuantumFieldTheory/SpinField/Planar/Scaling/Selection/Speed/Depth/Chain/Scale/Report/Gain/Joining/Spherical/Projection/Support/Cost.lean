module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Space

/-! Identify the price at each root and the induced bound on one
coordinate. Outside the active supports, read out zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] (c : Canvas X)
    (𝕜 : Type*) [NontriviallyNormedField 𝕜] (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]

def atSet (s : Finset X) : ↥(c.space 𝕜 G) →L[𝕜] G s :=
  if h : s ∈ c.live then
    (ContinuousLinearMap.proj (⟨s,h⟩ : ↥c.live)).comp (c.chart 𝕜 G).symm.toContinuousLinearMap
  else 0

omit [Fintype X] in
theorem atSet_apply (s : Finset X) (v : c.Values G) (h : s ∈ c.live) :
    c.atSet 𝕜 G s (c.chart 𝕜 G v) = v ⟨s,h⟩ := by
  rw [atSet,dite_eq_left h,ContinuousLinearMap.comp_apply]
  exact congrFun ((c.chart 𝕜 G).symm_apply_apply v) _

omit [Fintype X] in
theorem row (w : ↥(c.space 𝕜 G)) (x : X) :
    ‖w.val x‖ = ∑ s ∈ c.live with x ∈ s, ‖c.atSet 𝕜 G s w‖ := by
  obtain ⟨v,rfl⟩ := (c.chart 𝕜 G).surjective w
  change ‖c.spread 𝕜 G v x‖ = _
  rw [PiLp.norm_eq_of_L1,sum_filter]
  conv_rhs => rw [← sum_coe_sort]
  refine sum_congr rfl fun s _ => ?_
  rw [spread_apply,c.atSet_apply 𝕜 G _ _ s.property]
  split <;> simp

theorem root_bound (w : ↥(c.space 𝕜 G)) (x : X) :
    ∑ s ∈ c.live with x ∈ s, ‖c.atSet 𝕜 G s w‖ ≤ ‖w‖ := by
  rw [← c.row]
  exact norm_le_pi_norm w.val x

theorem coordinate (s : Finset X) : ‖c.atSet 𝕜 G s‖ ≤ 1 := by
  by_cases hs : s ∈ c.live
  · obtain ⟨x,hx⟩ := c.active s hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [one_mul]
    exact le_trans (single_le_sum (f := fun t => ‖c.atSet 𝕜 G t w‖) (fun _ _ => norm_nonneg _)
      (mem_filter.mpr ⟨hs,hx⟩)) (c.root_bound 𝕜 G w x)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  simp [atSet,hs]

def family : Family X ↥(c.space 𝕜 G) where
  active := c.live
  cost w s := ‖c.atSet 𝕜 G s w‖
  nonneg _ _ := norm_nonneg _
  root := c.root_bound 𝕜 G
  bound w _ hb h := (pi_norm_le_iff_of_nonneg hb).mpr fun x =>
    (c.row 𝕜 G w x).trans_le (h x)

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

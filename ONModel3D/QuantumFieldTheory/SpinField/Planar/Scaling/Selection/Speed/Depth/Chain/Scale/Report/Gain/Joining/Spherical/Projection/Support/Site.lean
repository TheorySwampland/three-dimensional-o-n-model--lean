module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Site
import Mathlib.Tactic.Positivity

/-! The site bounds cost exactly the choice of local units, uniformly
in the number of cells and in all support sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Reference.Locality

namespace Canvas

variable {X Z W : Type*} [Fintype X] (c : Canvas X) (G : Finset X → Type*)
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℝ}

variable (u : Port G W K) (hk : 0 ≤ K)

include hk in
theorem norm_get : ‖c.get G u‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun v =>
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K * ‖v‖)).mpr fun x => ?_
  refine ((u.pack x).symm.toContinuousLinearMap.le_of_opNorm_le (u.left x) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hk
  exact ((c.atSet ℝ G {x}).le_of_opNorm_le (c.coordinate ℝ G {x}) v).trans_eq (one_mul _)

include hk in
theorem norm_put : ‖c.put G u‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun v =>
    (c.family ℝ G).bound _ _ (by positivity) fun x => ?_
  change ∑ s ∈ c.live with x ∈ s, ‖c.atSet ℝ G s (c.put G u v)‖ ≤ _
  have hx : ({x} : Finset X) ∈ c.live.filter (fun s => x ∈ s) :=
    mem_filter.mpr ⟨c.point x,mem_singleton_self _⟩
  rw [sum_eq_single_of_mem {x} hx]
  · rw [read_one]
    exact ((u.pack x).toContinuousLinearMap.le_of_opNorm_le (u.right x) _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v x) hk)
  intro s hs h
  have hm : ∀ y : X, s ≠ {y} := by
    rintro y rfl
    exact h (by rw [mem_singleton.mp (mem_filter.mp hs).2])
  rw [c.read_many G u v hm,norm_zero]

def site {R : ℝ} (hk : 0 ≤ K) (he : K ≤ R) (r : Z → X → ℝ) : Tower.Site ↥(c.space ℝ G) W X Z R where
  put := c.put G u
  get := c.get G u
  price := (c.norm_put G u hk).trans he
  cost := (c.norm_get G u hk).trans he
  retract := c.retract G u
  r := r
  P z := c.change G (r z)
  read z := c.get_change G u (r z)
  write z := c.put_change G u (r z)

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

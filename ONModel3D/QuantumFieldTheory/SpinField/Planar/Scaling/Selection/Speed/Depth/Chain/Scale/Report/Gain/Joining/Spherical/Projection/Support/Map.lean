module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Packet
import Mathlib.Tactic.Positivity

/-! Apply a real-linear map between graph coefficients on each
support, including changes between real and complex spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X : Type*} [Fintype X] (c : Canvas X)
    (𝕜 𝕝 : Type*) [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕝]
    [NormedAlgebra ℝ 𝕜] [NormedAlgebra ℝ 𝕝]
    {G H : Finset X → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace 𝕜 (G s)]
    [∀ s, NormedSpace ℝ (G s)] [∀ s, IsScalarTower ℝ 𝕜 (G s)]
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace 𝕝 (H s)]
    [∀ s, NormedSpace ℝ (H s)] [∀ s, IsScalarTower ℝ 𝕝 (H s)]
    (f : ∀ s, G s →L[ℝ] H s)

def act : ↥(c.space 𝕜 G) →L[ℝ] ↥(c.space 𝕝 H) :=
  ∑ s ∈ c.live, ((c.inject 𝕝 H s).restrictScalars ℝ).comp
    ((f s).comp ((c.atSet 𝕜 G s).restrictScalars ℝ))

omit [Fintype X] in
theorem apply_act (x : ↥(c.space 𝕜 G)) :
    c.act 𝕜 𝕝 f x = ∑ s ∈ c.live, c.inject 𝕝 H s (f s (c.atSet 𝕜 G s x)) := by
  rw [act,_root_.sum_apply]
  rfl

omit [Fintype X] in
theorem read_act (x : ↥(c.space 𝕜 G)) (s : Finset X) (hs : s ∈ c.live) :
    c.atSet 𝕝 H s (c.act 𝕜 𝕝 f x) = f s (c.atSet 𝕜 G s x) := by
  rw [apply_act]
  exact c.extract 𝕝 H (fun t => f t (c.atSet 𝕜 G t x)) hs

omit [Fintype X] in
theorem send_act (s : Finset X) (v : G s) :
    c.act 𝕜 𝕝 f (c.inject 𝕜 G s v) = c.inject 𝕝 H s (f s v) := by
  refine c.equal 𝕝 H fun t ht => ?_
  rw [read_act _ _ _ _ _ _ ht]
  by_cases h : t = s
  · subst t
    rw [c.at_inject 𝕜 G s ht,c.at_inject 𝕝 H s ht]
  rw [c.at_other 𝕜 G h,c.at_other 𝕝 H h,map_zero]

theorem norm_act {K : ℝ} (hk : 0 ≤ K) (h : ∀ s ∈ c.live, ‖f s‖ ≤ K) :
    ‖c.act 𝕜 𝕝 f‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hk fun x =>
    (c.family 𝕝 H).bound _ _ (by positivity) fun i => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.root_bound 𝕜 G x i) hk)
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  change ‖c.atSet 𝕝 H s (c.act 𝕜 𝕝 f x)‖ ≤ _
  rw [c.read_act 𝕜 𝕝 f x s (mem_filter.mp hs).1]
  exact (f s).le_of_opNorm_le (h s (mem_filter.mp hs).1) _

omit [Fintype X] in
theorem retract_act (g : ∀ s, H s →L[ℝ] G s)
    (h : ∀ s ∈ c.live, ∀ v, g s (f s v) = v) (x : ↥(c.space 𝕜 G)) :
    c.act 𝕝 𝕜 g (c.act 𝕜 𝕝 f x) = x := by
  refine c.equal 𝕜 G fun s hs => ?_
  rw [c.read_act 𝕝 𝕜 g _ s hs,c.read_act 𝕜 𝕝 f _ s hs,h s hs]

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

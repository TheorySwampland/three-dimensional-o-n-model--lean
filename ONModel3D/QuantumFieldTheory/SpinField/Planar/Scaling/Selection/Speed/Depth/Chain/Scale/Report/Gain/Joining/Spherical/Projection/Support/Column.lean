module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Choose the transfer fees on the actual input. This only requires
a sum estimate for each input graph, even when the maximizing
graph varies across output supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Canvas

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {G : Finset X → Type*} {H : Finset Y → Type*}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℝ (G s)]
    [∀ s, NormedAddCommGroup (H s)] [∀ s, NormedSpace ℝ (H s)]
    {c : Canvas X} {d : Canvas Y}
    (A : ↥(c.space ℝ G) →L[ℝ] ↥(d.space ℝ H))
    {D : ℝ} {N : Y → Finset X}

def amount (s : Finset X) (x : G s) (t : Finset Y) :=
  ‖d.atSet ℝ H t (A (c.inject ℝ G s x))‖

def Column (N : Y → Finset X) (D : ℝ) (s : Finset X) (x : G s) : Prop :=
  (∑ t ∈ d.live, amount A s x t ≤ D * ‖x‖) ∧
  ∀ t ∈ d.live, amount A s x t ≠ 0 → ∀ y ∈ t, ∃ i ∈ s, i ∈ N y

theorem move (v : ↥(c.space ℝ G)) (hd : 0 ≤ D)
    (h : ∀ s ∈ c.live, Column A N D s (c.atSet ℝ G s v)) :
    ∃ t : Move (c.family ℝ G) (d.family ℝ H) N D, t.Transfers v (A v) := by
  let x (s : Finset X) := c.atSet ℝ G s v
  let fee (t : Finset Y) (s : Finset X) := amount A s (x s) t / ‖x s‖
  have hp (t s) : 0 ≤ fee t s := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb (s) (hs : s ∈ c.live) : ∑ t ∈ d.live, fee t s ≤ D := by
    unfold fee
    rw [← sum_div]
    by_cases he : x s = 0
    · rwa [he,norm_zero,div_zero]
    exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (h s hs).1
  have hl (t) (ht : t ∈ d.live) (s) (hs : s ∈ c.live) (he : fee t s ≠ 0) :
      ∀ y ∈ t, ∃ i ∈ s, i ∈ N y := by
    refine (h s hs).2 t ht ?_
    intro hz
    exact he (by unfold fee x; rw [hz,zero_div])
  let m : Move (c.family ℝ G) (d.family ℝ H) N D := ⟨fee,hp,hb,hl⟩
  refine ⟨m,fun t _ _ => ?_⟩
  change ‖d.atSet ℝ H t (A v)‖ ≤ ∑ s ∈ c.live, fee t s * ‖x s‖
  have he : v = ∑ s ∈ c.live, c.inject ℝ G s (x s) := (c.assemble ℝ G v).symm
  conv_lhs => rw [he,map_sum,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  change amount A s (x s) t ≤ _ / ‖x s‖ * ‖x s‖
  by_cases hz : x s = 0
  · simp [hz,amount]
  rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

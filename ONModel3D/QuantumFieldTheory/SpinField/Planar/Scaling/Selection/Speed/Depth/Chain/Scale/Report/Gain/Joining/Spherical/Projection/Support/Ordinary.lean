module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Column
import Mathlib.Tactic.Positivity

/-! The total derivative cost on the unrestricted sector follows
from the same column accounting with no transverse restriction. -/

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

theorem unrestricted {R : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hn : ∀ y, ((N y).card:ℝ) ≤ R)
    (ha : ∀ s ∈ c.live, ∀ v : G s, Column A N D s v) : ‖A‖ ≤ D*R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨m,hm⟩ := Canvas.move A v hd (fun s hs => ha s hs _)
  exact m.control hm hd hr hn

theorem split {R : ℝ} (hd : 0 ≤ D) (hr : 0 ≤ R)
    (hn : ∀ y, ((N y).card:ℝ) ≤ R)
    (hs : ∀ i : X, ∀ v : G {i}, Column A N D {i} v)
    (hm : ∀ s ∈ c.live, 2 ≤ s.card → ∀ v : G s, Column A N D s v) : ‖A‖ ≤ D*R := by
  refine unrestricted A hd hr hn fun s h => ?_
  rcases lt_or_ge s.card 2 with he|he
  · have hp := card_pos.mpr (c.active s h)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    exact hs i
  exact hm s h he

end Canvas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

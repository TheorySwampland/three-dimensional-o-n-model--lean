module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Rule

/-! The translated singleton formula automatically respects the
reflection. Only the nonsingleton part of the graph registration
requires an additional naturality check. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


open Tower

variable {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K C D κ γ a τ : ℝ}
    {x : Sheet W k (n*b)} {y : Sheet W k n}
    {A : x.V →L[ℝ] y.V} {T : Point 2 → W →L[ℝ] W}
    {f : Tower.Kernel W E b γ c C}


variable {sx : Canvas.Reversal x.c x.G Cell.mirror} {sy : Canvas.Reversal y.c y.G Cell.mirror}

theorem Rule.singleton (h : Rule x y A μ T)
    (hx : sx.Compatible x.u) (hy : sy.Compatible y.u)
    (i : Cell (n*b)) (v : x.G {i}) :
    A (sx.isometry (x.c.inject ℝ x.G {i} v)) = sy.isometry (A (x.c.inject ℝ x.G {i} v)) := by
  obtain ⟨⟨u,d⟩,rfl⟩ := (Cell.split n b).surjective i
  obtain ⟨w,rfl⟩ := (x.u.pack (u.child d)).surjective v
  change A (sx.isometry (x.c.inject ℝ x.G {u.child d} (x.u.pack _ w))) =
    sy.isometry (A (x.c.inject ℝ x.G {u.child d} (x.u.pack _ w)))
  rw [hx.single,h u d,hy.single,mirror_child,h u.mirror (digit u d),
    ← mirror_child,offset_mirror]

theorem Rule.natural (h : Rule x y A μ T)
    (hx : sx.Compatible x.u) (hy : sy.Compatible y.u)
    (hm : ∀ s ∈ x.c.live, 2 ≤ s.card → ∀ v : x.G s,
      A (sx.isometry (x.c.inject ℝ x.G s v)) = sy.isometry (A (x.c.inject ℝ x.G s v)))
    (v : x.V) : A (sx.isometry v) = sy.isometry (A v) := by
  rw [← x.c.assemble ℝ x.G v,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun s hs => ?_
  rcases lt_or_ge s.card 2 with h₁|h₁
  · have hpos := card_pos.mpr (x.c.active s hs)
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    exact h.singleton hx hy i _
  exact hm s hs h₁ _

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end

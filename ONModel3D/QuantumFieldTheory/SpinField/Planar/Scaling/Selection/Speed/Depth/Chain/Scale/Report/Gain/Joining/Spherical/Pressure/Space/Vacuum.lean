module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.EstimateLayer

/-! Microscopic reality and sign symmetry are checked before
forming a pressure. Only occupied supports need a local bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

structure Vacuum (g : Layer V) [Fintype g.X] (c : Canvas g.X)
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    (a : ∀ s, G s →L[ℂ] ℂ) (ι : V →L[ℝ] ↥(c.space ℂ G))
    (d : Finset g.X → ℕ) (N : g.X → Finset g.X) (D : ℝ) : Prop where
  live : c.live = g.S
  volume : Fintype.card g.X ≤ g.count
  adjacent : ∀ x y, g.H.clash x y → y ∈ N x
  size : ∀ i ∈ c.live, i.card ≤ d i
  nonneg : 0 ≤ D
  priced : ∀ i ∈ c.live, ‖a i‖ * exp (3*(d i:ℝ)) ≤ D
  contract : ‖ι‖ ≤ 1
  real : ∀ x, ∀ i ∈ c.live, (scalar c a (ι x) i).im = 0
  even : ∀ x, ∀ i ∈ c.live, scalar c a (ι (g.sign x)) i = scalar c a (ι x) i

namespace Vacuum

variable (v : Vacuum g c a ι d N D)

omit [Fintype g.X] in
theorem off {i : Finset g.X} (hi : i ∉ c.live) (z : ↥(c.space ℂ G)) :
    scalar c a z i = 0 := by
  simp only [scalar,Canvas.atSet,dite_eq_right hi,_root_.zero_apply,map_zero]

include v in
theorem restrict (x : V) : scalar c a (ι x) = fun i => ((scalar c a (ι x) i).re:ℂ) := by
  funext i
  by_cases hi : i ∈ c.live
  · exact Complex.ext rfl ((v.real x i hi).trans (Complex.ofReal_im _).symm)
  simp [off hi]

include v in
theorem invariant (x : V) : scalar c a (ι (g.sign x)) = scalar c a (ι x) := by
  funext i
  by_cases hi : i ∈ c.live
  · exact v.even x i hi
  rw [off hi,off hi]

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end

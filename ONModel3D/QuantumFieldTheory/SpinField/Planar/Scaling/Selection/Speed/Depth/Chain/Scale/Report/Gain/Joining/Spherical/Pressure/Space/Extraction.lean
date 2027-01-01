module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Correction

/-! The unscaled centered and scalar atoms are analytic through
the complete source disk and satisfy the same pointwise bound. -/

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

namespace Vacuum

variable (v : Vacuum g c a ι d N D) (p : Parameters (g := g) N D R C L)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def atom (v : Vacuum g c a ι d N D) (p : Parameters (g := g) N D R C L)
    (Y : ∀ i, G i →L[ℂ] E) (e : E) :=
  Fusion.component g.G (v.field p).rank (scalar c a) (fun i x => Y i (c.atSet ℂ G i x)) e

theorem norm_atom (Y : ∀ i, G i →L[ℂ] E) (e : E) (he : ‖e‖ ≤ 1)
    (x : ↥(c.space ℂ G)) (i : g.Item) :
    ‖v.atom p Y e i x‖ ≤ Fusion.weight g.G (v.field p).rank (scalar c a x)
      (mass c Y a e x) i := by
  rcases i with i|t
  · exact le_rfl
  rw [atom,Fusion.component,Fusion.weight,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) he

theorem analytic_atom (Y : ∀ i, G i →L[ℂ] E) (e : E)
    {x : ↥(c.space ℂ G)} (hx : ‖x‖ ≤ 5*R) {i : g.Item} (hi : i ∈ atoms g.G g.S) :
    AnalyticAt ℂ (v.atom p Y e i) x :=
  Fusion.component_analytic ((v.field p).small x hx)
    (fun j _ => scalar_analytic c a j x) (v.field p).rank e
    (fun j _ => ((Y j).comp (c.atSet ℂ G j)).analyticAt _) hi

end Vacuum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
